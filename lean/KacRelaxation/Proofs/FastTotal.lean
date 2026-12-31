-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastErrors

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ A D : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j : Idx n}

/-- Collision rate of a fast particle. -/
def fastRate (l γ A : ℝ) (i : Idx n) (x : Gas n) : ℝ≥0∞ :=
  if l < ‖x i‖^2 then ENNReal.ofReal (2*A*‖x i‖^γ) else 0

lemma fastRate_meas (l γ A : ℝ) (i : Idx n) : Measurable (fastRate l γ A i) := by
  have h : Measurable (fun x : Gas n => ENNReal.ofReal (2*A*‖x i‖^γ)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const (norm_meas i)) h measurable_const

lemma power_level (hγ : 0 < γ) (hg : γ ≤ 1) (hl : 0 < l) {v : V} (hv : l ≤ ‖v‖^2) :
    ‖v‖^γ ≤ l^(γ/2-1)*‖v‖^2 := by
  have h0 : 0 < ‖v‖^2 := hl.trans_le hv
  have h1 : ‖v‖^γ = (‖v‖^2)^(γ/2-1)*‖v‖^2 := by
    rw [← rpow_add_one h0.ne',sub_add_cancel,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hl hv (by linarith)) h0.le

lemma fastRate_sum (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A) (hl : 0 < l) {x : Gas n}
    (hx : fastLoad l x ≤ 4*Count n) :
    (∑ i, fastRate l γ A i x) ≤ ENNReal.ofReal (8*A*l^(γ/2-1)*Count n) := by
  have h (i : Idx n) : fastRate l γ A i x ≤
      ENNReal.ofReal (2*A*l^(γ/2-1)*(if l < ‖x i‖^2 then ‖x i‖^2 else 0)) := by
    unfold fastRate
    split
    next hi =>
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (power_level hγ hg hl hi.le) (mul_nonneg zero_le_two hA0)
      linarith
    · exact zero_le
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  have hp : 0 ≤ l^(γ/2-1) := rpow_nonneg hl.le _
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (by
    split
    · exact sq_nonneg _
    · exact le_rfl),← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*A*l^(γ/2-1) by positivity)
  unfold fastLoad at this
  linarith

/-- The cost of one pair is charged to the slower particle. -/
def charge (l γ A : ℝ) (G : Gas n → ℝ≥0∞) (i j : Idx n) (x : Gas n) : ℝ≥0∞ :=
  fastRate l γ A i x * rel (hide l {j} G x) (seen l G x) +
    ENNReal.ofReal (4*A*l^(γ/2-1)) *
      (band (l/2) l i x * (calm l j x * rel (hide l {i,j} G x) (seen l G x)))

lemma move_comm (l : ℝ) (i j : Idx n) : move l i j = move l j i := by
  funext x y
  unfold move
  congr 2
  ext z
  change moves l i j z.1 z.2 ↔ moves l j i z.1 z.2
  unfold moves
  tauto

lemma move_le (l : ℝ) (i j : Idx n) (x y : Gas n) : move l i j x y ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le) _

lemma fast_out (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A)
    {x : Gas n} (hi : l < ‖x i‖^2) (hj : ‖x j‖^2 ≤ l) :
    outflow γ b i j (move l i j) x ≤ fastRate l γ A i x := by
  refine (outflow_le hA (move_le l i j) x).trans ?_
  unfold fastRate
  rw [ite_eq_left hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖x j‖ ≤ ‖x i‖ := abs_le_of_sq_le_sq' (hj.trans hi.le) (norm_nonneg _) |>.2
  have h2 : ‖x i - x j‖ ≤ 2*‖x i‖ := (norm_sub_le _ _).trans (by linarith)
  have h3 : ‖x i - x j‖^γ ≤ 2^γ*‖x i‖^γ := by
    rw [← mul_rpow zero_le_two (norm_nonneg _)]
    exact rpow_le_rpow (norm_nonneg _) h2 hγ.le
  have h4 : (2:ℝ)^γ ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hg
  have h5 := mul_le_mul_of_nonneg_right h4 (rpow_nonneg (norm_nonneg (x i)) γ)
  have := mul_le_mul_of_nonneg_right (h3.trans h5) hA0
  linarith

lemma error_point (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hl : 0 < l) (hG : Measurable G) (hij : i ≠ j)
    (x : Gas n) : rel (hide l {i,j} G x) (seen l G x) * outflow γ b i j (move l i j) x ≤
      charge l γ A G i j x + charge l γ A G j i x := by
  have hp : 0 ≤ l^(γ/2-1) := rpow_nonneg hl.le _
  by_cases hi : l < ‖x i‖^2
  · have e1 : hide l {i,j} G x = hide l {j} G x := hide_known hl {j} hi hG
    by_cases hj : l < ‖x j‖^2
    · have e2 : hide l {j} G x = seen l G x := by
        have := hide_known hl ∅ hj hG
        rwa [insert_empty_eq] at this
      rw [e1,e2,rel_self,zero_mul]
      exact zero_le
    · rw [e1,mul_comm]
      refine le_trans (mul_le_mul' (fast_out hγ hg hA0 hA hi (not_lt.mp hj)) le_rfl) ?_
      exact le_self_add.trans le_self_add
  by_cases hj : l < ‖x j‖^2
  · have e1 : hide l {i,j} G x = hide l {i} G x := by
      rw [Finset.pair_comm]; exact hide_known hl {i} hj hG
    rw [e1,mul_comm,outflow_comm hij,move_comm]
    refine le_trans (mul_le_mul' (fast_out hγ hg hA0 hA hj (not_lt.mp hi)) le_rfl) ?_
    exact le_self_add.trans le_add_self
  have key {i j : Idx n} (hij : i ≠ j) (hi : ‖x i‖^2 ≤ l) (hj : ‖x j‖^2 ≤ l)
      (hle : ‖x j‖^2 ≤ ‖x i‖^2) : rel (hide l {i,j} G x) (seen l G x) *
        outflow γ b i j (move l i j) x ≤ charge l γ A G i j x := by
    refine (mul_le_mul' le_rfl (lift_rate h hγ hg hA0 hA hl hij x hi hle)).trans ?_
    have e : calm l j x = ENNReal.ofReal (‖x j‖^2) := ite_eq_left hj
    unfold charge
    rw [e,ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) le_add_self
    ring
  rcases le_total (‖x j‖^2) (‖x i‖^2) with hle | hle
  · exact (key hij (not_lt.mp hi) (not_lt.mp hj) hle).trans le_self_add
  · rw [Finset.pair_comm,outflow_comm hij,move_comm]
    exact (key hij.symm (not_lt.mp hj) (not_lt.mp hi) hle).trans le_add_self

/-- All errors together are smaller than the loss by the factor 1/l. -/
theorem error_total (h : CollisionGeometry) {K : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hba : Angular b) (hl : 0 < l) (hK0 : 0 < K)
    (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K)
    (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D)
    (hb : Budget l G D) (hc : Contained G) :
    (∑ i, ∑ j ∈ Finset.Ioi i, flux γ b i j (error l G i j)) ≤
      ENNReal.ofReal ((376+72*K)*A*l^(γ/2-1)*Count n*D) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hp : 0 ≤ l^(γ/2-1) := rpow_nonneg hl.le _
  have hgm : Measurable (seen l G) := hide_meas ∅ hl hG
  have hf (I : Finset (Idx n)) := hide_meas (G:=G) I hl hG
  let R := fun (j : Idx n) x => rel (hide l {j} G x) (seen l G x)
  have hR (j : Idx n) : Measurable (R j) := cost_comp (hf {j}) hgm
  let W := ENNReal.ofReal (4*A*l^(γ/2-1))
  let T := fun (i j : Idx n) x =>
    band (l/2) l i x * (calm l j x * rel (hide l {i,j} G x) (seen l G x))
  have hT (i j : Idx n) : Measurable (T i j) :=
    (band_meas _ _ i).mul ((calm_meas l j).mul (cost_comp (hf _) hgm))
  have hc1 (i j : Idx n) : Measurable (fun x => fastRate l γ A i x * R j x) :=
    (fastRate_meas l γ A i).mul (hR j)
  have hcm (i j : Idx n) : Measurable (charge l γ A G i j) :=
    (hc1 i j).add (measurable_const.mul (hT i j))
  have h1 (i j : Idx n) (hij : i ≠ j) : flux γ b i j (error l G i j) ≤
      (∫⁻ x, charge l γ A G i j x ∂free n) + ∫⁻ x, charge l γ A G j i x ∂free n := by
    have he : flux γ b i j (error l G i j) =
        ∫⁻ x, rel (hide l {i,j} G x) (seen l G x) * outflow γ b i j (move l i j) x ∂free n := by
      rw [← flux_outflow hba (move_meas l i j)]
      exact lintegral_congr fun x => lintegral_congr fun u => by
        congr 1; exact mul_comm _ _
    rw [he,← lintegral_add_left (hcm i j)]
    exact lintegral_mono fun x => error_point h hγ hg hA0 hA hl hG hij x
  have h2 : (∑ i, ∑ j ∈ Finset.Ioi i, flux γ b i j (error l G i j)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, charge l γ A G i j x ∂free n := by
    rw [← sum_ordered]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      h1 i j (Finset.mem_Ioi.mp hj).ne
  have h3 (i j : Idx n) : (∫⁻ x, charge l γ A G i j x ∂free n) =
      (∫⁻ x, fastRate l γ A i x * R j x ∂free n) + W * ∫⁻ x, T i j x ∂free n := by
    rw [← lintegral_const_mul _ (hT i j),← lintegral_add_left (hc1 i j)]
    rfl
  have hnear := near_total hl hK0 hK hG hB hB1 hGB hD hb hc
  change (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, T i j x ∂free n) ≤ _ at hnear
  have hsum := slow_total hl hG hB hB1 hGB hD hb
  change (∑ j, ∫⁻ x, R j x ∂free n) ≤ _ at hsum
  let F := ENNReal.ofReal (8*A*l^(γ/2-1)*Count n)
  have hfar : (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, fastRate l γ A i x * R j x ∂free n) ≤
      F * ENNReal.ofReal (2*D) := by
    calc _ ≤ ∑ i, ∑ j, ∫⁻ x, fastRate l γ A i x * R j x ∂free n :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = ∑ j, ∫⁻ x, (∑ i, fastRate l γ A i x) * R j x ∂free n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← lintegral_finsetSum _ fun i _ => hc1 i j]
          exact lintegral_congr fun x => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j, F * ∫⁻ x, R j x ∂free n := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← lintegral_const_mul _ (hR j)]
          refine lintegral_mono fun x => ?_
          rcases eq_or_ne (R j x) 0 with h0 | h0
          · dsimp only; rw [h0,mul_zero]; exact zero_le
          have hload : fastLoad l x ≤ 4*Count n := by
            rcases rel_ne h0 with h | h
            · exact hide_load hc {j} h
            · exact hide_load hc ∅ h
          exact mul_le_mul' (fastRate_sum hγ hg hA0 hl hload) le_rfl
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl hsum
  refine h2.trans ?_
  simp only [h3,Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add hfar (mul_le_mul' le_rfl hnear)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end KacRelaxation.Fast
