-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastTotal

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ A D S₀ c : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j : Idx n}

/-- The rate at which the particle i leaves the band, for a given state. -/
def escape (γ : ℝ) (b : Kernel) (l L : ℝ) (i : Idx n) (x : Gas n) : ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.erase i, outflow γ b i j (fall l L i j) x

lemma escape_meas (hb : Angular b) (γ l L : ℝ) (i : Idx n) : Measurable (escape γ b l L i) :=
  Finset.measurable_fun_sum _ fun j _ => outflow_meas hb (fall_meas l L i j)

/-- Lower bound for the rate of one pair, as in `rate_low`. -/
def Escapes (γ : ℝ) (b : Kernel) (l L c : ℝ) : Prop :=
  ∀ (n : ℕ) (i j : Idx n), i ≠ j → ∀ x : Gas n, l < ‖x i‖^2 → ‖x i‖^2 ≤ L → ‖x j‖^2 ≤ 8 →
    ENNReal.ofReal c ≤ outflow γ b i j (fall l L i j) x

lemma few_above {s M : ℝ} (hs : 0 < s) (x : Gas n) (U : Finset (Idx n))
    (hU : ∀ i ∈ U, s ≤ ‖x i‖^2) (hx : (∑ i ∈ U, ‖x i‖^2) ≤ M) : (U.card : ℝ) ≤ M/s := by
  rw [le_div_iff₀ hs]
  calc (U.card : ℝ)*s = ∑ i ∈ U, s := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum hU).trans hx

/-- For each state with bounded energy a particle in the band has enough slow partners. -/
lemma escape_state (he : Escapes γ b l L c) (hc : 0 ≤ c) (hl : 8 ≤ l) (x : Gas n)
    (hx : energy x ≤ 4*Count n) :
    band l L i x * ENNReal.ofReal (c*Count n/4) ≤ escape γ b l L i x := by
  by_cases hi : l < ‖x i‖^2 ∧ ‖x i‖^2 ≤ L
  swap
  · have : band l L i x = 0 := ite_eq_right hi
    rw [this,zero_mul]; exact zero_le
  have hband : band l L i x = 1 := ite_eq_left hi
  rw [hband,one_mul]
  let U := Finset.univ.filter fun j : Idx n => 8 < ‖x j‖^2
  have hU : (U.card : ℝ) ≤ 4*Count n/8 := few_above (by norm_num) x U
    (fun j hj => (Finset.mem_filter.mp hj).2.le)
    ((Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _).trans hx)
  have hcard : (Uᶜ.card : ℝ) = Count n - U.card := by
    rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub]
    exact (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  have hsub : Uᶜ ⊆ Finset.univ.erase i := fun j hj => by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [hi.1]⟩)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  calc ENNReal.ofReal (c*Count n/4) ≤ ENNReal.ofReal (Uᶜ.card*c) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hcard]
        have : Count n/4 ≤ Count n - U.card := by
          have : 0 ≤ Count n := by unfold Count; positivity
          linarith
        nlinarith
    _ = ∑ j ∈ Uᶜ, ENNReal.ofReal c := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
        have h8 : ‖x j‖^2 ≤ 8 := by
          by_contra hn
          exact (Finset.mem_compl.mp hj)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_le.mp hn⟩)
        exact he n i j (Finset.ne_of_mem_erase (hsub hj)).symm x hi.1 hi.2 h8

/-- The same in the mean over independent slow partners, for given fast data. -/
lemma escape_mean (hb : Angular b) (he : Escapes γ b l L c) (hc : 0 ≤ c) (hl : 48 ≤ l) (x : Gas n)
    (hx : fastLoad l (Function.update x i 0) ≤ 4*Count n) :
    band l L i x * (ENNReal.ofReal (c*Count n/4) * normal (slow 8)) ≤
      seen l (escape γ b l L i) x := by
  have hl0 : 0 < l := by linarith
  let _ := slow_probability hl0
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  by_cases hi : l < ‖x i‖^2 ∧ ‖x i‖^2 ≤ L
  swap
  · have : band l L i x = 0 := ite_eq_right hi
    rw [this,zero_mul]; exact zero_le
  have hband : band l L i x = 1 := ite_eq_left hi
  rw [hband,one_mul]
  let U := (Finset.univ.erase i).filter fun j : Idx n => ¬ l < ‖x j‖^2
  let F := (Finset.univ.erase i).filter fun j : Idx n => l < ‖x j‖^2
  have hF : (F.card : ℝ) ≤ 4*Count n/48 := by
    refine few_above (s:=48) (by norm_num) x F
      (fun j hj => hl.trans (Finset.mem_filter.mp hj).2.le) (le_trans ?_ hx)
    unfold fastLoad
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ F)]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun j _ => by
      split
      · exact sq_nonneg _
      · exact le_rfl)
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Finset.mem_filter.mp hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase h1.1),ite_eq_left h1.2]
  have hcard : (F.card : ℝ) + U.card = Count n - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=Finset.univ.erase i)
      (fun j : Idx n => l < ‖x j‖^2)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at h1
    have h2 : F.card + U.card = n+1 := h1
    have h3 : (F.card : ℝ) + U.card = n+1 := by exact_mod_cast h2
    rw [h3]; unfold Count; push_cast; ring
  have hU : Count n/4 ≤ U.card := by linarith
  have hsub : U ⊆ Finset.univ.erase i := Finset.filter_subset _ _
  have hprob : normal (slow 8) ≤ slowLaw l (slow 8) := by
    unfold slowLaw
    rw [ProbabilityTheory.cond_apply (slow_meas l),inter_eq_right.mpr
      (show slow 8 ⊆ slow l from fun z hz => le_trans (show ‖z‖^2 ≤ 8 from hz) (by linarith))]
    refine le_mul_of_one_le_left zero_le ?_
    exact ENNReal.one_le_inv.mpr prob_le_one
  rw [seen_mean hl0 (escape_meas hb γ l L i)]
  have hone (j : Idx n) (hj : j ∈ U) : ENNReal.ofReal c * normal (slow 8) ≤
      ∫⁻ z, outflow γ b i j (fall l L i j) (mix l x z) ∂slowGas n l := by
    have h1 := Finset.mem_filter.mp hj
    have hji := Finset.ne_of_mem_erase h1.1
    let E := {z : Gas n | z j ∈ slow 8}
    have hE : MeasurableSet E := (slow_meas 8).preimage (measurable_pi_apply j)
    have hEp : slowGas n l E = slowLaw l (slow 8) := by
      have := (measurePreserving_eval (fun _ : Idx n => slowLaw l) j).measure_preimage
        (slow_meas 8).nullMeasurableSet
      exact this
    calc ENNReal.ofReal c * normal (slow 8) ≤ ENNReal.ofReal c * slowGas n l E := by
          rw [hEp]; exact mul_le_mul' le_rfl hprob
      _ = ∫⁻ z, E.indicator (fun _ => ENNReal.ofReal c) z ∂slowGas n l :=
          (lintegral_indicator_const hE _).symm
      _ ≤ _ := lintegral_mono fun z => by
          by_cases hz : z ∈ E
          swap
          · rw [indicator_of_notMem hz]; exact zero_le
          rw [indicator_of_mem hz]
          have m1 : mix l x z i = x i := pick_fast hi.1 _
          have m2 : mix l x z j = z j := pick_slow h1.2 _
          exact he n i j hji.symm _ (by rw [m1]; exact hi.1) (by rw [m1]; exact hi.2)
            (by rw [m2]; exact hz)
  have hm (j : Idx n) : Measurable (fun z => outflow γ b i j (fall l L i j) (mix l x z)) :=
    (outflow_meas hb (fall_meas l L i j)).comp (mix_right l x)
  calc _ ≤ ENNReal.ofReal (U.card*c) * normal (slow 8) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith
    _ = ∑ j ∈ U, ENNReal.ofReal c * normal (slow 8) := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast,mul_assoc]
    _ ≤ ∑ j ∈ U, ∫⁻ z, outflow γ b i j (fall l L i j) (mix l x z) ∂slowGas n l :=
        Finset.sum_le_sum hone
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∫⁻ z, outflow γ b i j (fall l L i j) (mix l x z) ∂slowGas n l :=
        Finset.sum_le_sum_of_subset hsub
    _ = _ := (lintegral_finsetSum _ fun j _ => hm j).symm

lemma fall_le (l L : ℝ) (i j : Idx n) (x y : Gas n) : fall l L i j x y ≤ band l L i x := by
  by_cases h : falls l L i j x y
  · rw [fall_one h]
    exact (ite_eq_left h.1 : band l L i x = 1).ge
  · rw [fall_zero h]; exact zero_le

/-- Upper bound for the rate at which a particle leaves the band. -/
lemma escape_upper (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A)
    (hl : 0 < l) (hL : L ≤ 2*l) (x : Gas n) :
    escape γ b l L i x ≤ band l L i x * ENNReal.ofReal (4*A*l^(γ/2)*Count n) := by
  by_cases hi : l < ‖x i‖^2 ∧ ‖x i‖^2 ≤ L
  swap
  · have h0 : band l L i x = 0 := ite_eq_right hi
    have : escape γ b l L i x = 0 := Finset.sum_eq_zero fun j _ => by
      unfold outflow
      rw [lintegral_congr (g:=fun _ => 0) fun u => ?_,lintegral_zero]
      have := fall_le l L i j x (changePair i j x u)
      rw [h0] at this
      rw [le_antisymm this zero_le,mul_zero]
    rw [this]; exact zero_le
  have hband : band l L i x = 1 := ite_eq_left hi
  rw [hband,one_mul]
  have hone (j : Idx n) : outflow γ b i j (fall l L i j) x ≤ ENNReal.ofReal (4*A*l^(γ/2)) := by
    by_cases hj : ‖x j‖^2 ≤ l
    · refine (outflow_le hA (fun y z => (fall_le l L i j y z).trans (by
        unfold band; split <;> simp)) x).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := parallelogram_law_with_norm ℝ (x i) (x j)
      have h2 : ‖x i - x j‖^2 ≤ 16*l := by nlinarith [sq_nonneg ‖x i + x j‖,hi.2]
      have h3 : ‖x i - x j‖^γ = (‖x i - x j‖^2)^(γ/2) := by
        rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have h4 : (16:ℝ)^(γ/2) ≤ 4 := by
        have : (16:ℝ)^(γ/2) = 4^γ := by
          rw [show (16:ℝ) = 4^(2:ℝ) by norm_num,← rpow_mul (by norm_num)]; congr 1; ring
        rw [this]
        simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hg
      have h5 : ‖x i - x j‖^γ ≤ 4*l^(γ/2) := by
        rw [h3]
        refine (rpow_le_rpow (sq_nonneg _) h2 (by linarith)).trans ?_
        rw [mul_rpow (by norm_num) hl.le]
        exact mul_le_mul_of_nonneg_right h4 (rpow_nonneg hl.le _)
      have := mul_le_mul_of_nonneg_right h5 hA0
      linarith
    · have : outflow γ b i j (fall l L i j) x = 0 := by
        unfold outflow
        rw [lintegral_congr (g:=fun _ => 0) fun u => ?_,lintegral_zero]
        rw [fall_zero fun h => hj h.2.1,mul_zero]
      rw [this]; exact zero_le
  refine (Finset.sum_le_sum fun j _ => hone j).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (((Finset.univ.erase i : Finset (Idx n)).card : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (Count n) := by
    unfold Count
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (mul_le_mul' hcard le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by unfold Count; positivity)]
  congr 1; ring

end KacRelaxation.Fast
