-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.NearTime
public import KacRelaxation.Proofs.CreateMain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Near

open Create
variable {n : ℕ} {γ A a m ρ : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ} {i j : Idx n}

lemma close_eq (ρ : ℝ) (v : Gas n) [Decidable (‖v 0 - v 1‖ < ρ)] :
    close ρ v = if ‖v 0 - v 1‖ < ρ then 1 else 0 := by
  unfold close
  by_cases h : ‖v 0 - v 1‖ < ρ
  · rw [ite_eq_left h,indicator_of_mem (show v ∈ {v : Gas n | ‖v 0 - v 1‖ < ρ} from h)]; rfl
  · rw [ite_eq_right h,indicator_of_notMem (show v ∉ {v : Gas n | ‖v 0 - v 1‖ < ρ} from h)]

lemma close_congr {v w : Gas n} (h : ‖v 0 - v 1‖ = ‖w 0 - w 1‖) : close ρ v = close ρ w := by
  classical
  rw [close_eq,close_eq,h]

/-- One pair in the generator of the indicator function. -/
def pairDrift (γ : ℝ) (b : Kernel) (ρ : ℝ) (i j : Idx n) (v : Gas n) : ℝ :=
  ∫ u, rate γ b (v i) (v j) u * (close ρ (changePair i j v u) - close ρ v) ∂angular

lemma pair_same (h0 : j ≠ 0) (h1 : i ≠ 0 ∨ j = 1) (h2 : i ≠ 1) (hij : i ≠ j)
    (h3 : i = 0 ∨ j ≠ 1) (v : Gas n) : pairDrift γ b ρ i j v = 0 := by
  unfold pairDrift
  rw [integral_congr_ae (g:=fun _ => (0:ℝ)) ?_,integral_zero]
  filter_upwards [angular_unit] with u hu
  have : close ρ (changePair i j v u) = close ρ v := by
    refine close_congr ?_
    rcases h1 with h1 | h1
    · have hj1 : j ≠ 1 := h3.resolve_left h1
      simp only [changePair]
      rw [Function.update_of_ne h0.symm,Function.update_of_ne h1.symm,
        Function.update_of_ne hj1.symm,Function.update_of_ne h2.symm]
    · subst h1
      have hi : i = 0 := h3.resolve_right (fun h => h rfl)
      subst hi
      simp only [changePair]
      rw [Function.update_of_ne h0.symm,Function.update_self,Function.update_self,pair_relative,
        norm_smul,hu,mul_one,norm_norm]
  rw [this,sub_self,mul_zero]

lemma rate_integrable (hb : Angular b) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (v w : V)
    {g : V → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    Integrable (fun u => rate γ b v w u * g u) angular := by
  let _ := angle_probability
  have hm : Measurable (fun u => rate γ b v w u) := by
    unfold rate
    exact measurable_const.mul (hb.1.comp fun s hs => angle_fixed_measurable _ hs)
  refine (integrable_const (‖v-w‖^γ*A*M)).mono' (hm.mul hg).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  have hθ : angle (v-w) u ∈ Icc (0:ℝ) π := ⟨angle_nonneg _ _,angle_le_pi _ _⟩
  have h0 := rate_nonneg hb γ v w u
  have h1 : rate γ b v w u ≤ ‖v-w‖^γ*A := mul_le_mul_of_nonneg_left (hA _ hθ) (by positivity)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
  exact mul_le_mul h1 (hM u) (abs_nonneg _) (h0.trans h1)

/-- A pair with one of the first two particles. -/
lemma pair_moves (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (hl : Lower b a m) (hρ : 0 < ρ)
    (hi : i = 0 ∨ i = 1) (h0 : j ≠ 0) (h1 : j ≠ 1) (v : Gas n) :
    pairDrift γ b ρ i j v ≤ 2*A*ρ^γ - lowRate a m*‖v i - v j‖^γ*close ρ v := by
  classical
  let _ := angle_probability
  let e : V := if i = 0 then v 1 else v 0
  let S := {u : V | ‖post (v i) (v j) u - e‖ < ρ}
  have hS : MeasurableSet S := by
    unfold S post
    exact measurableSet_lt (by fun_prop) measurable_const
  have hc (u : V) : close ρ (changePair i j v u) = S.indicator 1 u := by
    rw [close_eq]
    have hd : ‖changePair i j v u 0 - changePair i j v u 1‖ = ‖post (v i) (v j) u - e‖ := by
      unfold e changePair
      rcases hi with hi | hi
      · subst hi
        rw [Function.update_of_ne h0.symm,Function.update_self,Function.update_of_ne h1.symm,
          Function.update_of_ne Fin.zero_ne_one.symm,ite_eq_left rfl]
      · subst hi
        rw [Function.update_of_ne h0.symm,Function.update_of_ne Fin.zero_ne_one,
          Function.update_of_ne h1.symm,Function.update_self,ite_eq_right Fin.zero_ne_one.symm,
          norm_sub_rev]
    rw [hd]
    by_cases hu : ‖post (v i) (v j) u - e‖ < ρ
    · rw [ite_eq_left hu,indicator_of_mem (show u ∈ S from hu)]; rfl
    · rw [ite_eq_right hu,indicator_of_notMem (show u ∉ S from hu)]
  have m1 : Measurable (S.indicator (1 : V → ℝ)) := measurable_one.indicator hS
  have b1 (u : V) : |S.indicator (1 : V → ℝ) u| ≤ 1 := by
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]; simp
    · rw [indicator_of_notMem hu]; simp
  have i1 := rate_integrable (γ:=γ) hb hA (v i) (v j) m1 b1
  have i2 := rate_integrable (γ:=γ) hb hA (v i) (v j) (g:=fun _ => 1) measurable_const (M:=1) (by simp)
  simp only [mul_one] at i2
  unfold pairDrift
  simp only [hc,mul_sub]
  rw [integral_sub i1 (i2.mul_const _),integral_mul_const]
  have g1 : (∫ u, rate γ b (v i) (v j) u * S.indicator 1 u ∂angular) ≤ 2*A*ρ^γ := by
    have hn : 0 ≤ 2*A*ρ^γ := by positivity
    refine (ENNReal.ofReal_le_ofReal_iff hn).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun u =>
      mul_nonneg (rate_nonneg hb _ _ _ _) (indicator_nonneg (fun _ _ => zero_le_one) _))]
    refine (le_of_eq (lintegral_congr fun u => ?_)).trans (gain_bound h hγ hg hA0 hA hb hρ (v i) (v j) e)
    rw [ENNReal.ofReal_mul (rate_nonneg hb _ _ _ _)]
    congr 1
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu,indicator_of_mem hu]; simp
    · rw [indicator_of_notMem hu,indicator_of_notMem hu]; simp
  have g2 : lowRate a m*‖v i - v j‖^γ ≤ ∫ u, rate γ b (v i) (v j) u ∂angular := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u => rate_nonneg hb _ _ _ _)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun u => rate_nonneg hb _ _ _ _)]
    exact loss_bound h hγ hb hl (v i) (v j)
  have := mul_le_mul_of_nonneg_right g2 (close_range ρ v).1
  linarith

/-- The drift of the indicator function on the sphere. -/
lemma close_drift (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (hl : Lower b a m) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {R : ℝ} (hR : 1 ≤ R) {v : Gas n} (hE : energy v = 3*Count n) (hP : ∑ i, v i = 0) :
    gasGenerator γ b (close ρ) v ≤ 4*A*ρ^γ - lowRate a m/R^2*close ρ v +
      lowRate a m/R^2*(8*fourth v/R^2) := by
  classical
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  have hN1 : 0 < Count n-1 := by linarith
  have hlr := lowRate_pos hl
  let S := (Finset.univ.erase (0:Idx n)).erase 1
  let K := 2*A*ρ^γ
  have hK : 0 ≤ K := by positivity
  have hcr := close_range ρ v
  let X := ∑ j ∈ S, ‖v 0 - v j‖^γ
  -- the sum over all pairs
  have hsum : (∑ i, ∑ j ∈ Finset.Ioi i, pairDrift γ b ρ i j v) ≤
      2*(Count n-1)*K - lowRate a m*X*close ρ v := by
    have hterm (i j : Idx n) (hj : j ∈ Finset.Ioi i) : pairDrift γ b ρ i j v ≤
        (if i = 0 ∧ j ∈ S then K - lowRate a m*‖v 0 - v j‖^γ*close ρ v else 0) +
          if i = 1 ∧ j ∈ S then K else 0 := by
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hj0 : j ≠ 0 := fun h => absurd hij (by rw [h]; exact Fin.not_lt_zero i)
      by_cases hjS : j ∈ S
      · have hj1 : j ≠ 1 := (Finset.mem_erase.mp hjS).1
        by_cases hi0 : i = 0
        · subst hi0
          rw [ite_eq_left ⟨rfl,hjS⟩,ite_eq_right fun h => Fin.zero_ne_one h.1,add_zero]
          exact pair_moves h hγ hg hA0 hA hb hl hρ (Or.inl rfl) hj0 hj1 v
        by_cases hi1 : i = 1
        · subst hi1
          rw [ite_eq_right fun h => Fin.zero_ne_one h.1.symm,ite_eq_left ⟨rfl,hjS⟩,zero_add]
          have := pair_moves h hγ hg hA0 hA hb hl hρ (Or.inr rfl) hj0 hj1 v
          have h5 : 0 ≤ lowRate a m*‖v 1 - v j‖^γ*close ρ v :=
            mul_nonneg (by positivity) hcr.1
          linarith
        · rw [ite_eq_right fun h => hi0 h.1,ite_eq_right fun h => hi1 h.1,add_zero]
          exact (pair_same hj0 (Or.inl hi0) hi1 hij.ne (Or.inr hj1) v).le
      · have hj1 : j = 1 := by
          by_contra hne
          exact hjS (Finset.mem_erase.mpr ⟨hne,Finset.mem_erase.mpr ⟨hj0,Finset.mem_univ _⟩⟩)
        have hi0 : i = 0 := by
          subst hj1
          refine Fin.ext ?_
          have h6 : i.val < (1 : Idx n).val := hij
          have h7 : (1 : Idx n).val = 1 := by simp
          rw [h7] at h6
          simpa using Nat.lt_one_iff.mp h6
        rw [ite_eq_right fun h => hjS h.2,ite_eq_right fun h => hjS h.2,add_zero]
        have hi1 : i ≠ 1 := by rw [hi0]; exact Fin.zero_ne_one
        exact (pair_same hj0 (Or.inr hj1) hi1 hij.ne (Or.inl hi0) v).le
    have hpos1 (i j : Idx n) : 0 ≤ if i = 1 ∧ j ∈ S then K else 0 := by split <;> [exact hK; exact le_rfl]
    have hioi : ∀ j ∈ S, j ∈ Finset.Ioi (0:Idx n) := fun j hj =>
      Finset.mem_Ioi.mpr (Fin.pos_of_ne_zero (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1)
    have hcard : (S.card : ℝ) ≤ Count n-1 := by
      have h1 : S.card ≤ (Finset.univ.erase (0:Idx n)).card := Finset.card_erase_le
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h1
      have h2 : S.card ≤ n+1 := h1
      have h3 : (S.card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h2
      unfold Count; push_cast; linarith
    calc _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
          ((if i = 0 ∧ j ∈ S then K - lowRate a m*‖v 0 - v j‖^γ*close ρ v else 0) +
            if i = 1 ∧ j ∈ S then K else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm i j hj
      _ = (∑ i, ∑ j ∈ Finset.Ioi i, if i = 0 ∧ j ∈ S then K - lowRate a m*‖v 0 - v j‖^γ*close ρ v else 0) +
          ∑ i, ∑ j ∈ Finset.Ioi i, if i = 1 ∧ j ∈ S then K else 0 := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (∑ j ∈ S, (K - lowRate a m*‖v 0 - v j‖^γ*close ρ v)) + ∑ _j ∈ S, K := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [Finset.sum_eq_single (0:Idx n) (fun i _ hi => Finset.sum_eq_zero fun j _ => by
              rw [ite_eq_right fun h => hi h.1]) fun h => absurd (Finset.mem_univ _) h]
            simp only [true_and]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j
            rw [Finset.mem_filter]
            exact ⟨fun h => h.2,fun h => ⟨hioi j h,h⟩⟩
          · rw [Finset.sum_eq_single (1:Idx n) (fun i _ hi => Finset.sum_eq_zero fun j _ => by
              rw [ite_eq_right fun h => hi h.1]) fun h => absurd (Finset.mem_univ _) h]
            simp only [true_and]
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2)
              fun _ _ _ => hK
      _ ≤ _ := by
          rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
          have := mul_le_mul_of_nonneg_right hcard hK
          change _*K - lowRate a m*X*close ρ v + _*K ≤ _
          linarith
  have hgen : gasGenerator γ b (close ρ) v =
      (Count n-1)⁻¹*∑ i, ∑ j ∈ Finset.Ioi i, pairDrift γ b ρ i j v := rfl
  rw [hgen]
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hN1).le
  have e1 : (Count n-1)⁻¹*(2*(Count n-1)*K - lowRate a m*X*close ρ v) =
      2*K - lowRate a m*((Count n-1)⁻¹*X)*close ρ v := by field_simp
  rw [e1] at h1
  refine h1.trans ?_
  have hc0 : 0 < lowRate a m/R^2 := by positivity
  have h4 := fourth_nonneg v
  by_cases hv : ‖v 0 - v 1‖ < ρ
  · have hc1 : close ρ v = 1 := by rw [close_eq,ite_eq_left hv]
    rw [hc1]
    by_cases h5 : 8*fourth v ≤ R^2
    · have h6 := many_far hγ hg hR hρ1 hE hP hv h5
      have h7 : 1/R^2 ≤ (Count n-1)⁻¹*X := by
        rw [inv_mul_eq_div,le_div_iff₀ hN1]
        refine le_trans ?_ h6
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h8 := mul_le_mul_of_nonneg_left h7 hlr.le
      have h9 : 0 ≤ lowRate a m/R^2*(8*fourth v/R^2) := by positivity
      have e2 : lowRate a m*(1/R^2) = lowRate a m/R^2 := by ring
      unfold K
      linarith
    · have h7 : 1 ≤ 8*fourth v/R^2 := by
        rw [le_div_iff₀ (by positivity)]; linarith [not_le.mp h5]
      have h8 := mul_le_mul_of_nonneg_left h7 hc0.le
      have h9 : 0 ≤ lowRate a m*((Count n-1)⁻¹*X)*1 := by
        have : 0 ≤ X := Finset.sum_nonneg fun _ _ => rpow_nonneg (norm_nonneg _) _
        positivity
      unfold K
      linarith
  · have hc1 : close ρ v = 0 := by rw [close_eq,ite_eq_right hv]
    rw [hc1]
    have h9 : 0 ≤ lowRate a m/R^2*(8*fourth v/R^2) := by positivity
    unfold K
    linarith

end KacRelaxation.Near
