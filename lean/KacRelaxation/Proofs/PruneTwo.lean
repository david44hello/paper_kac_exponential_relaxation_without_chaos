-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

private lemma shell_two {x : Gas 0} (hx : x ∈ shellSet 0) :
    x 0 + x 1 = 0 ∧ ‖x 0 - x 1‖ = √12 := by
  obtain ⟨he,hs⟩ := hx
  change (∑ i : Fin 2, x i) = 0 at hs
  rw [Fin.sum_univ_two] at hs
  refine ⟨hs,?_⟩
  change (∑ i : Fin 2, ‖x i‖^2) = 3*Count 0 at he
  rw [Fin.sum_univ_two] at he
  norm_num [Count] at he
  have hp := parallelogram_law_with_norm ℝ (x 0) (x 1)
  rw [hs, norm_zero] at hp
  calc
    _ = √(‖x 0 - x 1‖^2) := (sqrt_sq (norm_nonneg _)).symm
    _ = _ := congrArg Real.sqrt (by nlinarith)

private lemma two_change {x y : Gas 0} (hx : x ∈ shellSet 0) (hy : y ∈ shellSet 0) :
    changePair 0 1 x = changePair 0 1 y := by
  obtain ⟨hx1,hx2⟩ := shell_two hx
  obtain ⟨hy1,hy2⟩ := shell_two hy
  funext u k
  have hk : k = 0 ∨ k = 1 := by
    have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hk with rfl|rfl <;> simp [changePair,post,hx1,hx2,hy1,hy2]

theorem two_resample (h : CollisionGeometry) (x : Gas 0) (hx : x ∈ shellSet 0) :
    resample 0 1 x = πN 0 := by
  ext S hS
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have ht := h.uniform 0 0 1 Fin.zero_ne_one g hg
  have he : (∫⁻ v, ∫⁻ u, g (changePair 0 1 v u) ∂angular ∂πN 0) =
      ∫⁻ _v, ∫⁻ u, g (changePair 0 1 x u) ∂angular ∂πN 0 := by
    apply lintegral_congr_ae
    filter_upwards [gas_shell 0] with y hy
    rw [two_change (show y ∈ shellSet 0 from hy) hx]
  let _ := gas_probability 0
  rw [he,lintegral_const,measure_univ,mul_one,
    ← lintegral_map hg (change_meas _ _ _)] at ht
  simpa only [g,lintegral_indicator hS,setLIntegral_one,resample] using ht.symm

theorem gas_spread_two (h : CollisionGeometry) : GasSpread 0 := by
  let _ := gas_probability 0
  refine ⟨Unit,1,1,1/2,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro S hS _
  let F := fun (j : ℕ) (_ : Unit) (x : Gas 0) =>
    if j = 0 then S.indicator (fun _ => (1:ℝ≥0∞)) x else πN 0 S
  refine ⟨(),F,?_,?_,?_⟩
  · intro t x hx
    simp [F,hx]
  · intro j t x hx
    have hfast : x ∈ fastPair (Equiv.refl _) := by
      change (1:ℝ)/2 ≤ ‖x 0 - x 1‖
      rw [(shell_two hx).2]
      exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    refine ⟨Equiv.refl _,hfast,(),?_⟩
    change (∫⁻ y, F j () y ∂resample 0 1 x) ≤ _
    rw [two_resample h x hx]
    by_cases he : j = 0
    · simp [F,he,lintegral_indicator hS]
    · simp [F,he]
  · intro x _
    simp only [F, Nat.one_ne_zero, ↓reduceIte, one_mul,pow_one]
    have h₀ : 0 ≤ (πN 0).real S := measureReal_nonneg
    have h₁ : (πN 0).real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    have hr : (πN 0).real S ≤ (πN 0).real S ^ ((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (le_sqrt h₀ h₀).mpr (by nlinarith)
    exact (ENNReal.ofReal_toReal (measure_ne_top (πN 0) S)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hr)

end Shell

end KacRelaxation
