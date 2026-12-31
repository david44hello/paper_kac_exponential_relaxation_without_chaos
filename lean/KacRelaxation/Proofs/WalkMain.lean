-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Linear

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

private theorem mask_estimate : MaskEstimate := by
  let _ := angleLaw_probability
  intro u b hu S hS
  let g := S.indicator u
  let z := Sᶜ.indicator u
  have boxed (A : Set ℝ) (hA : MeasurableSet A) : Boxed (A.indicator u) b := by
    refine ⟨hu.meas.indicator hA, fun x => ?_⟩
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact hu.bound _
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, (hu.bound x).1.trans (hu.bound x).2⟩
  have hg : Boxed g b := boxed S hS
  have hz : Boxed z b := boxed _ hS.compl
  let m := ∫ x, u x ∂angleLaw
  let a := ∫ x, g x ∂angleLaw
  let c := ∫ x, z x ∂angleLaw
  have ha : 0 ≤ a := hg.mean.1
  have hc : 0 ≤ c := hz.mean.1
  have hm : m = a + c := by
    unfold m a c
    rw [← integral_add hg.integrable hz.integrable]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [g,z,hx])
  have he : H angleLaw u = H angleLaw g + H angleLaw z := by
    unfold H
    rw [← integral_add hg.entropy hz.entropy]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ S <;> simp [g,z,hx])
  have hj : c * log c ≤ H angleLaw z :=
    convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
      (hz.part angleLaw).nonneg hz.integrable hz.entropy
  change H angleLaw g - a * log a ≤ H angleLaw u - m * log m + m
  have h0 : 0 ≤ m := hu.mean.1
  rcases h0.eq_or_lt with h|h
  · have h₁ : a = 0 := by linarith
    have h₂ : c = 0 := by linarith
    rw [h₂, zero_mul] at hj
    rw [h₁, ← h, he]
    linarith
  have h₁ := Tightening.eta_tangent ha (log m)
  have h₂ := Tightening.eta_tangent hc (log m)
  rw [exp_log h, Tightening.eta] at h₁ h₂
  linarith only [he, hm, hj, h₁,h₂, congrArg (· * log m) hm]

/-- Theorem 2.1. Given WalkInputs, N ≥ 3, K ≥ 0 and L ≥ 8, for measurable probability densities invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_linear (hi : WalkInputs) : WalkLinear :=
  linear_step hi mask_estimate

/-- Corollary 2.2. Given WalkInputs, real k > 1, N ≥ 2 and K ≥ 0, for measurable probability densities invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_power (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkPower k :=
  all_powers (walk_linear hi) hk

/-- Theorem 2.3. Given WalkInputs, real k > 1, K ≥ 0 and N ≥ 2, for t > 0 along integral walk solutions. These are measurable probability densities at every nonnegative time satisfying the forward equation against all bounded measurable tests, with initial density invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_relaxation (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkDecay k :=
  decay_from_linear hk (walk_linear hi)

end KacRelaxation.Sphere
