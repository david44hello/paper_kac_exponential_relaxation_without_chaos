-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Jump
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem mean_order {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f μ) (hj : Integrable g μ)
    (h : ∀ φ, Test φ → meanTest μ f φ ≤ meanTest μ g φ) :
    ∀ᵐ x ∂μ, f x ≤ g x := by
  let s : Set Ω := {x | g x < f x}
  have hs : MeasurableSet s := measurableSet_lt hg hf
  let φ : Ω → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hp : Test φ := by
    refine ⟨measurable_const.indicator hs, ?_⟩
    intro x
    by_cases hx : x ∈ s <;> simp [φ, hx]
  have hmean (u : Ω → ℝ) :
      meanTest μ u φ = ∫ x, s.indicator u x ∂μ := by
    unfold meanTest
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [φ, hx]
  have htest := h φ hp
  rw [hmean f, hmean g] at htest
  have hd : Integrable (fun x => s.indicator f x - s.indicator g x) μ :=
    (hi.indicator hs).sub (hj.indicator hs)
  have hnn : ∀ x, 0 ≤ s.indicator f x - s.indicator g x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact sub_nonneg.mpr (le_of_lt (show g x < f x from hx))
    · simp [hx]
  have hz : (∫ x, s.indicator f x - s.indicator g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [integral_sub (hi.indicator hs) (hj.indicator hs)]
    exact sub_nonpos.mpr htest
  have heq :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hnn) hd).mp hz
  filter_upwards [heq] with x hx
  change s.indicator f x - s.indicator g x = 0 at hx
  apply le_of_not_gt
  intro hlt
  have hmem : x ∈ s := hlt
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hx
  exact (ne_of_gt hlt) (sub_eq_zero.mp hx)

theorem mean_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f φ : Ω → ℝ} (hf : Density μ f) (hp : Test φ) :
    0 ≤ meanTest μ f φ ∧ meanTest μ f φ ≤ 1 ∧
    Integrable (fun x => φ x * f x) μ := by
  have hfi : Integrable f μ := density_integrable hf
  have hbound : ∀ᵐ x ∂μ, 0 ≤ φ x * f x ∧ φ x * f x ≤ f x := by
    filter_upwards [hf.nonneg] with x hx
    exact ⟨mul_nonneg (hp.2 x).1 hx,
      mul_le_of_le_one_left hx (hp.2 x).2⟩
  have hi : Integrable (fun x => φ x * f x) μ := by
    refine hfi.mono' (hp.1.mul hf.meas).aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    change ‖φ x * f x‖ ≤ f x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  unfold meanTest
  refine ⟨?_, ?_, hi⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hbound] with x hx
    exact hx.1
  · calc
      (∫ x, φ x * f x ∂μ) ≤ ∫ x, f x ∂μ := by
        apply integral_mono_ae hi hfi
        filter_upwards [hbound] with x hx
        exact hx.2
      _ = 1 := hf.mass

end KacRelaxation
