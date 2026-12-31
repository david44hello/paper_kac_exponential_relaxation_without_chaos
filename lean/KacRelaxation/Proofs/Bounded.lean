-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Part.integrable {f : Ω → ℝ} (hf : Part μ f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.bdd
  refine (integrable_const (μ := μ) B).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [hf.nonneg, hB] with x hx hxB
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact hxB

theorem Part.comp {f : Ω → ℝ} (hf : Part μ f) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    Integrable (fun x => g (f x)) μ := by
  obtain ⟨B, hB⟩ := hf.bdd
  have hgc : ContinuousOn g (Icc (0 : ℝ) B) :=
    hg.mono (fun _ hx => hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hmax : Continuous (fun t : ℝ => max t 0) :=
    continuous_id.max continuous_const
  have hcont : Continuous (fun t : ℝ => g (max t 0)) :=
    hg.comp_continuous hmax (fun t => le_max_right t 0)
  have hi : Integrable (fun x => g (max (f x) 0)) μ := by
    refine (integrable_const (μ := μ) C).mono'
      (hcont.measurable.comp hf.meas).aestronglyMeasurable ?_
    filter_upwards [hf.nonneg, hB] with x hx hxB
    change ‖g (max (f x) 0)‖ ≤ C
    rw [max_eq_left hx]
    exact hC (f x) ⟨hx, hxB⟩
  apply hi.congr
  filter_upwards [hf.nonneg] with x hx
  exact congrArg g (max_eq_left hx)

theorem Part.add {f g : Ω → ℝ} (hf : Part μ f) (hg : Part μ g) :
    Part μ (fun x => f x + g x) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨B, hB⟩ := hg.bdd
  refine ⟨hf.meas.add hg.meas, ?_, ?_⟩
  · filter_upwards [hf.nonneg, hg.nonneg] with x hfx hgx
    exact add_nonneg hfx hgx
  · refine ⟨A + B, ?_⟩
    filter_upwards [hA, hB] with x hxA hxB
    exact add_le_add hxA hxB

theorem Part.sum {ι : Type*} (s : Finset ι) (y : ι → Ω → ℝ)
    (hy : ∀ i ∈ s, Part μ (y i)) : Part μ (fun x => ∑ i ∈ s, y i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨measurable_const, ?_, ?_⟩
    · exact ae_of_all μ (fun _ => le_rfl)
    · exact ⟨0, ae_of_all μ (fun _ => le_rfl)⟩
  | @insert i s hi ih =>
    have h₁ : Part μ (y i) := hy i (by simp)
    have h₂ : Part μ (fun x => ∑ j ∈ s, y j x) :=
      ih (fun j hj => hy j (by simp [hj]))
    simpa only [Finset.sum_insert hi] using h₁.add h₂

theorem Part.scale {f : Ω → ℝ} (hf : Part μ f) {r : ℝ} (hr : 0 ≤ r) :
    Part μ (fun x => r * f x) := by
  obtain ⟨B, hB⟩ := hf.bdd
  refine ⟨measurable_const.mul hf.meas, ?_, ?_⟩
  · filter_upwards [hf.nonneg] with x hx
    exact mul_nonneg hr hx
  · refine ⟨r * B, ?_⟩
    filter_upwards [hB] with x hx
    exact mul_le_mul_of_nonneg_left hx hr

theorem int_eta {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) :
    (∫ x, eta (f x) ∂μ) = H μ f := by
  have hp : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hlog : Integrable (fun x => f x * log (f x)) μ :=
    hp.comp (g := fun t => t * log t) Real.continuous_mul_log.continuousOn
  have hsub : Integrable (fun x => f x * log (f x) - f x) μ :=
    hlog.sub hp.integrable
  unfold eta H
  rw [integral_add hsub (integrable_const (1 : ℝ)),
    integral_sub hlog hp.integrable, hf.mass]
  simp [integral_const]

end Tightening

end KacRelaxation
