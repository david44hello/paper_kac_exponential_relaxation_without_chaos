-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma norm_rpow_twice {X : Type*} [NormedAddCommGroup X] (x : X) (k : ℝ) :
    ‖x‖ ^ (2 * k) = (‖x‖ ^ 2) ^ k := by
  rw [Real.rpow_mul (norm_nonneg x), Real.rpow_two]

theorem coord_integrable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure (Idx n → X)}
    {F : (Idx n → X) → ℝ} (hf : Density μ F) {E : ℝ} (he : ∀ᵐ v ∂μ, energy v = E)
    (i : Idx n) (k : ℝ) (hk : 0 ≤ k) :
    Integrable (fun v => ‖v i‖ ^ (2*k) * F v) μ := by
  have hF : Integrable F μ := by
    by_contra h
    have hz : (∫ v, F v ∂μ) = 0 := integral_undef h
    rw [hf.mass] at hz
    exact one_ne_zero hz
  refine (hF.const_mul (E ^ k)).mono' ?_ ?_
  · have hm : Measurable (fun v : Idx n → X => ‖v i‖ ^ (2 * k)) := by
      fun_prop
    exact (hm.mul hf.meas).aestronglyMeasurable
  · filter_upwards [he, hf.nonneg] with v hv hfv
    have hi : ‖v i‖ ^ 2 ≤ E := by
      rw [← hv]
      unfold energy
      exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hfv),
      norm_rpow_twice]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _) hi hk) hfv

theorem moment_tail {n : ℕ} {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure (Idx n → X)}
    {F : (Idx n → X) → ℝ} (hf : Density μ F) {E : ℝ} (he : ∀ᵐ v ∂μ, energy v = E)
    {k L : ℝ} (hk : 1 < k) (hL : 0 < L) :
    tailEnergy μ F L ≤ moment μ F k * L ^ (-(k-1)) := by
  have hInt := coord_integrable hf he 0 k (by linarith)
  have hsq : Integrable (fun v => ‖v 0‖ ^ 2 * F v) μ := by
    simpa only [norm_rpow_twice, Real.rpow_one] using
      (coord_integrable hf he 0 1 zero_le_one)
  let s : Set (Idx n → X) := {v | L ≤ ‖v 0‖ ^ 2}
  have hs : MeasurableSet s := by
    have hm : Measurable (fun v : Idx n → X => ‖v 0‖ ^ 2) := by
      fun_prop
    exact measurableSet_le measurable_const hm
  unfold tailEnergy moment
  rw [← integral_indicator hs, ← integral_mul_const]
  refine integral_mono_ae (hsq.indicator hs) (hInt.mul_const _) ?_
  filter_upwards [hf.nonneg] with v hv
  by_cases h : v ∈ s
  · rw [Set.indicator_of_mem h]
    change L ≤ ‖v 0‖ ^ 2 at h
    have hp : 0 < ‖v 0‖ ^ 2 := lt_of_lt_of_le hL h
    have hpow : L ^ (k - 1) ≤ (‖v 0‖ ^ 2) ^ (k - 1) :=
      Real.rpow_le_rpow hL.le h (sub_nonneg.mpr hk.le)
    have hx : (‖v 0‖ ^ 2) ^ (k - 1) * ‖v 0‖ ^ 2 = (‖v 0‖ ^ 2) ^ k := by
      simpa only [sub_add_cancel, Real.rpow_one] using
        (Real.rpow_add hp (k - 1) 1).symm
    rw [norm_rpow_twice, Real.rpow_neg hL.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    calc
      _ ≤ ‖v 0‖ ^ 2 * F v * (‖v 0‖ ^ 2) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hp.le hv)
      _ = (‖v 0‖ ^ 2) ^ k * F v := by
        rw [mul_comm (‖v 0‖ ^ 2 * F v), ← mul_assoc, hx]
  · rw [Set.indicator_of_notMem h]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hv)
      (Real.rpow_nonneg hL.le _)

end KacRelaxation
