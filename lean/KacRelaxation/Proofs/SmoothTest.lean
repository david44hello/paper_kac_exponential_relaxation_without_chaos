-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem log_test {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hm : Measurable f) {ε B : ℝ} (he : 0 < ε) (hb : 0 < B) :
    0 < logRange ε B ∧ Test (logTest ε B f) ∧
    ∀ x, 0 ≤ f x → f x ≤ B →
      logRange ε B * logTest ε B f x = log (f x + ε) - log ε := by
  have hr : 0 < logRange ε B := by
    unfold logRange
    exact sub_pos.mpr (Real.log_lt_log he (by linarith))
  refine ⟨hr, ⟨?_, ?_⟩, ?_⟩
  · unfold logTest
    fun_prop
  · intro x
    have hlo : ε ≤ min B (max (f x) 0) + ε :=
      le_add_of_nonneg_left (le_min hb.le (le_max_right _ _))
    have hhi : min B (max (f x) 0) + ε ≤ B + ε :=
      add_le_add (min_le_left _ _) le_rfl
    unfold logTest
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log he hlo)) hr.le, ?_⟩
    rw [div_le_iff₀ hr, one_mul]
    unfold logRange
    exact sub_le_sub (Real.log_le_log (he.trans_le hlo) hhi) le_rfl
  · intro x hx hxB
    unfold logTest
    rw [max_eq_left hx, min_eq_right hxB, mul_comm, div_mul_cancel₀ _ hr.ne']

private lemma smooth_lower_bound {x : ℝ} (hx : 0 < x) :
    x - 1 ≤ x * log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h'
  linarith

theorem smooth_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Density μ f) (hB : Bdd μ f)
    {ε : ℝ} (he : 0 < ε) : 0 ≤ smoothH μ ε f := by
  unfold smoothH
  by_cases hi : Integrable (fun x => (f x + ε) * log (f x + ε)) μ
  · have hfint := density_integrable hf
    have hlow : Integrable (fun x => f x - 1) μ :=
      hfint.sub (integrable_const (1 : ℝ))
    have hz : (∫ x, f x - 1 ∂μ) = 0 := by
      rw [integral_sub hfint (integrable_const (1 : ℝ)), hf.mass]
      simp
    calc
      0 = (∫ x, f x - 1 ∂μ) := hz.symm
      _ ≤ ∫ x, (f x + ε) * log (f x + ε) ∂μ := by
        apply integral_mono_ae hlow hi
        filter_upwards [hf.nonneg] with x hx
        exact le_trans (by linarith : f x - 1 ≤ f x + ε - 1)
          (smooth_lower_bound (add_pos_of_nonneg_of_pos hx he))
  · exact (integral_undef hi).ge

end KacRelaxation
