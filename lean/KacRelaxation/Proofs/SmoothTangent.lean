-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma smooth_tangent_scalar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (log a + 1) * (b - a) ≤ b * log b - a * log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul (a / b) 1 b, div_mul_cancel₀ _ hb.ne', one_mul] at h'
  linarith only [h']

private lemma smooth_tangent_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {ε B : ℝ}
    (he : 0 < ε) (hf : Density μ f) (hb : ∀ᵐ x ∂μ, f x ≤ B) :
    Integrable (fun x => (f x + ε) * log (f x + ε)) μ := by
  have hm : Measurable (fun x => f x + ε) := hf.meas.add measurable_const
  refine (integrable_const (μ := μ)
    ((B + ε) * (|log ε| + |log (B + ε)|))).mono'
      (hm.mul hm.log).aestronglyMeasurable ?_
  filter_upwards [hf.nonneg, hb] with x hx hxb
  have hlo : ε ≤ f x + ε := le_add_of_nonneg_left hx
  have hhi : f x + ε ≤ B + ε := add_le_add_left hxb ε
  have hpos : 0 < f x + ε := lt_of_lt_of_le he hlo
  have hloglo := Real.log_le_log he hlo
  have hloghi := Real.log_le_log hpos hhi
  have habs : |log (f x + ε)| ≤ |log ε| + |log (B + ε)| := by
    apply abs_le.mpr
    constructor
    · linarith only [hloglo, neg_abs_le (log ε), abs_nonneg (log (B + ε))]
    · linarith only [hloghi, le_abs_self (log (B + ε)), abs_nonneg (log ε)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_mul hhi habs (abs_nonneg _) (hpos.le.trans hhi)

private lemma smooth_tangent_test_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f φ : Ω → ℝ} (hf : Density μ f) (hp : Test φ) :
    Integrable (fun x => φ x * f x) μ := by
  refine (density_integrable hf).mono' (hp.1.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [hf.nonneg] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.2 x).1 hx)]
  exact mul_le_of_le_one_left hx (hp.2 x).2

theorem smooth_tangent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {ε B : ℝ} (he : 0 < ε)
    (hf : Density μ f) (hg : Density μ g) (hbf : ∀ᵐ x ∂μ, f x ≤ B)
    (hbg : ∀ᵐ x ∂μ, g x ≤ B) {φ : Ω → ℝ} (hp : Test φ)
    (hlog : ∀ᵐ x ∂μ, logRange ε B * φ x = log (f x + ε) - log ε) :
    logRange ε B * (meanTest μ g φ - meanTest μ f φ) ≤
      smoothH μ ε g - smoothH μ ε f := by
  have hif := density_integrable hf
  have hig := density_integrable hg
  have hsf := smooth_tangent_integrable he hf hbf
  have hsg := smooth_tangent_integrable he hg hbg
  have hpf := smooth_tangent_test_integrable hf hp
  have hpg := smooth_tangent_test_integrable hg hp
  have hA : Integrable
      (fun x => logRange ε B * (φ x * g x - φ x * f x)) μ :=
    (hpg.sub hpf).const_mul (logRange ε B)
  have hC : Integrable (fun x => (log ε + 1) * (g x - f x)) μ :=
    (hig.sub hif).const_mul (log ε + 1)
  have hpoint : ∀ᵐ x ∂μ,
      logRange ε B * (φ x * g x - φ x * f x) +
        (log ε + 1) * (g x - f x) ≤
      (g x + ε) * log (g x + ε) - (f x + ε) * log (f x + ε) := by
    filter_upwards [hf.nonneg, hg.nonneg, hlog] with x hfx hgx hl
    have hfp : 0 < f x + ε := add_pos_of_nonneg_of_pos hfx he
    have hgp : 0 < g x + ε := add_pos_of_nonneg_of_pos hgx he
    calc
      _ = (log (f x + ε) + 1) * ((g x + ε) - (f x + ε)) := by
        rw [show log (f x + ε) = logRange ε B * φ x + log ε from
          (eq_sub_iff_add_eq.mp hl).symm]
        ring
      _ ≤ _ := smooth_tangent_scalar hfp hgp
  unfold meanTest smoothH
  calc
    _ = ∫ x, logRange ε B * (φ x * g x - φ x * f x) +
          (log ε + 1) * (g x - f x) ∂μ := by
      rw [integral_add hA hC, integral_const_mul, integral_const_mul,
        integral_sub hpg hpf, integral_sub hig hif, hg.mass, hf.mass,
        sub_self, mul_zero, add_zero]
    _ ≤ ∫ x, (g x + ε) * log (g x + ε) -
          (f x + ε) * log (f x + ε) ∂μ :=
      integral_mono_ae (hA.add hC) (hsg.sub hsf) hpoint
    _ = _ := integral_sub hsg hsf

end KacRelaxation
