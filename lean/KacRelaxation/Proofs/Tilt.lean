-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Radial
public import KacRelaxation.Proofs.MixBasic
public import KacRelaxation.Proofs.MixGaussian
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

open ProbabilityTheory

private def centeredPDF (s x : ℝ) : ℝ :=
  (√(2 * π) * √s)⁻¹ * exp (-(x^2) / (2*s))

private theorem centeredPDF_nonneg (s x : ℝ) : 0 ≤ centeredPDF s x := by
  unfold centeredPDF
  positivity

private theorem centeredPDF_measurable (s : ℝ) :
    Measurable (fun x => ENNReal.ofReal (centeredPDF s x)) := by
  unfold centeredPDF
  fun_prop

private theorem gaussian_density (s : ℝ) (hs : 0 < s) :
    gaussianReal 0 s.toNNReal = law volume (centeredPDF s) := by
  have hv : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
  calc
    gaussianReal 0 s.toNNReal =
        volume.withDensity (gaussianPDF 0 s.toNNReal) := by
      apply gaussianReal_of_var_ne_zero
      exact hv
    _ = law volume (centeredPDF s) := by
      unfold law
      apply congrArg (fun f : ℝ → ℝ≥0∞ => volume.withDensity f)
      funext x
      change ENNReal.ofReal (gaussianPDFReal 0 s.toNNReal x) =
        ENNReal.ofReal (centeredPDF s x)
      apply congrArg ENNReal.ofReal
      simp only [gaussianPDFReal, centeredPDF, hcoe, sub_zero,
        Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity), neg_div] <;> ring

private theorem standard_density :
    stdGaussian ℝ = law volume (centeredPDF 1) := by
  rw [standard_real]
  simpa using gaussian_density 1 one_pos

private theorem tilt_identity (p : Temp) (x : ℝ) :
    (1-p.δ) * centeredPDF p.a x + p.δ * centeredPDF p.T x =
      centeredPDF 1 x * (exp (p.α*x^2) * p.w x) := by
  have ha :
      exp (-(x^2) / (2*p.a)) =
        exp (-(x^2) / (2*1)) * exp (p.α*x^2) * exp (-p.B*x^2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold α B
    ring
  have hT :
      exp (-(x^2) / (2*p.T)) =
        exp (-(x^2) / (2*1)) * exp (p.α*x^2) := by
    rw [← Real.exp_add]
    congr 1
    unfold α
    ring
  unfold centeredPDF w A d
  rw [ha, hT, Real.sqrt_one]
  simp only [mul_inv_rev, div_eq_mul_inv, inv_one]
  ring

private theorem density_product {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (volume.withDensity f).withDensity g =
      volume.withDensity (fun x => f x * g x) := by
  first
  | symm
    apply withDensity_mul
  | apply withDensity_mul
  all_goals assumption

private theorem tilt_formula (p : Temp) (ha : 0 < p.a) (hT : 0 < p.T)
    (hd : 0 ≤ 1-p.δ) :
    p.mix = law (stdGaussian ℝ) (fun x => exp (p.α*x^2) * p.w x) := by
  have hr : Measurable (fun x : ℝ =>
      ENNReal.ofReal (exp (p.α*x^2) * p.w x)) := by
    unfold w
    fun_prop
  have hfa := centeredPDF_measurable p.a
  have hfT := centeredPDF_measurable p.T
  have hcf : Measurable (fun x : ℝ =>
      ENNReal.ofReal (1-p.δ) * ENNReal.ofReal (centeredPDF p.a x)) :=
    measurable_const.mul hfa
  rw [mix, normal_law _ ha, normal_law _ hT,
    gaussian_density _ ha, gaussian_density _ hT, standard_density]
  unfold law
  rw [density_product (centeredPDF_measurable 1) hr]
  apply Measure.ext
  intro s hs
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hs]
  rw [← lintegral_const_mul _ hfa, ← lintegral_const_mul _ hfT,
    ← lintegral_add_left hcf]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul p.hot.le,
    ← ENNReal.ofReal_add (mul_nonneg hd (centeredPDF_nonneg p.a x))
      (mul_nonneg p.hot.le (centeredPDF_nonneg p.T x)),
    tilt_identity p x, ENNReal.ofReal_mul (centeredPDF_nonneg 1 x)]

private theorem mix_probability (p : Temp) (ha : 0 < p.a) (hT : 0 < p.T)
    (hd : 0 ≤ 1-p.δ) : IsProbabilityMeasure p.mix := by
  constructor
  simp only [mix, normal_law _ ha, normal_law _ hT,
    Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hd p.hot.le, sub_add_cancel, ENNReal.ofReal_one]

theorem gaussian_tilt (p : Temp) : GaussianTilt p.mix p.w p.α := by
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hd : 0 ≤ 1-p.δ := by linarith [p.small]
  refine ⟨?_, ?_, ?_, ?_, mix_probability p ha hT hd, tilt_formula p ha hT hd⟩
  · unfold w
    fun_prop
  · intro x
    exact lt_of_lt_of_le (w_bounds p x).1 (w_bounds p x).2.1
  · exact ⟨2, fun x => (w_bounds p x).2.2.1⟩
  · unfold α
    exact sub_lt_self _ (by positivity)

theorem mix_second (p : Temp) : (∫ x, x^2 ∂p.mix) = 1 := by
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hd : 0 ≤ 1-p.δ := by linarith [p.small]
  obtain ⟨ia, ea⟩ := normal_second p.a ha
  obtain ⟨iT, eT⟩ := normal_second p.T hT
  have ia' : Integrable (fun x : ℝ => x^2)
      (ENNReal.ofReal (1-p.δ) • normal p.a) := by
    apply ia.smul_measure
    simp
  have iT' : Integrable (fun x : ℝ => x^2)
      (ENNReal.ofReal p.δ • normal p.T) := by
    apply iT.smul_measure
    simp
  rw [mix, integral_add_measure ia' iT', integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal p.hot.le, ea, eT]
  simpa only [smul_eq_mul] using p.unit

end Temp

end KacRelaxation
