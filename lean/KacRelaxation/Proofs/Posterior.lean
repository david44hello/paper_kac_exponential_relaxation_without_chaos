-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

open ProbabilityTheory

private def centeredDensity (s x : ℝ) : ℝ :=
  (√(2 * π * s))⁻¹ * exp (-(x ^ 2) / (2 * s))

private lemma centeredDensity_nonneg (s x : ℝ) :
    0 ≤ centeredDensity s x := by
  unfold centeredDensity
  positivity

private lemma centeredDensity_measurable (s : ℝ) :
    Measurable (fun x => ENNReal.ofReal (centeredDensity s x)) := by
  have hc : Continuous (centeredDensity s) := by
    unfold centeredDensity
    simp only [div_eq_mul_inv]
    fun_prop
  exact hc.measurable.ennreal_ofReal

private lemma scaled_centeredDensity (r s x : ℝ) :
    r * centeredDensity s x =
      r / √s * ((√(2 * π))⁻¹ * exp (-(x ^ 2) / (2 * s))) := by
  unfold centeredDensity
  rw [Real.sqrt_mul (show 0 ≤ 2 * π by positivity), mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring

private lemma posterior_density (p : Temp) (x : ℝ) (hw : 0 < p.w x) :
    (1 - p.δ) * (centeredDensity p.a x * p.posterior x) +
      p.δ * (centeredDensity p.T x * p.posterior x) =
      p.δ * centeredDensity p.T x := by
  let c : ℝ := (√(2 * π))⁻¹ * exp (-(x ^ 2) / (2 * p.T))
  have he : exp (-(x ^ 2) / (2 * p.a)) =
      exp (-p.B * x ^ 2) * exp (-(x ^ 2) / (2 * p.T)) := by
    rw [← Real.exp_add]
    congr 1
    unfold B
    simp only [div_eq_mul_inv]
    ring
  have hc : (1 - p.δ) * centeredDensity p.a x =
      (p.A * exp (-p.B * x ^ 2)) * c := by
    rw [scaled_centeredDensity, he]
    unfold A
    dsimp only [c]
    ring
  have ht : p.δ * centeredDensity p.T x = p.d * c := by
    exact scaled_centeredDensity p.δ p.T x
  calc
    _ = (p.posterior x * p.w x) * c := by
      rw [← mul_assoc (1 - p.δ), ← mul_assoc p.δ, hc, ht]
      unfold w
      ring
    _ = p.δ * centeredDensity p.T x := by
      rw [posterior, div_mul_cancel₀ _ hw.ne', ht]

private lemma posterior_density_ennreal (p : Temp) (x : ℝ)
    (hw : 0 < p.w x) (hp : 0 ≤ p.posterior x) :
    ENNReal.ofReal (1 - p.δ) *
        (ENNReal.ofReal (centeredDensity p.a x) *
          ENNReal.ofReal (p.posterior x)) +
      ENNReal.ofReal p.δ *
        (ENNReal.ofReal (centeredDensity p.T x) *
          ENNReal.ofReal (p.posterior x)) =
    ENNReal.ofReal p.δ * ENNReal.ofReal (centeredDensity p.T x) := by
  have hc : 0 ≤ 1 - p.δ := by linarith [p.small]
  have ha := centeredDensity_nonneg p.a x
  have ht := centeredDensity_nonneg p.T x
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ht,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul p.hot.le,
    ← ENNReal.ofReal_add (mul_nonneg hc (mul_nonneg ha hp))
      (mul_nonneg p.hot.le (mul_nonneg ht hp)),
    posterior_density p x hw, ENNReal.ofReal_mul p.hot.le]

private lemma weighted_normal_lintegral {s : ℝ} (hs : 0 < s)
    (hn : normal s = gaussianReal 0 s.toNNReal)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    c * (∫⁻ x, f x ∂normal s) =
      ∫⁻ x, c * (ENNReal.ofReal (centeredDensity s x) * f x) := by
  have hs0 : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hd : gaussianPDF 0 s.toNNReal =
      fun x => ENNReal.ofReal (centeredDensity s x) := by
    funext x
    simp only [gaussianPDF, gaussianPDFReal, centeredDensity, sub_zero,
      Real.coe_toNNReal _ hs.le]
  have hm := centeredDensity_measurable s
  rw [hn, gaussianReal, if_neg hs0, hd]
  rw [lintegral_withDensity_eq_lintegral_mul, lintegral_const_mul]
  all_goals
    first
    | exact hm
    | exact hf
    | exact hm.mul hf
    | exact hf.mul hm
    | simp only [Pi.mul_apply, mul_comm] <;> rfl

theorem posterior_integral (p : Temp)
    (hnorm : ∀ s : ℝ, 0 < s → normal s = gaussianReal 0 s.toNNReal)
    (hw : ∀ x : ℝ, 0 < p.d ∧ p.d ≤ p.w x ∧ p.w x ≤ 2 ∧
      0 ≤ p.posterior x ∧ p.posterior x ≤ 1) :
    Continuous p.posterior ∧ Integrable p.posterior p.mix ∧
      (∫ x, p.posterior x ∂p.mix) = p.δ := by
  have ha : 0 < p.a := by linarith [p.cold]
  have ht : 0 < p.T := by linarith [p.large]
  have hwpos (x : ℝ) : 0 < p.w x :=
    lt_of_lt_of_le (hw x).1 (hw x).2.1
  have hpnonneg (x : ℝ) : 0 ≤ p.posterior x := (hw x).2.2.2.1
  have hpbound (x : ℝ) : p.posterior x ≤ 1 := (hw x).2.2.2.2
  have hc : Continuous p.posterior := by
    have hcw : Continuous p.w := by
      unfold w
      fun_prop
    unfold posterior
    exact continuous_const.div hcw (fun x => (hwpos x).ne')
  haveI hna : IsProbabilityMeasure (normal p.a) := by
    rw [hnorm p.a ha]
    infer_instance
  haveI hnt : IsProbabilityMeasure (normal p.T) := by
    rw [hnorm p.T ht]
    infer_instance
  haveI hfin : IsFiniteMeasure p.mix := by
    constructor
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    finiteness
  have hi : Integrable p.posterior p.mix := by
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hpnonneg x)]
    exact hpbound x
  refine ⟨hc, hi, ?_⟩
  have hf : Measurable (fun x => ENNReal.ofReal (p.posterior x)) :=
    hc.measurable.ennreal_ofReal
  have hleft : Measurable (fun x =>
      ENNReal.ofReal (1 - p.δ) *
        (ENNReal.ofReal (centeredDensity p.a x) *
          ENNReal.ofReal (p.posterior x))) :=
    measurable_const.mul ((centeredDensity_measurable p.a).mul hf)
  have hmass : (∫⁻ x, ENNReal.ofReal (p.posterior x) ∂p.mix) =
      ENNReal.ofReal p.δ * (∫⁻ _x, (1 : ℝ≥0∞) ∂normal p.T) := by
    rw [mix, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure]
    simp only [smul_eq_mul]
    rw [weighted_normal_lintegral ha (hnorm p.a ha) hf,
      weighted_normal_lintegral ht (hnorm p.T ht) hf,
      weighted_normal_lintegral ht (hnorm p.T ht)
        (f := fun _ => (1 : ℝ≥0∞)) measurable_const,
      ← lintegral_add_left hleft]
    simp only [mul_one]
    exact lintegral_congr_ae (Eventually.of_forall fun x =>
      posterior_density_ennreal p x (hwpos x) (hpnonneg x))
  have hnn : ∀ᵐ x ∂p.mix, 0 ≤ p.posterior x :=
    Eventually.of_forall hpnonneg
  rw [integral_eq_lintegral_of_nonneg_ae hnn hc.aestronglyMeasurable, hmass]
  simp [ENNReal.toReal_ofReal p.hot.le]

end Temp

end KacRelaxation
