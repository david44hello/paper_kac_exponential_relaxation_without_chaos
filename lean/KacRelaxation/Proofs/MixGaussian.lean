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

theorem standard_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have ht : (↑|t| : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp [Real.norm_eq_abs, sq_abs, ht, Complex.ofReal_exp] <;> congr 1 <;> ring

theorem normal_law (s : ℝ) (hs : 0 < s) : normal s = gaussianReal 0 s.toNNReal := by
  rw [normal, standard_real]
  first
  | rw [gaussianReal_map_const_mul]
  | rw [map_mul_gaussianReal]
  congr 1
  · simp
  · ext
    simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le,
      Real.toNNReal_of_nonneg hs.le, Real.toNNReal_of_nonneg (Real.sqrt_nonneg s)]

theorem normal_second (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : ℝ => x^2) (normal s) ∧ (∫ x : ℝ, x^2 ∂normal s) = s := by
  rw [normal_law s hs]
  have hLp : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 s.toNNReal) := by
    apply IsGaussian.memLp_two_id
  constructor
  · exact hLp.integrable_sq
  · have hm : (∫ x : ℝ, id x ∂gaussianReal 0 s.toNNReal) = 0 := by
      first
      | apply integral_id_gaussianReal
      | simp
    have hv : variance (id : ℝ → ℝ) (gaussianReal 0 s.toNNReal) = s := by
      rw [variance_id_gaussianReal, Real.toNNReal_of_nonneg hs.le] <;> rfl
    rw [variance_eq_integral hLp.aestronglyMeasurable.aemeasurable, hm] at hv
    simpa only [id_eq, sub_zero] using hv

end Temp

end KacRelaxation
