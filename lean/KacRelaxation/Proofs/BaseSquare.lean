-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.EntropyBounds
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma base_square_le_eta {x a : ℝ} (hx : 0 ≤ x) (ha : 1024 ≤ a) :
    ((if x < exp a then x else 0) - 1)^2 ≤ 2 * exp a * eta x := by
  have he : 1 ≤ exp a := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  by_cases h : x < exp a
  · rw [if_pos h]
    have hl : (x - 1)^2 ≤ 2 * max 1 x * eta x := eta_lower hx
    have hp : 0 < 2 * max 1 x :=
      mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hη : 0 ≤ eta x := by
      by_contra! hneg
      exact (not_lt_of_ge ((sq_nonneg (x - 1)).trans hl))
        (mul_neg_of_pos_of_neg hp hneg)
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le he h.le) (by norm_num)) hη)
  · rw [if_neg h]
    have hxa : exp a ≤ x := le_of_not_gt h
    have hlog : 1 ≤ log x := by
      have hax := Real.log_le_log (Real.exp_pos a) hxa
      rw [Real.log_exp] at hax
      linarith
    have hη : 1 ≤ eta x := by
      unfold eta
      linarith [mul_le_mul_of_nonneg_left hlog hx]
    have hmul := mul_le_mul_of_nonneg_left hη
      (show 0 ≤ 2 * exp a by positivity)
    linarith only [hmul, he]

theorem base_square {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f)
    {a : ℝ} (ha : 1024 ≤ a) :
    square μ (base f a) ≤ 2 * exp a * H μ f := by
  have hfint : Integrable f μ := density_integrable hf
  have hlog : Integrable (fun x => f x * log (f x)) μ := finite_of_bdd hf hb
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hsub : Integrable (fun x => f x * log (f x) - f x) μ :=
    hlog.sub hfint
  have hη : Integrable (fun x => eta (f x)) μ := hsub.add hone
  have heq : (∫ x, eta (f x) ∂μ) = H μ f := by
    unfold eta H
    rw [integral_add hsub hone, integral_sub hlog hfint, hf.mass]
    simp [integral_const]
  unfold square
  calc
    _ ≤ ∫ x, 2 * exp a * eta (f x) ∂μ := by
      refine integral_mono_of_nonneg ?_ (hη.const_mul (2 * exp a)) ?_
      · exact Eventually.of_forall fun x => sq_nonneg (base f a x - 1)
      · filter_upwards [hf.nonneg] with x hx
        exact base_square_le_eta hx ha
    _ = 2 * exp a * H μ f := by
      rw [integral_const_mul, heq]

end Tightening

end KacRelaxation
