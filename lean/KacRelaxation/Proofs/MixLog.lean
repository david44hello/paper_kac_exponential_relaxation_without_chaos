-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

private theorem log_div_sqrt_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    log (x / √y) = log x - log y / 2 := by
  have hs := Real.sqrt_pos.mpr hy
  have h := Real.log_mul hs.ne' hs.ne'
  rw [Real.mul_self_sqrt hy.le] at h
  rw [Real.log_div hx.ne' hs.ne']
  linarith only [h]

theorem log_cost (p : Temp) :
    p.δ*p.T/2 - 2*p.δ*p.L ≤ (1-p.δ) * log p.A + p.δ * log p.d := by
  have hδ : 0 < 1 - p.δ := by linarith [p.small]
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hmix : -p.δ ≤ (1 - p.δ) * log (1 - p.δ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_sub, mul_inv_cancel₀ hδ.ne', mul_one] at hm
    linarith only [hm]
  have hc := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos ha) hδ.le
  have hlogs : (3 : ℝ) / 2 ≤ 3 / 2 * log p.T - log p.δ := by
    have hsmall := Real.log_le_log p.hot p.small
    rw [one_div, Real.log_inv] at hsmall
    have hlarge := Real.log_le_log (by norm_num : (0 : ℝ) < 2) p.large
    linarith only [hsmall, hlarge, Real.log_two_gt_d9]
  have hrest := mul_le_mul_of_nonneg_left hlogs p.hot.le
  unfold A d L
  rw [log_div_sqrt_eq _ _ hδ ha, log_div_sqrt_eq _ _ p.hot hT,
    Real.log_div hT.ne' p.hot.ne']
  linarith only [p.unit, hmix, hc, hrest]

end Temp

end KacRelaxation
