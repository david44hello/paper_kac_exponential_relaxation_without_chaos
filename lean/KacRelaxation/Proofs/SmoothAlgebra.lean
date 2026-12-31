-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem smooth_bilinear {ε B : ℝ} (he : 0 < ε) (hb : 0 < B)
    {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : logRange ε B * a = log (x+ε) - log ε)
    (hb' : logRange ε B * b = log (y+ε) - log ε) :
    0 ≤ smoothD ε x y ∧
    smoothD ε x y = logRange ε B * ((a-b)*x + (b-a)*y) := by
  unfold smoothD
  constructor
  · rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (sub_nonpos.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos hx he)
          (add_le_add hxy (le_refl ε))))
    · exact mul_nonneg (sub_nonneg.mpr hyx)
        (sub_nonneg.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos hy he)
          (add_le_add hyx (le_refl ε))))
  · have hlog : log (x+ε) - log (y+ε) = logRange ε B * (a-b) := by
      rw [mul_sub, ha, hb']
      ring
    rw [hlog]
    ring

end KacRelaxation
