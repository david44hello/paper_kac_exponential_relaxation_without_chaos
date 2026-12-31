-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Sharp
public import KacRelaxation.Proofs.Tilt
public import KacRelaxation.Proofs.StandardTilt

@[expose] public section
noncomputable section

namespace KacRelaxation

/-- The two laws needed in the sharpness argument satisfy the hypotheses
of the polar integration formula and the density local central limit theorem. -/
theorem mixture_inputs (clt : Temp.DensityCLT) (polar : Temp.PolarFormula) :
    Temp.LocalInputs := by
  intro p
  exact Temp.coarea_of_polar p p.gaussian_tilt p.mix_second clt polar

/-- Theorem 3.1. Given the density local limit theorem and polar formulas, for real k > 1, small positive entropy, large moment allowance and all sufficiently large N. -/
theorem power_is_sharp (clt : Temp.DensityCLT) (polar : Temp.PolarFormula) :
    ∀ k : ℝ, 1 < k → Sharp k := by
  intro k hk
  exact thm_sharp (mixture_inputs clt polar) hk

end KacRelaxation
