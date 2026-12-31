-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.QuartetTransfer
public import KacRelaxation.Proofs.QuartetPermutation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem quartet_geometry {γ : ℝ} (hγ : 0 ≤ γ) : QuartetGeometry γ :=
  quartet_geometry_of_permutations hγ (fun _ hn j hj => insertFour_permute hn j hj)

/-- The cold part of the lower bound reduces to entropy comparison on the
three fixed shells. Redrawing a quartet uses only the stated disintegration. -/
theorem order_lower_of_fixed {γ a m : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (fixed : FixedShell γ a m) : OrderLower γ a m :=
  lower_of_fixed hγ hg heat blocks law (quartet_geometry hγ) fixed

end KacRelaxation
