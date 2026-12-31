-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.QuartetCollision
public import KacRelaxation.Proofs.QuartetEnergy
public import KacRelaxation.Proofs.QuartetEstimate

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem quartet_geometry_of_permutations {γ : ℝ} (hγ : 0 ≤ γ)
    (p : ∀ n, 2 ≤ n → ∀ j : Idx n, offTriple j → QuartetPerm j) :
    QuartetGeometry γ := by
  intro n hn j hj
  refine ⟨?_,p n hn j hj,?_⟩
  · intro x
    filter_upwards [gas_shell 2] with y hy
    exact insertFour_energy hn j hj x y hy.1 hy.2
  · intro x y u b f
    exact quartet_collision hn j hj x y u hγ b f

end KacRelaxation
