-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasDynamics
public import KacRelaxation.Proofs.MovingDiss
public import KacRelaxation.Proofs.GasConsequences
public import KacRelaxation.Proofs.HardDecay

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- The regularization and angular cutoff can be removed simultaneously.
Both vanishing and nonvanishing densities are allowed. -/
theorem gas_entropy_law (h : CollisionGeometry)
    {γ : ℝ} (hγ : 0 ≤ γ) {b : Kernel} (hb : Profile b) : GasEntropyLaw γ b :=
  gas_law_of_stability h (by intro x y X Y ε; exact moving_diss) hγ hb

theorem maxwell_decay (h : CollisionGeometry) {k a m : ℝ} {b : Kernel}
    (hk : 2 ≤ k) (hb : Profile b) (hl : Lower b a m)
    (few : FewParticles 0 a m) (weights : WeightedTriples)
    (cold : ColdTriples 0 a m) (linear : GasLinear 0) : MaxwellDecay b k :=
  thm_hs_maxwell hk hb hl few weights cold linear
    (gas_entropy_law h le_rfl hb) (maxwell_propagation h hb hk)

theorem positive_decay (h : CollisionGeometry) {γ : ℝ} {b : Kernel}
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hb : Profile b)
    (few : ∀ a m, Lower b a m → FewParticles γ a m) (weights : WeightedTriples)
    (cold : ∀ a m, Lower b a m → ColdTriples γ a m) (linear : GasLinear γ)
    (creation : Creation γ b) : HardDecay γ b :=
  thm_hs_positive hγ hγ' hb few weights cold linear (gas_entropy_law h hγ.le hb) creation

end KacRelaxation
