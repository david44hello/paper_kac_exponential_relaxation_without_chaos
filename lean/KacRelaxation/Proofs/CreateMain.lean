-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateProfile
public import KacRelaxation.Proofs.GasMain
public import KacRelaxation.Proofs.CollisionAngle

@[expose] public section

namespace KacRelaxation

/-- Theorem 4.12. With or without cut-off. It has no outside input. -/
theorem gas_creation (γ : ℝ) (b : Kernel) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Profile b ∨ Cutoff b) : Creation γ b :=
  hb.elim (Create.creation_profile Fast.collision_geometry hγ hg) (Create.creation_cutoff Fast.collision_geometry hγ hg)

/-- Theorem 4.1, hard potentials. For 0 < γ ≤ 1, with or without cut-off. -/
theorem gas_hard (h : GasInputs) (γ : ℝ) (b : Kernel) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Profile b) : HardDecay γ b :=
  gas_stretched h hγ hg hb (gas_creation γ b hγ hg (Or.inl hb))

end KacRelaxation
