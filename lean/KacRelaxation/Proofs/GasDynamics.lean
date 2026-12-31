-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasBounds
public import KacRelaxation.Proofs.GasPassage
public import KacRelaxation.Proofs.MovingEntropy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem entropy_convergence : StableEntropy := by
  intro n f F B hB hf hF hc hl
  let _ := gas_probability n
  exact moving_entropy hB hf hF hc hl

theorem gas_law_of_stability (h : CollisionGeometry) (hs : StableDiss)
    {γ : ℝ} (hγ : 0 ≤ γ) {b : Kernel} (hb : Profile b) : GasEntropyLaw γ b :=
  gas_law_of_limits h hs entropy_convergence (fun _ => change_perm) hγ
    (fun _ hp => cut_jump h hγ hp) (fun _ hp => cutoff_symmetry h hγ hp) hb

end KacRelaxation
