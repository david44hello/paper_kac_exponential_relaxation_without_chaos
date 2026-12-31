-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutSymmetry
public import KacRelaxation.Proofs.CutTest
public import KacRelaxation.Proofs.GasPerm
public import KacRelaxation.Proofs.Effective

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {γ : ℝ} {b : Kernel}

theorem cut_jump (h : CollisionGeometry) (hγ : 0 ≤ γ) (hb : Cutoff b) (n : ℕ) :
    ∃ q, Jump (πN n) (gasGenerator γ b) (gasGain γ b q) q := by
  obtain ⟨q,hq,hi⟩ := gas_generator_interval hb hγ n
  exact ⟨q,gas_jump (gas_balance h) hb hγ hq hi⟩

theorem cutoff_symmetry (h : CollisionGeometry) (hγ : 0 ≤ γ) (hb : Cutoff b) :
    CutSymmetry γ b := by
  intro n F hF
  obtain ⟨q,hq⟩ := cut_jump h hγ hb n
  exact gas_symmetric hq (permute_gain (fun e => gas_generator_perm e γ b)) hF

theorem maxwell_propagation (h : CollisionGeometry) (hb : Profile b)
    {k : ℝ} (hk : 2 ≤ k) : MaxwellMoments b k :=
  maxwell_moments h hb hk fun _ hp => cutoff_symmetry h le_rfl hp

end KacRelaxation
