-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasOrder
public import KacRelaxation.Proofs.GasLaw
public import KacRelaxation.Proofs.PeelMarginal
public import KacRelaxation.Proofs.GapMain
public import KacRelaxation.Proofs.CollisionAngle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {γ a m : ℝ} {b : Kernel}

namespace GasInputs

/-- The geometry of one collision is proved. -/
theorem collision (_ : GasInputs) : CollisionGeometry := Fast.collision_geometry

theorem linear (h : GasInputs) (hγ : 0 ≤ γ) (hg : γ ≤ 1) : GasLinear γ :=
  Peel.gas_linear h.velocity h.triple (fun n hn => (h.heat n hn).1) h.chain h.projection
    (weighted_triples h.heat) hγ hg

theorem fixed (h : GasInputs) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : FixedShell γ a m := by
  have hs (n : ℕ) (hn : n ≤ 2) : Shell.GasSpread n := by
    interval_cases n
    · exact Shell.gas_spread_two h.collision
    · exact Shell.spread_of_words (Shell.estimate_of_split
        (Shell.split_of_local (Shell.local_smoothing h.interval h.cells h.angle 1)))
    · exact Shell.spread_of_words (Shell.estimate_of_split
        (Shell.split_of_local (Shell.local_smoothing h.interval h.cells h.angle 2)))
  exact Shell.fixed_from_expansion h.collision (Shell.continuous_gap h.collision h.angle) hγ hg ha ha' hm
    fun n hn => Shell.expands_of_gas_spread h.collision hγ ha ha' hm (hs n hn)

theorem few (h : GasInputs) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : FewParticles γ a m :=
  few_of_fixed (h.fixed hγ hg ha ha' hm)

theorem cold (h : GasInputs) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : ColdTriples γ a m :=
  cold_from_fourth hγ (by linarith) (fun n hn => (h.heat n hn).1) h.blocks
    (fourth_of_fixed hγ h.quartets (quartet_geometry hγ) (h.fixed hγ hg ha ha' hm))

theorem static (h : GasInputs) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : Static γ a m :=
  static_of_linear hγ hg (h.linear hγ hg) (h.cold hγ hg ha ha' hm)
    (gas_order_lower h.heat h.blocks h.quartets h.collision (Shell.continuous_gap h.collision h.angle) h.interval h.cells h.angle
      γ a m hγ hg)

end GasInputs

/-- Theorem 4.2. The constant depends only on k, γ and the lower bound of b near zero. -/
theorem gas_power (h : GasInputs) (γ k a m : ℝ) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hk : 1 < k) :
    HardPower γ k a m := by
  by_cases hp : ∃ b, Lower b a m
  · obtain ⟨b,ha,ha',hm,_⟩ := hp
    exact thm_hsD hγ hg hk (h.few hγ hg ha ha' hm) (weighted_triples h.heat)
      (h.cold hγ hg ha ha' hm) (h.linear hγ hg)
  · exact ⟨1,one_pos,fun b _ hl => (hp ⟨b,hl⟩).elim⟩

/-- Theorem 4.1, Maxwell molecules. For γ = 0 and real k ≥ 2, with or without cut-off. -/
theorem gas_maxwell (h : GasInputs) (b : Kernel) (hb : Profile b) (k : ℝ) (hk : 2 ≤ k) :
    MaxwellDecay b k := by
  obtain ⟨a,m,hl⟩ := profile_lower hb
  have ha := hl.1
  have ha' := hl.2.1
  have hm := hl.2.2.1
  exact maxwell_decay h.collision hk hb hl (h.few le_rfl zero_le_one ha ha' hm)
    (weighted_triples h.heat) (h.cold le_rfl zero_le_one ha ha' hm) (h.linear le_rfl zero_le_one)

/-- Theorem 4.1 for hard potentials follows from Theorem 4.12. -/
theorem gas_stretched (h : GasInputs) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Profile b)
    (hc : Creation γ b) : HardDecay γ b := by
  obtain ⟨a,m,hl⟩ := profile_lower hb
  have ha := hl.1
  have ha' := hl.2.1
  have hm := hl.2.2.1
  exact hard_decay_of_creation hγ hg hb hl (h.static hγ.le hg ha ha' hm)
    (gas_entropy_law h.collision hγ.le hb) hc

end KacRelaxation
