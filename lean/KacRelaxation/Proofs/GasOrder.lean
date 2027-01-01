-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.AxisAngle
public import KacRelaxation.Proofs.ClusterResult
public import KacRelaxation.Proofs.GapMain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Theorem 4.3, lower bound including the uniformity in the profile. -/
theorem gas_order_lower (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (h : CollisionGeometry) (ccl : Shell.ContinuousGap) (interval : Shell.IntervalSublevel)
    (cells : Shell.FiberCells) (angle : Shell.AxisAngleFormula)
    (γ a m : ℝ) (hγ : 0 ≤ γ) (hg : γ ≤ 1) : OrderLower γ a m := by
  by_cases hp : ∃ b, Lower b a m
  · obtain ⟨b,ha,ha',hm,_⟩ := hp
    exact Shell.lower_from_analysis hγ hg ha ha' hm heat blocks law h ccl interval cells angle
  · exact ⟨1,one_pos,fun b _ hl => (hp ⟨b,hl⟩).elim⟩

/-- Theorem 4.3. The lower estimate starts at N = 2. The upper estimate on the infimum takes N ≥ 3 and any positive error. -/
theorem gas_order (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (interval : Shell.IntervalSublevel)
    (cells : Shell.FiberCells) (angle : Shell.AxisAngleFormula) (hp : Cluster.ProjectionLaw) :
    (∀ γ a m, 0 ≤ γ → γ ≤ 1 → OrderLower γ a m) ∧
    (∀ γ b, 0 ≤ γ → γ ≤ 1 → Profile b → angularMass b < ∞ → OrderUpper γ b) :=
  ⟨gas_order_lower heat blocks law Fast.collision_geometry (Shell.continuous_gap Fast.collision_geometry angle)
      interval cells angle,
    fun _ _ hγ _ => Cluster.order_upper hp hγ⟩

end KacRelaxation
