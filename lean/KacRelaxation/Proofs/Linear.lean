-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ProjectSum
public import KacRelaxation.Proofs.GammaSphere
public import KacRelaxation.Proofs.Homogeneous
public import KacRelaxation.Proofs.Weighted
public import KacRelaxation.Proofs.WalkLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

theorem weighted_residual (hw : Weighted) : WeightedHomogeneous := by
  rintro k hk g hm ⟨B,hb⟩
  exact unnormalized_weight hw hk (B := B) ⟨hm,hb⟩

theorem linear_step (hi : WalkInputs) (hv : MaskEstimate) : WalkLinear := by
  apply clip_linear hi.angle hv
  intro n hn f K L _ hL hf hd
  exact all_projections hi.marginal hi.joint (fun hm hN he hg =>
      log_reference_bound hm hN he hg)
    (weighted_residual (weighted_sphere hi.circle hi.heat)) hn hf hd hL

end KacRelaxation.Sphere
