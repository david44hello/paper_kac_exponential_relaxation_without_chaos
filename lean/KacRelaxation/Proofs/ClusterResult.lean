-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterRate
public import KacRelaxation.Proofs.LocalVolumes

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

/-- Theorem 4.3, upper bound with fewer inputs. For every γ ≥ 0, integrable b, N ≥ 3 and every positive error. -/
theorem order_upper (h : CollisionGeometry) (hp : ProjectionLaw)
    {γ : ℝ} {b : Kernel} (hγ : 0 ≤ γ) (hb : Profile b) (hfin : angularMass b < ∞) :
    OrderUpper γ b :=
  sharp_order h (local_volume_bounds hp) hγ hb.1 hfin

end KacRelaxation.Cluster
