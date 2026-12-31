-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.HeatFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ}

structure HeatStart (C : Calculus n) (f : Field n) : Prop where
  start : C.heat f 0 = f
  path : HeatPath C (C.heat f)
  commute : ∀ e, HeatPath C (average e (C.heat f))
  invariant : ∀ e t, 0 < t → ∀ᵐ x ∂σ n,
    spin e x (C.grad (logarithm (average e (C.heat f)) t) x) = 0
  initial : ∃ B, Trace (C.heat f) B
  tendsto : Tendsto (fun t => H (σ n) (C.heat f t)) atTop (𝓝 0)

end KacRelaxation.Sphere
