-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Sphere

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ}

def massLog (f : Field n) : Field n := fun x => f x * log (f x)
def radiusWeight (e : Edge n) : Field n := fun x => 5 + radiusSq e x
def radiusDrift (e : Edge n) : Field n := fun x => 4 - 2 * radiusSq e x

def relative (F G : Curve n) := F * (logarithm F - logarithm G)

end KacRelaxation.Sphere
