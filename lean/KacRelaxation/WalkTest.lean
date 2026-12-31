-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

def wsum {n : ℕ} (k : ℝ) (v : Walk n) := ∑ i, (v i ^ 2) ^ k

/-- A bounded test for the master equation which equals the empirical moment
on the energy shell. -/
def wtest {n : ℕ} (k : ℝ) (v : Walk n) :=
  if energy v = Count n then wsum k v / Count n else 0

def pairSum (k x y θ : ℝ) :=
  ((cos θ * x - sin θ * y)^2) ^ k + ((sin θ * x + cos θ * y)^2) ^ k

def pairChange (k x y : ℝ) :=
  (∫ θ, pairSum k x y θ ∂angleLaw) - ((x^2)^k + (y^2)^k)

end KacRelaxation
