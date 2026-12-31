-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Jump

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Smoothed entropy and its tangent, normalized as a test between zero and one
on densities bounded above by B. -/
def logRange (ε B : ℝ) := log (B+ε) - log ε

def logTest (ε B : ℝ) (f : Ω → ℝ) (x : Ω) :=
  (log (min B (max (f x) 0)+ε) - log ε) / logRange ε B

def smoothH (μ : Measure Ω) (ε : ℝ) (f : Ω → ℝ) :=
  ∫ x, (f x + ε) * log (f x + ε) ∂μ

def smoothD (ε x y : ℝ) := (x-y) * (log (x+ε) - log (y+ε))

def pairDrop {n : ℕ} (f φ : Walk n → ℝ) (i j : Idx n) :=
  ∫ v, (∫ θ, φ v - φ (turn i j v θ) ∂angleLaw) * f v ∂σ n

def smoothWalkD {n : ℕ} (ε : ℝ) (f : Walk n → ℝ) :=
  (∫⁻ v, ∫⁻ θ, ENNReal.ofReal (smoothD ε (f v) (f (turn 0 1 v θ)))
    ∂angleLaw ∂σ n) / 2

end KacRelaxation
