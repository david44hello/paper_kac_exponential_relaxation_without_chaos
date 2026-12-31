-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Factors

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)}

def readout (A : Finset (Idx n)) (v : Walk n) : Data A := fun i => v i.val

def GammaEstimate : Prop := ∀ {N m E : ℝ}, 1 ≤ m → 8 * m ≤ N → 8 * m ≤ E → E ≤ N / 2 →
  -logReference N m E ≤ 2 * E

def WeightedHomogeneous : Prop := ∀ {k : ℕ}, 1 ≤ k → ∀ (g : Field k), Measurable g →
    (∃ B, ∀ y, g y ∈ Icc 0 B) →
    Count k * (H (σ k) g - (∫ y, g y ∂σ k) * log (∫ y, g y ∂σ k)) ≤
      ∑ e : Edge k, weighted e g

end KacRelaxation.Sphere
