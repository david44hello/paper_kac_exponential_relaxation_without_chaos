-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {Ω : Type*} [MeasurableSpace Ω]

def Test (φ : Ω → ℝ) : Prop := Measurable φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1

def meanTest (μ : Measure Ω) (f φ : Ω → ℝ) := ∫ x, φ x * f x ∂μ

/-- The backward generator on tests is a positive Markov update minus
the identity, multiplied by a common collision frequency. -/
structure Jump (μ : Measure Ω) (L J : (Ω → ℝ) → Ω → ℝ) (q : ℝ) : Prop where
  freq : 0 < q
  maps : ∀ φ, Test φ → Test (J φ)
  stationary : ∀ φ, Test φ → (∫ x, J φ x ∂μ) = ∫ x, φ x ∂μ
  gen : ∀ φ, Test φ → ∀ᵐ x ∂μ, L φ x = q * (J φ x - φ x)

def walkGain {n : ℕ} (φ : Walk n → ℝ) (v : Walk n) :=
  (2 / (Count n * (Count n - 1))) *
    ∑ i, ∑ j ∈ Finset.Ioi i, ∫ θ, φ (turn i j v θ) ∂angleLaw

end KacRelaxation
