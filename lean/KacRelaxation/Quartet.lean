-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Fourth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

/-- Unnormalized entropy relative to a probability measure. -/
def rawEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :=
  H μ f - (∫ v, f v ∂μ) * log (∫ v, f v ∂μ)

/-- The required fixed-size statement for two, three and four particles.
The reference sphere has energy 3N, so no arbitrary energy scale occurs here. -/
def FixedShell (γ a m : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ n : ℕ, n ≤ 2 → ∀ f : Gas n → ℝ, Measurable f → (∀ᵐ x ∂πN n, 0 ≤ f x) →
      Symmetric (πN n) f → Bdd (πN n) f →
      ENNReal.ofReal (rawEntropy (πN n) f) ≤ ENNReal.ofReal C * gasD γ b f

end KacRelaxation
