-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Two standard projection formulas for surface probability. -/
structure CollisionGeometry : Prop where
  uniform : ∀ (n : ℕ) (i j : Idx n), i ≠ j →
    ∀ g : Gas n → ℝ≥0∞, Measurable g →
    (∫⁻ x, g x ∂πN n) = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂πN n
  polar : ∀ a : V, a ≠ 0 → ∀ b, Angular b →
    (∫⁻ u, ENNReal.ofReal (b (InnerProductGeometry.angle a u)) ∂angular) = angularMass b / 2

variable {n : ℕ}

/-- Reversibility of one collision, allowing infinite nonnegative integrals. -/
def Balance : Prop :=
  ∀ (n : ℕ) (i j : Idx n), i ≠ j → ∀ (γ : ℝ) (b : Kernel), Angular b →
    ∀ g : Gas n → Gas n → ℝ≥0∞, Measurable (Function.uncurry g) →
    flow γ b i j g = flow γ b i j (fun v w => g w v)

/-- A bound on the total collision frequency of one pair in a state on the shell. -/
def FrequencyBound (γ : ℝ) (b : Kernel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ i j : Idx n, ∀ v : Gas n, energy v = 3 * Count n →
    (∫⁻ u, ENNReal.ofReal (rate γ b (v i) (v j) u) ∂angular) ≤
      ENNReal.ofReal (C * Count n ^ (γ/2))

end KacRelaxation
