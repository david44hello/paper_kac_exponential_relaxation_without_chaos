-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def flow (γ : ℝ) (b : Kernel) (i j : Idx n) (g : Gas n → Gas n → ℝ≥0∞) :=
  ∫⁻ v, ∫⁻ u, ENNReal.ofReal (rate γ b (v i) (v j) u) *
    g v (changePair i j v u) ∂angular ∂πN n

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
