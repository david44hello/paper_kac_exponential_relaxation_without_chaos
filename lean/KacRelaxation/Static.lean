-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Weighted conditional entropy of the first three velocities, for N ≥ 4. -/
def tripleCost {n : ℕ} (γ : ℝ) (F : Gas n → ℝ) :=
  ∫ v, (1 + tripleEnergy v) ^ (γ/2) * F v * log (F v / (πN n)[F | outsideTriple n] v) ∂πN n

def GasLinear (γ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (F : Gas n → ℝ) (K L : ℝ),
    0 ≤ K → 48 ≤ L → Density (πN n) F → Symmetric (πN n) F → Capped (πN n) F K →
    h (πN n) F ≤ C * L ^ (1-γ/2) * tripleCost γ F +
      C * (1+K) * tailEnergy (πN n) F (L/3)

def ColdTriples (γ a m : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ n : ℕ, 2 ≤ n → ∀ F : Gas n → ℝ, Density (πN n) F → Symmetric (πN n) F →
    Bdd (πN n) F → gasD γ b F ≠ ∞ →
    tripleCost 2 F ≤ C * Count n ^ (1-γ/2) * (gasD γ b F).toReal ∧
    (∀ K : ℝ, 0 ≤ K → Capped (πN n) F K →
      tripleCost γ F ≤ exp (C*(1+K)) * (gasD γ b F).toReal + exp (-Count n)) ∧
    (γ = 0 → tripleCost 0 F ≤ C * (gasD γ b F).toReal)

def WeightedTriples : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ F : Gas n → ℝ, Density (πN n) F →
    Symmetric (πN n) F → Bdd (πN n) F → h (πN n) F ≤ C * tripleCost 2 F

def FewParticles (γ a m : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ n : ℕ, n ≤ 1 → ∀ F : Gas n → ℝ, Density (πN n) F → Symmetric (πN n) F →
    Bdd (πN n) F → gasD γ b F ≠ ∞ → h (πN n) F ≤ C * (gasD γ b F).toReal

/-- The production factor can stay independent of K for Maxwell molecules. -/
def costFactor (γ C K : ℝ) := if γ = 0 then C else exp (C*(1+K))

/-- Uniform linear bound including the error from cold triples. -/
def Static (γ a m : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ (n : ℕ) (F : Gas n → ℝ) (K L : ℝ), 0 ≤ K → 48 ≤ L →
      Density (πN n) F → Symmetric (πN n) F → Capped (πN n) F K →
      gasD γ b F ≠ ∞ →
      h (πN n) F ≤ costFactor γ C K * L ^ (1-γ/2) * (gasD γ b F).toReal +
        C * L ^ (1-γ/2) * exp (-L) + C * (1+K) * tailEnergy (πN n) F (L/3)

end KacRelaxation
