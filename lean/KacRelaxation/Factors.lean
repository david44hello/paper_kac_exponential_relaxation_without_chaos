-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Selection

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ}

/-- One-coordinate conditional densities. A history belongs to the indicated
set of coordinates. Changing the other coordinates has no effect. -/
abbrev Family (n : ℕ) := Finset (Idx n) → Idx n → Field n

structure Factor (A : Finset (Idx n)) (p : Idx n → Field n) : Prop where
  meas : ∀ i, Measurable (p i)
  nonneg : ∀ i v, 0 ≤ p i v
  bounded : ∃ M : ℝ, ∀ i v, p i v ≤ M
  localize : ∀ i v w, (∀ j ∈ A, v j = w j) → p i v = p i w
  unit : ∀ i ∈ A, ∀ v, Integrable (fun t : ℝ => p i (Function.update v i t)) volume ∧
    (∫ t : ℝ, p i (Function.update v i t)) ≤ 1

def score (p : Idx n → Field n) (i : Idx n) (v : Walk n) := log (max 1 (p i v))
def total (A : Finset (Idx n)) (p : Idx n → Field n) (v : Walk n) := ∑ i ∈ A, score p i v

def offer (L : ℝ) (p : Family n) (i j : Idx n) (v : Walk n) :=
  if L < v i ^ 2 ∧ 1 / 4 ≤ v j ^ 2 ∧ v j ^ 2 ≤ L then score (p (fast L v)) i v else 0

end KacRelaxation.Sphere
