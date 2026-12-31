-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ}

/-- A velocity receives score one at rest. The score drops to zero at radius exp(-t). -/
def point (t : ℝ) (x : V) := max 0 (1 - (‖x‖ / exp (-t)) ^ 2)
def level (t : ℝ) (v : Gas n) := ∑ i, point t (v i)
def weight (t : ℝ) (v : Gas n) := exp (3 * t * level t v)
def Z (n : ℕ) (t : ℝ) := ∫ v, weight t v ^ 2 ∂πN n
def trial (t : ℝ) (v : Gas n) := weight t v ^ 2 / Z n t

def rests (A : Finset (Idx n)) (r : ℝ) : Set (Gas n) := {v | ∀ i ∈ A, ‖v i‖ ≤ r}
def inside (t : ℝ) (v : Gas n) : Finset (Idx n) := Finset.univ.filter fun i => ‖v i‖ ≤ exp (-t)

/-- Local volume bounds at the origin of each nonsingular coordinate projection
of the centered sphere, in the maximum of the Euclidean norms. -/
def LocalVolumes : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Idx n), A.card ≤ n → ∃ c C r₀ : ℝ,
    0 < c ∧ 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c * r ^ (3 * A.card) ≤ (πN n).real (rests A r) ∧
      (πN n).real (rests A r) ≤ C * r ^ (3 * A.card)

def Partition (n : ℕ) (t : ℝ) : Prop :=
  (∫ v, weight t v ∂πN n) ≤ exp (t / 4) ∧
    exp ((3 * (n:ℝ) - 1/2) * t) ≤ Z n t

end KacRelaxation.Cluster
