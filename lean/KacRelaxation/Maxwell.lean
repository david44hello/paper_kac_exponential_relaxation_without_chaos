-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

def maxwellTest {n : ℕ} (k : ℝ) (v : Gas n) :=
  if energy v = 3 * Count n then (Count n)⁻¹ * ∑ i, ‖v i‖ ^ (2*k) else 0

def maxwellPair (b : Kernel) (k : ℝ) (x y : V) :=
  ∫ u, rate 0 b x y u *
    ((‖post x y u‖ ^ (2*k) + ‖post x y (-u)‖ ^ (2*k)) -
       (‖x‖ ^ (2*k) + ‖y‖ ^ (2*k))) ∂angular

def MaxwellPairEstimate (b : Kernel) (k c C : ℝ) : Prop :=
  ∀ x y, maxwellPair b k x y ≤
    -c * ((‖x‖ ^ 2) ^ k + (‖y‖ ^ 2) ^ k) +
      C * ((‖x‖ ^ 2) ^ (k-1) * ‖y‖ ^ 2 + (‖y‖ ^ 2) ^ (k-1) * ‖x‖ ^ 2)

def MaxwellDrift (b : Kernel) (k c B : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Gas n), energy v = 3 * Count n →
    gasGenerator 0 b (maxwellTest k) v ≤ B - c * maxwellTest k v

def CutSymmetry (γ : ℝ) (b : Kernel) : Prop :=
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), CutSolution γ b F → ∀ t, 0 ≤ t → Symmetric (πN n) (F t)

def CutMoments (b : Kernel) (k C : ℝ) : Prop :=
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), CutSolution 0 b F →
    ∀ t, 0 ≤ t → moment (πN n) (F t) k ≤ C * moment (πN n) (F 0) k

def CutEntropyLaw (γ : ℝ) (b : Kernel) : Prop :=
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ) (K : ℝ), 0 ≤ K → CutSolution γ b F →
    Capped (πN n) (F 0) K →
    (∀ t, 0 ≤ t → Capped (πN n) (F t) K ∧ Symmetric (πN n) (F t)) ∧
    Dissipates (fun t => h (πN n) (F t)) (fun t => gasD γ b (F t))

def truncate (b : Kernel) (m : ℕ) : Kernel := fun θ => min (b θ) (m : ℝ)

end KacRelaxation
