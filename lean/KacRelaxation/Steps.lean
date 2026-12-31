-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Entropy and production inequality on an interval. -/
def Dissipates (u : ℝ → ℝ) (d : ℝ → ℝ≥0∞) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t →
    ENNReal.ofReal (u t) + (∫⁻ r in Icc s t, d r) ≤ ENNReal.ofReal (u s)

/-- Production along the walk with bounded initial density. -/
def WalkEntropyLaw : Prop :=
  ∀ (n : ℕ) (F : ℝ → Walk n → ℝ) (K : ℝ),
    0 ≤ K → WalkSolution F → Capped (σ n) (F 0) K →
    (∀ t, 0 ≤ t → Capped (σ n) (F t) K ∧ Symmetric (σ n) (F t)) ∧
    Dissipates (fun t => h (σ n) (F t)) (fun t => walkD (F t))

/-- The bound for a single coordinate uses symmetry at the observation time.
The walk entropy law supplies that symmetry from the initial data. -/
def WalkMoments (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Walk n → ℝ), WalkSolution F →
    ∀ t : ℝ, 0 ≤ t → Symmetric (σ n) (F t) →
      moment (σ n) (F t) k ≤ C * moment (σ n) (F 0) k

end KacRelaxation
