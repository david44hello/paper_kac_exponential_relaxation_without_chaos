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

def GasEntropyLaw (γ : ℝ) (b : Kernel) : Prop :=
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ) (K : ℝ),
    0 ≤ K → GasSolution γ b F → Capped (πN n) (F 0) K →
    (∀ t, 0 ≤ t → Capped (πN n) (F t) K ∧ Symmetric (πN n) (F t)) ∧
    Dissipates (fun t => h (πN n) (F t)) (fun t => gasD γ b (F t))

def MaxwellMoments (b : Kernel) (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), GasSolution 0 b F →
    ∀ t : ℝ, 0 ≤ t → moment (πN n) (F t) k ≤ C * moment (πN n) (F 0) k

/-- The estimates for fast data used to deduce the one-unit-time average. -/
def FastSteps (γ a m B : ℝ) : Prop :=
  ∃ r c C l₀ : ℝ, ∃ n₀ : ℕ, 1 < r ∧ 0 < c ∧ 0 < C ∧ 1 ≤ l₀ ∧ ∀ b : Kernel,
    Angular b → Lower b a m → Upper b B → ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F : ℝ → Gas n → ℝ), CutSolution γ b F → Bdd (πN n) (F 0) →
    (∃ d : ℝ, 0 < d ∧ ∀ᵐ v ∂πN n, d ≤ F 0 v) →
    ∀ t : ℝ, 0 ≤ t →
    let A := fun x => (∫⁻ s in Icc t (t+1), fastH x (F s))
    Tendsto (fun x => (A x).toReal) atTop (𝓝 0) ∧
    ∀ x : ℝ, l₀ ≤ x → A x ≠ ∞ ∧
    c * x ^ (γ/2) * ((A x).toReal - (A (r*x)).toReal) ≤
      C * (H (πN n) (F t)+1) + C * x ^ (γ/2-1) * (H (πN n) (F t)+1)

/-- Restart at each time and entropy dissipation with equality. -/
def EntropyBalance (γ : ℝ) (b : Kernel) : Prop :=
  ∀ f : ℝ → V → ℝ, (∀ t, 0 ≤ t → Density volume (f t)) →
    Weak γ b (fun t => law volume (f t)) → HB (law volume (f 0)) ≠ ∞ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    HB (law volume (f t)) + (∫⁻ r in Icc s t, boltzD γ b (f r)) = HB (law volume (f s))

def PositiveTimeDecay (γ : ℝ) (b : Kernel) (c : ℝ) : Prop :=
  ∀ f : ℝ → Measure V, Weak γ b f →
    ∀ s t, 0 < s → s < t → HB (f t) ≤ ENNReal.ofReal (expFactor c (t-s)) * HB (f s)

end KacRelaxation
