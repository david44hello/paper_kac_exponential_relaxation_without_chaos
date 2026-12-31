-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

def clip (f : Ω → ℝ) (n : ℕ) (x : Ω) := min (f x) (n : ℝ)

/-- Replace clipped mass by a constant density. -/
def fill (μ : Measure Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :=
  clip f n x + (1 - mass μ (clip f n))

def Propagates (γ : ℝ) (b : Kernel) (P : GasFlow) : Prop :=
  (∀ n, Evolution (πN n) (Symmetric (πN n)) (P n)) ∧
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), GasSolution γ b F →
    ∀ t, 0 ≤ t → F t =ᵐ[πN n] P n t (F 0)

def Forgets (P : GasFlow) : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T : ℝ, ∀ t, T ≤ t → 0 ≤ t →
    ∀ (n : ℕ) (f : Gas n → ℝ), Density (πN n) f → Bdd (πN n) f →
      Symmetric (πN n) f → H (πN n) (P n t f) ≤ ε * H (πN n) f + C

def Spectral (P : GasFlow) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
    ∀ f : Gas n → ℝ, Part (πN n) f → Symmetric (πN n) f →
      let m := mass (πN n) f
      (∫ x, (P n t f x - m)^2 ∂πN n) ≤ exp (-2*Δ*t) * ∫ x, (f x - m)^2 ∂πN n

end KacRelaxation.Tightening
