-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.TripleGeometry

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def meanWeight (γ : ℝ) (x : Gas n) :=
  (Count n)⁻¹ * ∑ j, fourEnergy x j ^ (γ/2)

def compressed (r : ℝ) (x : Gas n) : Prop :=
  ∃ A : Finset (Idx n), A.card = (n+2)/2 ∧ blockEnergy A x ≤ 3 * Count n * r^2

/-- Density of conditional entropy with respect to the reference law. -/
def entropyField (f : Gas n → ℝ) (x : Gas n) :=
  let η := fun y : ℝ => y * log y
  ((πN n)[(fun v => η (f v)) | outsideTriple n]) x -
    η (((πN n)[f | outsideTriple n]) x)

def FourthEstimate (γ a m : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ n : ℕ, 2 ≤ n → ∀ f : Gas n → ℝ, Density (πN n) f → Symmetric (πN n) f →
      Bdd (πN n) f → gasD γ b f ≠ ∞ → ∀ j : Idx n, offTriple j →
        (∫ x, fourEnergy x j ^ (γ/2) * entropyField f x ∂πN n) ≤ C * (gasD γ b f).toReal

end KacRelaxation
