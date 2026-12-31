-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation.Sphere

variable {n : ℕ}

/-- The entropy on a circle multiplied by the mass of its conditional density.
This expression also handles circles with zero mass. -/
def defect (e : Edge n) (f : Walk n → ℝ) (v : Walk n) :=
  circle e (fun x => f x * log (f x)) v - circle e f v * log (circle e f v)

def weighted (e : Edge n) (f : Walk n → ℝ) :=
  ∫ v, (5 + radiusSq e v) * defect e f v ∂σ n

def Weighted : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ f : Walk n → ℝ, Density (σ n) f → Bdd (σ n) f →
    Count n * H (σ n) f ≤ ∑ e : Edge n, weighted e f

end KacRelaxation.Sphere
