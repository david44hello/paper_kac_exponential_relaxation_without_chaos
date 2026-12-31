-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ}

def fisher (C : Calculus n) (f g : Field n) : Field n :=
  fun x => f x * normSq (C.grad g x)

def angularFisher (C : Calculus n) (e : Edge n) (f : Field n) : Field n :=
  fun x => f x * spin e x (C.grad (fun y => log (f y)) x)^2

def ratioLog (F : Curve n) (e : Edge n) := logarithm F - logarithm (average e F)

def loss (C : Calculus n) (F : Curve n) (e : Edge n) (t : ℝ) :=
  ∫ x, radiusWeight e x * fisher C (F t) (ratioLog F e t) x ∂σ n

def flux (F : Curve n) (e : Edge n) (t : ℝ) :=
  ∫ x, radiusDrift e x * defect e (F t) x ∂σ n

/-- Inputs about a heat path, separated from the weighted inequality. -/
structure HeatData (C : Calculus n) (f : Field n) : Prop where
  start : C.heat f 0 = f
  path : HeatPath C (C.heat f)
  commute : ∀ e, HeatPath C (average e (C.heat f))
  invariant : ∀ e t, 0 < t → ∀ᵐ x ∂σ n,
    spin e x (C.grad (logarithm (average e (C.heat f)) t) x) = 0
  cont : ContinuousOn (fun t => H (σ n) (C.heat f t)) (Ici 0)
  tendsto : Tendsto (fun t => H (σ n) (C.heat f t)) atTop (𝓝 0)
  at_zero : ∀ e, ContinuousWithinAt (fun t => weighted e (C.heat f t)) (Ici 0) 0

/-- Conditional expectation identities and integrability at positive times.
All functions are evaluated on a compact sphere. -/
structure Slice (C : Calculus n) (F : Curve n) (e : Edge n) (t : ℝ) : Prop where
  measA : Measurable (fisher C (F t) (ratioLog F e t))
  measS : Measurable (angularFisher C e (F t))
  entropy : ∀ᵐ x ∂σ n, 0 ≤ defect e (F t) x
  integralD : Integrable (fun x => radiusDrift e x * defect e (F t) x) (σ n)
  integralA : Integrable (fun x => radiusWeight e x * fisher C (F t) (ratioLog F e t) x) (σ n)
  integralR : Integrable (fun x => radiusSq e x * fisher C (F t) (ratioLog F e t) x) (σ n)
  integralQ : Integrable (fun x => radiusWeight e x *
    circle e (fisher C (F t) (ratioLog F e t)) x) (σ n)
  averageA : loss C F e t =
    ∫ x, radiusWeight e x * circle e (fisher C (F t) (ratioLog F e t)) x ∂σ n
  averageD : flux F e t =
    ∫ x, radiusDrift e x * relative F (average e F) t x ∂σ n
  averageH : weighted e (F t) =
    ∫ x, radiusWeight e x * relative F (average e F) t x ∂σ n

/-- The circle logarithmic Sobolev estimate in the angle variable. -/
def CircleLS (C : Calculus n) (F : Curve n) : Prop :=
  ∀ e t, 0 < t → ∀ᵐ x ∂σ n, defect e (F t) x ≤ circle e (angularFisher C e (F t)) x / 2

end KacRelaxation.Sphere
