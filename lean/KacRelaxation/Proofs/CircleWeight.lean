-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleMono
public import KacRelaxation.Proofs.CircleOrbitMean
public import KacRelaxation.HeatFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ}

theorem circle_factor (e : Edge n) (w g : Field n)
    (hw : ∀ x θ, w (turn e.1 e.2.val x θ) = w x) :
    circle e (fun x => w x * g x) = fun x => w x * circle e g x := by
  funext x
  simp only [circle, hw, integral_const_mul]

theorem weighted_average (e : Edge n) {w g : Field n}
    (hw : ∀ x θ, w (turn e.1 e.2.val x θ) = w x)
    (hm : Measurable w) (hg : Measurable g)
    (hi : Integrable (fun x => w x * g x) (σ n)) :
    Integrable (fun x => w x * circle e g x) (σ n) ∧
    (∫ x, w x * circle e g x ∂σ n) = ∫ x, w x * g x ∂σ n := by
  have h := circle_integral e (f := fun x => w x * g x) (hm.mul hg) hi
  rw [circle_factor e w g hw] at h
  exact h

theorem defect_average (e : Edge n) (F : Curve n) (t : ℝ)
    (hm : Measurable (F t)) (hi : Integrable (F t) (σ n))
    (hl : Integrable (massLog (F t)) (σ n)) :
    circle e (relative F (average e F) t) =ᵐ[σ n] defect e (F t) := by
  have hml : Measurable (massLog (F t)) := hm.mul hm.log
  filter_upwards [integrable_turn e hm hi, integrable_turn e hml hl] with x hx hy
  let u := fun θ => F t (turn e.1 e.2.val x θ)
  have hu : Integrable u angleLaw := hx
  have hul : Integrable (fun θ => u θ * log (u θ)) angleLaw := hy
  change (∫ θ, u θ * (log (u θ) - log (circle e (F t) (turn e.1 e.2.val x θ))) ∂angleLaw)
      = (∫ θ, u θ * log (u θ) ∂angleLaw) - (∫ θ, u θ ∂angleLaw) * log (circle e (F t) x)
  simp only [circle_orbit, mul_sub]
  rw [integral_sub hul (hu.mul_const _), integral_mul_const]

theorem weighted_defect (e : Edge n) (F : Curve n) (t : ℝ)
    (hm : Measurable (F t)) (hi : Integrable (F t) (σ n))
    (hl : Integrable (massLog (F t)) (σ n))
    {w : Field n} (hw : ∀ x θ, w (turn e.1 e.2.val x θ) = w x)
    (hmw : Measurable w) (hmr : Measurable (relative F (average e F) t))
    (hir : Integrable (fun x => w x * relative F (average e F) t x) (σ n)) :
    Integrable (fun x => w x * defect e (F t) x) (σ n) ∧
    (∫ x, w x * defect e (F t) x ∂σ n) =
      ∫ x, w x * relative F (average e F) t x ∂σ n := by
  have havg := weighted_average e hw hmw hmr hir
  have heq : (fun x => w x * circle e (relative F (average e F) t) x) =ᵐ[σ n]
      (fun x => w x * defect e (F t) x) := by
    filter_upwards [defect_average e F t hm hi hl] with x hx
    exact congrArg (w x * ·) hx
  exact ⟨havg.1.congr heq, (integral_congr_ae heq.symm).trans havg.2⟩

end KacRelaxation.Sphere
