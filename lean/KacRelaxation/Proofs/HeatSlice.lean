-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SphereWeight
public import KacRelaxation.Proofs.CircleWeight
public import KacRelaxation.Proofs.CircleJensen
public import KacRelaxation.Proofs.WeightBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ} {C : Calculus n} {f : Field n}

theorem heat_slice (h : Diffusion C) (hm : MeasurableFields C) (hf : HeatData C f)
    (e : Edge n) (t : ℝ) (ht : 0 < t) : Slice C (C.heat f) e t := by
  let F := C.heat f
  have hr : C.regular F := hf.path.1
  have hlog := h.log F hr hf.path.2.1
  have hq := h.log _ (hf.commute e).1 (hf.commute e).2.1
  have hl : C.regular (ratioLog F e) := h.sub _ _ hlog hq
  have hrel : C.regular (relative F (average e F)) := h.mul _ _ hr hl
  have hi := h.integ _ hr t ht
  have hmi := (hm _ hr t ht).1
  have hml : Integrable (massLog (F t)) (σ n) := h.integ _ (h.mul _ _ hr hlog) t ht
  have hir := h.integ _ hrel t ht
  have hmr := (hm _ hrel t ht).1
  have ha : Integrable (fisher C (F t) (ratioLog F e t)) (σ n) :=
    h.grad_integrable _ _ hr hl t ht
  have hma : Measurable (fisher C (F t) (ratioLog F e t)) := by
    have hgl := (hm _ hl t ht).2
    apply Measurable.mul hmi
    apply Finset.measurable_fun_sum
    intro i _
    exact ((measurable_pi_apply i).comp hgl).pow_const 2
  have hms : Measurable (angularFisher C e (F t)) := by
    have hgl := (hm _ hlog t ht).2
    change Measurable (fun x => F t x * spin e x (C.grad (logarithm F t) x)^2)
    exact hmi.mul (((measurable_pi_apply e.1).mul
      ((measurable_pi_apply e.2.val).comp hgl)).sub
      ((measurable_pi_apply e.2.val).mul ((measurable_pi_apply e.1).comp hgl)) |>.pow_const 2)
  obtain ⟨⟨hw, hbw⟩, ⟨hd, hbd⟩, ⟨hs, hbs⟩⟩ := radius_bounded e
  have hwc (x : Walk n) (θ : ℝ) :
      radiusWeight e (turn e.1 e.2.val x θ) = radiusWeight e x := by
    simp only [radiusWeight, circle_radius]
  have hdc (x : Walk n) (θ : ℝ) :
      radiusDrift e (turn e.1 e.2.val x θ) = radiusDrift e x := by
    simp only [radiusDrift, circle_radius]
  have hwd := weighted_defect e F t hmi hi hml hdc hd hmr (weight_integrable hir hd hbd)
  have hwh := weighted_defect e F t hmi hi hml hwc hw hmr (weight_integrable hir hw hbw)
  have hwa := weight_integrable ha hw hbw
  have hwa' := weighted_average e hwc hw hma hwa
  exact ⟨hma, hms, average_entropy_nonneg e (F t) hmi hi
    ((hf.path.2.1.ae t ht).mono fun _ hx => hx.le) hml, hwd.1, hwa,
    weight_integrable ha hs hbs, hwa'.1, hwa'.2.symm, hwd.2, hwh.2⟩

theorem weighted_from_diffusion (h : Diffusion C) (hm : MeasurableFields C)
    (hf : HeatData C f) (hl : CircleLS C (C.heat f)) :
    Count n * H (σ n) f ≤ ∑ e : Edge n, weighted e f :=
  weighted_of_heat h hf (heat_slice h hm hf) hl

end KacRelaxation.Sphere
