-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.HeatSlice
public import KacRelaxation.Proofs.EntropyContinuity
public import KacRelaxation.Proofs.CircleTrace
public import KacRelaxation.Proofs.Bounded

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ} {C : Calculus n} {F : Curve n} {f : Field n} {B : ℝ}

theorem Trace.integrable_log (h : Trace F B) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (massLog (F t)) (σ n) := by
  let _ := walk_probability n
  have hp : Tightening.Part (σ n) (F t) :=
    ⟨h.meas t ht, (h.cap t ht).mono fun _ hv => hv.1,
      B, (h.cap t ht).mono fun _ hv => hv.2⟩
  exact hp.comp Real.continuous_mul_log.continuousOn

theorem Trace.rewrite_weight (h : Trace F B) (e : Edge n) (t : ℝ) (ht : 0 ≤ t) :
    weighted e (F t) =
      (∫ x, radiusWeight e x * massLog (F t) x ∂σ n) -
      (∫ x, radiusWeight e x * massLog (average e F t) x ∂σ n) := by
  obtain ⟨hm, hb⟩ := (radius_bounded e).1
  have hw (x : Walk n) (θ : ℝ) :
      radiusWeight e (turn e.1 e.2.val x θ) = radiusWeight e x := by
    simp only [radiusWeight, circle_radius]
  have hml : Measurable (massLog (F t)) := (h.meas t ht).mul (h.meas t ht).log
  obtain ⟨hi, he⟩ := weighted_average e hw hm hml
    (weight_integrable (h.integrable_log t ht) hm hb)
  have hi' := weight_integrable ((trace_average h e).integrable_log t ht) hm hb
  rw [← he, ← integral_sub hi hi']
  simp only [weighted, radiusWeight, defect, average, massLog, mul_sub]
  rfl

theorem Trace.weight_continuous (h : Trace F B) (e : Edge n) :
    ContinuousWithinAt (fun t => weighted e (F t)) (Ici 0) 0 := by
  let _ := walk_probability n
  obtain ⟨hm, hb⟩ := (radius_bounded e).1
  have hu {G : Curve n} (hg : Trace G B) :
      Tendsto (fun t => ∫ x, radiusWeight e x * massLog (G t) x ∂σ n)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, radiusWeight e x * massLog (G 0) x ∂σ n)) :=
    entropy_continuity hg.bound (hg.meas 0 le_rfl) (fun t ht => hg.meas t ht.le)
      (hg.cap 0 le_rfl) (fun t ht => hg.cap t ht.le) hg.lim hm ⟨_, hb⟩
  apply continuousWithinAt_Ioi_iff_Ici.mp
  change Tendsto _ _ (𝓝 (weighted e (F 0)))
  rw [h.rewrite_weight e 0 le_rfl]
  refine ((hu h).sub (hu (trace_average h e))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.rewrite_weight e t (le_of_lt ht)).symm

theorem heat_endpoints (h : Diffusion C) (hs : HeatStart C f) : HeatData C f := by
  let _ := walk_probability n
  obtain ⟨B, hb⟩ := hs.initial
  refine ⟨hs.start, hs.path, hs.commute, hs.invariant, ?_, hs.tendsto, hb.weight_continuous⟩
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with hzero | hpos
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have he := entropy_continuity hb.bound (hb.meas 0 le_rfl)
      (fun r hr => hb.meas r hr.le) (hb.cap 0 le_rfl) (fun r hr => hb.cap r hr.le)
      hb.lim (w := fun _ => 1) measurable_const ⟨1, ae_of_all _ (fun _ => by simp)⟩
    simpa only [one_mul, H, ContinuousWithinAt] using he
  · exact (heat_entropy_deriv h hs.path hpos).continuousAt.continuousWithinAt

theorem weighted_from_start (h : Diffusion C) (hm : MeasurableFields C)
    (hs : HeatStart C f) (hl : CircleLS C (C.heat f)) :
    Count n * H (σ n) f ≤ ∑ e : Edge n, weighted e f :=
  weighted_from_diffusion h hm (heat_endpoints h hs) hl

end KacRelaxation.Sphere
