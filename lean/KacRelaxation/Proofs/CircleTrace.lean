-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Trace
public import KacRelaxation.Proofs.CircleMono

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

theorem trace_average {n : ℕ} {F : Curve n} {B : ℝ} (h : Trace F B) (e : Edge n) :
    Trace (average e F) B := by
  let _ := walk_probability n
  let _ := angleLaw_probability
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (F t) (σ n) := by
    refine (integrable_const (μ := σ n) B).mono' (h.meas t ht).aestronglyMeasurable ?_
    filter_upwards [h.cap t ht] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  have ha (t : ℝ) (ht : 0 ≤ t) := (circle_integral e (h.meas t ht) (hi t ht)).1
  refine ⟨h.bound, ?_, ?_, ?_⟩
  · intro t ht
    have hm := (h.meas t ht).comp (measurable_turn_prod e.1 e.2.val)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := angleLaw)).measurable
  · intro t ht
    have hzero := circle_mono e (f := fun _ => 0) measurable_const (h.meas t ht)
      (integrable_zero ..) (hi t ht) ((h.cap t ht).mono fun _ hx => hx.1)
    have htop := circle_mono e (g := fun _ => B) (h.meas t ht) measurable_const
      (hi t ht) (integrable_const _) ((h.cap t ht).mono fun _ hx => hx.2)
    filter_upwards [hzero, htop] with v hv hv'
    simpa [average, circle, mem_Icc] using And.intro hv hv'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.lim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  let g := fun v => |F t v - F 0 v|
  have hg : Integrable g (σ n) := ((hi t ht').sub (hi 0 le_rfl)).abs
  obtain ⟨hc, heq⟩ := circle_integral e (f := g) ((h.meas t ht').sub (h.meas 0 le_rfl)).abs hg
  refine le_trans ?_ heq.le
  refine integral_mono_ae ((ha t ht').sub (ha 0 le_rfl)).abs hc ?_
  filter_upwards [integrable_turn e (h.meas t ht') (hi t ht'),
    integrable_turn e (h.meas 0 le_rfl) (hi 0 le_rfl)] with v hv hv'
  simp only [average, circle, g]
  rw [← integral_sub hv hv']
  exact abs_integral_le_integral_abs

end KacRelaxation.Sphere
