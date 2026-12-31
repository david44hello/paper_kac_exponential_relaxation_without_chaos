-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.HeatRotations

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ} {C : Calculus n} {F : Curve n} {f : Field n}

theorem Trace.limit {B : ℝ} (hb : Trace F B)
    (hlim : ∀ᵐ x ∂σ n, Tendsto (fun t => F t x) atTop (𝓝 1)) :
    Tendsto (fun t => H (σ n) (F t)) atTop (𝓝 0) := by
  let _ := walk_probability n
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have htop : Tendsto (fun t => H (σ n) (F t)) atTop
      (𝓝 (∫ _ : Walk n, (1:ℝ) * log 1 ∂σ n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact ((hb.meas t ht).mul (hb.meas t ht).log).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hb.cap t ht).mono fun x hx => hm (F t x) hx
    · filter_upwards [hlim] with x hx
      exact (Real.continuous_mul_log.tendsto 1).comp hx
  simpa using htop

theorem HeatKernel.start_data (h : Diffusion C) (hr : Rotations C) (hk : HeatKernel C)
    (hf : Density (σ n) f) (hb : Bdd (σ n) f) : HeatStart C f := by
  obtain ⟨B, ht⟩ := hk.initial f hf hb
  have ha (e : Edge n) : HeatPath C (average e (C.heat f)) := by
    have ht' := trace_average ht e
    have hm := ht'.meas 0 le_rfl
    have hc := ht'.cap 0 le_rfl
    simp only [average, hk.start f hf hb] at hm hc
    have hi : Integrable f (σ n) := by
      by_contra hn
      exact zero_ne_one ((integral_undef hn).symm.trans hf.mass)
    rw [hk.equivariant f hf hb e]
    exact hk.heat _ ⟨hm, hc.mono fun _ hx => hx.1,
      (circle_integral e hf.meas hi).2.trans hf.mass⟩ ⟨B, hc.mono fun _ hx => hx.2⟩
  exact ⟨hk.start f hf hb, hk.heat f hf hb, ha, fun e => spin_average h hr e (ha e),
    ⟨B, ht⟩, ht.limit (hk.mean f hf hb)⟩

/-- Proposition 2.4 for bounded densities, given the classical heat calculus
on spheres and the one-dimensional circle logarithmic Sobolev inequality. -/
theorem weighted_sphere (hw : Weissler)
    (hheat : ∀ n : ℕ, 1 ≤ n → ∃ C : Calculus n,
      Diffusion C ∧ MeasurableFields C ∧ Rotations C ∧ HeatKernel C) : Weighted := by
  intro n hn f hf hb
  obtain ⟨C, h, hm, hr, hk⟩ := hheat n hn
  exact weighted_from_start h hm (hk.start_data h hr hf hb)
    (circle_sobolev h hr hw (hk.heat f hf hb))

end KacRelaxation.Sphere
