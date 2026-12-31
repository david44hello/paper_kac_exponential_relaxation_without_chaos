-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma clip_measurable {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (clip f n) := by
  unfold clip
  exact hf.min measurable_const

omit [IsProbabilityMeasure μ] in
private lemma clip_nonneg_ae {f : Ω → ℝ} (hf : Density μ f) (n : ℕ) :
    ∀ᵐ x ∂μ, 0 ≤ clip f n x := by
  filter_upwards [hf.nonneg] with x hx
  exact le_min hx (Nat.cast_nonneg n)

omit [IsProbabilityMeasure μ] in
private lemma clip_norm_le_ae {f : Ω → ℝ} (hf : Density μ f) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖clip f n x‖ ≤ f x := by
  filter_upwards [clip_nonneg_ae hf n] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact min_le_left (f x) (n : ℝ)

omit [IsProbabilityMeasure μ] in
private lemma clip_integrable {f : Ω → ℝ} (hf : Density μ f) (n : ℕ) :
    Integrable (clip f n) μ := by
  exact (density_integrable hf).mono'
    (clip_measurable hf.meas n).aestronglyMeasurable (clip_norm_le_ae hf n)

private lemma clip_tendsto (f : Ω → ℝ) (x : Ω) :
    Tendsto (fun n => clip f n x) atTop (𝓝 (f x)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (f x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : f x ≤ (n : ℝ) :=
    hN.le.trans (Nat.cast_le.mpr hn)
  exact (min_eq_left hle).symm

omit [IsProbabilityMeasure μ] in
private lemma clip_mass_tendsto {f : Ω → ℝ} (hf : Density μ f) :
    Tendsto (fun n => mass μ (clip f n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => ∫ x, clip f n x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence f
      (fun n => (clip_measurable hf.meas n).aestronglyMeasurable)
      (density_integrable hf) (clip_norm_le_ae hf)
      (Eventually.of_forall (clip_tendsto f))
  rw [hf.mass] at h
  exact h

theorem fill_density {f : Ω → ℝ} (hf : Density μ f) (n : ℕ) :
    Density μ (fill μ f n) ∧ Bdd μ (fill μ f n) ∧
    (∀ᵐ x ∂μ, fill μ f n x ≤ f x + 1) := by
  have hi := clip_integrable hf n
  have hm0 : 0 ≤ mass μ (clip f n) :=
    integral_nonneg_of_ae (clip_nonneg_ae hf n)
  have hm1 : mass μ (clip f n) ≤ 1 := by
    calc
      mass μ (clip f n) ≤ ∫ x, f x ∂μ :=
        integral_mono hi (density_integrable hf)
          (fun x => min_le_left (f x) (n : ℝ))
      _ = 1 := hf.mass
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold fill
    exact (clip_measurable hf.meas n).add measurable_const
  · filter_upwards [clip_nonneg_ae hf n] with x hx
    exact add_nonneg hx (sub_nonneg.mpr hm1)
  · have hc : (∫ _x, (1 - mass μ (clip f n)) ∂μ) =
        1 - mass μ (clip f n) := by
      simp [integral_const, Measure.real]
    unfold fill
    rw [integral_add hi (integrable_const _), hc]
    change mass μ (clip f n) + (1 - mass μ (clip f n)) = 1
    ring
  · refine ⟨(n : ℝ) + (1 - mass μ (clip f n)), ?_⟩
    exact Eventually.of_forall fun x =>
      add_le_add (min_le_right (f x) (n : ℝ))
        (le_refl (1 - mass μ (clip f n)))
  · exact Eventually.of_forall fun x =>
      add_le_add (min_le_left (f x) (n : ℝ)) (sub_le_self 1 hm0)

theorem fill_tendsto {f : Ω → ℝ} (hf : Density μ f) :
    (∀ x : Ω, Tendsto (fun n => fill μ f n x) atTop (𝓝 (f x))) ∧
    Tendsto (fun n => distOne μ (fill μ f n) f) atTop (𝓝 0) := by
  have hm := clip_mass_tendsto hf
  have hsub : Tendsto (fun n => 1 - mass μ (clip f n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    simpa only [sub_self] using h1.sub hm
  have hpt : ∀ x : Ω, Tendsto (fun n => fill μ f n x) atTop (𝓝 (f x)) := by
    intro x
    simpa only [fill, add_zero] using (clip_tendsto f x).add hsub
  refine ⟨hpt, ?_⟩
  have hdist : Tendsto (fun n => ∫ x, |fill μ f n x - f x| ∂μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x + 1)
      (fun n => ?_) ((density_integrable hf).add (integrable_const (1 : ℝ)))
      ?_ ?_
    · exact (((fill_density hf n).1.meas.sub hf.meas).abs).aestronglyMeasurable
    · intro n
      obtain ⟨hd, _, hle⟩ := fill_density hf n
      filter_upwards [hf.nonneg, hd.nonneg, hle] with x hx hy hz
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine Eventually.of_forall fun x => ?_
      have hx : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) :=
        tendsto_const_nhds
      simpa only [sub_self, abs_zero] using ((hpt x).sub hx).abs
  simpa only [distOne, integral_zero] using hdist

end Tightening

end KacRelaxation
