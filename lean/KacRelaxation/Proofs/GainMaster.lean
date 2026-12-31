-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Jump
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma gain_test_bound {Ω : Type*} [MeasurableSpace Ω]
    {φ : Ω → ℝ} (hp : Test φ) :
    ∃ B : ℝ, ∀ x, |φ x| ≤ B := by
  refine ⟨1, fun x => ?_⟩
  rw [abs_of_nonneg (hp.2 x).1]
  exact (hp.2 x).2

private lemma gain_test_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f φ : Ω → ℝ} (hf : Density μ f) (hp : Test φ) :
    Integrable (fun x => φ x * f x) μ := by
  refine (density_integrable hf).mono' (hp.1.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [hf.nonneg] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.2 x).1 hx)]
  exact mul_le_of_le_one_left hx (hp.2 x).2

private lemma gain_generator_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L J : (Ω → ℝ) → Ω → ℝ} {q : ℝ}
    (hj : Jump μ L J q) {f φ : Ω → ℝ} (hf : Density μ f) (hp : Test φ) :
    (∫ v, L φ v * f v ∂μ) =
      q * (meanTest μ f (J φ) - meanTest μ f φ) := by
  calc
    (∫ v, L φ v * f v ∂μ) =
        ∫ v, q * (J φ v * f v - φ v * f v) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hj.gen φ hp] with v hv
      rw [hv, mul_assoc, sub_mul]
    _ = q * (meanTest μ f (J φ) - meanTest μ f φ) := by
      unfold meanTest
      rw [integral_const_mul,
        integral_sub (gain_test_integrable hf (hj.maps φ hp))
          (gain_test_integrable hf hp)]

private lemma gain_mean_continuous {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : (Ω → ℝ) → Ω → ℝ}
    {F : ℝ → Ω → ℝ} (hm : Master μ L F) {φ : Ω → ℝ} (hp : Test φ) :
    ContinuousOn (fun t => meanTest μ (F t) φ) (Ici 0) := by
  have he := hm.2 φ hp.1 (gain_test_bound hp)
  let g : ℝ → ℝ := fun s => ∫ v, L φ v * F s v ∂μ
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hlt : t < t + 1 := by linarith
  have hb : 0 ≤ t + 1 := ht0.trans hlt.le
  have hi : IntervalIntegrable g volume 0 (t + 1) := (he (t + 1) hb).1
  have hc : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, g s)
      (Icc 0 (t + 1)) := by
    simpa only [uIcc_of_le hb] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hconst : ContinuousOn (fun _ : ℝ => meanTest μ (F 0) φ)
      (Icc 0 (t + 1)) := continuousOn_const
  have hmean : ContinuousOn (fun r => meanTest μ (F r) φ)
      (Icc 0 (t + 1)) := by
    refine (hconst.add hc).congr ?_
    intro r hr
    exact (he r hr.1).2
  have hlocal : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)] with r hr hr'
    exact ⟨hr, hr'⟩
  have hsub : 𝓝[Ici (0 : ℝ)] t ≤ 𝓝[Icc 0 (t + 1)] t := by
    change _ ≤ 𝓝 t ⊓ 𝓟 (Icc 0 (t + 1))
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hlocal)
  exact (hmean t ⟨ht0, hlt.le⟩).tendsto.mono_left hsub

theorem gain_equation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L J : (Ω → ℝ) → Ω → ℝ} {q : ℝ} (hj : Jump μ L J q)
    {F : ℝ → Ω → ℝ} (hm : Master μ L F) {φ : Ω → ℝ} (hp : Test φ) :
    ContinuousOn (fun t => meanTest μ (F t) φ) (Ici 0) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (fun r => meanTest μ (F r) φ)
        (q * (meanTest μ (F t) (J φ) - meanTest μ (F t) φ)) t := by
  have hc := gain_mean_continuous hm hp
  have hcJ := gain_mean_continuous hm (hj.maps φ hp)
  refine ⟨hc, ?_⟩
  intro t ht
  have he := hm.2 φ hp.1 (gain_test_bound hp)
  let g : ℝ → ℝ := fun r => ∫ v, L φ v * F r v ∂μ
  have heq : ∀ r : ℝ, 0 ≤ r →
      g r = q * (meanTest μ (F r) (J φ) - meanTest μ (F r) φ) := by
    intro r hr
    exact gain_generator_mean hj (hm.1 r hr) hp
  have hq : ContinuousOn (fun _ : ℝ => q) (Ici 0) := continuousOn_const
  have hg : ContinuousOn g (Ici 0) := by
    refine (hq.mul (hcJ.sub hc)).congr ?_
    intro r hr
    exact heq r hr
  have hd : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (he t ht.le).1
    · exact ⟨Ici 0, Ici_mem_nhds ht, hg.aestronglyMeasurable measurableSet_Ici⟩
    · exact hg.continuousAt (Ici_mem_nhds ht)
  rw [← heq t ht.le]
  refine (hd.const_add (meanTest μ (F 0) φ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact (he r (le_of_lt hr)).2

end KacRelaxation
