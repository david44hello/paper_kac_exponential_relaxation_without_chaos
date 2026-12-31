-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.MaxwellPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry

private theorem fraction_measurable : Measurable fraction := by
  change Measurable (fun θ : ℝ => (1 - |cos θ|) / 2)
  exact ((continuous_const.sub (continuous_abs.comp continuous_cos)).div_const 2).measurable

private theorem fraction_nonneg (θ : ℝ) : 0 ≤ fraction θ := by
  have h : |cos θ| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos θ, cos_le_one θ⟩
  unfold fraction
  linarith

private theorem fraction_le_half (θ : ℝ) : fraction θ ≤ 1 / 2 := by
  have h : 0 ≤ |cos θ| := abs_nonneg (cos θ)
  unfold fraction
  linarith

private theorem fraction_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < π) : 0 < fraction θ := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hpi
  have hcos : |cos θ| < 1 := by
    by_contra h
    have h1 : 1 ≤ |cos θ| := not_lt.mp h
    have hsq : (1 : ℝ) ≤ |cos θ| ^ 2 := by nlinarith
    linarith [sq_abs (cos θ), sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]
  unfold fraction
  linarith

private theorem effective_integrand_nonneg {b : Kernel} (hb : Angular b) :
    ∀ θ ∈ Ioc (0 : ℝ) π, 0 ≤ b θ * fraction θ * sin θ := by
  intro θ hθ
  have hb0 : 0 ≤ b θ := hb.2 θ ⟨hθ.1.le, hθ.2⟩
  have hf0 : 0 ≤ fraction θ := fraction_nonneg θ
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
  exact mul_nonneg (mul_nonneg hb0 hf0) hs0

private theorem effective_integrand_integrable {b : Kernel} (hb : Cutoff b) :
    Integrable (fun θ => b θ * fraction θ * sin θ) (volume.restrict (Ioc (0 : ℝ) π)) := by
  obtain ⟨A, hA_pos, hA⟩ := Cutoff.bound hb
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) π)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas : Measurable (fun θ => b θ * fraction θ * sin θ) :=
    (hb.1.1.mul fraction_measurable).mul continuous_sin.measurable
  refine (integrable_const A).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hnn : 0 ≤ b θ * fraction θ * sin θ := effective_integrand_nonneg hb.1 θ hθ
  have hbA : b θ ≤ A := hA θ ⟨hθ.1.le, hθ.2⟩
  have hf0 : 0 ≤ fraction θ := fraction_nonneg θ
  have hf1 : fraction θ ≤ 1 / 2 := fraction_le_half θ
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  rw [Real.norm_of_nonneg hnn]
  have hbf : b θ * fraction θ ≤ A := by
    calc b θ * fraction θ ≤ A * (1 / 2) := mul_le_mul hbA hf1 hf0 hA_pos.le
      _ ≤ A := by linarith
  calc b θ * fraction θ * sin θ ≤ A * 1 := mul_le_mul hbf hs1 hs0 hA_pos.le
    _ = A := mul_one A

theorem effective_pos {b : Kernel} (hb : Cutoff b) : 0 < effective b := by
  unfold effective
  suffices h : 0 < ∫ θ in Ioc (0 : ℝ) π, b θ * fraction θ * sin θ by linarith
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) π)]
      fun θ => b θ * fraction θ * sin θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact effective_integrand_nonneg hb.1 θ hθ
  rw [integral_pos_iff_support_of_nonneg_ae hnn (effective_integrand_integrable hb)]
  obtain ⟨a, m, ha_pos, ha_le, hm_pos, hlow⟩ := hb.2.1
  have hsub : Ioo (0 : ℝ) a ⊆ Function.support (fun θ => b θ * fraction θ * sin θ) := by
    intro θ hθ
    have hlt_pi : θ < π := lt_of_lt_of_le hθ.2 ha_le
    have hb_pos : 0 < b θ := lt_of_lt_of_le hm_pos (hlow θ ⟨hθ.1, hθ.2.le⟩)
    have hf_pos : 0 < fraction θ := fraction_pos hθ.1 hlt_pi
    have hs_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hlt_pi
    exact ne_of_gt (mul_pos (mul_pos hb_pos hf_pos) hs_pos)
  have hsub_pi : Ioo (0 : ℝ) a ⊆ Ioc (0 : ℝ) π :=
    fun θ hθ => ⟨hθ.1, hθ.2.le.trans ha_le⟩
  calc (0 : ℝ≥0∞)
      < volume (Ioo (0 : ℝ) a) := by
        rw [Real.volume_Ioo, sub_zero]
        exact ENNReal.ofReal_pos.mpr ha_pos
    _ = (volume.restrict (Ioc (0 : ℝ) π)) (Ioo (0 : ℝ) a) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_pi]
    _ ≤ (volume.restrict (Ioc (0 : ℝ) π))
          (Function.support (fun θ => b θ * fraction θ * sin θ)) :=
        measure_mono hsub

private theorem angular_mul_fraction {b : Kernel} (hb : Angular b) :
    Angular (fun θ => b θ * fraction θ) :=
  ⟨hb.1.mul fraction_measurable,
    fun θ hθ => mul_nonneg (hb.2 θ hθ) (fraction_nonneg θ)⟩

theorem effective_identity (hc : CollisionGeometry) {b : Kernel} (hb : Cutoff b)
    {a : V} (ha : a ≠ 0) :
    (∫ u, b (angle a u) * fraction (angle a u) ∂angular) = effective b := by
  let c := fun θ => b θ * fraction θ
  have hc' : Angular c := angular_mul_fraction hb.1
  have hn : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) π), 0 ≤ c θ * sin θ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ ht => effective_integrand_nonneg hb.1 θ ht
  have hu : ∀ᵐ u ∂angular, 0 ≤ c (angle a u) :=
    ae_of_all _ fun u => hc'.2 _ ⟨angle_nonneg ..,angle_le_pi ..⟩
  have hi : Integrable (fun u => c (angle a u)) angular := fraction_integrable hb a
  have hi' : Integrable (fun θ => c θ * sin θ) (volume.restrict (Ioc (0:ℝ) π)) :=
    effective_integrand_integrable hb
  change (∫ u, c (angle a u) ∂angular) = (∫ θ in Ioc (0:ℝ) π, c θ * sin θ) / 2
  rw [integral_eq_lintegral_of_nonneg_ae hu hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hn hi'.aestronglyMeasurable,
    hc.polar a ha c hc', angularMass, ENNReal.toReal_div, ENNReal.toReal_ofNat]

theorem maxwell_moments (h : CollisionGeometry) {b : Kernel} (hb : Profile b)
    {k : ℝ} (hk : 2 ≤ k) (hs : ∀ b, Cutoff b → CutSymmetry 0 b) :
    MaxwellMoments b k := by
  obtain ⟨C,hC,ht⟩ := centered_power hk
  refine uniform_maxwell hk hC ?_ hs hb
  intro p hp
  exact ⟨(effective p)⁻¹, inv_pos.mpr (effective_pos hp),
    normalized_pair hk ht hp (effective_pos hp) (fun _ ha => effective_identity h hp ha)⟩

end KacRelaxation
