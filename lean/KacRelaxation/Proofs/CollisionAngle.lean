-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CollisionPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

/-- Polar coordinates in the plane. -/
lemma plane_lintegral {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ r in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π, ENNReal.ofReal r*f (r*cos t,r*sin t) := by
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1*f (q.1*cos q.2,q.1*sin q.2) :=
    measurable_fst.ennreal_ofReal.mul (hf.comp (by fun_prop))
  rw [← lintegral_comp_polarCoord_symm]
  change ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1*f (p.1*cos p.2,p.1*sin p.2) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]

lemma plane_radial {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ p : ℝ × ℝ, Q (p.1^2+p.2^2) = ENNReal.ofReal (2*π)*∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*Q (r^2) := by
  rw [plane_lintegral (f:=fun p => Q (p.1^2+p.2^2)) (hQ.comp (by fun_prop)),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  have h1 (t : ℝ) : (r*cos t)^2+(r*sin t)^2 = r^2 := by
    have := sin_sq_add_cos_sq t
    linear_combination r^2*this
  simp only [h1]
  rw [setLIntegral_const,Real.volume_Ioo,mul_comm]
  congr 2
  ring

/-- Polar coordinates in the upper half plane. -/
lemma half_plane {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ s in Ioi (0:ℝ), f (z,s) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ t in Ioo 0 π, ENNReal.ofReal r*f (r*cos t,r*sin t) := by
  have hU : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have h1 : ∫⁻ z, ∫⁻ s in Ioi (0:ℝ), f (z,s) = ∫⁻ p, {p : ℝ × ℝ | 0 < p.2}.indicator f p := by
    rw [Measure.volume_eq_prod,lintegral_prod _ (hf.indicator hU).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [h1,plane_lintegral (hf.indicator hU)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo 0 π
  · have ht' : t ∈ Ioo (-π) π := ⟨by linarith [ht.1,pi_pos],ht.2⟩
    have hs : (r*cos t,r*sin t) ∈ {p : ℝ × ℝ | 0 < p.2} := mul_pos hr (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    rw [indicator_of_mem ht,indicator_of_mem ht',indicator_of_mem hs]
  · rw [indicator_of_notMem ht]
    by_cases ht' : t ∈ Ioo (-π) π
    · have h0 : t ≤ 0 := not_lt.mp fun h => ht ⟨h,ht'.2⟩
      have hs : (r*cos t,r*sin t) ∉ {p : ℝ × ℝ | 0 < p.2} := by
        change ¬ 0 < r*sin t
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (sin_nonpos_of_nonpos_of_neg_pi_le h0 ht'.1.le))
      rw [indicator_of_mem ht',indicator_of_notMem hs,mul_zero]
    · rw [indicator_of_notMem ht']

/-- Cylindrical coordinates in three dimensions. -/
lemma cylinder {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : V, F (x 2,x 0^2+x 1^2) = ENNReal.ofReal (2*π)*∫⁻ z, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*F (z,r^2) := by
  have h1 : Measurable fun y : Fin 3 → ℝ => F (y 2,y 0^2+y 1^2) := hF.comp (by fun_prop)
  have e1 : ∫⁻ x : V, F (x 2,x 0^2+x 1^2) = ∫⁻ y : Fin 3 → ℝ, F (y 2,y 0^2+y 1^2) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp h1
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h2 : Measurable fun q : ℝ × (Fin 2 → ℝ) => F (q.1,q.2 0^2+q.2 1^2) := hF.comp (by fun_prop)
  have e2 : ∫⁻ y : Fin 3 → ℝ, F (y 2,y 0^2+y 1^2) = ∫⁻ q : ℝ × (Fin 2 → ℝ), F (q.1,q.2 0^2+q.2 1^2) := by
    rw [← hmp.lintegral_comp h1]
    rfl
  rw [e1,e2,Measure.volume_eq_prod,lintegral_prod _ h2.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have hQ : Measurable fun q : ℝ => F (z,q) := hF.comp (measurable_const.prodMk measurable_id)
  have h3 : Measurable fun p : ℝ × ℝ => F (z,p.1^2+p.2^2) := hQ.comp (by fun_prop)
  rw [← plane_radial hQ]
  exact (volume_preserving_finTwoArrow ℝ).lintegral_comp h3

/-- Archimedes: the height of a uniform point of the sphere. -/
theorem height_law {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ (u 2) ∂angular = (∫⁻ t in Ioo 0 π, ENNReal.ofReal (sin t)*φ (cos t))/2 := by
  have _ : IsProbabilityMeasure angular := angle_probability
  let c : ℝ := (2*π)^(-(3/2):ℝ)
  have hc : 0 < c := by positivity
  let R : ℝ≥0∞ := ENNReal.ofReal (2*π)*∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2*(c*exp (-r^2/2)))
  have hmain (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
      ∫⁻ u, φ (u 2) ∂angular = R*∫⁻ t in Ioo 0 π, ENNReal.ofReal (sin t)*φ (cos t) := by
    have hφu : Measurable fun u : V => φ (u 2) := hφ.comp (by fun_prop)
    let F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (c*exp (-(q.2+q.1^2)/2))*φ ((√(q.2+q.1^2))⁻¹*q.1)
    have hF : Measurable F := by
      have h1 : Measurable fun q : ℝ × ℝ => c*exp (-(q.2+q.1^2)/2) := by fun_prop
      have h2 : Measurable fun q : ℝ × ℝ => (√(q.2+q.1^2))⁻¹*q.1 := by fun_prop
      exact h1.ennreal_ofReal.mul (hφ.comp h2)
    have e1 : ∫⁻ u, φ (u 2) ∂angular = ∫⁻ x : V, F (x 2,x 0^2+x 1^2) := by
      rw [angular_mean hφu]
      refine lintegral_congr fun x => ?_
      have hn : ‖x‖^2 = x 0^2+x 1^2+x 2^2 := by
        rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      have hn' : ‖x‖ = √(x 0^2+x 1^2+x 2^2) := by rw [← hn,sqrt_sq (norm_nonneg _)]
      unfold F bell
      simp only
      rw [← hn',← hn]
      rfl
    have hg : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2*F (q.1,q.2^2) :=
      measurable_snd.ennreal_ofReal.mul (hF.comp (by fun_prop))
    have hT : Measurable fun t : ℝ => ENNReal.ofReal (sin t)*φ (cos t) :=
      (measurable_sin.ennreal_ofReal).mul (hφ.comp measurable_cos)
    rw [e1,cylinder hF,half_plane hg]
    unfold R
    rw [mul_assoc]
    congr 1
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have h1 : (r*sin t)^2+(r*cos t)^2 = r^2 := by
      have := sin_sq_add_cos_sq t
      linear_combination r^2*this
    unfold F
    simp only
    rw [h1,sqrt_sq hr.le,inv_mul_cancel_left₀ hr.ne',← mul_assoc,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul hr.le,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  have hone : R*2 = 1 := by
    have h1 := hmain (fun _ => 1) measurable_const
    rw [lintegral_const,measure_univ,mul_one] at h1
    have h2 : ∫⁻ t in Ioo 0 π, ENNReal.ofReal (sin t)*1 = 2 := by
      simp only [mul_one]
      have h3 : IntegrableOn sin (Ioo 0 π) := (continuous_sin.integrableOn_Icc (a:=0) (b:=π)).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal h3 ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le),← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le,
        integral_sin]
      norm_num
    rw [h2] at h1
    exact h1.symm
  rw [hmain φ hφ,ENNReal.eq_div_iff (by norm_num) (by norm_num),← mul_assoc,mul_comm 2 R,hone,one_mul]

/-- The mean over a uniform direction of a function of the angle with a fixed vector. -/
theorem angle_law {a : V} (ha : a ≠ 0) {b : Kernel} (hb : Angular b) :
    (∫⁻ u, ENNReal.ofReal (b (angle a u)) ∂angular) = angularMass b/2 := by
  let e : V := EuclideanSpace.single 2 1
  have hen : ‖e‖ = 1 := by simp [e]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let a' := ‖a‖⁻¹ • a
  have ha' : ‖a'‖ = ‖e‖ := by
    unfold a'
    rw [hen,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hna.ne']
  let T : V ≃ₗᵢ[ℝ] V := (Submodule.span ℝ {a'-e})ᗮ.reflection
  have hT : T a' = e := Submodule.reflection_sub ha'
  let φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (b (arccos t))
  have hφ : Measurable φ := (hb.1.comp measurable_arccos).ennreal_ofReal
  have h1 : ∫⁻ u, ENNReal.ofReal (b (angle a u)) ∂angular = ∫⁻ u, φ (T u 2) ∂angular := by
    refine lintegral_congr_ae ?_
    filter_upwards [angular_unit] with u hu
    have e1 : angle a u = angle a' u := (angle_smul_left_of_pos a u (inv_pos.mpr hna)).symm
    have e2 : angle a' u = angle (T a') (T u) := (T.toLinearIsometry.angle_map a' u).symm
    have e3 : angle e (T u) = arccos (T u 2) := by
      unfold angle
      rw [hen,T.norm_map,hu,mul_one,div_one]
      congr 1
      simp [e,EuclideanSpace.inner_single_left]
    change _ = ENNReal.ofReal (b (arccos (T u 2)))
    rw [e1,e2,hT,e3]
  have hφu : Measurable fun u : V => φ (u 2) := hφ.comp (by fun_prop)
  have hTm := angular_isometry T
  have h2 : ∫⁻ u, φ (T u 2) ∂angular = ∫⁻ u, φ (u 2) ∂angular := hTm.lintegral_comp hφu
  rw [h1,h2,height_law hφ]
  unfold angularMass
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=π))]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  change ENNReal.ofReal (sin t)*ENNReal.ofReal (b (arccos (cos t))) = _
  rw [arccos_cos ht.1.le ht.2.le,mul_comm,ENNReal.ofReal_mul (hb.2 t ⟨ht.1.le,ht.2.le⟩)]

/-- The geometry of one collision, both parts. -/
theorem collision_geometry : CollisionGeometry where
  uniform _ _ _ hij _ hg := shell_law hij hg
  polar _ ha _ hb := angle_law ha hb

end KacRelaxation.Fast
