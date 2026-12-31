-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastRates
public import KacRelaxation.Proofs.FastTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Near

variable {n : ℕ} {γ A a m s ρ : ℝ} {b : Kernel}

/-- Total mass of the angles whose cosine is close to 1. -/
lemma cap_mass (hs : 0 ≤ s) : angularMass (fun θ => if 1 - cos θ < 2*s then 1 else 0) ≤
    ENNReal.ofReal (2*s) := by
  unfold angularMass
  by_cases h2 : 2 < 2*s
  · calc _ ≤ ∫⁻ θ in Ioc (0:ℝ) π, ENNReal.ofReal (sin θ) := by
          refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ENNReal.ofReal_le_ofReal ?_
          have := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
          dsimp only; split <;> simp [this]
      _ = ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((continuous_sin.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ =>
              sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2),
            ← intervalIntegral.integral_of_le pi_pos.le,integral_sin]
          norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal h2.le
  push Not at h2
  let t := arccos (1-2*s)
  have ht0 : 0 ≤ t := arccos_nonneg _
  have htπ : t ≤ π := arccos_le_pi _
  have hct : cos t = 1-2*s := cos_arccos (by linarith) (by linarith)
  calc _ ≤ ∫⁻ θ in Ioc (0:ℝ) π, (Ioc (0:ℝ) t).indicator (fun θ => ENNReal.ofReal (sin θ)) θ := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ?_
        dsimp only
        split
        · rename_i h
          have : θ < t := by
            by_contra hn
            have := cos_le_cos_of_nonneg_of_le_pi ht0 hθ.2 (not_lt.mp hn)
            rw [hct] at this
            linarith
          rw [indicator_of_mem (show θ ∈ Ioc (0:ℝ) t from ⟨hθ.1,this.le⟩),one_mul]
        · simp
    _ = ∫⁻ θ in Ioc (0:ℝ) t, ENNReal.ofReal (sin θ) := by
        rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_right htπ)]
    _ = ENNReal.ofReal (2*s) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((continuous_sin.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ =>
            sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans htπ)),
          ← intervalIntegral.integral_of_le ht0,integral_sin,cos_zero,hct]
        congr 1; ring

/-- A ball of radius s covers at most the part s² of the unit sphere. -/
lemma cap_bound (h : CollisionGeometry) (hs : 0 ≤ s) (e : V) :
    angular {u | ‖u-e‖ < s} ≤ ENNReal.ofReal (s^2) := by
  let U := {u : V | ‖u-e‖ < s ∧ ‖u‖ = 1}
  have hU : angular {u | ‖u-e‖ < s} ≤ angular U := by
    refine measure_mono_ae (angular_unit.mono fun u hu h1 => ?_)
    exact ⟨h1,hu⟩
  refine hU.trans ?_
  rcases U.eq_empty_or_nonempty with h0 | ⟨w,hw⟩
  · rw [h0,measure_empty]; exact zero_le
  let g : Kernel := fun θ => if 1 - cos θ < 2*s^2 then 1 else 0
  have hg : Angular g := by
    refine ⟨Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const,fun θ _ => ?_⟩
    unfold g; split <;> norm_num
  have hw0 : w ≠ 0 := by
    intro h0; have := hw.2; rw [h0,norm_zero] at this; exact zero_ne_one this
  have hp := h.polar w hw0 g hg
  have hsub : ∀ u ∈ U, (1:ℝ≥0∞) ≤ ENNReal.ofReal (g (angle w u)) := fun u hu => by
    have h1 : ‖u-w‖ < 2*s := by
      calc ‖u-w‖ = ‖(u-e)-(w-e)‖ := by congr 1; abel
        _ ≤ ‖u-e‖+‖w-e‖ := norm_sub_le _ _
        _ < 2*s := by linarith [hu.1,hw.1]
    have h2 : ‖u-w‖^2 = 2-2*cos (angle w u) := by
      rw [norm_sub_sq_real,hu.2,hw.2,cos_angle,hu.2,hw.2,real_inner_comm]
      ring
    have h3 : ‖u-w‖^2 < (2*s)^2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have h4 : 1 - cos (angle w u) < 2*s^2 := by nlinarith
    unfold g
    rw [ite_eq_left h4]; simp
  have hUm : MeasurableSet U := by
    have m1 : Measurable (fun u : V => ‖u-e‖) := by fun_prop
    have m2 : Measurable (fun u : V => ‖u‖) := by fun_prop
    exact (measurableSet_lt m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_const)
  calc angular U = ∫⁻ u in U, 1 ∂angular := by rw [setLIntegral_one]
    _ ≤ ∫⁻ u in U, ENNReal.ofReal (g (angle w u)) ∂angular := setLIntegral_mono' hUm hsub
    _ ≤ ∫⁻ u, ENNReal.ofReal (g (angle w u)) ∂angular := setLIntegral_le_lintegral _ _
    _ = angularMass g/2 := hp
    _ ≤ ENNReal.ofReal (2*s^2)/2 := ENNReal.div_le_div_right (cap_mass (sq_nonneg s)) 2
    _ = ENNReal.ofReal (s^2) := by
        have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2,← ENNReal.ofReal_div_of_pos zero_lt_two]
        congr 1; ring

/-- Rate at which a particle comes close to a given velocity. -/
lemma gain_bound (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (hρ : 0 < ρ) (v w e : V) :
    (∫⁻ u, ENNReal.ofReal (rate γ b v w u) * {u : V | ‖post v w u - e‖ < ρ}.indicator 1 u ∂angular) ≤
      ENNReal.ofReal (2*A*ρ^γ) := by
  let _ := angle_probability
  let z := v-w
  let S := {u : V | ‖post v w u - e‖ < ρ}
  have hS : MeasurableSet S := by
    unfold S post
    exact measurableSet_lt (by fun_prop) measurable_const
  have hr (u : V) : rate γ b v w u ≤ ‖z‖^γ*A := by
    have hθ : angle z u ∈ Icc (0:ℝ) π := ⟨angle_nonneg _ _,angle_le_pi _ _⟩
    exact mul_le_mul_of_nonneg_left (hA _ hθ) (by positivity)
  have h1 : (∫⁻ u, ENNReal.ofReal (rate γ b v w u) * S.indicator 1 u ∂angular) ≤
      ENNReal.ofReal (‖z‖^γ*A) * angular S := by
    rw [← lintegral_indicator_one hS,← lintegral_const_mul _ (measurable_one.indicator hS)]
    exact lintegral_mono fun u => mul_le_mul' (ENNReal.ofReal_le_ofReal (hr u)) le_rfl
  refine h1.trans ?_
  have h2ρ : (2*ρ)^γ ≤ 2*ρ^γ := by
    rw [mul_rpow zero_le_two hρ.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := rpow_le_rpow_of_exponent_le (one_le_two (α:=ℝ)) hg
    rwa [rpow_one] at this
  rcases le_or_gt ‖z‖ (2*ρ) with hz | hz
  · refine (mul_le_mul' le_rfl (prob_le_one)).trans ?_
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (rpow_le_rpow (norm_nonneg z) hz hγ.le).trans h2ρ
    have := mul_le_mul_of_nonneg_right this hA0
    linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hsub : S ⊆ {u | ‖u - (2/‖z‖) • (e - (1/2:ℝ) • (v+w))‖ < 2*ρ/‖z‖} := fun u hu => by
    have e1 : u - (2/‖z‖) • (e - (1/2:ℝ) • (v+w)) = (2/‖z‖) • (post v w u - e) := by
      unfold post
      have : (2/‖z‖) • ((1/2:ℝ) • (v+w+‖v-w‖ • u) - e) =
          ((2/‖z‖)*(1/2)*‖z‖) • u - (2/‖z‖) • (e - (1/2:ℝ) • (v+w)) := by
        change (2/‖z‖) • ((1/2:ℝ) • (v+w+‖z‖ • u) - e) = _
        module
      rw [this]
      have h3 : (2/‖z‖)*(1/2)*‖z‖ = 1 := by field_simp
      rw [h3,one_smul]
    change ‖_‖ < _
    rw [e1,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    calc 2/‖z‖*‖post v w u-e‖ < 2/‖z‖*ρ := mul_lt_mul_of_pos_left hu (by positivity)
      _ = _ := by ring
  refine (mul_le_mul' le_rfl ((measure_mono hsub).trans (cap_bound h (by positivity) _))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ‖z‖^γ*(2*ρ/‖z‖)^2 ≤ (2*ρ)^γ := by
    have e2 : ‖z‖^γ*(2*ρ/‖z‖)^2 = ‖z‖^(γ-2)*(2*ρ)^2 := by
      rw [rpow_sub hz0,div_pow,rpow_two]; ring
    have e3 : (2*ρ)^γ = (2*ρ)^(γ-2)*(2*ρ)^2 := by
      rw [← rpow_two (2*ρ),← rpow_add (by positivity)]; congr 1; ring
    rw [e2,e3]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hz.le (by linarith))
      (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_right (h4.trans h2ρ) hA0
  linarith

/-- Total rate of the collisions of a pair, from below. -/
def lowRate (a m : ℝ) : ℝ := m*(1-cos a)/2

lemma lowRate_pos (h : Lower b a m) : 0 < lowRate a m := by
  obtain ⟨h1,h2,h3,_⟩ := h
  have : cos a < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 h1
  unfold lowRate
  have : 0 < 1 - cos a := by linarith
  positivity

lemma loss_bound (h : CollisionGeometry) (hγ : 0 < γ) (hb : Angular b) (hl : Lower b a m) (v w : V) :
    ENNReal.ofReal (lowRate a m*‖v-w‖^γ) ≤ ∫⁻ u, ENNReal.ofReal (rate γ b v w u) ∂angular := by
  obtain ⟨h1,h2,h3,h4⟩ := hl
  rcases eq_or_ne (v-w) 0 with h0 | h0
  · rw [h0,norm_zero,zero_rpow hγ.ne',mul_zero]; simp
  unfold rate
  have hm : Measurable (fun u : V => ENNReal.ofReal (b (angle (v-w) u))) :=
    (hb.1.comp fun s hs => angle_fixed_measurable _ hs).ennreal_ofReal
  simp only [ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg (v-w)) γ)]
  rw [lintegral_const_mul _ hm,h.polar (v-w) h0 b hb,mul_comm (lowRate a m),
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have h5 : ENNReal.ofReal (m*(1-cos a)) ≤ angularMass b := by
    have e : m*(1-cos a) = ∫ θ in (0:ℝ)..a, m*sin θ := by
      rw [intervalIntegral.integral_const_mul,integral_sin,cos_zero]
    have hi : IntegrableOn (fun θ => m*sin θ) (Ioc (0:ℝ) a) :=
      ((continuous_const.mul continuous_sin).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [e,intervalIntegral.integral_of_le h1.le,ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => mul_nonneg h3.le
        (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans h2)))]
    unfold angularMass
    refine (setLIntegral_mono' measurableSet_Ioc fun θ hθ => ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioc_right h2))
    exact mul_le_mul_of_nonneg_right (h4 θ hθ)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans h2))
  unfold lowRate
  rw [ENNReal.ofReal_div_of_pos zero_lt_two,ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_right h5 2

end KacRelaxation.Near
