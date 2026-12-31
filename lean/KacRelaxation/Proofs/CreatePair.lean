-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateWeight
public import KacRelaxation.Proofs.SubsetSum
public import KacRelaxation.Proofs.MirrorMean

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Create

variable {s τ e E q ρ γ B : ℝ} {v w u : V} {b : Kernel}

lemma polar_real (h : CollisionGeometry) {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {a : V} (ha : a ≠ 0) :
    Integrable (fun u => g (angle a u)) angular ∧
    (∫ u, g (angle a u) ∂angular) = (∫ θ in (0:ℝ)..π, g θ * sin θ) / 2 := by
  let _ := angle_probability
  have hm : Measurable (fun u : V => g (angle a u)) := hg.measurable.comp (angle_fixed_measurable a)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s:=Icc (0:ℝ) π))
  have hi : Integrable (fun u => g (angle a u)) angular :=
    (integrable_const M).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u => hM _ ⟨angle_nonneg ..,angle_le_pi ..⟩)
  refine ⟨hi,?_⟩
  have hs : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) π), 0 ≤ g θ * sin θ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ ht =>
      mul_nonneg (hn θ) (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)
  rw [intervalIntegral.integral_of_le pi_pos.le,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hn _) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hs (by fun_prop),
    h.polar a ha g ⟨hg.measurable,fun θ _ => hn θ⟩,angularMass,ENNReal.toReal_div,
    ENNReal.toReal_ofNat]

/-- Archimedes' formula for the exponential of a height. -/
lemma height_integral (h : CollisionGeometry) (hρ : 0 < ρ) {a : V} (ha : a ≠ 0) {r : ℝ}
    (hr : r = 1 ∨ r = -1) :
    Integrable (fun u => exp (-(ρ*(1-r*cos (angle a u))/2))) angular ∧
    (∫ u, exp (-(ρ*(1-r*cos (angle a u))/2)) ∂angular) ≤ 1/ρ := by
  obtain ⟨hi,he⟩ := polar_real h (g:=fun θ => exp (-(ρ*(1-r*cos θ)/2))) (by fun_prop)
    (fun _ => (exp_pos _).le) ha
  refine ⟨hi,he.trans_le ?_⟩
  have hr2 : r*r = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hd (θ : ℝ) : HasDerivAt (fun θ => -(2*r/ρ) * exp (-(ρ*(1-r*cos θ)/2)))
      (exp (-(ρ*(1-r*cos θ)/2)) * sin θ) θ := by
    have h₁ : HasDerivAt (fun θ => -(ρ*(1-r*cos θ)/2)) (-(ρ*(r*sin θ)/2)) θ := by
      have h := (((hasDerivAt_cos θ).const_mul r).const_sub 1).const_mul ρ
      convert (h.div_const 2).neg using 1
      ring
    convert h₁.exp.const_mul (-(2*r/ρ)) using 1
    have : -(2*r/ρ) * (exp (-(ρ*(1-r*cos θ)/2)) * -(ρ*(r*sin θ)/2)) =
        (r*r) * (ρ/ρ) * (exp (-(ρ*(1-r*cos θ)/2)) * sin θ) := by ring
    rw [this,hr2,div_self hρ.ne',one_mul,one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ => exp (-(ρ*(1-r*cos θ)/2)) * sin θ).intervalIntegrable _ _)]
  simp only [cos_pi,cos_zero]
  have h1 := exp_pos (-ρ)
  rcases hr with rfl | rfl
  · have e₁ : -(ρ*(1-1*(-1))/2) = -ρ := by ring
    have e₂ : -(ρ*(1-1*1)/2) = 0 := by ring
    rw [e₁,e₂,exp_zero]
    have : (-(2*1/ρ)*exp (-ρ) - -(2*1/ρ)*1)/2 = 1/ρ - 1/ρ*exp (-ρ) := by ring
    rw [this]
    exact sub_le_self _ (by positivity)
  · have e₁ : -(ρ*(1- -1*(-1))/2) = 0 := by ring
    have e₂ : -(ρ*(1- -1*1)/2) = -ρ := by ring
    rw [e₁,e₂,exp_zero]
    have : (-(2*(-1)/ρ)*1 - -(2*(-1)/ρ)*exp (-ρ))/2 = 1/ρ - 1/ρ*exp (-ρ) := by ring
    rw [this]
    exact sub_le_self _ (by positivity)

lemma post_square (v w u : V) (hu : ‖u‖ = 1) :
    ‖post v w u‖^2 = (‖v‖^2+‖w‖^2)/2 + ‖v-w‖ * inner ℝ (v+w) u / 2 := by
  have h := parallelogram_law_with_norm ℝ v w
  unfold post
  rw [norm_smul,mul_pow,norm_add_sq_real,norm_smul,real_inner_smul_right,hu]
  norm_num
  linarith only [h]

/-- The energy of either outgoing particle is at least this fraction of the pair energy. -/
lemma post_lower (h : v ≠ w) : ∃ a : V, a ≠ 0 ∧ ∀ u, ‖u‖ = 1 →
    (‖v‖^2+‖w‖^2) * (1-|cos (angle a u)|)/2 ≤ ‖post v w u‖^2 := by
  have hc : ∃ a : V, a ≠ 0 ∧ ∀ u, ‖u‖ = 1 → inner ℝ (v+w) u = ‖v+w‖ * cos (angle a u) := by
    by_cases ha : v+w = 0
    · exact ⟨v-w,sub_ne_zero.mpr h,fun u _ => by rw [ha]; simp⟩
    · refine ⟨v+w,ha,fun u hu => ?_⟩
      have := cos_angle_mul_norm_mul_norm (v+w) u
      rw [hu,mul_one] at this
      rw [← this,mul_comm]
  obtain ⟨a,ha,hh⟩ := hc
  refine ⟨a,ha,fun u hu => ?_⟩
  rw [post_square v w u hu,hh u hu]
  have h₁ := parallelogram_law_with_norm ℝ v w
  have h₂ : ‖v-w‖*‖v+w‖ ≤ ‖v‖^2+‖w‖^2 := by nlinarith only [h₁,sq_nonneg (‖v-w‖-‖v+w‖)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (cos (angle a u)))
  have h₄ : 0 ≤ ‖v-w‖*‖v+w‖ := by positivity
  have h₅ := mul_le_mul_of_nonneg_left (neg_abs_le (cos (angle a u))) h₄
  linarith only [h₃,h₅]

lemma exp_height (ρ c : ℝ) : exp (-(ρ*(1-|c|)/2)) ≤
    exp (-(ρ*(1-1*c)/2)) + exp (-(ρ*(1- -1*c)/2)) := by
  rcases abs_choice c with h | h
  · rw [h,one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [h,neg_one_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- For uniform directions the pair rarely puts nearly all its energy into one particle. -/
theorem gain_mean (h : CollisionGeometry) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e)
    (hvw : v ≠ w) (hρ : 0 < (‖v‖^2+‖w‖^2) * slope s τ (e+(‖v‖^2+‖w‖^2))) :
    (∫ u, (wt s τ (e+‖post v w u‖^2) + wt s τ (e+‖post v w (-u)‖^2)) ∂angular) ≤
      4/((‖v‖^2+‖w‖^2) * slope s τ (e+(‖v‖^2+‖w‖^2))) * wt s τ (e+(‖v‖^2+‖w‖^2)) := by
  let S := ‖v‖^2+‖w‖^2
  let ρ := S * slope s τ (e+S)
  change 0 < ρ at hρ
  change _ ≤ 4/ρ * wt s τ (e+S)
  have hS : 0 ≤ S := by unfold S; positivity
  have hsl : 0 ≤ slope s τ (e+S) := slope_nonneg hs hτ (by linarith)
  obtain ⟨a,ha,hl⟩ := post_lower hvw
  obtain ⟨i₁,h₁⟩ := height_integral h hρ ha (Or.inl rfl)
  obtain ⟨i₂,h₂⟩ := height_integral h hρ ha (Or.inr rfl)
  have hdrop (x : V) (hx : ‖x‖ = 1) :
      wt s τ (e+‖post v w (-x)‖^2) ≤
        exp (-(slope s τ (e+S) * ‖post v w x‖^2)) * wt s τ (e+S) := by
    have hp := post_energy v w x hx
    have := wt_drop (s:=s) (τ:=τ) (E:=e+S) (z:=‖post v w x‖^2) hs hs1 hτ (sq_nonneg _)
      (by unfold S; linarith only [hp,he,sq_nonneg ‖post v w (-x)‖])
    rwa [show e+S-‖post v w x‖^2 = e+‖post v w (-x)‖^2 by unfold S; linarith only [hp]] at this
  have hexp (x : V) (hx : ‖x‖ = 1) :
      exp (-(slope s τ (e+S) * ‖post v w x‖^2)) ≤
        exp (-(ρ*(1-1*cos (angle a x))/2)) + exp (-(ρ*(1- -1*cos (angle a x))/2)) := by
    refine le_trans (exp_le_exp.mpr ?_) (exp_height _ _)
    have := mul_le_mul_of_nonneg_left (hl x hx) hsl
    unfold ρ S
    unfold S at this
    linarith only [this]
  have hneg (x : V) : |cos (angle a (-x))| = |cos (angle a x)| := by
    rw [angle_neg_right,cos_pi_sub,abs_neg]
  let k := fun u => exp (-(ρ*(1-1*cos (angle a u))/2)) + exp (-(ρ*(1- -1*cos (angle a u))/2))
  have hk : Integrable k angular := i₁.add i₂
  have hk' : (∫ u, k u ∂angular) ≤ 2/ρ := by
    unfold k
    rw [integral_add i₁ i₂]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hksymm (x : V) : k (-x) = k x := by
    unfold k
    rw [angle_neg_right,cos_pi_sub]
    ring_nf
  have hpt : ∀ᵐ u ∂angular, wt s τ (e+‖post v w u‖^2) + wt s τ (e+‖post v w (-u)‖^2) ≤
      2 * wt s τ (e+S) * k u := by
    filter_upwards [angular_unit] with x hx
    have hx' : ‖-x‖ = 1 := by rwa [norm_neg]
    have a₁ := (hdrop x hx).trans
      (mul_le_mul_of_nonneg_right (hexp x hx) (wt_pos ..).le)
    have a₂ := (hdrop (-x) hx').trans
      (mul_le_mul_of_nonneg_right (hexp (-x) hx') (wt_pos ..).le)
    rw [neg_neg] at a₂
    change _ ≤ k x * _ at a₁
    change _ ≤ k (-x) * _ at a₂
    rw [hksymm] at a₂
    linarith only [a₁,a₂]
  refine (integral_mono_of_nonneg (ae_of_all _ fun u => (add_pos (wt_pos ..) (wt_pos ..)).le)
    (hk.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hk' (mul_nonneg zero_le_two (wt_pos ..).le)).trans_eq ?_
  ring

end KacRelaxation.Create
