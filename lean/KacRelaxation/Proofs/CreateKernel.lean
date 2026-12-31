-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateRare
public import KacRelaxation.Proofs.CreateAngle
public import KacRelaxation.Proofs.CreateDrift

@[expose] public section
noncomputable section
open Real Set MeasureTheory InnerProductGeometry

namespace KacRelaxation.Create

variable {b : Kernel} {X Y r M₁ g₀ r₀ C γ e : ℝ} {R : ℝ → ℝ}

/-- Integral over the angle for the kernel. -/
def angleMean (b : Kernel) (R : ℝ → ℝ) := (∫ θ in Ioc (0:ℝ) π, b θ * (R θ * sin θ))/2

lemma angle_part (hb : Cutoff b) (hR : Measurable R) (hC : ∀ θ, |R θ| ≤ C) :
    IntegrableOn (fun θ => b θ * (R θ * sin θ)) (Ioc (0:ℝ) π) := by
  obtain ⟨A,hA,ha⟩ := hb.bound
  refine (integrable_const (A*(C*1))).mono'
    (hb.1.1.mul (hR.mul measurable_sin)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have h0 := hb.1.2 θ ⟨hθ.1.le,hθ.2⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0]
  exact mul_le_mul (ha θ ⟨hθ.1.le,hθ.2⟩) (mul_le_mul (hC θ) (abs_sin_le_one θ) (abs_nonneg _) hC0)
    (by positivity) hA.le

lemma angleMean_add {P : ℝ → ℝ} {D : ℝ} (hb : Cutoff b) (hR : Measurable R) (hC : ∀ θ, |R θ| ≤ C)
    (hP : Measurable P) (hD : ∀ θ, |P θ| ≤ D) :
    angleMean b (fun θ => R θ + P θ) = angleMean b R + angleMean b P := by
  unfold angleMean
  rw [← add_div,← integral_add (angle_part hb hR hC) (angle_part hb hP hD)]
  congr 2
  funext θ
  ring

lemma angleMean_const (a : ℝ) (R : ℝ → ℝ) :
    angleMean b (fun θ => a * R θ) = a * angleMean b R := by
  unfold angleMean
  rw [← mul_div_assoc,← integral_const_mul]
  congr 2
  funext θ
  ring

lemma angleMean_mono {P : ℝ → ℝ} {D : ℝ} (hb : Cutoff b) (hR : Measurable R) (hC : ∀ θ, |R θ| ≤ C)
    (hP : Measurable P) (hD : ∀ θ, |P θ| ≤ D) (h : ∀ θ ∈ Ioc 0 π, R θ ≤ P θ) :
    angleMean b R ≤ angleMean b P := by
  refine div_le_div_of_nonneg_right (setIntegral_mono_on (angle_part hb hR hC)
    (angle_part hb hP hD) measurableSet_Ioc fun θ hθ => ?_) zero_le_two
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h θ hθ)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)) (hb.1.2 θ ⟨hθ.1.le,hθ.2⟩)

/-- The mean over directions as an integral over the angle, for bounded functions of any sign. -/
lemma polar_mean (h : CollisionGeometry) (hb : Cutoff b) (hR : Measurable R) (hC : ∀ θ, |R θ| ≤ C)
    {a : V} (ha : a ≠ 0) :
    Integrable (fun u => b (angle a u) * R (angle a u)) angular ∧
    (∫ u, b (angle a u) * R (angle a u) ∂angular) = angleMean b R := by
  let _ := angle_probability
  obtain ⟨A,hA,hbA⟩ := hb.bound
  have hang := angle_fixed_measurable a
  have hmem (u : V) : angle a u ∈ Icc (0:ℝ) π := ⟨angle_nonneg ..,angle_le_pi ..⟩
  have key {P : ℝ → ℝ} (hP : Measurable P) {D : ℝ} (h0 : ∀ θ, 0 ≤ P θ) (hD : ∀ θ, P θ ≤ D) :
      Integrable (fun u => b (angle a u) * P (angle a u)) angular ∧
      (∫ u, b (angle a u) * P (angle a u) ∂angular) = angleMean b P := by
    let c := fun θ => b θ * P θ
    have hD0 : 0 ≤ D := (h0 0).trans (hD 0)
    have hc : Angular c := ⟨hb.1.1.mul hP,fun θ hθ => mul_nonneg (hb.1.2 θ hθ) (h0 θ)⟩
    have hi : Integrable (fun u => c (angle a u)) angular :=
      (integrable_const (A*D)).mono' (hc.1.comp hang).aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hc.2 _ (hmem u))]
        exact mul_le_mul (hbA _ (hmem u)) (hD _) (h0 _) hA.le)
    refine ⟨hi,?_⟩
    have hi' : IntegrableOn (fun θ => c θ * sin θ) (Ioc (0:ℝ) π) := by
      have := angle_part hb hP (C:=D) (fun θ => by rw [abs_of_nonneg (h0 θ)]; exact hD θ)
      exact this.congr (ae_of_all _ fun θ => (mul_assoc _ _ _).symm)
    have hn : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) π), 0 ≤ c θ * sin θ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun θ ht =>
        mul_nonneg (hc.2 θ ⟨ht.1.le,ht.2⟩) (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)
    have he : angleMean b P = (∫ θ in Ioc (0:ℝ) π, c θ * sin θ)/2 := by
      unfold angleMean
      congr 2
      funext θ
      exact (mul_assoc _ _ _).symm
    rw [he]
    change (∫ u, c (angle a u) ∂angular) = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hc.2 _ (hmem u))
      hi.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae hn hi'.aestronglyMeasurable,
      h.polar a ha c hc,angularMass,ENNReal.toReal_div,ENNReal.toReal_ofNat]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb1 (θ : ℝ) := abs_le.mp (hC θ)
  obtain ⟨i1,e1⟩ := key (P:=fun θ => R θ + C) (D:=C+C) (hR.add_const C)
    (fun θ => by linarith [(hb1 θ).1]) (fun θ => by linarith [(hb1 θ).2])
  obtain ⟨i2,e2⟩ := key (P:=fun _ => C) (D:=C) measurable_const (fun _ => hC0) (fun _ => le_rfl)
  have hsub : (fun u => b (angle a u) * R (angle a u)) = fun u =>
      b (angle a u) * (R (angle a u) + C) - b (angle a u) * C := by funext u; ring
  rw [hsub]
  refine ⟨i1.sub i2,?_⟩
  rw [integral_sub i1 i2,e1,e2,angleMean_add hb hR hC measurable_const
    (fun _ => (abs_of_nonneg hC0).le)]
  ring

lemma fraction_meas : Measurable fraction := by
  change Measurable (fun θ : ℝ => (1 - |cos θ|) / 2)
  fun_prop

lemma fraction_abs (θ : ℝ) : |fraction θ| ≤ 1 := by
  have := fraction_bounds θ
  rw [abs_of_nonneg this.1]
  linarith [this.2.1]

lemma fraction_mean (b : Kernel) : angleMean b fraction = effective b := by
  unfold angleMean effective
  simp only [mul_assoc]

/-- Share of the collisions that matter for the energy `r`, in units of the slope. -/
def cut (r θ : ℝ) := min 1 (fraction θ * |r|)
def gain (b : Kernel) (r : ℝ) := angleMean b (cut r)

lemma cut_nonneg (r θ : ℝ) : 0 ≤ cut r θ :=
  le_min zero_le_one (mul_nonneg (fraction_bounds θ).1 (abs_nonneg _))

lemma cut_abs (r θ : ℝ) : |cut r θ| ≤ 1 := by
  rw [abs_of_nonneg (cut_nonneg r θ)]
  exact min_le_left _ _

lemma cut_meas (r : ℝ) : Measurable (cut r) :=
  measurable_const.min (fraction_meas.mul_const _)

lemma gain_nonneg (hb : Cutoff b) (r : ℝ) : 0 ≤ gain b r := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioc fun θ hθ => ?_) zero_le_two
  exact mul_nonneg (hb.1.2 θ ⟨hθ.1.le,hθ.2⟩) (mul_nonneg (cut_nonneg r θ)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2))

lemma gain_upper (hb : Cutoff b) (r : ℝ) : gain b r ≤ |r| * effective b := by
  rw [← fraction_mean,← angleMean_const]
  refine angleMean_mono hb (cut_meas r) (cut_abs r) (fraction_meas.const_mul _) (D:=|r| * 1)
    (fun θ => ?_) fun θ _ => ?_
  · rw [abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_left (fraction_abs θ) (abs_nonneg _)
  · exact (min_le_right _ _).trans_eq (mul_comm _ _)

lemma gain_lower (hb : Cutoff b) (hr : 1 ≤ r) : effective b ≤ gain b r := by
  rw [← fraction_mean]
  refine angleMean_mono hb fraction_meas fraction_abs (cut_meas r) (cut_abs r) fun θ _ => ?_
  have h := fraction_bounds θ
  refine le_min (by linarith) ?_
  rw [abs_of_nonneg (by linarith)]
  exact le_mul_of_one_le_right h.1 hr

/-- The outcomes with an almost complete exchange. -/
def rare (X Y θ : ℝ) :=
  if Y/16 < fraction θ*X then exp (-(rest X Y (fraction θ))^2) else 0

lemma rare_nonneg (X Y θ : ℝ) : 0 ≤ rare X Y θ := by
  unfold rare
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma rare_le (X Y θ : ℝ) : rare X Y θ ≤ exp (-(rest X Y (fraction θ))^2) := by
  unfold rare
  split
  · exact le_rfl
  · exact (exp_pos _).le

lemma rare_abs (X Y θ : ℝ) : |rare X Y θ| ≤ 1 := by
  rw [abs_of_nonneg (rare_nonneg X Y θ)]
  refine (rare_le X Y θ).trans (exp_le_one_iff.mpr ?_)
  linarith [sq_nonneg (rest X Y (fraction θ))]

lemma rare_meas (X Y : ℝ) : Measurable (rare X Y) := by
  refine Measurable.ite (measurableSet_lt measurable_const (fraction_meas.mul_const X)) ?_
    measurable_const
  exact measurable_exp.comp ((((rest_cont X Y).measurable.comp fraction_meas).pow_const 2).neg)

/-- Kernel bounds with constants that do not see the truncation. -/
structure Tame (b : Kernel) (M₁ g₀ r₀ : ℝ) : Prop where
  cut : Cutoff b
  upper : effective b ≤ M₁
  lower : g₀ ≤ effective b
  shape : ∃ β : ℝ → ℝ, Measurable β ∧ AntitoneOn β (Ioc 0 π) ∧
    ∀ θ ∈ Ioc (0:ℝ) π, 0 ≤ β θ ∧ r₀*β θ ≤ b θ ∧ b θ ≤ β θ

private lemma reflect (f : ℝ → ℝ) (hf : ∀ θ, f (π-θ) = f θ) (hc : IntervalIntegrable f volume 0 π) :
    (∫ θ in (0:ℝ)..π, f θ) = 2*∫ θ in (0:ℝ)..(π/2), f θ := by
  have h0 := pi_pos
  have h1 : IntervalIntegrable f volume 0 (π/2) := hc.mono_set (by
    rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable f volume (π/2) π := hc.mono_set (by
    rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h3 := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) f π
  rw [sub_zero,show π-π/2 = π/2 by ring] at h3
  rw [← h3]
  simp only [hf]
  ring

/-- Initial intervals: the rare outcomes against all collisions that matter. -/
lemma rare_interval (hY : 32 ≤ Y) (hXY : Y ≤ X) : ∀ Λ ∈ Icc 0 π,
    (∫ θ in Ioc 0 Λ, rare X Y θ * sin θ) ≤
      ∫ θ in Ioc 0 Λ, 32*π/√Y * (cut X θ * sin θ) := by
  have hp := pi_pos
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hg : Measurable (fun θ => rare X Y θ * sin θ) := (rare_meas X Y).mul measurable_sin
  have hh : Measurable (fun θ => cut X θ * sin θ) := (cut_meas X).mul measurable_sin
  have hi {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ θ, |f θ| ≤ 1) (B : ℝ) : IntegrableOn f (Ioc 0 B) :=
    (integrable_const 1).mono' hf.aestronglyMeasurable (ae_of_all _ h)
  have hg1 (θ : ℝ) : |rare X Y θ * sin θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (rare_abs _ _ _) (abs_nonneg _) (abs_sin_le_one θ)
  have hh1 (θ : ℝ) : |cut X θ * sin θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (cut_abs _ _) (abs_nonneg _) (abs_sin_le_one θ)
  have hs (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ π) : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0.le h1
  have hsq : 0 < √Y := sqrt_pos.mpr hY0
  let κ := 16*π/√Y
  have hκ : 0 < κ := by unfold κ; positivity
  -- the first half of the angles
  have half (Λ : ℝ) (h0 : 0 ≤ Λ) (h1 : Λ ≤ π/2) :
      (∫ θ in Ioc 0 Λ, rare X Y θ * sin θ) ≤ κ * ∫ θ in Ioc 0 Λ, cut X θ * sin θ := by
    have hh0 : 0 ≤ ∫ θ in Ioc 0 Λ, cut X θ * sin θ := setIntegral_nonneg measurableSet_Ioc
      fun θ hθ => mul_nonneg (cut_nonneg _ _) (hs θ hθ.1 (by linarith [hθ.2]))
    rcases h0.eq_or_lt with h | h0
    · rw [← h]; simp
    rcases le_or_gt (part Λ*X) (Y/16) with h | h
    · have : (∫ θ in Ioc 0 Λ, rare X Y θ * sin θ) = ∫ θ in Ioc 0 Λ, (0:ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have h2 := part_mono hθ.1.le hθ.2 (by linarith)
        have h3 := (part_half hθ.1.le (hθ.2.trans h1)).2
        have h4 : ¬ Y/16 < fraction θ*X := by
          rw [h3,not_lt]
          exact (mul_le_mul_of_nonneg_right h2 hX0.le).trans h
        change rare X Y θ * sin θ = 0
        rw [rare,ite_eq_right h4,zero_mul]
      rw [this,integral_zero]
      exact mul_nonneg hκ.le hh0
    have hpart := part_pos h0 (by linarith)
    have a1 : (∫ θ in Ioc 0 Λ, rare X Y θ * sin θ) ≤ 4*π*√(part Λ/X) := by
      refine le_trans ?_ (rare_initial hX0 hY0 h0 h1)
      rw [intervalIntegral.integral_of_le h0.le]
      refine setIntegral_mono_on (hi hg hg1 Λ) ?_ measurableSet_Ioc fun θ hθ => ?_
      · have : Continuous (fun θ => exp (-(rest X Y (part θ))^2) * sin θ) := by
          have := (rest_cont X Y).comp part_cont
          exact ((this.pow 2).neg.rexp).mul continuous_sin
        exact (this.integrableOn_Icc (a:=0) (b:=Λ)).mono_set Ioc_subset_Icc_self
      · rw [← (part_half hθ.1.le (hθ.2.trans h1)).2]
        exact mul_le_mul_of_nonneg_right (rare_le _ _ _) (hs θ hθ.1 (by linarith [hθ.2]))
    have a2 : part Λ ≤ ∫ θ in Ioc 0 Λ, cut X θ * sin θ := by
      refine (common_initial (X:=X) h0 h1 (by linarith)).trans_eq ?_
      rw [intervalIntegral.integral_of_le h0.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      change min 1 (part θ*X) * sin θ = cut X θ * sin θ
      rw [cut,(part_half hθ.1.le (hθ.2.trans h1)).2,abs_of_pos hX0]
    have a3 : √(part Λ/X) ≤ 4*part Λ/√Y := by
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [div_pow,mul_pow,sq_sqrt hY0.le,div_le_div_iff₀ hX0 hY0]
      have := mul_le_mul_of_nonneg_left h.le hpart.le
      nlinarith only [this]
    calc
      _ ≤ 4*π*(4*part Λ/√Y) := a1.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
      _ = κ*part Λ := by unfold κ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 hκ.le
  intro Λ hΛ
  rw [integral_const_mul]
  have hκ2 : 32*π/√Y = 2*κ := by unfold κ; ring
  rw [hκ2]
  have hh0 (Λ : ℝ) (h1 : Λ ≤ π) : 0 ≤ ∫ θ in Ioc 0 Λ, cut X θ * sin θ :=
    setIntegral_nonneg measurableSet_Ioc
      fun θ hθ => mul_nonneg (cut_nonneg _ _) (hs θ hθ.1 (hθ.2.trans h1))
  rcases le_total Λ (π/2) with h | h
  · have := half Λ hΛ.1 h
    have h2 := mul_nonneg hκ.le (hh0 Λ hΛ.2)
    linarith
  · have b1 : (∫ θ in Ioc 0 Λ, rare X Y θ * sin θ) ≤ ∫ θ in Ioc 0 π, rare X Y θ * sin θ := by
      refine setIntegral_mono_set (hi hg hg1 π) ?_
        (ae_of_all _ fun θ (hθ : θ ∈ Ioc 0 Λ) => (⟨hθ.1,hθ.2.trans hΛ.2⟩ : θ ∈ Ioc 0 π))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact mul_nonneg (rare_nonneg _ _ _) (hs θ hθ.1 hθ.2)
    have b2 : (∫ θ in Ioc 0 (π/2), cut X θ * sin θ) ≤ ∫ θ in Ioc 0 Λ, cut X θ * sin θ := by
      refine setIntegral_mono_set (hi hh hh1 Λ) ?_
        (ae_of_all _ fun θ (hθ : θ ∈ Ioc 0 (π/2)) => (⟨hθ.1,hθ.2.trans h⟩ : θ ∈ Ioc 0 Λ))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact mul_nonneg (cut_nonneg _ _) (hs θ hθ.1 (hθ.2.trans hΛ.2))
    have b3 : (∫ θ in Ioc 0 π, rare X Y θ * sin θ) =
        2*∫ θ in Ioc 0 (π/2), rare X Y θ * sin θ := by
      have := reflect (fun θ => rare X Y θ * sin θ) (fun θ => by
        have : fraction (π-θ) = fraction θ := by unfold fraction; rw [cos_pi_sub,abs_neg]
        change rare X Y (π-θ) * sin (π-θ) = _
        rw [sin_pi_sub,rare,this,rare])
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr (hi hg hg1 π))
      rwa [intervalIntegral.integral_of_le hp.le,
        intervalIntegral.integral_of_le (by linarith)] at this
    have b4 := half (π/2) (by linarith) le_rfl
    have b5 := mul_le_mul_of_nonneg_left b2 hκ.le
    rw [b3] at b1
    linarith

/-- Rare outcomes are a small part of the collisions that matter. -/
theorem rare_mean (hb : Tame b M₁ g₀ r₀) (hr₀ : 0 < r₀) (hY : 32 ≤ Y) (hXY : Y ≤ X) :
    angleMean b (rare X Y) ≤ 32*π/√Y/r₀ * gain b X := by
  obtain ⟨β,hβm,hβa,hβ⟩ := hb.shape
  obtain ⟨A,hA,ha⟩ := hb.cut.bound
  have hp := pi_pos
  have hY0 : 0 < Y := by linarith
  let κ := 32*π/√Y
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hβA (θ : ℝ) (hθ : θ ∈ Ioc 0 π) : β θ ≤ A/r₀ := by
    rw [le_div_iff₀ hr₀,mul_comm]
    exact (hβ θ hθ).2.1.trans (ha θ ⟨hθ.1.le,hθ.2⟩)
  let g := fun θ => rare X Y θ * sin θ
  let h := fun θ => κ * (cut X θ * sin θ)
  have hgm : Measurable g := (rare_meas X Y).mul measurable_sin
  have hhm : Measurable h := ((cut_meas X).mul measurable_sin).const_mul κ
  have hg1 (θ : ℝ) : |g θ| ≤ 1+κ := by
    have : |g θ| ≤ 1 := by
      unfold g
      rw [abs_mul]; exact mul_le_one₀ (rare_abs _ _ _) (abs_nonneg _) (abs_sin_le_one θ)
    linarith
  have hh1 (θ : ℝ) : |h θ| ≤ 1+κ := by
    have : |cut X θ * sin θ| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (cut_abs _ _) (abs_nonneg _) (abs_sin_le_one θ)
    unfold h
    rw [abs_mul,abs_of_nonneg hκ]
    linarith [mul_le_mul_of_nonneg_left this hκ]
  have hmaj := majorize hp.le hβm hβa (fun θ hθ => (hβ θ hθ).1) hβA hgm hhm hg1 hh1
    (rare_interval hY hXY)
  have hβi {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ θ, |f θ| ≤ 1+κ) :
      IntegrableOn (fun θ => β θ * f θ) (Ioc 0 π) := by
    refine (integrable_const (A/r₀*(1+κ))).mono' (hβm.mul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hβ θ hθ).1]
    exact mul_le_mul (hβA θ hθ) (h θ) (abs_nonneg _) (by positivity)
  have h1 : (∫ θ in Ioc 0 π, b θ * (rare X Y θ * sin θ)) ≤ ∫ θ in Ioc 0 π, β θ * g θ :=
    setIntegral_mono_on (angle_part hb.cut (rare_meas X Y) (rare_abs X Y)) (hβi hgm hg1)
      measurableSet_Ioc fun θ hθ => mul_le_mul_of_nonneg_right (hβ θ hθ).2.2
        (mul_nonneg (rare_nonneg _ _ _) (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2))
  have h2 : (∫ θ in Ioc 0 π, β θ * h θ) ≤ ∫ θ in Ioc 0 π, κ/r₀*(b θ * (cut X θ * sin θ)) := by
    refine setIntegral_mono_on (hβi hhm hh1)
      ((angle_part hb.cut (cut_meas X) (cut_abs X)).const_mul _) measurableSet_Ioc fun θ hθ => ?_
    have h3 : β θ ≤ b θ/r₀ := by
      rw [le_div_iff₀ hr₀,mul_comm]
      exact (hβ θ hθ).2.1
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg hκ (mul_nonneg (cut_nonneg _ _)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)))).trans_eq ?_
    ring
  rw [integral_const_mul] at h2
  have := h1.trans (hmaj.trans h2)
  unfold gain angleMean
  change _ ≤ κ/r₀ * _
  linarith

/-- Mean over the directions, after averaging over the mirror image. -/
theorem mirror_bound (h : CollisionGeometry) (hb : Cutoff b) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hR : Measurable R) (hC : ∀ θ, |R θ| ≤ C) {v w : V} (hvw : v-w ≠ 0)
    (hle : ∀ u, ‖u‖ = 1 → (pairChange ψ e v w u + pairChange ψ e v w (mirror (v-w) u))/2 ≤
      R (angle (v-w) u)) :
    pairMean γ b ψ e v w ≤ ‖v-w‖^γ * angleMean b R := by
  let f := fun u => rate γ b v w u * pairChange ψ e v w u
  let T := mirror (v-w)
  have hq : 0 ≤ ‖v-w‖^γ := rpow_nonneg (norm_nonneg _) _
  have hm : MeasurePreserving T angular angular := mirror_law _ hvw
  have hf : Integrable f angular := pair_integrable hb hψ γ e v w
  have hfm : Integrable f (angular.map T) := by rwa [hm.map_eq]
  have he := integral_map hm.measurable.aemeasurable hfm.aestronglyMeasurable
  rw [hm.map_eq] at he
  have hi : Integrable (fun u => f (T u)) angular :=
    (integrable_map_measure hfm.aestronglyMeasurable hm.measurable.aemeasurable).mp hfm
  obtain ⟨hp,hpe⟩ := polar_mean h hb hR hC hvw
  rw [← hpe,← integral_const_mul]
  calc
    pairMean γ b ψ e v w = ∫ u, (f u + f (T u)) / 2 ∂angular := by
      rw [integral_div,integral_add hf hi,← he]
      change (∫ u, f u ∂angular) = _
      ring
    _ ≤ _ := by
      refine integral_mono_ae ((hf.add hi).div_const _) (hp.const_mul _) ?_
      filter_upwards [angular_unit] with u hu
      have hn := mul_nonneg hq (hb.1.2 (angle (v-w) u) ⟨angle_nonneg ..,angle_le_pi ..⟩)
      have h1 := mul_le_mul_of_nonneg_left (hle u hu) hn
      change (rate γ b v w u * pairChange ψ e v w u +
        rate γ b v w (T u) * pairChange ψ e v w (T u))/2 ≤ _
      have h2 : rate γ b v w (T u) = rate γ b v w u := by unfold rate T; rw [mirror_angle hvw]
      rw [h2]
      unfold rate
      linarith only [h1]

end KacRelaxation.Create
