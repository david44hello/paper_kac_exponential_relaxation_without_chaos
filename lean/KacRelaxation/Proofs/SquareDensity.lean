-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Radial
public import KacRelaxation.Proofs.MixGaussian
public import KacRelaxation.Proofs.CollisionAngle

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KacRelaxation.Temp

variable {μ : Measure ℝ} {w : ℝ → ℝ} {β : ℝ}

/-- A tilt has a density that is at most a multiple of a Gaussian. -/
lemma tilt_density (h : GaussianTilt μ w β) : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∃ d : ℝ → ℝ, Measurable d ∧
    (∀ x, 0 ≤ d x) ∧ (∀ x, d x ≤ C*exp (-a*x^2)) ∧ μ = law volume d := by
  obtain ⟨C,hC⟩ := h.upper
  have hC0 : 0 < C := (h.positive 0).trans_le (hC 0)
  have hw := h.continuous.measurable
  have hm : Measurable fun x => exp (β*x^2)*w x := by fun_prop
  refine ⟨C,1/2-β,hC0,by linarith [h.exponent],fun x => gaussianPDFReal 0 1 x*(exp (β*x^2)*w x),
    (measurable_gaussianPDFReal 0 1).mul hm,fun x => ?_,fun x => ?_,?_⟩
  · exact mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (mul_nonneg (exp_pos _).le (h.positive x).le)
  · have h1 : gaussianPDFReal 0 1 x ≤ exp (-(x^2)/2) := by
      have h2 : (√(2*π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [pi_gt_three]))
      have h3 : gaussianPDFReal 0 1 x = (√(2*π))⁻¹*exp (-(x^2)/2) := by
        unfold gaussianPDFReal
        simp
      rw [h3]
      exact (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans (one_mul _).le
    calc gaussianPDFReal 0 1 x*(exp (β*x^2)*w x) ≤ exp (-(x^2)/2)*(exp (β*x^2)*C) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left (hC x) (exp_pos _).le)
            (mul_nonneg (exp_pos _).le (h.positive x).le) (exp_pos _).le
      _ = C*exp (-(1/2-β)*x^2) := by
        rw [← mul_assoc,← exp_add,mul_comm]
        congr 2
        ring
  · rw [h.formula,standard_real,gaussianReal_of_var_ne_zero _ one_ne_zero]
    unfold law
    rw [← withDensity_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hm.ennreal_ofReal.aemeasurable]
    congr 1
    funext x
    change gaussianPDF 0 1 x*ENNReal.ofReal _ = _
    rw [gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- The square of a tilted variable has a finite second moment. -/
lemma tilt_fourth (h : GaussianTilt μ w β) : Integrable (fun x : ℝ => x^4) μ := by
  obtain ⟨C,a,hC,ha,d,hd,hd0,hdC,hμ⟩ := tilt_density h
  rw [hμ]
  unfold law
  rw [integrable_withDensity_iff hd.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have h1 : Integrable fun x : ℝ => C*(x^4*exp (-a*x^2)) := by
    have h2 := integrable_rpow_mul_exp_neg_mul_sq ha (s:=4) (by norm_num)
    refine (h2.congr (ae_of_all _ fun x => ?_)).const_mul C
    change x^(4:ℝ)*exp (-a*x^2) = x^4*exp (-a*x^2)
    congr 1
    exact_mod_cast rpow_natCast x 4
  refine h1.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [ENNReal.toReal_ofReal (hd0 x),Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hd0 x))]
  calc x^4*d x ≤ x^4*(C*exp (-a*x^2)) := mul_le_mul_of_nonneg_left (hdC x) (by positivity)
    _ = _ := by ring

/-- Lebesgue measure of the plane in terms of the square of the radius. -/
lemma plane_square {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ p : ℝ × ℝ, Q (p.1^2+p.2^2) ≤ ENNReal.ofReal π*∫⁻ y, Q y := by
  rw [Fast.plane_radial hQ]
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s:=Ioi (0:ℝ)) (f:=fun r => r^2) (f':=fun r => 2*r)
    measurableSet_Ioi (fun r _ => by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun r hr t ht hrt => by
      have hr : 0 < r := hr
      have ht : 0 < t := ht
      exact (pow_left_inj₀ hr.le ht.le two_ne_zero).mp hrt) Q
  have h2 : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (|2*r|) * Q (r^2) =
      ENNReal.ofReal 2*∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*Q (r^2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    change ENNReal.ofReal (|2*r|) * Q (r^2) = ENNReal.ofReal 2*(ENNReal.ofReal r*Q (r^2))
    rw [abs_of_pos (by positivity),ENNReal.ofReal_mul zero_le_two,mul_assoc]
  rw [h2] at h1
  calc _ = ENNReal.ofReal π*(ENNReal.ofReal 2*∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*Q (r^2)) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul pi_pos.le,mul_comm π 2]
    _ ≤ _ := by
      rw [← h1]
      exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- The sum of two squares has a bounded density. -/
lemma two_squares (h : GaussianTilt μ w β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ → ℝ≥0∞, Measurable Q →
    ∫⁻ x : Walk 0, Q (energy x) ∂(Measure.pi fun _ : Idx 0 => μ) ≤ ENNReal.ofReal C*∫⁻ y, Q y := by
  let _ := h.prob
  obtain ⟨C,a,hC,ha,d,hd,hd0,hdC,hμ⟩ := tilt_density h
  refine ⟨C*C*π,by positivity,fun Q hQ => ?_⟩
  have hb (g : ℝ → ℝ≥0∞) (hg : Measurable g) : ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal C*∫⁻ x, g x := by
    rw [hμ]
    unfold law
    rw [lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hg,← lintegral_const_mul _ hg]
    refine lintegral_mono fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal ((hdC x).trans ?_)) le_rfl
    have h1 : exp (-a*x^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact (mul_le_mul_of_nonneg_left h1 hC.le).trans (mul_one C).le
  have hm : Measurable fun p : ℝ × ℝ => Q (p.1^2+p.2^2) := hQ.comp (by fun_prop)
  have e1 : ∫⁻ x : Walk 0, Q (energy x) ∂(Measure.pi fun _ : Idx 0 => μ) =
      ∫⁻ p : ℝ × ℝ, Q (p.1^2+p.2^2) ∂μ.prod μ := by
    have hmp := measurePreserving_finTwoArrow μ
    rw [← hmp.map_eq,lintegral_map hm hmp.measurable]
    refine lintegral_congr fun x => ?_
    change Q (∑ i : Fin 2, ‖x i‖^2) = Q (x 0^2+x 1^2)
    rw [Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rw [e1,lintegral_prod _ hm.aemeasurable]
  have h2 : ∫⁻ x, ∫⁻ y, Q (x^2+y^2) ∂μ ∂μ ≤ ENNReal.ofReal C*∫⁻ x, ENNReal.ofReal C*∫⁻ y, Q (x^2+y^2) := by
    refine (lintegral_mono fun x => hb _ (hm.comp measurable_prodMk_left)).trans (hb _ ?_)
    exact (hm.lintegral_prod_right').const_mul _
  refine h2.trans ?_
  rw [lintegral_const_mul _ hm.lintegral_prod_right',← mul_assoc,← ENNReal.ofReal_mul hC.le]
  have e2 : ∫⁻ x : ℝ, ∫⁻ y : ℝ, Q (x^2+y^2) = ∫⁻ p : ℝ × ℝ, Q (p.1^2+p.2^2) := by
    rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
  rw [e2,ENNReal.ofReal_mul (by positivity : 0 ≤ C*C),mul_assoc]
  exact mul_le_mul' le_rfl (plane_square hQ)

lemma square_meas : Measurable fun x : ℝ => x^2 := by fun_prop

/-- The sum of the squares in terms of the law of one square. -/
lemma square_sum [IsProbabilityMeasure μ] {s : ℕ → ℝ → ℝ} (hs : EnergyPDF μ s) (n : ℕ) :
    (Measure.pi fun _ : Idx n => μ.map fun x => x^2).map (fun y => ∑ i, y i) = law volume (s n) := by
  have _ : IsProbabilityMeasure (μ.map fun x : ℝ => x^2) :=
    (Measure.isProbabilityMeasure_map_iff square_meas.aemeasurable).mpr inferInstance
  have h1 := Measure.pi_map_pi (μ:=fun _ : Idx n => μ) (f:=fun _ x => x^2) fun _ => square_meas.aemeasurable
  have h2 : Measurable fun (x : Walk n) (i : Idx n) => x i^2 :=
    Measurable.of_eval fun i => (measurable_pi_apply i).pow_const 2
  rw [← h1,Measure.map_map (by fun_prop) h2,← hs n]
  congr 1
  funext x
  change ∑ i, x i^2 = ∑ i, ‖x i‖^2
  simp only [Real.norm_eq_abs,sq_abs]

/-- The variance of the square is positive, because the law has no atoms. -/
lemma square_variance (h : GaussianTilt μ w β) : 0 < ∫ x, (x^2-1)^2 ∂μ := by
  let _ := h.prob
  obtain ⟨C,a,hC,ha,d,hd,hd0,hdC,hμ⟩ := tilt_density h
  have hi : Integrable (fun x : ℝ => (x^2-1)^2) μ := by
    have h4 := tilt_fourth h
    refine ((h4.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ fun x => ?_))
    change ‖(x^2-1)^2‖ ≤ x^4+1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg x]
  refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (x^2-1)) hi).mp h0.symm
  have hac : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have h2 : ∀ᵐ x ∂μ, x ∉ ({1,-1} : Set ℝ) :=
    hac.ae_le ((Set.toFinite ({1,-1} : Set ℝ)).measure_zero volume |> measure_eq_zero_iff_ae_notMem.mp)
  obtain ⟨x,h3,h4⟩ := (h1.and h2).exists
  have h3 : (x^2-1)^2 = 0 := h3
  have h5 : x^2 = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.mp h3]
  rcases mul_eq_zero.mp (show (x-1)*(x+1) = 0 by linear_combination h5) with h6 | h6
  · exact h4 (by simp [show x = 1 by linarith])
  · exact h4 (by simp [show x = -1 by linarith])

/-- The step of Lemma 3.3 in front of the local limit theorem. Squares of tilted variables satisfy its hypotheses, so
the densities of sums of squares converge, here at every point. -/
theorem square_clt (clt : DensityCLT) (h : GaussianTilt μ w β) (h2 : (∫ x, x^2 ∂μ) = 1) {s : ℕ → ℝ → ℝ}
    (hs : RadialDensities μ s) : LocalNormal s := by
  let _ := h.prob
  have hs0 (n : ℕ) (x : ℝ) : 0 ≤ s n x := by
    rcases le_or_gt x 0 with hx | hx
    · exact (hs.zero n x hx).ge
    · exact (hs.positive n x hx).le
  set v := ∫ x, (x^2-1)^2 ∂μ with hv
  have hv0 : 0 < v := square_variance h
  have hp : IsProbabilityMeasure (μ.map fun x : ℝ => x^2) :=
    (Measure.isProbabilityMeasure_map_iff square_meas.aemeasurable).mpr inferInstance
  have c1 : Integrable (fun y : ℝ => y^2) (μ.map fun x => x^2) := by
    rw [integrable_map_measure (by fun_prop) square_meas.aemeasurable]
    refine (tilt_fourth h).congr (ae_of_all _ fun x => ?_)
    change x^4 = (x^2)^2
    ring
  have c2 : ∫ y, y ∂(μ.map fun x : ℝ => x^2) = 1 := by
    rw [integral_map square_meas.aemeasurable (by fun_prop)]
    exact h2
  have c3 : ∫ y, (y-1)^2 ∂(μ.map fun x : ℝ => x^2) = v := by
    rw [integral_map square_meas.aemeasurable (by fun_prop)]
  obtain ⟨C,hC,hQ⟩ := two_squares h
  have c4 : ∀ᵐ y, s 0 y ≤ C := by
    have h3 : (fun y => ENNReal.ofReal (s 0 y)) ≤ᵐ[volume] fun _ => ENNReal.ofReal C := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hs.measurable 0).ennreal_ofReal fun A hA _ => ?_
      have h4 := hQ (A.indicator 1) (measurable_one.indicator hA)
      have h5 : Measurable fun x : Walk 0 => energy x := by unfold energy; fun_prop
      have h6 : ∫⁻ x : Walk 0, A.indicator 1 (energy x) ∂(Measure.pi fun _ : Idx 0 => μ) =
          ∫⁻ y in A, ENNReal.ofReal (s 0 y) := by
        rw [← lintegral_map (f:=A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator hA) h5,hs.pdf 0,
          lintegral_indicator_one hA]
        exact withDensity_apply _ hA
      rw [h6,lintegral_indicator_one hA] at h4
      rw [setLIntegral_const]
      exact h4
    exact h3.mono fun y hy => (ENNReal.ofReal_le_ofReal_iff hC).mp hy
  refine ⟨hs.measurable,hs0,(√(2*π*v))⁻¹,2*v,by positivity,by positivity,fun ε hε => ?_⟩
  have g1 := clt _ 1 v hp c1 c2 c3 hv0 s hs.measurable hs0 (square_sum hs.pdf) ⟨0,C,c4⟩ ε hε
  have hN : Tendsto (fun n : ℕ => Count n) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have g2 : Tendsto (fun n : ℕ => (√(2*π*v))⁻¹*exp (-(Count n/(2*v)))) atTop (𝓝 0) := by
    have h3 := (tendsto_exp_neg_atTop_nhds_zero.comp (hN.atTop_div_const (by positivity : 0 < 2*v))).const_mul
      (√(2*π*v))⁻¹
    rwa [mul_zero] at h3
  filter_upwards [g1,g2.eventually (eventually_le_nhds hε)] with n k1 k2 z
  have hn : 0 < Count n := by unfold Count; positivity
  rcases lt_or_ge z (Count n) with hz | hz
  · let G : ℝ → ℝ := fun t => |√(Count n)*s n (1*Count n+t)-(√(2*π*v))⁻¹*exp (-(t^2)/(2*v*Count n))|
    have hG : ContinuousAt G (-z) := by
      have h3 : ContinuousAt (s n) (1*Count n+-z) :=
        (hs.cont n).continuousAt (Ioi_mem_nhds (by linarith))
      have h4 : ContinuousAt (fun t => s n (1*Count n+t)) (-z) :=
        ContinuousAt.comp (g:=s n) (f:=fun t => 1*Count n+t) h3 (by fun_prop)
      exact ((continuousAt_const.mul h4).sub (by fun_prop)).abs
    have h5 : G (-z) ≤ ε := by
      by_contra hlt
      push Not at hlt
      obtain ⟨t,ht1,ht2⟩ := (Measure.dense_of_ae k1).inter_nhds_nonempty (hG.eventually (eventually_gt_nhds hlt))
      exact absurd ht1 (not_le.mpr ht2)
    have h6 : G (-z) = |√(Count n)*s n (Count n-z)-(√(2*π*v))⁻¹*exp (-(z^2)/(2*v*Count n))| := by
      change |√(Count n)*s n (1*Count n+-z)-(√(2*π*v))⁻¹*exp (-((-z)^2)/(2*v*Count n))| = _
      rw [one_mul,neg_sq,← sub_eq_add_neg]
    rwa [h6] at h5
  · rw [hs.zero n _ (by linarith),mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) k2
    rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hz hz hn.le (hn.le.trans hz)]

end KacRelaxation.Temp
