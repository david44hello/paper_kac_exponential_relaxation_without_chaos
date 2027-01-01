-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CollisionAngle
public import KacRelaxation.Proofs.FastCorollary

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {γ a m U : ℝ} {b : Kernel}

/-- All constants that depend only on the bounds of the kernel. -/
lemma choose_rates (inp : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (ha : 0 < a) (hm : 0 < m)
    {C₀ : ℝ} (hC : 1 ≤ C₀) :
    ∃ A r c l₀ S₀ κ K K₂ : ℝ, ∀ b : Kernel, Angular b → Lower b a m → Upper b U →
      Rates γ A r c l₀ S₀ κ K K₂ C₀ (atZero b) := by
  obtain ⟨r,c,l₀,hr,hr2,hc,hl₀,hrate⟩ := rate_low inp hγ ha hm
  obtain ⟨K,hK0,hK⟩ := slow_energy
  obtain ⟨K₂,hK₂,hK₂'⟩ := normal_energy
  let A := max U 0
  have hA0 : 0 ≤ A := le_max_right _ _
  let S₀ := 5+128*A/c
  have hS5 : 5 ≤ S₀ := by unfold S₀; have : 0 ≤ 128*A/c := by positivity
                          linarith
  have hS : 8*A*exp (-S₀/2) ≤ c/8 := by
    have h1 : S₀/2 ≤ exp (S₀/2) := by linarith [add_one_le_exp (S₀/2)]
    have h2 : exp (-S₀/2) = (exp (S₀/2))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [h2,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h3 : 128*A ≤ c*S₀ := by
      unfold S₀
      have : c*(128*A/c) = 128*A := by field_simp
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  let p := (normal (slow 8)).toReal
  have hp : 0 < p := ENNReal.toReal_pos (slow_normal (by norm_num)) (measure_ne_top _ _)
  let κ := min (1/8) (exp (-S₀)/8*p)
  refine ⟨A,r,c,l₀,S₀,κ,K,K₂,fun b hb hlow hup => ?_⟩
  have hb' : Angular (atZero b) := by
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const hb.1,fun θ hθ => ?_⟩
    unfold atZero
    split
    · exact le_rfl
    · exact hb.2 θ hθ
  have hlow' : Lower (atZero b) a m := ⟨hlow.1,hlow.2.1,hlow.2.2.1,fun θ hθ => by
    unfold atZero; rw [ite_eq_right hθ.1.ne']; exact hlow.2.2.2 θ hθ⟩
  exact {
    hγ := hγ, hg := hg, hA0 := hA0, hb := hb', hr := hr, hr2 := hr2, hc := hc, hl₀ := hl₀
    hA := fun θ hθ => by
      unfold atZero
      split
      · exact hA0
      · rename_i h
        exact (hup θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm h),hθ.2⟩).trans (le_max_left _ _)
    hrate := fun l hl n i j hij x h1 h2 h3 => hrate (atZero b) hb' hlow' l hl n i j hij x h1 h2 h3
    h5 := hS5, hS := hS
    hκ0 := lt_min (by norm_num) (by positivity)
    hκ1 := min_le_left _ _
    hκ2 := min_le_right _ _
    hK0 := hK0, hK := hK, hK₂ := hK₂, hK₂' := hK₂', hC := hC }

lemma atZero_cutoff (hb : Angular b) (hlow : Lower b a m) (hup : Upper b U) : Cutoff b :=
  ⟨hb,⟨a,m,hlow⟩,U,hup⟩

/-- Final constant in the bound of the average. -/
def meanConst (γ A r c κ K K₂ C₀ : ℝ) : ℝ :=
  stepConst A K K₂ C₀/(κ*c)*((1-r^(-(γ/2)))⁻¹ + (1-r^(-(1:ℝ)))⁻¹)

/-- Corollary 5.7. The constants depend only on γ and the bounds of b. It has no outside input. -/
theorem fast_information (hγ : 0 < γ) (hg : γ ≤ 1) : Average γ a m U := by
  have inp : CollisionGeometry := collision_geometry
  by_cases ham : 0 < a ∧ 0 < m
  swap
  · refine ⟨1,1,0,one_pos,one_pos,fun b _ hlow => absurd ⟨hlow.1,hlow.2.2.1⟩ ham⟩
  obtain ⟨C₀,hC₀,href⟩ := reference_bounded local_limit
  obtain ⟨A,r,c,l₀,S₀,κ,K,K₂,hrates⟩ := choose_rates (U:=U) inp hγ hg ham.1 ham.2 hC₀
  let Z := meanConst γ A r c κ K K₂ C₀
  refine ⟨4*(|Z|+1),2*(|l₀|+1),18,by positivity,by positivity,?_⟩
  intro b hb hlow hup n hn F hF hBdd hdd l t hl ht
  have k := hrates b hb hlow hup
  let _ := gas_probability n
  have hcut : Cutoff b := atZero_cutoff hb hlow hup
  obtain ⟨B₀,hB₀⟩ := hBdd
  obtain ⟨d,hd,hd'⟩ := hdd
  have hdB : d ≤ B₀ := by
    obtain ⟨v,h1,h2⟩ := (hB₀.and hd').exists
    exact h2.trans h1
  have hB : 0 < B₀ := hd.trans_le hdB
  obtain ⟨f,R,hR0,hfm,hfb,hfF,hstep⟩ := time_step inp hcut hγ.le hF hd hdB hd' hB₀
  have hl48 := k.hl₀
  have hl₀a : |l₀| = l₀ := abs_of_nonneg (by linarith)
  rw [hl₀a] at hl
  -- a level a little below l without particles exactly on it
  obtain ⟨x,hx,hxs⟩ := level_generic n (show l/2 < l by linarith)
  have hxl : l₀ ≤ x := by linarith [hx.1]
  have hx0 : 0 < x := by linarith
  obtain ⟨δ₀,hδ₀,hsh⟩ := href n hn
  have hN : 0 < Count n := by unfold Count; positivity
  have hLB : 0 ≤ logBound d B₀ C₀ := logBound_nonneg hC₀
  have hFB : 0 ≤ 2*(Count n)^2*fluxBound n γ d A B₀ C₀ := by
    have := topRate_nonneg (n:=n) (γ:=γ) k.hA0
    unfold fluxBound; positivity
  let δ₁ := min (min δ₀ 1) (1/(2*(Count n)^2*fluxBound n γ d A B₀ C₀+1))
  have hδ₁ : 0 < δ₁ := by positivity
  let δ := fun k : ℕ => δ₁/((k:ℝ)+1)
  have hδp (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hδl (k : ℕ) : δ k ≤ δ₁ := div_le_self hδ₁.le (by linarith [k.cast_nonneg (α:=ℝ)])
  have hδ1 (k : ℕ) : δ k ≤ 1 := (hδl k).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδδ (k : ℕ) : δ k ≤ δ₀ := (hδl k).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδs (k : ℕ) : δ k*(2*(Count n)^2*fluxBound n γ d A B₀ C₀) ≤ 1 := by
    have h1 : δ k ≤ 1/(2*(Count n)^2*fluxBound n γ d A B₀ C₀+1) := (hδl k).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith [hδp k]
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ₁
    rw [mul_zero] at this
    exact this.congr fun k => by unfold δ; ring
  have hpos (k : ℕ) := (hsh (δ k) (hδp k) (hδδ k)).1
  have hR (k : ℕ) := (hsh (δ k) (hδp k) (hδδ k)).2
  let h := H (πN n) (F t)
  have hh : 0 ≤ h := H_nonneg (hF.1.1 t ht)
  have hf0 (s : ℝ) (v) : 0 ≤ f s v := hd.le.trans (hfb s v).1
  have hmass (s : ℝ) (hs : t ≤ s) : (∫⁻ v, ENNReal.ofReal (f s v) ∂πN n) = 1 := by
    have hs0 := ht.trans hs
    have hi := (density_integrable (hF.1.1 s hs0)).congr (hfF s hs0).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hf0 s)),
      integral_congr_ae (hfF s hs0),(hF.1.1 s hs0).mass,ENNReal.ofReal_one]
  have hent (s : ℝ) (hs : t ≤ s) : (∫⁻ v, rel (ENNReal.ofReal (f s v)) 1 ∂πN n) ≤
      ENNReal.ofReal h := by
    rw [entropy_sphere (hF.1.1 s (ht.trans hs)) hd (hfm s) (fun v => (hfb s v).1)
      (fun v => (hfb s v).2) (hfF s (ht.trans hs))]
    exact ENNReal.ofReal_le_ofReal (cutoff_entropy inp hcut hγ.le hF hB hB₀ ht hs)
  have hstep' : ∀ s u, 0 ≤ s → s ≤ u → (∀ᵐ v ∂πN n, |f u v - f s v| ≤ R*(u-s)) ∧
      ∀ᵐ v ∂πN n, |f u v - f s v - (u-s)*gasGenerator γ (atZero b) (f u) v| ≤ R*(u-s)^2 := by
    rw [atZero_generator inp hγ b n]
    exact hstep
  have avg (i : ℕ) := shell_average inp k (hδp i) (hδ1 i) (hpos i) (hR i) (hδs i) hd hfm hfb ht hh
    hR0 hmass hent hstep' hxl
  let bound := Z*(x^(-(γ/2))+x^(-(1:ℝ)))*(h+1)
  have hinfo (i : ℕ) (s : ℝ) : info x (lift (δ i) (f s)) = ENNReal.ofReal (level x (δ i) (f s)) := by
    obtain ⟨hBf,hGB⟩ := lift_finite (n:=n) (hpos i) fun v => (hfb s v).2
    exact (ENNReal.ofReal_toReal (info_real hx0 (lift_meas _ (hfm s)) hBf hGB).1).symm
  have hcont (i : ℕ) : ContinuousOn (fun s => level x (δ i) (f s)) (Icc t (t+1)) :=
    ((avg i).1 x hxl).mono fun s hs => hs.1
  have hint (i : ℕ) : (∫⁻ s in Icc t (t+1), info x (lift (δ i) (f s))) ≤ ENNReal.ofReal bound := by
    simp only [hinfo]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hcont i).integrableOn_Icc)
      (ae_of_all _ fun s => ENNReal.toReal_nonneg),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    exact ENNReal.ofReal_le_ofReal (avg i).2
  have hmeas (i : ℕ) : AEMeasurable (fun s => info x (lift (δ i) (f s)))
      (volume.restrict (Icc t (t+1))) := by
    simp only [hinfo]
    exact ((hcont i).aemeasurable measurableSet_Icc).ennreal_ofReal
  calc (∫⁻ s in Icc t (t+1), fastH l (F s))
      ≤ ∫⁻ s in Icc t (t+1), liminf (fun i => info x (lift (δ i) (f s))) atTop := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        have hs0 := ht.trans hs.1
        exact (fast_mono hx0.le hx.2.le (F s) (hF.1.1 s hs0)).trans
          (fast_limit direction_law (hF.1.1 s hs0) hd (hfm s) (fun v => (hfb s v).1)
            (fun v => (hfb s v).2) (hfF s hs0) (fun i => ⟨hδp i,hδ1 i⟩) hδ0 hpos hx0 hxs)
    _ ≤ liminf (fun i => ∫⁻ s in Icc t (t+1), info x (lift (δ i) (f s))) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal bound := by
        refine liminf_le_of_le (by isBoundedDefault) fun y hy => ?_
        obtain ⟨i,hi⟩ := hy.exists
        exact hi.trans (hint i)
    _ ≤ ENNReal.ofReal (4*(|Z|+1)*l^(-(γ/2))*(H (πN n) (F t)+1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have hl0 : 0 < l := by linarith
        have hx1 : 1 ≤ x := by linarith
        have p1 : x^(-(1:ℝ)) ≤ x^(-(γ/2)) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have p2 : x^(-(γ/2)) ≤ 2*l^(-(γ/2)) := by
          have q1 : x^(-(γ/2)) ≤ (l/2)^(-(γ/2)) :=
            rpow_le_rpow_of_nonpos (by linarith) hx.1.le (by linarith)
          have q2 : (l/2)^(-(γ/2)) = l^(-(γ/2))*2^(γ/2) := by
            rw [div_rpow hl0.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
          have q3 : (2:ℝ)^(γ/2) ≤ 2 := by
            have := rpow_le_rpow_of_exponent_le (one_le_two (α:=ℝ)) (show γ/2 ≤ 1 by linarith)
            rwa [rpow_one] at this
          rw [q2] at q1
          have := mul_le_mul_of_nonneg_left q3 (rpow_nonneg hl0.le (-(γ/2)))
          linarith
        have p3 : 0 ≤ x^(-(γ/2))+x^(-(1:ℝ)) := by positivity
        have p4 := mul_le_mul_of_nonneg_right (le_abs_self Z) p3
        have p5 := mul_le_mul_of_nonneg_left (show x^(-(γ/2))+x^(-(1:ℝ)) ≤ 4*l^(-(γ/2)) by linarith)
          (abs_nonneg Z)
        have p6 : 0 ≤ l^(-(γ/2)) := rpow_nonneg hl0.le _
        linarith

end KacRelaxation.Fast
