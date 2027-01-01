-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LimitMix

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

/-- Integration of a radial function in three dimensions. -/
lemma radial_integral : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ G : ℝ → ℝ≥0∞, Measurable G →
    ∫⁻ x : V, G ‖x‖ = ENNReal.ofReal σ₀ * ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y^2)*G y := by
  let μ : Measure V := volume
  have hs : μ.toSphere univ ≠ ∞ := measure_ne_top _ _
  have hs0 : μ.toSphere univ ≠ 0 := by
    rw [Ne,Measure.measure_univ_eq_zero]; exact μ.toSphere_ne_zero
  refine ⟨(μ.toSphere univ).toReal,ENNReal.toReal_pos hs0 hs,fun G hG => ?_⟩
  have hd : Module.finrank ℝ V - 1 = 2 := by simp
  have hGv : Measurable fun y : Ioi (0:ℝ) => G y := hG.comp measurable_subtypeVal
  rw [ENNReal.ofReal_toReal hs]
  calc ∫⁻ x : V, G ‖x‖ = ∫⁻ x in ({0}ᶜ : Set V), G ‖x‖ ∂μ := by rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set V), G ‖(x:V)‖ ∂(μ.comap (↑)) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl fun x => G ‖x‖).symm
    _ = ∫⁻ x, G x.2 ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)]
        simp
    _ = μ.toSphere univ * ∫⁻ y, G y ∂(Measure.volumeIoiPow 2) := by
        have hm : Measurable fun x : Metric.sphere (0:V) 1 × Ioi (0:ℝ) => G x.2 := hGv.comp measurable_snd
        rw [hd,lintegral_prod _ hm.aemeasurable]
        dsimp only
        rw [lintegral_const,mul_comm]
    _ = _ := by
        congr 1
        unfold Measure.volumeIoiPow
        rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hGv]
        exact lintegral_subtype_comap measurableSet_Ioi fun y : ℝ => ENNReal.ofReal (y^2)*G y

/-- Momentum and energy of two particles, in the coordinates momentum and half difference. -/
lemma pair_shift {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v : V, ∫⁻ w : V, h (v+w,‖v‖^2+‖w‖^2) = ∫⁻ p : V, ∫⁻ r : V, h (p,‖p‖^2/2+2*‖r‖^2) := by
  have h1 : Measurable fun q : V × V => h (q.1+q.2,‖q.1‖^2+‖q.2‖^2) := hh.comp (by fun_prop)
  have h2 : Measurable fun q : V × V => h (q.2,‖q.2-q.1‖^2+‖q.1‖^2) := hh.comp (by fun_prop)
  rw [lintegral_lintegral_swap h1.aemeasurable]
  have e1 (w : V) : ∫⁻ v : V, h (v+w,‖v‖^2+‖w‖^2) = ∫⁻ p : V, h (p,‖p-w‖^2+‖w‖^2) := by
    rw [← lintegral_sub_right_eq_self (fun v : V => h (v+w,‖v‖^2+‖w‖^2)) w]
    simp only [sub_add_cancel]
  simp_rw [e1]
  rw [lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_add_left_eq_self (fun w : V => h (p,‖p-w‖^2+‖w‖^2)) ((1/2:ℝ)•p)]
  refine lintegral_congr fun r => ?_
  congr 2
  have a1 : p-((1/2:ℝ)•p+r) = (1/2:ℝ)•p-r := by module
  rw [a1,norm_sub_sq_real,norm_add_sq_real,norm_smul]
  norm_num
  ring

lemma energy_change (a : ℝ) {g : ℝ → ℝ≥0∞} :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (4*y)*g (a+2*y^2) = ∫⁻ e in Ioi a, g e := by
  have him : (fun y : ℝ => a+2*y^2) '' Ioi 0 = Ioi a := by
    ext e
    simp only [mem_image,mem_Ioi]
    constructor
    · rintro ⟨y,hy,rfl⟩; have : 0 < y^2 := by positivity
      linarith
    · intro he
      refine ⟨√((e-a)/2),sqrt_pos.mpr (by linarith),?_⟩
      rw [sq_sqrt (by linarith)]; ring
  have hd (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) : HasDerivWithinAt (fun y : ℝ => a+2*y^2) (4*y) (Ioi 0) y := by
    have := (((hasDerivAt_pow 2 y).const_mul 2).const_add a).hasDerivWithinAt (s:=Ioi 0)
    refine this.congr_deriv ?_
    norm_num; ring
  have hinj : InjOn (fun y : ℝ => a+2*y^2) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : (0:ℝ) < x := hx
    have hy' : (0:ℝ) < y := hy
    have : x^2 = y^2 := by simp only at hxy; linarith
    exact (pow_left_inj₀ hx'.le hy'.le two_ne_zero).mp this
  rw [← him,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : (0:ℝ) < y := hy
  have h4 : |4*y| = 4*y := abs_of_pos (by positivity)
  rw [h4]

/-- The law of the momentum and the energy of two independent velocities. -/
def pairLaw (μ : Measure V) : Measure (V × ℝ) := tag μ ∗ tag μ

lemma pair_integral (μ : Measure V) [SFinite μ] {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂pairLaw μ = ∫⁻ v, ∫⁻ w, h (v+w,‖v‖^2+‖w‖^2) ∂μ ∂μ := by
  have _ : SFinite (tag μ) := by unfold tag; infer_instance
  unfold pairLaw
  rw [Measure.lintegral_conv hh]
  unfold tag
  have hm : Measurable fun x : V × ℝ => ∫⁻ y, h (x+y) ∂(μ.map mark) :=
    (hh.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [lintegral_map hm mark_meas]
  refine lintegral_congr fun v => ?_
  have hv : Measurable fun y : V × ℝ => h (mark v+y) := hh.comp (measurable_const_add _)
  rw [lintegral_map hv mark_meas]
  rfl

def bell (v : V) : ℝ := (2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)

lemma bell_pos (v : V) : 0 < bell v := by unfold bell; positivity
lemma bell_meas : Measurable fun v => ENNReal.ofReal (bell v) := by unfold bell; fun_prop

lemma bell_mul (v w : V) : bell v*bell w = ((2*π)^(-(3/2):ℝ))^2*exp (-(‖v‖^2+‖w‖^2)/2) := by
  unfold bell
  rw [show -(‖v‖^2+‖w‖^2)/2 = -‖v‖^2/2+-‖w‖^2/2 by ring,exp_add]
  ring

def weight₂ : ℝ := ((2*π)^(-(3/2):ℝ))^2
lemma weight₂_pos : 0 < weight₂ := by unfold weight₂; positivity

def heated (h : V × ℝ → ℝ≥0∞) (q : V × ℝ) : ℝ≥0∞ := ENNReal.ofReal (weight₂*exp (-q.2/2))*h q

lemma heated_meas {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) : Measurable (heated h) := by
  have : Measurable fun q : V × ℝ => ENNReal.ofReal (weight₂*exp (-q.2/2)) := by fun_prop
  exact this.mul hh

lemma normal_pair (hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v))
    {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v, ∫⁻ w, h (v+w,‖v‖^2+‖w‖^2) ∂normal ∂normal =
      ∫⁻ v : V, ∫⁻ w : V, heated h (v+w,‖v‖^2+‖w‖^2) := by
  rw [hd]
  have hsum (v : V) : Measurable fun w : V => h (v+w,‖v‖^2+‖w‖^2) := hh.comp (by fun_prop)
  have hin : Measurable fun v : V => ∫⁻ w, h (v+w,‖v‖^2+‖w‖^2)
      ∂(volume.withDensity fun v => ENNReal.ofReal (bell v)) := by
    have : Measurable fun q : V × V => h (q.1+q.2,‖q.1‖^2+‖q.2‖^2) := hh.comp (by fun_prop)
    exact this.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ bell_meas hin]
  refine lintegral_congr fun v => ?_
  rw [Pi.mul_apply,lintegral_withDensity_eq_lintegral_mul _ bell_meas (hsum v),
    ← lintegral_const_mul _ (bell_meas.mul (hsum v))]
  refine lintegral_congr fun w => ?_
  rw [Pi.mul_apply,← mul_assoc,← ENNReal.ofReal_mul (bell_pos v).le,bell_mul]
  rfl

/-- For the normal law the pair has a bounded density. -/
lemma pair_upper (hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v)) :
    ∃ A : ℝ, 0 < A ∧ pairLaw normal ≤ ENNReal.ofReal A • volume := by
  obtain ⟨σ₀,hσ,hrad⟩ := radial_integral
  let c₀ := weight₂
  have hc : 0 < c₀ := weight₂_pos
  refine ⟨c₀*σ₀,by positivity,Measure.le_iff.mpr fun s hs => ?_⟩
  let h := s.indicator (1 : V × ℝ → ℝ≥0∞)
  have hh : Measurable h := measurable_one.indicator hs
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one hs,← lintegral_indicator_one hs,pair_integral _ hh,
    normal_pair hd hh]
  let g := heated h
  have hg : Measurable g := heated_meas hh
  change ∫⁻ v : V, ∫⁻ w : V, g (v+w,‖v‖^2+‖w‖^2) ≤ _
  rw [pair_shift hg]
  have e2 (p : V) : ∫⁻ r : V, g (p,‖p‖^2/2+2*‖r‖^2) ≤ ENNReal.ofReal (c₀*σ₀)*∫⁻ e, h (p,e) := by
    have hG : Measurable fun y : ℝ => g (p,‖p‖^2/2+2*y^2) := hg.comp (by fun_prop)
    have hhp : Measurable fun e : ℝ => h (p,e) := hh.comp measurable_prodMk_left
    rw [hrad (fun y => g (p,‖p‖^2/2+2*y^2)) hG,mul_comm c₀,ENNReal.ofReal_mul hσ.le,mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (mul_le_mul' le_rfl (setLIntegral_le_lintegral (Ioi (‖p‖^2/2)) _))
    rw [← energy_change (‖p‖^2/2) (g:=fun e => h (p,e)),← lintegral_const_mul]
    · refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
      have hy' : (0:ℝ) < y := hy
      unfold g heated
      change _*(ENNReal.ofReal (c₀*exp (-(‖p‖^2/2+2*y^2)/2))*h (p,‖p‖^2/2+2*y^2)) ≤ _
      rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have a1 : y*exp (-(‖p‖^2/2+2*y^2)/2) ≤ 1 := by
        have b1 : exp (-(‖p‖^2/2+2*y^2)/2) ≤ exp (-y^2) := exp_le_exp.mpr (by nlinarith [sq_nonneg ‖p‖])
        have b2 : y ≤ exp (y^2) := by
          have := add_one_le_exp (y^2)
          nlinarith [sq_nonneg (y-1)]
        have b3 : exp (y^2)*exp (-y^2) = 1 := by rw [← exp_add]; simp
        calc _ ≤ exp (y^2)*exp (-y^2) := mul_le_mul b2 b1 (exp_pos _).le (exp_pos _).le
          _ = 1 := b3
      calc y^2*(c₀*exp (-(‖p‖^2/2+2*y^2)/2)) = (c₀*y)*(y*exp (-(‖p‖^2/2+2*y^2)/2)) := by ring
        _ ≤ (c₀*y)*1 := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ ≤ c₀*(4*y) := by nlinarith [mul_pos hc hy']
    · exact (Measurable.ennreal_ofReal (by fun_prop)).mul (hhp.comp (by fun_prop))
  refine (lintegral_mono e2).trans ?_
  have hpe : Measurable fun p : V => ∫⁻ e, h (p,e) := hh.lintegral_prod_right'
  rw [lintegral_const_mul _ hpe,Measure.volume_eq_prod,lintegral_prod _ hh.aemeasurable]

/-- Small momentum and an energy between 4 and 5. -/
def region : Set (V × ℝ) := {q | ‖q.1‖^2 ≤ 3 ∧ 4 ≤ q.2 ∧ q.2 ≤ 5}

lemma region_meas : MeasurableSet region := by
  have h1 : MeasurableSet {q : V × ℝ | ‖q.1‖^2 ≤ 3} := measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {q : V × ℝ | 4 ≤ q.2} := measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet {q : V × ℝ | q.2 ≤ 5} := measurableSet_le measurable_snd measurable_const
  exact h1.inter (h2.inter h3)

lemma zero_unit {f : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ico (0:ℝ) 1, f t = 0) : ∫⁻ t, f t ∂unitLaw = 0 := by
  unfold unitLaw
  rw [setLIntegral_congr_fun measurableSet_Ico h]; simp

lemma ray_conv (d : V × ℝ) (ρ : Measure (V × ℝ)) [SFinite ρ] {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂(ray d ∗ ρ) = ∫⁻ t, ∫⁻ y, h (t•d+y) ∂ρ ∂unitLaw := by
  rw [Measure.lintegral_conv hh]
  unfold ray
  have hm : Measurable fun x : V × ℝ => ∫⁻ y, h (x+y) ∂ρ :=
    (hh.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [lintegral_map hm (along_meas d)]

lemma cube_region : cube (0,4) regionᶜ = 0 := by
  let h := (regionᶜ).indicator (1 : V × ℝ → ℝ≥0∞)
  have hh : Measurable h := measurable_one.indicator region_meas.compl
  rw [← lintegral_indicator_one region_meas.compl]
  change ∫⁻ y, h y ∂cube (0,4) = 0
  unfold cube
  have hm : Measurable fun x : V × ℝ => ∫⁻ y, h (x+y) ∂(ray (dir 0) ∗ (ray (dir 1) ∗ (ray (dir 2) ∗ ray (dir 3)))) :=
    (hh.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [Measure.lintegral_conv hh,lintegral_dirac' _ hm]
  have h1 (a : V × ℝ) : Measurable fun y => h (a+y) := hh.comp (measurable_const_add a)
  have h2 (a b : V × ℝ) : Measurable fun y => h (a+(b+y)) := (h1 a).comp (measurable_const_add b)
  have h3 (a b c : V × ℝ) : Measurable fun y => h (a+(b+(c+y))) := (h2 a b).comp (measurable_const_add c)
  have h4 (a b c d : V × ℝ) : Measurable fun y => h (a+(b+(c+(d+y)))) := (h3 a b c).comp (measurable_const_add d)
  rw [ray_conv _ _ (h1 _)]
  refine zero_unit fun x hx => ?_
  rw [ray_conv _ _ (h2 _ _)]
  refine zero_unit fun y hy => ?_
  rw [ray_conv _ _ (h3 _ _ _)]
  refine zero_unit fun z hz => ?_
  unfold ray
  rw [lintegral_map (h4 _ _ _ _) (along_meas _)]
  refine zero_unit fun w hw => ?_
  have hin : ((0,4) : V × ℝ)+(x•dir 0+(y•dir 1+(z•dir 2+w•dir 3))) ∈ region := by
    have e := frame_eq (x,y,z,w)
    simp only at e
    rw [e]
    have e1 : frame (x,y,z,w) = (!₂[x,y,z],w) := rfl
    rw [e1]
    change ‖(0:V)+!₂[x,y,z]‖^2 ≤ 3 ∧ 4 ≤ 4+w ∧ 4+w ≤ 5
    rw [zero_add,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    change x^2+y^2+z^2 ≤ 3 ∧ _
    have k (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
    exact ⟨by linarith [k x hx,k y hy,k z hz],by linarith [hw.1],by linarith [hw.2]⟩
  exact indicator_of_notMem (notMem_compl_iff.mpr hin) _

/-- The pair law contains a multiple of a cube law, also if both energies are at most 8. -/
lemma pair_lower (hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v)) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ μ : Measure V, SFinite μ → normal.restrict (slow 8) ≤ μ →
      ENNReal.ofReal p • cube (0,4) ≤ pairLaw μ := by
  obtain ⟨σ₀,hσ,hrad⟩ := radial_integral
  obtain ⟨Q,hQ,hq⟩ := cube_pow
  let c₁ := weight₂*exp (-5/2)
  have hc : 0 < c₁ := mul_pos weight₂_pos (exp_pos _)
  let B := Q*(4/σ₀)*(1/c₁)
  have hB : 0 < B := by positivity
  refine ⟨min 1 (1/B),by positivity,min_le_left _ _,fun μ hμ hle => Measure.le_iff.mpr fun s hs => ?_⟩
  let h := (s ∩ region).indicator (1 : V × ℝ → ℝ≥0∞)
  have hsr := hs.inter region_meas
  have hh : Measurable h := measurable_one.indicator hsr
  have h0 (q : V × ℝ) (hq : q ∉ region) : h q = 0 := indicator_of_notMem (fun h' : q ∈ s ∩ region => hq h'.2) _
  have s1 : cube (0,4) s ≤ ENNReal.ofReal Q*∫⁻ q, h q := by
    have a1 : cube (0,4) s ≤ cube (0,4) (s ∩ region) := by
      refine (measure_mono (t:=(s ∩ region) ∪ regionᶜ) fun x hx => ?_).trans
        ((measure_union_le _ _).trans_eq (by rw [cube_region,add_zero]))
      by_cases hr : x ∈ region
      · exact Or.inl ⟨hx,hr⟩
      · exact Or.inr hr
    have a2 := hq (0,4) 1 le_rfl (s ∩ region)
    have a3 : cpow (cube (0,4)) 1 = cube (0,4) := Measure.conv_dirac_zero _
    rw [a3,smul_apply,smul_eq_mul,Nat.cast_one,one_pow,div_one] at a2
    rw [lintegral_indicator_one hsr]
    exact a1.trans a2
  have s2 : ∫⁻ q, h q ≤ ENNReal.ofReal (4/σ₀)*∫⁻ v : V, ∫⁻ w : V, h (v+w,‖v‖^2+‖w‖^2) := by
    rw [pair_shift hh,Measure.volume_eq_prod,lintegral_prod _ hh.aemeasurable,← lintegral_const_mul]
    · refine lintegral_mono fun p => ?_
      have hhp : Measurable fun e : ℝ => h (p,e) := hh.comp measurable_prodMk_left
      have hG : Measurable fun y : ℝ => h (p,‖p‖^2/2+2*y^2) := hhp.comp (by fun_prop)
      have b1 : ∫⁻ e, h (p,e) = ∫⁻ e in Ioi (‖p‖^2/2), h (p,e) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun e => ?_
        by_cases he : e ∈ Ioi (‖p‖^2/2)
        · rw [indicator_of_mem he]
        · rw [indicator_of_notMem he]
          refine h0 _ fun hr => he ?_
          have r1 : ‖p‖^2 ≤ 3 := hr.1
          have r2 : (4:ℝ) ≤ e := hr.2.1
          exact mem_Ioi.mpr (by linarith)
      change ∫⁻ e, h (p,e) ≤ _
      rw [b1,← energy_change,hrad (fun y => h (p,‖p‖^2/2+2*y^2)) hG,← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hσ.ne',← lintegral_const_mul]
      · refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
        have hy' : (0:ℝ) < y := hy
        by_cases hr : (p,‖p‖^2/2+2*y^2) ∈ region
        · have r1 : ‖p‖^2 ≤ 3 := hr.1
          have r2 : (4:ℝ) ≤ ‖p‖^2/2+2*y^2 := hr.2.1
          rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num)]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have : 1 ≤ y := by
            by_contra hlt
            push Not at hlt
            nlinarith
          nlinarith
        · rw [h0 _ hr,mul_zero]; exact zero_le
      · exact (Measurable.ennreal_ofReal (by fun_prop)).mul hG
    · have : Measurable fun q : V × V => h (q.1,‖q.1‖^2/2+2*‖q.2‖^2) := hh.comp (by fun_prop)
      exact this.lintegral_prod_right'
  have s3 : ENNReal.ofReal c₁*∫⁻ v : V, ∫⁻ w : V, h (v+w,‖v‖^2+‖w‖^2) ≤ pairLaw μ s := by
    have hs1 : Measurable (s.indicator (1 : V × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
    have hin (v : V) : Measurable fun w : V => h (v+w,‖v‖^2+‖w‖^2) := hh.comp (by fun_prop)
    have hout : Measurable fun v : V => ∫⁻ w : V, h (v+w,‖v‖^2+‖w‖^2) := by
      have : Measurable fun q : V × V => h (q.1+q.2,‖q.1‖^2+‖q.2‖^2) := hh.comp (by fun_prop)
      exact this.lintegral_prod_right'
    calc _ = ∫⁻ v : V, ∫⁻ w : V, ENNReal.ofReal c₁*h (v+w,‖v‖^2+‖w‖^2) := by
          rw [← lintegral_const_mul _ hout]
          exact lintegral_congr fun v => (lintegral_const_mul _ (hin v)).symm
      _ ≤ ∫⁻ v : V, ∫⁻ w : V, heated h (v+w,‖v‖^2+‖w‖^2) := by
          refine lintegral_mono fun v => lintegral_mono fun w => ?_
          by_cases hr : (v+w,‖v‖^2+‖w‖^2) ∈ region
          · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr ?_) weight₂_pos.le)) le_rfl
            have : ‖v‖^2+‖w‖^2 ≤ 5 := hr.2.2
            simp only; linarith
          · change _*h _ ≤ _
            rw [h0 _ hr,mul_zero]; exact zero_le
      _ = ∫⁻ v, ∫⁻ w, h (v+w,‖v‖^2+‖w‖^2) ∂normal ∂normal := (normal_pair hd hh).symm
      _ ≤ ∫⁻ v in slow 8, ∫⁻ w in slow 8, s.indicator 1 (v+w,‖v‖^2+‖w‖^2) ∂normal ∂normal := by
          rw [← lintegral_indicator (slow_meas 8)]
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ slow 8
          · rw [indicator_of_mem hv,← lintegral_indicator (slow_meas 8)]
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ slow 8
            · rw [indicator_of_mem hw]
              exact indicator_le_indicator_of_subset inter_subset_left (fun _ => zero_le) _
            · rw [h0 _ fun hr => hw ?_]
              · exact zero_le
              · have : ‖v‖^2+‖w‖^2 ≤ 5 := hr.2.2
                change ‖w‖^2 ≤ 8
                nlinarith [sq_nonneg ‖v‖]
          · rw [lintegral_congr fun w => h0 _ fun hr => hv ?_]
            · simp
            · have : ‖v‖^2+‖w‖^2 ≤ 5 := hr.2.2
              change ‖v‖^2 ≤ 8
              nlinarith [sq_nonneg ‖w‖]
      _ ≤ ∫⁻ v, ∫⁻ w, s.indicator 1 (v+w,‖v‖^2+‖w‖^2) ∂μ ∂μ :=
          lintegral_mono' hle fun v => lintegral_mono' hle le_rfl
      _ = _ := by rw [← pair_integral _ hs1,lintegral_indicator_one hs]
  have s4 : cube (0,4) s ≤ ENNReal.ofReal B*pairLaw μ s := by
    refine s1.trans ((mul_le_mul' le_rfl s2).trans ?_)
    have e : ENNReal.ofReal (1/c₁)*ENNReal.ofReal c₁ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one]
    have := mul_le_mul' (le_refl (ENNReal.ofReal (1/c₁))) s3
    rw [← mul_assoc,e,one_mul] at this
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl this)).trans_eq ?_
    unfold B
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hQ.le,← ENNReal.ofReal_mul (by positivity)]
  rw [smul_apply,smul_eq_mul]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) s4).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hB.ne',ENNReal.ofReal_one,one_mul]

end KacRelaxation.Fast
