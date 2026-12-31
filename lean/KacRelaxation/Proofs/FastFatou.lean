-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastLimit
public import KacRelaxation.Proofs.FastEvolve
public import KacRelaxation.Proofs.GasDynamics

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ d B : ℝ} {f : Gas n → ℝ}

lemma see_meas (l : ℝ) : Measurable (observe (n:=n) l) := by
  refine Measurable.of_eval fun i => ?_
  unfold observe
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (measurable_pi_apply i)
    measurable_const

/-- One bounded test against the data on the shell. -/
lemma info_test (hl : 0 < l) (hpos : free n (shell n δ) ≠ 0) (hf : Measurable f)
    (h2 : ∀ v, f v ≤ B) {φ : Gas n → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    (∫ x, φ (observe l x)*(lift δ f x).toReal ∂free n) -
      ∫ x, (exp (φ (observe l x)) - 1) ∂free n ≤ level l δ f := by
  let G := lift (n:=n) δ f
  let ψ := fun x : Gas n => φ (observe l x)
  have hψ : Measurable ψ := hφ.comp (see_meas l)
  have hψM (x) : |ψ x| ≤ M := hM _
  have hG : Measurable G := lift_meas δ hf
  obtain ⟨hBf,hGB⟩ := lift_finite hpos h2
  let B' := ENNReal.ofReal B * (free n (shell n δ))⁻¹
  have hGf (x) : G x ≠ ∞ := ne_top_of_le_ne_top hBf (hGB x)
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hgB (x) : seen l G x ≤ B' := hide_le ∅ hl hGB x
  have hgf (x) : seen l G x ≠ ∞ := ne_top_of_le_ne_top hBf (hgB x)
  have hs (χ : ℝ → ℝ≥0∞) : Sees l ∅ (fun x => χ (ψ x)) := fun x y h => by
    have : observe l x = observe l y := by
      funext i
      unfold observe
      by_cases hx : l < ‖x i‖^2
      · rw [← h i (Or.inl hx)]
      by_cases hy : l < ‖y i‖^2
      · rw [h i (Or.inr (Or.inl hy))]
      rw [ite_eq_right hx,ite_eq_right hy]
    change χ (φ _) = χ (φ _)
    rw [this]
  have fin (F : Gas n → ℝ≥0∞) (hF : ∀ x, F x ≤ B') :
      (∫⁻ x, F x * ENNReal.ofReal |ψ x| ∂free n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b:=B'*ENNReal.ofReal M) (ENNReal.mul_ne_top hBf ENNReal.ofReal_ne_top) ?_
    exact (lintegral_mono fun x => mul_le_mul' (hF x)
      (ENNReal.ofReal_le_ofReal (hψM x))).trans_eq (by simp)
  obtain ⟨i1,e1⟩ := real_split hG hGf hψ (fin G hGB)
  obtain ⟨i2,e2⟩ := real_split hg hgf hψ (fin _ hgB)
  have t1 : (∫⁻ x, G x * ENNReal.ofReal (ψ x) ∂free n) =
      ∫⁻ x, seen l G x * ENNReal.ofReal (ψ x) ∂free n :=
    hide_mean hl hG hψ.ennreal_ofReal (hs ENNReal.ofReal)
  have t2 : (∫⁻ x, G x * ENNReal.ofReal (-ψ x) ∂free n) =
      ∫⁻ x, seen l G x * ENNReal.ofReal (-ψ x) ∂free n :=
    hide_mean hl hG hψ.neg.ennreal_ofReal (hs fun y => ENNReal.ofReal (-y))
  have e3 : (∫ x, φ (observe l x)*(lift δ f x).toReal ∂free n) =
      ∫ x, (seen l G x).toReal*ψ x ∂free n := by
    rw [e2,← t1,← t2,← e1]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  obtain ⟨_,c1,c2⟩ := info_real hl hG hBf hGB
  have ie : Integrable (fun x => exp (ψ x) - 1) (free n) := exp_int hψ hψM
  have e4 : level l δ f = ∫ x, cost (seen l G x).toReal 1 ∂free n := c2
  rw [e3,e4,← integral_sub i2 ie]
  refine integral_mono (i2.sub ie) c1 fun x => ?_
  have := cost_young (a:=(seen l G x).toReal) (b:=1) ENNReal.toReal_nonneg zero_le_one
    (fun h => absurd h one_ne_zero) (ψ x)
  change (seen l G x).toReal*ψ x - (exp (ψ x) - 1) ≤ _
  linarith

/-- Continuity of the data away from the spheres of energy l. -/
lemma see_continuous {v : Gas n} (h : ∀ i, ‖v i‖^2 ≠ l) : ContinuousAt (observe l) v := by
  refine continuousAt_pi.mpr fun i => ?_
  have hc : Continuous (fun x : Gas n => ‖x i‖^2) := by fun_prop
  rcases lt_or_gt_of_ne (h i) with h1 | h1
  · refine (continuousAt_const (y:=(0:V))).congr ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with x hx
    exact (ite_eq_right (not_lt.mpr hx.le)).symm
  · refine (continuous_apply i).continuousAt.congr ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with x hx
    exact (ite_eq_left hx).symm

/-- The data on the sphere have no more information than the data on arbitrarily thin shells. -/
theorem fast_limit (h : Direction) {F : Gas n → ℝ} (hF : Density (πN n) F) (hd : 0 < d)
    (hf : Measurable f) (h1 : ∀ v, d ≤ f v) (h2 : ∀ v, f v ≤ B) (he : f =ᵐ[πN n] F)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ k, free n (shell n (δ k)) ≠ 0) (hl : 0 < l)
    (hs : ∀ᵐ v ∂πN n, ∀ i, ‖v i‖^2 ≠ l) :
    fastH l F ≤ liminf (fun k => info l (lift (δ k) f)) atTop := by
  let _ := gas_probability n
  have hlaw : IsFiniteMeasure (law (πN n) F) := by
    refine ⟨?_⟩
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (density_integrable hF) hF.nonneg]
    exact ENNReal.ofReal_lt_top
  have hsee := see_meas (n:=n) l
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  rcases eq_or_ne y ∞ with hy' | hy'
  · rw [hy']; exact le_top
  have hfr : ∃ᶠ k in atTop, info l (lift (δ k) f) < y := frequently_lt_of_liminf_lt (by isBoundedDefault) hy
  rw [← ENNReal.ofReal_toReal hy']
  refine entropy_of_tests fun φ hφ ⟨M,hM⟩ => tested_measurable (fun χ hχ ⟨M,hM⟩ => ?_) hφ hM
  unfold Tested
  have e1 : (∫ x, χ x ∂(law (πN n) F).map (observe l)) = ∫ v, χ (observe l v)*F v ∂πN n := by
    rw [integral_map hsee.aemeasurable hχ.measurable.aestronglyMeasurable,law,
      integral_withDensity_eq_integral_toReal_smul hF.meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hF.nonneg.mono fun v hv => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hv,smul_eq_mul,mul_comm]
  have e2 : (∫ x, (exp (χ x) - 1) ∂(Measure.pi fun _ : Idx n => stdGaussian V).map (observe l)) =
      ∫ x, (exp (χ (observe l x)) - 1) ∂free n := by
    have hmx : Measurable (fun x => exp (χ x) - 1) := (measurable_exp.comp hχ.measurable).sub_const 1
    rw [integral_map hsee.aemeasurable hmx.aestronglyMeasurable]
  rw [e1,e2]
  have hlim := shell_limit h hF hd hf h1 h2 he hδ hδ0 hpos (ψ:=fun x => χ (observe l x))
    (hχ.measurable.comp hsee) (fun x => hM _) (hs.mono fun v hv =>
      hχ.continuousAt.comp (see_continuous hv))
  refine le_of_tendsto_of_frequently (hlim.sub_const _) (hfr.mono fun k hk => ?_)
  refine (info_test hl (hpos k) hf h2 hχ.measurable hM).trans ?_
  exact ENNReal.toReal_mono hy' hk.le

/-- For all but countably many levels no particle sits exactly at the level. -/
lemma level_generic (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ l ∈ Ioo a b, ∀ᵐ v ∂πN n, ∀ i, ‖v i‖^2 ≠ l := by
  let _ := gas_probability n
  let N := ⋃ i : Idx n, {t : ℝ | 0 < πN n {v : Gas n | ‖v i‖^2 = t}}
  have hN : N.Countable := countable_iUnion fun i =>
    Measure.countable_meas_level_set_pos (μ:=πN n) (g:=fun v : Gas n => ‖v i‖^2) (by fun_prop)
  obtain ⟨l,hl,hl'⟩ := (hN.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨l,hl',?_⟩
  rw [ae_all_iff]
  intro i
  have h0 : ¬ 0 < πN n {v : Gas n | ‖v i‖^2 = l} := fun h => hl (mem_iUnion.mpr ⟨i,h⟩)
  have := measure_eq_zero_iff_ae_notMem.mp (le_antisymm (not_lt.mp h0) zero_le)
  exact this

/-- A higher level gives less information. -/
lemma fast_mono {l' : ℝ} (hl : 0 ≤ l') (h : l' ≤ l) (F : Gas n → ℝ) (hF : Density (πN n) F) :
    fastH l F ≤ fastH l' F := by
  let _ := gas_probability n
  have hlaw : IsFiniteMeasure (law (πN n) F) := by
    refine ⟨?_⟩
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (density_integrable hF) hF.nonneg]
    exact ENNReal.ofReal_lt_top
  have hc : observe (n:=n) l = observe l ∘ observe l' := by
    funext x i
    change (if l < ‖x i‖^2 then x i else 0) =
      if l < ‖(if l' < ‖x i‖^2 then x i else 0)‖^2 then (if l' < ‖x i‖^2 then x i else 0) else 0
    by_cases h1 : l' < ‖x i‖^2
    · simp only [h1,ite_true]
    · have h2 : ¬ l < ‖x i‖^2 := fun h2 => h1 (h.trans_lt h2)
      simp [h1,h2]
  unfold fastH
  rw [hc,← Measure.map_map (see_meas l) (see_meas l'),← Measure.map_map (see_meas l) (see_meas l')]
  exact klDiv_map_le _ _ (see_meas l)

/-- Entropy does not increase, for each bounded collision kernel. -/
theorem cutoff_entropy (h : CollisionGeometry) {γ : ℝ} {b : Kernel} (hb : Cutoff b) (hγ : 0 ≤ γ)
    {F : ℝ → Gas n → ℝ} (hF : CutSolution γ b F) (hB : 0 < B) (h0 : ∀ᵐ v ∂πN n, F 0 v ≤ B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : H (πN n) (F t) ≤ H (πN n) (F s) := by
  let _ := gas_probability n
  obtain ⟨q,hq⟩ := cut_jump h hγ hb n
  have hc := jump_cap hq hF.1 hB.le h0
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hN : 0 < Count n := by unfold Count; positivity
  have hlim (r : ℝ) (hr : 0 ≤ r) :=
    (entropy_convergence (F:=fun _ => F r) hB (hF.1.1 r hr) (fun _ => hF.1.1 r hr)
      (fun _ => hc r hr) (by simp)).2
  refine le_of_tendsto_of_tendsto' (hlim t (hs.trans hst)) (hlim s hs) fun j => ?_
  have hd := (smooth_gas_law h hb hγ change_perm hq (cutoff_symmetry h hγ hb) hF (hε j) hB hc).1
    s t hs hst
  have h1 := le_self_add.trans hd
  have hn : 0 ≤ smoothH (πN n) (ε j) (F s)/Count n :=
    div_nonneg (smooth_nonneg (hF.1.1 s hs) ⟨B,hc s hs⟩ (hε j)) hN.le
  rw [ENNReal.ofReal_le_ofReal_iff hn] at h1
  exact (div_le_div_iff_of_pos_right hN).mp h1

end KacRelaxation.Fast
