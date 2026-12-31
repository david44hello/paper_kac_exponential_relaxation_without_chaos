-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastFlow
public import KacRelaxation.Proofs.FastDual

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ d B : ℝ} {f : Gas n → ℝ}

/-- A state from its direction, its momentum and its energy. -/
def rebuild (v : Gas n) (p : V × ℝ) : Gas n :=
  fun i => (Count n)⁻¹ • p.1 + (√(p.2-(Count n)⁻¹*‖p.1‖^2)/√(3*Count n)) • v i

lemma rebuild_radial (x : Gas n) (hx : 0 < scale x) :
    rebuild (gasRadial x) (∑ i, x i,energy x) = x := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hs : √(energy (center x)) ≠ 0 := fun h => by
    unfold scale at hx; rw [h,div_zero] at hx; exact lt_irrefl _ hx
  have h3 : √(3*Count n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  funext i
  change (Count n)⁻¹ • (∑ j, x j) + (√(energy x-(Count n)⁻¹*‖∑ j, x j‖^2)/√(3*Count n)) •
    gasRadial x i = x i
  rw [← energy_center,radial_eq,smul_smul]
  have : √(energy (center x))/√(3*Count n)*scale x = 1 := by
    unfold scale; field_simp
  rw [this,one_smul]
  unfold center
  abel

lemma rebuild_meas : Measurable (Function.uncurry (rebuild (n:=n))) := by
  refine Measurable.of_eval fun i => ?_
  unfold Function.uncurry rebuild
  fun_prop

/-- Close to the momentum zero and the energy 3N the state is close to its direction. -/
lemma rebuild_tendsto (v : Gas n) {S : ℕ → V × ℝ}
    (hS : Tendsto S atTop (𝓝 (0,3*Count n))) : Tendsto (fun k => rebuild v (S k)) atTop (𝓝 v) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have h3 : √(3*Count n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : Continuous (rebuild v) := by
    refine continuous_pi fun i => ?_
    unfold rebuild
    fun_prop
  have h0 : rebuild v ((0:V),3*Count n) = v := by
    funext i
    change (Count n)⁻¹ • (0:V) + (√(3*Count n-(Count n)⁻¹*‖(0:V)‖^2)/√(3*Count n)) • v i = v i
    rw [norm_zero]
    norm_num
    rw [div_self (by simpa using h3),one_smul]
  have := (hc.tendsto ((0:V),3*Count n)).comp hS
  rwa [h0] at this

/-- Means on the thin shell converge to the mean on the sphere. -/
theorem shell_limit (h : Direction) {F : Gas n → ℝ} (hF : Density (πN n) F) (hd : 0 < d)
    (hf : Measurable f) (h1 : ∀ v, d ≤ f v) (h2 : ∀ v, f v ≤ B) (he : f =ᵐ[πN n] F)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ k, free n (shell n (δ k)) ≠ 0) {ψ : Gas n → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ x, |ψ x| ≤ M) (hc : ∀ᵐ v ∂πN n, ContinuousAt ψ v) :
    Tendsto (fun k => ∫ x, ψ x*(lift (δ k) f x).toReal ∂free n) atTop
      (𝓝 (∫ v, ψ v*F v ∂πN n)) := by
  let _ := gas_probability n
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf0 (v) : 0 ≤ f v := hd.le.trans (h1 v)
  have hB : 0 < B := hd.trans_le ((h1 0).trans (h2 0))
  -- nonnegative form
  let χ := fun x => ψ x + M
  have hχ0 (x) : 0 ≤ χ x := by unfold χ; linarith [(abs_le.mp (hM x)).1]
  have hχ1 (x) : χ x ≤ 2*M := by unfold χ; linarith [(abs_le.mp (hM x)).2]
  have hχ : Measurable χ := hψ.add_const M
  let S := fun y : Gas n => (∑ i, y i,energy y)
  have hSm : Measurable S := Measurable.prodMk (by fun_prop) energy_meas
  let g := fun (k : ℕ) (v : Gas n) =>
    ∫⁻ y, ENNReal.ofReal (χ (rebuild v (S y))) * ref n (δ k) y ∂free n
  have hjm : Measurable (Function.uncurry fun (v : Gas n) (p : V × ℝ) =>
      ENNReal.ofReal (χ (rebuild v p))) := (hχ.comp rebuild_meas).ennreal_ofReal
  have hgm (k : ℕ) : Measurable (g k) := by
    have : Measurable (fun q : Gas n × Gas n =>
        ENNReal.ofReal (χ (rebuild q.1 (S q.2))) * ref n (δ k) q.2) :=
      (hjm.comp (measurable_fst.prodMk (hSm.comp measurable_snd))).mul
        ((ref_meas n _).comp measurable_snd)
    exact this.lintegral_prod_right'
  have hg1 (k : ℕ) (v : Gas n) : g k v ≤ ENNReal.ofReal (2*M) := by
    calc g k v ≤ ∫⁻ y, ENNReal.ofReal (2*M) * ref n (δ k) y ∂free n :=
          lintegral_mono fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (hχ1 _)) le_rfl
      _ = _ := by rw [lintegral_const_mul _ (ref_meas n _),ref_mass (hpos k),mul_one]
  have hm : (∫ v, f v ∂πN n) = 1 := (integral_congr_ae he).trans hF.mass
  have hfi : Integrable f (πN n) := (density_integrable hF).congr he.symm
  have hml : (∫⁻ v, ENNReal.ofReal (f v) ∂πN n) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0),hm,ENNReal.ofReal_one]
  -- the identity from the independence of the direction
  have hid (k : ℕ) : (∫⁻ x, ENNReal.ofReal (χ x) * lift (δ k) f x ∂free n) =
      ∫⁻ v, ENNReal.ofReal (f v) * g k v ∂πN n := by
    let T : Set (V × ℝ) := {p | ‖p.1‖ < δ k ∧ |p.2 - 3*Count n| < δ k}
    have hT : MeasurableSet T := by
      have a1 : Measurable (fun p : V × ℝ => ‖p.1‖) := by fun_prop
      have a2 : Measurable (fun p : V × ℝ => |p.2 - 3*Count n|) := (measurable_snd.sub_const _).abs
      exact (measurableSet_lt a1 measurable_const).inter (measurableSet_lt a2 measurable_const)
    let r : V × ℝ → ℝ≥0∞ := T.indicator fun _ => (free n (shell n (δ k)))⁻¹
    have hr : Measurable r := measurable_const.indicator hT
    have hrr (x : Gas n) : ref n (δ k) x = r (S x) := by
      unfold ref r
      by_cases hx : x ∈ shell n (δ k)
      · rw [indicator_of_mem hx,indicator_of_mem (show S x ∈ T from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show S x ∉ T from hx)]
    let Φ := fun (v : Gas n) (p : V × ℝ) =>
      ENNReal.ofReal (f v) * (ENNReal.ofReal (χ (rebuild v p)) * r p)
    have hΦ : Measurable (Function.uncurry Φ) :=
      (hf.ennreal_ofReal.comp measurable_fst).mul (hjm.mul (hr.comp measurable_snd))
    have h3 := h n Φ hΦ
    have h4 : (∫⁻ x, Φ (gasRadial x) (∑ i, x i,energy x) ∂free n) =
        ∫⁻ x, ENNReal.ofReal (χ x) * lift (δ k) f x ∂free n := by
      refine lintegral_congr fun x => ?_
      change ENNReal.ofReal _ * (ENNReal.ofReal (χ (rebuild _ (S x))) * r (S x)) = _
      rw [← hrr]
      unfold lift
      rcases eq_or_ne (ref n (δ k) x) 0 with h0 | h0
      · rw [h0]; simp
      have h5 := (scale_near (hδ k).1 (hδ k).2 (ref_ne h0)).1
      rw [show rebuild (gasRadial x) (S x) = x from rebuild_radial x h5]
      ring
    rw [← h4,h3]
    refine lintegral_congr fun v => ?_
    have h6 : (fun y : Gas n => Φ v (∑ i, y i,energy y)) =
        fun y => ENNReal.ofReal (f v) * (ENNReal.ofReal (χ (rebuild v (S y))) * ref n (δ k) y) := by
      funext y; rw [hrr]
    have hm6 : Measurable (fun y : Gas n =>
        ENNReal.ofReal (χ (rebuild v (S y))) * ref n (δ k) y) :=
      ((hjm.comp (measurable_const.prodMk hSm))).mul (ref_meas n _)
    rw [h6,lintegral_const_mul _ hm6]
  -- the inner means converge
  have hin : ∀ᵐ v ∂πN n, Tendsto (fun k => g k v) atTop (𝓝 (ENNReal.ofReal (χ v))) := by
    filter_upwards [hc] with v hv
    have hcχ : ContinuousAt (fun x => ENNReal.ofReal (χ x)) v :=
      ENNReal.continuous_ofReal.continuousAt.comp (hv.add continuousAt_const)
    have hu : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ y ∈ shell n (δ k),
        ENNReal.ofReal (χ (rebuild v (S y))) ∈ Icc (ENNReal.ofReal (χ v)-ε) (ENNReal.ofReal (χ v)+ε) := by
      intro ε hε
      have hnh := hcχ.preimage_mem_nhds (ENNReal.Icc_mem_nhds ENNReal.ofReal_ne_top hε.ne')
      by_contra hn
      obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
      have hch (k : ℕ) : ∃ y ∈ shell n (δ (φ k)), ENNReal.ofReal (χ (rebuild v (S y))) ∉
          Icc (ENNReal.ofReal (χ v)-ε) (ENNReal.ofReal (χ v)+ε) := by
        have := hφ' k
        push Not at this
        exact this
      choose y hy hy' using hch
      have hδφ : Tendsto (fun k => δ (φ k)) atTop (𝓝 0) := hδ0.comp hφ.tendsto_atTop
      have hSl : Tendsto (fun k => S (y k)) atTop (𝓝 ((0:V),3*Count n)) := by
        refine Tendsto.prodMk_nhds ?_ ?_
        · exact squeeze_zero_norm (fun k => (hy k).1.le) hδφ
        · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
          exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hy k).2.le) hδφ
      obtain ⟨k,hk⟩ := ((rebuild_tendsto v hSl).eventually hnh).exists
      exact hy' k hk
    refine ENNReal.tendsto_nhds ENNReal.ofReal_ne_top |>.mpr fun ε hε => ?_
    filter_upwards [hu ε hε] with k hk
    have hb (c : ℝ≥0∞) : (∫⁻ y, c * ref n (δ k) y ∂free n) = c := by
      rw [lintegral_const_mul _ (ref_meas n _),ref_mass (hpos k),mul_one]
    constructor
    · rw [← hb (ENNReal.ofReal (χ v)-ε)]
      refine lintegral_mono fun y => ?_
      rcases eq_or_ne (ref n (δ k) y) 0 with h0 | h0
      · dsimp only; rw [h0]; simp
      exact mul_le_mul' (hk y (ref_ne h0)).1 le_rfl
    · rw [← hb (ENNReal.ofReal (χ v)+ε)]
      refine lintegral_mono fun y => ?_
      rcases eq_or_ne (ref n (δ k) y) 0 with h0 | h0
      · dsimp only; rw [h0]; simp
      exact mul_le_mul' (hk y (ref_ne h0)).2 le_rfl
  have hlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (χ x) * lift (δ k) f x ∂free n) atTop
      (𝓝 (∫⁻ v, ENNReal.ofReal (f v) * ENNReal.ofReal (χ v) ∂πN n)) := by
    simp only [hid]
    refine tendsto_lintegral_of_dominated_convergence
      (fun v => ENNReal.ofReal (f v) * ENNReal.ofReal (2*M))
      (fun k => hf.ennreal_ofReal.mul (hgm k)) (fun k => ae_of_all _ fun v =>
        mul_le_mul' le_rfl (hg1 k v)) ?_ ?_
    · rw [lintegral_mul_const _ hf.ennreal_ofReal,hml,one_mul]; exact ENNReal.ofReal_ne_top
    · exact hin.mono fun v hv => ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)
  -- back to signed means
  have hGm (k : ℕ) : Measurable (lift (n:=n) (δ k) f) := lift_meas _ hf
  have hrf (k : ℕ) (x : Gas n) : lift (δ k) f x ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ref_finite (hpos k) x)
  have hmk (k : ℕ) : (∫⁻ x, lift (δ k) f x ∂free n) = 1 := by
    have := lift_mean h (hpos k) hf.ennreal_ofReal
    exact this.trans hml
  have hGi (k : ℕ) : Integrable (fun x => (lift (δ k) f x).toReal) (free n) :=
    integrable_toReal_of_lintegral_ne_top (hGm k).aemeasurable (by rw [hmk]; exact ENNReal.one_ne_top)
  have hG1 (k : ℕ) : (∫ x, (lift (δ k) f x).toReal ∂free n) = 1 := by
    rw [integral_toReal (hGm k).aemeasurable (ae_of_all _ fun x => (hrf k x).lt_top),hmk]; rfl
  have hψi (k : ℕ) : Integrable (fun x => ψ x*(lift (δ k) f x).toReal) (free n) := by
    refine ((hGi k).const_mul M).mono' (hψ.mul (hGm k).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hM x) ENNReal.toReal_nonneg
  have hψf : Integrable (fun v => ψ v*f v) (πN n) := by
    refine (hfi.const_mul M).mono' (hψ.mul hf).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf0 v)]
    exact mul_le_mul_of_nonneg_right (hM v) (hf0 v)
  have e1 (k : ℕ) : (∫⁻ x, ENNReal.ofReal (χ x) * lift (δ k) f x ∂free n).toReal =
      (∫ x, ψ x*(lift (δ k) f x).toReal ∂free n) + M := by
    have hmm : Measurable (fun x => ENNReal.ofReal (χ x) * lift (δ k) f x) :=
      hχ.ennreal_ofReal.mul (hGm k)
    rw [← integral_toReal hmm.aemeasurable (ae_of_all _ fun x =>
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hrf k x)).lt_top)]
    have : (fun x => (ENNReal.ofReal (χ x) * lift (δ k) f x).toReal) =
        fun x => ψ x*(lift (δ k) f x).toReal + M*(lift (δ k) f x).toReal := by
      funext x
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hχ0 x)]
      unfold χ; ring
    rw [this,integral_add (hψi k) ((hGi k).const_mul M),integral_const_mul,hG1,mul_one]
  have e2 : (∫⁻ v, ENNReal.ofReal (f v) * ENNReal.ofReal (χ v) ∂πN n).toReal =
      (∫ v, ψ v*F v ∂πN n) + M := by
    have hmm : Measurable (fun v => ENNReal.ofReal (f v) * ENNReal.ofReal (χ v)) :=
      hf.ennreal_ofReal.mul hχ.ennreal_ofReal
    rw [← integral_toReal hmm.aemeasurable (ae_of_all _ fun x =>
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top)]
    have : (fun v => (ENNReal.ofReal (f v) * ENNReal.ofReal (χ v)).toReal) =
        fun v => ψ v*f v + M*f v := by
      funext v
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf0 v),ENNReal.toReal_ofReal (hχ0 v)]
      unfold χ; ring
    rw [this,integral_add hψf (hfi.const_mul M),integral_const_mul,hm,mul_one]
    congr 1
    exact integral_congr_ae (he.mono fun v hv => by dsimp only; rw [hv])
  have hfin : (∫⁻ v, ENNReal.ofReal (f v) * ENNReal.ofReal (χ v) ∂πN n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b:=ENNReal.ofReal (2*M)) ENNReal.ofReal_ne_top ?_
    refine (lintegral_mono fun v => mul_le_mul' (le_refl (ENNReal.ofReal (f v)))
      (ENNReal.ofReal_le_ofReal (hχ1 v))).trans_eq ?_
    rw [lintegral_mul_const _ hf.ennreal_ofReal,hml,one_mul]
  have h7 := (ENNReal.tendsto_toReal hfin).comp hlim
  rw [e2] at h7
  have h8 : Tendsto (fun k => (∫ x, ψ x*(lift (δ k) f x).toReal ∂free n) + M) atTop
      (𝓝 ((∫ v, ψ v*F v ∂πN n) + M)) := h7.congr e1
  simpa using h8.sub_const M

end KacRelaxation.Fast
