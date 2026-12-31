-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal BoundedContinuousFunction

namespace KacRelaxation.Fast

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {K : ℝ}

/-- The dual inequality of the relative entropy for one test. -/
def Tested (μ ν : Measure Ω) (K : ℝ) (φ : Ω → ℝ) : Prop :=
  (∫ x, φ x ∂μ) - ∫ x, (exp (φ x) - 1) ∂ν ≤ K

lemma bounded_int [IsFiniteMeasure μ] {φ : Ω → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) : Integrable φ μ :=
  (integrable_const M).mono' hφ.aestronglyMeasurable (ae_of_all _ hM)

lemma exp_int [IsFiniteMeasure μ] {φ : Ω → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) : Integrable (fun x => exp (φ x) - 1) μ := by
  refine ((integrable_const (exp M)).mono' (measurable_exp.comp hφ).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)).sub (integrable_const 1)
  change ‖exp (φ x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (hM x))

/-- Bounded measurable tests are limits of bounded continuous ones. -/
lemma tested_measurable [TopologicalSpace Ω] [NormalSpace Ω] [BorelSpace Ω]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ+ν).WeaklyRegular]
    (h : ∀ φ : Ω → ℝ, Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) → Tested μ ν K φ)
    {φ : Ω → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) : Tested μ ν K φ := by
  unfold Tested
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let q := 1 + exp M
  have hq : 0 < q := by positivity
  obtain ⟨g,hg,_⟩ := (bounded_int (μ:=μ+ν) hφ hM).exists_boundedContinuous_integral_sub_le
    (div_pos hε hq)
  let f := fun x => max (-M) (min M (g x))
  have hfc : Continuous f := continuous_const.max (continuous_const.min g.continuous)
  have hfb (x : Ω) : |f x| ≤ M := by
    have : 0 ≤ M := (abs_nonneg _).trans (hM x)
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hd (x : Ω) : |φ x - f x| ≤ |φ x - g x| := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hM x)
    have e : φ x = max (-M) (min M (φ x)) := by rw [min_eq_right h2,max_eq_right h1]
    have a1 := abs_max_sub_max_le_abs (min M (φ x)) (min M (g x)) (-M)
    have a2 := abs_min_sub_min_le_max M (φ x) M (g x)
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at a2
    calc _ = |max (min M (φ x)) (-M) - max (min M (g x)) (-M)| := by
          rw [max_comm _ (-M),max_comm _ (-M),← e]
      _ ≤ _ := a1.trans a2
  have hgm : Measurable (fun x => g x) := g.continuous.measurable
  have hdi (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x => |φ x - f x|) m :=
    ((bounded_int hφ hM).sub (bounded_int hfc.measurable hfb)).abs
  have hgi (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x => |φ x - g x|) m :=
    ((bounded_int hφ hM).sub (bounded_int (M:=‖g‖) hgm fun x => by
      rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x)).abs
  have hsum : (∫ x, |φ x - f x| ∂μ) + ∫ x, |φ x - f x| ∂ν ≤ ε/q := by
    rw [← integral_add_measure (hdi μ) (hdi ν)]
    refine le_trans (integral_mono (hdi _) (hgi _) hd) ?_
    simpa only [Real.norm_eq_abs] using hg
  have h1 : (∫ x, φ x ∂μ) - ∫ x, f x ∂μ ≤ ∫ x, |φ x - f x| ∂μ := by
    rw [← integral_sub (bounded_int hφ hM) (bounded_int hfc.measurable hfb)]
    exact integral_mono ((bounded_int hφ hM).sub (bounded_int hfc.measurable hfb)) (hdi μ)
      fun x => le_abs_self _
  have h2 : (∫ x, (exp (f x) - 1) ∂ν) - ∫ x, (exp (φ x) - 1) ∂ν ≤
      exp M * ∫ x, |φ x - f x| ∂ν := by
    rw [← integral_sub (exp_int hfc.measurable hfb) (exp_int hφ hM),← integral_const_mul]
    refine integral_mono ((exp_int hfc.measurable hfb).sub (exp_int hφ hM)) ((hdi ν).const_mul _)
      fun x => ?_
    change exp (f x) - 1 - (exp (φ x) - 1) ≤ exp M*|φ x - f x|
    have a1 : exp (f x) - exp (φ x) ≤ exp (f x)*(f x - φ x) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (φ x - f x)) (exp_pos (f x)).le
      rw [← exp_add,show f x + (φ x - f x) = φ x by ring] at this
      linarith
    have a2 : exp (f x) ≤ exp M := exp_le_exp.mpr ((le_abs_self _).trans (hfb x))
    have a3 : f x - φ x ≤ |φ x - f x| := by rw [abs_sub_comm]; exact le_abs_self _
    have a4 := mul_le_mul_of_nonneg_left a3 (exp_pos (f x)).le
    have a5 := mul_le_mul_of_nonneg_right a2 (abs_nonneg (φ x - f x))
    linarith
  have h3 := h f hfc ⟨M,hfb⟩
  unfold Tested at h3
  have n1 : 0 ≤ ∫ x, |φ x - f x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have n2 : 0 ≤ ∫ x, |φ x - f x| ∂ν := integral_nonneg fun _ => abs_nonneg _
  have h4 : (∫ x, |φ x - f x| ∂μ) + exp M * ∫ x, |φ x - f x| ∂ν ≤ ε := by
    have a1 := mul_le_mul_of_nonneg_left hsum hq.le
    have a2 : q*(ε/q) = ε := by field_simp
    have a3 := mul_nonneg (exp_pos M).le n1
    have e : q = 1 + exp M := rfl
    rw [a2,e] at a1
    linarith
  linarith

lemma level_bound {r c k : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (hc : c = max k⁻¹ (min k r)) :
    0 ≤ r*log c - c + 1 := by
  have hk0 : 0 < k := by linarith
  have hki : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hc0 : 0 < c := by rw [hc]; exact lt_max_of_lt_left (inv_pos.mpr hk0)
  have hmain : 0 ≤ c*log c - c + 1 := by
    have := klFun_nonneg hc0.le
    unfold klFun at this
    linarith
  rcases le_total k r with h | h
  · rw [min_eq_left h,max_eq_right (hki.trans hk)] at hc
    have hl : 0 ≤ log c := log_nonneg (by rw [hc]; exact hk)
    have := mul_le_mul_of_nonneg_right (hc.le.trans h) hl
    linarith
  rw [min_eq_right h] at hc
  rcases le_total k⁻¹ r with h' | h'
  · rw [max_eq_right h'] at hc
    rwa [← hc]
  · rw [max_eq_left h'] at hc
    have hl : log c ≤ 0 := log_nonpos hc0.le (by rw [hc]; exact hki)
    have := mul_le_mul_of_nonpos_right (h'.trans hc.ge) hl
    linarith

/-- The relative entropy is bounded by its dual inequality on bounded measurable tests. -/
theorem entropy_of_tests [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Ω → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) → Tested μ ν K φ) :
    klDiv μ ν ≤ ENNReal.ofReal K := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have hm (m : ℕ) : m*μ.real s ≤ K := by
      let φ : Ω → ℝ := s.indicator fun _ => (m:ℝ)
      have h1 := h φ (measurable_const.indicator hs) ⟨m,fun x => by
        unfold φ
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx]; simp
        · rw [indicator_of_notMem hx]; simp⟩
      unfold Tested at h1
      have h2 : (∫ x, (exp (φ x) - 1) ∂ν) = 0 := by
        have hn : ∀ᵐ x ∂ν, x ∉ s := measure_eq_zero_iff_ae_notMem.mp h0
        rw [integral_congr_ae (g:=fun _ => (0:ℝ)) (hn.mono fun x hx => by
          change exp (s.indicator _ x) - 1 = 0
          rw [indicator_of_notMem hx]; simp)]
        simp
      rw [h2,integral_indicator hs,setIntegral_const,smul_eq_mul] at h1
      linarith
    by_contra hne
    have hp : 0 < μ.real s := ENNReal.toReal_pos hne (measure_ne_top _ _)
    obtain ⟨m,hm'⟩ := exists_nat_gt (K/μ.real s)
    rw [div_lt_iff₀ hp] at hm'
    exact absurd (hm m) (not_le.mpr hm')
  let r := fun x => (μ.rnDeriv ν x).toReal
  have hrm : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hr0 (x : Ω) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hri : Integrable r ν := Measure.integrable_toReal_rnDeriv
  let c := fun (k : ℕ) x => max ((k:ℝ)+1)⁻¹ (min ((k:ℝ)+1) (r x))
  have hk1 (k : ℕ) : (1:ℝ) ≤ (k:ℝ)+1 := by linarith [k.cast_nonneg (α:=ℝ)]
  have hcm (k : ℕ) : Measurable (c k) := measurable_const.max (measurable_const.min hrm)
  have hc0 (k : ℕ) (x : Ω) : 0 < c k x :=
    lt_max_of_lt_left (inv_pos.mpr (zero_lt_one.trans_le (hk1 k)))
  have hc1 (k : ℕ) (x : Ω) : c k x ≤ (k:ℝ)+1 :=
    max_le ((inv_le_one_of_one_le₀ (hk1 k)).trans (hk1 k)) (min_le_left _ _)
  let φ := fun (k : ℕ) x => log (c k x)
  have hφm (k : ℕ) : Measurable (φ k) := measurable_log.comp (hcm k)
  have hφb (k : ℕ) (x : Ω) : |φ k x| ≤ log ((k:ℝ)+1) := by
    refine abs_le.mpr ⟨?_,log_le_log (hc0 k x) (hc1 k x)⟩
    rw [← log_inv]
    exact log_le_log (inv_pos.mpr (zero_lt_one.trans_le (hk1 k))) (le_max_left _ _)
  let ψ := fun (k : ℕ) x => r x*φ k x - c k x + 1
  have hψ0 (k : ℕ) (x : Ω) : 0 ≤ ψ k x := level_bound (hk1 k) (hr0 x) rfl
  have hci (k : ℕ) : Integrable (c k) ν := bounded_int (M:=(k:ℝ)+1) (hcm k) fun x => by
    rw [abs_of_pos (hc0 k x)]; exact hc1 k x
  have hrφ (k : ℕ) : Integrable (fun x => r x*φ k x) ν := by
    refine (hri.mul_const (log ((k:ℝ)+1))).mono' (hrm.mul (hφm k)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hr0 x)]
    exact mul_le_mul_of_nonneg_left (hφb k x) (hr0 x)
  have hψi (k : ℕ) : Integrable (ψ k) ν := ((hrφ k).sub (hci k)).add (integrable_const 1)
  have hψK (k : ℕ) : (∫ x, ψ k x ∂ν) ≤ K := by
    refine le_trans (le_of_eq ?_) (h (φ k) (hφm k) ⟨_,hφb k⟩)
    have e1 : (∫ x, φ k x ∂μ) = ∫ x, r x*φ k x ∂ν :=
      (integral_rnDeriv_smul hac (f:=φ k)).symm
    have e2 : (∫ x, (exp (φ k x) - 1) ∂ν) = ∫ x, (c k x - 1) ∂ν :=
      integral_congr_ae (ae_of_all _ fun x => by
        change exp (log (c k x)) - 1 = _
        rw [exp_log (hc0 k x)])
    have i1 : Integrable (fun x => c k x - 1) ν := (hci k).sub (integrable_const 1)
    rw [e1,e2,← integral_sub (hrφ k) i1]
    exact integral_congr_ae (ae_of_all _ fun x => by change _ - _ + 1 = _ - (_ - 1); ring)
  have hlim (x : Ω) : Tendsto (fun k => ψ k x) atTop (𝓝 (klFun (r x))) := by
    have hk : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rcases (hr0 x).eq_or_lt with h0 | h0
    · have e (k : ℕ) : ψ k x = 1 - ((k:ℝ)+1)⁻¹ := by
        have h1 : 0 ≤ ((k:ℝ)+1)⁻¹ := (inv_pos.mpr (zero_lt_one.trans_le (hk1 k))).le
        change r x*log (max _ (min _ (r x))) - max _ (min _ (r x)) + 1 = _
        rw [← h0,min_eq_right (zero_le_one.trans (hk1 k)),max_eq_left h1]
        ring
      simp only [e,← h0,klFun_zero]
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp hk)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk.eventually_ge_atTop (r x),
        (tendsto_inv_atTop_zero.comp hk).eventually_le_const h0] with k h1 h2
      change _ = r x*log (max _ (min _ (r x))) - max _ (min _ (r x)) + 1
      change ((k:ℝ)+1)⁻¹ ≤ r x at h2
      rw [min_eq_right h1,max_eq_right h2]
      unfold klFun
      ring
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc (∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂ν)
      = ∫⁻ x, liminf (fun k => ENNReal.ofReal (ψ k x)) atTop ∂ν :=
        lintegral_congr fun x =>
          ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (ψ k x) ∂ν) atTop :=
        lintegral_liminf_le fun k => (((hrm.mul (hφm k)).sub (hcm k)).add_const 1).ennreal_ofReal
    _ ≤ ENNReal.ofReal K := by
        refine liminf_le_of_le (by isBoundedDefault) fun y hy => ?_
        obtain ⟨k,hk⟩ := hy.exists
        refine hk.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hψi k) (ae_of_all _ (hψ0 k))]
        exact ENNReal.ofReal_le_ofReal (hψK k)

end KacRelaxation.Fast
