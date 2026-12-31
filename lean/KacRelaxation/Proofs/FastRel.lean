-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyDual

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

open Tightening

/-- Relative cost of two densities at one point, in real numbers. -/
def cost (a b : ℝ) := a*log a - a*log b - a + b

lemma cost_eta {a b : ℝ} (hb : 0 < b) : cost a b = b * eta (a/b) := by
  unfold cost eta
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [log_div ha hb.ne']
    field_simp

lemma cost_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) (s : ℝ) :
    s*a + b ≤ cost a b + b*exp s := by
  rcases hb.eq_or_lt with h0 | hb
  · rw [← h0,h h0.symm]; simp [cost]
  rw [cost_eta hb]
  have := mul_le_mul_of_nonneg_left (eta_tangent (div_nonneg ha hb.le) s) hb.le
  have e : b*(s*(a/b)+1) = s*a+b := by field_simp
  rw [e] at this
  linarith

lemma cost_sup {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ q : ℚ, (q:ℝ)*a + b ≤ y + b*exp q) : cost a b ≤ y := by
  rw [cost_eta hb,← le_div_iff₀' hb]
  refine eta_sup (div_nonneg ha hb.le) fun q => ?_
  have := div_le_div_of_nonneg_right (h q) hb.le
  have e1 : ((q:ℝ)*a+b)/b = q*(a/b)+1 := by field_simp
  have e2 : (y+b*exp q)/b = y/b+exp q := by field_simp
  rwa [e1,e2] at this

lemma cost_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) : 0 ≤ cost a b := by
  have := cost_young ha hb h 0
  simp only [zero_mul,exp_zero,mul_one] at this
  linarith

/-- Relative cost with values in [0,∞]. -/
def rel (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if b = 0 ∧ a ≠ 0 then ∞ else ENNReal.ofReal (cost a.toReal b.toReal)

lemma rel_of {a b : ℝ≥0∞} (h : b = 0 → a = 0) : rel a b = ENNReal.ofReal (cost a.toReal b.toReal) :=
  ite_eq_right (by rintro ⟨h1,h2⟩; exact h2 (h h1))

lemma rel_top {a b : ℝ≥0∞} (h : b = 0) (h' : a ≠ 0) : rel a b = ∞ := ite_eq_left ⟨h,h'⟩

lemma rel_self (a : ℝ≥0∞) : rel a a = 0 := by
  rw [rel_of id]; simp [cost]

lemma rel_zero {b : ℝ≥0∞} (hb : b ≠ ∞) : rel 0 b = b := by
  rw [rel_of fun _ => rfl]
  simp [cost,hb]

lemma rel_meas : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ => rel p.1 p.2) := by
  unfold rel cost
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_const).compl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}

/-- The cost decreases under averaging. -/
theorem rel_average (hf : Measurable f) (hg : Measurable g) (hF : (∫⁻ x, f x ∂μ) ≠ ∞)
    (hG : (∫⁻ x, g x ∂μ) ≠ ∞) :
    rel (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, rel (f x) (g x) ∂μ := by
  by_cases hY : (∫⁻ x, rel (f x) (g x) ∂μ) = ∞
  · rw [hY]; exact le_top
  have hrm : Measurable (fun x => rel (f x) (g x)) := rel_meas.comp (hf.prodMk hg)
  have hfin := ae_lt_top hrm hY
  have hac : ∀ᵐ x ∂μ, g x = 0 → f x = 0 := hfin.mono fun x hx h0 => by
    by_contra h
    rw [rel_top h0 h] at hx
    exact lt_irrefl _ hx
  have hf' := ae_lt_top hf hF
  have hg' := ae_lt_top hg hG
  have hzero : (∫⁻ x, g x ∂μ) = 0 → (∫⁻ x, f x ∂μ) = 0 := fun h => by
    rw [lintegral_eq_zero_iff hg] at h
    rw [lintegral_eq_zero_iff hf]
    filter_upwards [h,hac] with x h1 h2 using h2 h1
  rw [rel_of hzero]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rcases eq_or_ne (∫⁻ x, g x ∂μ) 0 with h0 | h0
  · rw [hzero h0,h0]; simp [cost]
  have hiF := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hF
  have hiG := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hG
  have hiY := integrable_toReal_of_lintegral_ne_top hrm.aemeasurable hY
  refine cost_sup ENNReal.toReal_nonneg (ENNReal.toReal_pos h0 hG) fun q => ?_
  rw [← integral_toReal hf.aemeasurable hf',← integral_toReal hg.aemeasurable hg',
    ← integral_toReal hrm.aemeasurable hfin,← integral_const_mul,← integral_mul_const,
    ← integral_add (hiF.const_mul _) hiG,← integral_add hiY (hiG.mul_const _)]
  refine integral_mono_ae ((hiF.const_mul _).add hiG) (hiY.add (hiG.mul_const _)) ?_
  filter_upwards [hac,hg'] with x h1 h2
  have hz : (g x).toReal = 0 → (f x).toReal = 0 := fun h => by
    rw [h1 ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right h2.ne)]; rfl
  change (q:ℝ)*(f x).toReal + (g x).toReal ≤ (rel (f x) (g x)).toReal + (g x).toReal*exp q
  rw [rel_of h1,ENNReal.toReal_ofReal (cost_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz)]
  exact cost_young ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz q

/-- Exact splitting of the cost through the mean. -/
theorem rel_split [IsProbabilityMeasure μ] (hf : Measurable f) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hfB : ∀ x, f x ≤ B) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (∫⁻ x, rel (f x) c ∂μ) =
      (∫⁻ x, rel (f x) (∫⁻ y, f y ∂μ) ∂μ) + rel (∫⁻ y, f y ∂μ) c := by
  let F := ∫⁻ y, f y ∂μ
  have hF : F ≠ ∞ := ne_top_of_le_ne_top hB
    ((lintegral_mono hfB).trans_eq (by simp))
  change _ = (∫⁻ x, rel (f x) F ∂μ) + rel F c
  rcases eq_or_ne F 0 with h0 | h0
  · have hae : f =ᵐ[μ] 0 := (lintegral_eq_zero_iff hf).mp h0
    have h1 (c : ℝ≥0∞) : (∫⁻ x, rel (f x) c ∂μ) = rel 0 c := by
      rw [lintegral_congr_ae (hae.mono fun x hx => by
        change rel (f x) c = rel 0 c
        rw [hx]; rfl)]
      simp
    rw [h1,h1,h0,rel_self,zero_add]
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [rel_top hc0 h0,add_top]
    have hpos : μ {x | f x ≠ 0} ≠ 0 := fun h => h0 ((lintegral_eq_zero_iff hf).mpr (by
      exact h))
    refine eq_top_iff.mpr ?_
    calc (∞ : ℝ≥0∞) = ∫⁻ x in {x | f x ≠ 0}, ∞ ∂μ := by
          rw [setLIntegral_const,ENNReal.top_mul hpos]
      _ ≤ ∫⁻ x in {x | f x ≠ 0}, rel (f x) c ∂μ :=
          setLIntegral_mono' (measurableSet_eq_fun hf measurable_const).compl
            fun x hx => (rel_top hc0 hx).ge
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hfx (x : Ω) : f x ≠ ∞ := ne_top_of_le_ne_top hB (hfB x)
  let φ := fun x => (f x).toReal
  have hφm : Measurable φ := hf.ennreal_toReal
  have hφ0 (x : Ω) : 0 ≤ φ x := ENNReal.toReal_nonneg
  have hφB (x : Ω) : φ x ≤ B.toReal := ENNReal.toReal_mono hB (hfB x)
  have hφi : Integrable φ μ := (integrable_const B.toReal).mono' hφm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hφ0 x)]; exact hφB x)
  have hF' : (∫ x, φ x ∂μ) = F.toReal :=
    integral_toReal hf.aemeasurable (ae_of_all _ fun x => (hfx x).lt_top)
  have hlog : Integrable (fun x => φ x*log (φ x)) μ := by
    refine (integrable_const (B.toReal^2+1)).mono'
      (hφm.mul (measurable_log.comp hφm)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 := hφ0 x
    have h2 := hφB x
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · have := cost_nonneg (b:=1) h1 zero_le_one (fun h => absurd h one_ne_zero)
      simp only [cost,log_one,mul_zero,sub_zero] at this
      nlinarith [sq_nonneg (B.toReal-1),sq_nonneg (B.toReal)]
    · have h3 := mul_le_mul_of_nonneg_left (log_le_self h1) h1
      nlinarith
  have hcost (d : ℝ≥0∞) : Integrable (fun x => cost (φ x) d.toReal) μ :=
    ((hlog.sub (hφi.mul_const _)).sub hφi).add (integrable_const _)
  have hrel (d : ℝ≥0∞) (hd : d ≠ 0) (hd' : d ≠ ∞) :
      (∫⁻ x, rel (f x) d ∂μ) = ENNReal.ofReal (∫ x, cost (φ x) d.toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hcost d) (ae_of_all _ fun x =>
      cost_nonneg (hφ0 x) ENNReal.toReal_nonneg fun h =>
        absurd h (ENNReal.toReal_pos hd hd').ne')]
    exact lintegral_congr fun x => rel_of fun h => absurd h hd
  have hcF : 0 < F.toReal := ENNReal.toReal_pos h0 hF
  have hcc : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  rw [hrel c hc0 hc,hrel F h0 hF,rel_of fun h => absurd h hc0,← ENNReal.ofReal_add
    (integral_nonneg fun x => cost_nonneg (hφ0 x) hcF.le fun h => absurd h hcF.ne')
    (cost_nonneg hcF.le hcc.le fun h => absurd h hcc.ne')]
  congr 1
  have he : (fun x => cost (φ x) c.toReal) = fun x => cost (φ x) F.toReal +
      (φ x*(log F.toReal - log c.toReal) + (c.toReal - F.toReal)) := by
    funext x; unfold cost; ring
  have i1 : Integrable (fun x => φ x*(log F.toReal - log c.toReal)) μ := hφi.mul_const _
  have i2 : Integrable (fun x => φ x*(log F.toReal - log c.toReal) + (c.toReal - F.toReal)) μ :=
    i1.add (integrable_const _)
  rw [he,integral_add (hcost F) i2,integral_add i1 (integrable_const _),integral_mul_const,hF']
  simp only [integral_const,probReal_univ,one_smul]
  unfold cost
  ring

end KacRelaxation.Fast
