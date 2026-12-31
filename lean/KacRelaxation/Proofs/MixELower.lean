-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

private lemma normal_probability (s : ℝ) : IsProbabilityMeasure (normal s) := by
  constructor
  unfold normal
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private lemma mixture_quadratic_identity (p : Temp) :
    (1 - p.δ) * (p.B * p.a) = p.α := by
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hu : (1 - p.δ) * (p.T - p.a) = p.T - 1 := by
    linarith only [p.unit]
  calc
    (1 - p.δ) * (p.B * p.a) =
        (1 - p.δ) * (p.T - p.a) / (2 * p.T) := by
      unfold B
      field_simp <;> ring
    _ = p.α := by
      rw [hu]
      unfold α
      field_simp <;> ring

theorem mix_entropy_lower (p : Temp)
    (hsq : ∀ s : ℝ, 0 < s →
       Integrable (fun x : ℝ => x^2) (normal s) ∧ (∫ x : ℝ, x^2 ∂normal s) = s)
    (hw : ∀ x : ℝ, 0 < p.d ∧ p.d ≤ p.w x ∧ p.w x ≤ 2 ∧
      0 ≤ p.posterior x ∧ p.posterior x ≤ 1) :
    Continuous (fun x => log (p.w x)) ∧ Integrable (fun x => log (p.w x)) p.mix ∧
    (1-p.δ) * log p.A + p.δ * log p.d ≤ (∫ x, log (p.w x) ∂p.mix) + p.α := by
  have ha : 0 < p.a := by linarith [p.cold]
  have hδ : 0 < 1 - p.δ := by linarith [p.small]
  have hA : 0 < p.A := by
    unfold A
    exact div_pos hδ (Real.sqrt_pos.2 ha)
  have hd : 0 < p.d := (hw 0).1
  have hpos (x : ℝ) : 0 < p.w x :=
    lt_of_lt_of_le hd (hw x).2.1
  have hwcont : Continuous p.w := by
    unfold w
    fun_prop
  have hcont : Continuous (fun x => log (p.w x)) :=
    hwcont.log (fun x => (hpos x).ne')
  have hlow (x : ℝ) : log p.d ≤ log (p.w x) :=
    Real.log_le_log hd (hw x).2.1
  have hupp (x : ℝ) : log (p.w x) ≤ log 2 :=
    Real.log_le_log (hpos x) (hw x).2.2.1
  have hint (s : ℝ) : Integrable (fun x => log (p.w x)) (normal s) := by
    letI : IsProbabilityMeasure (normal s) := normal_probability s
    refine (integrable_const (μ := normal s) (|log p.d| + |log 2|)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith only [hlow x, neg_abs_le (log p.d), abs_nonneg (log 2)]
    · linarith only [hupp x, le_abs_self (log 2), abs_nonneg (log p.d)]
  have hleft : Integrable (fun x => log (p.w x))
      (ENNReal.ofReal (1 - p.δ) • normal p.a) := by
    apply (hint p.a).smul_measure
    simp
  have hright : Integrable (fun x => log (p.w x))
      (ENNReal.ofReal p.δ • normal p.T) := by
    apply (hint p.T).smul_measure
    simp
  refine ⟨hcont, hleft.add_measure hright, ?_⟩
  letI haProb : IsProbabilityMeasure (normal p.a) := normal_probability p.a
  letI hTProb : IsProbabilityMeasure (normal p.T) := normal_probability p.T
  obtain ⟨hsqInt, hsqEq⟩ := hsq p.a ha
  have hmul : Integrable (fun x : ℝ => p.B * x^2) (normal p.a) :=
    hsqInt.const_mul p.B
  have hcold : log p.A - p.B * p.a ≤
      ∫ x, log (p.w x) ∂normal p.a := by
    calc
      log p.A - p.B * p.a =
          ∫ x : ℝ, (log p.A - p.B * x^2) ∂normal p.a := by
        rw [integral_sub (integrable_const _) hmul, integral_const_mul, hsqEq]
        simp
      _ ≤ ∫ x, log (p.w x) ∂normal p.a := by
        refine integral_mono ((integrable_const _).sub hmul) (hint p.a) ?_
        intro x
        change log p.A - p.B * x^2 ≤ log (p.w x)
        have he := Real.exp_pos (-p.B * x^2)
        have hle : p.A * exp (-p.B * x^2) ≤ p.w x := by
          unfold w
          exact le_add_of_nonneg_right hd.le
        have hlog := Real.log_le_log (mul_pos hA he) hle
        rw [Real.log_mul hA.ne' he.ne', Real.log_exp, neg_mul,
          ← sub_eq_add_neg] at hlog
        exact hlog
  have hhot : log p.d ≤ ∫ x, log (p.w x) ∂normal p.T := by
    calc
      log p.d = ∫ _x : ℝ, log p.d ∂normal p.T := by simp
      _ ≤ ∫ x, log (p.w x) ∂normal p.T := by
        exact integral_mono (integrable_const _) (hint p.T) hlow
  unfold mix
  rw [integral_add_measure hleft hright, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofReal p.hot.le, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hcold hδ.le,
    mul_le_mul_of_nonneg_left hhot p.hot.le, mixture_quadratic_identity p]

end Temp

end KacRelaxation
