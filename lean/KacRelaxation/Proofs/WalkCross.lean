-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma pow_cross_ordered {k x y : ℝ} (hk : 1 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x + y)^k ≤ x^k + (k * (2 : ℝ)^(k - 1)) * (x^(k - 1) * y) := by
  rcases hy.eq_or_lt with hy0 | hypos
  · subst y
    simp
  have hk0 : 0 < k := by linarith
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u ^ k) (k * t ^ (k - 1)) t := by
    intro t
    simpa only [one_mul, mul_one] using
      (hasDerivAt_id' t).rpow_const (Or.inr hk.le)
  have hdiff : Differentiable ℝ (fun t : ℝ => t ^ k) :=
    fun t => (hd t).differentiableAt
  have hxy : x < x + y := by linarith
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ k) hxy
    hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [(hd c).deriv, show x + y - x = y by ring] at he
  have heq : k * c ^ (k - 1) * y = (x + y)^k - x^k :=
    (eq_div_iff hypos.ne').mp he
  have hc0 : 0 ≤ c := hx.trans hc.1.le
  have hc2 : c ≤ 2 * x := by linarith [hc.2]
  have hp := Real.rpow_le_rpow hc0 hc2 (sub_nonneg.mpr hk.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx] at hp
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hk0.le) hypos.le
  linarith only [heq, hb]

theorem pow_cross {k : ℝ} (hk : 1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x+y)^k ≤ x^k + y^k + C * (x^(k-1)*y + y^(k-1)*x) := by
  let C : ℝ := k * (2 : ℝ) ^ (k - 1)
  have hk0 : 0 < k := by linarith
  have hC : 0 < C := by
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  have hordered : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a →
      (a + b)^k ≤ a^k + b^k + C * (a^(k - 1) * b + b^(k - 1) * a) := by
    intro a b ha hb hba
    have h1 : (a + b)^k ≤ a^k + C * (a^(k - 1) * b) :=
      pow_cross_ordered hk ha hb hba
    have h2 : 0 ≤ b^k := Real.rpow_nonneg hb _
    have h3 : 0 ≤ C * (b^(k - 1) * a) := by positivity
    linarith only [h1, h2, h3]
  intro x y hx hy
  rcases le_total y x with hyx | hxy
  · exact hordered x y hx hy hyx
  · rw [add_comm x y, add_comm (x^k) (y^k),
      add_comm (x^(k - 1) * y) (y^(k - 1) * x)]
    exact hordered y x hy hx hxy

theorem pow_absorb {k ε : ℝ} (hk : 1 < k) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x → x^(k-1) ≤ ε * x^k + M := by
  refine ⟨(1 / ε) ^ (k - 1), by positivity, ?_⟩
  intro x hx
  rcases le_total x (1 / ε) with h | h
  · calc
      x ^ (k - 1) ≤ (1 / ε) ^ (k - 1) :=
        Real.rpow_le_rpow hx h (sub_nonneg.mpr hk.le)
      _ ≤ ε * x^k + (1 / ε) ^ (k - 1) :=
        le_add_of_nonneg_left (by positivity)
  · have hxpos : 0 < x :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ε) h
    have h1 : 1 ≤ x * ε := (div_le_iff₀ hε).mp h
    have hpow : x ^ k = x ^ (k - 1) * x := by
      calc
        x ^ k = x ^ ((k - 1) + 1) := by rw [sub_add_cancel]
        _ = x ^ (k - 1) * x := by
          rw [Real.rpow_add hxpos, Real.rpow_one]
    calc
      x ^ (k - 1) = x ^ (k - 1) * 1 := (mul_one _).symm
      _ ≤ x ^ (k - 1) * (x * ε) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx _)
      _ = ε * x ^ k := by rw [hpow]; ring
      _ ≤ ε * x ^ k + (1 / ε) ^ (k - 1) :=
        le_add_of_nonneg_right (by positivity)

end KacRelaxation
