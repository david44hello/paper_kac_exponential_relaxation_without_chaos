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

theorem interpolate_power {p q L₀ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hL₀ : 1 ≤ L₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ h D A B : ℝ, 0 ≤ h → 0 ≤ D → 0 < A → 0 < B → h ≤ B →
      (∀ L : ℝ, L₀ ≤ L → h ≤ A * L ^ p * D + B * L ^ (-q)) →
      c * h ^ (1 + p / q) / (A * B ^ (p / q)) ≤ D := by
  have hL₀pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀
  refine ⟨1 / (2 * L₀ ^ p * (2 : ℝ) ^ (p / q)), by positivity, ?_⟩
  intro h D A B hh hD hA hB hhB hbound
  rcases hh.eq_or_lt with hh0 | hhpos
  · subst h
    have he : 0 < 1 + p / q := by positivity
    simpa only [Real.zero_rpow he.ne', mul_zero, zero_div] using hD
  · have hx : 1 ≤ 2 * B / h := by
      rw [le_div_iff₀ hhpos]
      linarith
    have hxpos : 0 < 2 * B / h := lt_of_lt_of_le zero_lt_one hx
    have hy : 1 ≤ (2 * B / h) ^ (1 / q) :=
      Real.one_le_rpow hx (by positivity)
    have hypos : 0 < (2 * B / h) ^ (1 / q) :=
      lt_of_lt_of_le zero_lt_one hy
    let L : ℝ := L₀ * (2 * B / h) ^ (1 / q)
    have hL : L₀ ≤ L := le_mul_of_one_le_right hL₀pos.le hy
    have hLpos : 0 < L := lt_of_lt_of_le hL₀pos hL
    have hLq : 2 * B / h ≤ L ^ q := by
      calc
        2 * B / h = ((2 * B / h) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hxpos.le, div_mul_cancel₀ _ hq.ne',
            Real.rpow_one]
        _ ≤ L ^ q :=
          Real.rpow_le_rpow hypos.le
            (le_mul_of_one_le_left hypos.le hL₀) hq.le
    have htail : B * L ^ (-q) ≤ h / 2 := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hLpos q)]
      linarith only [(div_le_iff₀ hhpos).mp hLq]
    have hmain : h / 2 ≤ A * L ^ p * D := by
      linarith only [hbound L hL, htail]
    have hLp : L ^ p =
        L₀ ^ p * ((2 : ℝ) ^ (p / q) * B ^ (p / q) / h ^ (p / q)) := by
      have htwoB : 0 < 2 * B := by positivity
      unfold L
      rw [Real.mul_rpow hL₀pos.le hypos.le,
        ← Real.rpow_mul hxpos.le,
        show (1 / q) * p = p / q by ring,
        Real.div_rpow htwoB.le hhpos.le,
        Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hB.le]
    calc
      1 / (2 * L₀ ^ p * (2 : ℝ) ^ (p / q)) * h ^ (1 + p / q) /
          (A * B ^ (p / q)) = h / 2 / (A * L ^ p) := by
        rw [Real.rpow_add hhpos, Real.rpow_one, hLp]
        have h₁ := Real.rpow_pos_of_pos hL₀pos p
        have h₂ := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (p / q)
        have h₃ := Real.rpow_pos_of_pos hB (p / q)
        have h₄ := Real.rpow_pos_of_pos hhpos (p / q)
        field_simp <;> ring
      _ ≤ D := by
        rw [div_le_iff₀ (mul_pos hA (Real.rpow_pos_of_pos hLpos p))]
        rw [mul_comm D]
        exact hmain

end KacRelaxation

