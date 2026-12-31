-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem rpow_exp_bound {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      x ^ r ≤ C * exp (a * x) := by
  refine ⟨max 1 (exp (-(log (a / r) * r))), le_max_left _ _, ?_⟩
  intro x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.exp_pos (a * x)).le)
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    rw [Real.zero_rpow hr.ne']
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, Real.exp_le_exp]
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos ha hr) hpos)
    rw [Real.log_mul (div_pos ha hr).ne' hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog hr.le
    have hcancel : a / r * x * r = a * x := by
      rw [mul_right_comm, div_mul_cancel₀ _ hr.ne']
    rw [add_mul, sub_mul, hcancel, one_mul] at hmul
    linarith only [hmul, hr]

theorem exp_power_tail {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      L ^ p * exp (-L) ≤ C * L ^ (-q) := by
  obtain ⟨C, hC, hbound⟩ :=
    rpow_exp_bound (add_pos_of_nonneg_of_pos hp hq) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro L hL
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h := hbound L hpos.le
  rw [one_mul, Real.rpow_add hpos] at h
  have hdiv : L ^ p / exp L ≤ C / L ^ q :=
    (div_le_div_iff₀ (Real.exp_pos L) (Real.rpow_pos_of_pos hpos q)).2 h
  rw [Real.exp_neg, Real.rpow_neg hpos.le]
  simpa only [div_eq_mul_inv] using hdiv

theorem exp_absorb {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      x ≤ C * exp (a * x ^ p) := by
  obtain ⟨C, hC, hbound⟩ := rpow_exp_bound (inv_pos.mpr hp) ha
  refine ⟨C, hC, ?_⟩
  intro x hx
  have h := hbound (x ^ p) (Real.rpow_nonneg hx p)
  rw [← Real.rpow_mul hx, mul_inv_cancel₀ hp.ne', Real.rpow_one] at h
  exact h

end KacRelaxation
