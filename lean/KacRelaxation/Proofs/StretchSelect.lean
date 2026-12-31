-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem stretch_select {p d : ℝ} (hp : 0 < p) (hpl : p ≤ 1) (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ ∀ u B : ℝ, 0 < u → u ≤ B / exp 1 →
      ∃ L : ℝ, 48 ≤ L ∧ B * exp (-(d * L ^ p)) ≤ u ∧
        L ^ (1-p) ≤ R * (log (B/u)) ^ (1/p-1) := by
  let M : ℝ := max 48 ((1 / d) ^ (1 / p))
  have hM48 : 48 ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM48
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hp.ne', Real.rpow_one]
  have hdM : 1 ≤ d * M ^ p := by
    rw [mul_comm d]
    apply (div_le_iff₀ hd).mp
    calc
      1 / d = ((1 / d) ^ (1 / p)) ^ p := (hpow _ (by positivity)).symm
      _ ≤ M ^ p :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp.le
  refine ⟨M ^ (1 - p), Real.rpow_pos_of_pos hM _, ?_⟩
  intro u B hu hub
  have huB : u * exp 1 ≤ B := (le_div_iff₀ (Real.exp_pos 1)).mp hub
  have hB : 0 < B := lt_of_lt_of_le (mul_pos hu (Real.exp_pos 1)) huB
  have hratio : exp 1 ≤ B / u := by
    apply (le_div_iff₀ hu).mpr
    rw [mul_comm]
    exact huB
  let y : ℝ := log (B / u)
  have hy : 1 ≤ y := by
    simpa only [y, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hratio
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hyp : 0 ≤ y ^ (1 / p) := Real.rpow_nonneg hy0 _
  refine ⟨M * y ^ (1 / p), ?_, ?_, ?_⟩
  · exact hM48.trans
      (le_mul_of_one_le_right hM.le (Real.one_le_rpow hy (by positivity)))
  · have hbound : y ≤ d * (M * y ^ (1 / p)) ^ p := by
      rw [Real.mul_rpow hM.le hyp, hpow y hy0, ← mul_assoc]
      exact le_mul_of_one_le_left hy0 hdM
    calc
      B * exp (-(d * (M * y ^ (1 / p)) ^ p)) ≤ B * exp (-y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbound)) hB.le
      _ = u := by
        dsimp only [y]
        rw [Real.exp_neg, Real.exp_log (div_pos hB hu)]
        field_simp
  · have heq : 1 / p * (1 - p) = 1 / p - 1 := by
      rw [mul_sub, mul_one, div_mul_cancel₀ _ hp.ne']
    apply le_of_eq
    rw [Real.mul_rpow hM.le hyp, ← Real.rpow_mul hy0, heq]

end KacRelaxation
