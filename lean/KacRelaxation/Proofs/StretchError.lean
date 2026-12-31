-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ExpTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem stretch_error {p d C A : ℝ} (hp : 0 < p) (hpl : p ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1/2) (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ B : ℝ, exp 1 ≤ B ∧ ∀ K L E : ℝ, 0 ≤ K → 48 ≤ L →
      E ≤ A * exp (-(d * L ^ p)) →
      C * L ^ (1-p) * exp (-L) + C * (1+K) * E ≤
        (B * (1+K) / 2) * exp (-(d * L ^ p)) := by
  obtain ⟨M, hM, hbound⟩ :=
    exp_absorb (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hM0 : 0 ≤ M := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hA0 : 0 ≤ A := by linarith
  refine ⟨exp 1 + 2 * C * (M + A), le_add_of_nonneg_right (by positivity), ?_⟩
  intro K L E hK hL hE
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hpow (q : ℝ) (hq : q ≤ 1) : L ^ q ≤ L := by
    calc
      L ^ q ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hq
      _ = L := Real.rpow_one L
  have hdL : d * L ^ p ≤ 1 / 2 * L :=
    mul_le_mul hd' (hpow p hpl) (Real.rpow_nonneg hL0 p) (by norm_num)
  have hML := hbound L hL0
  rw [Real.rpow_one] at hML
  have htail : L ^ (1 - p) * exp (-L) ≤ M * exp (-(d * L ^ p)) := by
    calc
      L ^ (1 - p) * exp (-L) ≤ (M * exp (1 / 2 * L)) * exp (-L) :=
        mul_le_mul_of_nonneg_right
          ((hpow (1 - p) (by linarith)).trans hML) (Real.exp_pos _).le
      _ = M * exp (1 / 2 * L + -L) := by
        rw [mul_assoc, Real.exp_add]
      _ ≤ M * exp (-(d * L ^ p)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hdL])) hM0
  have hCK : C ≤ C * (1 + K) :=
    le_mul_of_one_le_right hC0 (le_add_of_nonneg_right hK)
  have hfirst : C * L ^ (1 - p) * exp (-L) ≤
      C * (1 + K) * (M * exp (-(d * L ^ p))) := by
    rw [mul_assoc C (L ^ (1 - p)) (exp (-L))]
    exact mul_le_mul hCK htail (by positivity) (by positivity)
  calc
    _ ≤ C * (1 + K) * (M * exp (-(d * L ^ p))) +
        C * (1 + K) * (A * exp (-(d * L ^ p))) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = (2 * C * (M + A) * (1 + K) / 2) * exp (-(d * L ^ p)) := by
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Real.exp_pos 1).le) (by positivity)

end KacRelaxation
