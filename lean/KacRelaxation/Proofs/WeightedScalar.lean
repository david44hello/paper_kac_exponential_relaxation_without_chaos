-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.EntropySum

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma weighted_strips_sum (M : ℕ) :
    (∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 1)) + (1 / 2 : ℝ) ^ M = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ (1 / 2 : ℝ) M]
    linarith only [ih]

private lemma weighted_strips_log {a : ℝ} (ha : 1024 ≤ a) (i : ℕ) :
    -log ((1 / 2 : ℝ) ^ (i + 1)) ≤ top a i / 1024 := by
  have hlog : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    -log ((1 / 2 : ℝ) ^ (i + 1)) = ((i : ℝ) + 1) * log 2 := by
      rw [Real.log_pow, one_div, Real.log_inv, Nat.cast_add, Nat.cast_one,
        mul_neg, neg_neg]
    _ ≤ (i : ℝ) + 1 := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog (show 0 ≤ (i : ℝ) + 1 by positivity)
    _ ≤ top a i / 1024 := by
      unfold top
      linarith only [mul_le_mul_of_nonneg_right ha
        (show 0 ≤ (i : ℝ) + 2 by positivity)]

theorem weighted_strips {a : ℝ} (ha : 1024 ≤ a) (M : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i ∈ Finset.range M, 0 ≤ y i) :
    let Y := ∑ i ∈ Finset.range M, y i
    Y * log (1 + Y) ≤
      ∑ i ∈ Finset.range M, (y i * log (1 + y i) + y i * (top a i / 1024)) := by
  let w : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ (i + 1)
  have hw : ∀ i ∈ Finset.range M, 0 < w i := by
    intro i _
    dsimp [w]
    positivity
  have hs : ∑ i ∈ Finset.range M, w i ≤ 1 := by
    calc
      _ ≤ (∑ i ∈ Finset.range M, w i) + (1 / 2 : ℝ) ^ M :=
        le_add_of_nonneg_right (by positivity)
      _ = 1 := weighted_strips_sum M
  refine (log_sum_weighted (Finset.range M) y w hy hw hs).trans ?_
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_add, sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (weighted_strips_log ha i)) (hy i hi)

end Tightening

end KacRelaxation
