-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Jump
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem walk_upper_sum {n : ℕ} (i : Idx n) :
    (∑ j : Idx n, if i < j then (1 : ℝ) else 0) =
      ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := by
  have hs : (Finset.univ.filter fun j : Idx n => i < j) = Finset.Ioi i := by
    ext j
    simp
  rw [← Finset.sum_filter, hs]

private theorem walk_pair_indicator {n : ℕ} (i j : Idx n) :
    (if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0) =
      1 - (if i = j then (1 : ℝ) else 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, hij.ne, not_lt_of_ge hij.le]
  · subst j
    simp
  · simp [hij, Ne.symm hij.ne, not_lt_of_ge hij.le]

theorem walk_pair_count (n : ℕ) :
    (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = Count n * (Count n - 1) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  simp only [← walk_upper_sum]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, walk_pair_indicator]
  simp [Finset.sum_sub_distrib, Idx, Count]
  ring

private theorem walk_pair_constant (n : ℕ) (c : ℝ) :
    (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, c) =
      Count n * (Count n - 1) / 2 * c := by
  rw [← walk_pair_count n]
  simp only [Finset.sum_mul, one_mul]

private theorem walk_turn_angle_measurable {n : ℕ} (i j : Idx n) (v : Walk n) :
    Measurable (fun θ : ℝ => turn i j v θ) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  · by_cases hki : k = i
    · subst k
      simp only [turn, Function.update_of_ne hkj, Function.update_self]
      fun_prop
    · simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
      exact measurable_const

private theorem walk_turn_integral {n : ℕ} (φ : Walk n → ℝ) (hp : Test φ)
    (v : Walk n) (i j : Idx n) :
    (∫ θ, φ (turn i j v θ) - φ v ∂angleLaw) =
      (∫ θ, φ (turn i j v θ) ∂angleLaw) - φ v := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hm : Measurable (fun θ : ℝ => φ (turn i j v θ)) :=
    hp.1.comp (walk_turn_angle_measurable i j v)
  have hi : Integrable (fun θ : ℝ => φ (turn i j v θ)) angleLaw := by
    refine (integrable_const (μ := angleLaw) (1 : ℝ)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.2 (turn i j v θ)).1]
    exact (hp.2 (turn i j v θ)).2
  rw [integral_sub hi (integrable_const (φ v))]
  simp [integral_const]

private theorem walk_gain_algebra (n : ℕ) (s c : ℝ) :
    2 / (Count n - 1) * (s - Count n * (Count n - 1) / 2 * c) =
      Count n * (2 / (Count n * (Count n - 1)) * s - c) := by
  have h : 1 < Count n := by
    unfold Count
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : Count n ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hsub : Count n - 1 ≠ 0 := ne_of_gt (sub_pos.mpr h)
  field_simp
  <;> ring

theorem walk_gain_generator (n : ℕ) (φ : Walk n → ℝ) (hp : Test φ)
    (v : Walk n) :
    walkGenerator φ v = Count n * (walkGain φ v - φ v) := by
  unfold walkGenerator walkGain
  simp only [walk_turn_integral φ hp v, Finset.sum_sub_distrib, walk_pair_constant n]
  exact walk_gain_algebra n _ _

end KacRelaxation
