-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.GainRotation
public import KacRelaxation.Proofs.TestOrder

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem pair_test_mul_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f φ : Ω → ℝ} (hf : Density μ f) (hp : Test φ) :
    Integrable (fun x => φ x * f x) μ := by
  have hfi : Integrable f μ := by
    by_contra hn
    have h := hf.mass
    rw [integral_undef hn] at h
    exact zero_ne_one h
  refine hfi.mono (hp.1.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖φ x * f x‖ ≤ ‖f x‖
  rw [norm_mul, Real.norm_eq_abs (φ x), abs_of_nonneg (hp.2 x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp.2 x).2

private theorem pair_turn_angle_measurable {n : ℕ} (i j : Idx n)
    (v : Walk n) : Measurable (fun θ : ℝ => turn i j v θ) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  by_cases hki : k = i
  · subst k
    simp only [turn, Function.update_of_ne hkj, Function.update_self]
    fun_prop
  simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact measurable_const

private theorem pair_angle_difference {n : ℕ} (i j : Idx n)
    {φ : Walk n → ℝ} (hp : Test φ) (v : Walk n) :
    (∫ θ, φ v - φ (turn i j v θ) ∂angleLaw) =
      φ v - ∫ θ, φ (turn i j v θ) ∂angleLaw := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hm : Measurable (fun θ => φ (turn i j v θ)) :=
    hp.1.comp (pair_turn_angle_measurable i j v)
  have hi : Integrable (fun θ => φ (turn i j v θ)) angleLaw := by
    refine (integrable_const (μ := angleLaw) (1 : ℝ)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with θ
    change ‖φ (turn i j v θ)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.2 _).1]
    exact (hp.2 _).2
  rw [integral_sub (integrable_const (φ v)) hi]
  simp [integral_const]

theorem pair_drop_difference {n : ℕ} (i j : Idx n) (hij : i < j)
    {f φ : Walk n → ℝ} (hf : Density (σ n) f)
    (hp : Test φ) :
    pairDrop f φ i j = meanTest (σ n) f φ -
      meanTest (σ n) f (fun v => ∫ θ, φ (turn i j v θ) ∂angleLaw) := by
  have havg := (rot_test i j hij hp).1
  have hi := pair_test_mul_integrable hf hp
  have hj := pair_test_mul_integrable hf havg
  unfold pairDrop meanTest
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with v
  rw [pair_angle_difference i j hp v, sub_mul]

end KacRelaxation
