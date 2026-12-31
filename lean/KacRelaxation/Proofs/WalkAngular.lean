-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest
public import KacRelaxation.Proofs.CircleOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma pair_turn_measurable (v : Walk 0) :
    Measurable (turn 0 1 v) := by
  apply measurable_pi_lambda
  intro i
  by_cases h₁ : i = 1
  · subst i
    simp only [turn, Function.update_self]
    fun_prop
  · by_cases h₀ : i = 0
    · subst i
      simp only [turn, Function.update_of_ne h₁, Function.update_self]
      fun_prop
    · simp only [turn, Function.update_of_ne h₁, Function.update_of_ne h₀]
      exact measurable_const

private lemma pair_average_map (k : ℝ) (v : Walk 0) :
    (∫ θ, pairSum k (v 0) (v 1) θ ∂angleLaw) =
      (∫ w : Walk 0, (w 0 ^ 2) ^ k + (w 1 ^ 2) ^ k
        ∂(angleLaw.map (turn 0 1 v))) := by
  have hm : Measurable (fun w : Walk 0 =>
      (w 0 ^ 2) ^ k + (w 1 ^ 2) ^ k) := by
    fun_prop
  rw [integral_map (pair_turn_measurable v).aemeasurable
    hm.aestronglyMeasurable]
  have h01 : (0 : Idx 0) ≠ 1 := by decide
  simp only [pairSum, turn, Function.update_of_ne h01, Function.update_self]

private lemma pair_energy_coords (v : Walk 0) :
    energy v = v 0 ^ 2 + v 1 ^ 2 := by
  change (∑ i : Fin 2, ‖v i‖ ^ 2) = _
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma pair_average_on_orbit (k : ℝ) (v w : Walk 0)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 2)
    (hw : w 0 ^ 2 + w 1 ^ 2 = 2) :
    (∫ θ, pairSum k (v 0) (v 1) θ ∂angleLaw) =
      (∫ θ, pairSum k (w 0) (w 1) θ ∂angleLaw) := by
  have heq := walk_orbit_same v w
    ((pair_energy_coords v).trans hv)
    ((pair_energy_coords w).trans hw)
  rw [pair_average_map k v, pair_average_map k w, heq]

private lemma pair_average_scale (k r a b : ℝ) :
    (∫ θ, pairSum k (r * a) (r * b) θ ∂angleLaw) =
      (∫ θ, pairSum k a b θ ∂angleLaw) * (r ^ 2) ^ k := by
  have hs (z : ℝ) :
      ((z * r) ^ 2) ^ k = (z ^ 2) ^ k * (r ^ 2) ^ k := by
    rw [mul_pow, Real.mul_rpow (sq_nonneg z) (sq_nonneg r)]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  have h₀ : cos θ * (r * a) - sin θ * (r * b) =
      (cos θ * a - sin θ * b) * r := by ring
  have h₁ : sin θ * (r * a) + cos θ * (r * b) =
      (sin θ * a + cos θ * b) * r := by ring
  unfold pairSum
  rw [h₀, h₁, hs, hs, ← add_mul]

theorem pair_average {k : ℝ} (hk : 1 < k) (x y : ℝ) :
    (∫ θ, pairSum k x y θ ∂angleLaw) =
      (∫ θ, pairSum k 1 0 θ ∂angleLaw) * (x^2 + y^2)^k := by
  have hs : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  rcases hs.eq_or_lt with hz | hp
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    have hk0 : k ≠ 0 := by linarith
    simp [hx, hy, pairSum, Real.zero_rpow hk0]
  · let r := √((x ^ 2 + y ^ 2) / 2)
    have hr : 0 < r := Real.sqrt_pos.2 (half_pos hp)
    have hr2 : r ^ 2 = (x ^ 2 + y ^ 2) / 2 :=
      Real.sq_sqrt (half_pos hp).le
    have hnorm : (x / r) ^ 2 + (y / r) ^ 2 = 2 := by
      rw [div_pow, div_pow, ← add_div]
      apply (div_eq_iff (pow_ne_zero 2 hr.ne')).2
      rw [hr2]
      ring
    have hsqrt : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htwo : (√(2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = 2 := by
      rw [hsqrt]
      norm_num
    have horbit :
        (∫ θ, pairSum k (x / r) (y / r) θ ∂angleLaw) =
          (∫ θ, pairSum k (√2) 0 θ ∂angleLaw) :=
      pair_average_on_orbit k ![x / r, y / r] ![√2, 0] hnorm htwo
    have hcancel (z : ℝ) : r * (z / r) = z := by
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    have hscale := pair_average_scale k r (x / r) (y / r)
    rw [hcancel x, hcancel y] at hscale
    have hbase := pair_average_scale k (√2) 1 0
    rw [mul_one, mul_zero, hsqrt] at hbase
    have hrad : 2 * r ^ 2 = x ^ 2 + y ^ 2 := by
      rw [hr2]
      ring
    rw [hscale, horbit, hbase, mul_assoc,
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r), hrad]

end KacRelaxation
