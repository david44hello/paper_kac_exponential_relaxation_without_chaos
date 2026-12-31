-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere

private lemma turn_turn_add {n : ℕ} {i j : Idx n} (hij : i ≠ j)
    (v : Walk n) (θ φ : ℝ) :
    turn i j (turn i j v θ) φ = turn i j v (φ + θ) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [turn, hij, Real.cos_add, Real.sin_add] <;> ring
  by_cases hkj : k = j
  · subst k
    simp [turn, hij, Real.cos_add, Real.sin_add] <;> ring
  simp [turn, hki, hkj]

private lemma angleLaw_shift (g : ℝ → ℝ)
    (hg : Function.Periodic g (2 * π)) (θ : ℝ) :
    (∫ φ, g (φ + θ) ∂angleLaw) = ∫ φ, g φ ∂angleLaw := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have heq : (∫ φ in (0 : ℝ)..2 * π, g (φ + θ)) =
      ∫ φ in (0 : ℝ)..2 * π, g φ := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_zero, add_comm (2 * π) θ] using
      hg.intervalIntegral_add_eq θ 0
  rw [intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_of_le hπ] at heq
  unfold angleLaw
  rw [integral_smul_measure, integral_smul_measure,
    integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc, heq]

theorem circle_orbit {n : ℕ} (e : Edge n) (f : Walk n → ℝ) (x : Walk n) (θ : ℝ) :
    circle e f (turn e.1 e.2.val x θ) = circle e f x := by
  have hij : e.1 ≠ e.2.val := ne_of_lt (Finset.mem_Ioi.mp e.2.property)
  have hper : Function.Periodic
      (fun φ => f (turn e.1 e.2.val x φ)) (2 * π) := by
    intro φ
    simp only [turn, Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold circle
  simp only [turn_turn_add hij]
  exact angleLaw_shift (fun φ => f (turn e.1 e.2.val x φ)) hper θ

end Sphere

end KacRelaxation
