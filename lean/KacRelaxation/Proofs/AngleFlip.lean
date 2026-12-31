-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem angle_flip (g : ℝ → ℝ) :
    (∫ θ, g (2*π - θ) ∂angleLaw) = ∫ θ, g θ ∂angleLaw := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  unfold angleLaw
  rw [integral_smul_measure, integral_smul_measure,
    integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem turn_flip {n : ℕ} (i j : Idx n) (h : i ≠ j) (v : Walk n) (θ : ℝ) :
    turn i j v (2*π-θ) = turn j i v θ := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [turn, h, h.symm, Real.cos_sub, Real.sin_sub,
      Real.cos_two_pi, Real.sin_two_pi] <;> ring
  by_cases hkj : k = j
  · subst k
    simp [turn, h, h.symm, Real.cos_sub, Real.sin_sub,
      Real.cos_two_pi, Real.sin_two_pi] <;> ring
  simp [turn, hki, hkj]

theorem turn_perm {n : ℕ} (e : Equiv.Perm (Idx n)) (i j : Idx n)
    (h : i ≠ j) (v : Walk n) (θ : ℝ) :
    turn i j (v ∘ e) θ = (turn (e i) (e j) v θ) ∘ e := by
  funext k
  simp only [turn, Function.comp_apply, Function.update_apply,
    e.injective.eq_iff]

end KacRelaxation
