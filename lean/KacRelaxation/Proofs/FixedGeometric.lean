-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem fixed_geometric {κ s : ℝ} (hk : 0 < κ) (hs : (1+κ)*s = 1+κ/2) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ i : ℕ, ∀ p z D : ℝ, 0 ≤ p → 0 ≤ z → 0 ≤ D →
      p * exp (s * (T + i)) ≤ 1 → p * exp (s * (T + i)) ≤ 4 * z →
      exp (T + i + 1) * (T + i + 1) * (D * p ^ (1+κ)) ≤ C * D * z * r ^ i := by
  refine ⟨4 * exp 1 * (1 + 4 / κ), exp (-(κ / 4)), by positivity, exp_pos _,
    exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro T hT i p z D hp hz hD h1 h4
  let u := T + (i:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hpow : p ^ (1+κ) * exp ((1+κ/2)*u) ≤ 4*z := by
    have hpow : (p * exp (s*u)) ^ (1+κ) ≤ p * exp (s*u) := by
      have hx := mul_nonneg hp (exp_pos (s*u)).le
      rw [rpow_add_of_nonneg hx zero_le_one hk.le, rpow_one]
      exact mul_le_of_le_one_right hx (rpow_le_one hx h1 hk.le)
    rw [Real.mul_rpow hp (exp_pos _).le, ← Real.exp_mul,
      show s*u*(1+κ) = (1+κ/2)*u by rw [← hs]; ring] at hpow
    exact hpow.trans h4
  have hlin : u + 1 ≤ (1+4/κ) * exp (κ/4*u) := by
    have h1 := add_one_le_exp (κ/4*u)
    have h2 : 0 ≤ κ/4*u := by positivity
    have h3 : u ≤ 4/κ * exp (κ/4*u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    linarith
  have he : exp (u+1) * exp (κ/4*u) =
      exp 1 * exp (-(κ/4)*u) * exp ((1+κ/2)*u) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  have hr : exp (-(κ/4)*u) ≤ exp (-(κ/4))^i := by
    rw [← exp_nat_mul, exp_le_exp]
    unfold u
    nlinarith
  calc
    _ ≤ exp (u+1) * ((1+4/κ) * exp (κ/4*u)) * (D * p ^ (1+κ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (exp_pos _).le) (by positivity)
    _ = exp 1 * (1+4/κ) * D *
        (exp (-(κ/4)*u) * (p ^ (1+κ) * exp ((1+κ/2)*u))) := by
      rw [show exp (u+1) * ((1+4/κ) * exp (κ/4*u)) =
        (1+4/κ) * (exp (u+1) * exp (κ/4*u)) by ring, he]
      ring
    _ ≤ exp 1 * (1+4/κ) * D * (exp (-(κ/4))^i * (4*z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hr hpow (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

end KacRelaxation
