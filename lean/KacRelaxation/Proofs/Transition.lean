-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem transition_young (u s : ℝ) (hu : 0 ≤ u) :
    u * s ≤ u * log u - u + Real.exp s := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simpa using (Real.exp_pos s).le
  · have he := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (s - log u)) h.le
    rw [Real.exp_sub, Real.exp_log h, mul_comm u (Real.exp s / u),
      div_mul_cancel₀ _ h.ne'] at he
    linear_combination he

private theorem transition_exp_bound (S S₀ : ℝ) (h₀ : 5 ≤ S₀) (hs : S ≤ S₀) :
    Real.exp (S / 2) ^ 2 * S - Real.exp (S / 2) ^ 2 + 1 ≤
      4 * Real.exp S₀ * (Real.exp (S / 2) - 1) ^ 2 := by
  have hx : Real.exp (S / 2) ≤ Real.exp S₀ :=
    Real.exp_le_exp.mpr (by linarith)
  have hone : 1 ≤ Real.exp S₀ := by
    linarith [Real.add_one_le_exp S₀]
  have hc : 2 * Real.exp (S / 2) + 1 ≤ 4 * Real.exp S₀ := by
    linarith
  calc
    _ ≤ (2 * Real.exp (S / 2) + 1) * (Real.exp (S / 2) - 1) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (S / 2))
        (sq_nonneg (Real.exp (S / 2)))
      linear_combination 2 * h
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem transition_cost (g₁ g₂ u₁ u₂ : ℝ) (h₁ : 0 < g₁) (h₂ : 0 < g₂)
    (hu : 0 ≤ u₁) (hv : 0 ≤ u₂) :
    let S := log (g₁ / g₂)
    let T := -(g₁*u₁ - g₂*u₂) * S
    let E := g₁ * (u₁ * log u₁ - u₁ + 1) + g₂ * (u₂ * log u₂ - u₂ + 1)
    T ≤ E ∧ (∀ S₀ : ℝ, 5 ≤ S₀ → S ≤ S₀ →
      T ≤ -(Real.exp (-S₀) / 2) * (g₁*S - g₁ + g₂) + 2*E) ∧
    T ≤ -(g₁*u₁)*S + 2*g₂*(u₂*log u₂-u₂+1) + 2*Real.exp (-S/2)*g₁ := by
  intro S T E
  have hratio : Real.exp S = g₁ / g₂ :=
    Real.exp_log (div_pos h₁ h₂)
  have hforward : g₂ * Real.exp S = g₁ := by
    rw [hratio, mul_comm, div_mul_cancel₀ _ h₂.ne']
  have hback : g₁ * Real.exp (-S) = g₂ := by
    rw [← hforward, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have hhalf : g₁ * Real.exp (-(S / 2)) = g₂ * Real.exp (S / 2) := by
    rw [← hforward, mul_assoc, ← Real.exp_add,
      show S + -(S / 2) = S / 2 by ring]
  have hsq : g₂ * Real.exp (S / 2) ^ 2 = g₁ := by
    rw [pow_two, ← Real.exp_add, show S / 2 + S / 2 = S by ring,
      hforward]
  have ha := mul_le_mul_of_nonneg_left
    (transition_young u₁ (-(S / 2)) hu) h₁.le
  have hb := mul_le_mul_of_nonneg_left
    (transition_young u₂ (S / 2) hv) h₂.le
  refine ⟨?_, ?_, ?_⟩
  · have ha' := mul_le_mul_of_nonneg_left
      (transition_young u₁ (-S) hu) h₁.le
    have hb' := mul_le_mul_of_nonneg_left
      (transition_young u₂ S hv) h₂.le
    dsimp only [T, E]
    linear_combination ha' + hb' + hforward + hback
  · intro S₀ h₀ hs
    have hmid : T ≤ 2 * E - 2 * (g₂ * (Real.exp (S / 2) - 1) ^ 2) := by
      dsimp only [T, E]
      linear_combination 2 * ha + 2 * hb + 2 * hhalf + 2 * hsq
    have hcost : g₁ * S - g₁ + g₂ ≤
        4 * Real.exp S₀ * (g₂ * (Real.exp (S / 2) - 1) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left
        (transition_exp_bound S S₀ h₀ hs) h₂.le
      rw [← hsq]
      linear_combination h
    have hweighted : Real.exp (-S₀) * (g₁ * S - g₁ + g₂) ≤
        4 * (g₂ * (Real.exp (S / 2) - 1) ^ 2) := by
      rw [Real.exp_neg, mul_comm (Real.exp S₀)⁻¹,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos S₀)]
      linear_combination hcost
    linear_combination hmid + hweighted / 2
  · have hnn : 0 ≤ 2 * g₂ := by positivity
    dsimp only [T]
    rw [neg_div]
    linear_combination 2 * hb - 2 * hhalf + hnn

end KacRelaxation
