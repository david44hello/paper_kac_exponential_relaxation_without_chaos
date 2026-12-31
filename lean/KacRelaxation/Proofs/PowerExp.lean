-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static
public import KacRelaxation.Steps

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem absorb_coefficient {γ δ c C : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : ℝ, 0 ≤ K →
    exp (-B*(1+K)) ≤ c / (costFactor γ C K * (1+K)^δ) ∧
    (γ = 0 → B⁻¹ ≤ c / costFactor γ C K) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let B : ℝ := max (C + δ + |log c|) (C / c)
  have hsum : C + δ + |log c| ≤ B := le_max_left _ _
  have hBc : C / c ≤ B := le_max_right _ _
  have hB : 0 < B := lt_of_lt_of_le (div_pos hC0 hc) hBc
  refine ⟨B, hB, ?_⟩
  intro K hK
  have h1 : 0 < 1 + K := by linarith
  have hcost : 0 < costFactor γ C K ∧
      costFactor γ C K ≤ exp (C*(1+K)) := by
    unfold costFactor
    split
    · refine ⟨hC0, ?_⟩
      linarith only [Real.add_one_le_exp (C*(1+K)), mul_nonneg hC0.le hK]
    · exact ⟨Real.exp_pos _, le_rfl⟩
  have hp : 0 < (1+K)^δ := Real.rpow_pos_of_pos h1 δ
  constructor
  · apply (le_div_iff₀ (mul_pos hcost.1 hp)).2
    calc
      exp (-B*(1+K)) * (costFactor γ C K * (1+K)^δ)
          ≤ exp (-B*(1+K)) * (exp (C*(1+K)) * (1+K)^δ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcost.2 hp.le) (Real.exp_pos _).le
      _ = exp (-B*(1+K) + (C*(1+K) + log (1+K)*δ)) := by
        rw [Real.rpow_def_of_pos h1, Real.exp_add, Real.exp_add]
      _ ≤ exp (log c) := by
        apply Real.exp_le_exp.mpr
        have hlog : log (1+K) ≤ K := by
          linarith only [Real.log_le_sub_one_of_pos h1]
        linarith only [mul_le_mul_of_nonneg_right hsum h1.le,
          mul_le_mul_of_nonneg_right hlog hδ.le,
          mul_nonneg (abs_nonneg (log c)) hK, neg_le_abs (log c), hδ]
      _ = c := Real.exp_log hc
  · intro hγ
    rw [costFactor, if_pos hγ, ← one_div]
    apply (div_le_div_iff₀ hB hC0).2
    linarith only [(div_le_iff₀ hc).mp hBc]

end KacRelaxation
