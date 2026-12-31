-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem eta_tangent {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    s*x + 1 ≤ eta x + exp s := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · subst x
    simp only [eta, mul_zero, zero_mul, sub_zero, zero_add]
    linarith [Real.exp_pos s]
  · have ht := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (s - log x)) hx
    rw [Real.exp_sub, Real.exp_log hxpos, div_mul_cancel₀ _ hxpos.ne'] at ht
    unfold eta
    linarith only [ht]

theorem eta_sup {x y : ℝ} (hx : 0 ≤ x)
    (h : ∀ q : ℚ, (q:ℝ)*x + 1 ≤ y + exp q) : eta x ≤ y := by
  have hclosed : IsClosed {s : ℝ | s * x + 1 ≤ y + exp s} := by
    apply isClosed_le <;> fun_prop
  have hrange : Set.range (fun q : ℚ => (q : ℝ)) ⊆
      {s : ℝ | s * x + 1 ≤ y + exp s} := by
    rintro _ ⟨q, rfl⟩
    exact h q
  have hall (s : ℝ) : s * x + 1 ≤ y + exp s := by
    have hmem : s ∈ closure (Set.range (fun q : ℚ => (q : ℝ))) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show s < s + ε by linarith)
      refine ⟨(q : ℝ), ⟨q, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact closure_minimal hrange hclosed hmem
  rcases hx.eq_or_lt with hx0 | hxpos
  · subst x
    simp only [eta, zero_mul, sub_zero, zero_add]
    by_contra! hy
    have hp : 0 < (1 - y) / 2 := by linarith
    have hs := hall (log ((1 - y) / 2))
    rw [mul_zero, zero_add, Real.exp_log hp] at hs
    linarith
  · have hs := hall (log x)
    rw [Real.exp_log hxpos] at hs
    unfold eta
    linarith only [hs]

end Tightening

end KacRelaxation
