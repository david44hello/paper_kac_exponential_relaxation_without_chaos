-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.Bounded

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem square_eq_centered {f : Ω → ℝ} (hf : Part μ f) :
    square μ f = (∫ x, (f x - mass μ f)^2 ∂μ) + (mass μ f - 1)^2 := by
  let m := mass μ f
  have hi (c : ℝ) : Integrable (fun x => (f x - c)^2) μ :=
    hf.comp (g := fun y => (y - c)^2) (by fun_prop)
  have hc : (∫ _ : Ω, (1 - m^2) ∂μ) = 1 - m^2 := by
    simp [integral_const]
  change (∫ x, (f x - 1)^2 ∂μ) =
    (∫ x, (f x - m)^2 ∂μ) + (m - 1)^2
  rw [add_comm, ← sub_eq_iff_eq_add, ← integral_sub (hi 1) (hi m)]
  calc
    _ = ∫ x, 2 * (m - 1) * f x + (1 - m^2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = (m - 1)^2 := by
      rw [integral_add (hf.integrable.const_mul (2 * (m - 1)))
        (integrable_const (1 - m^2)), integral_const_mul, hc]
      change 2 * (m - 1) * m + (1 - m^2) = (m - 1)^2
      ring

theorem spectral_gap_time {P : GasFlow} (hp : ∀ n, Evolution (πN n) (Symmetric (πN n)) (P n))
    (hs : Spectral P) (a : ℝ) :
    ∃ T : ℝ, ∀ t, T ≤ t → 0 ≤ t → ∀ n : ℕ, IsProbabilityMeasure (πN n) →
      Gap (πN n) (Symmetric (πN n)) (P n t) a := by
  obtain ⟨Δ, hΔ, hspec⟩ := hs
  refine ⟨(log 128 + a) / (2 * Δ), ?_⟩
  intro t ht ht₀
  have htime : log 128 + a ≤ t * (2 * Δ) :=
    (div_le_iff₀ (by positivity : 0 < 2 * Δ)).mp ht
  have hdecay : exp (-2 * Δ * t) ≤ (128 * exp a)⁻¹ := by
    calc
      _ ≤ exp (-(log 128 + a)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_mul, neg_le_neg_iff, mul_comm (2 * Δ)]
        exact htime
      _ = (128 * exp a)⁻¹ := by
        rw [Real.exp_neg, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 128)]
  intro n hμ
  letI : IsProbabilityMeasure (πN n) := hμ
  intro f hf hsym
  have hact := (hp n).act t ht₀
  rw [square_eq_centered (hact.maps f hf), hact.integral f hf,
    add_comm _ ((mass (πN n) f - 1)^2)]
  refine add_le_add le_rfl (le_trans (hspec n t ht₀ f hf hsym) ?_)
  refine mul_le_mul hdecay ?_ ?_ (by positivity)
  · rw [square_eq_centered hf]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact integral_nonneg fun x => sq_nonneg _

end Tightening

end KacRelaxation
