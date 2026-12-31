-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

theorem marginal_of_ratio {p : Temp} {s g : ℕ → ℝ → ℝ} (h : p.Coarea s g)
    (hs : LocalNormal s)
    (hconv : ∀ x : ℝ, Tendsto (fun n => ratio s n x) atTop (𝓝 1))
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ ratio s n x ∧ ratio s n x ≤ 2) :
    p.Converges := by
  intro φ hφ hφi
  let F : ℕ → ℝ → ℝ := fun n x => φ x * ratio s n x
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) p.mix := by
    apply Eventually.of_forall
    intro n
    have harg : Measurable (fun x : ℝ => Count (n+1) - x^2) := by
      fun_prop
    have hr : Measurable (ratio s n) := by
      unfold ratio
      exact ((hs.1 n).comp harg).div_const (s (n+1) (Count (n+1)))
    exact (hφ.measurable.mul hr).aestronglyMeasurable
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂p.mix, ‖F n x‖ ≤ 2 * ‖φ x‖ := by
    filter_upwards [hbound] with n hn
    apply Eventually.of_forall
    intro x
    change ‖φ x * ratio s n x‖ ≤ 2 * ‖φ x‖
    rw [norm_mul, Real.norm_eq_abs (ratio s n x), abs_of_nonneg (hn x).1,
      mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hn x).2 (norm_nonneg _)
  have hpoint : ∀ᵐ x ∂p.mix, Tendsto (fun n => F n x) atTop (𝓝 (φ x)) := by
    apply Eventually.of_forall
    intro x
    have hc : Tendsto (fun _ : ℕ => φ x) atTop (𝓝 (φ x)) := tendsto_const_nhds
    simpa only [F, mul_one] using hc.mul (hconv x)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂p.mix) atTop
      (𝓝 (∫ x, φ x ∂p.mix)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * ‖φ x‖) hmeas hdom (hφi.norm.const_mul 2) hpoint
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hlim.congr' ?_
  exact Eventually.of_forall fun n => (h.2 n φ hφ).symm

end Temp

end KacRelaxation
