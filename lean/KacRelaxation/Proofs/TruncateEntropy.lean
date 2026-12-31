-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma entropy_log_step {x : ℝ} (hx : 0 ≤ x) :
    x * log (x + 1) ≤ x * log x + 1 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  · have hp : 0 < x + 1 := by linarith
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp h)) hx
    rw [Real.log_div hp.ne' h.ne', mul_sub, mul_sub, mul_one,
      mul_comm x ((x + 1) / x), div_mul_cancel₀ _ h.ne'] at hlog
    linarith

private lemma entropy_pointwise_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x + 1) :
    |y * log y| ≤ 2 + 2 * x + 2 * |x * log x| := by
  have hlo : 0 ≤ InformationTheory.klFun y := by
    apply InformationTheory.klFun_nonneg
    exact hy
  unfold InformationTheory.klFun at hlo
  have hmono : y * log y ≤ y * log (x + 1) := by
    rcases hy.eq_or_lt with h | h
    · subst y
      simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h hyx) hy
  have hlog : 0 ≤ log (x + 1) :=
    Real.log_nonneg (by linarith)
  have htop := mul_le_mul_of_nonneg_right hyx hlog
  rw [add_mul, one_mul] at htop
  have hstep := entropy_log_step hx
  have hlast := Real.log_le_sub_one_of_pos (show 0 < x + 1 by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [hlo, hx, hy, abs_nonneg (x * log x)]
  · linarith only [hmono, htop, hstep, hlast, hx,
      le_abs_self (x * log x), abs_nonneg (x * log x)]

theorem dominated_entropy {f : Ω → ℝ} (hf : Density μ f) (he : FiniteH μ f)
    {g : ℕ → Ω → ℝ} (hg : ∀ n, Density μ (g n))
    (hub : ∀ n, ∀ᵐ x ∂μ, g n x ≤ f x + 1)
    (hconv : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => H μ (g n)) atTop (𝓝 (H μ f)) := by
  let bound : Ω → ℝ := fun x => 2 + 2 * f x + 2 * |f x * log (f x)|
  have hconst : Integrable (fun _ : Ω => (2 : ℝ)) μ := integrable_const _
  have hfi : Integrable f μ := density_integrable hf
  have hei : Integrable (fun x => f x * log (f x)) μ := he
  have hb : Integrable bound μ :=
    (hconst.add (hfi.const_mul 2)).add (hei.abs.const_mul 2)
  unfold H
  refine tendsto_integral_of_dominated_convergence bound ?_ hb ?_ ?_
  · intro n
    exact (Real.continuous_mul_log.measurable.comp (hg n).meas).aestronglyMeasurable
  · intro n
    filter_upwards [hf.nonneg, (hg n).nonneg, hub n] with x hx hy hyx
    rw [Real.norm_eq_abs]
    exact entropy_pointwise_bound hx hy hyx
  · exact Eventually.of_forall fun x =>
      (Real.continuous_mul_log.tendsto (f x)).comp (hconv x)

end Tightening

end KacRelaxation
