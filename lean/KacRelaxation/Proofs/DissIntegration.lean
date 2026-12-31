-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem measurable_pair_turn (n : ℕ) :
    Measurable (fun p : Walk n × ℝ => turn 0 1 p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hj : i = (1 : Idx n)
  · subst i
    simp only [turn, Function.update_self]
    fun_prop
  · simp only [turn, Function.update_of_ne hj]
    by_cases hi : i = (0 : Idx n)
    · subst i
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst

theorem integrate_pair {n : ℕ} (F : Walk n → ℝ)
    (hrot : ∀ θ : ℝ, MeasurePreserving (fun v : Walk n => turn 0 1 v θ) (σ n) (σ n))
    (hangle : IsProbabilityMeasure angleLaw)
    (L : ℝ) (hl : 0 ≤ L) (R : Walk n → ℝ) (hm : Measurable R)
    (hnn : ∀ v, 0 ≤ R v) (hi : Integrable R (σ n))
    (hp : ∀ (v : Walk n) (θ : ℝ), diss (F v) (F (turn 0 1 v θ)) ≤
       ENNReal.ofReal (L * (R v + R (turn 0 1 v θ)))) :
    walkD F ≤ ENNReal.ofReal (L * ∫ v, R v ∂σ n) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := hangle
  let g : Walk n → ℝ≥0∞ := fun v => ENNReal.ofReal (L * R v)
  have hg : Measurable g := by
    unfold g
    fun_prop
  have hmass : (∫⁻ v, g v ∂σ n) =
      ENNReal.ofReal (L * ∫ v, R v ∂σ n) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul L)
      (ae_of_all _ fun v => mul_nonneg hl (hnn v))).symm
  have hmajor (v : Walk n) (θ : ℝ) :
      diss (F v) (F (turn 0 1 v θ)) ≤ g v + g (turn 0 1 v θ) := by
    simpa only [g, mul_add, ENNReal.ofReal_add (mul_nonneg hl (hnn v))
      (mul_nonneg hl (hnn (turn 0 1 v θ)))] using hp v θ
  have hbound :
      (∫⁻ v, ∫⁻ θ, diss (F v) (F (turn 0 1 v θ)) ∂angleLaw ∂σ n) ≤
      (∫⁻ v, ∫⁻ θ, g v + g (turn 0 1 v θ) ∂angleLaw ∂σ n) := by
    exact lintegral_mono fun v => lintegral_mono fun θ => hmajor v θ
  have hjoint : Measurable
      (fun p : Walk n × ℝ => g p.1 + g (turn 0 1 p.1 p.2)) :=
    (hg.comp measurable_fst).add (hg.comp (measurable_pair_turn n))
  have hswap :
      (∫⁻ v, ∫⁻ θ, g v + g (turn 0 1 v θ) ∂angleLaw ∂σ n) =
      (∫⁻ θ, ∫⁻ v, g v + g (turn 0 1 v θ) ∂σ n ∂angleLaw) := by
    apply lintegral_lintegral_swap
    first
    | exact hjoint.aemeasurable
    | exact hjoint
  have hpair (θ : ℝ) :
      (∫⁻ v, g v + g (turn 0 1 v θ) ∂σ n) =
      (∫⁻ v, g v ∂σ n) + (∫⁻ v, g v ∂σ n) := by
    have hmap := lintegral_map (μ := σ n) hg (hrot θ).measurable
    rw [(hrot θ).map_eq] at hmap
    rw [lintegral_add_left hg]
    exact congrArg (fun x => (∫⁻ v, g v ∂σ n) + x) hmap.symm
  calc
    walkD F ≤
        (∫⁻ v, ∫⁻ θ, g v + g (turn 0 1 v θ) ∂angleLaw ∂σ n) / 2 := by
      unfold walkD
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hbound bot_le
    _ = ENNReal.ofReal (L * ∫ v, R v ∂σ n) := by
      rw [hswap]
      simp only [hpair, lintegral_const, measure_univ, mul_one, hmass]
      rw [← mul_two, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]

end KacRelaxation
