-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.Pair

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem circle_turn_measurable :
    Measurable (fun z : Walk 0 × ℝ => turn 0 1 z.1 z.2) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk1 : k = 1
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  · by_cases hk0 : k = 0
    · subst k
      simp only [turn, Function.update_of_ne hk1, Function.update_self]
      fun_prop
    · simp only [turn, Function.update_of_ne hk1, Function.update_of_ne hk0]
      exact (measurable_pi_apply k).comp measurable_fst

private theorem circle_measurable_slice
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → β → γ)
    (hf : Measurable (fun z : α × β => f z.1 z.2)) (x : α) :
    Measurable (f x) := by
  have hm : Measurable (fun y : β => (x, y)) :=
    measurable_const.prodMk measurable_id
  exact hf.comp hm

private theorem circle_turn_angle_measurable (x : Walk 0) :
    Measurable (turn 0 1 x) := by
  exact circle_measurable_slice (turn (n := 0) 0 1) circle_turn_measurable x

private theorem circle_shell :
    ∀ᵐ x ∂σ 0, energy x = 2 := by
  have hc : Count 0 = 2 := by norm_num [Count]
  filter_upwards [walk_shell 0] with x hx
  exact hx.trans hc

set_option maxHeartbeats 800000 in
private theorem circle_turn_apply
    (orbit : ∀ x y : Walk 0, energy x = 2 → energy y = 2 →
      angleLaw.map (turn 0 1 x) = angleLaw.map (turn 0 1 y))
    (x : Walk 0) (hx : energy x = 2)
    (A : Set (Walk 0)) (hA : MeasurableSet A) :
    angleLaw (turn 0 1 x ⁻¹' A) = σ 0 A := by
  letI : IsProbabilityMeasure (σ 0) := walk_probability 0
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  let B : Set (Walk 0 × ℝ) := (fun z => turn 0 1 z.1 z.2) ⁻¹' A
  have hB : MeasurableSet B := circle_turn_measurable hA
  calc
    angleLaw (turn 0 1 x ⁻¹' A) =
        ∫⁻ _y : Walk 0, angleLaw (turn 0 1 x ⁻¹' A) ∂σ 0 := by
      simp [lintegral_const]
    _ = ((σ 0).prod angleLaw) B := by
      rw [Measure.prod_apply hB]
      apply lintegral_congr_ae
      filter_upwards [circle_shell] with y hy
      change angleLaw (turn 0 1 x ⁻¹' A) = angleLaw (turn 0 1 y ⁻¹' A)
      rw [← Measure.map_apply (circle_turn_angle_measurable x) hA,
          ← Measure.map_apply (circle_turn_angle_measurable y) hA,
          orbit x y hx hy]
    _ = ∫⁻ _θ : ℝ, σ 0 A ∂angleLaw := by
      rw [Measure.prod_apply_symm hB]
      apply lintegral_congr_ae
      filter_upwards with θ
      change σ 0 ((fun y : Walk 0 => turn 0 1 y θ) ⁻¹' A) = σ 0 A
      have hp := turn_preserves (n := 0) 0 1 (by decide) θ
      rw [← Measure.map_apply hp.measurable hA, hp.map_eq]
    _ = σ 0 A := by
      simp [lintegral_const]

theorem walk_pair_law
    (orbit : ∀ x y : Walk 0, energy x = 2 → energy y = 2 →
      angleLaw.map (turn 0 1 x) = angleLaw.map (turn 0 1 y)) :
    ((σ 0).prod angleLaw).map (fun z => (z.1, turn 0 1 z.1 z.2)) =
      (σ 0).prod (σ 0) := by
  letI : IsProbabilityMeasure (σ 0) := walk_probability 0
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hm : Measurable (fun z : Walk 0 × ℝ => (z.1, turn 0 1 z.1 z.2)) :=
    measurable_fst.prodMk circle_turn_measurable
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.prod_apply hS]
  apply lintegral_congr_ae
  filter_upwards [circle_shell] with x hx
  have hsx : Measurable (fun y : Walk 0 => (x, y)) := by fun_prop
  exact circle_turn_apply orbit x hx (Prod.mk x ⁻¹' S) (hsx hS)

end KacRelaxation
