-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Jump
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem measurable_turn_joint {n : ℕ} (i j : Idx n) :
    Measurable (fun p : Walk n × ℝ => turn i j p.1 p.2) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    apply Continuous.measurable
    fun_prop
  by_cases hki : k = i
  · subst k
    simp only [turn, Function.update_of_ne hkj, Function.update_self]
    apply Continuous.measurable
    fun_prop
  simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact (measurable_pi_apply k).comp measurable_fst

private theorem integrable_test {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Test f) :
    Integrable f μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    hf.1.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖f x‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
  exact (hf.2 x).2

private theorem integral_test_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Test f) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  constructor
  · exact integral_nonneg (fun x => (hf.2 x).1)
  · calc
      (∫ x, f x ∂μ) ≤ ∫ _x : α, (1 : ℝ) ∂μ :=
        integral_mono (integrable_test (μ := μ) hf) (integrable_const _)
          (fun x => (hf.2 x).2)
      _ = 1 := by simp [integral_const]

private theorem average_test {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (hf : Test (Function.uncurry f)) :
    Test (fun x => ∫ y, f x y ∂ν) := by
  constructor
  · have hm : StronglyMeasurable (Function.uncurry f) :=
      hf.1.stronglyMeasurable
    first
    | exact (hm.integral_prod_right (ν := ν)).measurable
    | exact (hm.integral_prod_right' (ν := ν)).measurable
  · intro x
    have hxy : Measurable (fun y : β => (x, y)) := by fun_prop
    have hfx : Measurable (f x) := hf.1.comp hxy
    exact integral_test_bounds ν (f := f x)
      ⟨hfx, fun y => hf.2 (x, y)⟩

private theorem integral_average_test {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (hf : Test (Function.uncurry f))
    (c : ℝ) (hc : ∀ y, (∫ x, f x y ∂μ) = c) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = c := by
  have hint : Integrable (Function.uncurry f) (μ.prod ν) :=
    integrable_test hf
  calc
    (∫ x, ∫ y, f x y ∂ν ∂μ) =
        ∫ y, ∫ x, f x y ∂μ ∂ν :=
      integral_integral_swap hint
    _ = ∫ _y : β, c ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hc)
    _ = c := by simp [integral_const]

private theorem integral_test_preserved {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} (hT : MeasurePreserving T μ μ)
    {φ : α → ℝ} (hp : Test φ) :
    (∫ x, φ (T x) ∂μ) = ∫ x, φ x ∂μ := by
  have hmap : (∫ x, φ x ∂μ.map T) = ∫ x, φ (T x) ∂μ :=
    integral_map hT.measurable.aemeasurable hp.1.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  exact hmap.symm

theorem rot_test {n : ℕ} (i j : Idx n) (hi : i < j)
    {φ : Walk n → ℝ} (hp : Test φ) :
    Test (fun v => ∫ θ, φ (turn i j v θ) ∂angleLaw) ∧
    (∫ v, ∫ θ, φ (turn i j v θ) ∂angleLaw ∂σ n) =
      (∫ v, φ v ∂σ n) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  let f : Walk n → ℝ → ℝ := fun v θ => φ (turn i j v θ)
  have hf : Test (Function.uncurry f) := by
    constructor
    · exact hp.1.comp (measurable_turn_joint i j)
    · intro p
      exact hp.2 (turn i j p.1 p.2)
  have hc (θ : ℝ) :
      (∫ v, f v θ ∂σ n) = ∫ v, φ v ∂σ n :=
    integral_test_preserved (turn_preserves i j hi.ne θ) hp
  exact ⟨average_test angleLaw f hf,
    integral_average_test (σ n) angleLaw f hf (∫ v, φ v ∂σ n) hc⟩

end KacRelaxation
