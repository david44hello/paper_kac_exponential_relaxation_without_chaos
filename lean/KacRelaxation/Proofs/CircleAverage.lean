-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere
variable {n : ℕ}

lemma measurable_turn_prod (i j : Idx n) :
    Measurable (fun p : Walk n × ℝ => turn i j p.1 p.2) := by
  have hc : Measurable (fun p : Walk n × ℝ => cos p.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun p : Walk n × ℝ => sin p.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  have hv (k : Idx n) : Measurable (fun p : Walk n × ℝ => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    exact (hs.mul (hv i)).add (hc.mul (hv j))
  · by_cases hki : k = i
    · subst k
      simp only [turn, Function.update_of_ne hkj, Function.update_self]
      exact (hc.mul (hv i)).sub (hs.mul (hv j))
    · simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
      exact hv k

private lemma circle_turn_integral (e : Edge n) {g : Walk n → ℝ}
    (hg : Measurable g) (θ : ℝ) :
    (∫ x, g (turn e.1 e.2.val x θ) ∂σ n) = ∫ x, g x ∂σ n := by
  have hne : e.1 ≠ e.2.val := ne_of_lt (Finset.mem_Ioi.mp e.2.property)
  have hp := turn_preserves e.1 e.2.val hne θ
  rw [← integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable,
    hp.map_eq]

theorem circle_joint (e : Edge n) {f : Walk n → ℝ} (hm : Measurable f)
    (hi : Integrable f (σ n)) :
    Integrable (fun p : Walk n × ℝ => f (turn e.1 e.2.val p.1 p.2)) ((σ n).prod angleLaw) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hne : e.1 ≠ e.2.val := ne_of_lt (Finset.mem_Ioi.mp e.2.property)
  have hj : Measurable (fun p : Walk n × ℝ =>
      f (turn e.1 e.2.val p.1 p.2)) :=
    hm.comp (measurable_turn_prod e.1 e.2.val)
  have hprod : Integrable (fun p : Walk n × ℝ =>
      f (turn e.1 e.2.val p.1 p.2)) ((σ n).prod angleLaw) := by
    refine (integrable_prod_iff' hj.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun θ => ?_
      have hp := turn_preserves e.1 e.2.val hne θ
      exact (integrable_map_measure hm.aestronglyMeasurable
        hp.measurable.aemeasurable).mp (by rw [hp.map_eq]; exact hi)
    · change Integrable (fun θ : ℝ =>
        ∫ x, ‖f (turn e.1 e.2.val x θ)‖ ∂σ n) angleLaw
      simp_rw [circle_turn_integral e hm.norm]
      exact integrable_const _
  exact hprod

theorem circle_integral (e : Edge n) {f : Walk n → ℝ} (hm : Measurable f) (hi : Integrable f (σ n)) :
    Integrable (circle e f) (σ n) ∧
    (∫ x, circle e f x ∂σ n) = ∫ x, f x ∂σ n := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hprod := circle_joint e hm hi
  constructor
  · unfold circle
    first
    | exact hprod.integral_prod_left
    | exact hprod.integral_prod_right
  · unfold circle
    rw [integral_integral_swap (f := fun (x : Walk n) (θ : ℝ) =>
      f (turn e.1 e.2.val x θ)) hprod]
    simp_rw [circle_turn_integral e hm]
    simp [integral_const]

theorem circle_radius (e : Edge n) (x : Walk n) (θ : ℝ) :
    radiusSq e (turn e.1 e.2.val x θ) = radiusSq e x := by
  have hne : e.1 ≠ e.2.val := ne_of_lt (Finset.mem_Ioi.mp e.2.property)
  simp only [radiusSq, turn, Function.update_of_ne hne, Function.update_self]
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (x e.1 ^ 2 + x e.2.val ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

end Sphere

end KacRelaxation
