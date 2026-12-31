-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma drift_turn_measurable {n : ℕ} (i j : Idx n) :
    Measurable (fun p : Walk n × ℝ => turn i j p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro l
  by_cases hlj : l = j
  · subst l
    simp only [turn, Function.update_self]
    fun_prop
  · simp only [turn, Function.update_of_ne hlj]
    by_cases hli : l = i
    · subst l
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne hli]
      fun_prop

private lemma drift_generator_measurable {n : ℕ} {φ : Walk n → ℝ}
    (hp : Measurable φ) : Measurable (walkGenerator φ) := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  unfold walkGenerator
  apply Measurable.mul measurable_const
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  have hm : Measurable (fun p : Walk n × ℝ =>
      φ (turn i j p.1 p.2) - φ p.1) :=
    (hp.comp (drift_turn_measurable i j)).sub (hp.comp measurable_fst)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma drift_generator_bounded {n : ℕ} {φ : Walk n → ℝ}
    (hb : ∃ A : ℝ, ∀ v : Walk n, |φ v| ≤ A) :
    ∃ C : ℝ, ∀ v : Walk n, |walkGenerator φ v| ≤ C := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  obtain ⟨A, hA⟩ := hb
  let D : ℝ := (A + A) * angleLaw.real univ
  have hnorm (v : Walk n) : ‖φ v‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact hA v
  have hpair (i j : Idx n) (v : Walk n) :
      ‖∫ θ, φ (turn i j v θ) - φ v ∂angleLaw‖ ≤ D := by
    have hθ : ∀ᵐ θ ∂angleLaw, ‖φ (turn i j v θ) - φ v‖ ≤ A + A :=
      ae_of_all _ fun θ =>
        (norm_sub_le _ _).trans (add_le_add (hnorm _) (hnorm _))
    simpa only [D, mul_comm] using
      (norm_integral_le_of_norm_le_const
        (μ := angleLaw) (f := fun θ => φ (turn i j v θ) - φ v) hθ)
  refine ⟨‖2 / (Count n - 1)‖ *
    (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, D), ?_⟩
  intro v
  rw [← Real.norm_eq_abs, walkGenerator, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  exact hpair i j v

private lemma drift_mul_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F φ : Ω → ℝ} (hf : Density μ F)
    (hp : Measurable φ) (hb : ∃ A : ℝ, ∀ v, |φ v| ≤ A) :
    Integrable (fun v => φ v * F v) μ := by
  obtain ⟨A, hA⟩ := hb
  refine ((density_integrable hf).const_mul A).mono
    (hp.mul hf.meas).aestronglyMeasurable ?_
  exact ae_of_all _ fun v => by
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hA v).trans (le_abs_self A)) (abs_nonneg _)

theorem drift_integral {k : ℝ} {n : ℕ} {c B : ℝ}
    {F : Walk n → ℝ} (hf : Density (σ n) F)
    (hp : Measurable (wtest (n := n) k)) (hb : ∃ A : ℝ, ∀ v : Walk n, |wtest k v| ≤ A)
    (hdrift : ∀ᵐ v ∂σ n, walkGenerator (wtest k) v ≤ B - c * wtest k v) :
    (∫ v, walkGenerator (wtest k) v * F v ∂σ n) ≤
      B - c * (∫ v, wtest k v * F v ∂σ n) := by
  have hF := density_integrable hf
  have ht := drift_mul_integrable hf hp hb
  have hg := drift_mul_integrable hf
    (drift_generator_measurable hp) (drift_generator_bounded hb)
  have hr : Integrable (fun v => B * F v - c * (wtest k v * F v)) (σ n) :=
    (hF.const_mul B).sub (ht.const_mul c)
  calc
    (∫ v, walkGenerator (wtest k) v * F v ∂σ n) ≤
        ∫ v, B * F v - c * (wtest k v * F v) ∂σ n := by
      apply integral_mono_ae hg hr
      filter_upwards [hdrift, hf.nonneg] with v hv hvF
      have hmul := mul_le_mul_of_nonneg_right hv hvF
      rw [sub_mul, mul_assoc] at hmul
      exact hmul
    _ = B - c * (∫ v, wtest k v * F v ∂σ n) := by
      rw [integral_sub (hF.const_mul B) (ht.const_mul c),
        integral_const_mul, integral_const_mul, hf.mass, mul_one]

end KacRelaxation
