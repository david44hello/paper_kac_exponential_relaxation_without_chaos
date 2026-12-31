-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem measurable_turn_joint {n : ℕ} (i j : Idx n) :
    Measurable (fun p : Walk n × ℝ => turn i j p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro k
  by_cases hj : k = j
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  · by_cases hi : k = i
    · subst k
      simp only [turn, Function.update_of_ne hj, Function.update_self]
      fun_prop
    · simp only [turn, Function.update_of_ne hj, Function.update_of_ne hi]
      fun_prop

theorem reversed_drop {n : ℕ} (g : Walk n → Walk n → ℝ)
    (hm : Measurable (Function.uncurry g))
    (hb : ∃ B : ℝ, ∀ v w, |g v w| ≤ B)
    (hrev : (∫ v, ∫ θ, g (turn 0 1 v θ) v ∂angleLaw ∂σ n) =
      (∫ v, ∫ θ, g v (turn 0 1 v θ) ∂angleLaw ∂σ n))
    {a : ℝ} {z : Walk n → Walk n → ℝ} (hz : Measurable (Function.uncurry z))
    (he : ∀ᵐ p ∂(σ n).prod angleLaw,
      0 ≤ z p.1 (turn 0 1 p.1 p.2) ∧
      z p.1 (turn 0 1 p.1 p.2) =
        a * (g p.1 (turn 0 1 p.1 p.2) + g (turn 0 1 p.1 p.2) p.1)) :
    let b := a * (∫ v, ∫ θ, g v (turn 0 1 v θ) ∂angleLaw ∂σ n)
    0 ≤ b ∧
      (∫⁻ v, ∫⁻ θ, ENNReal.ofReal (z v (turn 0 1 v θ)) ∂angleLaw ∂σ n) / 2 =
        ENNReal.ofReal b := by
  intro b
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  let F : Walk n × ℝ → ℝ := fun p => g p.1 (turn 0 1 p.1 p.2)
  let G : Walk n × ℝ → ℝ := fun p => g (turn 0 1 p.1 p.2) p.1
  let Z : Walk n × ℝ → ℝ := fun p => z p.1 (turn 0 1 p.1 p.2)
  have ht := measurable_turn_joint (n := n) 0 1
  have hFm : Measurable F := hm.comp (measurable_fst.prodMk ht)
  have hGm : Measurable G := hm.comp (ht.prodMk measurable_fst)
  have hZm : Measurable Z := hz.comp (measurable_fst.prodMk ht)
  obtain ⟨B, hB⟩ := hb
  have hFi : Integrable F ((σ n).prod angleLaw) := by
    refine (integrable_const (μ := (σ n).prod angleLaw) B).mono'
      hFm.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hB p.1 (turn 0 1 p.1 p.2)
  have hGi : Integrable G ((σ n).prod angleLaw) := by
    refine (integrable_const (μ := (σ n).prod angleLaw) B).mono'
      hGm.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hB (turn 0 1 p.1 p.2) p.1
  have hZ0 : ∀ᵐ p ∂(σ n).prod angleLaw, 0 ≤ Z p :=
    he.mono fun _ hp => hp.1
  have hZe : Z =ᵐ[(σ n).prod angleLaw] (fun p => a * (F p + G p)) :=
    he.mono fun _ hp => hp.2
  have hZi : Integrable Z ((σ n).prod angleLaw) :=
    ((hFi.add hGi).const_mul a).congr hZe.symm
  have hGF : (∫ p, G p ∂(σ n).prod angleLaw) =
      ∫ p, F p ∂(σ n).prod angleLaw := by
    rw [integral_prod G hGi, integral_prod F hFi]
    exact hrev
  have hint : (∫ p, Z p ∂(σ n).prod angleLaw) = 2 * b := by
    rw [integral_congr_ae hZe, integral_const_mul, integral_add hFi hGi,
      hGF, ← two_mul, integral_prod F hFi]
    exact mul_left_comm _ _ _
  have hb0 : 0 ≤ b := by
    have hn := integral_nonneg_of_ae hZ0
    rw [hint] at hn
    linarith
  have hlin :
      (∫⁻ v, ∫⁻ θ, ENNReal.ofReal (z v (turn 0 1 v θ)) ∂angleLaw ∂σ n) =
        ENNReal.ofReal (2 * b) := by
    rw [← hint, ofReal_integral_eq_lintegral_ofReal hZi hZ0]
    exact (lintegral_prod (fun p => ENNReal.ofReal (Z p))
      hZm.ennreal_ofReal.aemeasurable).symm
  refine ⟨hb0, ?_⟩
  rw [hlin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * b / 2 = b by ring]

end KacRelaxation
