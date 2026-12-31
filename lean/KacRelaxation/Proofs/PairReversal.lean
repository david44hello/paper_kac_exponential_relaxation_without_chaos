-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.AngleFlip
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem pair_turn_inverse {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (v : Walk n) (θ : ℝ) :
    turn j i (turn i j v θ) θ = v := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [turn, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    calc
      _ = (sin θ ^ 2 + cos θ ^ 2) * v i := by ring
      _ = v i := by rw [Real.sin_sq_add_cos_sq, one_mul]
  · by_cases hkj : k = j
    · subst k
      simp only [turn, Function.update_self, Function.update_of_ne hij,
        Function.update_of_ne hij.symm]
      calc
        _ = (sin θ ^ 2 + cos θ ^ 2) * v j := by ring
        _ = v j := by rw [Real.sin_sq_add_cos_sq, one_mul]
    · simp only [turn, Function.update_of_ne hki, Function.update_of_ne hkj]

private theorem pair_turn_measurable {n : ℕ} (i j : Idx n) :
    Measurable (fun p : Walk n × ℝ => turn i j p.1 p.2) := by
  have hc : Measurable (fun p : Walk n × ℝ => cos p.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun p : Walk n × ℝ => sin p.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  have hv (k : Idx n) : Measurable (fun p : Walk n × ℝ => p.1 k) := by
    have hk : Measurable (fun v : Walk n => v k) := measurable_pi_apply k
    exact hk.comp measurable_fst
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

private theorem pair_integral_swap {n : ℕ} (i j : Idx n)
    (g : Walk n → Walk n → ℝ)
    (hm : Measurable (Function.uncurry g))
    (hb : ∃ B : ℝ, ∀ v w, |g v w| ≤ B) :
    (∫ v, ∫ θ, g v (turn i j v θ) ∂angleLaw ∂σ n) =
    (∫ θ, ∫ v, g v (turn i j v θ) ∂σ n ∂angleLaw) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  obtain ⟨B, hB⟩ := hb
  have hm' : Measurable (fun p : Walk n × ℝ => g p.1 (turn i j p.1 p.2)) :=
    hm.comp (measurable_fst.prodMk (pair_turn_measurable i j))
  have hint : Integrable
      (Function.uncurry (fun (v : Walk n) (θ : ℝ) => g v (turn i j v θ)))
      ((σ n).prod angleLaw) := by
    refine (integrable_const (μ := (σ n).prod angleLaw) B).mono'
      hm'.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖g p.1 (turn i j p.1 p.2)‖ ≤ B
    rw [Real.norm_eq_abs]
    exact hB _ _
  exact integral_integral_swap hint

private theorem pair_reversal_fixed {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (g : Walk n → Walk n → ℝ)
    (hm : Measurable (Function.uncurry g)) (θ : ℝ) :
    (∫ v, g (turn i j v θ) v ∂σ n) =
    (∫ v, g v (turn j i v θ) ∂σ n) := by
  have hp := turn_preserves i j hij θ
  have hrev : Measurable (fun v : Walk n => g v (turn j i v θ)) :=
    hm.comp (measurable_id.prodMk (turn_preserves j i hij.symm θ).measurable)
  have he := integral_map (μ := σ n) hp.measurable.aemeasurable
    hrev.aestronglyMeasurable
  rw [hp.map_eq] at he
  calc
    _ = (∫ v, g (turn i j v θ) (turn j i (turn i j v θ) θ) ∂σ n) := by
      simp only [pair_turn_inverse i j hij]
    _ = _ := he.symm

theorem pair_reversal {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (g : Walk n → Walk n → ℝ)
    (hm : Measurable (Function.uncurry g))
    (hb : ∃ B : ℝ, ∀ v w, |g v w| ≤ B) :
    (∫ v, ∫ θ, g (turn i j v θ) v ∂angleLaw ∂σ n) =
    (∫ v, ∫ θ, g v (turn i j v θ) ∂angleLaw ∂σ n) := by
  have hm' : Measurable (Function.uncurry (fun v w : Walk n => g w v)) :=
    hm.comp (measurable_snd.prodMk measurable_fst)
  have hb' : ∃ B : ℝ, ∀ v w, |g w v| ≤ B := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun v w => hB w v⟩
  calc
    _ = (∫ θ, ∫ v, g (turn i j v θ) v ∂σ n ∂angleLaw) :=
      pair_integral_swap i j (fun v w => g w v) hm' hb'
    _ = (∫ θ, ∫ v, g v (turn j i v θ) ∂σ n ∂angleLaw) := by
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      exact pair_reversal_fixed i j hij g hm θ
    _ = (∫ v, ∫ θ, g v (turn j i v θ) ∂angleLaw ∂σ n) :=
      (pair_integral_swap j i g hm hb).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simpa only [turn_flip i j hij] using
        (angle_flip (fun θ => g v (turn i j v θ)))

end KacRelaxation
