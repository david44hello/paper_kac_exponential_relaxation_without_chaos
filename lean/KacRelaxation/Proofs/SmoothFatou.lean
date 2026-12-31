-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.PairAE
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma measurable_turn_joint {n : ℕ} (i j : Idx n) :
    Measurable (fun z : Walk n × ℝ => turn i j z.1 z.2) := by
  have hv (k : Idx n) : Measurable (fun z : Walk n × ℝ => z.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hc : Measurable (fun z : Walk n × ℝ => cos z.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun z : Walk n × ℝ => sin z.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    exact (hs.mul (hv i)).add (hc.mul (hv j))
  by_cases hki : k = i
  · subst k
    simp only [turn, Function.update_of_ne hkj, Function.update_self]
    exact (hc.mul (hv i)).sub (hs.mul (hv j))
  simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact hv k

private lemma measurable_diss_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => diss (a z) (b z)) := by
  have hz : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold diss
  apply Measurable.ite
  · exact measurableSet_eq_fun ha hb
  · exact measurable_const
  · apply Measurable.ite
    · exact (measurableSet_eq_fun ha hz).union (measurableSet_eq_fun hb hz)
    · exact measurable_const
    · exact ((ha.sub hb).mul (ha.log.sub hb.log)).ennreal_ofReal

private lemma measurable_smoothD_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    Measurable (fun z => ENNReal.ofReal (smoothD ε (a z) (b z))) := by
  have he : Measurable (fun _ : α => ε) := measurable_const
  exact ((ha.sub hb).mul ((ha.add he).log.sub (hb.add he).log)).ennreal_ofReal

private lemma half_lintegral_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (g : α × β → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ) / 2 =
      ∫⁻ z, g z * (2 : ℝ≥0∞)⁻¹ ∂μ.prod ν := by
  rw [← lintegral_prod g hg.aemeasurable]
  change (∫⁻ z, g z ∂μ.prod ν) * (2 : ℝ≥0∞)⁻¹ = _
  symm
  apply lintegral_mul_const
  exact hg

private lemma half_prod_fatou {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (g : α × β → ℝ≥0∞) (G : ℕ → α × β → ℝ≥0∞)
    (hg : Measurable g) (hG : ∀ j, Measurable (G j))
    (hlim : ∀ᵐ p ∂μ.prod ν,
      Tendsto (fun j => G j p) atTop (𝓝 (g p))) :
    (∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ) / 2 ≤
      liminf (fun j => (∫⁻ x, ∫⁻ y, G j (x, y) ∂ν ∂μ) / 2) atTop := by
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let F : ℕ → α × β → ℝ≥0∞ := fun j z => G j z * c
  let L : α × β → ℝ≥0∞ := fun z => liminf (fun j => F j z) atTop
  have hF (j : ℕ) : Measurable (F j) := (hG j).mul measurable_const
  calc
    _ = ∫⁻ z, g z * c ∂μ.prod ν :=
      half_lintegral_prod μ ν g hg
    _ ≤ ∫⁻ z, L z ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hlim] with p hp
      have ht : Tendsto (fun j => F j p) atTop (𝓝 (g p * c)) :=
        ENNReal.Tendsto.mul_const hp (Or.inr (by simp [c]))
      exact ht.liminf_eq.ge
    _ ≤ liminf (fun j => ∫⁻ z, F j z ∂μ.prod ν) atTop := by
      unfold L
      apply lintegral_liminf_le'
      exact fun j => (hF j).aemeasurable
    _ = _ := by
      refine congrArg (fun u : ℕ → ℝ≥0∞ => liminf u atTop) ?_
      exact funext fun j => (half_lintegral_prod μ ν (G j) (hG j)).symm

theorem walk_fatou {n : ℕ} {f : Walk n → ℝ} (hf : Density (σ n) f)
    (hlim : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Tendsto (fun j : ℕ => ENNReal.ofReal (smoothD (1 / ((j:ℝ)+1)) x y))
        atTop (𝓝 (diss x y))) :
    walkD f ≤ liminf (fun j : ℕ => smoothWalkD (1/((j:ℝ)+1)) f) atTop := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  let a : Walk n × ℝ → ℝ := fun z => f z.1
  let b : Walk n × ℝ → ℝ := fun z => f (turn 0 1 z.1 z.2)
  have ha : Measurable a := hf.meas.comp measurable_fst
  have hb : Measurable b :=
    hf.meas.comp (measurable_turn_joint (0 : Idx n) 1)
  refine half_prod_fatou (σ n) angleLaw
    (fun z => diss (a z) (b z))
    (fun j z => ENNReal.ofReal (smoothD (1 / ((j : ℝ) + 1)) (a z) (b z)))
    (measurable_diss_comp ha hb)
    (fun j => measurable_smoothD_comp ha hb (1 / ((j : ℝ) + 1))) ?_
  have h := pair_ae (n := n) (P := fun v => 0 ≤ f v)
    (measurableSet_le measurable_const hf.meas) hf.nonneg
  exact h.mono fun p hp => hlim _ _ hp.1 hp.2

end KacRelaxation
