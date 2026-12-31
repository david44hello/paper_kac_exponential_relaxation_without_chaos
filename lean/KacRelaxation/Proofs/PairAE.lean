-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.RotationInvariant
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma measurable_turn_pair {n : ℕ} (i j : Idx n) :
    Measurable (fun p : ℝ × Walk n => turn i j p.2 p.1) := by
  apply Continuous.measurable
  apply continuous_pi
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  · by_cases hki : k = i
    · subst k
      simp only [turn, Function.update_of_ne hkj, Function.update_self]
      fun_prop
    · simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
      fun_prop

open MeasureTheory.Measure in
theorem pair_ae {n : ℕ} {P : Walk n → Prop}
    (hm : MeasurableSet {v | P v}) (hP : ∀ᵐ v ∂σ n, P v) :
    ∀ᵐ p ∂(σ n).prod angleLaw, P p.1 ∧ P (turn 0 1 p.1 p.2) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hne : (0 : Idx n) ≠ 1 := by simp
  have hmeas : MeasurableSet
      {p : ℝ × Walk n | P p.2 ∧ P (turn 0 1 p.2 p.1)} := by
    exact (hm.preimage measurable_snd).inter
      (hm.preimage (measurable_turn_pair (0 : Idx n) 1))
  have hpair : ∀ᵐ p ∂angleLaw.prod (σ n),
      P p.2 ∧ P (turn 0 1 p.2 p.1) := by
    apply (ae_prod_iff_ae_ae hmeas).2
    refine Eventually.of_forall fun θ => ?_
    exact hP.and ((turn_preserves 0 1 hne θ).quasiMeasurePreserving.ae hP)
  have hswap : MeasurePreserving Prod.swap
      ((σ n).prod angleLaw) (angleLaw.prod (σ n)) := by
    apply measurePreserving_swap
  exact hswap.quasiMeasurePreserving.ae hpair

end KacRelaxation
