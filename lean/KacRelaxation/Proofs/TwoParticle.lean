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

private theorem two_measurable_diss {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => diss (f x) (g x)) := by
  unfold diss
  have hz : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  refine Measurable.ite (measurableSet_eq_fun hf hg) measurable_const ?_
  refine Measurable.ite
    ((measurableSet_eq_fun hf hz).union (measurableSet_eq_fun hg hz))
    measurable_const ?_
  exact ((hf.sub hg).mul
    ((Real.measurable_log.comp hf).sub (Real.measurable_log.comp hg))).ennreal_ofReal

private theorem two_measurable_turn :
    Measurable (fun z : Walk 0 × ℝ => turn 0 1 z.1 z.2) := by
  have hv (i : Idx 0) : Measurable (fun z : Walk 0 × ℝ => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hc : Measurable (fun z : Walk 0 × ℝ => cos z.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun z : Walk 0 × ℝ => sin z.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  apply measurable_pi_lambda
  intro k
  by_cases hk1 : k = 1
  · subst k
    simp only [turn, Function.update_self]
    exact (hs.mul (hv 0)).add (hc.mul (hv 1))
  · by_cases hk0 : k = 0
    · subst k
      simp only [turn, Function.update_of_ne hk1, Function.update_self]
      exact (hc.mul (hv 0)).sub (hs.mul (hv 1))
    · simp only [turn, Function.update_of_ne hk1, Function.update_of_ne hk0]
      exact hv k

theorem two_of_product
    (joint : ((σ 0).prod angleLaw).map (fun z => (z.1, turn 0 1 z.1 z.2)) =
      (σ 0).prod (σ 0))
    (indep : ∀ F : Walk 0 → ℝ, Density (σ 0) F → Bdd (σ 0) F →
      ENNReal.ofReal (2 * H (σ 0) F) ≤ ∫⁻ z, diss (F z.1) (F z.2) ∂(σ 0).prod (σ 0))
    (F : Walk 0 → ℝ) (hf : Density (σ 0) F) (hb : Bdd (σ 0) F) :
    ENNReal.ofReal (2 * h (σ 0) F) ≤ walkD F := by
  letI : IsProbabilityMeasure (σ 0) := walk_probability 0
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hd : Measurable (fun z : Walk 0 × Walk 0 => diss (F z.1) (F z.2)) :=
    two_measurable_diss (hf.meas.comp measurable_fst) (hf.meas.comp measurable_snd)
  have ht : Measurable (fun z : Walk 0 × ℝ => (z.1, turn 0 1 z.1 z.2)) :=
    measurable_fst.prodMk two_measurable_turn
  have hi := indep F hf hb
  rw [← joint, lintegral_map hd ht] at hi
  have hbound : ENNReal.ofReal (2 * H (σ 0) F) ≤
      ∫⁻ v, ∫⁻ θ, diss (F v) (F (turn 0 1 v θ)) ∂angleLaw ∂σ 0 := by
    refine le_trans hi ?_
    exact le_of_eq (lintegral_prod _ (hd.comp ht).aemeasurable)
  have hcount : Count 0 = 2 := by norm_num [Count]
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h, hcount, ← mul_div_assoc,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), htwo, walkD]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hbound bot_le

end KacRelaxation
