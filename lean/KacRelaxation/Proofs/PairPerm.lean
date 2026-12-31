-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.AngleFlip
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem pair_perm_exists {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (h01 : (0 : Idx n) ≠ 1) :
    ∃ e : Equiv.Perm (Idx n), e 0 = i ∧ e 1 = j := by
  let s : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hne : i ≠ s 1 := by
    intro h
    exact h01 (s.injective (hs.trans h))
  refine ⟨s.trans (Equiv.swap (s 1) j), ?_, ?_⟩
  · change Equiv.swap (s 1) j (s 0) = i
    rw [hs, Equiv.swap_apply_of_ne_of_ne hne hij]
  · exact Equiv.swap_apply_left _ _

private theorem pair_perm_integral {n : ℕ} (e : Equiv.Perm (Idx n))
    (g : Walk n → ℝ) :
    (∫ v, g (v ∘ e) ∂σ n) = ∫ v, g v ∂σ n := by
  let E : Walk n ≃ᵐ Walk n :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := by
        intro v
        funext k
        simp [Function.comp_def]
      right_inv := by
        intro v
        funext k
        simp [Function.comp_def]
      measurable_toFun := (walk_permute e).measurable
      measurable_invFun := (walk_permute e.symm).measurable }
  exact (walk_permute e).integral_comp E.measurableEmbedding g

private theorem pair_turn_measurable {n : ℕ} (i j : Idx n) :
    Measurable (fun p : ℝ × Walk n => turn i j p.2 p.1) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  by_cases hki : k = i
  · subst k
    simp only [turn, Function.update_of_ne hkj, Function.update_self]
    fun_prop
  simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact (measurable_pi_apply k).comp measurable_snd

private theorem pair_turn_symmetric {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (e : Equiv.Perm (Idx n)) {φ : Walk n → ℝ}
    (hp : Test φ) (hps : Symmetric (σ n) φ) :
    ∀ᵐ v ∂σ n, ∀ᵐ θ ∂angleLaw,
      φ (turn i j v θ ∘ e) = φ (turn i j v θ) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : SFinite angleLaw := by
    unfold angleLaw
    infer_instance
  let T : ℝ × Walk n → Walk n := fun p => turn i j p.2 p.1
  have ht : Measurable T := pair_turn_measurable i j
  have hm : MeasurableSet {p : ℝ × Walk n | φ (T p ∘ e) = φ (T p)} :=
    measurableSet_eq_fun
      (hp.1.comp ((walk_permute e).measurable.comp ht))
      (hp.1.comp ht)
  have hprod : ∀ᵐ p ∂angleLaw.prod (σ n), φ (T p ∘ e) = φ (T p) := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    refine Eventually.of_forall fun θ => ?_
    have hr : MeasurePreserving (fun v : Walk n => turn i j v θ) (σ n) (σ n) := by
      apply turn_preserves <;> assumption
    exact hr.quasiMeasurePreserving.ae (hps e)
  have hmap : ∀ᵐ p ∂Measure.map Prod.swap ((σ n).prod angleLaw),
      φ (T p ∘ e) = φ (T p) := by
    rw [Measure.prod_swap]
    exact hprod
  have hswap : ∀ᵐ p ∂(σ n).prod angleLaw,
      φ (T p.swap ∘ e) = φ (T p.swap) :=
    ae_of_ae_map measurable_swap.aemeasurable hmap
  exact Measure.ae_ae_of_ae_prod hswap

theorem pair_drop_same {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    {f φ : Walk n → ℝ} (hf : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hp : Test φ) (hps : Symmetric (σ n) φ) :
    pairDrop f φ i j = pairDrop f φ 0 1 := by
  have h01 : (0 : Idx n) ≠ 1 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  obtain ⟨e, he0, he1⟩ := pair_perm_exists i j hij h01
  let g : Walk n → ℝ := fun v =>
    (∫ θ, φ v - φ (turn 0 1 v θ) ∂angleLaw) * f v
  change pairDrop f φ i j = ∫ v, g v ∂σ n
  rw [← pair_perm_integral e g]
  unfold pairDrop
  refine integral_congr_ae ?_
  filter_upwards [hs e, hps e, pair_turn_symmetric i j hij e hp hps]
    with v hvf hvφ hvturn
  dsimp only [g]
  rw [hvf, hvφ]
  apply congrArg (fun a : ℝ => a * f v)
  refine integral_congr_ae ?_
  filter_upwards [hvturn] with θ hθ
  rw [turn_perm e 0 1 h01, he0, he1, hθ]

end KacRelaxation
