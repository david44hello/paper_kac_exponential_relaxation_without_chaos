-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

private lemma lintegral_fin_prod_aux {V : Type*} [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (N : ℕ)
    (f : Fin N → V → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin N → V, ∏ i, f i (x i)) =
      ∏ i, ∫⁻ v, f i v := by
  induction N with
  | zero =>
    have h0 : (volume : Measure (Fin 0 → V)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure V)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    simp [h0]
  | succ n ih =>
    let H : (Fin n → V) → ℝ≥0∞ := fun y => ∏ i, f i.succ (y i)
    have hH : Measurable H := by
      unfold H
      exact Finset.measurable_prod _ fun i _ =>
        (hf i.succ).comp (measurable_pi_apply i)
    let F : V × (Fin n → V) → ℝ≥0∞ := fun p => f 0 p.1 * H p.2
    have hF : Measurable F :=
      ((hf 0).comp measurable_fst).mul (hH.comp measurable_snd)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0
    have he : MeasurePreserving e volume (volume.prod volume) := by
      first
      | exact measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => (volume : Measure V)) 0
      | exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => V) 0
      | exact measurePreserving_piFinSuccAbove
          (α := fun _ : Fin (n + 1) => V) 0
      | apply measurePreserving_piFinSuccAbove
    calc
      (∫⁻ x : Fin (n + 1) → V, ∏ i, f i (x i)) =
          ∫⁻ p, F p ∂(volume.prod volume) := by
        rw [← he.map_eq, lintegral_map hF he.measurable]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change (∏ i : Fin (n + 1), f i (x i)) = F (e x)
        refine (Fin.prod_univ_succ (fun i : Fin (n + 1) => f i (x i))).trans ?_
        change f 0 (x 0) * (∏ i : Fin n, f i.succ (x i.succ)) =
          f 0 (x 0) * ∏ i : Fin n, f i.succ (x ((0 : Fin (n + 1)).succAbove i))
        simp
      _ = (∫⁻ v, f 0 v) * ∫⁻ y, H y := by
        first
        | exact lintegral_prod_mul (hf 0).aemeasurable hH.aemeasurable
        | rw [lintegral_prod F hF.aemeasurable]
          simp only [F, lintegral_const_mul _ hH, lintegral_mul_const _ (hf 0)]
      _ = ∏ i, ∫⁻ v, f i v := by
        rw [Fin.prod_univ_succ]
        exact congrArg (fun a => (∫⁻ v, f 0 v) * a)
          (ih (fun i => f i.succ) (fun i => hf i.succ))

private lemma density_box_aux {V : Type*} [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (N : ℕ)
    (g : V → ℝ≥0∞) (hg : Measurable g)
    (s : Fin N → Set V) (hs : ∀ i, MeasurableSet (s i)) :
    (volume.withDensity (fun x : Fin N → V => ∏ i, g (x i))) (Set.pi Set.univ s) =
      ∏ i, (volume.withDensity g) (s i) := by
  have hbox : MeasurableSet (Set.pi Set.univ s) := by
    have heq : Set.pi Set.univ s =
        ⋂ i, (fun x : Fin N → V => x i) ⁻¹' s i := by
      ext x
      simp [Set.mem_pi]
    rw [heq]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hs i)
  have hind :
      (Set.pi Set.univ s).indicator (fun x : Fin N → V => ∏ i, g (x i)) =
        fun x => ∏ i, (s i).indicator g (x i) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hx i (Set.mem_univ i)) g).symm
    · have hex : ∃ i, x i ∉ s i := by
        by_contra! hn
        exact hx (fun i _ => hn i)
      obtain ⟨i, hi⟩ := hex
      have hz : (∏ j, (s j).indicator g (x j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Set.indicator, hi]
      rw [hz]
      simp [Set.indicator, hx]
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox, hind]
  rw [lintegral_fin_prod_aux N (fun i => (s i).indicator g)
    (fun i => hg.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

private lemma pi_density_eq_aux {V : Type*} [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (N : ℕ)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (g : V → ℝ≥0∞) (hg : Measurable g) (hμ : μ = volume.withDensity g) :
    volume.withDensity (fun x : Fin N → V => ∏ i, g (x i)) =
      Measure.pi (fun _ : Fin N => μ) := by
  first
  | apply Measure.pi_eq
  | symm
    apply Measure.pi_eq
  intro s hs
  rw [hμ]
  first
  | exact density_box_aux N g hg s hs
  | exact (density_box_aux N g hg s hs).symm

private lemma gaussian_prod_aux (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∏ i, ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖x i‖^2/2))) =
      ENNReal.ofReal ((2*π)^(-(3*(N:ℝ)/2))*exp (-(∑ i, ‖x i‖^2)/2)) := by
  have hπ : 0 ≤ 2 * π := by positivity
  have hp : ((2*π)^(-(3/2):ℝ)) ^ N = (2*π)^(-(3*(N:ℝ)/2)) := by
    calc
      ((2*π)^(-(3/2):ℝ)) ^ N =
          (2*π)^((-(3/2):ℝ) * (N:ℝ)) := by
        rw [Real.rpow_mul hπ, Real.rpow_natCast]
      _ = (2*π)^(-(3*(N:ℝ)/2)) := by
        congr 1
        ring
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hp, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib]
  · intro i _
    positivity

/-- A lower bound for the product of normal laws on a set of bounded energy. -/
theorem pi_density_lower (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun v => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)))
    (S : Set (Fin N → EuclideanSpace ℝ (Fin 3))) (hS : MeasurableSet S) (M : ℝ)
    (hM : ∀ x ∈ S, ∑ i, ‖x i‖^2 ≤ M) :
    ENNReal.ofReal ((2*π)^(-(3*(N:ℝ)/2))*exp (-M/2)) * volume S ≤ (Measure.pi fun _ : Fin N => μ) S := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun v => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2))
  have hg : Measurable g := by
    unfold g
    fun_prop
  rw [← pi_density_eq_aux N μ g hg hμ, withDensity_apply _ hS,
    ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem hS).mono ?_)
  intro x hx
  change ENNReal.ofReal ((2*π)^(-(3*(N:ℝ)/2))*exp (-M/2)) ≤
    ∏ i, ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖x i‖^2/2))
  rw [gaussian_prod_aux N x]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (hM x hx)) (by norm_num)

end KacRelaxation.Fast
