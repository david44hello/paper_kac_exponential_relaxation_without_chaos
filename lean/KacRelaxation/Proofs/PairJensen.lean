-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma pair_diss_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((x * log x + x) + (y * log y + y) - 2 * (x * y)) ≤
      diss x y := by
  by_cases hz : x = 0 ∨ y = 0
  · by_cases he : x = y
    · subst y
      have hx0 : x = 0 := hz.elim id id
      simp [hx0, diss]
    · rw [diss, if_neg he, if_pos hz]
      exact le_top
  have hx' : 0 < x :=
    lt_of_le_of_ne hx (fun h => hz (Or.inl h.symm))
  have hy' : 0 < y :=
    lt_of_le_of_ne hy (fun h => hz (Or.inr h.symm))
  calc
    _ ≤ ENNReal.ofReal ((x - y) * (log x - log y)) := by
      apply ENNReal.ofReal_le_ofReal
      linarith only [
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy') hx,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx') hy]
    _ ≤ diss x y := by
      by_cases he : x = y
      · simp [he, diss]
      · simp only [diss, if_neg he, if_neg hz, le_refl]

private lemma pair_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hm : ∫ x, F x ∂μ = 1) :
    (∫ z, G z.1 + G z.2 - 2 * (F z.1 * F z.2) ∂μ.prod μ) =
      2 * ((∫ x, G x ∂μ) - 1) := by
  have h₁ : Integrable (fun z : Ω × Ω => G z.1) (μ.prod μ) := by
    apply hG.comp_fst
  have h₂ : Integrable (fun z : Ω × Ω => G z.2) (μ.prod μ) := by
    apply hG.comp_snd
  have h₃ : Integrable (fun z : Ω × Ω => F z.1 * F z.2) (μ.prod μ) :=
    hF.mul_prod hF
  have h₁' : (∫ z, G z.1 ∂μ.prod μ) = ∫ x, G x ∂μ := by
    rw [integral_prod _ h₁]
    simp [integral_const]
  have h₂' : (∫ z, G z.2 ∂μ.prod μ) = ∫ x, G x ∂μ := by
    rw [integral_prod _ h₂]
    simp [integral_const]
  have h₃' : (∫ z, F z.1 * F z.2 ∂μ.prod μ) = 1 := by
    rw [integral_prod_mul, hm, one_mul]
  have hs : Integrable (fun z : Ω × Ω => G z.1 + G z.2) (μ.prod μ) :=
    h₁.add h₂
  have ht : Integrable (fun z : Ω × Ω => 2 * (F z.1 * F z.2)) (μ.prod μ) :=
    h₃.const_mul 2
  rw [integral_sub hs ht, integral_add h₁ h₂, integral_const_mul, h₁', h₂', h₃']
  ring

private lemma pair_ofReal_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (g : Ω → ℝ) :
    ENNReal.ofReal (∫ z, g z ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
  by_cases hi : Integrable g μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    refine (ENNReal.ofReal_le_ofReal
      (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    apply ENNReal.ofReal_toReal_le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

open MeasureTheory.Measure in
theorem independent_diss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hf : Density μ F) (hb : Bdd μ F) :
    ENNReal.ofReal (2 * H μ F) ≤
      ∫⁻ z, diss (F z.1) (F z.2) ∂μ.prod μ := by
  have hF : Integrable F μ := density_integrable hf
  have hlog : Integrable (fun x => F x * log (F x)) μ :=
    finite_of_bdd hf hb
  let G : Ω → ℝ := fun x => F x * log (F x) + F x
  have hG : Integrable G μ := hlog.add hF
  have hGeq : (∫ x, G x ∂μ) = H μ F + 1 := by
    simp only [G, H, integral_add hlog hF, hf.mass]
  let g : Ω × Ω → ℝ := fun z =>
    G z.1 + G z.2 - 2 * (F z.1 * F z.2)
  have hg : (∫ z, g z ∂μ.prod μ) = 2 * H μ F := by
    dsimp only [g]
    rw [pair_integral hF hG hf.mass, hGeq]
    ring
  have hnull : μ {x | ¬ 0 ≤ F x} = 0 :=
    ae_iff.mp hf.nonneg
  have hfst : ∀ᵐ z ∂μ.prod μ, 0 ≤ F z.1 := by
    have hn : (μ.prod μ) ({x | ¬ 0 ≤ F x} ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, hnull, zero_mul]
    rw [ae_iff]
    refine measure_mono_null ?_ hn
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  have hsnd : ∀ᵐ z ∂μ.prod μ, 0 ≤ F z.2 := by
    have hn : (μ.prod μ) ((Set.univ : Set Ω) ×ˢ {x | ¬ 0 ≤ F x}) = 0 := by
      rw [Measure.prod_prod, hnull, mul_zero]
    rw [ae_iff]
    refine measure_mono_null ?_ hn
    intro z hz
    exact ⟨Set.mem_univ _, hz⟩
  calc
    ENNReal.ofReal (2 * H μ F) =
        ENNReal.ofReal (∫ z, g z ∂μ.prod μ) := congrArg ENNReal.ofReal hg.symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂μ.prod μ :=
      pair_ofReal_integral_le g
    _ ≤ ∫⁻ z, diss (F z.1) (F z.2) ∂μ.prod μ := by
      apply lintegral_mono_ae
      filter_upwards [hfst, hsnd] with z hx hy
      exact pair_diss_lower hx hy

end KacRelaxation
