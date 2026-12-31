-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation.Create

variable {β g h : ℝ → ℝ} {A M : ℝ}

/-- A lower set inside an interval has the integral of an initial interval. -/
lemma initial_integral (hA : 0 ≤ A) {S : Set ℝ} (hS : ∀ θ ∈ Ioc 0 A, ∀ η ∈ Ioc 0 A, η ≤ θ →
    θ ∈ S → η ∈ S) (f : ℝ → ℝ) :
    ∃ Λ ∈ Icc 0 A, (∫ θ in Ioc 0 A, S.indicator f θ) = ∫ θ in Ioc 0 Λ, f θ := by
  let T := Ioc 0 A ∩ S
  let Λ := sSup (insert 0 T)
  have hbdd : BddAbove (insert 0 T) := ⟨A,by
    rintro θ (rfl | hθ)
    · exact hA
    · exact hθ.1.2⟩
  have h0 : 0 ≤ Λ := le_csSup hbdd (mem_insert _ _)
  have h1 : Λ ≤ A := csSup_le (insert_nonempty _ _) (by
    rintro θ (rfl | hθ)
    · exact hA
    · exact hθ.1.2)
  refine ⟨Λ,⟨h0,h1⟩,?_⟩
  have hne : ∀ᵐ θ : ℝ, θ ≠ Λ := by
    have : (volume : Measure ℝ) {Λ} = 0 := volume_singleton
    exact compl_mem_ae_iff.mpr this
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (hne.mono fun θ hθ => ?_)
  by_cases h : θ ∈ Ioc 0 A
  · rw [indicator_of_mem h]
    by_cases hs : θ ∈ S
    · have hle : θ ≤ Λ := le_csSup hbdd (mem_insert_of_mem _ ⟨h,hs⟩)
      rw [indicator_of_mem hs,indicator_of_mem (show θ ∈ Ioc 0 Λ from ⟨h.1,hle⟩)]
    · rw [indicator_of_notMem hs,indicator_of_notMem]
      intro hm
      have hlt : θ < Λ := lt_of_le_of_ne hm.2 hθ
      obtain ⟨η,hη,hθη⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hlt
      rcases hη with rfl | hη
      · exact absurd h.1 (not_lt.mpr hθη.le)
      · exact hs (hS η hη.1 θ h hθη.le hη.2)
  · rw [indicator_of_notMem h,indicator_of_notMem (fun hm : θ ∈ Ioc 0 Λ => h ⟨hm.1,hm.2.trans h1⟩)]

/-- Integrals against a decreasing kernel are compared through integrals over initial intervals. -/
theorem majorize (hA : 0 ≤ A) (hβm : Measurable β) (hβ : AntitoneOn β (Ioc 0 A))
    (hβ0 : ∀ θ ∈ Ioc 0 A, 0 ≤ β θ) (hβM : ∀ θ ∈ Ioc 0 A, β θ ≤ M)
    (hg : Measurable g) (hh : Measurable h) {G : ℝ} (hgG : ∀ θ, |g θ| ≤ G) (hhG : ∀ θ, |h θ| ≤ G)
    (hle : ∀ Λ ∈ Icc 0 A, (∫ θ in Ioc 0 Λ, g θ) ≤ ∫ θ in Ioc 0 Λ, h θ) :
    (∫ θ in Ioc 0 A, β θ * g θ) ≤ ∫ θ in Ioc 0 A, β θ * h θ := by
  let μ := volume.restrict (Ioc (0:ℝ) A)
  let ν := volume.restrict (Ioc (0:ℝ) M)
  let k := fun θ => h θ - g θ
  have hk : Measurable k := hh.sub hg
  have hG : 0 ≤ G := (abs_nonneg _).trans (hgG 0)
  have hkG (θ : ℝ) : |k θ| ≤ G+G := (abs_sub _ _).trans (add_le_add (hhG θ) (hgG θ))
  have hi {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) (B : ℝ) :
      IntegrableOn f (Ioc 0 B) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have hbi {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) :
      Integrable (fun θ => β θ * f θ) μ := by
    refine (integrable_const (M*C)).mono' (hβm.mul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hβ0 θ hθ)]
    exact mul_le_mul (hβM θ hθ) (hC θ) (abs_nonneg _) ((hβ0 θ hθ).trans (hβM θ hθ))
  rw [← sub_nonneg,← integral_sub (hbi hh hhG) (hbi hg hgG)]
  let q : ℝ → ℝ → ℝ := fun θ t => {p : ℝ × ℝ | p.2 < β p.1}.indicator (fun p => k p.1) (θ,t)
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < β p.1} :=
    measurableSet_lt measurable_snd (hβm.comp measurable_fst)
  have hq : Integrable (Function.uncurry q) (μ.prod ν) := by
    refine (integrable_const (G+G)).mono'
      ((hk.comp measurable_fst).indicator hset).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact (norm_indicator_le_norm_self (fun p : ℝ × ℝ => k p.1) p).trans (hkG p.1)
  have h1 : (∫ θ, (β θ * h θ - β θ * g θ) ∂μ) = ∫ θ, ∫ t, q θ t ∂ν ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have he : (fun t => q θ t) = (Iio (β θ)).indicator (fun _ => k θ) := by
      funext t
      by_cases ht : t < β θ
      · rw [indicator_of_mem (show t ∈ Iio (β θ) from ht)]
        exact indicator_of_mem (show (θ,t) ∈ {p : ℝ × ℝ | p.2 < β p.1} from ht) _
      · rw [indicator_of_notMem (show t ∉ Iio (β θ) from ht)]
        exact indicator_of_notMem (show (θ,t) ∉ {p : ℝ × ℝ | p.2 < β p.1} from ht) _
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      setIntegral_const,smul_eq_mul]
    have hs : (volume : Measure ℝ).real (Iio (β θ) ∩ Ioc 0 M) = β θ := by
      have h1 : volume.real (Iio (β θ) ∩ Ioc 0 M) = volume.real (Ioo 0 (β θ)) := by
        congr 1
        ext t
        exact ⟨fun ht => ⟨ht.2.1,ht.1⟩,fun ht => ⟨ht.2,ht.1,ht.2.le.trans (hβM θ hθ)⟩⟩
      rw [h1,Real.volume_real_Ioo_of_le (hβ0 θ hθ),sub_zero]
    rw [hs]
    ring
  change 0 ≤ ∫ θ, (β θ * h θ - β θ * g θ) ∂μ
  rw [h1,integral_integral_swap hq]
  refine integral_nonneg fun t => ?_
  have he : (fun θ => q θ t) = {θ | t < β θ}.indicator k := rfl
  change 0 ≤ ∫ θ in Ioc 0 A, q θ t
  rw [he]
  obtain ⟨Λ,hΛ,hi'⟩ := initial_integral hA (S:={θ | t < β θ})
    (fun θ hθ η hη hle ht => lt_of_lt_of_le ht (hβ hη hθ hle)) k
  rw [hi']
  change 0 ≤ ∫ θ in Ioc 0 Λ, (h θ - g θ)
  rw [integral_sub (hi hh hhG Λ) (hi hg hgG Λ)]
  exact sub_nonneg.mpr (hle Λ hΛ)

end KacRelaxation.Create
