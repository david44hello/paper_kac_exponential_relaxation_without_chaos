-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Shell

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {E : (X → ℝ) → ℝ≥0∞} {u : X → ℝ}

def linkSq (u : X → ℝ) (p q : X) : ℝ≥0∞ := ENNReal.ofReal ((u p-u q)^2)

lemma linkSq_meas (hu : Measurable u) : Measurable (Function.uncurry (linkSq u)) := by
  have h1 : Measurable fun p : X × X => u p.1 := hu.comp measurable_fst
  have h2 : Measurable fun p : X × X => u p.2 := hu.comp measurable_snd
  exact ((h1.sub h2).pow_const 2).ennreal_ofReal

lemma linkSq_symm (u : X → ℝ) (p q : X) : linkSq u p q = linkSq u q p := by unfold linkSq; rw [sub_sq_comm]

/-- Mean square difference between two sets. -/
def between (μ : Measure X) (A B : Set X) (u : X → ℝ) : ℝ≥0∞ := ∫⁻ p in A, ∫⁻ q in B, linkSq u p q ∂μ ∂μ

lemma between_mono {A A' B B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') (u : X → ℝ) :
    between μ A B u ≤ between μ A' B' u :=
  (lintegral_mono fun _ => lintegral_mono_set hB).trans (lintegral_mono_set hA)

lemma between_symm (A B : Set X) (hu : Measurable u) : between μ A B u = between μ B A u := by
  unfold between
  rw [lintegral_lintegral_swap (linkSq_meas hu).aemeasurable]
  exact lintegral_congr fun q => lintegral_congr fun p => linkSq_symm u p q

lemma between_step (A B G : Set X) (hu : Measurable u) :
    μ G*between μ A B u ≤ 2*μ B*between μ A G u+2*μ A*between μ G B u := by
  have h2 : (2:ℝ≥0∞) ≠ ∞ := by norm_num
  have hB : μ B ≠ ∞ := measure_ne_top _ _
  have hG : μ G ≠ ∞ := measure_ne_top _ _
  have hs (p q r : X) : linkSq u p q ≤ 2*linkSq u p r+2*linkSq u r q := by
    unfold linkSq
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((u p-u r)-(u r-u q))])
  have hm (p : X) : Measurable fun r => 2*linkSq u p r :=
    ((linkSq_meas hu).comp (measurable_const.prodMk measurable_id)).const_mul 2
  have h1 (p q : X) : μ G*linkSq u p q ≤ 2*(∫⁻ r in G, linkSq u p r ∂μ)+2*∫⁻ r in G, linkSq u r q ∂μ := by
    calc μ G*linkSq u p q = ∫⁻ _r in G, linkSq u p q ∂μ := by rw [setLIntegral_const,mul_comm]
      _ ≤ ∫⁻ r in G, (2*linkSq u p r+2*linkSq u r q) ∂μ := lintegral_mono fun r => hs p q r
      _ = _ := by rw [lintegral_add_left (hm p),lintegral_const_mul' _ _ h2,lintegral_const_mul' _ _ h2]
  have h3 (p : X) : μ G*(∫⁻ q in B, linkSq u p q ∂μ) ≤
      2*μ B*(∫⁻ r in G, linkSq u p r ∂μ)+2*between μ G B u := by
    rw [← lintegral_const_mul' _ _ hG]
    refine (lintegral_mono fun q => h1 p q).trans ?_
    rw [lintegral_add_left measurable_const,setLIntegral_const,lintegral_const_mul' _ _ h2,between_symm G B hu]
    refine le_of_eq (congrArg₂ _ (by ring) (congrArg _ ?_))
    exact lintegral_congr fun q => lintegral_congr fun r => linkSq_symm u r q
  unfold between at *
  rw [← lintegral_const_mul' _ _ hG]
  refine (lintegral_mono fun p => h3 p).trans ?_
  rw [lintegral_add_right _ measurable_const,setLIntegral_const,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top h2 hB)]
  exact le_of_eq (congrArg _ (by ring))

/-- Two points have neighbourhoods between which the mean square difference is controlled. -/
def Linked (μ : Measure X) (E : (X → ℝ) → ℝ≥0∞) (x y : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : X → ℝ, Measurable u → between μ U W u ≤ C*E u

lemma Linked.symm {x y : X} (h : Linked μ E x y) : Linked μ E y x := by
  obtain ⟨U,hU,W,hW,C,hC,h⟩ := h
  exact ⟨W,hW,U,hU,C,hC,fun u hu => (between_symm W U hu).trans_le (h u hu)⟩

lemma Linked.trans {x y z : X} (hy : ∀ U ∈ 𝓝 y, μ U ≠ 0) (h : Linked μ E x y) (g : Linked μ E y z) :
    Linked μ E x z := by
  obtain ⟨U,hU,W,hW,C,hC,h⟩ := h
  obtain ⟨W',hW',Z,hZ,C',hC',g⟩ := g
  let G := W ∩ W'
  have hG0 : μ G ≠ 0 := hy G (inter_mem hW hW')
  have hG : μ G ≠ ∞ := measure_ne_top _ _
  have h2 : (2:ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨U,hU,Z,hZ,(2*μ Z*C+2*μ U*C')/μ G,ENNReal.div_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (measure_ne_top _ _)) hC,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (measure_ne_top _ _)) hC'⟩) hG0,fun u hu => ?_⟩
  have h1 := (between_step U Z G hu).trans (add_le_add
    (mul_le_mul' le_rfl ((between_mono subset_rfl inter_subset_left u).trans (h u hu)))
    (mul_le_mul' le_rfl ((between_mono inter_subset_right subset_rfl u).trans (g u hu))))
  rw [← mul_assoc,← mul_assoc,← add_mul] at h1
  rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
  rw [mul_comm] at h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hG0) (Or.inl hG)).mpr h1

/-- A comparison of square differences between neighbourhoods extends to a compact connected set. -/
theorem link_all (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S) (hc : IsPreconnected S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hpos : ∀ x ∈ S, ∀ U ∈ 𝓝 x, μ U ≠ 0) (E : (X → ℝ) → ℝ≥0∞)
    (hloc : ∀ x ∈ S, ∃ y ∈ S, Linked μ E x y) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : X → ℝ, Measurable u →
      ∫⁻ p, ∫⁻ q, ENNReal.ofReal ((u p-u q)^2) ∂μ ∂μ ≤ C*E u := by
  have hself (x : X) (hx : x ∈ S) : Linked μ E x x := by
    obtain ⟨y,hy,h⟩ := hloc x hx
    exact h.trans (hpos y hy) h.symm
  have hnear (x : X) (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, Linked μ E x y := by
    obtain ⟨U,hU,W,hW,C,hC,h⟩ := hself x hx
    obtain ⟨O,hO,hOo,hxO⟩ := mem_nhds_iff.mp hW
    refine nhdsWithin_le_nhds (mem_of_superset (hOo.mem_nhds hxO) fun y hy => ?_)
    exact ⟨U,hU,W,mem_of_superset (hOo.mem_nhds hy) hO,C,hC,h⟩
  have hall (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : Linked μ E x y :=
    hc.induction₂' (P:=fun x y => Linked μ E x y) (fun x hx => (hnear x hx).mono fun y hy => ⟨hy,hy.symm⟩)
      (fun x y z _ hy _ h g => h.trans (hpos y hy) g) hx hy
  let P (A : Set (X × X)) := ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : X → ℝ, Measurable u →
    ∫⁻ z in A, Function.uncurry (linkSq u) z ∂μ.prod μ ≤ C*E u
  have hP : P (S ×ˢ S) := by
    refine (hS.prod hS).induction_on (p:=P) ⟨0,by norm_num,fun u _ => by simp⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨C,hC,h⟩
      exact ⟨C,hC,fun u hu => (lintegral_mono_set hAB).trans (h u hu)⟩
    · rintro A B ⟨C,hC,h⟩ ⟨C',hC',h'⟩
      refine ⟨C+C',ENNReal.add_ne_top.mpr ⟨hC,hC'⟩,fun u hu => ?_⟩
      rw [add_mul]
      exact (lintegral_union_le _ _ _).trans (add_le_add (h u hu) (h' u hu))
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨U,hU,W,hW,C,hC,h⟩ := hall x hx y hy
      refine ⟨U ×ˢ W,nhdsWithin_le_nhds (prod_mem_nhds hU hW),C,hC,fun u hu => ?_⟩
      rw [← Measure.prod_restrict,lintegral_prod _ (linkSq_meas hu).aemeasurable]
      exact h u hu
  obtain ⟨C,hC,h⟩ := hP
  refine ⟨C,hC,fun u hu => ?_⟩
  have h1 := h u hu
  rw [← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem hμ,
    lintegral_prod _ (linkSq_meas hu).aemeasurable] at h1
  exact h1

end KacRelaxation.Shell
