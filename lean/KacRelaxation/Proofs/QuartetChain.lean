-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.FieldBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {f : Gas n → ℝ} {j : Idx n}

lemma quartet_ae (q : QuartetLaw j) {P : Gas n → Prop} (h : ∀ᵐ z ∂πN n, P z) :
    ∀ᵐ x ∂πN n, ∀ᵐ y ∂πN 2, P (insertFour j x y) := by
  letI := gas_probability 2
  letI := gas_probability n
  exact Measure.ae_ae_of_ae_prod (q.redraw.quasiMeasurePreserving.ae h)

lemma quartet_int (q : QuartetLaw j) (hf : Integrable f (πN n)) :
    ∀ᵐ x ∂πN n, Integrable (f ∘ insertFour j x) (πN 2) := by
  letI := gas_probability 2
  letI := gas_probability n
  exact (q.redraw.integrable_comp_of_integrable hf).prod_right_ae

theorem quartet_integral (q : QuartetLaw j) (hf : Integrable f (πN n)) :
    (∫ x, f x ∂πN n) = ∫ x, ∫ y, f (insertFour j x y) ∂πN 2 ∂πN n := by
  letI := gas_probability 2
  letI := gas_probability n
  have he := integral_map q.redraw.measurable.aemeasurable
    (f:=f) (show AEStronglyMeasurable f
      (((πN n).prod (πN 2)).map (Function.uncurry (insertFour j))) by
        rw [q.redraw.map_eq]; exact hf.aestronglyMeasurable)
  rw [q.redraw.map_eq] at he
  exact he.trans (integral_prod _ (q.redraw.integrable_comp_of_integrable hf))

theorem quartet_chain (q : QuartetLaw j) (hf : Density (πN n) f) (hb : Bdd (πN n) f) :
    ∀ᵐ x ∂πN n, (∫ y, entropyField f (insertFour j x y) ∂πN 2) ≤
      rawEntropy (πN 2) (f ∘ insertFour j x) := by
  letI := gas_probability 2
  letI := gas_probability n
  let η := fun y : ℝ => y * log y
  let g := (πN n)[f | outsideTriple n]
  let u := (πN n)[η ∘ f | outsideTriple n]
  have hg : Density (πN n) g := ⟨stronglyMeasurable_condExp.measurable.mono
    (outside_le n) le_rfl, condExp_nonneg hf.nonneg, (integral_condExp (outside_le n)).trans hf.mass⟩
  have hgB : Bdd (πN n) g := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨max 0 B,condExp_le_nonneg_const (le_max_left _ _)
      (hB.mono fun x hx => hx.trans (le_max_right _ _))⟩
  have hη : Integrable (η ∘ f) (πN n) := finite_of_bdd hf hb
  have hηg : Integrable (η ∘ g) (πN n) := finite_of_bdd hg hgB
  have hu : Integrable u (πN n) := integrable_condExp
  filter_upwards [q.tower f (density_integrable hf), q.tower _ hη,
    quartet_ae q hg.nonneg, quartet_int q hu, quartet_int q hηg,
    quartet_int q (density_integrable hg)] with x hfg hfu hpos hi hj hk
  let T := insertFour j x
  have hJ : η (∫ y, g (T y) ∂πN 2) ≤ ∫ y, η (g (T y)) ∂πN 2 :=
    Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
      isClosed_Ici hpos hk hj
  change (∫ y, u (T y) - η (g (T y)) ∂πN 2) ≤
    (∫ y, η (f (T y)) ∂πN 2) - η (∫ y, f (T y) ∂πN 2)
  change (∫ y, g (T y) ∂πN 2) = ∫ y, f (T y) ∂πN 2 at hfg
  change (∫ y, u (T y) ∂πN 2) = ∫ y, η (f (T y)) ∂πN 2 at hfu
  change Integrable (fun y => u (T y)) (πN 2) at hi
  change Integrable (fun y => η (g (T y))) (πN 2) at hj
  rw [integral_sub hi hj, hfu, ← hfg]
  exact sub_le_sub_left hJ _

end KacRelaxation
