-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.GasIntegrand

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {j : Idx n} {γ : ℝ} {b : Kernel} {f : Gas n → ℝ}

def QuartetCollision (j : Idx n) (γ : ℝ) : Prop :=
  ∀ (x : Gas n) (y : Gas 2) (u : V) (b : Kernel) (f : Gas n → ℝ),
    collisionTerm γ b f diss (insertFour j x y,u) = ENNReal.ofReal (quartetScale j x ^ γ) *
      collisionTerm γ b (f ∘ insertFour j x) diss (y,u)

private lemma diss_record {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => diss (a z) (b z)) := by
  have hz : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold diss
  refine Measurable.ite (measurableSet_eq_fun ha hb) measurable_const ?_
  exact Measurable.ite ((measurableSet_eq_fun ha hz).union (measurableSet_eq_fun hb hz))
    measurable_const ((ha.sub hb).mul (ha.log.sub hb.log)).ennreal_ofReal

theorem quartet_flow (q : QuartetLaw j) (hc : QuartetCollision j γ)
    (hb : Angular b) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (quartetScale j x ^ γ) * gasD γ b (f ∘ insertFour j x) ∂πN n)
      = gasD γ b f := by
  letI := gas_probability n
  letI := gas_probability 2
  letI := angle_probability
  let g := fun z => ∫⁻ u, collisionTerm γ b f diss (z,u) ∂angular
  have ht : Measurable (collisionTerm γ b f diss) :=
    (gas_rate_meas 0 1 γ hb).ennreal_ofReal.mul
      (diss_record (hf.comp (gas_change_meas 0 1)) (hf.comp measurable_fst))
  have hm : Measurable g := ht.lintegral_prod_right'
  have hmap := lintegral_map (μ:=(πN n).prod (πN 2)) hm q.redraw.measurable
  rw [q.redraw.map_eq] at hmap
  let s := fun x => ENNReal.ofReal (quartetScale j x ^ γ)
  have he : (∫⁻ z, g z ∂πN n) = ∫⁻ x, ∫⁻ y, g (insertFour j x y) ∂πN 2 ∂πN n := by
    exact hmap.trans (lintegral_prod _ (hm.comp q.redraw.measurable).aemeasurable)
  have hpair (x : Gas n) : s x * gasD γ b (f ∘ insertFour j x) =
      (∫⁻ y, g (insertFour j x y) ∂πN 2) / 4 := by
    unfold g
    simp_rw [hc x]
    have hs : s x ≠ ∞ := ENNReal.ofReal_ne_top
    simp_rw [lintegral_const_mul' (ENNReal.ofReal (quartetScale j x ^ γ)) _ hs]
    unfold gasD
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    rfl
  change (∫⁻ x, s x * gasD γ b (f ∘ insertFour j x) ∂πN n) = (∫⁻ z, g z ∂πN n) / 4
  simp_rw [hpair, div_eq_mul_inv]
  rw [he, lintegral_mul_const' _ _ (by simp)]

end KacRelaxation
