-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.QuartetWeight
public import KacRelaxation.Proofs.OrderReduction

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

def QuartetGeometry (γ : ℝ) : Prop :=
  ∀ n, 2 ≤ n → ∀ j : Idx n, offTriple j → QuartetEnergy j ∧ QuartetPerm j ∧ QuartetCollision j γ

theorem few_of_fixed {γ a m : ℝ} (fixed : FixedShell γ a m) : FewParticles γ a m := by
  obtain ⟨C,hC,h⟩ := fixed
  refine ⟨C,hC,?_⟩
  intro b hp hl n hn f hf hs hb hd
  letI := gas_probability n
  have ht := h b hp hl n (by omega) f hf.meas hf.nonneg hs hb
  rw [rawEntropy, hf.mass, log_one, mul_zero, sub_zero] at ht
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (H_nonneg (μ:=πN n) hf),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ C)] at hle
  have hN : 1 ≤ Count n := by unfold Count; exact_mod_cast show 1 ≤ n+2 by omega
  exact le_trans (div_le_self (H_nonneg hf) hN) hle

private lemma slice_meas {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {g : X → Y → Z} (hg : Measurable (Function.uncurry g)) (x : X) :
    Measurable (g x) := by
  have hxy : Measurable (fun y : Y => (x,y)) := measurable_const.prodMk measurable_id
  exact hg.comp hxy

theorem fourth_of_fixed {γ a m : ℝ} (hγ : 0 ≤ γ)
    (law : QuartetLaws) (geom : QuartetGeometry γ) (fixed : FixedShell γ a m) :
    FourthEstimate γ a m := by
  obtain ⟨C,hC,h⟩ := fixed
  have h1 : 1 ≤ (12:ℝ)^(γ/2) := one_le_rpow (by norm_num) (by linarith)
  have h2 : 1 ≤ (12:ℝ)^(γ/2) * C := one_le_mul_of_one_le_of_one_le h1 hC
  refine ⟨12^(γ/2)*C,h2,?_⟩
  intro b hp hl n hn f hf hs hb hd j hj
  obtain ⟨he,hp',hc⟩ := geom n hn j hj
  have q := law n hn j hj
  have hi : ∀ᵐ x ∂πN n, ENNReal.ofReal (rawEntropy (πN 2) (f ∘ insertFour j x)) ≤
      ENNReal.ofReal C * gasD γ b (f ∘ insertFour j x) := by
    obtain ⟨B,hB⟩ := hb
    filter_upwards [quartet_symmetry q hp' hs, quartet_ae q hf.nonneg, quartet_ae q hB]
      with x hx hx' hxB
    have hT := slice_meas (g:=insertFour j) q.redraw.measurable x
    exact h b hp hl 2 le_rfl (f ∘ insertFour j x) (hf.meas.comp hT) hx' hx ⟨B,hxB⟩
  have hw := quartet_weight q he hc hγ hp.1 hf hb hi
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) hw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ (12:ℝ)^(γ/2)*C by linarith)] at hle
  refine le_trans ?_ hle
  by_cases hz : 0 ≤ ∫ z, fourEnergy z j ^ (γ/2) * entropyField f z ∂πN n
  · exact le_of_eq (ENNReal.toReal_ofReal hz).symm
  · exact le_trans (le_of_not_ge hz) ENNReal.toReal_nonneg

theorem lower_of_fixed {γ a m : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (geom : QuartetGeometry γ) (fixed : FixedShell γ a m) : OrderLower γ a m :=
  order_reduction hγ hg heat blocks (few_of_fixed fixed) (fourth_of_fixed hγ law geom fixed)

end KacRelaxation
