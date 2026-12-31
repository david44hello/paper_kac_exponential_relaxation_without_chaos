-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.QuartetChain
public import KacRelaxation.Proofs.QuartetFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {j : Idx n} {γ : ℝ} {b : Kernel} {f : Gas n → ℝ}

def QuartetEnergy (j : Idx n) : Prop :=
  ∀ x : Gas n, ∀ᵐ y ∂πN 2, fourEnergy (insertFour j x y) j = fourEnergy x j

def QuartetPerm (j : Idx n) : Prop :=
  ∀ e : Equiv.Perm (Idx 2), ∃ p : Equiv.Perm (Idx n), ∀ x y,
    insertFour j x (y ∘ e) = insertFour j x y ∘ p

lemma quartet_scale (x : Gas n) (j : Idx n) (γ : ℝ) :
    fourEnergy x j ^ (γ/2) = 12^(γ/2) * quartetScale j x ^ γ := by
  have ht : 0 ≤ tripleEnergy x := by unfold tripleEnergy; dsimp; positivity
  have h0 : 0 ≤ fourEnergy x j := by unfold fourEnergy; positivity
  have hs : 0 ≤ quartetScale j x := sqrt_nonneg _
  have hq : fourEnergy x j = 12 * quartetScale j x ^ 2 := by
    rw [quartetScale, sq_sqrt (by positivity)]
    ring
  calc
    _ = (12 * quartetScale j x ^ 2)^(γ/2) := congrArg (· ^ (γ/2)) hq
    _ = _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 12) (sq_nonneg _), ← rpow_natCast_mul hs]
      rw [show ((2 : ℕ) : ℝ) * (γ/2) = γ by push_cast; ring]

lemma quartet_symmetry (q : QuartetLaw j) (p : QuartetPerm j) (hs : Symmetric (πN n) f) :
    ∀ᵐ x ∂πN n, Symmetric (πN 2) (f ∘ insertFour j x) := by
  unfold Symmetric
  refine ae_all_iff.mpr ?_
  intro e
  obtain ⟨e',he⟩ := p e
  filter_upwards [quartet_ae q (hs e')] with x hx
  filter_upwards [hx] with y hy
  simp only [Function.comp_apply, he, hy]

theorem quartet_weight (q : QuartetLaw j) (he : QuartetEnergy j)
    (hc : QuartetCollision j γ) (hγ : 0 ≤ γ) (hb : Angular b) (hf : Density (πN n) f)
    (hB : Bdd (πN n) f) {C : ℝ}
    (hfixed : ∀ᵐ x ∂πN n, ENNReal.ofReal (rawEntropy (πN 2) (f ∘ insertFour j x)) ≤
      ENNReal.ofReal C * gasD γ b (f ∘ insertFour j x)) :
    ENNReal.ofReal (∫ z, fourEnergy z j ^ (γ/2) * entropyField f z ∂πN n) ≤
      ENNReal.ofReal (12^(γ/2)*C) * gasD γ b f := by
  letI := gas_probability 2
  letI := gas_probability n
  let v := fun z => fourEnergy z j ^ (γ/2) * entropyField f z
  let w := fun x => ∫ y, v (insertFour j x y) ∂πN 2
  have hv : Integrable v (πN n) := four_weight_int hf hB hγ j
  have hw : Integrable w (πN n) := (q.redraw.integrable_comp_of_integrable hv).integral_prod_left
  have hv0 : ∀ᵐ z ∂πN n, 0 ≤ v z := by
    filter_upwards [entropyField_nonneg hf hB] with z hz
    unfold v
    have ht : 0 ≤ tripleEnergy z := by unfold tripleEnergy; dsimp; positivity
    exact mul_nonneg (rpow_nonneg (by unfold fourEnergy; positivity) _) hz
  have hw0 : ∀ᵐ x ∂πN n, 0 ≤ w x := by
    filter_upwards [quartet_ae q hv0] with x hx
    exact integral_nonneg_of_ae hx
  change ENNReal.ofReal (∫ z, v z ∂πN n) ≤ _
  rw [quartet_integral q hv]
  change ENNReal.ofReal (∫ x, w x ∂πN n) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hw hw0, ← quartet_flow q hc hb hf.meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [quartet_chain q hf hB,hfixed] with x hx hx'
  have ht : 0 ≤ tripleEnergy x := by unfold tripleEnergy; dsimp; positivity
  have h0 : 0 ≤ fourEnergy x j := by unfold fourEnergy; positivity
  have hwx : w x = fourEnergy x j ^ (γ/2) * ∫ y, entropyField f (insertFour j x y) ∂πN 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he x] with y hy
    simp only [v,hy]
  rw [hwx, ENNReal.ofReal_mul (rpow_nonneg h0 _)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx |>.trans hx') _).trans ?_
  rw [quartet_scale, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 12^(γ/2)),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 12^(γ/2))]
  exact le_of_eq (by ac_rfl)

end KacRelaxation
