-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FieldBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {f : Gas n → ℝ} {γ : ℝ}

lemma mean_int (hf : Density (πN n) f) (hb : Bdd (πN n) f) (hγ : 0 ≤ γ) :
    Integrable (fun x => meanWeight γ x * entropyField f x) (πN n) := by
  simp only [meanWeight, mul_assoc, Finset.sum_mul]
  exact (integrable_finsetSum _ (fun j _ => four_weight_int hf hb hγ j)).const_mul _

private lemma repeated_weight (x : Gas n) (i j : Idx n) (hi : ¬ offTriple i)
    (hγ : 0 ≤ γ) (hg : γ ≤ 2) :
    fourEnergy x i ^ (γ/2) ≤ 2 * fourEnergy x j ^ (γ/2) := by
  have h0 : 0 ≤ tripleEnergy x := by unfold tripleEnergy; dsimp; positivity
  have h1 : 0 ≤ fourEnergy x i := by unfold fourEnergy; positivity
  have h2 : 0 ≤ fourEnergy x j := by unfold fourEnergy; positivity
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
    by_contra! h
    exact hi h
  have ht : ‖x i - tripleMean x‖^2 ≤ tripleEnergy x := by
    change _ ≤ ‖x 0 - tripleMean x‖^2 + ‖x 1 - tripleMean x‖^2 + ‖x 2 - tripleMean x‖^2
    rcases hi' with rfl|rfl|rfl <;>
      linarith [sq_nonneg ‖x 0 - tripleMean x‖,sq_nonneg ‖x 1 - tripleMean x‖,
        sq_nonneg ‖x 2 - tripleMean x‖]
  have he : fourEnergy x i ≤ 2 * fourEnergy x j := by
    unfold fourEnergy
    linarith [sq_nonneg ‖x j - tripleMean x‖]
  apply (rpow_le_rpow h1 he (show 0 ≤ γ/2 by linarith)).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) h2]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg h2 _)
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (show γ/2 ≤ 1 by linarith)

private lemma fresh_index (hn : 2 ≤ n) : ∃ j : Idx n, offTriple j := by
  refine ⟨⟨3, by omega⟩,?_,?_,?_⟩ <;> intro h <;> have he := congrArg Fin.val h
  · exact (by decide : (3:ℕ) ≠ 0) he
  · have hv : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n+2 by omega)
    change 3 = _ at he
    omega
  · have hv : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n+2 by omega)
    change 3 = _ at he
    omega

theorem fourth_mean (hn : 2 ≤ n) (hf : Density (πN n) f) (hb : Bdd (πN n) f)
    (hγ : 0 ≤ γ) (hg : γ ≤ 2) {D : ℝ} (hD : 0 ≤ D)
    (hbnd : ∀ j, offTriple j →
      (∫ x, fourEnergy x j ^ (γ/2) * entropyField f x ∂πN n) ≤ D) :
    (∫ x, meanWeight γ x * entropyField f x ∂πN n) ≤ 2 * D := by
  have h : ∀ i, (∫ x, fourEnergy x i ^ (γ/2) * entropyField f x ∂πN n) ≤ 2 * D := by
    intro i
    by_cases hi : offTriple i
    · linarith [hbnd i hi]
    obtain ⟨j,hj⟩ := fresh_index hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbnd j hj) (by norm_num : (0:ℝ) ≤ 2))
    rw [← integral_const_mul]
    apply integral_mono_ae (four_weight_int hf hb hγ i) ((four_weight_int hf hb hγ j).const_mul _)
    filter_upwards [entropyField_nonneg hf hb] with x hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (repeated_weight x i j hi hγ hg) hx
  simp only [meanWeight, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => four_weight_int hf hb hγ j)]
  have hN : 0 < Count n := by unfold Count; positivity
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))
    (inv_nonneg.mpr hN.le)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (inv_mul_cancel_left₀ hN.ne' _)

end KacRelaxation
