-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ColdError
public import KacRelaxation.Proofs.MeanControl
public import KacRelaxation.Proofs.ExteriorEnergy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma cold_constant {C K : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K) :
    4 / coldRadius K ^ 2 * (2 * C) ≤ exp ((128+96*C)*(1+K)) := by
  have h : 8*C ≤ exp (96*C*(1+K)) := by
    nlinarith [add_one_le_exp (96*C*(1+K))]
  rw [add_mul, exp_add]
  have he : exp (128 * (1+K)) = (coldRadius K ^ 2)⁻¹ := by
    rw [coldRadius, sq, ← exp_add, ← exp_neg]
    congr 1
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- Conditional reduction of the cold triple bounds to the fourth-particle
comparison, conditional entropy identities and the block projection formula. -/
theorem cold_from_fourth {γ a m : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 2)
    (proj : ∀ n, 2 ≤ n → Triples.Projection n)
    (law : BlockLaw) (four : FourthEstimate γ a m) : ColdTriples γ a m := by
  obtain ⟨C,hC,hfour⟩ := four
  refine ⟨128+96*C,by linarith,?_⟩
  intro b hp hl n hn f hf hs hb hd
  let D := (gasD γ b f).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hm := fourth_mean hn hf hb hγ hg (D:=C*D)
    (mul_nonneg (by linarith) hD) (hfour b hp hl n hn f hf hs hb hd)
  refine ⟨?_,?_,?_⟩
  · rw [field_cost (exterior_energy hn) (proj n hn) hf hb (by norm_num : (0:ℝ) ≤ 2)]
    have hN : 0 < Count n := by unfold Count; positivity
    have hscale : 0 ≤ 48*Count n^(1-γ/2) := by positivity
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hm hscale) ?_)
    · rw [← integral_const_mul]
      apply integral_mono_ae (triple_field_int hf hb (by norm_num : (0:ℝ) ≤ 2))
        ((mean_int hf hb hγ).const_mul _)
      filter_upwards [gas_shell n, entropyField_nonneg hf hb] with x hx hx'
      rw [show (2:ℝ)/2 = 1 by norm_num, rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mean_control x hx.1 hx.2 hγ hg) hx'
    · change _ ≤ (128+96*C)*Count n^(1-γ/2)*D
      linarith only [mul_nonneg (rpow_nonneg hN.le (1-γ/2)) hD]
  · intro K hK hcap
    rw [field_cost (exterior_energy hn) (proj n hn) hf hb hγ]
    refine (cold_error law hn hf hK hcap hγ hg).trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    calc
      _ = (4 / coldRadius K ^ 2 * (2*C))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cold_constant hC hK) hD
  · intro hzero
    subst γ
    rw [field_cost (exterior_energy hn) (proj n hn) hf hb (by norm_num : (0:ℝ) ≤ 0)]
    simp only [mean_zero, zero_div, rpow_zero, one_mul] at hm ⊢
    refine hm.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hD

end KacRelaxation
