-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedJumps

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open InnerProductGeometry

theorem pair_integral (h : CollisionGeometry) (γ : ℝ) (hb : Angular b)
    (hf : Measurable f) (hs : Symmetric (πN n) f) (e : Equiv.Perm (Idx n)) :
    (∫⁻ x, pairCharge γ b (e 0) (e 1) f x ∂πN n) = gasD γ b f * 4 := by
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  let _ := angle_probability
  have hp := gas_permute e
  have he := lintegral_map (μ:=πN n) (charge_meas γ hb hf 0 1) hp.measurable
  rw [hp.map_eq] at he
  rw [gasD, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  refine Eq.trans ?_ he.symm
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (both_gas_states h (e.injective.ne h01) (hs e))]
    with x hx
  apply lintegral_congr_ae
  filter_upwards [hx] with u hu
  simp only [Function.comp_apply, change_perm e 0 1 h01, hu.1, hu.2]

theorem jump_integral (h : CollisionGeometry) (γ : ℝ) (hb : Angular b)
    (hf : Measurable f) (hs : Symmetric (πN n) f) :
    production (πN n) (jumps n γ b) f =
      Fintype.card (Equiv.Perm (Idx n)) * (gasD γ b f * 4) := by
  unfold production
  rw [jumps_cost γ hb hf, lintegral_finsetSum _ (fun e _ => charge_meas γ hb hf _ _)]
  simp_rw [pair_integral h γ hb hf hs]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma gasD_base (γ : ℝ) (hb : Angular b) (hl : Lower b a m) (f : Gas n → ℝ) :
    gasD γ (base a m) f ≤ gasD γ b f := by
  unfold gasD
  apply ENNReal.div_le_div_right
  refine lintegral_mono (fun x => lintegral_mono (fun u => ?_))
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (base_le hb hl ⟨angle_nonneg ..,angle_le_pi ..⟩)
      (rpow_nonneg (norm_nonneg _) _))) _

theorem jump_control (h : CollisionGeometry) (γ : ℝ) (hb : Angular b)
    (hl : Lower b a m) (hn : n ≤ 2) (hf : Measurable f) (hs : Symmetric (πN n) f) :
    production (πN n) (jumps n γ (base a m)) f ≤ 96 * gasD γ b f := by
  rw [jump_integral h γ (base_angular a hl.2.2.1) hf hs, Fintype.card_perm,
    Fintype.card_fin]
  have hN : (↑(n+2).factorial : ℝ≥0∞) ≤ 24 := by interval_cases n <;> norm_num [Nat.factorial]
  calc
    _ ≤ 24 * (gasD γ (base a m) f * 4) := mul_le_mul_left hN _
    _ = 96 * gasD γ (base a m) f := by ring
    _ ≤ _ := mul_le_mul_right (gasD_base γ hb hl f) _

end Shell

end KacRelaxation
