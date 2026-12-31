-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedCap
public import KacRelaxation.Proofs.Frequency

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open InnerProductGeometry

lemma cap_rate_le (γ : ℝ) (hb : Angular b) (hl : Lower b a m) (v w u : V) :
    rate γ (capPair a m) v w u ≤ rate γ b v w u + rate γ b v w (-u) := by
  have h1 := lobe_le hb hl (θ:=angle (v-w) u) ⟨angle_nonneg .., angle_le_pi ..⟩
  have h2 := lobe_le hb hl (θ:=angle (v-w) (-u)) ⟨angle_nonneg .., angle_le_pi ..⟩
  rw [angle_neg_right] at h2
  rw [rate,rate,rate,angle_neg_right,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (rpow_nonneg (norm_nonneg _) _)

lemma cap_charge_le (h : CollisionGeometry) (γ : ℝ) (hb : Angular b) (hl : Lower b a m)
    (hf : Measurable f) (hs : Symmetric (πN n) f) (i j : Idx n) (hij : i ≠ j) :
    ∀ᵐ x ∂πN n, pairCharge γ (capPair a m) i j f x ≤ 2 * pairCharge γ b i j f x := by
  let _ := angle_probability
  filter_upwards [Measure.ae_ae_of_ae_prod (both_gas_states h hij (hs (Equiv.swap i j)))]
    with x hx
  let G := fun u => ENNReal.ofReal (rate γ b (x i) (x j) u) * diss (f (changePair i j x u)) (f x)
  have hm : Measurable G := (rate_meas i j γ hb x).mul
    (diss_measurable (hf.comp (change_meas i j x)) measurable_const)
  have hn : (∫⁻ u, G u ∂angular) = ∫⁻ u, G (-u) ∂angular := by
    have hneg := angular_isometry (LinearIsometryEquiv.neg ℝ (E := V))
    have hmap := lintegral_map (μ:=angular) hm hneg.measurable
    rw [hneg.map_eq] at hmap
    exact hmap
  change _ ≤ 2 * ∫⁻ u, G u ∂angular
  rw [two_mul]
  conv_rhs => rhs; rw [hn]
  rw [← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [hx] with u hu
  dsimp only [G]
  rw [change_swap_neg i j hij, hu.2, ← add_mul,
    ← ENNReal.ofReal_add (rate_nonneg hb γ _ _ _) (rate_nonneg hb γ _ _ _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (cap_rate_le γ hb hl _ _ _)) _

lemma cap_control (h : CollisionGeometry) (γ : ℝ) (hb : Angular b) (hl : Lower b a m)
    (hn : n ≤ 2) (hf : Measurable f) (hs : Symmetric (πN n) f) :
    production (πN n) (jumps n γ (capPair a m)) f ≤ 192 * gasD γ b f := by
  have hN : (Fintype.card (Equiv.Perm (Idx n)) : ℝ≥0∞) ≤ 24 := by
    rw [Fintype.card_perm,Fintype.card_fin]
    interval_cases n <;> norm_num [Nat.factorial]
  have hle : gasD γ (capPair a m) f * 4 ≤ 2 * (gasD γ b f * 4) := by
    rw [gasD,gasD, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    change (∫⁻ x, pairCharge γ (capPair a m) 0 1 f x ∂πN n) ≤
      2 * (∫⁻ x, pairCharge γ b 0 1 f x ∂πN n)
    rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    exact lintegral_mono_ae (cap_charge_le h γ hb hl hf hs 0 1 Fin.zero_ne_one)
  rw [jump_integral h γ (cap_angular a m) hf hs]
  exact (mul_le_mul' hN hle).trans (by exact le_of_eq (by ring))

end Shell

end KacRelaxation
