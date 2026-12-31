-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static
public import KacRelaxation.Steps

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem order_of_triples {γ a m : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hw : WeightedTriples) (hc : ColdTriples γ a m) (hf : FewParticles γ a m) :
    OrderLower γ a m := by
  obtain ⟨Cw, hw1, hw'⟩ := hw
  obtain ⟨Cc, hc1, hc'⟩ := hc
  obtain ⟨Cf, hf1, hf'⟩ := hf
  have hw0 : 0 < Cw := lt_of_lt_of_le zero_lt_one hw1
  have hc0 : 0 < Cc := lt_of_lt_of_le zero_lt_one hc1
  have hf0 : 0 < Cf := lt_of_lt_of_le zero_lt_one hf1
  let C : ℝ := Cw * Cc + Cf
  have hC : 0 < C := add_pos (mul_pos hw0 hc0) hf0
  have hwc : Cw * Cc ≤ C := le_add_of_nonneg_right hf0.le
  have hfc : Cf ≤ C := le_add_of_nonneg_left (mul_pos hw0 hc0).le
  refine ⟨1 / C, one_div_pos.mpr hC, ?_⟩
  intro b hb hl n F hF hs hB
  by_cases hD : gasD γ b F = ∞
  · rw [hD]
    exact le_top
  have hN : 1 ≤ Count n := by
    unfold Count
    exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hN0 : 0 ≤ Count n := zero_le_one.trans hN
  have hp : 1 ≤ Count n ^ (1 - γ / 2) :=
    Real.one_le_rpow hN (by linarith only [hγ'])
  have hp0 : 0 < Count n ^ (1 - γ / 2) :=
    lt_of_lt_of_le zero_lt_one hp
  have hd0 : 0 ≤ (gasD γ b F).toReal := ENNReal.toReal_nonneg
  have hbound :
      h (πN n) F ≤ C * Count n ^ (1 - γ / 2) * (gasD γ b F).toReal := by
    by_cases hn : 2 ≤ n
    · have ht := (hc' b hb hl n hn F hF hs hB hD).1
      calc
        h (πN n) F ≤ Cw * tripleCost 2 F := hw' n hn F hF hs hB
        _ ≤ Cw * (Cc * Count n ^ (1 - γ / 2) * (gasD γ b F).toReal) :=
          mul_le_mul_of_nonneg_left ht hw0.le
        _ = Cw * Cc * Count n ^ (1 - γ / 2) * (gasD γ b F).toReal := by
          simp only [mul_assoc]
        _ ≤ C * Count n ^ (1 - γ / 2) * (gasD γ b F).toReal :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwc hp0.le) hd0
    · have hn' : n ≤ 1 := by omega
      calc
        h (πN n) F ≤ Cf * (gasD γ b F).toReal :=
          hf' b hb hl n hn' F hF hs hB hD
        _ ≤ C * (gasD γ b F).toReal :=
          mul_le_mul_of_nonneg_right hfc hd0
        _ ≤ C * Count n ^ (1 - γ / 2) * (gasD γ b F).toReal :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hp) hd0
  have hreal :
      1 / C * Count n ^ (γ / 2 - 1) * h (πN n) F ≤ (gasD γ b F).toReal := by
    rw [show γ / 2 - 1 = -(1 - γ / 2) by ring, Real.rpow_neg hN0,
      one_div, mul_assoc, inv_mul_le_iff₀ hC, inv_mul_le_iff₀ hp0,
      mul_left_comm, ← mul_assoc]
    exact hbound
  calc
    ENNReal.ofReal (1 / C * Count n ^ (γ / 2 - 1) * h (πN n) F) ≤
        ENNReal.ofReal (gasD γ b F).toReal :=
      ENNReal.ofReal_le_ofReal hreal
    _ = gasD γ b F := ENNReal.ofReal_toReal hD

end KacRelaxation
