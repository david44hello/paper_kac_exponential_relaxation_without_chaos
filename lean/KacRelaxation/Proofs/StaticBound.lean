-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static
public import KacRelaxation.Steps

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma static_tail_nonneg {n : ℕ} {F : Gas n → ℝ}
    (hF : Density (πN n) F) (s : ℝ) :
    0 ≤ tailEnergy (πN n) F s := by
  unfold tailEnergy
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae hF.nonneg] with v hv
  exact mul_nonneg (sq_nonneg _) hv

private lemma static_order_estimate {γ c N L u D : ℝ}
    (hγ' : γ ≤ 1) (hc : 0 < c) (hN : 0 < N) (hNL : N ≤ L)
    (hD : 0 ≤ D) (ho : c * N ^ (γ/2-1) * u ≤ D) :
    u ≤ (1 / c) * L ^ (1-γ/2) * D := by
  have hp : 0 < N ^ (1-γ/2) := Real.rpow_pos_of_pos hN _
  have hinv : N ^ (γ/2-1) = (N ^ (1-γ/2))⁻¹ := by
    rw [show γ/2-1 = -(1-γ/2) by ring, Real.rpow_neg hN.le]
  have hpow : N ^ (1-γ/2) ≤ L ^ (1-γ/2) :=
    Real.rpow_le_rpow hN.le hNL (by linarith)
  calc
    u = (c⁻¹ * c) * (N ^ (1-γ/2) * (N ^ (1-γ/2))⁻¹) * u := by
      rw [inv_mul_cancel₀ hc.ne', mul_inv_cancel₀ hp.ne', one_mul, one_mul]
    _ = (1 / c) * N ^ (1-γ/2) * (c * N ^ (γ/2-1) * u) := by
      rw [hinv, one_div]
      ring
    _ ≤ (1 / c) * N ^ (1-γ/2) * D :=
      mul_le_mul_of_nonneg_left ho (by positivity)
    _ ≤ (1 / c) * L ^ (1-γ/2) * D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hD

private lemma static_factor_ge {γ C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    C ≤ costFactor γ C K := by
  unfold costFactor
  split
  · exact le_rfl
  · calc
      C ≤ C * (1+K) + 1 := by nlinarith [mul_nonneg hC hK]
      _ ≤ exp (C * (1+K)) := Real.add_one_le_exp _

private lemma static_absorb {γ A B C K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hprod : A * B ≤ C) (hsum : A + B ≤ C) :
    A * costFactor γ B K ≤ costFactor γ C K := by
  unfold costFactor
  by_cases hz : γ = 0
  · simp only [if_pos hz]
    exact hprod
  · simp only [if_neg hz]
    calc
      A * exp (B * (1+K)) ≤ exp A * exp (B * (1+K)) :=
        mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le
      _ = exp (A + B * (1+K)) := (Real.exp_add _ _).symm
      _ ≤ exp (C * (1+K)) := by
        apply Real.exp_le_exp.mpr
        calc
          A + B * (1+K) ≤ (A+B) * (1+K) := by
            nlinarith [mul_nonneg hA hK]
          _ ≤ C * (1+K) :=
            mul_le_mul_of_nonneg_right hsum (by positivity)

private lemma static_combine {γ A B C K P D T E X : ℝ}
    (hA : 0 ≤ A) (hAC : A ≤ C)
    (hcoef : A * costFactor γ B K ≤ costFactor γ C K)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hE : 0 ≤ E) (hX : X ≤ costFactor γ B K * D + E) :
    A * P * X + A * (1+K) * T ≤
      costFactor γ C K * P * D + C * P * E + C * (1+K) * T := by
  have hK' : 0 ≤ 1 + K := by positivity
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAC hK') hT)
  calc
    A * P * X ≤ A * P * (costFactor γ B K * D + E) :=
      mul_le_mul_of_nonneg_left hX (mul_nonneg hA hP)
    _ = (A * costFactor γ B K) * P * D + A * P * E := by ring
    _ ≤ costFactor γ C K * P * D + C * P * E :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP) hD)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hP) hE)

theorem static_of_linear {γ a m : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hlinear : GasLinear γ) (hc : ColdTriples γ a m) (ho : OrderLower γ a m) :
    Static γ a m := by
  obtain ⟨A, hA, hlin⟩ := hlinear
  obtain ⟨B, hB, hcold⟩ := hc
  obtain ⟨c, hcpos, horder⟩ := ho
  let C : ℝ := 1 + A * B + A + B + 1 / c
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hprod0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have hinv0 : 0 ≤ 1 / c := by positivity
  have hconst : 1 ≤ C ∧ A ≤ C ∧ A * B ≤ C ∧ A + B ≤ C ∧ 1 / c ≤ C := by
    dsimp only [C]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hA0, hB0, hprod0, hinv0]
  obtain ⟨hC, hAC, hprod, hsum, hinv⟩ := hconst
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  refine ⟨C, hC, ?_⟩
  intro b hb hlower n F K L hK hL hF hsym hcap hD
  have hbd : Bdd (πN n) F := ⟨exp (K * Count n), hcap⟩
  have hD0 : 0 ≤ (gasD γ b F).toReal := ENNReal.toReal_nonneg
  have hT : 0 ≤ tailEnergy (πN n) F (L/3) := static_tail_nonneg hF _
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hP : 0 ≤ L ^ (1-γ/2) := Real.rpow_nonneg hL0 _
  have hE : 0 ≤ exp (-L) := (Real.exp_pos _).le
  have hK' : 0 ≤ 1 + K := by positivity
  by_cases hn : Count n ≤ L
  · have hN : 0 < Count n := by
      unfold Count
      positivity
    have hu : c * Count n ^ (γ/2-1) * h (πN n) F ≤
        (gasD γ b F).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hD).mp
        (horder b hb hlower n F hF hsym hbd)
    have hfac : 1 / c ≤ costFactor γ C K :=
      hinv.trans (static_factor_ge hC0 hK)
    calc
      h (πN n) F ≤ (1 / c) * L ^ (1-γ/2) * (gasD γ b F).toReal :=
        static_order_estimate hγ' hcpos hN hn hD0 hu
      _ ≤ costFactor γ C K * L ^ (1-γ/2) * (gasD γ b F).toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hP) hD0
      _ ≤ costFactor γ C K * L ^ (1-γ/2) * (gasD γ b F).toReal +
          C * L ^ (1-γ/2) * exp (-L) :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC0 hP) hE)
      _ ≤ costFactor γ C K * L ^ (1-γ/2) * (gasD γ b F).toReal +
          C * L ^ (1-γ/2) * exp (-L) +
          C * (1+K) * tailEnergy (πN n) F (L/3) :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC0 hK') hT)
  · have hLN : L < Count n := lt_of_not_ge hn
    have hn2 : 2 ≤ n := by
      have h48 : (48 : ℝ) < ((n + 2 : ℕ) : ℝ) := hL.trans_lt hLN
      have hnat : 48 < n + 2 := by exact_mod_cast h48
      omega
    obtain ⟨_, hgeneral, hmaxwell⟩ :=
      hcold b hb hlower n hn2 F hF hsym hbd hD
    have htriple : tripleCost γ F ≤
        costFactor γ B K * (gasD γ b F).toReal + exp (-L) := by
      by_cases hz : γ = 0
      · rw [costFactor, if_pos hz]
        calc
          tripleCost γ F = tripleCost 0 F := by rw [hz]
          _ ≤ B * (gasD γ b F).toReal := hmaxwell hz
          _ ≤ B * (gasD γ b F).toReal + exp (-L) :=
            le_add_of_nonneg_right hE
      · rw [costFactor, if_neg hz]
        exact (hgeneral K hK hcap).trans
          (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg hLN.le)))
    have hcoef : A * costFactor γ B K ≤ costFactor γ C K :=
      static_absorb hA0 hK hprod hsum
    exact (hlin n hn2 F K L hK hL hF hsym hcap).trans
      (static_combine hA0 hAC hcoef hK hP hD0 hT hE htriple)

end KacRelaxation
