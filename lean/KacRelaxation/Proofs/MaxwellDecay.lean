-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.EnergyMoment
public import KacRelaxation.Proofs.Polynomial
public import KacRelaxation.Proofs.Integrated

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma maxwell_coeff_rpow {x y p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    (x / y ^ (1 / p)) ^ (-p) = x ^ (-p) * y := by
  have hmul : (1 / p) * (-p) = (-1 : ℝ) := by
    rw [mul_neg, div_mul_cancel₀ _ hp.ne']
  rw [Real.div_rpow hx.le (Real.rpow_pos_of_pos hy (1 / p)).le,
    ← Real.rpow_mul hy.le, hmul, Real.rpow_neg hy.le, Real.rpow_one,
    div_inv_eq_mul]

theorem maxwell_from_power {k a m : ℝ} {b : Kernel}
    (hk : 2 ≤ k) (hb : Profile b) (hl : Lower b a m)
    (hprob : ∀ n, IsProbabilityMeasure (πN n))
    (hshell : ∀ n, ∀ᵐ v ∂πN n, energy v = 3 * Count n)
    (hperm : ∀ n (e : Equiv.Perm (Idx n)), MeasurePreserving (fun v : Gas n => v ∘ e) (πN n) (πN n))
    (power : HardPower 0 k a m) (entropy : GasEntropyLaw 0 b) (moments : MaxwellMoments b k) :
    MaxwellDecay b k := by
  have hk' : 1 < k := by linarith
  have hp : 0 < k - 1 := sub_pos.mpr hk'
  let δ : ℝ := 1 / (k - 1)
  have hδ : 0 < δ := div_pos zero_lt_one hp
  obtain ⟨C, hC, hpow⟩ := power
  obtain ⟨M, hM, hmom⟩ := moments
  obtain ⟨D, hD, hdec⟩ := power_time_decay hδ
  have hi : 0 < C⁻¹ := inv_pos.mpr hC
  have hc : 0 < (C⁻¹) ^ (-(k - 1)) := Real.rpow_pos_of_pos hi _
  refine ⟨D * (C⁻¹) ^ (-(k - 1)) * M, mul_pos (mul_pos hD hc) hM, ?_⟩
  intro n F K hK hF hcap t ht
  letI : IsProbabilityMeasure (πN n) := hprob n
  have hdens : ∀ r : ℝ, 0 ≤ r → Density (πN n) (F r) := by
    rcases hF with hcut | hlim
    · exact hcut.2.1.1
    · exact hlim.1
  obtain ⟨hprop, hdiss⟩ := entropy n F K hK hF hcap
  constructor
  · exact finite_of_bdd (hdens t ht.le)
      ⟨Real.exp (K * Count n), (hprop t ht.le).1⟩
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hn : ∀ r : ℝ, 0 ≤ r → 0 ≤ h (πN n) (F r) := by
    intro r hr
    exact div_nonneg (H_nonneg (hdens r hr)) hN.le
  have hmlo : ∀ r : ℝ, 0 ≤ r → 1 ≤ moment (πN n) (F r) k := by
    intro r hr
    exact moment_lower (n := n) (X := V) (hdens r hr) (hprop r hr).2
      (hperm n) (hshell n) (by linarith only [hN]) hk'
  have hK' : 0 < 1 + K := add_pos_of_pos_of_nonneg zero_lt_one hK
  have hm0 : 0 < moment (πN n) (F 0) k :=
    lt_of_lt_of_le zero_lt_one (hmlo 0 le_rfl)
  let B : ℝ := (1 + K) * M * moment (πN n) (F 0) k
  have hB : 0 < B := mul_pos (mul_pos hK' hM) hm0
  let A : ℝ := C⁻¹ / B ^ δ
  have hA : 0 < A := div_pos hi (Real.rpow_pos_of_pos hB δ)
  have hprod : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (A * h (πN n) (F r) ^ (1 + δ)) ≤ gasD 0 b (F r) := by
    intro r hr
    obtain ⟨hrcap, hrsym⟩ := hprop r hr
    have hraw := (hpow b hb hl n (F r) K hK (hdens r hr) hrsym hrcap).2 rfl
    have hpr : ENNReal.ofReal (C⁻¹ * h (πN n) (F r) ^ (1 + δ) /
        ((1 + K) * moment (πN n) (F r) k) ^ δ) ≤ gasD 0 b (F r) := by
      simpa only [zero_div, sub_zero, δ] using hraw
    have hmr : 0 < moment (πN n) (F r) k :=
      lt_of_lt_of_le zero_lt_one (hmlo r hr)
    have hbase : 0 < (1 + K) * moment (πN n) (F r) k := mul_pos hK' hmr
    have hle : (1 + K) * moment (πN n) (F r) k ≤ B := by
      dsimp only [B]
      rw [mul_assoc (1 + K) M]
      exact mul_le_mul_of_nonneg_left (hmom n F hF r hr) hK'.le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpr
    change C⁻¹ / B ^ δ * h (πN n) (F r) ^ (1 + δ) ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hi.le (Real.rpow_nonneg (hn r hr) (1 + δ)))
      (Real.rpow_pos_of_pos hbase δ)
      (Real.rpow_le_rpow hbase.le hle hδ.le)
  have hstep := diss_power hdiss hn hA hδ hprod
  have hbound := hdec (fun r => h (πN n) (F r)) A hA hn hstep t ht
  have hd : 1 / δ = k - 1 := by
    simp [δ, one_div]
  have hcoeff : A ^ (-(k - 1)) = (C⁻¹) ^ (-(k - 1)) * B :=
    maxwell_coeff_rpow hi hB hp
  rw [hd, hcoeff] at hbound
  calc
    h (πN n) (F t) ≤ D * ((C⁻¹) ^ (-(k - 1)) * B) * t ^ (-(k - 1)) :=
      hbound
    _ = _ := by
      dsimp only [B]
      ring

end KacRelaxation
