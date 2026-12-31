-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.PowerExp
public import KacRelaxation.Proofs.HardMoment
public import KacRelaxation.Proofs.ExpTail
public import KacRelaxation.Proofs.Interpolate
public import KacRelaxation.Proofs.Tail
public import KacRelaxation.Proofs.EnergyMoment
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma hard_power_finish {γ δ B K c B₀ A u M : ℝ} {D : ℝ≥0∞}
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hD : D ≠ ∞)
    (hinterp : c * u ^ (1+δ) / (A * (B₀ * ((1+K) * M)) ^ δ) ≤ D.toReal)
    (habs : exp (-B*(1+K)) ≤ (c / B₀ ^ δ) / (A * (1+K) ^ δ) ∧
      (γ = 0 → B⁻¹ ≤ (c / B₀ ^ δ) / A)) :
    ENNReal.ofReal (exp (-B*(1+K)) * u ^ (1+δ) / M ^ δ) ≤ D ∧
    (γ = 0 → ENNReal.ofReal (B⁻¹ * u ^ (1+δ) / ((1+K) * M) ^ δ) ≤ D) := by
  have h1K : 0 ≤ 1 + K := add_nonneg zero_le_one hK
  have hKM : 0 ≤ (1+K) * M := mul_nonneg h1K hM
  have hpow : 0 ≤ u ^ (1+δ) := Real.rpow_nonneg hu _
  rw [Real.mul_rpow hB₀ hKM] at hinterp
  have hbase : (c / B₀ ^ δ) * u ^ (1+δ) / (A * ((1+K) * M) ^ δ) ≤
      D.toReal := by
    refine le_trans (le_of_eq ?_) hinterp
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← ENNReal.ofReal_toReal hD]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ hbase
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right habs.1 hpow) (Real.rpow_nonneg hM δ)) ?_
    apply le_of_eq
    rw [Real.mul_rpow h1K hM]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro hγ
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ hbase
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (habs.2 hγ) hpow) (Real.rpow_nonneg hKM δ)) ?_
    apply le_of_eq
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem hard_power_of_static {γ k a m : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hk : 1 < k) (hs : Static γ a m)
    (hprob : ∀ n, IsProbabilityMeasure (πN n))
    (hshell : ∀ n, ∀ᵐ v ∂πN n, energy v = 3 * Count n)
    (hperm : ∀ n (e : Equiv.Perm (Idx n)), MeasurePreserving (fun v : Gas n => v ∘ e) (πN n) (πN n)) :
    HardPower γ k a m := by
  have hp : 0 < 1 - γ / 2 := by linarith
  have hq : 0 < k - 1 := sub_pos.mpr hk
  obtain ⟨C, B₀, hC, hB₀, htail⟩ :=
    polynomial_tail_bound hγ hγ' hk hs (exp_power_tail hp.le hq) hshell hperm
  obtain ⟨c, hc, hinterp⟩ :=
    interpolate_power (L₀ := 48) hp.le hq (by norm_num)
  let δ := (1-γ/2)/(k-1)
  have hδ : 0 < δ := div_pos hp hq
  have hB₀pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
  have hc' : 0 < c / B₀ ^ δ :=
    div_pos hc (Real.rpow_pos_of_pos hB₀pos _)
  obtain ⟨B, hB, habs⟩ := absorb_coefficient (γ := γ) hδ hc' hC
  refine ⟨B, hB, ?_⟩
  intro b hb hlower n F K hK hf hsym hcap
  by_cases hD : gasD γ b F = ∞
  · simp [hD]
  letI := hprob n
  have hcount : 0 ≤ Count n := by
    unfold Count
    positivity
  have hu : 0 ≤ h (πN n) F :=
    div_nonneg (H_nonneg hf) hcount
  have hM : 1 ≤ moment (πN n) F k :=
    moment_lower hf hsym (hperm n) (hshell n) (by linarith only [hcount]) hk
  have hMpos : 0 < moment (πN n) F k := lt_of_lt_of_le zero_lt_one hM
  have h1K : 0 < 1 + K := by positivity
  have hKM : 0 < (1+K) * moment (πN n) F k := mul_pos h1K hMpos
  have hA : 0 < costFactor γ C K := by
    unfold costFactor
    split
    · exact lt_of_lt_of_le zero_lt_one hC
    · exact Real.exp_pos _
  have hbound : h (πN n) F ≤ B₀ * ((1+K) * moment (πN n) F k) := by
    calc
      h (πN n) F ≤ K := entropy_cap hf hcap
      _ ≤ 1 + K := le_add_of_nonneg_left zero_le_one
      _ ≤ (1+K) * moment (πN n) F k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hM h1K.le
      _ ≤ B₀ * ((1+K) * moment (πN n) F k) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hB₀ hKM.le
  have hprod := hinterp (h (πN n) F) (gasD γ b F).toReal
    (costFactor γ C K) (B₀ * ((1+K) * moment (πN n) F k))
    hu ENNReal.toReal_nonneg hA (mul_pos hB₀pos hKM) hbound
    (fun L hL => htail b hb hlower n F K L hK hL hf hsym hcap hD)
  exact hard_power_finish (γ := γ) (δ := δ) (B := B)
    hK hu hMpos.le hB₀pos.le hD hprod (habs K hK)

end KacRelaxation
