-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.EnergyMoment
public import KacRelaxation.Proofs.Polynomial
public import KacRelaxation.Proofs.Integrated

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma walk_decay_coeff {c B p : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hp : 0 < p) :
    (c / B ^ (1 / p)) ^ (-p) = c ^ (-p) * B := by
  have he : 1 / p * (-p) = -1 := by
    rw [mul_neg, one_div, inv_mul_cancel₀ hp.ne']
  rw [Real.div_rpow hc.le (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hB.le, he, Real.rpow_neg hB.le, Real.rpow_one,
    div_inv_eq_mul]

theorem decay_from_power {k : ℝ} (hk : 1 < k)
    (power : WalkPower k) (entropy : WalkEntropyLaw) (moments : WalkMoments k) :
    WalkDecay k := by
  obtain ⟨c, hc, hpower⟩ := power
  obtain ⟨M, hM, hmom⟩ := moments
  let δ : ℝ := 1 / (k - 1)
  have hk' : 0 < k - 1 := sub_pos.mpr hk
  have hδ : 0 < δ := div_pos zero_lt_one hk'
  have hδinv : 1 / δ = k - 1 := by
    simp [δ, one_div]
  obtain ⟨C, hC, htime⟩ := power_time_decay hδ
  refine ⟨C * c ^ (-(k-1)) * M,
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos hc _)) hM, ?_⟩
  intro n F K hK hF hcap t ht
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  obtain ⟨hreg, hdiss⟩ := entropy n F K hK hF hcap
  have hdens : ∀ r : ℝ, 0 ≤ r → Density (σ n) (F r) := hF.1.1
  refine ⟨finite_of_bdd (hdens t ht.le)
    ⟨exp (K * Count n), (hreg t ht.le).1⟩, ?_⟩
  have hn : ∀ r : ℝ, 0 ≤ r → 0 ≤ h (σ n) (F r) := by
    intro r hr
    unfold h
    exact div_nonneg (H_nonneg (hdens r hr)) (by unfold Count; positivity)
  have hm : ∀ r : ℝ, 0 ≤ r → 0 < moment (σ n) (F r) k := by
    intro r hr
    exact lt_of_lt_of_le zero_lt_one
      (moment_lower (hdens r hr) (hreg r hr).2 (walk_permute (n := n))
        (walk_shell n) le_rfl hk)
  have hK' : 0 < 1 + K := add_pos_of_pos_of_nonneg zero_lt_one hK
  let B : ℝ := (1 + K) * (M * moment (σ n) (F 0) k)
  have hB : 0 < B := mul_pos hK' (mul_pos hM (hm 0 le_rfl))
  let a : ℝ := c / B ^ δ
  have ha : 0 < a := div_pos hc (Real.rpow_pos_of_pos hB δ)
  have hp : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (a * h (σ n) (F r) ^ (1 + δ)) ≤ walkD (F r) := by
    intro r hr
    have hbase : (1 + K) * moment (σ n) (F r) k ≤ B :=
      mul_le_mul_of_nonneg_left (hmom n F hF r hr (hreg r hr).2) hK'.le
    have hpos : 0 < (1 + K) * moment (σ n) (F r) k :=
      mul_pos hK' (hm r hr)
    refine le_trans ?_ (hpower n (F r) K hK (hdens r hr)
      (hreg r hr).2 (hreg r hr).1)
    apply ENNReal.ofReal_le_ofReal
    unfold a
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hc.le (Real.rpow_nonneg (hn r hr) _))
      (Real.rpow_pos_of_pos hpos δ)
      (Real.rpow_le_rpow hpos.le hbase hδ.le)
  have hdec := htime (fun r => h (σ n) (F r)) a ha hn
    (diss_power hdiss hn ha hδ hp) t ht
  have hcoeff : a ^ (-(k-1)) = c ^ (-(k-1)) * B :=
    walk_decay_coeff hc hB hk'
  rw [hδinv, hcoeff] at hdec
  refine le_trans hdec (le_of_eq ?_)
  unfold B
  ring

end KacRelaxation
