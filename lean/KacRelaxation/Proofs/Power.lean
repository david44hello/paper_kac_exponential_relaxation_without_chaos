-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.Interpolate
public import KacRelaxation.Proofs.Tail
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.EnergyMoment
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma power_tail_bound {n : ℕ} {F : Walk n → ℝ} {k C K L : ℝ}
    (hf : Density (σ n) F) (hk : 1 < k) (hC : 0 < C)
    (hK : 0 ≤ K) (hL : 0 < L) (hm : 0 < moment (σ n) F k) :
    C * (1 + K) * tailEnergy (σ n) F (L / 2) ≤
      (1 + C * (2 : ℝ) ^ (k - 1)) * ((1 + K) * moment (σ n) F k) *
        L ^ (-(k - 1)) := by
  calc
    _ ≤ C * (1 + K) * (moment (σ n) F k * (L / 2) ^ (-(k - 1))) :=
      mul_le_mul_of_nonneg_left
        (moment_tail hf (walk_shell n) hk (by positivity)) (by positivity)
    _ = (C * (2 : ℝ) ^ (k - 1)) * ((1 + K) * moment (σ n) F k) *
        L ^ (-(k - 1)) := by
      rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_left zero_le_one

private lemma power_linear_real {x a b t : ℝ} {D : ℝ≥0∞}
    (hD : D ≠ ∞) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≤ b)
    (hl : ENNReal.ofReal x ≤ ENNReal.ofReal a * D + ENNReal.ofReal t) :
    x ≤ a * D.toReal + b := by
  have hd : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ha hd) hb)).mp
  rw [ENNReal.ofReal_add (mul_nonneg ha hd) hb, ENNReal.ofReal_mul ha,
    ENNReal.ofReal_toReal hD]
  exact hl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ht))

theorem cor_allk {k : ℝ} (hk : 1 < k) (linear : WalkLinear)
    (two : ∀ F : Walk 0 → ℝ, Density (σ 0) F → Symmetric (σ 0) F → Bdd (σ 0) F →
      ENNReal.ofReal (2 * h (σ 0) F) ≤ walkD F) : WalkPower k := by
  obtain ⟨C, hC, hlinear⟩ := linear
  obtain ⟨c, hc, hinterp⟩ :=
    interpolate_power (p := 1) (q := k - 1) (L₀ := 8)
      (by norm_num) (sub_pos.mpr hk) (by norm_num)
  let B₀ : ℝ := 1 + C * (2 : ℝ) ^ (k - 1)
  have hB₀ : 1 ≤ B₀ := by
    unfold B₀
    exact le_add_of_nonneg_right (by positivity)
  have hB₀pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
  refine ⟨c / (7 * B₀ ^ (1 / (k - 1))), by positivity, ?_⟩
  intro n F K hK hf hs hcap
  letI := walk_probability n
  have hh : 0 ≤ h (σ n) F := by
    unfold h
    exact div_nonneg (H_nonneg hf) (by unfold Count; positivity)
  have hhK : h (σ n) F ≤ K := entropy_cap hf hcap
  have hm : 1 ≤ moment (σ n) F k :=
    moment_lower hf hs (walk_permute (n := n)) (walk_shell n) le_rfl hk
  have hmpos : 0 < moment (σ n) F k := lt_of_lt_of_le zero_lt_one hm
  by_cases hD : walkD F = ∞
  · simp [hD]
  have hd : 0 ≤ (walkD F).toReal := ENNReal.toReal_nonneg
  let T : ℝ := (1 + K) * moment (σ n) F k
  have hT : 0 < T := by
    unfold T
    positivity
  have hKT : K ≤ T := by
    calc
      K ≤ 1 + K := le_add_of_nonneg_left zero_le_one
      _ ≤ (1 + K) * moment (σ n) F k :=
        le_mul_of_one_le_right (by positivity) hm
  have hB : 0 < B₀ * T := mul_pos hB₀pos hT
  have hhB : h (σ n) F ≤ B₀ * T :=
    hhK.trans (hKT.trans (le_mul_of_one_le_left hT.le hB₀))
  have hbound : ∀ L : ℝ, 8 ≤ L →
      h (σ n) F ≤ 7 * L ^ (1 : ℝ) * (walkD F).toReal +
        (B₀ * T) * L ^ (-(k - 1)) := by
    intro L hL
    have hLpos : 0 < L := by linarith
    have hb : 0 ≤ B₀ * T * L ^ (-(k - 1)) := by positivity
    rw [Real.rpow_one]
    by_cases hn : n = 0
    · have htwo : ENNReal.ofReal (2 * h (σ n) F) ≤ walkD F := by
        subst n
        exact two F hf hs ⟨Real.exp (K * Count 0), hcap⟩
      have htwo' := ENNReal.toReal_mono hD htwo
      rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh)] at htwo'
      calc
        h (σ n) F ≤ (walkD F).toReal := by linarith only [hh, htwo']
        _ ≤ 7 * L * (walkD F).toReal :=
          le_mul_of_one_le_left hd (by linarith only [hL])
        _ ≤ _ := le_add_of_nonneg_right hb
    · have hl := hlinear n (by omega) F K L hK hL hf hs hcap
      have ht : C * (1 + K) * tailEnergy (σ n) F (L / 2) ≤
          B₀ * T * L ^ (-(k - 1)) :=
        power_tail_bound hf hk hC hK hLpos hmpos
      exact power_linear_real hD (by positivity) hb ht hl
  have hi := hinterp (h (σ n) F) (walkD F).toReal 7 (B₀ * T)
    hh hd (by norm_num) hB hhB hbound
  rw [Real.mul_rpow hB₀pos.le hT.le] at hi
  have hfinal :
      c / (7 * B₀ ^ (1 / (k - 1))) * h (σ n) F ^ (1 + 1 / (k - 1)) /
        T ^ (1 / (k - 1)) ≤ (walkD F).toReal := by
    calc
      _ = c * h (σ n) F ^ (1 + 1 / (k - 1)) /
          (7 * (B₀ ^ (1 / (k - 1)) * T ^ (1 / (k - 1)))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := hi
  exact (ENNReal.ofReal_le_ofReal hfinal).trans (ENNReal.ofReal_toReal hD).le

end KacRelaxation
