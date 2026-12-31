-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma stretched_log_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z / 2 ≤ log (1 + z) := by
  have hu : 0 < 1 + z := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog
  have hi : (1 + z)⁻¹ ≤ 1 - z / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hu]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  linarith

private lemma stretched_iterate {h : ℝ → ℝ} {t d z : ℝ} {n : ℕ}
    (ht : 0 < h t) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hnd : (n : ℝ) * d = t)
    (grow : ∀ s u : ℝ, 0 ≤ s → u - s = d → h t ≤ h u →
      h u * (1 + z) ≤ h s) :
    h t * (1 + z) ^ n ≤ h 0 := by
  have h1z : 1 ≤ 1 + z := by linarith
  have haux : ∀ k : ℕ, k ≤ n →
      h t * (1 + z) ^ k ≤ h (t - (k : ℝ) * d) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hpow : 1 ≤ (1 + z) ^ k := one_le_pow₀ h1z
      have htu : h t ≤ h (t - (k : ℝ) * d) :=
        (le_mul_of_one_le_right ht.le hpow).trans hprev
      have hkn : (k.succ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hk
      have hs : 0 ≤ t - (k.succ : ℝ) * d := by
        apply sub_nonneg.mpr
        exact (mul_le_mul_of_nonneg_right hkn hd).trans hnd.le
      have hdiff :
          (t - (k : ℝ) * d) - (t - (k.succ : ℝ) * d) = d := by
        rw [Nat.cast_succ]
        ring
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hprev (by linarith : 0 ≤ 1 + z)).trans
        (grow _ _ hs hdiff htu)
  simpa only [hnd, sub_self] using haux n le_rfl

theorem stretched_decay {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {h : ℝ → ℝ} {B a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hb : ∀ t, 0 ≤ t → 0 ≤ h t ∧ h t ≤ B / exp 1)
    (step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < h t →
       h t * (1 + a * (t-s) / (log (B / h t)) ^ (1/p - 1)) ≤ h s) :
    ∀ t, 0 ≤ t → h t ≤ B * exp (-((a*t/2) ^ p)) := by
  intro t ht
  by_cases hzero : h t ≤ 0
  · exact hzero.trans (mul_pos hB (Real.exp_pos _)).le
  have htpos : 0 < h t := lt_of_not_ge hzero
  have hloglo (s : ℝ) (hs : 0 ≤ s) (hhs : 0 < h s) :
      1 ≤ log (B / h s) := by
    have hsmall := (le_div_iff₀ (Real.exp_pos 1)).mp (hb s hs).2
    have hr : exp 1 ≤ B / h s := by
      apply (le_div_iff₀ hhs).mpr
      rw [mul_comm]
      exact hsmall
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
  let L := log (B / h t)
  have hL1 : 1 ≤ L := hloglo t ht htpos
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let q : ℝ := 1 / p - 1
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hp).mpr
    simpa using hp'
  let D := L ^ q
  have hD : 0 < D := Real.rpow_pos_of_pos hL q
  obtain ⟨n, hn⟩ := exists_nat_gt (a * t / D)
  have hnpos : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg ha.le ht) hD.le) hn
  let d := t / (n : ℝ)
  have hd : 0 ≤ d := div_nonneg ht hnpos.le
  have hnd : (n : ℝ) * d = t := by
    change (n : ℝ) * (t / (n : ℝ)) = t
    rw [mul_comm, div_mul_cancel₀ _ hnpos.ne']
  let z := a * d / D
  have hz : 0 ≤ z := div_nonneg (mul_nonneg ha.le hd) hD.le
  have hnz : (n : ℝ) * z = a * t / D := by
    change (n : ℝ) * (a * d / D) = a * t / D
    rw [← mul_div_assoc, mul_left_comm, hnd]
  have hz1 : z ≤ 1 := by
    apply le_of_mul_le_mul_left _ hnpos
    rw [hnz, mul_one]
    exact hn.le
  have hgrow : ∀ s u : ℝ, 0 ≤ s → u - s = d → h t ≤ h u →
      h u * (1 + z) ≤ h s := by
    intro s u hs hdiff htu
    have hsu : s ≤ u := by linarith only [hd, hdiff]
    have hu : 0 ≤ u := hs.trans hsu
    have hhu : 0 < h u := htpos.trans_le htu
    have hlogu : log (B / h u) ≤ L :=
      Real.log_le_log (div_pos hB hhu)
        (div_le_div_of_nonneg_left hB.le htpos htu)
    have hlogpos : 0 < log (B / h u) :=
      lt_of_lt_of_le zero_lt_one (hloglo u hu hhu)
    have hden : (log (B / h u)) ^ q ≤ D :=
      Real.rpow_le_rpow hlogpos.le hlogu hq
    have hzle : z ≤ a * (u - s) / (log (B / h u)) ^ q := by
      rw [hdiff]
      exact div_le_div_of_nonneg_left (mul_nonneg ha.le hd)
        (Real.rpow_pos_of_pos hlogpos q) hden
    refine le_trans ?_ (step s u hs hsu hhu)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hzle) hhu.le
  have hiter : h t * (1 + z) ^ n ≤ h 0 :=
    stretched_iterate htpos hd hz hnd hgrow
  have hexp1 : 1 ≤ exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have htop : h 0 ≤ B :=
    (hb 0 le_rfl).2.trans (div_le_self hB.le hexp1)
  have hratio : (1 + z) ^ n ≤ B / h t := by
    apply (le_div_iff₀ htpos).mpr
    rw [mul_comm]
    exact hiter.trans htop
  have hlogpow : (n : ℝ) * log (1 + z) ≤ L := by
    have haux := Real.log_le_log
      (pow_pos (by linarith : 0 < 1 + z) n) hratio
    rw [Real.log_pow] at haux
    exact haux
  have hbound : a * t / 2 / D ≤ L := by
    calc
      a * t / 2 / D = (n : ℝ) * (z / 2) := by
        rw [← mul_div_assoc, hnz]
        ring
      _ ≤ (n : ℝ) * log (1 + z) :=
        mul_le_mul_of_nonneg_left (stretched_log_bound hz hz1) hnpos.le
      _ ≤ L := hlogpow
  have hpow : L * D = L ^ (1 / p) := by
    have heq : (1 : ℝ) + q = 1 / p := by
      dsimp only [q]
      ring
    have haux := Real.rpow_add hL 1 q
    rw [heq, Real.rpow_one] at haux
    exact haux.symm
  have hfinal : (a * t / 2) ^ p ≤ L := by
    have haux := Real.rpow_le_rpow
      (show 0 ≤ a * t / 2 by positivity)
      ((div_le_iff₀ hD).mp hbound) hp.le
    rw [hpow, ← Real.rpow_mul hL.le, div_mul_cancel₀ _ hp.ne',
      Real.rpow_one] at haux
    exact haux
  have hexp : exp ((a * t / 2) ^ p) ≤ B / h t := by
    have haux := Real.exp_le_exp.mpr hfinal
    change exp ((a * t / 2) ^ p) ≤ exp (log (B / h t)) at haux
    rwa [Real.exp_log (div_pos hB htpos)] at haux
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ htpos).mp hexp

end KacRelaxation
