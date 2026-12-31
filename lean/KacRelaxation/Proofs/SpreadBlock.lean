-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Fourth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma blockEnergy_le_sum_sq {n : ℕ} (A : Finset (Idx n)) (x : Gas n) (c : V) :
    blockEnergy A x ≤ ∑ i ∈ A, ‖x i - c‖ ^ 2 := by
  by_cases hA : A.card = 0
  · rw [Finset.card_eq_zero] at hA
    rw [hA]
    simp [blockEnergy]
  · have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
    set m : V := blockMean A x
    have hsum_zero : ∑ i ∈ A, (x i - m) = 0 := by
      have hconst : ∑ _i ∈ A, m = (A.card : ℝ) • m := by
        calc ∑ _i ∈ A, m
            = ∑ _i ∈ A, (1 : ℝ) • m := by simp
          _ = (∑ _i ∈ A, (1 : ℝ)) • m := by rw [Finset.sum_smul]
          _ = (A.card : ℝ) • m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_sub_distrib, hconst]
      change ∑ i ∈ A, x i - (A.card : ℝ) • ((A.card : ℝ)⁻¹ • ∑ i ∈ A, x i) = 0
      rw [smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
    have hcross : ∑ i ∈ A, inner ℝ (x i - m) (c - m) = 0 := by
      rw [← sum_inner, hsum_zero, inner_zero_left]
    have hexpand : ∑ i ∈ A, ‖x i - c‖ ^ 2 =
        blockEnergy A x + ∑ i ∈ A, ‖c - m‖ ^ 2 := by
      calc ∑ i ∈ A, ‖x i - c‖ ^ 2
          = ∑ i ∈ A, ‖(x i - m) - (c - m)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsub : x i - c = (x i - m) - (c - m) := by abel
            rw [hsub]
        _ = ∑ i ∈ A, (‖x i - m‖ ^ 2 - 2 * inner ℝ (x i - m) (c - m) + ‖c - m‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_sub_sq_real]
        _ = (∑ i ∈ A, ‖x i - m‖ ^ 2) - 2 * (∑ i ∈ A, inner ℝ (x i - m) (c - m)) +
              ∑ i ∈ A, ‖c - m‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = blockEnergy A x + ∑ i ∈ A, ‖c - m‖ ^ 2 := by
            rw [hcross, mul_zero, sub_zero]
            rfl
    have hnonneg : 0 ≤ ∑ i ∈ A, ‖c - m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

theorem many_far {n : ℕ} (x : Gas n) {r : ℝ} (hr : 0 < r)
    (hc : ¬ compressed r x) :
    Count n / 2 ≤ ((Finset.univ.filter (fun i => r < ‖x i - tripleMean x‖)).card : ℝ) := by
  set far : Finset (Idx n) := Finset.univ.filter (fun i => r < ‖x i - tripleMean x‖)
  set near : Finset (Idx n) := Finset.univ.filter (fun i => ¬ r < ‖x i - tripleMean x‖)
  have htot : far.card + near.card = n + 2 := by
    dsimp only [far, near]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  by_contra hlt
  push_neg at hlt
  have hfar_lt : 2 * far.card < n + 2 := by
    have h2 : ((2 * far.card : ℕ) : ℝ) < Count n := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact Nat.cast_lt.mp h2
  have hnear_ge : (n + 2) / 2 ≤ near.card := by omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hnear_ge
  have hsum_le : ∑ i ∈ A, ‖x i - tripleMean x‖ ^ 2 ≤ (A.card : ℝ) * r ^ 2 := by
    calc ∑ i ∈ A, ‖x i - tripleMean x‖ ^ 2
        ≤ ∑ _i ∈ A, r ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ∈ Finset.univ.filter (fun j => ¬ r < ‖x j - tripleMean x‖) := hA_sub hi
          have hle : ‖x i - tripleMean x‖ ≤ r := le_of_not_gt (Finset.mem_filter.mp hi').2
          rw [sq, sq]
          exact mul_le_mul hle hle (norm_nonneg _) hr.le
      _ = (A.card : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (A.card : ℝ) ≤ 3 * Count n := by
    have hle : A.card ≤ n + 2 := by omega
    have hcast : (A.card : ℝ) ≤ Count n := Nat.cast_le.mpr hle
    have hnn : 0 ≤ Count n := Nat.cast_nonneg (n + 2)
    linarith
  have hbound : blockEnergy A x ≤ 3 * Count n * r ^ 2 :=
    (blockEnergy_le_sum_sq A x (tripleMean x)).trans
      (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg r)))
  exact hc ⟨A, hA_card, hbound⟩

end KacRelaxation
