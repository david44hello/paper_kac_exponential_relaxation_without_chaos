-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.ExteriorEnergy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma idx_val_zero {n : ℕ} : (0 : Idx n).val = 0 := by
  simp

private lemma idx_val_one {n : ℕ} : (1 : Idx n).val = 1 := by
  have h : (1 : Idx n).val = 1 % (n + 2) := rfl
  rw [h, Nat.mod_eq_of_lt (by omega)]

private lemma idx_val_two {n : ℕ} (hn : 2 ≤ n) : (2 : Idx n).val = 2 := by
  have h : (2 : Idx n).val = 2 % (n + 2) := rfl
  rw [h, Nat.mod_eq_of_lt (by omega)]

private lemma fourEnergy_nonneg {n : ℕ} (x : Gas n) (j : Idx n) :
    0 ≤ fourEnergy x j := by
  unfold fourEnergy tripleEnergy
  exact add_nonneg
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))

private lemma fourEnergy_eq_sum_sq {n : ℕ} (z : Gas n) (j : Idx n) (u : V)
    (hu : z 0 + z 1 + z 2 + z j = (4 : ℝ) • u) :
    fourEnergy z j = ‖z 0 - u‖ ^ 2 + ‖z 1 - u‖ ^ 2 + ‖z 2 - u‖ ^ 2 + ‖z j - u‖ ^ 2 := by
  let a : V := z 0 - u
  let b : V := z 1 - u
  let c : V := z 2 - u
  let d : V := z j - u
  let m : V := tripleMean z
  have h4u : (4 : ℝ) • u = u + u + u + u := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
    simp [add_smul]
  have h3u : (3 : ℝ) • u + u = (4 : ℝ) • u := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, add_smul, one_smul]
  have hsum : a + b + c = -d := by
    apply eq_neg_of_add_eq_zero_left
    have h1 : a + b + c + d = (z 0 + z 1 + z 2 + z j) - (4 : ℝ) • u := by
      dsimp only [a, b, c, d]
      rw [h4u]
      abel
    rw [h1, hu, sub_self]
  have hz012 : z 0 + z 1 + z 2 = (3 : ℝ) • u - d := by
    dsimp only [d]
    calc z 0 + z 1 + z 2 = (z 0 + z 1 + z 2 + z j) - z j := by abel
      _ = (4 : ℝ) • u - z j := by rw [hu]
      _ = ((3 : ℝ) • u + u) - z j := by rw [← h3u]
      _ = (3 : ℝ) • u - (z j - u) := by abel
  have hm : m = u - (1 / 3 : ℝ) • d := by
    dsimp only [m, tripleMean]
    rw [hz012, smul_sub, smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul]
  have hsub : ∀ v : V, v - m = (v - u) + (1 / 3 : ℝ) • d := by
    intro v
    rw [hm]
    abel
  have hsubj : z j - m = (4 / 3 : ℝ) • d := by
    rw [hsub (z j)]
    change d + (1 / 3 : ℝ) • d = (4 / 3 : ℝ) • d
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, add_smul, one_smul]
  have hd1 : ‖(1 / 3 : ℝ) • d‖ ^ 2 = (1 / 9 : ℝ) * ‖d‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hd4 : ‖(4 / 3 : ℝ) • d‖ ^ 2 = (16 / 9 : ℝ) * ‖d‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hcross : inner ℝ a ((1 / 3 : ℝ) • d) + inner ℝ b ((1 / 3 : ℝ) • d) +
      inner ℝ c ((1 / 3 : ℝ) • d) = -(1 / 3 : ℝ) * ‖d‖ ^ 2 := by
    rw [← inner_add_left, ← inner_add_left, hsum, inner_neg_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  change ‖z 0 - m‖ ^ 2 + ‖z 1 - m‖ ^ 2 + ‖z 2 - m‖ ^ 2 + 3 / 4 * ‖z j - m‖ ^ 2 =
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2
  rw [hsub (z 0), hsub (z 1), hsub (z 2), hsubj]
  change ‖a + (1 / 3 : ℝ) • d‖ ^ 2 + ‖b + (1 / 3 : ℝ) • d‖ ^ 2 +
      ‖c + (1 / 3 : ℝ) • d‖ ^ 2 + 3 / 4 * ‖(4 / 3 : ℝ) • d‖ ^ 2 =
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, hd1, hd4]
  linarith [hcross]

theorem insertFour_energy {n : ℕ} (hn : 2 ≤ n) (j : Idx n) (hj : offTriple j)
    (x : Gas n) (y : Gas 2) (he : energy y = 3 * Count 2) (hs : ∑ i, y i = 0) :
    fourEnergy (insertFour j x y) j = fourEnergy x j := by
  have h10 : (1 : Idx n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [idx_val_one, idx_val_zero] at hv
    omega
  have h20 : (2 : Idx n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [idx_val_two hn, idx_val_zero] at hv
    omega
  have h21 : (2 : Idx n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [idx_val_two hn, idx_val_one] at hv
    omega
  let z : Gas n := insertFour j x y
  let u : V := quartetCenter j x
  let s : ℝ := quartetScale j x
  have hz0 : z 0 = u + s • y 0 := by
    simp [z, insertFour, u, s]
  have hz1 : z 1 = u + s • y 1 := by
    simp [z, insertFour, u, s, h10]
  have hz2 : z 2 = u + s • y 2 := by
    simp [z, insertFour, u, s, h20, h21]
  have hzj : z j = u + s • y 3 := by
    simp [z, insertFour, u, s, hj.1, hj.2.1, hj.2.2]
  have hysum : y 0 + y 1 + y 2 + y 3 = 0 :=
    (Fin.sum_univ_four y).symm.trans hs
  have hyen : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 + ‖y 3‖ ^ 2 = 12 := by
    have h1 : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 + ‖y 3‖ ^ 2 = 3 * Count 2 :=
      (Fin.sum_univ_four (fun i => ‖y i‖ ^ 2)).symm.trans he
    rw [h1]
    dsimp only [Count]
    norm_num
  have hcz : z 0 + z 1 + z 2 + z j = (4 : ℝ) • u := by
    rw [hz0, hz1, hz2, hzj]
    have h4u : u + u + u + u = (4 : ℝ) • u := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
      simp [add_smul]
    calc (u + s • y 0) + (u + s • y 1) + (u + s • y 2) + (u + s • y 3)
        = (u + u + u + u) + (s • y 0 + s • y 1 + s • y 2 + s • y 3) := by abel
      _ = (4 : ℝ) • u + s • (y 0 + y 1 + y 2 + y 3) := by
          rw [h4u, ← smul_add, ← smul_add, ← smul_add]
      _ = (4 : ℝ) • u := by rw [hysum, smul_zero, add_zero]
  have hscale : s ^ 2 = fourEnergy x j / 12 := by
    dsimp only [s, quartetScale]
    exact Real.sq_sqrt (div_nonneg (fourEnergy_nonneg x j) (by norm_num))
  have hnorm_smul : ∀ v : V, ‖s • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  change fourEnergy z j = fourEnergy x j
  rw [fourEnergy_eq_sum_sq z j u hcz, hz0, hz1, hz2, hzj,
    add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left,
    hnorm_smul, hnorm_smul, hnorm_smul, hnorm_smul]
  calc s ^ 2 * ‖y 0‖ ^ 2 + s ^ 2 * ‖y 1‖ ^ 2 + s ^ 2 * ‖y 2‖ ^ 2 + s ^ 2 * ‖y 3‖ ^ 2
      = s ^ 2 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 + ‖y 3‖ ^ 2) := by ring
    _ = (fourEnergy x j / 12) * 12 := by rw [hscale, hyen]
    _ = fourEnergy x j := by ring

end KacRelaxation
