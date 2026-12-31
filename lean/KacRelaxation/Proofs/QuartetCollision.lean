-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.GasIntegrand

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma idx_zero_ne_one {n : ℕ} : (0 : Idx n) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  have hlt : 1 < n + 2 := by omega
  simp [Nat.mod_eq_of_lt hlt] at hv

private lemma post_affine (c v w u : V) {s : ℝ} (hs : 0 ≤ s) :
    post (c + s • v) (c + s • w) u = c + s • post v w u := by
  have hsub : (c + s • v) - (c + s • w) = s • (v - w) := by module
  have hnorm : ‖(c + s • v) - (c + s • w)‖ = s * ‖v - w‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  simp only [post, hnorm]
  module

private lemma changePair_insertFour {n : ℕ} (j : Idx n) (x : Gas n) (y : Gas 2) (u : V) :
    changePair 0 1 (insertFour j x y) u = insertFour j x (changePair 0 1 y u) := by
  have h01 : (0 : Idx n) ≠ 1 := idx_zero_ne_one
  have h10 : (1 : Idx n) ≠ 0 := h01.symm
  have hs : 0 ≤ quartetScale j x := Real.sqrt_nonneg _
  have hI0 : insertFour j x y 0 = quartetCenter j x + quartetScale j x • y 0 := by
    simp [insertFour]
  have hI1 : insertFour j x y 1 = quartetCenter j x + quartetScale j x • y 1 := by
    simp [insertFour, h10]
  have hy2 : changePair 0 1 y u 2 = y 2 := by
    have h20' : (2 : Idx 2) ≠ 0 := by decide
    have h21' : (2 : Idx 2) ≠ 1 := by decide
    simp [changePair, Function.update_apply, h20', h21']
  have hy3 : changePair 0 1 y u 3 = y 3 := by
    have h30' : (3 : Idx 2) ≠ 0 := by decide
    have h31' : (3 : Idx 2) ≠ 1 := by decide
    simp [changePair, Function.update_apply, h30', h31']
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    have hL : changePair 0 1 (insertFour j x y) u 0 =
        post (insertFour j x y 0) (insertFour j x y 1) u := by
      simp [changePair, Function.update_apply, h01]
    have hR0 : changePair 0 1 y u 0 = post (y 0) (y 1) u := by
      have h01' : (0 : Idx 2) ≠ 1 := by decide
      simp [changePair, Function.update_apply, h01']
    have hR : insertFour j x (changePair 0 1 y u) 0 =
        quartetCenter j x + quartetScale j x • post (y 0) (y 1) u := by
      simp [insertFour, hR0]
    rw [hL, hR, hI0, hI1]
    exact post_affine (quartetCenter j x) (y 0) (y 1) u hs
  · by_cases hi1 : i = 1
    · subst hi1
      have hL : changePair 0 1 (insertFour j x y) u 1 =
          post (insertFour j x y 0) (insertFour j x y 1) (-u) := by
        simp [changePair, Function.update_apply]
      have hR1 : changePair 0 1 y u 1 = post (y 0) (y 1) (-u) := by
        simp [changePair, Function.update_apply]
      have hR : insertFour j x (changePair 0 1 y u) 1 =
          quartetCenter j x + quartetScale j x • post (y 0) (y 1) (-u) := by
        simp [insertFour, h10, hR1]
      rw [hL, hR, hI0, hI1]
      exact post_affine (quartetCenter j x) (y 0) (y 1) (-u) hs
    · have hL : changePair 0 1 (insertFour j x y) u i = insertFour j x y i := by
        simp [changePair, Function.update_apply, hi0, hi1]
      rw [hL]
      simp [insertFour, hi0, hi1, hy2, hy3]

private lemma insertFour_scale_zero {n : ℕ} (j : Idx n) (x : Gas n)
    (hs0 : quartetScale j x = 0) (y z : Gas 2) :
    insertFour j x y = insertFour j x z := by
  funext i
  simp [insertFour, hs0]

private lemma rate_affine {γ : ℝ} (b : Kernel) (c v w u : V) {s : ℝ} (hs : 0 < s) :
    rate γ b (c + s • v) (c + s • w) u = s ^ γ * rate γ b v w u := by
  have hsub : (c + s • v) - (c + s • w) = s • (v - w) := by module
  have hang : InnerProductGeometry.angle (s • (v - w)) u =
      InnerProductGeometry.angle (v - w) u := by
    simp [InnerProductGeometry.angle_smul_left_of_pos, hs]
  simp only [rate, hsub, hang, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [Real.mul_rpow hs.le (norm_nonneg _), mul_assoc]

theorem quartet_collision {n : ℕ} (hn : 2 ≤ n) (j : Idx n) (hj : offTriple j)
    (x : Gas n) (y : Gas 2) (u : V) {γ : ℝ} (hγ : 0 ≤ γ) (b : Kernel) (f : Gas n → ℝ) :
    collisionTerm γ b f diss (insertFour j x y, u) =
      ENNReal.ofReal (quartetScale j x ^ γ) *
        collisionTerm γ b (f ∘ insertFour j x) diss (y,u) := by
  have hcomm : changePair 0 1 (insertFour j x y) u = insertFour j x (changePair 0 1 y u) :=
    changePair_insertFour j x y u
  have hs : 0 ≤ quartetScale j x := Real.sqrt_nonneg _
  rcases hs.eq_or_lt with hs0 | hs_pos
  · have heq : insertFour j x (changePair 0 1 y u) = insertFour j x y :=
      insertFour_scale_zero j x hs0.symm (changePair 0 1 y u) y
    dsimp only [collisionTerm, Function.comp_apply]
    rw [hcomm, heq]
    simp [diss]
  · have h10 : (1 : Idx n) ≠ 0 := idx_zero_ne_one.symm
    have hI0 : insertFour j x y 0 = quartetCenter j x + quartetScale j x • y 0 := by
      simp [insertFour]
    have hI1 : insertFour j x y 1 = quartetCenter j x + quartetScale j x • y 1 := by
      simp [insertFour, h10]
    have hrate : rate γ b (insertFour j x y 0) (insertFour j x y 1) u =
        quartetScale j x ^ γ * rate γ b (y 0) (y 1) u := by
      rw [hI0, hI1]
      exact rate_affine b (quartetCenter j x) (y 0) (y 1) u hs_pos
    dsimp only [collisionTerm, Function.comp_apply]
    rw [hcomm, hrate, ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le γ), mul_assoc]

end KacRelaxation
