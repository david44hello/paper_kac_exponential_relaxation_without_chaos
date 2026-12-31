-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FourShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma le_rpow_mul_rpow {y M p : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) (hp1 : p ≤ 1) :
    y ≤ M ^ (1 - p) * y ^ p := by
  rcases hy0.eq_or_lt with rfl | hypos
  · exact mul_nonneg (Real.rpow_nonneg hyM (1 - p)) (Real.rpow_nonneg le_rfl p)
  · calc
      y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ = y ^ (1 - p + p) := by rw [sub_add_cancel]
      _ = y ^ (1 - p) * y ^ p := Real.rpow_add hypos (1 - p) p
      _ ≤ M ^ (1 - p) * y ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hy0 hyM (by linarith : 0 ≤ 1 - p))
          (Real.rpow_nonneg hy0 p)

theorem mean_control {n : ℕ} (x : Gas n) (hx : energy x = 3 * Count n) (hs : ∑ i, x i = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 2) :
    1 + tripleEnergy x ≤ 48 * Count n ^ (1-γ/2) * meanWeight γ x := by
  obtain ⟨ht0, _, hfour, hsum⟩ := four_shell x hx hs
  have hNpos : 0 < Count n := by
    change (0 : ℝ) < ((n + 2 : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (by omega)
  have hN0 : 0 ≤ Count n := le_of_lt hNpos
  have hNne : Count n ≠ 0 := ne_of_gt hNpos
  have h48 : (48 : ℝ) ^ (1 - γ / 2) ≤ 48 := by
    calc
      (48 : ℝ) ^ (1 - γ / 2) ≤ (48 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 48) (by linarith : 1 - γ / 2 ≤ 1)
      _ = 48 := Real.rpow_one 48
  have hM : (48 * Count n) ^ (1 - γ / 2) ≤ 48 * Count n ^ (1 - γ / 2) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 48) hN0]
    exact mul_le_mul_of_nonneg_right h48 (Real.rpow_nonneg hN0 (1 - γ / 2))
  have hsum_le :
      (∑ i, fourEnergy x i) ≤
        48 * Count n ^ (1 - γ / 2) * ∑ i, fourEnergy x i ^ (γ / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : 0 ≤ fourEnergy x i := le_trans ht0 (hfour i).1
    calc
      fourEnergy x i
        ≤ (48 * Count n) ^ (1 - γ / 2) * fourEnergy x i ^ (γ / 2) :=
          le_rpow_mul_rpow hi0 (hfour i).2 (by linarith : γ / 2 ≤ 1)
      _ ≤ 48 * Count n ^ (1 - γ / 2) * fourEnergy x i ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hi0 (γ / 2))
  have hmain :
      Count n * (1 + tripleEnergy x) ≤
        48 * Count n ^ (1 - γ / 2) * ∑ i, fourEnergy x i ^ (γ / 2) :=
    le_trans hsum hsum_le
  calc
    1 + tripleEnergy x
      = ((Count n)⁻¹ * Count n) * (1 + tripleEnergy x) := by rw [inv_mul_cancel₀ hNne, one_mul]
    _ = (Count n)⁻¹ * (Count n * (1 + tripleEnergy x)) := by ring
    _ ≤ (Count n)⁻¹ * (48 * Count n ^ (1 - γ / 2) * ∑ i, fourEnergy x i ^ (γ / 2)) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hN0)
    _ = 48 * Count n ^ (1 - γ / 2) * ((Count n)⁻¹ * ∑ i, fourEnergy x i ^ (γ / 2)) := by ring
    _ = 48 * Count n ^ (1 - γ / 2) * meanWeight γ x := rfl

theorem mean_zero {n : ℕ} (x : Gas n) : meanWeight 0 x = 1 := by
  have hNne : Count n ≠ 0 := by
    apply ne_of_gt
    change (0 : ℝ) < ((n + 2 : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (by omega)
  have hsum : (∑ _j : Idx n, (1 : ℝ)) = Count n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold meanWeight
  simp only [zero_div, Real.rpow_zero]
  rw [hsum, inv_mul_cancel₀ hNne]

end KacRelaxation
