-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FourShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem mean_far {n : ℕ} (x : Gas n) (hx : energy x = 3 * Count n) (hs : ∑ i, x i = 0)
    {γ r : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 2) (hr : 0 < r) (hr1 : r ≤ 1)
    (hmany : Count n / 2 ≤ ((Finset.univ.filter (fun i => r < ‖x i - tripleMean x‖)).card : ℝ)) :
    (1 + tripleEnergy x)^(γ/2) ≤ 4 / r^2 * meanWeight γ x := by
  have hshell := four_shell x hx hs
  have hT : 0 ≤ tripleEnergy x := hshell.1
  have hT1 : 0 ≤ 1 + tripleEnergy x := by linarith
  have hr2_pos : 0 < r ^ 2 / 2 := by positivity
  have hr2_nonneg : 0 ≤ r ^ 2 / 2 := le_of_lt hr2_pos
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith
  have hr2_le_one : r ^ 2 / 2 ≤ 1 := by linarith
  have hp0 : 0 ≤ γ / 2 := by linarith
  have hp1 : γ / 2 ≤ 1 := by linarith
  have hr_pow : r ^ 2 / 2 ≤ (r ^ 2 / 2) ^ (γ / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr2_pos hr2_le_one hp1
  set S : Finset (Idx n) := Finset.univ.filter (fun i => r < ‖x i - tripleMean x‖)
  have hfar : ∀ i ∈ S, r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2) ≤ fourEnergy x i ^ (γ / 2) := by
    intro i hi
    have hri : r < ‖x i - tripleMean x‖ := (Finset.mem_filter.mp hi).2
    have hri2 : r ^ 2 ≤ ‖x i - tripleMean x‖ ^ 2 := by nlinarith
    have hfe : r ^ 2 / 2 * (1 + tripleEnergy x) ≤ fourEnergy x i := by
      unfold fourEnergy
      have h1 : r ^ 2 / 2 * tripleEnergy x ≤ tripleEnergy x :=
        mul_le_of_le_one_left hT hr2_le_one
      rw [mul_add, mul_one]
      linarith
    calc
      r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2)
        ≤ (r ^ 2 / 2) ^ (γ / 2) * (1 + tripleEnergy x) ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right hr_pow (by positivity)
      _ = (r ^ 2 / 2 * (1 + tripleEnergy x)) ^ (γ / 2) := by
          rw [Real.mul_rpow hr2_nonneg hT1]
      _ ≤ fourEnergy x i ^ (γ / 2) :=
          Real.rpow_le_rpow (mul_nonneg hr2_nonneg hT1) hfe hp0
  have hsumS : (S.card : ℝ) * (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2)) ≤
      ∑ i ∈ S, fourEnergy x i ^ (γ / 2) := by
    calc
      (S.card : ℝ) * (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2))
        = ∑ _i ∈ S, (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, fourEnergy x i ^ (γ / 2) := Finset.sum_le_sum hfar
  have hsum_all : ∑ i ∈ S, fourEnergy x i ^ (γ / 2) ≤ ∑ j, fourEnergy x j ^ (γ / 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro j _ _
    have hj : 0 ≤ fourEnergy x j := le_trans hT (hshell.2.2.1 j).1
    positivity
  have hnonneg : 0 ≤ r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2) := by positivity
  have hcomb : Count n / 2 * (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2)) ≤
      ∑ j, fourEnergy x j ^ (γ / 2) :=
    le_trans (mul_le_mul_of_nonneg_right hmany hnonneg) (le_trans hsumS hsum_all)
  have hN_pos : 0 < Count n := Nat.cast_pos.mpr (by omega)
  have hN_ne : Count n ≠ 0 := ne_of_gt hN_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hcoeff_nonneg : 0 ≤ 4 / r ^ 2 * (Count n)⁻¹ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hcomb hcoeff_nonneg
  have hlhs : 4 / r ^ 2 * (Count n)⁻¹ *
      (Count n / 2 * (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2))) =
      (1 + tripleEnergy x) ^ (γ / 2) := by
    have h1 : (Count n)⁻¹ * Count n = 1 := inv_mul_cancel₀ hN_ne
    have h2 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)
    calc
      4 / r ^ 2 * (Count n)⁻¹ *
          (Count n / 2 * (r ^ 2 / 2 * (1 + tripleEnergy x) ^ (γ / 2)))
        = ((Count n)⁻¹ * Count n) * ((r ^ 2)⁻¹ * r ^ 2) * (1 + tripleEnergy x) ^ (γ / 2) := by
            simp only [div_eq_mul_inv]
            ring
      _ = (1 + tripleEnergy x) ^ (γ / 2) := by
            rw [h1, h2, one_mul, one_mul]
  rw [hlhs, mul_assoc] at hscaled
  unfold meanWeight
  exact hscaled

end KacRelaxation
