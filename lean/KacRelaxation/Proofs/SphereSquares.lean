-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkTriangle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem tangent_squares {n : ℕ} (v u : Walk n)
    (hv : energy v = Count n) (ht : ∑ i, v i * u i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (v i * u j - v j * u i)^2) =
      Count n * ∑ i, u i^2 := by
  have hv' : (∑ i, v i ^ 2) = Count n := by
    simpa only [energy, Real.norm_eq_abs, sq_abs] using hv
  let f : Idx n → Idx n → ℝ :=
    fun i j => (v i * u j - v j * u i) ^ 2
  have hdiag (i : Idx n) : f i i = 0 := by
    simp [f]
  have herase (i : Idx n) :
      (∑ j ∈ Finset.univ.erase i, f i j) = ∑ j, f i j := by
    simpa only [hdiag i, add_zero] using
      (Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i))
  have hrow (i : Idx n) :
      (∑ j, f i j) =
        v i ^ 2 * (∑ j, u j ^ 2) + u i ^ 2 * Count n := by
    calc
      _ = ∑ j, (v i ^ 2 * u j ^ 2 + u i ^ 2 * v j ^ 2 -
          (2 * (v i * u i)) * (v j * u j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hv', ht, mul_zero, sub_zero]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  calc
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    _ = ∑ i, (v i ^ 2 * (∑ j, u j ^ 2) + u i ^ 2 * Count n) := by
      rw [sum_pairs_erase f]
      exact Finset.sum_congr rfl fun i _ => (herase i).trans (hrow i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hv']
      ring

theorem pair_tangent_bound {n : ℕ} (v u : Walk n) (i j : Idx n) (hij : i ≠ j) :
    (v i * u j - v j * u i)^2 ≤ (v i ^ 2 + v j ^ 2) * ∑ l, u l^2 := by
  have hsum : u i ^ 2 + u j ^ 2 ≤ ∑ l, u l ^ 2 := by
    calc
      _ = ∑ l ∈ ({i, j} : Finset (Idx n)), u l ^ 2 := by
        simp [hij]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro l _ _
        exact sq_nonneg (u l)
  calc
    _ ≤ (v i * u j - v j * u i)^2 + (v i * u i + v j * u j)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (v i ^ 2 + v j ^ 2) * (u i ^ 2 + u j ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

end KacRelaxation
