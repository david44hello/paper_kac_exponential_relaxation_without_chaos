-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

lemma sum_pairs_erase {n : ℕ} (f : Idx n → Idx n → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  have hIoi (i : Idx n) :
      Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
  have hIio (i : Idx n) :
      Finset.Iio i = Finset.univ.filter (fun j => j < i) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
  have hswap : (∑ i, ∑ j ∈ Finset.Ioi i, f j i) =
      ∑ i, ∑ j ∈ Finset.Iio i, f i j := by
    simp only [hIoi, hIio, Finset.sum_filter]
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hd : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hij hji
    exact lt_asymm (Finset.mem_Ioi.mp hij) (Finset.mem_Iio.mp hji)
  have hu : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
      Finset.mem_erase, Finset.mem_univ, and_true]
    rw [or_comm, ← ne_iff_lt_or_gt]
  rw [← Finset.sum_union hd, hu]

theorem sum_undirected {n : ℕ} (x : Idx n → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (x i + x j)) =
      (Count n - 1) * ∑ i, x i := by
  calc
    _ = ∑ i, ∑ _j ∈ Finset.univ.erase i, x i :=
      sum_pairs_erase (n := n) (fun i _ => x i)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hcard : Fintype.card (Idx n) = n + 2 := Fintype.card_fin _
      rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, hcard, Nat.cast_sub (show 1 ≤ n + 2 by omega),
        Nat.cast_one]

theorem sum_cross_pairs {n : ℕ} (x y : Idx n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (x i * y j + x j * y i)) ≤
      (∑ i, x i) * ∑ i, y i := by
  calc
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, x i * y j :=
      sum_pairs_erase (n := n) (fun i j => x i * y j)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (hx i) (hy j))

end KacRelaxation
