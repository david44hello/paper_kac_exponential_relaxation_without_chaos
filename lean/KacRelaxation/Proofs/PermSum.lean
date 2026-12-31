-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkTriangle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma twice_sum_pairs {n : ℕ} (f : Idx n → Idx n → ℝ)
    (hs : ∀ i j, i ≠ j → f i j = f j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [← sum_pairs_erase f, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [two_mul, hs i j (ne_of_lt (Finset.mem_Ioi.mp hj))]

theorem perm_sum_pairs {n : ℕ} (e : Equiv.Perm (Idx n)) (f : Idx n → Idx n → ℝ)
    (hs : ∀ i j, i ≠ j → f i j = f j i) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f (e i) (e j)) =
      ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have hse : ∀ i j, i ≠ j → f (e i) (e j) = f (e j) (e i) := by
    intro i j hij
    exact hs (e i) (e j) (e.injective.ne hij)
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← twice_sum_pairs (n := n) (fun i j => f (e i) (e j)) hse,
      ← twice_sum_pairs f hs]
  calc
    _ = ∑ i, ∑ j ∈ Finset.univ.erase (e i), f (e i) j := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_erase.mpr
          ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
      · intro j _ k _ hjk
        exact e.injective hjk
      · intro j hj
        obtain ⟨k, rfl⟩ := e.surjective j
        refine ⟨k, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
        intro hki
        exact (Finset.mem_erase.mp hj).1 (congrArg e hki)
      · intro j _
        rfl
    _ = _ := Equiv.sum_comp e (fun i => ∑ j ∈ Finset.univ.erase i, f i j)

end KacRelaxation
