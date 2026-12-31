-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {v : Gas n} {t : ℝ}

theorem small_count (he : energy v = 3 * Count n) (hp : ∑ i, v i = 0)
    (ht : Count n * exp (-t) ≤ 1) : (inside t v).card ≤ n := by
  by_contra h
  have hs : (inside t v)ᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hn : 1 ≤ Count n := by unfold Count; norm_cast; omega
  have hr : exp (-t) ≤ 1 := (le_mul_of_one_le_left (exp_pos _).le hn).trans ht
  have hnorm (i : Idx n) : ‖v i‖ ≤ 1 := by
    by_cases hi : i ∈ inside t v
    · exact (Finset.mem_filter.mp hi).2.trans hr
    have hri (j : Idx n) (hj : j ∈ Finset.univ.erase i) : ‖v j‖ ≤ exp (-t) := by
      have hm : j ∈ inside t v := by
        by_contra h'
        exact (Finset.mem_erase.mp hj).1 ((Finset.card_le_one.mp hs)
          j (Finset.mem_compl.mpr h') i (Finset.mem_compl.mpr hi))
      exact (Finset.mem_filter.mp hm).2
    rw [← Finset.add_sum_erase _ v (Finset.mem_univ i)] at hp
    rw [eq_neg_of_add_eq_zero_left hp, norm_neg]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, exp (-t) := Finset.sum_le_sum hri
      _ ≤ ∑ _j : Idx n, exp (-t) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => (exp_pos _).le
      _ ≤ 1 := by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, Count] using ht
  have hh : energy v ≤ Count n := by
    calc
      _ ≤ ∑ _i : Idx n, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hnorm i)
      _ = _ := by simp [Count]
  linarith

theorem level_le_card (v : Gas n) (t : ℝ) : level t v ≤ (inside t v).card := by
  have hh (i : Idx n) : point t (v i) ≤ if ‖v i‖ ≤ exp (-t) then (1:ℝ) else 0 := by
    split
    · exact point_le t _
    next h =>
      have hd : 1 ≤ ‖v i‖ / exp (-t) := (one_le_div (exp_pos _)).mpr (le_of_not_ge h)
      exact max_le le_rfl (by nlinarith)
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, level, inside]
    using hm

end KacRelaxation.Cluster
