-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Selection
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L : ℝ} {v : Walk n} {A : Finset (Idx n)}

@[simp] theorem mem_fast (L : ℝ) (v : Walk n) (i : Idx n) :
    i ∈ fast L v ↔ L < v i ^ 2 := by simp [fast]

@[simp] theorem mem_warm (L : ℝ) (v : Walk n) (i : Idx n) :
    i ∈ warm L v ↔ 1/4 ≤ v i ^ 2 ∧ v i ^ 2 ≤ L := by simp [warm]

theorem fast_set (L : ℝ) (A : Finset (Idx n)) : MeasurableSet {v | fast L v = A} := by
  have he : {v | fast L v = A} =
      ⋂ i, {v : Walk n | (L < v i ^ 2 ↔ i ∈ A)} := by
    ext v
    simp only [mem_setOf_eq, mem_iInter, Finset.ext_iff, mem_fast]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hm : MeasurableSet {v : Walk n | L < v i ^ 2} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).pow_const 2)
  by_cases hi : i ∈ A
  · simpa only [hi, iff_true] using hm
  · simpa only [hi, iff_false, compl_setOf] using hm.compl

theorem load_meas (A : Finset (Idx n)) : Measurable (load A) := by
  unfold load
  fun_prop

theorem selected_meas (L : ℝ) (A : Finset (Idx n)) : MeasurableSet (selected L A) :=
  (fast_set L A).inter (measurableSet_le (load_meas A) measurable_const)

theorem load_le (A : Finset (Idx n)) (v : Walk n) : load A v ≤ energy v := by
  simp only [load, energy, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem fast_count (L : ℝ) (v : Walk n) : (fast L v).card * L ≤ load (fast L v) v := by
  simpa only [Finset.sum_const, nsmul_eq_mul, load] using
    (Finset.sum_le_sum (s := fast L v) (f := fun _ => L) (g := fun i => v i ^ 2)
      fun i hi => ((mem_fast L v i).mp hi).le)

theorem few_fast (hL : 8 ≤ L) (hv : energy v = Count n) :
    8 * (fast L v).card ≤ n + 2 := by
  have hh := (fast_count L v).trans ((load_le _ v).trans hv.le)
  have hl : (8:ℝ) * (fast L v).card ≤ Count n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)).trans hh
  unfold Count at hl
  exact_mod_cast hl

theorem warm_count (hL : 8 ≤ L) (hv : energy v = Count n) (hg : good L v) :
    Count n ≤ 4 * L * (warm L v).card := by
  have hbound (i : Idx n) : v i ^ 2 ≤ (if i ∈ fast L v then v i ^ 2 else 0) +
      (if i ∈ warm L v then L else 0) + 1/4 := by
    by_cases h : L < v i ^ 2
    · simp [h, h.not_ge]
    by_cases k : 1/4 ≤ v i ^ 2
    · simp only [mem_fast, mem_warm, h, k, le_of_not_gt h, and_self, if_true, if_false]
      linarith
    · simp only [mem_fast, mem_warm, h, k, false_and, if_false]
      linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hh
  simp only [energy, Real.norm_eq_abs, sq_abs] at hv
  unfold good load at hg
  unfold Count at *
  linarith

theorem high_nonneg (L : ℝ) (i : Idx n) (v : Walk n) : 0 ≤ high L i v := by
  unfold high
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem load_le_excess (hL : 8 ≤ L) (v : Walk n) : load (fast L v) v ≤ excess L v := by
  calc
    _ = ∑ i ∈ fast L v, high L i v := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [high, if_pos (by linarith [(mem_fast L v i).mp hi])]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => high_nonneg L i v

end KacRelaxation.Sphere
