-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest
public import KacRelaxation.Proofs.Pair
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma wsum_turn_sub {n : ℕ} (k : ℝ) (i j : Idx n) (hne : i ≠ j)
    (v : Walk n) (θ : ℝ) :
    wsum k (turn i j v θ) - wsum k v =
      pairSum k (v i) (v j) θ - ((v i ^ 2) ^ k + (v j ^ 2) ^ k) := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ l ∈ ({i, j} : Finset (Idx n)),
        ((turn i j v θ l ^ 2) ^ k - (v l ^ 2) ^ k) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      have hli : l ≠ i := by
        intro h
        exact hl (by simp [h])
      have hlj : l ≠ j := by
        intro h
        exact hl (by simp [h])
      simp [turn, hli, hlj]
    _ = _ := by
      rw [Finset.sum_insert (show i ∉ ({j} : Finset (Idx n)) by simp [hne]),
        Finset.sum_singleton]
      simp [turn, pairSum, hne, hne.symm] <;> ring

private lemma pairSum_integrable {k : ℝ} (hk : 1 < k) (x y : ℝ) :
    Integrable (pairSum k x y) angleLaw := by
  have hk' : 0 ≤ k := by linarith
  have hc : Continuous (pairSum k x y) := by
    unfold pairSum
    apply Continuous.add
    · apply Continuous.rpow_const
      · fun_prop
      · intro θ
        exact Or.inr hk'
    · apply Continuous.rpow_const
      · fun_prop
      · intro θ
        exact Or.inr hk'
  have hi : IntegrableOn (pairSum k x y) (Icc 0 (2 * π)) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hio : IntegrableOn (pairSum k x y) (Ico 0 (2 * π)) volume :=
    hi.mono_set Ico_subset_Icc_self
  unfold IntegrableOn at hio
  unfold angleLaw
  exact hio.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))

private lemma wtest_turn_integral {k : ℝ} (hk : 1 < k) {n : ℕ}
    {v : Walk n} (hv : energy v = Count n) (i j : Idx n) (hne : i ≠ j) :
    (∫ θ, wtest k (turn i j v θ) - wtest k v ∂angleLaw) =
      pairChange k (v i) (v j) / Count n := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hturn : ∀ θ : ℝ, wtest k (turn i j v θ) - wtest k v =
      (pairSum k (v i) (v j) θ - ((v i ^ 2) ^ k + (v j ^ 2) ^ k)) /
        Count n := by
    intro θ
    unfold wtest
    rw [walk_energy_turn i j hne v θ, if_pos hv, if_pos hv,
      ← sub_div, wsum_turn_sub k i j hne v θ]
  simp only [hturn]
  rw [integral_div, integral_sub (pairSum_integrable hk (v i) (v j))
    (integrable_const _), integral_const]
  simp [pairChange, Measure.real]

theorem wtest_change {k : ℝ} (hk : 1 < k) {n : ℕ} {v : Walk n}
    (hv : energy v = Count n) :
    walkGenerator (wtest k) v = 2 / (Count n - 1) *
      ∑ i, ∑ j ∈ Finset.Ioi i, pairChange k (v i) (v j) / Count n := by
  unfold walkGenerator
  apply congrArg (fun z : ℝ => 2 / (Count n - 1) * z)
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact wtest_turn_integral hk hv i j (ne_of_lt (Finset.mem_Ioi.mp hj))

end KacRelaxation
