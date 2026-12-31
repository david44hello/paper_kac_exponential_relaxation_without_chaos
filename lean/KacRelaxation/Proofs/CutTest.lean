-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}
theorem gas_generator_interval {γ : ℝ} {b : Kernel} (hb : Cutoff b) (hγ : 0 ≤ γ)
    (n : ℕ) : ∃ q : ℝ, 0 < q ∧ ∀ φ : Gas n → ℝ, Test φ → ∀ v : Gas n,
      energy v = 3 * Count n →
        gasGenerator γ b φ v ∈ Icc (-q * φ v) (q * (1 - φ v)) := by
  rcases cut_rate_bound hb hγ n with ⟨A, hA_pos, hA⟩
  have hN : (2 : ℝ) ≤ Count n := by
    change (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have hN_pos : 0 < Count n := by linarith
  have hN1_pos : 0 < Count n - 1 := by linarith
  have hN1_ne : Count n - 1 ≠ 0 := ne_of_gt hN1_pos
  have hinv_nonneg : 0 ≤ (Count n - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hN1_pos)
  refine ⟨A * Count n / 2, div_pos (mul_pos hA_pos hN_pos) (by norm_num), ?_⟩
  intro φ hφ v hv
  letI := angle_probability
  have hconst (c : ℝ) : (∫ _ : V, c ∂angular) = c := by
    rw [integral_const]
    simp
  have hpair (i j : Idx n) :
      -A * φ v ≤
        (∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular) ∧
      (∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular) ≤
        A * (1 - φ v) := by
    let f : V → ℝ := fun u => rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v)
    change -A * φ v ≤ (∫ u, f u ∂angular) ∧ (∫ u, f u ∂angular) ≤ A * (1 - φ v)
    by_cases hint : Integrable f angular
    · constructor
      · calc -A * φ v
          _ = ∫ _ : V, (-A * φ v) ∂angular := (hconst _).symm
          _ ≤ ∫ u, f u ∂angular :=
            integral_mono (integrable_const _) hint fun u => by
              dsimp only [f]
              have hr0 : 0 ≤ rate γ b (v i) (v j) u := (hA i j v hv u).1
              have hrA : rate γ b (v i) (v j) u ≤ A := (hA i j v hv u).2
              have h1 : 0 ≤ φ (changePair i j v u) := (hφ.2 (changePair i j v u)).1
              have h2 : 0 ≤ φ v := (hφ.2 v).1
              calc -A * φ v
                _ = -(A * φ v) := by ring
                _ ≤ -(rate γ b (v i) (v j) u * φ v) :=
                  neg_le_neg (mul_le_mul_of_nonneg_right hrA h2)
                _ = rate γ b (v i) (v j) u * (0 - φ v) := by ring
                _ ≤ rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) :=
                  mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (φ v)) hr0
      · calc ∫ u, f u ∂angular
          _ ≤ ∫ _ : V, (A * (1 - φ v)) ∂angular :=
            integral_mono hint (integrable_const _) fun u => by
              dsimp only [f]
              have hr0 : 0 ≤ rate γ b (v i) (v j) u := (hA i j v hv u).1
              have hrA : rate γ b (v i) (v j) u ≤ A := (hA i j v hv u).2
              have h1 : φ (changePair i j v u) ≤ 1 := (hφ.2 (changePair i j v u)).2
              have h2 : 0 ≤ 1 - φ v := sub_nonneg.mpr (hφ.2 v).2
              calc rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v)
                _ ≤ rate γ b (v i) (v j) u * (1 - φ v) :=
                  mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (φ v)) hr0
                _ ≤ A * (1 - φ v) := mul_le_mul_of_nonneg_right hrA h2
          _ = A * (1 - φ v) := hconst _
    · rw [integral_undef hint]
      constructor
      · rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hA_pos.le (hφ.2 v).1)
      · exact mul_nonneg hA_pos.le (sub_nonneg.mpr (hφ.2 v).2)
  have hsum_const (c : ℝ) :
      (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, c) = Count n * (Count n - 1) / 2 * c := by
    rw [← walk_pair_count n]
    simp only [Finset.sum_mul, one_mul]
  have hsum_lo :
      Count n * (Count n - 1) / 2 * (-A * φ v) ≤
        ∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
          ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular := by
    rw [← hsum_const (-A * φ v)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hpair i j).1
  have hsum_hi :
      (∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
          ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular) ≤
        Count n * (Count n - 1) / 2 * (A * (1 - φ v)) := by
    rw [← hsum_const (A * (1 - φ v))]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hpair i j).2
  have hcancel : (Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2) = Count n / 2 := by
    calc (Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2)
      _ = ((Count n - 1)⁻¹ * (Count n - 1)) * (Count n / 2) := by ring
      _ = 1 * (Count n / 2) := by rw [inv_mul_cancel₀ hN1_ne]
      _ = Count n / 2 := one_mul _
  constructor
  · dsimp only [gasGenerator]
    calc -(A * Count n / 2) * φ v
      _ = ((Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2)) * (-A * φ v) := by
        rw [hcancel]; ring
      _ = (Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2 * (-A * φ v)) := by ring
      _ ≤ (Count n - 1)⁻¹ * ∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
            ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular :=
        mul_le_mul_of_nonneg_left hsum_lo hinv_nonneg
  · dsimp only [gasGenerator]
    calc (Count n - 1)⁻¹ * ∑ i : Idx n, ∑ j ∈ Finset.Ioi i,
            ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular
      _ ≤ (Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2 * (A * (1 - φ v))) :=
        mul_le_mul_of_nonneg_left hsum_hi hinv_nonneg
      _ = ((Count n - 1)⁻¹ * (Count n * (Count n - 1) / 2)) * (A * (1 - φ v)) := by ring
      _ = A * Count n / 2 * (1 - φ v) := by rw [hcancel]; ring

end KacRelaxation
