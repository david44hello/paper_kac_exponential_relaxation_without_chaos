-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.Pair
public import KacRelaxation.Proofs.WalkEstimate
public import KacRelaxation.Proofs.WalkCross
public import KacRelaxation.Proofs.WalkTriangle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma norm_sq_rpow (x : V) (k : ℝ) : (‖x‖ ^ 2) ^ k = ‖x‖ ^ (2 * k) := by
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  simp only [Nat.cast_ofNat]

private lemma sum_changePair_sub {n : ℕ} (i j : Idx n) (hne : i ≠ j) (v : Gas n) (u : V)
    (k : ℝ) :
    (∑ m, ‖changePair i j v u m‖ ^ (2 * k)) - (∑ m, ‖v m‖ ^ (2 * k)) =
      (‖post (v i) (v j) u‖ ^ (2 * k) + ‖post (v i) (v j) (-u)‖ ^ (2 * k)) -
        (‖v i‖ ^ (2 * k) + ‖v j‖ ^ (2 * k)) := by
  rw [← Finset.sum_sub_distrib]
  have hsub : ({i, j} : Finset (Idx n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    simp [changePair, hne]
    ring
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [changePair, hm.1, hm.2]

private lemma maxwellTest_pair_integral {n : ℕ} (b : Kernel) (k : ℝ)
    (i j : Idx n) (hne : i ≠ j) (v : Gas n) (hv : energy v = 3 * Count n)
    (hu : ∀ᵐ u ∂angular, ‖u‖ = 1) :
    (∫ u, rate 0 b (v i) (v j) u *
        (maxwellTest k (changePair i j v u) - maxwellTest k v) ∂angular) =
      (Count n)⁻¹ * maxwellPair b k (v i) (v j) := by
  have hcongr :
      (fun u => rate 0 b (v i) (v j) u *
          (maxwellTest k (changePair i j v u) - maxwellTest k v)) =ᵐ[angular]
        (fun u => (Count n)⁻¹ * (rate 0 b (v i) (v j) u *
          ((‖post (v i) (v j) u‖ ^ (2 * k) + ‖post (v i) (v j) (-u)‖ ^ (2 * k)) -
            (‖v i‖ ^ (2 * k) + ‖v j‖ ^ (2 * k))))) := by
    filter_upwards [hu] with u hu1
    have hE : energy (changePair i j v u) = 3 * Count n :=
      (gas_conservation i j hne v u hu1).1.trans hv
    simp only [maxwellTest, if_pos hE, if_pos hv]
    rw [← mul_sub, sum_changePair_sub i j hne v u k]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, maxwellPair]

private lemma gas_drift_algebra {N W U c C M S : ℝ}
    (hN : 2 ≤ N) (hW : 0 ≤ W) (hc : 0 < c) (hC : 0 < C) (hM : 0 ≤ M)
    (hsmall : U ≤ c / (12 * C) * W + N * M)
    (hsum : S ≤ -c * ((N - 1) * W) + C * (U * (3 * N))) :
    (N - 1)⁻¹ * (N⁻¹ * S) ≤ 6 * C * M - c / 2 * (N⁻¹ * W) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hmul : C * (U * (3 * N)) ≤ C * ((c / (12 * C) * W + N * M) * (3 * N)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsmall (by positivity : (0 : ℝ) ≤ 3 * N))
      hC.le
  have h1 : S ≤ -c * ((N - 1) * W) + C * ((c / (12 * C) * W + N * M) * (3 * N)) := by
    linarith
  have h2 : C * ((c / (12 * C) * W + N * M) * (3 * N)) =
      c / 4 * (N * W) + 3 * C * N ^ 2 * M := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (c / 12) C]
    have hCC : C * C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
    calc
      C * ((c / 12 * C⁻¹ * W + N * M) * (3 * N))
        = (C * C⁻¹) * (c / 4 * (N * W)) + 3 * C * N ^ 2 * M := by ring
      _ = c / 4 * (N * W) + 3 * C * N ^ 2 * M := by rw [hCC]; ring
  rw [h2] at h1
  have hdiff : (6 * C * M * (N * (N - 1)) - c / 2 * (N - 1) * W) -
      (-c * ((N - 1) * W) + (c / 4 * (N * W) + 3 * C * N ^ 2 * M)) =
      (N - 2) * (3 * C * M * N + c / 4 * W) := by ring
  have hpos : 0 ≤ (N - 2) * (3 * C * M * N + c / 4 * W) :=
    mul_nonneg (by linarith) (by positivity)
  have h3 : S ≤ 6 * C * M * (N * (N - 1)) - c / 2 * (N - 1) * W := by linarith
  have hden : 0 < N * (N - 1) := mul_pos hN0 hN1
  have h4 : (N * (N - 1))⁻¹ * S ≤
      (N * (N - 1))⁻¹ * (6 * C * M * (N * (N - 1)) - c / 2 * (N - 1) * W) :=
    mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hden.le)
  have hL : (N - 1)⁻¹ * (N⁻¹ * S) = (N * (N - 1))⁻¹ * S := by
    rw [mul_inv]
    ring
  have hR : (N * (N - 1))⁻¹ * (6 * C * M * (N * (N - 1)) - c / 2 * (N - 1) * W) =
      6 * C * M - c / 2 * (N⁻¹ * W) := by
    rw [mul_sub, mul_inv]
    calc
      N⁻¹ * (N - 1)⁻¹ * (6 * C * M * (N * (N - 1))) -
          N⁻¹ * (N - 1)⁻¹ * (c / 2 * (N - 1) * W)
        = 6 * C * M * (N⁻¹ * N) * ((N - 1)⁻¹ * (N - 1)) -
            c / 2 * (N⁻¹ * W) * ((N - 1)⁻¹ * (N - 1)) := by ring
      _ = 6 * C * M - c / 2 * (N⁻¹ * W) := by
            rw [inv_mul_cancel₀ hN0.ne', inv_mul_cancel₀ hN1.ne']
            ring
  linarith

theorem maxwell_drift_half {k c C : ℝ} (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ᵐ u ∂angular, ‖u‖ = 1) :
    ∃ B, 0 < B ∧ ∀ b, MaxwellPairEstimate b k c C → MaxwellDrift b k (c / 2) B := by
  obtain ⟨M, hM, habs⟩ := pow_absorb (by linarith : (1 : ℝ) < k) (by positivity : 0 < c / (12 * C))
  refine ⟨6 * C * M, by positivity, ?_⟩
  intro b hpair n v hv
  have hgen : gasGenerator 0 b (maxwellTest k) v =
      (Count n - 1)⁻¹ * ((Count n)⁻¹ *
        ∑ i, ∑ j ∈ Finset.Ioi i, maxwellPair b k (v i) (v j)) := by
    simp only [gasGenerator]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact maxwellTest_pair_integral b k i j (ne_of_lt (Finset.mem_Ioi.mp hj)) v hv hu
  set S := ∑ i, ∑ j ∈ Finset.Ioi i, maxwellPair b k (v i) (v j)
  set W := ∑ i, (‖v i‖ ^ 2) ^ k
  set U := ∑ i, (‖v i‖ ^ 2) ^ (k - 1)
  have hS1 : S ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      (-c * ((‖v i‖ ^ 2) ^ k + (‖v j‖ ^ 2) ^ k) +
        C * ((‖v i‖ ^ 2) ^ (k - 1) * ‖v j‖ ^ 2 + (‖v j‖ ^ 2) ^ (k - 1) * ‖v i‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair (v i) (v j)
  have hS2 :
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (-c * ((‖v i‖ ^ 2) ^ k + (‖v j‖ ^ 2) ^ k) +
          C * ((‖v i‖ ^ 2) ^ (k - 1) * ‖v j‖ ^ 2 + (‖v j‖ ^ 2) ^ (k - 1) * ‖v i‖ ^ 2))) =
      -c * (∑ i, ∑ j ∈ Finset.Ioi i, ((‖v i‖ ^ 2) ^ k + (‖v j‖ ^ 2) ^ k)) +
        C * (∑ i, ∑ j ∈ Finset.Ioi i,
          ((‖v i‖ ^ 2) ^ (k - 1) * ‖v j‖ ^ 2 + (‖v j‖ ^ 2) ^ (k - 1) * ‖v i‖ ^ 2)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hund : (∑ i, ∑ j ∈ Finset.Ioi i, ((‖v i‖ ^ 2) ^ k + (‖v j‖ ^ 2) ^ k)) =
      (Count n - 1) * W :=
    sum_undirected (fun i => (‖v i‖ ^ 2) ^ k)
  have hcross : (∑ i, ∑ j ∈ Finset.Ioi i,
      ((‖v i‖ ^ 2) ^ (k - 1) * ‖v j‖ ^ 2 + (‖v j‖ ^ 2) ^ (k - 1) * ‖v i‖ ^ 2)) ≤
      U * (3 * Count n) := by
    have h := sum_cross_pairs (fun i => (‖v i‖ ^ 2) ^ (k - 1)) (fun i => ‖v i‖ ^ 2)
      (fun i => Real.rpow_nonneg (sq_nonneg _) _) (fun i => sq_nonneg _)
    have hE : (∑ i, ‖v i‖ ^ 2) = 3 * Count n := hv
    simpa only [U, hE] using h
  have hsum : S ≤ -c * ((Count n - 1) * W) + C * (U * (3 * Count n)) := by
    rw [hS2, hund] at hS1
    have hCmul : C * (∑ i, ∑ j ∈ Finset.Ioi i,
        ((‖v i‖ ^ 2) ^ (k - 1) * ‖v j‖ ^ 2 + (‖v j‖ ^ 2) ^ (k - 1) * ‖v i‖ ^ 2)) ≤
        C * (U * (3 * Count n)) := mul_le_mul_of_nonneg_left hcross hC.le
    linarith
  have hsmall : U ≤ c / (12 * C) * W + Count n * M := by
    calc
      U = ∑ i, (‖v i‖ ^ 2) ^ (k - 1) := rfl
      _ ≤ ∑ i : Idx n, (c / (12 * C) * (‖v i‖ ^ 2) ^ k + M) :=
            Finset.sum_le_sum fun i _ => habs (‖v i‖ ^ 2) (sq_nonneg _)
      _ = c / (12 * C) * W + Count n * M := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (2 : ℝ) ≤ Count n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Count, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _
  have htest : maxwellTest k v = (Count n)⁻¹ * W := by
    simp only [maxwellTest, if_pos hv, W]
    congr 1
    refine Finset.sum_congr rfl fun i _ => (norm_sq_rpow (v i) k).symm
  rw [hgen, htest]
  exact gas_drift_algebra hN hW hc hC hM.le hsmall hsum

end KacRelaxation
