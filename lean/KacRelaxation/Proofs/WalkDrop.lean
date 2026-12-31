-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkSymmetry
public import KacRelaxation.Proofs.PairDifference
public import KacRelaxation.Proofs.PairPerm

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

/-- For a symmetric datum and a symmetric test, every pair makes the same
contribution to the change in expected test value. -/
theorem walk_gain_drop {n : ℕ} {f φ : Walk n → ℝ} (hf : Density (σ n) f)
    (hs : Symmetric (σ n) f) (hp : Test φ) (hps : Symmetric (σ n) φ) :
    meanTest (σ n) f (walkGain φ) - meanTest (σ n) f φ = -pairDrop f φ 0 1 := by
  let w := 2 / (Count n * (Count n - 1))
  let U (i j : Idx n) (v : Walk n) := (∫ θ, φ (turn i j v θ) ∂angleLaw) * f v
  have hi (i j : Idx n) (hj : j ∈ Finset.Ioi i) : Integrable (U i j) (σ n) :=
    (mean_bounds hf (rot_test i j (Finset.mem_Ioi.mp hj) hp).1).2.2
  let b := meanTest (σ n) f φ - pairDrop f φ 0 1
  have huv (i j : Idx n) (hj : j ∈ Finset.Ioi i) : (∫ v, U i j v ∂σ n) = b := by
    have hij := Finset.mem_Ioi.mp hj
    have hd := pair_drop_difference i j hij hf hp
    rw [pair_drop_same i j hij.ne hf hs hp hps] at hd
    unfold b
    rw [hd, sub_sub_cancel]
    rfl
  have hmean : meanTest (σ n) f (walkGain φ) = b := by
    calc
      _ = w * ∫ v, ∑ i, ∑ j ∈ Finset.Ioi i, U i j v ∂σ n := by
        simp only [meanTest, walkGain, w, U, mul_assoc, Finset.sum_mul, integral_const_mul]
      _ = w * ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, b := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
        apply congrArg (w * ·)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (hi i)]
        exact Finset.sum_congr rfl (huv i)
      _ = b := by
        have hN : 2 ≤ Count n := by unfold Count; norm_cast; omega
        have hN0 : 0 < Count n := by linarith
        have hN1 : 0 < Count n - 1 := by linarith
        have hw : w * (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = 1 := by
          unfold w
          rw [walk_pair_count]
          field_simp
        simpa only [mul_assoc, Finset.sum_mul, one_mul] using congrArg (· * b) hw
  rw [hmean]
  unfold b
  ring

end KacRelaxation
