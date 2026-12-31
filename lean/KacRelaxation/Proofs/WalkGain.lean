-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GainCount
public import KacRelaxation.Proofs.GainRotation

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

theorem walk_jump (n : ℕ) :
    Jump (σ n) walkGenerator walkGain (Count n) := by
  let _ := walk_probability n
  have hN : 2 ≤ Count n := by unfold Count; norm_cast; omega
  have hN0 : 0 < Count n := by linarith
  have hN1 : 0 < Count n - 1 := by linarith
  let w := 2 / (Count n * (Count n - 1))
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w * (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = 1 := by
    rw [walk_pair_count]
    unfold w
    field_simp
  refine ⟨hN0, ?_, ?_, fun φ hp => ae_of_all _ (walk_gain_generator n φ hp)⟩
  · intro φ hp
    constructor
    · apply Measurable.const_mul
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      exact Finset.measurable_fun_sum _ fun j hj =>
        (rot_test i j (Finset.mem_Ioi.mp hj) hp).1.1
    · intro v
      constructor
      · refine mul_nonneg hw.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_)
        exact ((rot_test i j (Finset.mem_Ioi.mp hj) hp).1.2 v).1
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) hw1.le
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact ((rot_test i j (Finset.mem_Ioi.mp hj) hp).1.2 v).2
  · intro φ hp
    let U (i j : Idx n) (v : Walk n) := ∫ θ, φ (turn i j v θ) ∂angleLaw
    have hi (i j : Idx n) (hj : j ∈ Finset.Ioi i) : Integrable (U i j) (σ n) := by
      have h : Test (U i j) := (rot_test i j (Finset.mem_Ioi.mp hj) hp).1
      refine (integrable_const (μ := σ n) (1 : ℝ)).mono' h.1.aestronglyMeasurable ?_
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h.2 x).1]
      exact (h.2 x).2
    change (∫ v, w * ∑ i, ∑ j ∈ Finset.Ioi i, U i j v ∂σ n) = _
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
    calc
      _ = w * ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, ∫ x, φ x ∂σ n := by
        apply congrArg (w * ·)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (hi i)]
        exact Finset.sum_congr rfl fun j hj => (rot_test i j (Finset.mem_Ioi.mp hj) hp).2
      _ = _ := by
        simpa only [mul_assoc, Finset.sum_mul, one_mul] using
          congrArg (fun a => a * (∫ x, φ x ∂σ n)) hw1 |>.trans (one_mul _)

end KacRelaxation
