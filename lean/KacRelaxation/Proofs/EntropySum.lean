-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma entropy_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    x * log (1 + t) + t / (1 + t) * (x - t) ≤ x * log (1 + x) := by
  have hx' : 0 < 1 + x := by positivity
  have ht' : 0 < 1 + t := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht' hx')
  rw [Real.log_div ht'.ne' hx'.ne'] at hlog
  have hfirst :
      x / (1 + x) * (x - t) ≤ x * (log (1 + x) - log (1 + t)) := by
    calc
      _ = x * (1 - (1 + t) / (1 + x)) := by
        field_simp <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hx
        linarith only [hlog]
  have hsecond :
      t / (1 + t) * (x - t) ≤ x / (1 + x) * (x - t) := by
    have hid :
        x / (1 + x) * (x - t) - t / (1 + t) * (x - t) =
          (x - t) ^ 2 / ((1 + x) * (1 + t)) := by
      field_simp <;> ring
    rw [← sub_nonneg, hid]
    exact div_nonneg (sq_nonneg _) (mul_pos hx' ht').le
  calc
    _ ≤ x * log (1 + t) + x * (log (1 + x) - log (1 + t)) :=
      add_le_add le_rfl (hsecond.trans hfirst)
    _ = _ := by ring

private lemma entropy_weighted_term {y w t : ℝ}
    (hy : 0 ≤ y) (hw : 0 < w) (hw1 : w ≤ 1) (ht : 0 ≤ t) :
    y * log (1 + t) + t / (1 + t) * (y - w * t) ≤
      y * (log (1 + y) - log w) := by
  have hy' : 0 < 1 + y := by positivity
  have ht' : 0 < 1 + t := by positivity
  have hlog : log (1 + y / w) ≤ log (1 + y) - log w := by
    rw [← Real.log_div hy'.ne' hw.ne']
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hw, add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    exact add_le_add hw1 le_rfl
  have htan := entropy_tangent (div_nonneg hy hw.le) ht
  calc
    _ = w * (y / w * log (1 + t) + t / (1 + t) * (y / w - t)) := by
      field_simp <;> ring
    _ ≤ w * (y / w * log (1 + y / w)) :=
      mul_le_mul_of_nonneg_left htan hw.le
    _ = y * log (1 + y / w) := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hy

theorem log_sum_weighted {ι : Type*} (s : Finset ι) (y w : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, y i) * log (1 + ∑ i ∈ s, y i) ≤
      ∑ i ∈ s, y i * (log (1 + y i) - log (w i)) := by
  let t := ∑ i ∈ s, y i
  have ht : 0 ≤ t := Finset.sum_nonneg hy
  have hrem : 0 ≤ t / (1 + t) * (t - (∑ i ∈ s, w i) * t) := by
    apply mul_nonneg (div_nonneg ht (by positivity))
    apply sub_nonneg.mpr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs ht
  calc
    t * log (1 + t) ≤
        t * log (1 + t) + t / (1 + t) * (t - (∑ i ∈ s, w i) * t) :=
      le_add_of_nonneg_right hrem
    _ = ∑ i ∈ s, (y i * log (1 + t) + t / (1 + t) * (y i - w i * t)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hwi : w i ≤ ∑ j ∈ s, w j :=
        Finset.single_le_sum (fun j hj => (hw j hj).le) hi
      exact entropy_weighted_term (hy i hi) (hw i hi) (hwi.trans hs) ht

end KacRelaxation
