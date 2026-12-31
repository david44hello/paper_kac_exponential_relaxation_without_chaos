-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SlowOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L B : ℝ} {f : Field n}

def slow (L : ℝ) (A : Finset (Idx n)) (f : Field n) (e : Edge n) :=
  if eligible A e then ∫ x, defect e (piece L A f) x ∂σ n else 0

theorem slow_nonneg (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) (e : Edge n) :
    0 ≤ slow L A f e := by
  unfold slow
  split
  · exact integral_nonneg ((hf.mask L A).gap_nonneg e)
  · exact le_rfl

theorem slow_each (hm : MaskEstimate) (hf : Boxed f B) (hd : Density (σ n) f)
    (hs : Symmetric (σ n) f) (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) (e : Edge n) :
    (∑ A : Finset (Idx n), slow L A f e) ≤ cost L f := by
  let g := fun (A : Finset (Idx n)) (v : Walk n) =>
    if eligible A e then defect e (piece L A f) v else 0
  have hi (A) : Integrable (g A) (σ n) := by
    by_cases h : eligible A e
    · simpa only [g, if_pos h] using (hf.mask L A).gap_int e
    · simp [g, h]
  have he (A) : slow L A f e = ∫ v, g A v ∂σ n := by
    unfold slow g
    split <;> simp
  have hc := charge_mean hf hd hs hb hL hfin e
  simp only [he]
  rw [← integral_finsetSum _ (fun A _ => hi A)]
  exact (integral_mono (integrable_finsetSum _ (fun A _ => hi A)) hc.1
    (sum_pattern hm hf e L)).trans hc.2

theorem slow_sum (hm : MaskEstimate) (hf : Boxed f B) (hd : Density (σ n) f)
    (hs : Symmetric (σ n) f) (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) :
    (∑ A : Finset (Idx n), (6 * L / Count n) * ∑ e, slow L A f e) ≤
      3 * L * Count n * cost L f := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hL0 : 0 < L := by linarith
  have hc := cost_nonneg hf hL
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ 6 * L / Count n * ∑ _e : Edge n, cost L f := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun e _ => slow_each hm hf hd hs hb hL hfin e
    _ = 3 * L * (Count n - 1) * cost L f := by
      have he := congrArg (fun a => a * cost L f) (edge_count n)
      simp only [Finset.sum_mul, one_mul] at he
      rw [he]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)) hc

end KacRelaxation.Sphere
