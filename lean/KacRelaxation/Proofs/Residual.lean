-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Frame

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)} {L B : ℝ} {f : Field n}

theorem residual_size (hn : 1 ≤ n) (hA : 8 * A.card ≤ n+2) (r : Frame A k) :
    1 ≤ k ∧ 5 * Count n ≤ 6 * Count k := by
  have hs := r.size
  refine ⟨by omega, ?_⟩
  unfold Count
  exact_mod_cast (show 5 * (n + 2) ≤ 6 * (k + 2) by omega)

theorem residual_variance (r : Frame A k) (a : Data A)
    (ha : observed a ≤ Count n / 2) : 1/2 ≤ variance k a := by
  rw [variance, le_div_iff₀ (by unfold Count; positivity : 0 < Count k)]
  linarith only [ha, r.count, Nat.cast_nonneg (α := ℝ) A.card]

theorem residual_support (r : Frame A k) (a : Data A) (y : Walk k)
    (hy : fill r a y ∈ selected L A) (i : Idx k) : y i ^ 2 ≤ 2 * L := by
  have ha : observed a ≤ Count n / 2 := (r.load_fill a y).symm.trans_le hy.2
  have hi : r.inc i ∉ fast L (fill r a y) := by rw [hy.1]; exact r.outside _
  have hh := residual_variance r a ha
  simp only [mem_fast, not_lt, r.fill_at, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ variance k a)] at hi
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (y i))]

theorem residual_pair (hf : Boxed f B) (hL : 8 ≤ L) (r : Frame A k) (a : Data A)
    (e : Edge k) :
    weighted e (fun y => piece L A f (fill r a y)) ≤
      5 * L * avg r (defect (r.edge e) (piece L A f)) a := by
  let g := fun y => piece L A f (fill r a y)
  have hg : Boxed g B := (hf.mask L A).precomp (r.fill_meas a)
  have hgap := hg.gap_int e
  have hw : Integrable (fun x => radiusWeight e x * defect e g x) (σ k) :=
    weight_integrable hgap (radius_bounded e).1.1 (radius_bounded e).1.2
  have he : avg r (defect (r.edge e) (piece L A f)) a = ∫ y, defect e g y ∂σ k := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => (r.gap_fill e a _ y).symm
  rw [he, ← integral_const_mul]
  refine integral_mono hw (hgap.const_mul _) fun y => ?_
  by_cases h : radiusSq e y ≤ 4 * L
  · exact mul_le_mul_of_nonneg_right (by linarith) (hg.gap_nonneg e y)
  have hz : defect e g y = 0 := by
    apply defect_zero
    intro θ
    apply Set.indicator_of_notMem
    intro hy
    apply h
    rw [← circle_radius e y θ]
    unfold radiusSq
    linarith only [residual_support r a _ hy e.1, residual_support r a _ hy e.2.val]
  change (5 + radiusSq e y) * defect e g y ≤ 5 * L * defect e g y
  rw [hz, mul_zero, mul_zero]

theorem residual_bound (hw : WeightedHomogeneous) (hn : 1 ≤ n)
    (hf : Boxed f B) (hL : 8 ≤ L) (hA : 8 * A.card ≤ n + 2) (r : Frame A k)
    (a : Data A) :
    avg r (massLog (piece L A f)) a - avg r (piece L A f) a * log (avg r (piece L A f) a) ≤
      6 * L / Count n * ∑ e : Edge k, avg r (defect (r.edge e) (piece L A f)) a := by
  let g := fun y => piece L A f (fill r a y)
  have hg : Boxed g B := (hf.mask L A).precomp (r.fill_meas a)
  have hn' : 0 < Count n := by unfold Count; positivity
  have hk' : 0 < Count k := by unfold Count; positivity
  obtain ⟨hk, hsize⟩ := residual_size hn hA r
  have hgap (e : Edge k) : 0 ≤ avg r (defect (r.edge e) (piece L A f)) a :=
    integral_nonneg fun _ => (hf.mask L A).gap_nonneg _ _
  have hh := (hw hk g hg.meas ⟨B,hg.bound⟩).trans
    (Finset.sum_le_sum fun e _ => residual_pair hf hL r a e)
  rw [← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ hk'
  refine hh.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun e _ => hgap e)
  rw [← mul_div_assoc, le_div_iff₀ hn']
  linarith only [mul_le_mul_of_nonneg_right hsize (by linarith : 0 ≤ L)]

end KacRelaxation.Sphere
