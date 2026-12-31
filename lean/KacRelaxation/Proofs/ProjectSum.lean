-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LinearReduction
public import KacRelaxation.Proofs.Residual
public import KacRelaxation.Proofs.Reference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)} {r : Frame A k} {ν : Measure (Data A)}
    {L B : ℝ} {f : Field n} {p : Idx n → Field n}

theorem frame_cost (hf : Boxed f B) (hA : 8 * A.card ≤ n+2) (hn : 1 ≤ n)
    (hp : Factor A p) (hw : WeightedHomogeneous) (hL : 8 ≤ L) (a : Data A)
    (hs : ∀ v : Walk n, readout A v = a → 0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 3 * observed a + total A p v) :
    avg r (massLog (piece L A f)) a -
        3 * avg r (fun v => load A v * piece L A f v) a ≤
      avg r (fun v => total A p v * piece L A f v) a +
      6 * L / Count n * ∑ e : Edge k, avg r (defect (r.edge e) (piece L A f)) a := by
  let _ := walk_probability k
  let m := avg r (piece L A f) a
  let v := fill r a 0
  have ht (y : Walk k) : total A p (fill r a y) = total A p v := by
    apply Finset.sum_congr rfl
    intro i _
    have he := hp.localize i (fill r a y) v fun j hj => by
      simp only [v, fill, dif_pos hj]
    rw [score, score, he]
  have he₁ : avg r (fun v => load A v * piece L A f v) a = observed a * m := by
    simp only [avg, r.load_fill, integral_const_mul, m]
  have he₂ : avg r (fun v => total A p v * piece L A f v) a = total A p v * m := by
    simp only [avg, ht, integral_const_mul, m]
  have hm : 0 ≤ m := integral_nonneg fun _ => ((hf.mask L A).bound _).1
  have hh : m * log m ≤ 3 * (observed a * m) + total A p v * m := by
    rcases hm.eq_or_lt with hz | hpos
    · rw [← hz]; simp
    · linarith only [mul_le_mul_of_nonneg_left (hs v (r.read_fill a 0) hpos) hm]
  rw [he₁, he₂]
  have hr := residual_bound hw hn hf hL hA r a
  unfold m at *
  linarith only [hh, hr]

theorem frame_sum (hp : Polar r ν) (hf : Boxed f B) (hA : 8 * A.card ≤ n+2) (hn : 1 ≤ n)
    (hq : Factor A p) (hw : WeightedHomogeneous) (hL : 8 ≤ L)
    (hs : ∀ᵐ a ∂ν, ∀ v : Walk n, readout A v = a → 0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 3 * observed a + total A p v) :
    ProjectionBound L f A := by
  let _ := walk_probability n
  let g := piece L A f
  have hg := hf.mask L A
  obtain ⟨M,hb⟩ := hq.total_box
  obtain ⟨hi₁,h₁⟩ := hp.formula (massLog g) (hg.meas.mul hg.meas.log) hg.entropy
  obtain ⟨hi₂,h₂⟩ := hp.formula (fun v => load A v * g v) ((load_meas A).mul hg.meas)
    (load_piece_int hf L A)
  obtain ⟨hi₃,h₃⟩ := hp.formula (fun v => total A p v * g v)
    (hb.product hg).meas (hb.product hg).integrable
  let U := fun e => avg r (defect (r.edge e) g)
  have hu (e : Edge k) : Integrable (U e) ν ∧ slow L A f (r.edge e) = ∫ a, U e a ∂ν := by
    rw [slow, if_pos (r.edge_eligible e)]
    exact hp.formula _ (hg.gap_meas _) (hg.gap_int _)
  have hsum : (∑ e : Edge k, slow L A f (r.edge e)) ≤ ∑ e : Edge n, slow L A f e := by
    rw [← Finset.sum_image r.edge_injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ => slow_nonneg hf L A e
  have hc : 0 ≤ 6 * L / Count n := by
    have : 0 < L := by linarith
    unfold Count
    positivity
  refine ⟨p,hq,le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hc))⟩
  change (∫ v, massLog g v ∂σ n) - 3 * (∫ v, load A v * g v ∂σ n) ≤
    (∫ v, total A p v * g v ∂σ n) + _
  rw [h₁, h₂, h₃]
  simp only [fun e => (hu e).2]
  have hi₄ : Integrable (fun a => ∑ e, U e a) ν :=
    integrable_finsetSum _ fun e _ => (hu e).1
  rw [← integral_finsetSum _ (fun e _ => (hu e).1),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hi₁ (hi₂.const_mul _), ← integral_add hi₃ (hi₄.const_mul _)]
  exact integral_mono_ae (hi₁.sub (hi₂.const_mul _)) (hi₃.add (hi₄.const_mul _))
    (hs.mono fun a ha => frame_cost hf hA hn hq hw hL a ha)

theorem all_projections (hπ : SphereProjection) (hc : ChainRule) (hg : GammaEstimate)
    (hw : WeightedHomogeneous) (hn : 1 ≤ n) (hf : Boxed f B)
    (hd : Density (σ n) f) (hL : 8 ≤ L) (A : Finset (Idx n)) : ProjectionBound L f A := by
  by_cases hA : 8 * A.card ≤ n+2
  · obtain ⟨k,r,ν,hp⟩ := hπ n hn A hA
    obtain ⟨p,hq,hs⟩ := projected_score hc hg hp hf hd hA hL
    exact frame_sum hp hf hA hn hq hw hL hs
  have hz : ∀ᵐ x ∂σ n, piece L A f x = 0 := by
    filter_upwards [walk_shell n] with x hx
    apply Set.indicator_of_notMem
    intro h
    exact hA (h.1 ▸ few_fast hL hx)
  have he : H (σ n) (piece L A f) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have hi (g : Field n) : (∫ x, g x * piece L A f x ∂σ n) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have hzero : Factor A (fun _ _ => 0) :=
    ⟨fun _ => measurable_const, fun _ _ => le_rfl, ⟨0, fun _ _ => le_rfl⟩,
      fun _ _ _ _ => rfl, fun _ _ _ => ⟨integrable_zero .., by simp⟩⟩
  refine ⟨_, hzero, ?_⟩
  rw [he, hi, hi, mul_zero, sub_zero, zero_add]
  have : 0 < L := by linarith
  exact mul_nonneg (by unfold Count; positivity) (Finset.sum_nonneg fun e _ =>
    slow_nonneg hf L A e)

end KacRelaxation.Sphere
