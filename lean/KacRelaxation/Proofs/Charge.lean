-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SelectionFacts
public import KacRelaxation.Proofs.CircleDiss
public import KacRelaxation.Proofs.WeightBounds
public import KacRelaxation.Proofs.GainCount

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {f : Field n} {L B : ℝ}

theorem high_meas (L : ℝ) (i : Idx n) : Measurable (high L i) :=
  Measurable.ite (measurableSet_le measurable_const ((measurable_pi_apply i).pow_const 2))
    ((measurable_pi_apply i).pow_const 2) measurable_const

theorem high_int (hf : Boxed f B) (L : ℝ) (i : Idx n) :
    Integrable (fun v => high L i v * f v) (σ n) := by
  let _ := walk_probability n
  refine weight_integrable (B := Count n) hf.integrable (high_meas L i) ?_
  filter_upwards [walk_shell n] with v hv
  rw [abs_of_nonneg (high_nonneg _ _ _)]
  have hb := (load_le {i} v).trans hv.le
  simp only [load, Finset.sum_singleton] at hb
  unfold high
  split
  · exact hb
  · exact (sq_nonneg _).trans hb

theorem high_mean (hf : Boxed f B) (hs : Symmetric (σ n) f) (L : ℝ) (i : Idx n) :
    (∫ v, high L i v * f v ∂σ n) = tailEnergy (σ n) f (L/2) := by
  let p := Equiv.swap (0 : Idx n) i
  have hp := walk_permute p
  have he := integral_map (μ := σ n) hp.measurable.aemeasurable
    (show Measurable (fun v => high L 0 v * f v) from (high_meas _ _).mul hf.meas).aestronglyMeasurable
  rw [hp.map_eq] at he
  have hm : MeasurableSet {v : Walk n | L / 2 ≤ ‖v 0‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [tailEnergy, ← integral_indicator hm]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hs p] with v hv
    rw [hv]
    simp only [high, Function.comp_apply, p, Equiv.swap_apply_left]
  · apply integral_congr_ae
    filter_upwards with v
    simp only [Set.indicator, mem_setOf_eq, Real.norm_eq_abs, sq_abs, high, ite_mul, zero_mul]

theorem excess_mean (hf : Boxed f B) (hs : Symmetric (σ n) f) (L : ℝ) :
    Integrable (fun v => excess L v * f v) (σ n) ∧
    (∫ v, excess L v * f v ∂σ n) = Count n * tailEnergy (σ n) f (L/2) := by
  simp only [excess, Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ => high_int hf L i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => high_int hf L i)]
  simp only [high_mean hf hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Count]

theorem charge_nonneg (hf : Boxed f B) (L : ℝ) (e : Edge n) (v : Walk n) :
    0 ≤ charge L f e v :=
  add_nonneg (hf.gap_nonneg e v) (ite_nonneg ((hf.avg e).bound v).1 le_rfl)

theorem tail_nonneg (hf : Boxed f B) (L : ℝ) :
    0 ≤ tailEnergy (σ n) f (L/2) :=
  integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf.bound v).1

theorem cost_nonneg (hf : Boxed f B) (hL : 8 ≤ L) : 0 ≤ cost L f :=
  add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (tail_nonneg hf L))

private theorem large_pair (hL : 8 ≤ L) (e : Edge n) (v : Walk n)
    (hr : L ≤ radiusSq e v) : 1 ≤ 2 / L * (high L e.1 v + high L e.2.val v) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L)]
  unfold radiusSq at hr
  unfold high
  split_ifs <;> linarith [sq_nonneg (v e.1), sq_nonneg (v e.2.val)]

theorem charge_mean (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) (e : Edge n) :
    Integrable (charge L f e) (σ n) ∧ (∫ v, charge L f e v ∂σ n) ≤ cost L f := by
  let _ := walk_probability n
  let S := {x | L ≤ radiusSq e x}
  have hm : MeasurableSet S := measurableSet_le measurable_const (radius_bounded e).2.2.1
  have hi := circle_integral e (hf.meas.indicator hm) (hf.integrable.indicator hm)
  have heq : charge L f e = fun v => defect e f v + circle e (S.indicator f) v := by
    funext x
    simp only [charge, circle, S, Set.indicator, mem_setOf_eq, circle_radius]
    split <;> simp
  rw [heq]
  refine ⟨(hf.gap_int e).add hi.1, ?_⟩
  rw [integral_add (hf.gap_int e) hi.1, hi.2]
  have hdiss := ENNReal.toReal_mono hfin (gap_le_diss hf hd hs hb e)
  rw [ENNReal.toReal_ofReal (integral_nonneg (hf.gap_nonneg e))] at hdiss
  refine add_le_add hdiss ?_
  calc
    _ ≤ ∫ v, 2 / L * (high L e.1 v * f v + high L e.2.val v * f v) ∂σ n := by
      refine integral_mono (hf.integrable.indicator hm)
        (((high_int hf L e.1).add (high_int hf L e.2.val)).const_mul _) fun v => ?_
      rw [← add_mul, ← mul_assoc]
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
        exact le_mul_of_one_le_left (hf.bound v).1 (large_pair hL e v hv)
      rw [Set.indicator_of_notMem hv]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (add_nonneg (high_nonneg _ _ _) (high_nonneg _ _ _))) (hf.bound v).1
    _ = _ := by
      rw [integral_const_mul, integral_add (high_int hf L _) (high_int hf L _),
        high_mean hf hs, high_mean hf hs]
      ring

theorem edge_count (n : ℕ) : (∑ _ : Edge n, (1:ℝ)) = Count n * (Count n - 1) / 2 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (walk_pair_count n)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun _ => (1:ℝ))

end KacRelaxation.Sphere
