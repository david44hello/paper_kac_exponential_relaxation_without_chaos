-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma wterm_measurable {n : ℕ} (k : ℝ) (i : Idx n) :
    Measurable (fun v : Walk n => (v i ^ 2) ^ k) := by
  fun_prop

private lemma wterm_bound {k : ℝ} (hk : 1 < k) {n : ℕ}
    (v : Walk n) (hv : energy v = Count n) (i : Idx n) :
    (v i ^ 2) ^ k ≤ Count n ^ k := by
  have hi : ‖v i‖ ^ 2 ≤ energy v := by
    unfold energy
    exact Finset.single_le_sum
      (f := fun j : Idx n => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, sq_abs, hv] at hi
  exact Real.rpow_le_rpow (sq_nonneg _) hi (by linarith)

theorem wtest_bounded {k : ℝ} (hk : 1 < k) (n : ℕ) :
    Measurable (wtest (n := n) k) ∧ ∃ B : ℝ, ∀ v : Walk n, |wtest k v| ≤ B := by
  have he : Continuous (energy (n := n) (X := ℝ)) := by
    unfold energy
    fun_prop
  have hset : MeasurableSet {v : Walk n | energy v = Count n} :=
    (isClosed_eq he continuous_const).measurableSet
  have hsum : Measurable (wsum (n := n) k) := by
    unfold wsum
    fun_prop
  have hc : 0 < Count n := by
    unfold Count
    positivity
  constructor
  · unfold wtest
    exact Measurable.ite hset (hsum.div measurable_const) measurable_const
  · refine ⟨(∑ _i : Idx n, Count n ^ k) / Count n, ?_⟩
    intro v
    unfold wtest
    split_ifs with hv
    · have hnonneg : 0 ≤ wsum k v := by
        unfold wsum
        exact Finset.sum_nonneg fun i _ =>
          Real.rpow_nonneg (sq_nonneg _) _
      rw [abs_of_nonneg (div_nonneg hnonneg hc.le)]
      apply div_le_div_of_nonneg_right _ hc.le
      unfold wsum
      exact Finset.sum_le_sum fun i _ => wterm_bound hk v hv i
    · rw [abs_zero]
      exact div_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hc.le _) hc.le

private lemma wterm_integrable {k : ℝ} (hk : 1 < k) {n : ℕ}
    {F : Walk n → ℝ} (hf : Density (σ n) F) (i : Idx n) :
    Integrable (fun v => (v i ^ 2) ^ k * F v) (σ n) := by
  refine ((density_integrable hf).const_mul (Count n ^ k)).mono'
    ((wterm_measurable k i).mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [walk_shell n, hf.nonneg] with v hv hF
  change ‖(v i ^ 2) ^ k * F v‖ ≤ Count n ^ k * F v
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hF)]
  exact mul_le_mul_of_nonneg_right (wterm_bound hk v hv i) hF

private lemma wterm_mean {k : ℝ} {n : ℕ} {F : Walk n → ℝ}
    (hf : Density (σ n) F) (hs : Symmetric (σ n) F) (i : Idx n) :
    (∫ v, (v i ^ 2) ^ k * F v ∂σ n) = moment (σ n) F k := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hp := walk_permute e
  let g : Walk n → ℝ := fun v => (v 0 ^ 2) ^ k * F v
  have hg : Measurable g :=
    (wterm_measurable k (0 : Idx n)).mul hf.meas
  calc
    _ = ∫ v, g (v ∘ e) ∂σ n := by
      apply integral_congr_ae
      filter_upwards [hs e] with v hv
      simp only [g, Function.comp_apply, he, hv]
    _ = ∫ v, g v ∂(Measure.map (fun v : Walk n => v ∘ e) (σ n)) := by
      exact (integral_map hp.measurable.aemeasurable
        hg.aestronglyMeasurable).symm
    _ = ∫ v, g v ∂σ n := by
      rw [hp.map_eq]
    _ = moment (σ n) F k := by
      unfold moment
      apply integral_congr_ae
      filter_upwards with v
      dsimp only [g]
      rw [Real.rpow_mul (norm_nonneg (v 0)), Real.rpow_two,
        Real.norm_eq_abs, sq_abs]

theorem wtest_mean {k : ℝ} (hk : 1 < k) {n : ℕ} {F : Walk n → ℝ}
    (hf : Density (σ n) F) (hs : Symmetric (σ n) F) :
    (∫ v, wtest k v * F v ∂σ n) = moment (σ n) F k := by
  have hc : Count n ≠ 0 := by
    unfold Count
    positivity
  let f : Idx n → Walk n → ℝ := fun i v => (v i ^ 2) ^ k * F v
  have hint : ∀ i ∈ (Finset.univ : Finset (Idx n)), Integrable (f i) (σ n) :=
    fun i _ => wterm_integrable hk hf i
  calc
    _ = ∫ v, (∑ i : Idx n, f i v) / Count n ∂σ n := by
      apply integral_congr_ae
      filter_upwards [walk_shell n] with v hv
      dsimp only [f]
      rw [wtest, if_pos hv, wsum, ← Finset.sum_mul]
      ring
    _ = (∑ i : Idx n, ∫ v, f i v ∂σ n) / Count n := by
      simp only [div_eq_mul_inv]
      rw [integral_mul_const, integral_finsetSum]
      exact hint
    _ = (∑ _i : Idx n, moment (σ n) F k) / Count n := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => wterm_mean hf hs i
    _ = moment (σ n) F k := by
      have hcard : Fintype.card (Idx n) = n + 2 := Fintype.card_fin _
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      change Count n * moment (σ n) F k / Count n = moment (σ n) F k
      exact (div_eq_iff hc).2 (mul_comm _ _)

end KacRelaxation
