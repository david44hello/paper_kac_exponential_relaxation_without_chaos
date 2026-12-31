-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.WalkMoments
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma maxwell_norm_rpow_two (x : V) (k : ℝ) :
    ‖x‖ ^ (2 * k) = (‖x‖ ^ 2) ^ k := by
  calc ‖x‖ ^ (2 * k)
      = ‖x‖ ^ (((2 : ℕ) : ℝ) * k) := by simp
    _ = (‖x‖ ^ ((2 : ℕ) : ℝ)) ^ k := Real.rpow_mul (norm_nonneg x) _ _
    _ = (‖x‖ ^ 2) ^ k := by rw [Real.rpow_natCast]

private lemma maxwell_term_measurable {n : ℕ} {k : ℝ} (hk : 0 ≤ k) (i : Idx n) :
    Measurable (fun v : Gas n => ‖v i‖ ^ (2 * k)) := by
  have h1 : Continuous (fun x : ℝ => x ^ (2 * k)) :=
    (continuous_id : Continuous fun x : ℝ => x).rpow_const fun _ => Or.inr (by linarith)
  exact h1.measurable.comp (continuous_norm.measurable.comp (measurable_pi_apply i))

private lemma maxwell_energy_measurable {n : ℕ} :
    Measurable (fun v : Gas n => energy v) := by
  unfold energy
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp (measurable_pi_apply i))

private lemma maxwellTest_bounded {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    Measurable (maxwellTest (n := n) k) ∧ ∃ M : ℝ, ∀ v : Gas n, |maxwellTest k v| ≤ M := by
  constructor
  · have hset : MeasurableSet {v : Gas n | energy v = 3 * Count n} := by
      have heq : {v : Gas n | energy v = 3 * Count n} =
          (fun v : Gas n => energy v) ⁻¹' {3 * Count n} := by
        ext v; simp
      rw [heq]
      exact (measurableSet_singleton (3 * Count n)).preimage maxwell_energy_measurable
    have hbody : Measurable (fun v : Gas n => (Count n)⁻¹ * ∑ i, ‖v i‖ ^ (2 * k)) :=
      (Finset.measurable_sum Finset.univ fun i _ => maxwell_term_measurable hk i).const_mul _
    change Measurable (fun v : Gas n =>
      if energy v = 3 * Count n then (Count n)⁻¹ * ∑ i, ‖v i‖ ^ (2 * k) else 0)
    exact Measurable.ite hset hbody measurable_const
  · refine ⟨(3 * Count n) ^ k, fun v => ?_⟩
    unfold maxwellTest
    split_ifs with hv
    · have hN_pos : (0 : ℝ) < Count n := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
      have hnonneg : 0 ≤ (Count n)⁻¹ * ∑ i, ‖v i‖ ^ (2 * k) :=
        mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      rw [abs_of_nonneg hnonneg]
      have hsum : ∑ i : Idx n, ‖v i‖ ^ (2 * k) ≤ Count n * (3 * Count n) ^ k := by
        calc ∑ i : Idx n, ‖v i‖ ^ (2 * k)
            ≤ ∑ _i : Idx n, (3 * Count n) ^ k := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [maxwell_norm_rpow_two]
              refine Real.rpow_le_rpow (sq_nonneg _) ?_ hk
              have hle : ‖v i‖ ^ 2 ≤ energy v :=
                Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i)
              linarith
          _ = Count n * (3 * Count n) ^ k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (Count n)⁻¹ * ∑ i, ‖v i‖ ^ (2 * k)
          ≤ (Count n)⁻¹ * (Count n * (3 * Count n) ^ k) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
        _ = (3 * Count n) ^ k := by
            rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    · rw [abs_zero]
      have hN_pos : (0 : ℝ) < Count n := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
      exact Real.rpow_nonneg (by linarith) k

private lemma maxwell_term_mean {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {F : Gas n → ℝ}
    (hf : Density (πN n) F) (hs : Symmetric (πN n) F) (i : Idx n) :
    (∫ v, ‖v i‖ ^ (2 * k) * F v ∂πN n) = moment (πN n) F k := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have hmeas_g : Measurable (fun v : Gas n => ‖v 0‖ ^ (2 * k) * F v) :=
    (maxwell_term_measurable hk 0).mul hf.meas
  have hcongr : (fun v : Gas n => ‖v i‖ ^ (2 * k) * F v) =ᵐ[πN n]
      (fun v : Gas n => ‖(v ∘ e) 0‖ ^ (2 * k) * F (v ∘ e)) := by
    filter_upwards [hs e] with v hv
    rw [hv, Function.comp_apply]
    simp [e]
  calc ∫ v, ‖v i‖ ^ (2 * k) * F v ∂πN n
      = ∫ v, ‖(v ∘ e) 0‖ ^ (2 * k) * F (v ∘ e) ∂πN n := integral_congr_ae hcongr
    _ = ∫ v, ‖v 0‖ ^ (2 * k) * F v ∂((πN n).map (fun v : Gas n => v ∘ e)) :=
        (integral_map (gas_permute e).measurable.aemeasurable
          (by rw [(gas_permute e).map_eq]; exact hmeas_g.aestronglyMeasurable)).symm
    _ = ∫ v, ‖v 0‖ ^ (2 * k) * F v ∂πN n := by rw [(gas_permute e).map_eq]
    _ = moment (πN n) F k := rfl

private lemma maxwell_integral_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] (s : Finset ι) (f : ι → Ω → ℝ)
    (h0 : Integrable (fun _ : Ω => (0 : ℝ)) μ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun v => ∑ i ∈ s, f i v) μ ∧
      (∫ v, ∑ i ∈ s, f i v ∂μ) = ∑ i ∈ s, ∫ v, f i v ∂μ := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    refine ⟨?_, ?_⟩
    · simpa using h0
    · have hint0 : (∫ _ : Ω, (0 : ℝ) * (0 : ℝ) ∂μ) = (0 : ℝ) * ∫ _ : Ω, (0 : ℝ) ∂μ :=
        integral_const_mul (0 : ℝ) (fun _ : Ω => (0 : ℝ))
      simpa using hint0
  · intro a t hat ih hf
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ht_int, ht_eq⟩ := ih ht
    have hfun : (fun v => ∑ i ∈ insert a t, f i v) =
        fun v => f a v + ∑ i ∈ t, f i v := by
      ext v
      exact Finset.sum_insert hat
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ha.add ht_int
    · calc ∫ v, ∑ i ∈ insert a t, f i v ∂μ
          = ∫ v, (f a v + ∑ i ∈ t, f i v) ∂μ := by rw [hfun]
        _ = (∫ v, f a v ∂μ) + ∫ v, ∑ i ∈ t, f i v ∂μ := integral_add ha ht_int
        _ = (∫ v, f a v ∂μ) + ∑ i ∈ t, ∫ v, f i v ∂μ := by rw [ht_eq]
        _ = ∑ i ∈ insert a t, ∫ v, f i v ∂μ := by apply Eq.symm; exact Finset.sum_insert hat

private lemma maxwellTest_mean {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {F : Gas n → ℝ}
    (hf : Density (πN n) F) (hs : Symmetric (πN n) F) :
    (∫ v, maxwellTest k v * F v ∂πN n) = moment (πN n) F k := by
  have hE : ∀ᵐ v ∂πN n, energy v = 3 * Count n := (gas_shell n).mono fun _ hv => hv.1
  have hcongr : (fun v : Gas n => maxwellTest k v * F v) =ᵐ[πN n]
      (fun v : Gas n => (Count n)⁻¹ * ∑ i : Idx n, ‖v i‖ ^ (2 * k) * F v) := by
    filter_upwards [hE] with v hv
    simp [maxwellTest, hv, mul_assoc, Finset.sum_mul]
  have hN_pos : (0 : ℝ) < Count n := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
  have hzero : Integrable (fun _ : Gas n => (0 : ℝ)) (πN n) := by
    simpa using (density_integrable hf).const_mul (0 : ℝ)
  have hsum_int :
      (∫ v, ∑ i : Idx n, ‖v i‖ ^ (2 * k) * F v ∂πN n) =
        ∑ i : Idx n, ∫ v, ‖v i‖ ^ (2 * k) * F v ∂πN n :=
    (maxwell_integral_finset_sum Finset.univ (fun i v => ‖v i‖ ^ (2 * k) * F v) hzero
      fun i _ => coord_integrable hf hE i k hk).2
  calc ∫ v, maxwellTest k v * F v ∂πN n
      = ∫ v, (Count n)⁻¹ * ∑ i : Idx n, ‖v i‖ ^ (2 * k) * F v ∂πN n :=
        integral_congr_ae hcongr
    _ = (Count n)⁻¹ * ∫ v, ∑ i : Idx n, ‖v i‖ ^ (2 * k) * F v ∂πN n :=
        integral_const_mul _ _
    _ = (Count n)⁻¹ * ∑ i : Idx n, ∫ v, ‖v i‖ ^ (2 * k) * F v ∂πN n := by
        rw [hsum_int]
    _ = (Count n)⁻¹ * ∑ _i : Idx n, moment (πN n) F k := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => maxwell_term_mean hk hf hs i
    _ = (Count n)⁻¹ * (Count n * moment (πN n) F k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = moment (πN n) F k := by
        rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

private lemma maxwell_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F φ : Ω → ℝ} (hf : Density μ F) (hφ : Measurable φ)
    (hb : ∃ D : ℝ, ∀ᵐ v ∂μ, |φ v| ≤ D) :
    Integrable (fun v => φ v * F v) μ := by
  rcases hb with ⟨D, hD⟩
  refine ((density_integrable hf).norm.const_mul D).mono'
    (hφ.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [hD] with v hv
  rw [norm_mul, Real.norm_eq_abs (φ v)]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg (F v))

private lemma maxwell_drift_integral {k c B : ℝ} {n : ℕ} {b : Kernel}
    {F : Gas n → ℝ} (hf : Density (πN n) F)
    (hmt_m : Measurable (maxwellTest (n := n) k))
    (hmt_b : ∃ M : ℝ, ∀ v : Gas n, |maxwellTest k v| ≤ M)
    (hgen_m : Measurable (gasGenerator (n := n) 0 b (maxwellTest k)))
    (hgen_b : ∃ D : ℝ, ∀ᵐ v ∂πN n, |gasGenerator 0 b (maxwellTest k) v| ≤ D)
    (hdrift : ∀ᵐ v ∂πN n, gasGenerator 0 b (maxwellTest k) v ≤ B - c * maxwellTest k v) :
    (∫ v, gasGenerator 0 b (maxwellTest k) v * F v ∂πN n) ≤
      B - c * (∫ v, maxwellTest k v * F v ∂πN n) := by
  rcases hmt_b with ⟨M, hM⟩
  have h_lhs : Integrable (fun v => gasGenerator 0 b (maxwellTest k) v * F v) (πN n) :=
    maxwell_mul_integrable hf hgen_m hgen_b
  have h_mt : Integrable (fun v => maxwellTest k v * F v) (πN n) :=
    maxwell_mul_integrable hf hmt_m ⟨M, Eventually.of_forall hM⟩
  have h_int1 : Integrable (fun v => B * F v) (πN n) :=
    (density_integrable hf).const_mul B
  have h_int2 : Integrable (fun v => c * (maxwellTest k v * F v)) (πN n) :=
    h_mt.const_mul c
  have h_ae : ∀ᵐ v ∂πN n,
      gasGenerator 0 b (maxwellTest k) v * F v ≤
        B * F v - c * (maxwellTest k v * F v) := by
    filter_upwards [hdrift, hf.nonneg] with v hdv hnv
    calc gasGenerator 0 b (maxwellTest k) v * F v
        ≤ (B - c * maxwellTest k v) * F v := mul_le_mul_of_nonneg_right hdv hnv
      _ = B * F v - c * (maxwellTest k v * F v) := by ring
  calc ∫ v, gasGenerator 0 b (maxwellTest k) v * F v ∂πN n
      ≤ ∫ v, (B * F v - c * (maxwellTest k v * F v)) ∂πN n :=
        integral_mono_ae h_lhs (h_int1.sub h_int2) h_ae
    _ = (∫ v, B * F v ∂πN n) - ∫ v, c * (maxwellTest k v * F v) ∂πN n :=
        integral_sub h_int1 h_int2
    _ = B * (∫ v, F v ∂πN n) - c * (∫ v, maxwellTest k v * F v ∂πN n) := by
        rw [integral_const_mul, integral_const_mul]
    _ = B - c * (∫ v, maxwellTest k v * F v ∂πN n) := by
        rw [hf.mass, mul_one]

theorem maxwell_bound {k c B : ℝ} (hk : 2 ≤ k) (hc : 0 < c) (hb : 0 < B)
    {b : Kernel} (hs : CutSymmetry 0 b) (h : MaxwellDrift b k c B)
    (hg : ∀ n : ℕ, Measurable (gasGenerator (n := n) 0 b (maxwellTest k)) ∧
      ∃ D, ∀ᵐ v ∂πN n, |gasGenerator 0 b (maxwellTest k) v| ≤ D) :
    CutMoments b k (max 1 (B/c)) := by
  intro n F hF t ht
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 1 < k := by linarith
  obtain ⟨hmt_m, hmt_b⟩ := maxwellTest_bounded hk0 n
  obtain ⟨hgen_m, hgen_b⟩ := hg n
  have hE : ∀ᵐ v ∂πN n, energy v = 3 * Count n := (gas_shell n).mono fun _ hv => hv.1
  have hdrift_ae : ∀ᵐ v ∂πN n,
      gasGenerator 0 b (maxwellTest k) v ≤ B - c * maxwellTest k v :=
    hE.mono fun v hv => h n v hv
  have hmaster := hF.1.2 (maxwellTest k) hmt_m hmt_b
  have hu_le : (∫ v, maxwellTest k v * F t v ∂πN n) ≤
      max (∫ v, maxwellTest k v * F 0 v ∂πN n) (B / c) :=
    walk_maximum
      (u := fun s => ∫ v, maxwellTest k v * F s v ∂πN n)
      (d := fun s => ∫ v, gasGenerator 0 b (maxwellTest k) v * F s v ∂πN n)
      hc
      (fun s hs0 => (hmaster s hs0).1)
      (fun s hs0 => (hmaster s hs0).2)
      (fun s hs0 => maxwell_drift_integral (hF.1.1 s hs0) hmt_m hmt_b hgen_m hgen_b hdrift_ae)
      t ht
  rw [maxwellTest_mean hk0 (hF.1.1 t ht) (hs n F hF t ht),
      maxwellTest_mean hk0 (hF.1.1 0 le_rfl) hF.2] at hu_le
  have hE_ge : Count n ≤ 3 * Count n := by
    have hN : (0 : ℝ) < Count n := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
    linarith
  have h1 : 1 ≤ moment (πN n) (F 0) k :=
    moment_lower (hF.1.1 0 le_rfl) hF.2 (fun e => gas_permute e) hE hE_ge hk1
  have hmax : max (moment (πN n) (F 0) k) (B / c) ≤
      max 1 (B / c) * moment (πN n) (F 0) k := by
    refine max_le ?_ ?_
    · calc moment (πN n) (F 0) k
          = 1 * moment (πN n) (F 0) k := (one_mul _).symm
        _ ≤ max 1 (B / c) * moment (πN n) (F 0) k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · calc B / c
          ≤ (B / c) * moment (πN n) (F 0) k :=
            le_mul_of_one_le_right (div_nonneg hb.le hc.le) h1
        _ ≤ max 1 (B / c) * moment (πN n) (F 0) k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  exact le_trans hu_le hmax

end KacRelaxation
