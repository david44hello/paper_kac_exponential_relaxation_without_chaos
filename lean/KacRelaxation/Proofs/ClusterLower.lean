-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterUpper

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {t δ : ℝ}

theorem rest_level (A : Finset (Idx n)) (hA : A.card = n)
    (v : Gas n) (hv : v ∈ rests A (δ * exp (-t))) :
    n * (1 - δ ^ 2) ≤ level t v := by
  have hh (i) (hi : i ∈ A) : 1 - δ ^ 2 ≤ point t (v i) := by
    have hu := (div_le_iff₀ (exp_pos (-t))).mpr (hv i hi)
    exact le_trans (sub_le_sub_left (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (exp_pos _).le) hu 2) _) (le_max_right ..)
  calc
    _ = ∑ _i ∈ A, (1 - δ ^ 2) := by rw [Finset.sum_const,nsmul_eq_mul,hA]
    _ ≤ ∑ i ∈ A, point t (v i) := Finset.sum_le_sum hh
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => point_nonneg _ _

private theorem partition_lower_aux (A : Finset (Idx n)) (hA : A.card = n)
    (ht : 0 ≤ t) (hd : 6 * (n:ℝ) * δ ^ 2 = 1/4) {c : ℝ}
    (hs : c * (δ * exp (-t)) ^ (3*n) ≤ (πN n).real (rests A (δ * exp (-t)))) :
    c * δ ^ (3*n) * exp ((3 * (n:ℝ) - 1/4) * t) ≤ Z n t := by
  let _ := gas_probability n
  let S := rests A (δ * exp (-t))
  let a := exp ((6 * (n:ℝ) - 1/4) * t)
  have ha : 0 ≤ a := (exp_pos _).le
  have hm (v : Gas n) : S.indicator (fun _ => a) v ≤ weight t v ^ 2 := by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, weight, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (rest_level A hA v hv) ht,
        congrArg (· * t) hd]
    · rw [Set.indicator_of_notMem hv]
      exact sq_nonneg _
  have hh := integral_mono ((integrable_const (μ := πN n) a).indicator (rest_meas A _))
    (sq_box n ht).integrable hm
  rw [integral_indicator_const _ (rest_meas ..), smul_eq_mul] at hh
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hs ha).trans hh)
  unfold a
  rw [mul_pow, ← exp_nat_mul, ← mul_assoc, mul_assoc (c * _), ← exp_add]
  push_cast
  ring_nf

theorem lower_partition (hA : LocalVolumes) (hn : 1 ≤ n) :
    ∀ᶠ t : ℝ in atTop, exp ((3 * (n:ℝ) - 1/2) * t) ≤ Z n t := by
  obtain ⟨A, _, hcard⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset (Idx n)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨c,C,r,hc,_,hr,he⟩ := hA n hn A hcard.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := √(1/(24*n:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have heq : 6 * (n:ℝ) * d^2 = 1/4 := by
    rw [show d ^ 2 = 1 / (24*n:ℝ) from Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  have hs : Tendsto (fun t : ℝ => d * exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul d
  filter_upwards [hs.eventually (gt_mem_nhds hr), eventually_ge_atTop 0,
    eventually_ge_atTop (-4 * log (c * d ^ (3*n)))] with t hsmall ht hbig
  have hh := (he _ (mul_pos hd (exp_pos (-t))) hsmall.le).1
  rw [hcard] at hh
  refine le_trans ?_ (partition_lower_aux A hcard ht heq hh)
  conv_rhs => lhs; rw [← exp_log (by positivity : 0 < c * d ^ (3*n))]
  rw [← exp_add, exp_le_exp]
  linarith

theorem partition_exists (hv : LocalVolumes) (hn : 1 ≤ n) :
    ∃ t, 0 < t ∧ Partition n t := by
  exact ((eventually_gt_atTop (0:ℝ)).and
    ((upper_partition hv hn).and (lower_partition hv hn))).exists

end KacRelaxation.Cluster
