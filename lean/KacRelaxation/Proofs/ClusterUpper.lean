-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterCount

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {t : ℝ}

def coverTerm (A : Finset (Idx n)) (t : ℝ) : Gas n → ℝ :=
  if A.card ≤ n then (rests A (exp (-t))).indicator (fun _ => exp (3*t*A.card))
  else fun _ => 0

theorem cover_nonneg (A : Finset (Idx n)) (t : ℝ) (v : Gas n) : 0 ≤ coverTerm A t v := by
  unfold coverTerm
  split
  · exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  · exact le_rfl

theorem cover_int (A : Finset (Idx n)) (t : ℝ) : Integrable (coverTerm A t) (πN n) := by
  let _ := gas_probability n
  unfold coverTerm
  split
  · exact (integrable_const _).indicator (rest_meas ..)
  · exact integrable_zero ..

theorem cover_mean (hA : LocalVolumes) (hn : 1 ≤ n) (A : Finset (Idx n)) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, (∫ v, coverTerm A t v ∂πN n) ≤ C := by
  by_cases hc : A.card ≤ n
  · obtain ⟨c,C,r,hc',hC,hr,h⟩ := hA n hn A hc
    refine ⟨C, ?_⟩
    filter_upwards [Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.eventually
      (gt_mem_nhds hr)] with t ht
    change exp (-t) < r at ht
    have hu := (h _ (exp_pos _) ht.le).2
    rw [coverTerm, if_pos hc, integral_indicator_const _ (rest_meas ..), smul_eq_mul]
    calc
      _ ≤ C * exp (-t) ^ (3 * A.card) * exp (3*t*A.card) :=
        mul_le_mul_of_nonneg_right hu (exp_pos _).le
      _ = C := by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        rw [show (3:ℝ) * A.card * -t + 3*t*A.card = 0 by ring, Real.exp_zero,mul_one]
  · exact ⟨0, Eventually.of_forall fun t => by simp [coverTerm,hc]⟩

theorem cover_point (he : 0 ≤ t) (ht : Count n * exp (-t) ≤ 1) :
    ∀ᵐ v ∂πN n, weight t v ≤ ∑ A : Finset (Idx n), coverTerm A t v := by
  filter_upwards [gas_shell n] with v hv
  have hi := small_count hv.1 hv.2 ht
  have hm : v ∈ rests (inside t v) (exp (-t)) := fun _ h => (Finset.mem_filter.mp h).2
  refine le_trans ?_ (Finset.single_le_sum (f := fun A => coverTerm A t v)
    (fun A _ => cover_nonneg A t v) (Finset.mem_univ (inside t v)))
  rw [coverTerm, if_pos hi, Set.indicator_of_mem hm, weight, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (level_le_card v t) (by positivity)

theorem upper_partition (hA : LocalVolumes) (hn : 1 ≤ n) :
    ∀ᶠ t : ℝ in atTop, (∫ v, weight t v ∂πN n) ≤ exp (t/4) := by
  let _ := gas_probability n
  choose C hC using cover_mean hA hn
  have hc := eventually_all.mpr hC
  have hs : Tendsto (fun t : ℝ => Count n * exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Count n)
  filter_upwards [hc, hs.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 0,
    eventually_ge_atTop (4 * ∑ A, C A)] with t ht hsmall hpos hbig
  calc
    _ ≤ ∫ v, ∑ A : Finset (Idx n), coverTerm A t v ∂πN n :=
      integral_mono_ae (weight_box n hpos).integrable
        (integrable_finsetSum _ fun A _ => cover_int A t) (cover_point hpos hsmall.le)
    _ ≤ ∑ A, C A := by
      rw [integral_finsetSum _ fun A _ => cover_int A t]
      exact Finset.sum_le_sum fun A _ => ht A
    _ ≤ _ := by linarith [Real.add_one_le_exp (t/4)]

end KacRelaxation.Cluster
