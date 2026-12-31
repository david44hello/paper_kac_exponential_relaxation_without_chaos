-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem strips_part {f : Ω → ℝ} (hf : Part μ f) (a : ℝ) :
    Part μ (base f a) ∧ (∀ i, Part μ (strip f a i)) ∧
    (∀ i, ∀ᵐ x ∂μ, strip f a i x ≤ exp (top a i)) ∧
    (∀ i, ∀ᵐ x ∂μ, strip f a i x ≤ f x) := by
  have htop (i : ℕ) : ∀ᵐ x ∂μ, strip f a i x ≤ exp (top a i) := by
    apply Filter.Eventually.of_forall
    intro x
    unfold strip
    split
    · rename_i h
      exact h.2.le
    · exact (Real.exp_pos _).le
  refine ⟨?_, ?_, htop, ?_⟩
  · refine ⟨?_, ?_, ⟨exp a, ?_⟩⟩
    · have hs : MeasurableSet {x | f x < exp a} :=
        measurableSet_lt hf.meas measurable_const
      unfold base
      exact Measurable.ite hs hf.meas measurable_const
    · filter_upwards [hf.nonneg] with x hx
      unfold base
      split
      · exact hx
      · exact le_rfl
    · apply Filter.Eventually.of_forall
      intro x
      unfold base
      split
      · rename_i h
        exact h.le
      · exact (Real.exp_pos _).le
  · intro i
    refine ⟨?_, ?_, ⟨exp (top a i), htop i⟩⟩
    · have hl : MeasurableSet {x | exp (a * ((i : ℝ) + 1)) ≤ f x} :=
        measurableSet_le measurable_const hf.meas
      have hr : MeasurableSet {x | f x < exp (top a i)} :=
        measurableSet_lt hf.meas measurable_const
      have hs : MeasurableSet
          {x | exp (a * ((i : ℝ) + 1)) ≤ f x ∧ f x < exp (top a i)} :=
        hl.inter hr
      unfold strip
      exact Measurable.ite hs hf.meas measurable_const
    · filter_upwards [hf.nonneg] with x hx
      unfold strip
      split
      · exact hx
      · exact le_rfl
  · intro i
    filter_upwards [hf.nonneg] with x hx
    unfold strip
    split
    · exact le_rfl
    · exact hx

private theorem base_add_strips (f : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (x : Ω) (M : ℕ) :
    base f a x + ∑ i ∈ Finset.range M, strip f a i x =
      if f x < exp (a * ((M : ℝ) + 1)) then f x else 0 := by
  induction M with
  | zero =>
    simp [base]
  | succ M ih =>
    have hstep : a * ((M.succ : ℝ) + 1) = top a M := by
      rw [Nat.cast_succ]
      unfold top
      ring
    have hle : exp (a * ((M : ℝ) + 1)) ≤ exp (top a M) := by
      apply Real.exp_le_exp.mpr
      unfold top
      exact mul_le_mul_of_nonneg_left (by linarith) ha
    rw [Finset.sum_range_succ, ← add_assoc, ih, hstep]
    unfold strip
    by_cases h : f x < exp (a * ((M : ℝ) + 1))
    · simp [h, not_le.mpr h, h.trans_le hle]
    · simp [h, le_of_not_gt h]

theorem split_strip {f : Ω → ℝ} (hf : Part μ f) {a : ℝ} (ha : 1024 ≤ a) :
    ∃ M : ℕ, f =ᵐ[μ] (fun x => base f a x + ∑ i ∈ Finset.range M, strip f a i x) := by
  obtain ⟨B, hB⟩ := hf.bdd
  obtain ⟨M, hM⟩ := exists_nat_gt B
  have ha0 : 0 ≤ a := by linarith
  have hcut : B < exp (a * ((M : ℝ) + 1)) := by
    have hm : 0 ≤ (M : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ a by linarith) hm
    linarith only [hM, hmul, Real.add_one_le_exp (a * ((M : ℝ) + 1))]
  refine ⟨M, ?_⟩
  filter_upwards [hB] with x hx
  change f x = base f a x + ∑ i ∈ Finset.range M, strip f a i x
  rw [base_add_strips f ha0 x M, if_pos (hx.trans_lt hcut)]

private theorem eta_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ eta u := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]
    simp [eta]
  · have hlog := Real.add_one_le_exp (-log u)
    rw [Real.exp_neg, Real.exp_log h] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu
    rw [mul_inv_cancel₀ h.ne'] at hmul
    unfold eta
    linarith only [hmul]

theorem strip_cost {a u : ℝ} (ha : 1024 ≤ a) (hu : 0 ≤ u) (M : ℕ) :
    ∑ i ∈ Finset.range M, top a i * strip (fun _ : Unit => u) a i () ≤ 4 * eta u := by
  have ha0 : 0 ≤ a := by linarith
  by_cases h : u < exp a
  · have hz : (∑ i ∈ Finset.range M, top a i * strip (fun _ : Unit => u) a i ()) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hlt : u < exp (a * ((i : ℝ) + 1)) := by
        refine h.trans_le (Real.exp_le_exp.mpr ?_)
        have hi : 0 ≤ a * (i : ℝ) := mul_nonneg ha0 (Nat.cast_nonneg _)
        linarith only [hi]
      simp [strip, not_le.mpr hlt]
    rw [hz]
    exact mul_nonneg (by norm_num) (eta_nonneg_of_nonneg hu)
  · have hlow : exp a ≤ u := le_of_not_gt h
    have hpos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hlow
    have hlog : a ≤ log u := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hpos]
      exact hlow
    have hsum : (∑ i ∈ Finset.range M, strip (fun _ : Unit => u) a i ()) ≤ u := by
      have he := base_add_strips (fun _ : Unit => u) ha0 () M
      have hb : base (fun _ : Unit => u) a () = 0 := by
        simp [base, h]
      rw [hb, zero_add] at he
      rw [he]
      split
      · exact le_rfl
      · exact hu
    have hcoef : 0 ≤ 4 * (log u - 1) := by
      linarith only [ha, hlog]
    calc
      _ ≤ ∑ i ∈ Finset.range M,
          4 * (log u - 1) * strip (fun _ : Unit => u) a i () := by
        apply Finset.sum_le_sum
        intro i _
        unfold strip
        split
        · rename_i hi
          have hbound : a * ((i : ℝ) + 1) ≤ log u := by
            apply Real.exp_le_exp.mp
            rw [Real.exp_log hpos]
            exact hi.1
          apply mul_le_mul_of_nonneg_right _ hu
          unfold top
          linarith only [ha, hlog, hbound]
        · simp
      _ = 4 * (log u - 1) *
          (∑ i ∈ Finset.range M, strip (fun _ : Unit => u) a i ()) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (log u - 1) * u := mul_le_mul_of_nonneg_left hsum hcoef
      _ ≤ 4 * eta u := by
        unfold eta
        linarith

end Tightening

end KacRelaxation
