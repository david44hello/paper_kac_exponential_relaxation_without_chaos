-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SplitCost
public import KacRelaxation.Proofs.DefectLevel
public import KacRelaxation.Proofs.AddLevel
public import KacRelaxation.Proofs.SumLevel
public import KacRelaxation.Proofs.SumMass
public import KacRelaxation.Proofs.BaseSquare

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : (Ω → ℝ) → Ω → ℝ} {S : (Ω → ℝ) → Prop}

private theorem base_estimate {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) (hs : S f)
    (stable : Stable S) {a : ℝ} (ha : 1024 ≤ a) (gap : Gap μ S P a)
    (M : ℕ) (split : f =ᵐ[μ] fun x => base f a x + ∑ i ∈ Finset.range M, strip f a i x) :
    square μ (P (base f a)) ≤ H μ f / 32 := by
  have hf' : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  obtain ⟨hbase, hstrip, _, _⟩ := strips_part hf' a
  have hs' := (strip_stable stable hs a).1
  have hmass := mass_split ha hf hbase hstrip M split (mass_cost hf hb ha M)
  refine (gap _ hbase hs').trans ?_
  have hz : 0 < exp a := Real.exp_pos a
  have hsc := mul_le_mul_of_nonneg_left (base_square hf hb ha)
    (show 0 ≤ (128 * exp a)⁻¹ by positivity)
  have he : (128 * exp a)⁻¹ * (2 * exp a * H μ f) = H μ f / 64 := by field_simp; ring
  rw [he] at hsc
  linarith [H_nonneg hf]

private theorem high_estimate {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) (hs : S f)
    (act : Action μ P) (stable : Stable S) {a C : ℝ} (ha : 1024 ≤ a)
    (hc : 1024*C ≤ a) (hd : Defect μ S P C) (M : ℕ) :
    plusH μ (fun x => ∑ i ∈ Finset.range M, P (strip f a i) x) ≤ H μ f / 32 := by
  have hf' : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  obtain ⟨_, hstrip, hcap, hle⟩ := strips_part hf' a
  have hs' := (strip_stable stable hs a).2
  have hi (i : ℕ) : plusH μ (P (strip f a i)) ≤
      top a i / 256 * mass μ (P (strip f a i)) := by
    rw [act.integral _ (hstrip i)]
    have hat : a ≤ top a i := by
      unfold top
      exact le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    refine defect_level act stable (ha.trans hat) (hc.trans hat) hd (hstrip i) (hs' i)
      (hcap i) ?_
    exact (integral_mono_ae (hstrip i).integrable hf'.integrable (hle i)).trans hf.mass.le
  refine (plusH_sum ha M _ (fun i => act.maps _ (hstrip i)) hi).trans ?_
  have hcost := mass_cost hf hb ha M
  have he (i : ℕ) := act.integral _ (hstrip i)
  simp_rw [he]
  linarith

/-- Removing an additive error in an entropy estimate by a spectral gap.
The threshold a and the coefficient C are uniform in the input density. -/
theorem halve (act : Action μ P) (stable : Stable S)
    {a C : ℝ} (ha : 1024 ≤ a) (hc : 1024*C ≤ a)
    (hd : Defect μ S P C) (gap : Gap μ S P a)
    {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) (hs : S f) :
    H μ (P f) ≤ H μ f / 2 := by
  have hf' : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hp := act.maps _ hf'
  have hdf : Density μ (P f) :=
    ⟨hp.meas, hp.nonneg, (act.integral f hf').trans hf.mass⟩
  obtain ⟨M, split⟩ := split_strip hf' ha
  obtain ⟨hbase, hstrip, _, _⟩ := strips_part hf' a
  have hy := Part.sum (Finset.range M) (fun i => P (strip f a i))
    (fun i _ => act.maps _ (hstrip i))
  have total := add_entropy hdf hp.bdd (act.maps _ hbase) hy (pushed_split act hf' split)
  linarith [base_estimate hf hb hs stable ha gap M split,
    high_estimate hf hb hs act stable ha hc hd M, H_nonneg hf]

end KacRelaxation.Tightening
