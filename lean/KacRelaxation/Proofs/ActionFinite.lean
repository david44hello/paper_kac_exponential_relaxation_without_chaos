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

private theorem part_partial_sum (M : ℕ) (g : Ω → ℝ) (y : ℕ → Ω → ℝ)
    (hg : Part μ g) (hy : ∀ i, Part μ (y i)) :
    Part μ (fun x => g x + ∑ i ∈ Finset.range M, y i x) := by
  induction M with
  | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hg
  | succ M ih =>
      simp only [Finset.sum_range_succ, ← add_assoc]
      refine ⟨ih.meas.add (hy M).meas, ?_, ?_⟩
      · filter_upwards [ih.nonneg, (hy M).nonneg] with x hx hMx
        exact add_nonneg hx hMx
      · obtain ⟨B, hB⟩ := ih.bdd
        obtain ⟨C, hC⟩ := (hy M).bdd
        refine ⟨B + C, ?_⟩
        filter_upwards [hB, hC] with x hx hMx
        exact add_le_add hx hMx

theorem map_finite {P : (Ω → ℝ) → Ω → ℝ} (ha : Action μ P)
    (M : ℕ) (g : Ω → ℝ) (y : ℕ → Ω → ℝ)
    (hg : Part μ g) (hy : ∀ i, Part μ (y i)) :
    P (fun x => g x + ∑ i ∈ Finset.range M, y i x) =ᵐ[μ]
      (fun x => P g x + ∑ i ∈ Finset.range M, P (y i) x) := by
  induction M with
  | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using
        (show P g =ᵐ[μ] P g from Filter.EventuallyEq.rfl)
  | succ M ih =>
      simp only [Finset.sum_range_succ, ← add_assoc]
      have hstep := ha.add _ _ (part_partial_sum M g y hg hy) (hy M)
      filter_upwards [hstep, ih] with x hx hix
      exact hx.trans (congrArg (fun z : ℝ => z + P (y M) x) hix)

theorem strip_stable {S : (Ω → ℝ) → Prop} (hs : Stable S) {f : Ω → ℝ} (hf : S f)
    (a : ℝ) : S (base f a) ∧ ∀ i, S (strip f a i) := by
  constructor
  · exact hs f hf (base id a)
  · intro i
    exact hs f hf (strip id a i)

end Tightening

end KacRelaxation
