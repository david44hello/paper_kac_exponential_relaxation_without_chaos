-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.WeightedScalar
public import KacRelaxation.Proofs.EntropySum

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma plusH_integrable {f : Ω → ℝ} (hf : Part μ f) :
    Integrable (fun x => f x * log (1 + f x)) μ := by
  apply hf.comp (g := fun t : ℝ => t * log (1 + t))
  have h : ContinuousOn (fun t : ℝ => 1 + t) (Ici 0) := by
    fun_prop
  refine continuousOn_id.mul (h.log ?_)
  intro t ht
  change 0 ≤ t at ht
  change 1 + t ≠ 0
  positivity

theorem plusH_sum {a : ℝ} (ha : 1024 ≤ a) (M : ℕ) (y : ℕ → Ω → ℝ)
    (hy : ∀ i, Part μ (y i))
    (hi : ∀ i, plusH μ (y i) ≤ top a i / 256 * mass μ (y i)) :
    plusH μ (fun x => ∑ i ∈ Finset.range M, y i x) ≤
      (∑ i ∈ Finset.range M, top a i * mass μ (y i)) / 128 := by
  have hsum : Part μ (fun x => ∑ i ∈ Finset.range M, y i x) :=
    Part.sum (Finset.range M) y (fun i _ => hy i)
  have hnonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ y i x :=
    ae_all_iff.mpr (fun i => (hy i).nonneg)
  let z : ℕ → Ω → ℝ := fun i x =>
    y i x * log (1 + y i x) + y i x * (top a i / 1024)
  have hz (i : ℕ) : Integrable (z i) μ :=
    (plusH_integrable (hy i)).add
      ((hy i).integrable.mul_const (top a i / 1024))
  calc
    plusH μ (fun x => ∑ i ∈ Finset.range M, y i x)
        ≤ ∫ x, ∑ i ∈ Finset.range M, z i x ∂μ := by
          unfold plusH
          refine integral_mono_ae (plusH_integrable hsum) ?_ ?_
          · apply integrable_finsetSum
            exact fun i _ => hz i
          · filter_upwards [hnonneg] with x hx
            exact weighted_strips ha M (fun i => y i x) (fun i _ => hx i)
    _ = ∑ i ∈ Finset.range M, ∫ x, z i x ∂μ := by
          apply integral_finsetSum
          exact fun i _ => hz i
    _ ≤ (∑ i ∈ Finset.range M, top a i * mass μ (y i)) / 128 := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [z]
          rw [integral_add (plusH_integrable (hy i))
            ((hy i).integrable.mul_const (top a i / 1024)), integral_mul_const]
          change plusH μ (y i) + mass μ (y i) * (top a i / 1024) ≤
            top a i * mass μ (y i) / 128
          have ht : 0 ≤ top a i := by
            unfold top
            exact mul_nonneg (by linarith) (by positivity)
          have hm : 0 ≤ mass μ (y i) :=
            integral_nonneg_of_ae (hy i).nonneg
          linarith only [hi i, mul_nonneg ht hm]

end Tightening

end KacRelaxation
