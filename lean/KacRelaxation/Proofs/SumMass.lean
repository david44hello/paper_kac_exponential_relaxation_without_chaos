-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.Bounded

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mass_split {f g : Ω → ℝ} {y : ℕ → Ω → ℝ} {a : ℝ} (ha : 1024 ≤ a)
    (hf : Density μ f) (hg : Part μ g) (hy : ∀ i, Part μ (y i)) (M : ℕ)
    (hs : f =ᵐ[μ] fun x => g x + ∑ i ∈ Finset.range M, y i x)
    (hc : ∑ i ∈ Finset.range M, top a i * mass μ (y i) ≤ 4 * H μ f) :
    (mass μ g - 1)^2 ≤ H μ f / 256 := by
  let p : ℝ := ∑ i ∈ Finset.range M, mass μ (y i)
  have hy0 (i : ℕ) : 0 ≤ mass μ (y i) :=
    integral_nonneg_of_ae (hy i).nonneg
  have hg0 : 0 ≤ mass μ g :=
    integral_nonneg_of_ae hg.nonneg
  have hp0 : 0 ≤ p :=
    Finset.sum_nonneg fun i _ => hy0 i
  have hsum : (∫ x, ∑ i ∈ Finset.range M, y i x ∂μ) =
      ∑ i ∈ Finset.range M, mass μ (y i) := by
    unfold mass
    apply integral_finsetSum
    intro i _
    exact (hy i).integrable
  have htotal : mass μ g + p = 1 := by
    have heq : (∫ x, g x + ∑ i ∈ Finset.range M, y i x ∂μ) = 1 :=
      (integral_congr_ae hs).symm.trans hf.mass
    rw [integral_add hg.integrable
      (Part.sum (Finset.range M) y (fun i _ => hy i)).integrable, hsum] at heq
    exact heq
  have hp1 : p ≤ 1 := by
    linarith only [htotal, hg0]
  have hsq : p ^ 2 ≤ p := by
    rw [sq]
    exact mul_le_of_le_one_right hp0 hp1
  have htop (i : ℕ) : 1024 ≤ top a i := by
    unfold top
    have ha0 : 0 ≤ a := by linarith only [ha]
    have hi : 0 ≤ (i : ℝ) := by positivity
    exact ha.trans (le_mul_of_one_le_right ha0 (by linarith only [hi]))
  have hcost : 1024 * p ≤ 4 * H μ f := by
    apply le_trans _ hc
    dsimp only [p]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (htop i) (hy0 i)
  have hdiff : mass μ g - 1 = -p := by
    linarith only [htotal]
  rw [hdiff, neg_sq]
  linarith only [hsq, hcost]

end Tightening

end KacRelaxation
