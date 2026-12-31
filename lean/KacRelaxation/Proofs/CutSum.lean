-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutExchange

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {γ : ℝ} {b : Kernel}

theorem gas_generator_sum (hb : Cutoff b) (hγ : 0 ≤ γ)
    (f φ : Gas n → ℝ) {g : Gas n → Gas n → ℝ} (hg : Measurable (Function.uncurry g))
    (hg' : ∃ B, ∀ v w, |g v w| ≤ B)
    (he : ∀ᵐ v ∂πN n, ∀ w, g v w = (φ v - φ w) * f v) :
    (∫ v, gasGenerator γ b φ v * f v ∂πN n) =
      -((Count n - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ p, weighted γ b i j g p ∂(πN n).prod angular) := by
  let _ := angle_probability
  let _ := gas_probability n
  let U := fun (i j : Idx n) (v : Gas n) => ∫ u, weighted γ b i j g (v,u) ∂angular
  have hi (i j : Idx n) := weighted_int hb hγ i j hg hg'
  have hU (i j : Idx n) : Integrable (U i j) (πN n) := (hi i j).integral_prod_left
  calc
    _ = ∫ v, -((Count n - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, U i j v) ∂πN n := by
      refine integral_congr_ae ?_
      filter_upwards [he] with v hv
      simp only [gasGenerator, mul_assoc, Finset.sum_mul, ← integral_mul_const,
        ← mul_neg, ← Finset.sum_neg_distrib, U, ← integral_neg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      apply integral_congr_ae
      filter_upwards with u
      rw [weighted, hv]
      ring
    _ = _ := by
      rw [integral_neg, integral_const_mul,
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hU i j))]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hU i j)]
      exact Finset.sum_congr rfl fun j _ => (integral_prod _ (hi i j)).symm

theorem gas_stationary (h : Balance) (hb : Cutoff b) (hγ : 0 ≤ γ)
    {φ : Gas n → ℝ} (hp : Test φ) :
    (∫ v, gasGenerator γ b φ v ∂πN n) = 0 := by
  let g := fun v w => φ v - φ w
  have hg : Measurable (Function.uncurry g) :=
    (hp.1.comp measurable_fst).sub (hp.1.comp measurable_snd)
  have hg' : ∃ B, ∀ v w, |g v w| ≤ B := by
    refine ⟨1, fun v w => abs_le.mpr ?_⟩
    unfold g
    constructor <;> linarith [(hp.2 v).1,(hp.2 v).2,(hp.2 w).1,(hp.2 w).2]
  have he := gas_generator_sum hb hγ (fun _ => 1) φ hg hg'
    (ae_of_all _ fun v w => (mul_one _).symm)
  have hz (i j : Idx n) (hj : j ∈ Finset.Ioi i) :
      (∫ p, weighted γ b i j g p ∂(πN n).prod angular) = 0 := by
    have hs := weighted_swap h hb hγ (Finset.mem_Ioi.mp hj).ne hg hg'
    have hneg : weighted γ b i j (fun v w => g w v) = fun p => -weighted γ b i j g p := by
      funext p
      unfold weighted g
      ring
    rw [hneg, integral_neg] at hs
    linarith
  simp only [mul_one, Finset.sum_eq_zero (hz _), Finset.sum_const_zero, mul_zero, neg_zero] at he
  exact he

end KacRelaxation
