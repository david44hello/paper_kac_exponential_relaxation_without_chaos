-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedPoint
public import KacRelaxation.Proofs.FixedExit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

lemma charge_integrable (hf : Measurable f) (hg : Measurable g) (s p u : ℝ) :
    Integrable (charge f g s p u) μ :=
  (integrable_const _).indicator (measurable_level hf hg _ _ _)

lemma charge_integral (hf : Measurable f) (hg : Measurable g) (s p u : ℝ) :
    (∫ x, charge f g s p u x ∂μ) = exp (u+1) * (u+1) * μ.real (level f g s p u) := by
  rw [charge, integral_indicator (measurable_level hf hg _ _ _), setIntegral_const,
    smul_eq_mul, mul_comm]

lemma summed (hf : Density μ f) (hb : Bdd μ f) (hi : Integrable (rootCost f) μ)
    (hg : Measurable g) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hgi : Integrable g μ)
    (hT : 0 ≤ T) (hp : 0 < p) (hs : s < 1)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hc : ∀ i : ℕ, (∫ x, charge f g s p (T+i) x ∂μ) ≤ C * r ^ i) :
    H μ f ≤ (√(exp T) + 1)^2 * (∫ x, rootCost f x ∂μ) +
      (p * ((1-s)/2))⁻¹ * (∫ x, g x ∂μ) + C * (1-r)⁻¹ := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have hu : B < exp (T + N) := by linarith [add_one_le_exp (T + N)]
  have hci (i : ℕ) := charge_integrable (μ:=μ) hf.meas hg s p (T+i)
  have hsum := integrable_finsetSum (Finset.range N) (fun i _ => hci i)
  have hη := ((finite_of_bdd hf ⟨B,hB⟩).sub (density_integrable hf)).add
    (integrable_const (1:ℝ))
  have hle : (∫ x, f x * log (f x) - f x + 1 ∂μ) ≤
      ∫ x, (√(exp T) + 1)^2 * rootCost f x + (p * ((1-s)/2))⁻¹ * g x +
        ∑ i ∈ Finset.range N, charge f g s p (T+i) x ∂μ := by
    apply integral_mono_ae hη (((hi.const_mul _).add (hgi.const_mul _)).add hsum)
    filter_upwards [hf.nonneg,hg0,hB] with x hx hxg hxb
    exact charge_point hT hp hs x hx hxg N (hxb.trans_lt hu)
  have hu₀ : Integrable (fun x => f x * log (f x) - f x) μ :=
    (finite_of_bdd hf ⟨B,hB⟩).sub (density_integrable hf)
  have hu₁ : Integrable (fun x => (√(exp T)+1)^2 * rootCost f x + (p*((1-s)/2))⁻¹ * g x) μ :=
    (hi.const_mul _).add (hgi.const_mul _)
  rw [integral_add hu₀ (integrable_const _),
    integral_sub (finite_of_bdd hf ⟨B,hB⟩) (density_integrable hf), hf.mass,
    integral_const, probReal_univ, one_smul, sub_add_cancel,
    integral_add hu₁ hsum,
    integral_add (hi.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => hci i)] at hle
  refine hle.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range N, C * r^i := Finset.sum_le_sum (fun i _ => hc i)
    _ = C * ∑ i ∈ Finset.range N, r^i := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have ht := hasSum_geometric_of_lt_one hr hr'
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← ht.tsum_eq]
      exact ht.summable.sum_le_tsum _ (fun i _ => pow_nonneg hr i)

end Shell

end KacRelaxation
