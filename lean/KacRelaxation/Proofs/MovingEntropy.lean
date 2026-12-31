-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.L1Subseq
public import KacRelaxation.Proofs.SmoothLimit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem moving_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {F : ℕ → Ω → ℝ} {B : ℝ} (_hB : 0 < B)
    (hf : Density μ f) (hF : ∀ j, Density μ (F j)) (hc : ∀ j, ∀ᵐ v ∂μ, F j v ≤ B)
    (hl : Tendsto (fun j => ∫ v, |F j v - f v| ∂μ) atTop (𝓝 0)) :
    (∀ᵐ v ∂μ, f v ≤ B) ∧
    Tendsto (fun j : ℕ => smoothH μ (1/((j:ℝ)+1)) (F j)) atTop (𝓝 (H μ f)) := by
  constructor
  · obtain ⟨k,_,ha⟩ := Tightening.distOne_subseq hf hF hl
    filter_upwards [ha, ae_all_iff.mpr hc] with v hv hvc
    exact le_of_tendsto hv (Eventually.of_forall fun j => hvc (k j))
  refine tendsto_of_subseq_tendsto fun i hi => ?_
  obtain ⟨k,hk,ha⟩ := Tightening.distOne_subseq hf (fun j => hF (i j)) (hl.comp hi)
  refine ⟨k, ?_⟩
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Continuous (fun z : ℝ => z * log z) := continuous_mul_log
  have hK : IsCompact (Icc (0:ℝ) (B+1)) := isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hm.continuousOn
  unfold smoothH H
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_
    (integrable_const C) ?_ ?_
  · intro j
    exact (hm.measurable.comp ((hF (i (k j))).meas.add measurable_const)).aestronglyMeasurable
  · intro j
    filter_upwards [(hF (i (k j))).nonneg, hc (i (k j))] with v hv hv'
    have h1 (r : ℕ) : ε r ≤ 1 := by
      unfold ε
      rw [div_le_iff₀ (by positivity : 0 < (r:ℝ)+1),one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg r)
    exact hC (F (i (k j)) v + ε (i (k j))) ⟨add_nonneg hv (by unfold ε; positivity),
      add_le_add hv' (h1 _)⟩
  · filter_upwards [ha] with v hv
    have ht := hv.add (he.comp (hi.comp hk.tendsto_atTop))
    rw [add_zero] at ht
    exact (hm.tendsto (f v)).comp ht

end KacRelaxation
