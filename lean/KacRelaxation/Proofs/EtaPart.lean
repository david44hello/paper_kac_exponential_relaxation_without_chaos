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

theorem Part.eta_part {f : Ω → ℝ} (hf : Part μ f) :
    Part μ (fun x => eta (f x)) := by
  have hcont : Continuous eta := by
    unfold eta
    exact (continuous_mul_log.sub continuous_id).add continuous_const
  refine ⟨hcont.measurable.comp hf.meas, ?_, ?_⟩
  · filter_upwards [hf.nonneg] with x hx
    have h : 0 ≤ InformationTheory.klFun (f x) := by
      apply InformationTheory.klFun_nonneg
      exact hx
    unfold InformationTheory.klFun at h
    unfold eta
    linarith only [h]
  · obtain ⟨B, hB⟩ := hf.bdd
    have hcompact : IsCompact (eta '' Icc (0 : ℝ) B) :=
      isCompact_Icc.image hcont
    obtain ⟨C, hC⟩ := hcompact.bddAbove
    refine ⟨C, ?_⟩
    filter_upwards [hf.nonneg, hB] with x hx hxB
    exact hC ⟨f x, ⟨hx, hxB⟩, rfl⟩

theorem Part.const {c : ℝ} (hc : 0 ≤ c) : Part μ (fun _ => c) := by
  refine ⟨measurable_const, ?_, ?_⟩
  · exact ae_of_all μ (fun _ => hc)
  · exact ⟨c, ae_of_all μ (fun _ => le_rfl)⟩

end Tightening

end KacRelaxation
