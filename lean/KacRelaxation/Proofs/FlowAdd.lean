-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Refresh

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem add_joint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure ν] {T : X → Y → X} {W : X → Y → ℝ≥0∞}
    (hT : Measurable (Function.uncurry T)) (hW : Measurable (Function.uncurry W))
    (g : X → X → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (d : X → X → ℝ≥0∞)
    (hd : ∀ v w, d v w ≤ g v w + g w v) :
    (∫⁻ v, ∫⁻ u, W v u * d v (T v u) ∂ν ∂μ) ≤
      (∫⁻ v, ∫⁻ u, W v u * g v (T v u) ∂ν ∂μ) +
      ∫⁻ v, ∫⁻ u, W v u * g (T v u) v ∂ν ∂μ := by
  let a := fun v u => W v u * g v (T v u)
  have ha : Measurable (Function.uncurry a) := joint_meas hg hT hW
  have hm (v : X) : Measurable (a v) := ha.comp
    (show Measurable (fun u : Y => (v,u)) from measurable_const.prodMk measurable_id)
  have ham : Measurable (fun v => ∫⁻ u, W v u * g v (T v u) ∂ν) := ha.lintegral_prod_right'
  rw [← lintegral_add_left ham]
  apply lintegral_mono
  intro v
  dsimp only
  have hh : Measurable (fun u => W v u * g v (T v u)) := hm v
  rw [← lintegral_add_left hh]
  apply lintegral_mono
  intro u
  dsimp only
  rw [← mul_add]
  exact mul_le_mul' le_rfl (hd v _)

end KacRelaxation
