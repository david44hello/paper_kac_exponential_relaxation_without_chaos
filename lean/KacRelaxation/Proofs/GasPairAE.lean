-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutExchange

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

theorem gas_refresh (h : CollisionGeometry) {i j : Idx n} (hij : i ≠ j) :
    MeasurePreserving (fun p : Gas n × V => changePair i j p.1 p.2)
      ((πN n).prod angular) (πN n) := by
  let _ := angle_probability
  let T := fun p : Gas n × V => changePair i j p.1 p.2
  have hm : Measurable T := gas_change_meas i j
  refine ⟨hm, ?_⟩
  ext s hs
  let g := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  have he := h.uniform n i j hij g hg
  have hp := lintegral_prod (μ := πN n) (ν := angular) (fun p => g (T p))
    (hg.comp hm).aemeasurable
  change ((πN n).prod angular).map T s = πN n s
  have hi : (∫⁻ v, g v ∂((πN n).prod angular).map T) = ∫⁻ v, g v ∂πN n := by
    rw [lintegral_map hg hm]
    exact hp.trans he.symm
  simpa only [g, lintegral_indicator hs, setLIntegral_one] using hi

theorem both_gas_states (h : CollisionGeometry) {i j : Idx n} (hij : i ≠ j)
    {P : Gas n → Prop} (hp : ∀ᵐ v ∂πN n, P v) :
    ∀ᵐ p ∂(πN n).prod angular, P p.1 ∧ P (changePair i j p.1 p.2) := by
  let _ := angle_probability
  exact (Measure.quasiMeasurePreserving_fst.ae hp).and
    ((gas_refresh h hij).quasiMeasurePreserving.ae hp)

end KacRelaxation
