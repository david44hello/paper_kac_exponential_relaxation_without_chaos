-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Order
public import KacRelaxation.Proofs.TripleResult
public import KacRelaxation.Proofs.ColdResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Reduction of the lower bound in Theorem 4.3 to the analytic inputs,
the small-system estimate and the comparison using a fourth particle. -/
theorem order_reduction {γ a m : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (heat : Triples.Inputs) (blocks : BlockLaw)
    (few : FewParticles γ a m) (four : FourthEstimate γ a m) : OrderLower γ a m :=
  order_of_triples hγ hg (weighted_triples heat)
    (cold_from_fourth hγ (by linarith) (fun n hn => (heat n hn).1) blocks four) few

end KacRelaxation
