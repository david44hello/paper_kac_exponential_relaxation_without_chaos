-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.HardPower
public import KacRelaxation.Proofs.StaticBound
public import KacRelaxation.Proofs.Order
public import KacRelaxation.Proofs.MaxwellDecay
public import KacRelaxation.Proofs.Average

@[expose] public section
noncomputable section
open MeasureTheory

namespace KacRelaxation

theorem gas_energy (n : ℕ) : ∀ᵐ v ∂πN n, energy v = 3 * Count n :=
  (gas_shell n).mono fun _ hv => hv.1

/-- Theorem 4.2 from the fixed-particle comparison, the weighted estimate on triples,
the cold-triple bounds and the estimate separating fast particles. -/
theorem thm_hsD {γ k a m : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hk : 1 < k)
    (few : FewParticles γ a m) (weights : WeightedTriples)
    (cold : ColdTriples γ a m) (linear : GasLinear γ) : HardPower γ k a m := by
  have ho := order_of_triples hγ hγ' weights cold few
  have hs := static_of_linear hγ hγ' linear cold ho
  exact hard_power_of_static hγ hγ' hk hs gas_probability gas_energy (fun _ => gas_permute)

/-- Maxwell-molecule part of Theorem 4.1, with the moment and entropy laws explicit. -/
theorem thm_hs_maxwell {k a m : ℝ} {b : Kernel}
    (hk : 2 ≤ k) (hb : Profile b) (hl : Lower b a m)
    (few : FewParticles 0 a m) (weights : WeightedTriples)
    (cold : ColdTriples 0 a m) (linear : GasLinear 0)
    (entropy : GasEntropyLaw 0 b) (moments : MaxwellMoments b k) : MaxwellDecay b k := by
  have hp := thm_hsD le_rfl zero_le_one (show 1 < k by linarith) few weights cold linear
  exact maxwell_from_power hk hb hl gas_probability gas_energy (fun _ => gas_permute)
    hp entropy moments

/-- Corollary 5.7 with the integrated level estimates explicit. -/
theorem fast_average {γ a m B : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (steps : FastSteps γ a m B) : Average γ a m B :=
  cor_average hγ hγ' gas_probability steps

end KacRelaxation
