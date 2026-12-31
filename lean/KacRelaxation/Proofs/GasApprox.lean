-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Normalize
public import KacRelaxation.Proofs.GasFatou

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {γ : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- A common approximation for the two clauses of GasSolution. -/
theorem gas_approximation (hb : Profile b) (hF : GasSolution γ b F) :
    (∀ t, 0 ≤ t → Density (πN n) (F t)) ∧
    ∃ (B : ℕ → Kernel) (G : ℕ → ℝ → Gas n → ℝ),
      (∀ j, Cutoff (B j)) ∧ (∀ j, CutSolution γ (B j) (G j)) ∧ (∀ j, G j 0 = F 0) ∧
      (∀ v w u, ∀ᶠ j in atTop, rate γ (B j) v w u = rate γ b v w u) ∧
      ∀ t, 0 ≤ t → Tendsto (fun j => ∫ v, |G j t v - F t v| ∂πN n) atTop (𝓝 0) := by
  rcases hF with ⟨hc,hcF⟩|⟨hd,_,G,hG,hl⟩
  · refine ⟨hcF.1.1,fun _ => b,fun _ => F,fun _ => hc,fun _ => hcF,fun _ => rfl,
      fun _ _ _ => Eventually.of_forall (fun _ => rfl),?_⟩
    intro t _
    simp
  · refine ⟨hd,fun j => truncate b (j+1),fun j => G (j+1),
      fun _ => truncated_cutoff hb (by omega),fun j => (hG _).1,fun j => (hG _).2,
      ?_,fun t ht => (hl t ht).comp (tendsto_add_atTop_nat 1)⟩
    exact rate_eventual γ

end KacRelaxation
