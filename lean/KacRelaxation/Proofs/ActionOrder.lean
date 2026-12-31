-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.Bounded

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Action.mono {P : (Ω → ℝ) → Ω → ℝ} (act : Action μ P) {f g : Ω → ℝ}
    (hf : Part μ f) (hg : Part μ g) (hle : f ≤ᵐ[μ] g) :
    P f ≤ᵐ[μ] P g := by
  let d : Ω → ℝ := fun x => g x - f x
  have hd : Part μ d := by
    refine ⟨hg.meas.sub hf.meas, ?_, ?_⟩
    · filter_upwards [hle] with x hx
      exact sub_nonneg.mpr hx
    · obtain ⟨B, hB⟩ := hg.bdd
      refine ⟨B, ?_⟩
      filter_upwards [hB, hf.nonneg] with x hBx hfx
      exact (sub_le_self (g x) hfx).trans hBx
  have he : g =ᵐ[μ] fun x => f x + d x := by
    filter_upwards [] with x
    change g x = f x + (g x - f x)
    ring
  have hp : P g =ᵐ[μ] fun x => P f x + P d x :=
    (act.congr g _ hg (hf.add hd) he).trans (act.add f d hf hd)
  filter_upwards [hp, (act.maps d hd).nonneg] with x hx hdx
  calc
    P f x ≤ P f x + P d x := le_add_of_nonneg_right hdx
    _ = P g x := hx.symm

theorem Action.const {P : (Ω → ℝ) → Ω → ℝ} (act : Action μ P)
    {c : ℝ} (hc : 0 ≤ c) : P (fun _ => c) =ᵐ[μ] fun _ => c := by
  let k : Ω → ℝ := fun _ => c
  have hk : Part μ k := by
    refine ⟨measurable_const, ?_, ⟨c, ?_⟩⟩
    · exact Eventually.of_forall fun _ => hc
    · exact Eventually.of_forall fun _ => le_rfl
  have hpk := act.maps k hk
  have hle : P k ≤ᵐ[μ] k :=
    act.cap k hk c (Eventually.of_forall fun _ => le_rfl)
  have hnonneg : 0 ≤ᵐ[μ] (fun x => k x - P k x) := by
    filter_upwards [hle] with x hx
    exact sub_nonneg.mpr hx
  have hint : Integrable (fun x => k x - P k x) μ :=
    hk.integrable.sub hpk.integrable
  have hmass : (∫ x, P k x ∂μ) = ∫ x, k x ∂μ :=
    act.integral k hk
  have hz : (∫ x, k x - P k x ∂μ) = 0 := by
    rw [integral_sub hk.integrable hpk.integrable, hmass, sub_self]
  have he := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hz
  filter_upwards [he] with x hx
  change k x - P k x = 0 at hx
  exact (sub_eq_zero.mp hx).symm

end Tightening

end KacRelaxation
