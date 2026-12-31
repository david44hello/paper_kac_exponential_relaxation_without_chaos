-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ActionOrder
public import KacRelaxation.Proofs.EntropyDual
public import KacRelaxation.Proofs.EtaPart

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : (Ω → ℝ) → Ω → ℝ}

theorem pushed_tangent (act : Action μ P) {f : Ω → ℝ} (hf : Part μ f) (s : ℝ) :
    ∀ᵐ x ∂μ, s * P f x + 1 ≤ P (fun y => eta (f y)) x + exp s := by
  let g := fun y => eta (f y)
  have hg : Part μ g := hf.eta_part
  have h1 : Part μ (fun _ => 1) := Part.const zero_le_one
  have he : Part μ (fun _ => exp s) := Part.const (exp_pos s).le
  rcases le_total 0 s with h | h
  · have hleft := hf.scale h
    have hm := act.mono (hleft.add h1) (hg.add he) (by
      filter_upwards [hf.nonneg] with x hx
      exact eta_tangent hx s)
    filter_upwards [hm, act.add _ _ hleft h1, act.add _ _ hg he, act.scale f hf s h,
      act.const zero_le_one, act.const (exp_pos s).le] with x hx hl hr hs h1' he'
    change P _ x ≤ P _ x at hx
    rw [hl, hr, hs, h1', he'] at hx
    exact hx
  · have hs' : 0 ≤ -s := neg_nonneg.mpr h
    have hright := hf.scale hs'
    have hm := act.mono h1 ((hg.add he).add hright) (by
      filter_upwards [hf.nonneg] with x hx
      change (1 : ℝ) ≤ eta (f x) + exp s + -s * f x
      linarith [eta_tangent hx s])
    filter_upwards [hm, act.add _ _ (hg.add he) hright, act.add _ _ hg he, act.scale f hf (-s) hs',
      act.const zero_le_one, act.const (exp_pos s).le] with x hx hl hr hs h1' he'
    change P _ x ≤ P _ x at hx
    rw [hl, hr, hs, h1', he'] at hx
    change s * P f x + 1 ≤ P g x + exp s
    linarith

/-- Entropy cannot increase under a positive mass-preserving step that preserves upper bounds. -/
theorem Action.entropy_le (act : Action μ P) {f : Ω → ℝ}
    (hf : Density μ f) (hb : Bdd μ f) : H μ (P f) ≤ H μ f := by
  have hfp : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hg := act.maps f hfp
  have hd : Density μ (P f) := ⟨hg.meas, hg.nonneg, (act.integral f hfp).trans hf.mass⟩
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, (q : ℝ) * P f x + 1 ≤ P (fun y => eta (f y)) x + exp q :=
    ae_all_iff.mpr fun q => pushed_tangent act hfp q
  rw [← int_eta hd hg.bdd, ← int_eta hf hb]
  refine (integral_mono_ae hg.eta_part.integrable
    (act.maps _ hfp.eta_part).integrable ?_).trans (act.integral _ hfp.eta_part).le
  filter_upwards [hg.nonneg, hall] with x hx hq
  exact eta_sup hx hq

end KacRelaxation.Tightening
