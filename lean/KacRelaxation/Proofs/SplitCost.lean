-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Strips
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.ActionFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mass_cost {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f)
    {a : ℝ} (ha : 1024 ≤ a) (M : ℕ) :
    ∑ i ∈ Finset.range M, top a i * mass μ (strip f a i) ≤ 4 * H μ f := by
  have hpart : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hstrip := (strips_part hpart a).2.1
  have hint : Integrable (fun x => eta (f x)) μ := by
    apply hpart.comp
    unfold eta
    exact ((Real.continuous_mul_log.sub continuous_id).add continuous_const).continuousOn
  have hi (i : ℕ) : Integrable (fun x => top a i * strip f a i x) μ :=
    (hstrip i).integrable.const_mul _
  calc
    _ = ∫ x, ∑ i ∈ Finset.range M, top a i * strip f a i x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp only [integral_const_mul, mass]
    _ ≤ ∫ x, 4 * eta (f x) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (hint.const_mul _) ?_
      filter_upwards [hf.nonneg] with x hx
      exact strip_cost ha hx M
    _ = _ := by rw [integral_const_mul, int_eta hf hb]

theorem pushed_split {P : (Ω → ℝ) → Ω → ℝ} (act : Action μ P)
    {f : Ω → ℝ} (hf : Part μ f) {a : ℝ} {M : ℕ}
    (hs : f =ᵐ[μ] fun x => base f a x + ∑ i ∈ Finset.range M, strip f a i x) :
    P f =ᵐ[μ] fun x => P (base f a) x + ∑ i ∈ Finset.range M, P (strip f a i) x := by
  obtain ⟨hb, hstrip, _, _⟩ := strips_part hf a
  exact (act.congr _ _ hf (hb.add (Part.sum _ _ (fun i _ => hstrip i))) hs).trans
    (map_finite act M _ _ hb hstrip)

theorem stable_symmetric {n : ℕ} {X : Type*} [MeasurableSpace X]
    (ν : Measure (Idx n → X)) : Stable (Symmetric ν) := by
  intro f hf g e
  filter_upwards [hf e] with v hv
  exact congrArg g hv

end KacRelaxation.Tightening
