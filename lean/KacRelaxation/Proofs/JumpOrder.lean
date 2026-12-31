-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GainMaster
public import KacRelaxation.Proofs.GainODE
public import KacRelaxation.Proofs.TestOrder

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J L : (Ω → ℝ) → Ω → ℝ} {q : ℝ} {F G : ℝ → Ω → ℝ}

/-- The scalar equations seen on tests with range in the unit interval. -/
def TestFlow (μ : Measure Ω) (J : (Ω → ℝ) → Ω → ℝ) (q : ℝ)
    (F : ℝ → Ω → ℝ) : Prop :=
  ∀ φ, Test φ →
  ContinuousOn (fun t => meanTest μ (F t) φ) (Ici 0) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (fun r => meanTest μ (F r) φ)
      (q * (meanTest μ (F t) (J φ) - meanTest μ (F t) φ)) t

theorem jump_order (hj : Jump μ L J q)
    (hF : TestFlow μ J q F) (hG : TestFlow μ J q G)
    (hf : ∀ t, 0 ≤ t → Density μ (F t))
    (hg : ∀ t, 0 ≤ t → Measurable (G t) ∧ Integrable (G t) μ ∧ ∀ᵐ x ∂μ, 0 ≤ G t x)
    (h0 : ∀ᵐ x ∂μ, F 0 x ≤ G 0 x) :
    ∀ t, 0 ≤ t → ∀ᵐ x ∂μ, F t x ≤ G t x := by
  let I := {φ : Ω → ℝ // Test φ}
  let A : I → I := fun φ => ⟨J φ.val, hj.maps _ φ.property⟩
  let u (φ : I) (t : ℝ) := meanTest μ (F t) φ.val - meanTest μ (G t) φ.val
  have hle (φ : I) (t : ℝ) (ht : 0 ≤ t) : u φ t ≤ 1 := by
    have hpos : 0 ≤ meanTest μ (G t) φ.val := by
      apply integral_nonneg_of_ae
      filter_upwards [(hg t ht).2.2] with x hx
      exact mul_nonneg (φ.property.2 x).1 hx
    exact (sub_le_self _ hpos).trans (mean_bounds (hf t ht) φ.property).2.1
  have hinit (φ : I) : u φ 0 ≤ 0 := by
    apply sub_nonpos.mpr
    obtain ⟨hm, hi, hn⟩ := hg 0 le_rfl
    have hgi : Integrable (fun x => φ.val x * G 0 x) μ := by
      refine hi.mono' (φ.property.1.mul hm).aestronglyMeasurable ?_
      filter_upwards [hn] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (φ.property.2 x).1 hx)]
      exact mul_le_of_le_one_left hx (φ.property.2 x).2
    apply integral_mono_ae (mean_bounds (hf 0 le_rfl) φ.property).2.2 hgi
    filter_upwards [h0] with x hx
    exact mul_le_mul_of_nonneg_left hx (φ.property.2 x).1
  have hcont (φ : I) : ContinuousOn (u φ) (Ici 0) :=
    (hF _ φ.property).1.sub (hG _ φ.property).1
  have hder (φ : I) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (u φ) (q * (u (A φ) t - u φ t)) t := by
    convert ((hF _ φ.property).2 t ht).sub ((hG _ φ.property).2 t ht) using 1
    dsimp only [u, A]
    ring
  have h := gain_ode A hj.freq u hle hinit hcont hder
  intro t ht
  apply mean_order (hf t ht).meas (hg t ht).1 (density_integrable (hf t ht)) (hg t ht).2.1
  intro φ hp
  exact sub_nonpos.mp (h ⟨φ, hp⟩ t ht)

theorem jump_cap [IsProbabilityMeasure μ] (hj : Jump μ L J q)
    (hm : Master μ L F) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ᵐ x ∂μ, F 0 x ≤ B) :
    ∀ t, 0 ≤ t → ∀ᵐ x ∂μ, F t x ≤ B := by
  have hs : TestFlow μ J q (fun _ _ => B) := by
    intro φ hp
    refine ⟨continuousOn_const, ?_⟩
    intro t _
    have he : meanTest μ (fun _ => B) (J φ) = meanTest μ (fun _ => B) φ := by
      simp only [meanTest, integral_mul_const, hj.stationary φ hp]
    rw [he, sub_self, mul_zero]
    exact hasDerivAt_const _ _
  exact jump_order hj (fun _ => gain_equation hj hm) hs hm.1
    (fun _ _ => ⟨measurable_const, integrable_const B, ae_of_all _ fun _ => hB⟩) h0

theorem jump_unique (hj : Jump μ L J q) (hm : Master μ L F) (hn : Master μ L G)
    (h0 : F 0 =ᵐ[μ] G 0) : ∀ t, 0 ≤ t → F t =ᵐ[μ] G t := by
  have hreg {H : ℝ → Ω → ℝ} (h : Master μ L H) (t : ℝ) (ht : 0 ≤ t) :=
    And.intro (h.1 t ht).meas (And.intro (density_integrable (h.1 t ht)) (h.1 t ht).nonneg)
  have hf : TestFlow μ J q F := fun _ => gain_equation hj hm
  have hg : TestFlow μ J q G := fun _ => gain_equation hj hn
  intro t ht
  filter_upwards [jump_order hj hf hg hm.1 (hreg hn) h0.le t ht,
    jump_order hj hg hf hn.1 (hreg hm) h0.symm.le t ht] with x hx hy
  exact le_antisymm hx hy

end KacRelaxation
