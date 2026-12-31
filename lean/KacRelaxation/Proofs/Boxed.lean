-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleJensen
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- A bounded representative, so restriction along a lower-dimensional
sphere can be used without choosing versions on every slice. -/
structure Boxed (f : Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, f x ∈ Icc 0 B

namespace Boxed
variable {f : Ω → ℝ}

theorem part (hf : Boxed f B) (μ : Measure Ω) : Tightening.Part μ f :=
  ⟨hf.meas, ae_of_all _ fun x => (hf.bound x).1, B, ae_of_all _ fun x => (hf.bound x).2⟩

theorem integrable [IsProbabilityMeasure μ] (hf : Boxed f B) : Integrable f μ :=
  (hf.part μ).integrable

theorem entropy [IsProbabilityMeasure μ] (hf : Boxed f B) :
    Integrable (fun x => f x * log (f x)) μ :=
  (hf.part μ).comp continuous_mul_log.continuousOn

theorem mean [IsProbabilityMeasure μ] (hf : Boxed f B) :
    (∫ x, f x ∂μ) ∈ Icc 0 B := by
  refine ⟨integral_nonneg (fun x => (hf.bound x).1), ?_⟩
  simpa using integral_mono hf.integrable (integrable_const (μ := μ) B)
    (fun x => (hf.bound x).2)

theorem precomp {X : Type*} [MeasurableSpace X] {u : X → Ω} (hf : Boxed f B)
    (hu : Measurable u) : Boxed (fun x => f (u x)) B :=
  ⟨hf.meas.comp hu, fun x => hf.bound (u x)⟩

end Boxed

variable {n : ℕ} {f : Field n}

theorem turn_meas (e : Edge n) (x : Walk n) :
    Measurable (turn e.1 e.2.val x) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = e.2.val
  · subst k
    simp only [turn, Function.update_self]
    fun_prop
  by_cases hki : k = e.1
  · subst k
    simp only [turn, Function.update_of_ne hkj, Function.update_self]
    fun_prop
  simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact measurable_const

theorem circle_meas (e : Edge n) (hf : Measurable f) : Measurable (circle e f) := by
  let _ := angleLaw_probability
  exact ((hf.comp (measurable_turn_prod e.1 e.2.val)).stronglyMeasurable.integral_prod_right'
    (ν := angleLaw)).measurable

theorem Boxed.orbit (hf : Boxed f B) (e : Edge n) (x : Walk n) :
    Boxed (fun θ => f (turn e.1 e.2.val x θ)) B := hf.precomp (turn_meas e x)

theorem Boxed.avg (hf : Boxed f B) (e : Edge n) : Boxed (circle e f) B := by
  let _ := angleLaw_probability
  exact ⟨circle_meas e hf.meas, fun x => (hf.orbit e x).mean⟩

theorem Boxed.avg_density (hf : Boxed f B) (hd : Density (σ n) f) (e : Edge n) :
    Density (σ n) (circle e f) := by
  let _ := walk_probability n
  exact ⟨(hf.avg e).meas, ((hf.avg e).part _).nonneg,
    (circle_integral e hf.meas hf.integrable).2.trans hd.mass⟩

theorem Boxed.gap_meas (hf : Boxed f B) (e : Edge n) : Measurable (defect e f) :=
  (circle_meas e (hf.meas.mul hf.meas.log)).sub ((hf.avg e).meas.mul (hf.avg e).meas.log)

theorem Boxed.gap_nonneg (hf : Boxed f B) (e : Edge n) (x : Walk n) :
    0 ≤ defect e f x := by
  let _ := angleLaw_probability
  have hu := hf.orbit e x
  exact sub_nonneg.mpr (convexOn_mul_log.map_integral_le
    continuous_mul_log.continuousOn isClosed_Ici (hu.part angleLaw).nonneg
    hu.integrable hu.entropy)

theorem Boxed.gap_int (hf : Boxed f B) (e : Edge n) : Integrable (defect e f) (σ n) := by
  let _ := walk_probability n
  exact (circle_integral e (hf.meas.mul hf.meas.log) hf.entropy).1.sub (hf.avg e).entropy

theorem Boxed.gap_eq (hf : Boxed f B) (e : Edge n) :
    (∫ x, defect e f x ∂σ n) = H (σ n) f - H (σ n) (circle e f) := by
  let _ := walk_probability n
  have hc := circle_integral e (f := fun x => f x * log (f x))
    (hf.meas.mul hf.meas.log) hf.entropy
  unfold defect
  rw [integral_sub hc.1 (hf.avg e).entropy, hc.2]
  rfl

end KacRelaxation.Sphere
