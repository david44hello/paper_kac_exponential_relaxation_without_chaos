-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleAverage

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ}

theorem integrable_turn (e : Edge n) {f : Field n}
    (hm : Measurable f) (hi : Integrable f (σ n)) :
    ∀ᵐ x ∂σ n, Integrable (fun θ => f (turn e.1 e.2.val x θ)) angleLaw := by
  let _ := walk_probability n
  let _ := angleLaw_probability
  have h := circle_joint e hm hi
  exact ((integrable_prod_iff h.aestronglyMeasurable).mp h).1

theorem circle_mono (e : Edge n) {f g : Field n}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f (σ n)) (hj : Integrable g (σ n))
    (hl : ∀ᵐ x ∂σ n, f x ≤ g x) :
    ∀ᵐ x ∂σ n, circle e f x ≤ circle e g x := by
  let _ := walk_probability n
  let _ := angleLaw_probability
  let T : Walk n × ℝ → Walk n := fun p => turn e.1 e.2.val p.1 p.2
  have hm : Measurable T := measurable_turn_prod e.1 e.2.val
  have ha : ∀ᵐ p ∂(σ n).prod angleLaw, f (T p) ≤ g (T p) := by
    rw [ae_iff]
    have hm' : MeasurableSet {p | ¬ f (T p) ≤ g (T p)} :=
      (measurableSet_le (hf.comp hm) (hg.comp hm)).compl
    rw [Measure.prod_apply_symm hm']
    refine Eq.trans (b := ∫⁻ _θ : ℝ, (0 : ENNReal) ∂angleLaw) ?_ (by simp)
    apply lintegral_congr
    intro θ
    have hturn := turn_preserves e.1 e.2.val (Finset.mem_Ioi.mp e.2.property).ne θ
    exact ae_iff.mp (hturn.quasiMeasurePreserving.ae hl)
  filter_upwards [integrable_turn e hf hi, integrable_turn e hg hj, Measure.ae_ae_of_ae_prod ha]
    with x hfx hgx hx
  exact integral_mono_ae hfx hgx hx

end KacRelaxation.Sphere
