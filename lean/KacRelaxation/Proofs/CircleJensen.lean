-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleMono

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere
open MeasureTheory.Measure

private lemma circle_nonneg_ae {n : ℕ} (e : Edge n) {f : Walk n → ℝ}
    (hm : Measurable f) (hp : ∀ᵐ x ∂σ n, 0 ≤ f x) :
    ∀ᵐ x ∂σ n, ∀ᵐ θ ∂angleLaw, 0 ≤ f (turn e.1 e.2.val x θ) := by
  letI : IsProbabilityMeasure (σ n) := walk_probability n
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  let T : Walk n × ℝ → Walk n := fun p => turn e.1 e.2.val p.1 p.2
  have ht : Measurable T := measurable_turn_prod e.1 e.2.val
  have ha : ∀ᵐ p ∂(σ n).prod angleLaw, 0 ≤ f (T p) := by
    rw [ae_iff]
    have hbad : MeasurableSet {p | ¬ 0 ≤ f (T p)} :=
      (measurableSet_le measurable_const (hm.comp ht)).compl
    rw [Measure.prod_apply_symm hbad]
    refine Eq.trans (b := ∫⁻ _θ : ℝ, (0 : ENNReal) ∂angleLaw) ?_ (by simp)
    apply lintegral_congr
    intro θ
    have hturn := turn_preserves e.1 e.2.val (Finset.mem_Ioi.mp e.2.property).ne θ
    exact ae_iff.mp (hturn.quasiMeasurePreserving.ae hp)
  exact Measure.ae_ae_of_ae_prod ha

private lemma angle_entropy_jensen {g : ℝ → ℝ}
    (hi : Integrable g angleLaw) (hp : ∀ᵐ θ ∂angleLaw, 0 ≤ g θ)
    (hlog : Integrable (fun θ => g θ * log (g θ)) angleLaw) :
    (∫ θ, g θ ∂angleLaw) * log (∫ θ, g θ ∂angleLaw) ≤
      ∫ θ, g θ * log (g θ) ∂angleLaw := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hs : ∀ᵐ θ ∂angleLaw, g θ ∈ Ici (0 : ℝ) := hp
  exact convexOn_mul_log.map_integral_le
    continuous_mul_log.continuousOn isClosed_Ici hs hi hlog

theorem average_entropy_nonneg {n : ℕ} (e : Edge n) (f : Walk n → ℝ)
    (hm : Measurable f) (hi : Integrable f (σ n)) (hp : ∀ᵐ x ∂σ n, 0 ≤ f x)
    (hlog : Integrable (fun x => f x * log (f x)) (σ n)) :
    ∀ᵐ x ∂σ n, 0 ≤ defect e f x := by
  have hmlog : Measurable (fun x => f x * log (f x)) :=
    hm.mul (Real.measurable_log.comp hm)
  filter_upwards [integrable_turn e hm hi, circle_nonneg_ae e hm hp,
    integrable_turn e hmlog hlog] with x hix hpx hlogx
  unfold defect circle
  exact sub_nonneg.mpr (angle_entropy_jensen hix hpx hlogx)

end Sphere

end KacRelaxation
