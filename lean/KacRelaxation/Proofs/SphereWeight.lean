-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.HeatWeight
public import KacRelaxation.Proofs.HeatSingle
public import KacRelaxation.Proofs.HeatCompare
public import KacRelaxation.Proofs.SpinSum
public import KacRelaxation.Proofs.SpinPoint
public import KacRelaxation.Proofs.CircleAverage
public import KacRelaxation.Proofs.CircleMono

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ} {C : Calculus n} {f : Field n}

theorem Positive.ae {F : Curve n} (hf : Positive F) (t : ℝ) (ht : 0 < t) :
    ∀ᵐ x ∂σ n, 0 < F t x := (walk_shell n).mono (hf t ht)

private theorem circle_bound (h : Diffusion C) (hf : HeatData C f)
    (e : Edge n) {t : ℝ} (ht : 0 < t) (hs : Slice C (C.heat f) e t) :
    let A := fisher C (C.heat f t) (ratioLog (C.heat f) e t)
    let S := angularFisher C e (C.heat f t)
    ∀ᵐ x ∂σ n, 0 ≤ circle e A x ∧ circle e S x ≤ radiusSq e x * circle e A x := by
  let A := fisher C (C.heat f t) (ratioLog (C.heat f) e t)
  let S := angularFisher C e (C.heat f t)
  have hu := h.log _ hf.path.1 hf.path.2.1
  have hv := h.log _ (hf.commute e).1 (hf.commute e).2.1
  have ha : Integrable A (σ n) := h.grad_integrable _ _ hf.path.1 (h.sub _ _ hu hv) t ht
  have hi : Integrable S (σ n) := h.spin_integrable _ _ hf.path.1 hu t ht e
  have hnn : ∀ᵐ x ∂σ n, 0 ≤ A x := by
    filter_upwards [hf.path.2.1.ae t ht] with x hx
    exact mul_nonneg hx.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ᵐ x ∂σ n, S x ≤ radiusSq e x * A x := by
    filter_upwards [hf.path.2.1.ae t ht, hf.invariant e t ht, h.grad_sub _ _ hu hv t ht]
      with x hx hspin hgrad
    unfold S angularFisher A fisher ratioLog
    rw [hgrad, mul_left_comm (radiusSq e x)]
    exact mul_le_mul_of_nonneg_left (spin_point e x _ _ hspin) hx.le
  have hpos := circle_mono e (f := fun _ => 0) measurable_const hs.measA
    (integrable_zero ..) ha hnn
  have hm : Measurable (radiusSq e) := by unfold radiusSq; fun_prop
  have hle := circle_mono e hs.measS (hm.mul hs.measA) hi hs.integralR hpt
  filter_upwards [hpos, hle] with x hx hy
  constructor
  · simpa only [circle, integral_zero] using hx
  · change (∫ θ, S (turn e.1 e.2.val x θ) ∂angleLaw) ≤
      ∫ θ, radiusSq e (turn e.1 e.2.val x θ) * A (turn e.1 e.2.val x θ) ∂angleLaw at hy
    simp only [circle_radius, integral_const_mul] at hy
    exact hy

theorem edge_rate (h : Diffusion C) (hf : HeatData C f) (hl : CircleLS C (C.heat f))
    (e : Edge n) {t : ℝ} (ht : 0 < t) (hs : Slice C (C.heat f) e t) :
    flux (C.heat f) e t - loss C (C.heat f) e t ≤
      -(∫ x, angularFisher C e (C.heat f t) x ∂σ n) := by
  have hi := h.spin_integrable _ _ hf.path.1 (h.log _ hf.path.1 hf.path.2.1) t ht e
  obtain ⟨hsi, hse⟩ := circle_integral e hs.measS hi
  rw [flux, hs.averageA, ← hse, ← integral_neg, ← integral_sub hs.integralD hs.integralQ]
  apply integral_mono_ae (hs.integralD.sub hs.integralQ) hsi.neg
  filter_upwards [circle_bound h hf e ht hs, hl e t ht, hs.entropy] with x hx he hn
  exact weight_estimate (add_nonneg (sq_nonneg _) (sq_nonneg _)) hn hx.1 he hx.2

/-- Proposition 2.4 on the normalized sphere, conditional on the heat calculus,
its endpoint properties, conditional averaging, and the circle log-Sobolev inequality. -/
theorem weighted_of_heat (h : Diffusion C) (hf : HeatData C f)
    (hs : ∀ e t, 0 < t → Slice C (C.heat f) e t)
    (hl : CircleLS C (C.heat f)) :
    Count n * H (σ n) f ≤ ∑ e : Edge n, weighted e f := by
  let F := C.heat f
  let P := fun e t => weighted e (F t)
  let D := fun e t => flux F e t - loss C F e t
  let d := fun t => -(∫ x, fisher C (F t) (logarithm F t) x ∂σ n)
  have hd (e) (t : ℝ) (ht : 0 < t) : HasDerivAt (P e) (D e t) t :=
    weight_deriv h e hf.path (hf.commute e) (hs e) ht
  have hc (e) : ContinuousOn (P e) (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with he | hp
    · subst t
      exact hf.at_zero e
    · exact (hd e t hp).continuousAt.continuousWithinAt
  have hsum (t : ℝ) (ht : 0 < t) : ∑ e, D e t ≤ Count n * d t := by
    have hlog := h.log _ hf.path.1 hf.path.2.1
    have htotal := spin_sum (F t) (C.grad (logarithm F t))
      (h.tangent _ hlog t ht) (h.spin_integrable _ _ hf.path.1 hlog t ht)
    calc
      _ ≤ ∑ e : Edge n, -(∫ x, angularFisher C e (F t) x ∂σ n) :=
        Finset.sum_le_sum fun e _ => edge_rate h hf hl e ht (hs e t ht)
      _ = _ := by
        rw [Finset.sum_neg_distrib]
        unfold d
        rw [mul_neg]
        exact congrArg Neg.neg htotal
  have hp (e) (t : ℝ) (ht : 0 < t) : 0 ≤ P e t := by
    apply integral_nonneg_of_ae
    filter_upwards [(hs e t ht).entropy] with x hx
    exact mul_nonneg (by unfold radiusSq; positivity) hx
  have hfin := heat_compare (show 0 < Count n by unfold Count; positivity)
    (fun t => H (σ n) (F t)) d P D hf.cont hc (fun _ ht => heat_entropy_deriv h hf.path ht)
    hd hsum hf.tendsto hp
  simpa only [P, F, hf.start] using hfin

end KacRelaxation.Sphere
