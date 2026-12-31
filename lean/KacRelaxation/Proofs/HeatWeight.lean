-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.HeatFlow
public import KacRelaxation.Proofs.HeatRelative

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ} {C : Calculus n} {F : Curve n}

theorem Diffusion.weight (h : Diffusion C) (e : Edge n) :
    C.regular (stationary (radiusWeight e)) ∧
      C.lap (radiusWeight e) =ᵐ[σ n] radiusDrift e := by
  obtain ⟨hi, hli⟩ := h.coord_sq e.1
  obtain ⟨hj, hlj⟩ := h.coord_sq e.2.val
  obtain ⟨hk, hlk⟩ := h.constant 5
  obtain ⟨hr, hlr⟩ := h.lap_add _ _ hi hj
  obtain ⟨hw, hlw⟩ := h.lap_add _ _ hk hr
  refine ⟨hw, hlw.trans ?_⟩
  filter_upwards [hli, hlj, hlk, hlr] with x ha hb hc hd
  simp only [Pi.add_apply, ha, hb, hc, hd, radiusDrift, radiusSq]
  ring

theorem weight_deriv (h : Diffusion C) (e : Edge n)
    (hf : HeatPath C F) (hq : HeatPath C (average e F))
    (ha : ∀ s, 0 < s → Slice C F e s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => weighted e (F s)) (flux F e t - loss C F e t) t := by
  let U := relative F (average e F)
  have hu : C.regular U :=
    h.mul _ _ hf.1 (h.sub _ _ (h.log _ hf.1 hf.2.1) (h.log _ hq.1 hq.2.1))
  obtain ⟨hw, hΔ⟩ := h.weight e
  obtain ⟨hi, hgreen⟩ := h.green _ _ hu hw t ht
  have heat := h.test_derivative U _ hu hw t ht
  have hflux : (∫ x, radiusWeight e x * C.lap (U t) x ∂σ n) = flux F e t := by
    rw [hgreen, (ha t ht).averageD]
    apply integral_congr_ae
    filter_upwards [hΔ] with x hx
    exact congrArg (· * U t x) hx
  have hdt : (∫ x, radiusWeight e x * C.dt U t x ∂σ n) = flux F e t - loss C F e t := by
    rw [← hflux, loss, ← integral_sub hi (ha t ht).integralA]
    apply integral_congr_ae
    filter_upwards [relative_heat h hf hq ht] with x hx
    rw [show C.dt U t x = _ from hx, mul_sub]
    rfl
  rw [hdt] at heat
  refine heat.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (ha s hs).averageH

end KacRelaxation.Sphere
