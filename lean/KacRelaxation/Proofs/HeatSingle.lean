-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere
variable {n : ℕ} {C : Calculus n} {F : Curve n}

private lemma pairing_smul_self (a : ℝ) (u : Walk n) :
    pairing (a • u) u = a * normSq u := by
  unfold pairing normSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a * u i) * u i = a * u i ^ 2
  rw [mul_assoc, pow_two]

private lemma heat_entropy_dt (h : Diffusion C) (hf : HeatPath C F)
    {t : ℝ} (ht : 0 < t) :
    C.dt (F * logarithm F) t =ᵐ[σ n]
      fun x => C.lap ((F * logarithm F) t) x -
        F t x * normSq (C.grad (logarithm F t) x) := by
  have hlog := h.log F hf.1 hf.2.1
  filter_upwards [h.dt_mul F (logarithm F) hf.1 hlog t ht,
    h.dt_log F hf.1 hf.2.1 t ht,
    hf.2.2 t ht,
    h.lap_mul F (logarithm F) hf.1 hlog t ht,
    h.lap_log F hf.1 hf.2.1 t ht,
    h.grad_log F hf.1 hf.2.1 t ht] with x hdm hdl he hlm hll hg
  change C.dt F t x = C.lap (F t) x at he
  change C.dt (F * logarithm F) t x =
    C.lap ((F * logarithm F) t) x -
      F t x * normSq (C.grad (logarithm F t) x)
  rw [hdm, hdl, he, hlm, hll, hg, pairing_smul_self]
  ring

theorem heat_entropy_deriv (h : Diffusion C) (hf : HeatPath C F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => H (σ n) (F s))
      (-(∫ x, F t x * normSq (C.grad (logarithm F t) x) ∂σ n)) t := by
  let U := F * logarithm F
  have hlog := h.log F hf.1 hf.2.1
  have hU : C.regular U := h.mul F (logarithm F) hf.1 hlog
  have hd := h.test_derivative U (fun _ => 1) hU h.one.1 t ht
  obtain ⟨hi, hg⟩ := h.green U (fun _ => 1) hU h.one.1 t ht
  simp only [one_mul] at hd hi hg
  have hzero : (∫ x, C.lap (U t) x ∂σ n) = 0 := by
    calc
      _ = ∫ x, C.lap (fun _ => 1) x * U t x ∂σ n := hg
      _ = ∫ _ : Walk n, (0 : ℝ) ∂σ n := by
        apply integral_congr_ae
        filter_upwards [h.one.2] with x hx
        change C.lap (fun _ => 1) x = (0 : ℝ) at hx
        simp only [hx, zero_mul]
      _ = 0 := by simp
  have hgrad := h.grad_integrable F (logarithm F) hf.1 hlog t ht
  have hdt : (∫ x, C.dt U t x ∂σ n) =
      -(∫ x, F t x * normSq (C.grad (logarithm F t) x) ∂σ n) := by
    calc
      _ = ∫ x, C.lap (U t) x -
          F t x * normSq (C.grad (logarithm F t) x) ∂σ n :=
        integral_congr_ae (heat_entropy_dt h hf ht)
      _ = (∫ x, C.lap (U t) x ∂σ n) -
          (∫ x, F t x * normSq (C.grad (logarithm F t) x) ∂σ n) :=
        integral_sub hi hgrad
      _ = _ := by rw [hzero, zero_sub]
  rw [hdt] at hd
  exact hd

end Sphere

end KacRelaxation
