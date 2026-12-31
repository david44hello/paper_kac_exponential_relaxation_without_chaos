-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere
variable {n : ℕ} {C : Calculus n} {F G : Curve n}

private lemma relative_pairing (a : ℝ) (u v : Walk n) :
    2 * pairing (a • u) (u - v) - a * normSq (u - v) =
      a * (normSq u - normSq v) := by
  simp only [pairing, normSq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem relative_heat (h : Diffusion C) (hf : HeatPath C F) (hg : HeatPath C G)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂σ n, C.dt (relative F G) t x =
      C.lap (relative F G t) x -
        F t x * normSq (C.grad ((logarithm F - logarithm G) t) x) := by
  have hlf := h.log F hf.1 hf.2.1
  have hlg := h.log G hg.1 hg.2.1
  have hsub := h.sub (logarithm F) (logarithm G) hlf hlg
  unfold relative
  filter_upwards [
    h.dt_mul F (logarithm F - logarithm G) hf.1 hsub t ht,
    h.lap_mul F (logarithm F - logarithm G) hf.1 hsub t ht,
    h.dt_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.lap_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.grad_sub (logarithm F) (logarithm G) hlf hlg t ht,
    h.grad_log F hf.1 hf.2.1 t ht,
    h.dt_log F hf.1 hf.2.1 t ht,
    h.dt_log G hg.1 hg.2.1 t ht,
    h.lap_log F hf.1 hf.2.1 t ht,
    h.lap_log G hg.1 hg.2.1 t ht,
    hf.2.2 t ht, hg.2.2 t ht] with
    x hdtMul hlapMul hdtSub hlapSub hgradSub hgradF
      hdtLogF hdtLogG hlapLogF hlapLogG hheatF hheatG
  rw [hdtMul, hlapMul, hdtSub, hlapSub, hgradSub, hgradF,
    hdtLogF, hdtLogG, hlapLogF, hlapLogG, hheatF, hheatG]
  linarith only [relative_pairing (F t x)
    (C.grad (logarithm F t) x) (C.grad (logarithm G t) x)]

end Sphere

end KacRelaxation
