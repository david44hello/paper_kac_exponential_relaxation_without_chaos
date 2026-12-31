-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.HeatInputs
public import KacRelaxation.Proofs.HeatEndpoint
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology

namespace KacRelaxation.Sphere
variable {n : ℕ} {C : Calculus n} {F : Curve n}

theorem turn_zero (e : Edge n) (x : Walk n) : turn e.1 e.2.val x 0 = x := by
  simp [turn]

theorem spin_average (h : Diffusion C) (hr : Rotations C) (e : Edge n)
    (ha : HeatPath C (average e F)) (t : ℝ) (ht : 0 < t) :
    ∀ᵐ x ∂σ n, spin e x (C.grad (logarithm (average e F) t) x) = 0 := by
  filter_upwards [walk_shell n] with x hx
  have hd := (hr _ (h.log _ ha.1 ha.2.1) t ht e x hx).2 0
  have hc := hasDerivAt_const (x := (0:ℝ)) (log (circle e (F t) x))
  simp only [logarithm, average, circle_orbit, turn_zero] at hd
  exact hd.unique hc

theorem circle_sobolev (h : Diffusion C) (hr : Rotations C) (hw : Weissler)
    (hf : HeatPath C F) : CircleLS C F := by
  intro e t ht
  filter_upwards [walk_shell n] with x hx
  let y := turn e.1 e.2.val x
  let g := fun θ => log (F t (y θ))
  let d := fun θ => spin e (y θ) (C.grad (logarithm F t) (y θ))
  have hper : Function.Periodic g (2 * π) := by
    intro θ
    simp only [g, y, turn, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have he (θ : ℝ) : exp (g θ) = F t (y θ) := by
    refine Real.exp_log (hf.2.1 t ht (y θ) ?_)
    exact (walk_energy_turn _ _ (ne_of_lt (Finset.mem_Ioi.mp e.2.property)) x θ).trans hx
  obtain ⟨hc, hd⟩ := hr _ (h.log _ hf.1 hf.2.1) t ht e x hx
  have hi := hw g d hper hc hd
  simp only [he] at hi
  exact hi

end KacRelaxation.Sphere
