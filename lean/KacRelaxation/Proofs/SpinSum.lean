-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat
public import KacRelaxation.Proofs.SphereSquares
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

theorem spin_sum {n : ℕ} (f : Field n) (u : Walk n → Walk n)
    (ht : ∀ᵐ x ∂σ n, ∑ i, x i * u x i = 0)
    (hi : ∀ e : Edge n, Integrable (fun x => f x * spin e x (u x) ^ 2) (σ n)) :
    (∑ e : Edge n, ∫ x, f x * spin e x (u x) ^ 2 ∂σ n) =
      Count n * ∫ x, f x * normSq (u x) ∂σ n := by
  rw [← integral_finsetSum _ (fun e _ => hi e), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht, walk_shell n] with x hx hv
  rw [← Finset.mul_sum, mul_left_comm]
  apply congrArg (f x * ·)
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (tangent_squares x (u x) hv hx)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Ioi i) (fun j => (x i * u x j - x j * u x i)^2)

end KacRelaxation.Sphere
