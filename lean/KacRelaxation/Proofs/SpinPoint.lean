-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Sphere
public import KacRelaxation.Proofs.SphereSquares

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere

theorem spin_point {n : ℕ} (e : Edge n) (v u z : Walk n)
    (h : spin e v z = 0) :
    spin e v u ^ 2 ≤ radiusSq e v * normSq (u - z) := by
  have hspin : spin e v (u - z) = spin e v u := by
    calc
      spin e v (u - z) = spin e v u - spin e v z := by
        simp only [spin, Pi.sub_apply]
        ring
      _ = spin e v u := by rw [h, sub_zero]
  rw [← hspin]
  exact pair_tangent_bound v (u - z) e.1 e.2.val
    (ne_of_lt (Finset.mem_Ioi.mp e.2.property))

theorem weight_estimate {r E A S : ℝ} (hr : 0 ≤ r) (he : 0 ≤ E) (ha : 0 ≤ A)
    (hwe : E ≤ S/2) (hs : S ≤ r*A) :
    (4 - 2*r)*E - (5+r)*A ≤ -S := by
  rcases le_total (2 : ℝ) r with hlarge | hsmall
  · have hterm : (4 - 2*r)*E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlarge]) he
    linarith only [hterm, hs, ha]
  · have hEA : E ≤ A := by
      linarith only [hwe, hs, mul_le_mul_of_nonneg_right hsmall ha]
    linarith only [hEA, mul_nonneg hr he, hs, ha]

end Sphere

end KacRelaxation
