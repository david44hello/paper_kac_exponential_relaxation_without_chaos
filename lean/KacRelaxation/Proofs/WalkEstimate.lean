-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

private lemma shell_drift_algebra {N W U c C M S : ℝ}
    (hN : 2 ≤ N) (hU : 0 ≤ U) (hC : 0 < C)
    (hsmall : U ≤ c/(4*C) * W + N*M)
    (hsum : S ≤ -c * ((N-1)*W) + C * (U*N)) :
    2 / (N-1) * (S/N) ≤ 4*C*M - c * (W/N) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N-1 := by linarith
  calc
    2 / (N-1) * (S/N)
        ≤ 2 / (N-1) * ((-c * ((N-1)*W) + C * (U*N))/N) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hN0.le)
        (by positivity)
    _ = -2*c * (W/N) + (2*C*U)/(N-1) := by field_simp
    _ ≤ -2*c * (W/N) + (4*C*U)/N := by
      refine add_le_add le_rfl ?_
      rw [div_le_div_iff₀ hN1 hN0]
      nlinarith only [mul_le_mul_of_nonneg_right hN (mul_nonneg hC.le hU)]
    _ ≤ -2*c * (W/N) + (4*C*(c/(4*C) * W + N*M))/N := by gcongr
    _ = 4*C*M - c * (W/N) := by field_simp; ring

/-- Sum a pair estimate on the shell. The partners of a particle carry at
most the full energy, so the mixed term costs one lower moment. -/
theorem shell_drift {k c C M : ℝ} (hC : 0 < C)
    (hpair : ∀ x y, pairChange k x y ≤
      -c * ((x^2)^k + (y^2)^k) +
      C * ((x^2)^(k-1)*y^2 + (y^2)^(k-1)*x^2))
    (habs : ∀ x : ℝ, 0 ≤ x → x^(k-1) ≤ c/(4*C) * x^k + M)
    {n : ℕ} {v : Walk n} (hv : energy v = Count n)
    (hgen : walkGenerator (wtest k) v = 2 / (Count n - 1) *
      ∑ i, ∑ j ∈ Finset.Ioi i, pairChange k (v i) (v j) / Count n)
    (hsum : ∀ x : Idx n → ℝ, (∑ i, ∑ j ∈ Finset.Ioi i, (x i + x j)) =
      (Count n - 1) * ∑ i, x i)
    (hcross : ∀ x y : Idx n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∑ i, ∑ j ∈ Finset.Ioi i, (x i * y j + x j * y i)) ≤
        (∑ i, x i) * ∑ i, y i) :
    walkGenerator (wtest k) v ≤ 4*C*M - c*wtest k v := by
  let x := fun i => (v i ^ 2) ^ k
  let y := fun i => (v i ^ 2) ^ (k-1)
  let z := fun i => v i ^ 2
  have hN : 2 ≤ Count n := by unfold Count; norm_cast; omega
  have he : ∑ i, z i = Count n := by
    simpa only [energy, Real.norm_eq_abs, sq_abs, z] using hv
  have hy (i) : 0 ≤ y i := rpow_nonneg (sq_nonneg _) _
  have hz (i) : 0 ≤ z i := sq_nonneg _
  have hsmall : ∑ i, y i ≤ c/(4*C) * wsum k v + Count n * M := by
    calc
      _ ≤ ∑ i, (c/(4*C) * x i + M) := Finset.sum_le_sum fun i _ => habs _ (hz i)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        rfl
  rw [hgen, wtest, ite_eq_left hv]
  simp only [← Finset.sum_div]
  apply shell_drift_algebra hN (Finset.sum_nonneg fun i _ => hy i) hC hsmall
  have hcy := hcross y z hy hz
  rw [he] at hcy
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
        (-c * (x i + x j) + C * (y i * z j + y j * z i)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair _ _
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have heq := hsum x
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at heq hcy
      rw [heq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcy hC.le)

end KacRelaxation
