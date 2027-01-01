-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

private lemma thin_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (Real.sqrt x) ^ d = x ^ ((d : ℝ) / 2) := by
  rw [show (d : ℝ) / 2 = (1 / 2 : ℝ) * (d : ℝ) by ring,
    Real.rpow_mul hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma thin_ball_term {s : ℝ} (hs : 0 ≤ s) (d : ℕ) (w : ℝ) :
    ENNReal.ofReal (Real.sqrt s) ^ d * ENNReal.ofReal w =
      ENNReal.ofReal (s ^ ((d : ℝ) / 2) * w) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs _), ← thin_sqrt_pow hs d,
    ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

private lemma thin_rpow_increment {a δ p : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hp : 1 ≤ p) :
    p * a ^ (p - 1) * δ ≤ (a + δ) ^ p - a ^ p := by
  have hs : 0 ≤ 1 + δ / a := by
    positivity
  have hBern : 1 + p * (δ / a) ≤ (1 + δ / a) ^ p := by
    apply one_add_mul_self_le_rpow_one_add <;> linarith [div_pos hδ ha]
  have heq : a * (1 + δ / a) = a + δ := by
    rw [mul_add, mul_one, mul_comm a (δ / a), div_mul_cancel₀ _ ha.ne']
  calc
    p * a ^ (p - 1) * δ =
        a ^ p * (1 + p * (δ / a)) - a ^ p := by
      rw [Real.rpow_sub ha, Real.rpow_one]
      ring
    _ ≤ a ^ p * (1 + δ / a) ^ p - a ^ p :=
      sub_le_sub (mul_le_mul_of_nonneg_left hBern (Real.rpow_nonneg ha.le p)) le_rfl
    _ = (a + δ) ^ p - a ^ p := by
      rw [← Real.mul_rpow ha.le hs, heq]

private lemma thin_ofReal_diff {a b w x : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (h : x ≤ w * (b - a)) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (b * w) - ENNReal.ofReal (a * w) := by
  calc
    ENNReal.ofReal x ≤ ENNReal.ofReal (b * w - a * w) :=
      ENNReal.ofReal_le_ofReal (by linarith only [h])
    _ = _ := by
      apply ENNReal.ofReal_sub
      exact mul_nonneg ha hw

private lemma thin_ball_cover (d : ℕ) (R δ : ℝ)
    (ha : 0 < R - δ / 2) (hb : 0 < R + δ / 2) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (R + δ / 2)) ⊆
      {y : EuclideanSpace ℝ (Fin d) | |‖y‖ ^ 2 - R| < δ / 2} ∪
        Metric.closedBall 0 (Real.sqrt (R - δ / 2)) := by
  intro y hy
  by_cases h : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (R - δ / 2))
  · exact Or.inr h
  · refine Or.inl ?_
    simp only [Metric.mem_ball, dist_zero_right] at hy
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
    have hlo := mul_pos (sub_pos.mpr h)
      (add_pos_of_nonneg_of_pos (norm_nonneg y) (Real.sqrt_pos.2 ha))
    have hhi := mul_pos (sub_pos.mpr hy)
      (add_pos_of_nonneg_of_pos (norm_nonneg y) (Real.sqrt_pos.2 hb))
    change |‖y‖ ^ 2 - R| < δ / 2
    rw [abs_lt]
    constructor
    · linarith only [hlo, Real.sq_sqrt ha.le]
    · linarith only [hhi, Real.sq_sqrt hb.le]

/-- Volume of a thin spherical layer. -/
theorem thin_ball (d : ℕ) (hd : 2 ≤ d) (R δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ R) :
    ENNReal.ofReal (π^((d:ℝ)/2)/Real.Gamma ((d:ℝ)/2+1)*((d:ℝ)/2)*(R-δ/2)^((d:ℝ)/2-1)*δ) ≤
      volume {y : EuclideanSpace ℝ (Fin d) | |‖y‖^2-R| < δ/2} := by
  letI : NeZero d := ⟨by omega⟩
  have ha : 0 < R - δ / 2 := by linarith
  have hb : 0 < R + δ / 2 := by linarith
  have hp : 1 ≤ (d : ℝ) / 2 := by
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hw : 0 ≤ π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
    exact div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  have hinc := thin_rpow_increment ha h0 hp
  rw [show R - δ / 2 + δ = R + δ / 2 by ring] at hinc
  calc
    _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
          (Real.sqrt (R + δ / 2))) -
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
          (Real.sqrt (R - δ / 2))) := by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall,
        Fintype.card_fin, thin_sqrt_pow Real.pi_pos.le d,
        thin_ball_term hb.le, thin_ball_term ha.le]
      apply thin_ofReal_diff (Real.rpow_nonneg ha.le _) hw
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinc hw
    _ ≤ _ := by
      apply tsub_le_iff_right.mpr
      exact (measure_mono (thin_ball_cover d R δ ha hb)).trans
        (measure_union_le _ _)

end KacRelaxation.Fast
