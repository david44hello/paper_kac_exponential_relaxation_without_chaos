-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma stretch_time_absorb {C K x : ℝ} (hK : 0 ≤ K)
    (hx : exp x ≤ C) :
    K ≤ C*(1+K) * exp (-x) := by
  calc
    K = K * exp (x + -x) := by
      rw [add_neg_cancel, Real.exp_zero, mul_one]
    _ = exp x * K * exp (-x) := by
      rw [Real.exp_add]
      ring
    _ ≤ C*(1+K) * exp (-x) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hx (by linarith : K ≤ 1+K) hK
        ((Real.exp_pos x).le.trans hx)

private lemma stretch_time_small {p T C K t : ℝ} (hp : 0 < p)
    (hC : 0 < C) (hK : 0 ≤ K) (ht : 0 < t) (htT : t ≤ 2*T)
    (hbound : exp ((2*T)^p) ≤ C) :
    K ≤ C*(1+K) * exp (-((exp (-C*(1+K))*t) ^ p)) := by
  have he : exp (-C*(1+K)) ≤ 1 := by
    calc
      exp (-C*(1+K)) ≤ exp 0 := by
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
          (by positivity)
      _ = 1 := Real.exp_zero
  have hr : exp (-C*(1+K))*t ≤ 2*T :=
    (mul_le_of_le_one_left ht.le he).trans htT
  apply stretch_time_absorb hK
  refine le_trans ?_ hbound
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le ht.le) hr hp.le

private lemma stretch_time_scale {C A D K : ℝ} (hD : 0 < D)
    (hK : 0 ≤ K) (hC : A + 2*D ≤ C) :
    2 * (D * exp (A*(1+K))) ≤ exp (C*(1+K)) := by
  have hd : 2*D ≤ exp (2*D*(1+K)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [mul_nonneg hD.le hK]
  calc
    2 * (D * exp (A*(1+K))) = 2*D * exp (A*(1+K)) := by
      ring
    _ ≤ exp (2*D*(1+K)) * exp (A*(1+K)) :=
      mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
    _ = exp ((A+2*D)*(1+K)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ exp (C*(1+K)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hC (by positivity)

private lemma stretch_time_rate {C A D K T t : ℝ} (hD : 0 < D)
    (ht : 0 < t) (htT : 2*T ≤ t)
    (hscale : 2 * (D * exp (A*(1+K))) ≤ exp (C*(1+K))) :
    exp (-C*(1+K))*t ≤ (t-T)/(D * exp (A*(1+K))) := by
  rw [neg_mul, Real.exp_neg, mul_comm _ t, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos hD (Real.exp_pos _))).mpr
  calc
    t * (D * exp (A*(1+K))) ≤
        (2*(t-T)) * (D * exp (A*(1+K))) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · positivity
    _ = (t-T) * (2 * (D * exp (A*(1+K)))) := by ring
    _ ≤ (t-T) * exp (C*(1+K)) :=
      mul_le_mul_of_nonneg_left hscale (by linarith)

theorem stretch_time {p T B A D : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hB : 1 ≤ B) (hA : 0 < A) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (u : ℝ → ℝ), 0 ≤ K →
      (∀ t, 0 ≤ t → u t ≤ K) →
      (∀ s, 0 ≤ s → u (T+s) ≤ B*(1+K) * exp (-((s/(D * exp (A*(1+K)))) ^ p))) →
      ∀ t, 0 < t → u t ≤ C*(1+K) * exp (-((exp (-C*(1+K))*t) ^ p)) := by
  let C : ℝ := max (B + exp ((2*T)^p)) (A + 2*D)
  have h₁ : B + exp ((2*T)^p) ≤ C := le_max_left _ _
  have h₂ : A + 2*D ≤ C := le_max_right _ _
  have hBC : B ≤ C := by
    linarith [Real.exp_pos ((2*T)^p)]
  have hbound : exp ((2*T)^p) ≤ C := by
    linarith
  have hC : 0 < C := by
    linarith
  refine ⟨C, hC, ?_⟩
  intro K u hK hu hdec t ht
  rcases le_total t (2*T) with h | h
  · exact (hu t ht.le).trans (stretch_time_small hp hC hK ht h hbound)
  · have hs : 0 ≤ t-T := by linarith
    have hu' := hdec (t-T) hs
    rw [show T+(t-T) = t by ring] at hu'
    have hscale := stretch_time_scale hD hK h₂
    have hrate := stretch_time_rate hD ht h hscale
    refine hu'.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · exact mul_le_mul_of_nonneg_right hBC (by positivity)
    · apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le ht.le) hrate hp.le

end KacRelaxation
