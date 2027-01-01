-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

private lemma lower_constant_of_log {n L a b c u v w d t : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : 0 < d) (ht : 0 < t)
    (h : L - 2 * log n ≤
      log a + log b + (log c + log u) +
        (log v - log w + log d + log t)) :
    exp L / n ^ 2 ≤ a * b * (c * u) * (v / w * d * t) := by
  have h₁ : 0 < exp L / n ^ 2 := by positivity
  have h₂ : 0 < a * b * (c * u) * (v / w * d * t) := by positivity
  apply (Real.log_le_log_iff h₁ h₂).mp
  rw [Real.log_div (Real.exp_pos L).ne' (pow_ne_zero 2 hn.ne'),
    Real.log_exp, Real.log_pow,
    Real.log_mul (mul_pos (mul_pos ha hb) (mul_pos hc hu)).ne'
      (mul_pos (mul_pos (div_pos hv hw) hd) ht).ne',
    Real.log_mul (mul_pos ha hb).ne' (mul_pos hc hu).ne',
    Real.log_mul ha.ne' hb.ne', Real.log_mul hc.ne' hu.ne',
    Real.log_mul (mul_pos (div_pos hv hw) hd).ne' ht.ne',
    Real.log_mul (div_pos hv hw).ne' hd.ne',
    Real.log_div hv.ne' hw.ne']
  simpa only [Nat.cast_ofNat] using h

private lemma lower_constant_log_volume {n : ℝ} (hn : 0 < n) :
    log ((1 / √n) ^ 3) = 3 * (-(log n / 2)) := by
  have hs := congrArg Real.log (Real.sq_sqrt hn.le)
  rw [Real.log_pow] at hs
  rw [Real.log_pow, Real.log_div one_ne_zero (show √n ≠ 0 by positivity),
    Real.log_one]
  simp only [Nat.cast_ofNat] at hs ⊢
  linarith

private lemma lower_constant_log_estimate {n d C : ℝ}
    (hn : 0 < n) (hd : 1 ≤ d) (hnd : 3 * n = 2 * d + 3)
    (hS : log (Real.Gamma (d + 1)) ≤
      (d + 1 - 1 / 2) * log (d + 1) - (d + 1) + C) :
    (-(7 / 2 : ℝ) * log 2 - 3 / 2 * log π - 1 + log (π * 4 / 3) -
      C - 1 / 2 * log (3 / 2)) - 2 * log n ≤
      log ((2 * π) ^ (-(3 * n / 2))) + log (exp (-(3 * n + 1) / 2)) +
        (log (π * 4 / 3) + log ((1 / √n) ^ 3)) +
        (log (π ^ d) - log (Real.Gamma (d + 1)) + log d +
          log ((3 * n - 1 / 2) ^ (d - 1))) := by
  have hdp : 0 < d := by linarith
  have hx : 0 < 3 * n - 1 / 2 := by linarith
  have hbase : log 2 + log (d + 1) ≤ log (3 * n - 1 / 2) := by
    rw [← Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num)
      (show d + 1 ≠ 0 by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have hpow := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hd)
  have hlogd : log (d + 1) ≤ log 2 + log d := by
    rw [← Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hdp.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hlogn : log (d + 1) ≤ log n + log (3 / 2) := by
    rw [← Real.log_mul hn.ne' (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
    apply Real.log_le_log (by positivity)
    linarith
  rw [Real.log_rpow (show 0 < 2 * π by positivity), Real.log_exp,
    lower_constant_log_volume hn, Real.log_rpow Real.pi_pos,
    Real.log_rpow hx,
    Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) Real.pi_pos.ne']
  rw [hnd] at hpow ⊢
  linear_combination hS + hpow + hlogd + (1 / 2) * hlogn

/-- The constant in the lower bound of local limit type. -/
theorem lower_constant (hS : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (x-1/2)*log x - x - C ≤ log (Real.Gamma x) ∧ log (Real.Gamma x) ≤ (x-1/2)*log x - x + C) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → c/(N:ℝ)^2 ≤
      (2*π)^(-(3*(N:ℝ)/2))*exp (-(3*(N:ℝ)+1)/2)*(π*4/3*(1/√N)^3)*
        (π^((3*(N:ℝ)-3)/2)/Real.Gamma ((3*(N:ℝ)-3)/2+1)*((3*(N:ℝ)-3)/2)*
          (3*(N:ℝ)-1/2)^((3*(N:ℝ)-3)/2-1)) := by
  obtain ⟨C, _, hC⟩ := hS
  refine ⟨exp (-(7 / 2 : ℝ) * log 2 - 3 / 2 * log π - 1 +
    log (π * 4 / 3) - C - 1 / 2 * log (3 / 2)), Real.exp_pos _, ?_⟩
  intro N hN
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  set d : ℝ := (3 * (N : ℝ) - 3) / 2 with hd
  have hd₁ : 1 ≤ d := by linarith
  have hdpos : 0 < d := by linarith
  have hnd : 3 * (N : ℝ) = 2 * d + 3 := by linarith
  have hx : 0 < 3 * (N : ℝ) - 1 / 2 := by linarith
  have hG : 0 < Real.Gamma (d + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  refine lower_constant_of_log hn ?_ ?_ ?_ ?_ ?_ hG hdpos ?_ ?_
  · exact Real.rpow_pos_of_pos (by positivity) _
  · exact Real.exp_pos _
  · positivity
  · positivity
  · exact Real.rpow_pos_of_pos Real.pi_pos _
  · exact Real.rpow_pos_of_pos hx _
  · exact lower_constant_log_estimate hn hd₁ hnd (hC (d + 1) (by linarith)).2

end KacRelaxation.Fast
