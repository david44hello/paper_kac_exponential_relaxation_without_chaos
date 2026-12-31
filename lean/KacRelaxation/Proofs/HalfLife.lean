-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem entropy_halving_decay {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ)
    (hn : 0 ≤ h 0)
    (hm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → h t ≤ h s)
    (half : ∀ s : ℝ, 0 ≤ s → h (s + T) ≤ h s / 2) :
    ∀ t : ℝ, 0 ≤ t → h t ≤ 2 * exp (-(log 2 / T) * t) * h 0 := by
  have hstep : ∀ n : ℕ, h ((n : ℝ) * T) ≤ exp (-(log 2) * (n : ℝ)) * h 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      calc
        h ((n : ℝ) * T + T) ≤ h ((n : ℝ) * T) / 2 :=
          half _ (by positivity)
        _ ≤ exp (-(log 2) * (n : ℝ)) * h 0 / 2 := by
          linarith only [ih]
        _ = exp (-(log 2) * ((n : ℝ) + 1)) * h 0 := by
          rw [mul_add, mul_one, Real.exp_add, Real.exp_neg (log 2),
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          ring
  intro t ht
  let n : ℕ := ⌊t / T⌋₊
  have hlow : (n : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hu : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have he : -(log 2) * (n : ℝ) ≤ log 2 + -(log 2 / T) * t := by
    rw [show -(log 2 / T) * t = -(log 2) * (t / T) by ring]
    linarith only [mul_lt_mul_of_pos_left hu hlog]
  calc
    h t ≤ h ((n : ℝ) * T) := hm _ _ (by positivity) hlow
    _ ≤ exp (-(log 2) * (n : ℝ)) * h 0 := hstep n
    _ ≤ exp (log 2 + -(log 2 / T) * t) * h 0 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hn
    _ = 2 * exp (-(log 2 / T) * t) * h 0 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem exp_shift_zero {f : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hfinite : f 0 ≠ ∞) (hmono : ∀ t : ℝ, 0 < t → f t ≤ f 0)
    (hpos : ∀ s t : ℝ, 0 < s → s < t →
      f t ≤ ENNReal.ofReal (2 * exp (-c * (t-s))) * f s) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ ENNReal.ofReal (2 * exp (-c*t)) * f 0 := by
  intro t ht
  rcases ht.eq_or_lt with hzero | ht'
  · subst t
    rw [mul_zero, Real.exp_zero, mul_one]
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hone (show 0 ≤ f 0 from bot_le)
  · let g : ℝ → ℝ := fun s => 2 * exp (-c * (t - s)) * (f 0).toReal
    have hg : Continuous g := by
      unfold g
      fun_prop
    have hg_eq (s : ℝ) :
        ENNReal.ofReal (g s) = ENNReal.ofReal (2 * exp (-c * (t - s))) * f 0 := by
      unfold g
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * exp (-c * (t - s))),
        ENNReal.ofReal_toReal hfinite]
    have hlim : Tendsto (fun s => ENNReal.ofReal (g s))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (g 0))) :=
      ((ENNReal.continuous_ofReal.comp hg).tendsto 0).mono_left nhdsWithin_le_nhds
    have hbound : f t ≤ ENNReal.ofReal (g 0) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      have hgt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
      have hlt : Iio t ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht')
      filter_upwards [hgt, hlt] with s hs hst
      change 0 < s at hs
      change s < t at hst
      change f t ≤ ENNReal.ofReal (g s)
      rw [hg_eq]
      exact (hpos s t hs hst).trans
        (mul_le_mul_of_nonneg_left (hmono s hs) bot_le)
    rw [hg_eq, sub_zero] at hbound
    exact hbound

end KacRelaxation
