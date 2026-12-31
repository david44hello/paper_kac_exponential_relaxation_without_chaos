-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

open scoped Classical

def charge (f g : Ω → ℝ) (s p u : ℝ) :=
  (level f g s p u).indicator (fun _ => exp (u+1) * (u+1))

lemma charge_nonneg (f g : Ω → ℝ) (s p : ℝ) {u : ℝ} (hu : 0 ≤ u) (x : Ω) :
    0 ≤ charge f g s p u x :=
  indicator_nonneg (fun _ _ => by positivity) x

lemma small_density {t : ℝ} (ht : 0 ≤ t) (h : t ≤ exp T) :
    t * log t - t + 1 ≤ (√(exp T) + 1)^2 * (√t - 1)^2 := by
  calc
    _ ≤ (t-1)^2 := by
      rcases ht.eq_or_lt with hz|hp
      · rw [← hz]; norm_num
      · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) ht]
    _ = (√t + 1)^2 * (√t - 1)^2 := by
      rw [← mul_pow, show (√t + 1) * (√t - 1) = t-1 by nlinarith [sq_sqrt ht]]
    _ ≤ _ := by gcongr

lemma charge_point (hT : 0 ≤ T) (hp : 0 < p) (hs : s < 1)
    (x : Ω) (hf : 0 ≤ f x) (hg : 0 ≤ g x)
    (N : ℕ) (hN : f x < exp (T + N)) :
    f x * log (f x) - f x + 1 ≤
      (√(exp T) + 1)^2 * rootCost f x + (p * ((1-s)/2))⁻¹ * g x +
      ∑ i ∈ Finset.range N, charge f g s p (T+i) x := by
  have hd : 0 < p * ((1-s)/2) := mul_pos hp (by linarith)
  have h0 : 0 ≤ (√(exp T) + 1)^2 * rootCost f x := by unfold rootCost; positivity
  have h1 : 0 ≤ (p * ((1-s)/2))⁻¹ * g x := by positivity
  induction N with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hN
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (small_density hf hN.le).trans (le_add_of_nonneg_right h1)
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    rcases lt_or_ge (f x) (exp (T+i)) with h|h
    · exact (ih h).trans (le_add_of_nonneg_right (charge_nonneg f g s p (by positivity) x))
    have h2 : 0 ≤ ∑ j ∈ Finset.range i, charge f g s p (T+j) x :=
      Finset.sum_nonneg (fun j _ => charge_nonneg f g s p (by positivity) x)
    have hx : 1 ≤ f x := (one_le_exp_iff.mpr (by positivity)).trans h
    rw [Nat.cast_succ, ← add_assoc] at hN
    refine le_trans (show f x * log (f x) - f x + 1 ≤ f x * log (f x) by linarith) ?_
    by_cases hc : g x < p * ((1-s)/2) * (f x * log (f x))
    · have hmem : x ∈ level f g s p (T+i) := ⟨h,hN,hc⟩
      unfold charge
      rw [indicator_of_mem hmem]
      have hl := log_le_log (show 0 < f x by linarith) hN.le
      rw [log_exp] at hl
      exact (mul_le_mul hN.le hl (log_nonneg hx) (exp_pos _).le).trans
        (le_add_of_nonneg_left (add_nonneg (add_nonneg h0 h1) h2))
    · have hl := (le_inv_mul_iff₀ hd).mpr (not_lt.mp hc)
      exact hl.trans ((le_add_of_nonneg_left h0).trans
        ((le_add_of_nonneg_right h2).trans
          (le_add_of_nonneg_right (charge_nonneg f g s p (by positivity) x))))

end Shell

end KacRelaxation
