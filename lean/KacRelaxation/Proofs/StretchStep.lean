-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Integrated
public import KacRelaxation.Proofs.Stretched

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Select the level at the end of each interval. Monotonicity of entropy
then gives a single lower bound for the production throughout the interval. -/
theorem stretch_step {p T A B R d : ℝ} (hp : 0 < p) (hpl : p ≤ 1)
    (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R)
    {u : ℝ → ℝ} {D : ℝ → ℝ≥0∞} (hd : Dissipates u D)
    (hu : ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ B / exp 1)
    (hsel : ∀ x : ℝ, 0 < x → x ≤ B / exp 1 →
      ∃ L : ℝ, 48 ≤ L ∧ B * exp (-(d * L ^ p)) ≤ x ∧
        L ^ (1-p) ≤ R * (log (B/x)) ^ (1/p-1))
    (hbound : ∀ t L, T ≤ t → 48 ≤ L → D t ≠ ∞ →
      u t ≤ A * L ^ (1-p) * (D t).toReal + B / 2 * exp (-(d * L ^ p))) :
    ∀ t : ℝ, 0 ≤ t → u (T+t) ≤ B * exp (-((t/(4*R*A)) ^ p)) := by
  let a := 1/(2*R*A)
  have ha : 0 < a := by unfold a; positivity
  have hn : ∀ t, 0 ≤ t → 0 ≤ u t := fun t ht => (hu t ht).1
  have step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < u (T+t) →
      u (T+t) * (1 + a * (t-s) / (log (B / u (T+t))) ^ (1/p - 1)) ≤ u (T+s) := by
    intro s t hs hst hx
    let x := u (T+t)
    obtain ⟨L, hL, hsmall, hpow⟩ := hsel x hx (hu _ (add_nonneg hT (hs.trans hst))).2
    let y := (log (B/x)) ^ (1/p-1)
    have hy : 0 < y := by
      have hpos : 0 < L ^ (1-p) := Real.rpow_pos_of_pos (by linarith) _
      exact pos_of_mul_pos_right (hpos.trans_le hpow) hR.le
    have hlower (r : ℝ) (hr : r ∈ Icc (T+s) (T+t)) :
        ENNReal.ofReal (x / (2*R*A*y)) ≤ D r := by
      by_cases htop : D r = ∞
      · rw [htop]; exact le_top
      have hTr := (le_add_of_nonneg_right hs).trans hr.1
      have hm : x ≤ u r := diss_monotone hd hn r _ (hT.trans hTr) hr.2
      have hb := hm.trans (hbound r L hTr hL htop)
      have hpw := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hA.le) (ENNReal.toReal_nonneg (a := D r))
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal htop).le
      apply (div_le_iff₀ (by positivity : 0 < 2*R*A*y)).mpr
      change L ^ (1-p) ≤ R * y at hpow
      change A * L ^ (1-p) * (D r).toReal ≤ A * (R*y) * (D r).toReal at hpw
      linarith only [hb, hpw, hsmall]
    have hi := diss_step hd hn (T+s) (T+t) (add_nonneg hT hs)
      (add_le_add_right hst T) (div_nonneg hx.le (by positivity)) hlower
    refine le_trans (le_of_eq ?_) hi
    change x * (1 + a * (t-s) / y) = x + _ * (x / (2*R*A*y))
    unfold a
    ring
  have hr := stretched_decay hp hpl (h := fun t => u (T+t)) hB ha
    (fun t ht => hu _ (add_nonneg hT ht)) step
  intro t ht
  have he : a*t/2 = t/(4*R*A) := by
    unfold a
    ring
  simpa only [he] using hr t ht

end KacRelaxation
