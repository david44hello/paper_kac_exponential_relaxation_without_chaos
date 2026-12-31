-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SmoothTime
public import KacRelaxation.Proofs.WalkDrop
public import KacRelaxation.Proofs.PairAE
public import KacRelaxation.Proofs.SmoothAlgebra
public import KacRelaxation.Proofs.ReversalDrop
public import KacRelaxation.Proofs.PairReversal

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation

/-- Average the logarithmic difference with its time reversal. The bounded
extension of the density is used only on a set of measure zero. -/
theorem pair_slope {n : ℕ} {f : Walk n → ℝ} {ε B : ℝ}
    (he : 0 < ε) (hb : 0 < B) (hf : Density (σ n) f)
    (hc : ∀ᵐ v ∂σ n, f v ≤ B) (hs : Symmetric (σ n) f) :
    let φ := logTest ε B f
    testSlope f ε B φ ≤ 0 ∧
      smoothWalkD ε f = ENNReal.ofReal (-testSlope f ε B φ) := by
  let φ := logTest ε B f
  have hp : Test φ := (log_test hf.meas he hb).2.1
  have hps : Symmetric (σ n) φ := by
    intro e
    filter_upwards [hs e] with v hv
    simp only [φ, logTest, hv]
  let w (x : Walk n) := min B (max (f x) 0)
  let g (x y : Walk n) := (φ x - φ y) * w x
  let z (x y : Walk n) := smoothD ε (f x) (f y)
  have hw : Measurable w := measurable_const.min (hf.meas.max measurable_const)
  have hg : Measurable (Function.uncurry g) :=
    ((hp.1.comp measurable_fst).sub (hp.1.comp measurable_snd)).mul (hw.comp measurable_fst)
  have hgb : ∃ C : ℝ, ∀ x y, |g x y| ≤ C := by
    refine ⟨B, ?_⟩
    intro x y
    have hdiff : |φ x - φ y| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hp.2 x).1, (hp.2 y).2], by linarith [(hp.2 x).2, (hp.2 y).1]⟩
    have hw0 : 0 ≤ w x := le_min hb.le (le_max_right ..)
    rw [show g x y = (φ x - φ y) * w x from rfl, abs_mul, abs_of_nonneg hw0]
    exact (mul_le_of_le_one_left hw0 hdiff).trans (min_le_left ..)
  have hz : Measurable (Function.uncurry z) := by
    unfold Function.uncurry z smoothD
    have := hf.meas
    fun_prop
  have hrev := pair_reversal 0 1 Fin.zero_ne_one g hg hgb
  have hgood := pair_ae (n := n) (P := fun v => 0 ≤ f v ∧ f v ≤ B)
    ((measurableSet_le measurable_const hf.meas).inter (measurableSet_le hf.meas measurable_const))
    (hf.nonneg.and hc)
  have hex (v : Walk n) (hv : 0 ≤ f v ∧ f v ≤ B) : w v = f v :=
    (min_eq_right (max_le hv.2 hb.le)).trans (max_eq_left hv.1)
  have hlog := (log_test hf.meas he hb).2.2
  have hsb (v u : Walk n) (hv : 0 ≤ f v ∧ f v ≤ B) (hu : 0 ≤ f u ∧ f u ≤ B) :
      0 ≤ z v u ∧ z v u = logRange ε B * (g v u + g u v) := by
    simp only [g, hex v hv, hex u hu]
    exact smooth_bilinear he hb hv.1 hu.1 (hlog v hv.1 hv.2) (hlog u hu.1 hu.2)
  have h := reversed_drop g hg hgb hrev (a := logRange ε B) (z := z) hz
    (hgood.mono fun p hv => hsb _ _ hv.1 hv.2)
  have hpair : (∫ v, ∫ θ, g v (turn 0 1 v θ) ∂angleLaw ∂σ n) = pairDrop f φ 0 1 := by
    apply integral_congr_ae
    filter_upwards [hf.nonneg.and hc] with v hv
    simp only [g, hex v hv, integral_mul_const]
  change testSlope f ε B φ ≤ 0 ∧ smoothWalkD ε f = ENNReal.ofReal (-testSlope f ε B φ)
  dsimp only at h
  rw [hpair] at h
  rw [testSlope, walk_gain_drop hf hs hp hps, mul_neg, neg_nonpos, neg_neg]
  exact h

end KacRelaxation
