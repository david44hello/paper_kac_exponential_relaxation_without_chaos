-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Boxed
public import KacRelaxation.Proofs.PairSlope
public import KacRelaxation.Proofs.SmoothLimit
public import KacRelaxation.Proofs.SmoothTangent

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {f : Field n} {ε B : ℝ}

private theorem shifted_le (he : 0 < ε) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (smoothD ε x y) ≤ diss x y := by
  by_cases heq : x = y
  · simp [heq, smoothD]
  rw [diss, if_neg heq]
  split
  · exact le_top
  next hn =>
    have hx' := hx.lt_of_ne (Ne.symm fun h => hn (.inl h))
    have hy' := hy.lt_of_ne (Ne.symm fun h => hn (.inr h))
    apply ENNReal.ofReal_le_ofReal
    have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
        log (a + ε) - log (b + ε) ≤ log a - log b := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div ha.ne' hb.ne']
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) hb]
      nlinarith
    unfold smoothD
    rcases le_total y x with h|h
    · exact mul_le_mul_of_nonneg_left (hlog hx' hy' h) (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left (by linarith [hlog hy' hx' h]) (sub_nonpos.mpr h)

private theorem average_test (hf : Boxed f B) (e : Edge n)
    {φ : Field n} (hp : Test φ) :
    meanTest (σ n) (circle e f) φ = meanTest (σ n) f (circle e φ) := by
  let g := fun x y : Walk n => φ y * f x
  have hm : Measurable (Function.uncurry g) :=
    (hp.1.comp measurable_snd).mul (hf.meas.comp measurable_fst)
  have hb : ∃ C, ∀ x y, |g x y| ≤ C := by
    refine ⟨B, fun x y => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ g x y from mul_nonneg (hp.2 y).1 (hf.bound x).1)]
    exact (mul_le_of_le_one_left (hf.bound x).1 (hp.2 y).2).trans (hf.bound x).2
  have h := pair_reversal _ _ (Finset.mem_Ioi.mp e.2.property).ne g hm hb
  simpa only [meanTest, circle, g, integral_const_mul, integral_mul_const] using h

theorem smooth_gap_le (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (he : 0 < ε) (e : Edge n) :
    ENNReal.ofReal (smoothH (σ n) ε f - smoothH (σ n) ε (circle e f)) ≤ walkD f := by
  let _ := walk_probability n
  let φ := logTest ε B f
  obtain ⟨_, hp, hl⟩ := log_test hf.meas he hb
  have hs' : Symmetric (σ n) φ := by
    intro p
    filter_upwards [hs p] with x hx
    simp only [φ, logTest, hx]
  have hc := ae_of_all (σ n) (fun x => (hf.bound x).2)
  have ht := smooth_tangent he hd (hf.avg_density hd e) hc
    (ae_of_all _ (fun x => ((hf.avg e).bound x).2)) hp
    (ae_of_all _ fun x => hl x (hf.bound x).1 (hf.bound x).2)
  have hd' := (pair_slope he hb hd hc hs).2
  rw [testSlope, walk_gain_drop hd hs hp hs',
    ← pair_drop_same _ _ (Finset.mem_Ioi.mp e.2.property).ne hd hs hp hs',
    pair_drop_difference _ _ (Finset.mem_Ioi.mp e.2.property) hd hp] at hd'
  rw [average_test hf e hp] at ht
  refine le_trans (b := smoothWalkD ε f) ?_ ?_
  · rw [hd']
    apply ENNReal.ofReal_le_ofReal
    unfold circle at ht ⊢
    linarith only [ht]
  · exact ENNReal.div_le_div_right (lintegral_mono fun x => lintegral_mono fun θ =>
      shifted_le he (hf.bound x).1 (hf.bound (turn 0 1 x θ)).1) _

theorem gap_le_diss (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (e : Edge n) :
    ENNReal.ofReal (∫ x, defect e f x ∂σ n) ≤ walkD f := by
  let _ := walk_probability n
  rw [hf.gap_eq]
  have hlim := (smoothH_limit hd (hf.part _).bdd).sub
    (smoothH_limit (hf.avg_density hd e) ((hf.avg e).part _).bdd)
  exact le_of_tendsto (ENNReal.tendsto_ofReal hlim) (Eventually.of_forall fun j =>
    smooth_gap_le hf hd hs hb (show 0 < 1 / ((j : ℝ) + 1) by positivity) e)

end KacRelaxation.Sphere
