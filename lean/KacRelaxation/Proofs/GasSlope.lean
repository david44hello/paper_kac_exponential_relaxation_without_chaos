-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasTangent
public import KacRelaxation.Proofs.GasReverse
public import KacRelaxation.Proofs.GasSame
public import KacRelaxation.Proofs.SmoothAlgebra

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {b : Kernel} {γ : ℝ}

def smoothGasD (γ : ℝ) (b : Kernel) (ε : ℝ) (f : Gas n → ℝ) :=
  flow γ b 0 1 (fun v w => ENNReal.ofReal (smoothD ε (f v) (f w))) / 4

theorem gas_pair_slope (h : CollisionGeometry) (hcut : Cutoff b) (hγ : 0 ≤ γ)
    (hperm : ChangeCommutes n)
    {f : Gas n → ℝ} {ε B : ℝ} (he : 0 < ε) (hb : 0 < B) (hf : Density (πN n) f)
    (hc : ∀ᵐ v ∂πN n, f v ≤ B) (hs : Symmetric (πN n) f) :
    let φ := logTest ε B f
    gasSlope γ b f ε B φ ≤ 0 ∧
      smoothGasD γ b ε f = ENNReal.ofReal (-gasSlope γ b f ε B φ) := by
  let φ := logTest ε B f
  have hp : Test φ := (log_test hf.meas he hb).2.1
  let w (x : Gas n) := min B (max (f x) 0)
  let g (x y : Gas n) := (φ x - φ y) * w x
  let z (x y : Gas n) := smoothD ε (f x) (f y)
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
  have hex (v : Gas n) (hv : 0 ≤ f v ∧ f v ≤ B) : w v = f v :=
    (min_eq_right (max_le hv.2 hb.le)).trans (max_eq_left hv.1)
  have hlog := (log_test hf.meas he hb).2.2
  have hsb (v u : Gas n) (hv : 0 ≤ f v ∧ f v ≤ B) (hu : 0 ≤ f u ∧ f u ≤ B) :
      0 ≤ z v u ∧ z v u = logRange ε B * (g v u + g u v) := by
    simp only [g, hex v hv, hex u hu]
    exact smooth_bilinear he hb hv.1 hu.1 (hlog v hv.1 hv.2) (hlog u hu.1 hu.2)
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  have hgood := both_gas_states h h01 (hf.nonneg.and hc)
  have hr := gas_reverse (gas_balance h) hcut hγ h01 hg hgb hz (a := logRange ε B)
    (hgood.mono fun p hv => hsb _ _ hv.1 hv.2)
  have hd := generator_drop h hcut hγ hperm hs φ hg hgb
    (by intro e v u hv hu; simp only [g, φ, logTest, w, hv, hu])
    (by filter_upwards [hf.nonneg.and hc] with v hv; intro u; simp only [g, hex v hv])
  have hn : 0 < Count n := by unfold Count; positivity
  have hval : gasSlope γ b f ε B φ =
      -(logRange ε B / 2 * ∫ p, weighted γ b 0 1 g p ∂(πN n).prod angular) := by
    rw [gasSlope, hd]
    field_simp
    <;> ring
  change gasSlope γ b f ε B φ ≤ 0 ∧ smoothGasD γ b ε f = ENNReal.ofReal (-gasSlope γ b f ε B φ)
  rw [hval, neg_nonpos, neg_neg]
  exact hr

end KacRelaxation
