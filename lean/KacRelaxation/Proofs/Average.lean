-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.Telescoping
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem cor_average {γ a m B : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hπ : ∀ n, IsProbabilityMeasure (πN n))
    (hsteps : FastSteps γ a m B) : Average γ a m B := by
  obtain ⟨r, c, C, l₀, n₀, hr, hc, hC, hl₀, hfast⟩ := hsteps
  let p : ℝ := γ / 2
  have hp : 0 < p := half_pos hγ
  have hp₁ : p ≤ 1 := by
    dsimp [p]
    linarith
  have hgeom : ∀ z : ℝ, 0 < z → 0 < (1 - r ^ (-z))⁻¹ := by
    intro z hz
    apply inv_pos.mpr
    apply sub_pos.mpr
    simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_of_exponent_lt hr (neg_lt_zero.mpr hz))
  let D := C / c * ((1 - r ^ (-p))⁻¹ + (1 - r ^ (-(1 : ℝ)))⁻¹)
  have hD : 0 < D :=
    mul_pos (div_pos hC hc) (add_pos (hgeom p hp) (hgeom 1 zero_lt_one))
  refine ⟨2 * D, l₀, n₀, mul_pos (by norm_num) hD,
    lt_of_lt_of_le zero_lt_one hl₀, ?_⟩
  intro b hb hlow hupp n hn F hF hB hd l t hl ht
  letI := hπ n
  have hM : 0 ≤ H (πN n) (F t) + 1 :=
    add_nonneg (H_nonneg (hF.1.1 t ht)) zero_le_one
  let A : ℝ → ℝ≥0∞ := fun x => ∫⁻ s in Icc t (t+1), fastH x (F s)
  obtain ⟨hlim, hstep⟩ := hfast b hb hlow hupp n hn F hF hB hd t ht
  have hl₁ : 1 ≤ l := hl₀.trans hl
  have havg : (A l).toReal ≤
      D * (l ^ (-p) + l ^ (-(1 : ℝ))) * (H (πN n) (F t) + 1) :=
    level_average (q := 1) hr hp zero_lt_one hc hC.le hM
      (fun x => (A x).toReal) l hl₁
      (fun x hx => (hstep x (hl.trans hx)).2) hlim
  have hpow : l ^ (-(1 : ℝ)) ≤ l ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hl₁ (neg_le_neg hp₁)
  have hfin : A l ≠ ∞ := (hstep l hl).1
  calc
    A l = ENNReal.ofReal (A l).toReal := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (2 * D * l ^ (-p) * (H (πN n) (F t) + 1)) := by
      apply ENNReal.ofReal_le_ofReal
      refine havg.trans (mul_le_mul_of_nonneg_right ?_ hM)
      calc
        D * (l ^ (-p) + l ^ (-(1 : ℝ))) ≤ D * (l ^ (-p) + l ^ (-p)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hD.le
        _ = 2 * D * l ^ (-p) := by ring

end KacRelaxation
