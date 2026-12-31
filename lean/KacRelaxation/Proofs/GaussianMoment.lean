-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

open ProbabilityTheory

theorem mixture_moment {k : ℝ} (hk : 1 < k) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ p : Temp,
      Integrable (fun x : ℝ => ‖x‖ ^ (2*k)) p.mix ∧
      (∫ x : ℝ, ‖x‖ ^ (2*k) ∂p.mix) ≤ G * (1 + p.δ * p.T^k) := by
  have hk0 : 0 < k := by linarith
  have h2k : 0 < 2 * k := by positivity
  let f : ℝ → ℝ := fun x => ‖x‖ ^ (2 * k)
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hbase : Integrable f (stdGaussian ℝ) := by
    have hmem := ProbabilityTheory.IsGaussian.memLp_id (stdGaussian ℝ)
      (ENNReal.ofReal (2 * k)) ENNReal.ofReal_ne_top
    have hpow : Integrable
        (fun x : ℝ => ‖id x‖ ^ (ENNReal.ofReal (2 * k)).toReal)
        (stdGaussian ℝ) := by
      apply hmem.integrable_norm_rpow
      all_goals
        first
        | exact ENNReal.ofReal_ne_top
        | exact (ENNReal.ofReal_pos.mpr h2k).ne'
        | positivity
    simpa only [f, id_eq, ENNReal.toReal_ofReal h2k.le] using hpow
  let m : ℝ := ∫ x, f x ∂stdGaussian ℝ
  have hm : 0 ≤ m := by
    unfold m f
    exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) _
  have hnormal (s : ℝ) (hs : 0 < s) :
      Integrable f (normal s) ∧
        (∫ x, f x ∂normal s) = s ^ k * m := by
    have hg : Measurable (fun x : ℝ => √s * x) := by fun_prop
    have hroot : (√s) ^ (2 * k) = s ^ k := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast_mul (Real.sqrt_nonneg s), Real.sq_sqrt hs.le]
    have hscale : (fun x : ℝ => f (√s * x)) =
        (fun x : ℝ => s ^ k * f x) := by
      funext x
      dsimp only [f]
      rw [norm_mul, Real.norm_eq_abs (√s), abs_of_nonneg (Real.sqrt_nonneg s),
        Real.mul_rpow (Real.sqrt_nonneg s) (norm_nonneg x), hroot]
    unfold normal
    constructor
    · rw [integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
      change Integrable (fun x : ℝ => f (√s * x)) (stdGaussian ℝ)
      rw [hscale]
      exact hbase.const_mul (s ^ k)
    · rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]
      change (∫ x : ℝ, f (√s * x) ∂stdGaussian ℝ) = s ^ k * m
      rw [hscale, integral_const_mul]
  refine ⟨1 + m, by linarith, ?_⟩
  intro p
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hd : 0 ≤ 1 - p.δ := by linarith [p.small]
  have hδ : 0 < p.δ := p.hot
  obtain ⟨hia, hea⟩ := hnormal p.a ha
  obtain ⟨hiT, heT⟩ := hnormal p.T hT
  have hicold : Integrable f (ENNReal.ofReal (1 - p.δ) • normal p.a) :=
    hia.smul_measure ENNReal.ofReal_ne_top
  have hihot : Integrable f (ENNReal.ofReal p.δ • normal p.T) :=
    hiT.smul_measure ENNReal.ofReal_ne_top
  have hak : p.a ^ k ≤ 1 := by
    calc
      p.a ^ k ≤ (1 : ℝ) ^ k := Real.rpow_le_rpow ha.le p.cool hk0.le
      _ = 1 := Real.one_rpow _
  have hcold : (1 - p.δ) * p.a ^ k ≤ 1 := by
    calc
      (1 - p.δ) * p.a ^ k ≤ (1 - p.δ) * 1 :=
        mul_le_mul_of_nonneg_left hak hd
      _ ≤ 1 := by linarith
  change Integrable f p.mix ∧
    (∫ x, f x ∂p.mix) ≤ (1 + m) * (1 + p.δ * p.T ^ k)
  unfold mix
  refine ⟨hicold.add_measure hihot, ?_⟩
  rw [integral_add_measure hicold hihot, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal hδ.le, smul_eq_mul, smul_eq_mul, hea, heT]
  calc
    (1 - p.δ) * (p.a ^ k * m) + p.δ * (p.T ^ k * m) =
        m * ((1 - p.δ) * p.a ^ k + p.δ * p.T ^ k) := by ring
    _ ≤ m * (1 + p.δ * p.T ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcold]) hm
    _ ≤ (1 + m) * (1 + p.δ * p.T ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Temp

end KacRelaxation
