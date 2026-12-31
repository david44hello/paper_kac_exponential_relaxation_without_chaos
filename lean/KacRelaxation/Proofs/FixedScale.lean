-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet
public import KacRelaxation.Proofs.FieldBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

lemma scale_diss {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    diss (a*x) (a*y) = ENNReal.ofReal a * diss x y := by
  unfold diss
  simp only [mul_right_inj' ha.ne', mul_eq_zero, ha.ne', false_or]
  split
  · simp
  split
  · exact (ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr ha)).symm
  next h =>
    push Not at h
    rw [log_mul ha.ne' h.1, log_mul ha.ne' h.2, add_sub_add_left_eq_sub,
      ← mul_sub, mul_assoc, ENNReal.ofReal_mul ha.le]

lemma scale_gasD {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Gas n → ℝ) (γ : ℝ) (b : Kernel) :
    gasD γ b (fun x => a*f x) = ENNReal.ofReal a * gasD γ b f := by
  unfold gasD
  simp_rw [scale_diss ha, mul_left_comm _ (ENNReal.ofReal a),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_div_assoc]

lemma scaled_entropy {n : ℕ} {f : Gas n → ℝ} (hf : Density (πN n) f) (hb : Bdd (πN n) f)
    {a : ℝ} (ha : 0 < a) :
    rawEntropy (πN n) (fun x => a*f x) = a * H (πN n) f := by
  letI := gas_probability n
  have he : (fun x => a*f x * log (a*f x)) =
      fun x => a*log a * f x + a * (f x*log (f x)) := by
    funext x
    by_cases ht : f x = 0
    · simp [ht]
    rw [log_mul ha.ne' ht]
    ring
  rw [rawEntropy, H, he, integral_add ((density_integrable hf).const_mul _)
    ((finite_of_bdd hf hb).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hf.mass, H]
  ring

theorem fixed_of_normalized {γ a m C : ℝ} (hC : 1 ≤ C)
    (h : ∀ b : Kernel, Profile b → Lower b a m →
      ∀ n : ℕ, n ≤ 2 → ∀ f : Gas n → ℝ, Density (πN n) f →
      Symmetric (πN n) f → Bdd (πN n) f →
      ENNReal.ofReal (H (πN n) f) ≤ ENNReal.ofReal C * gasD γ b f) :
    FixedShell γ a m := by
  refine ⟨C,hC,?_⟩
  intro b hp hl n hn f hf hf0 hs hb
  letI := gas_probability n
  obtain ⟨B,hB⟩ := hb
  have hi : Integrable f (πN n) := by
    refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hf0,hB] with x hx hx'
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact hx'
  let t := ∫ x, f x ∂πN n
  have ht : 0 ≤ t := integral_nonneg_of_ae hf0
  rcases ht.eq_or_lt with hz|ht
  · have he := (integral_eq_zero_iff_of_nonneg_ae hf0 hi).mp hz.symm
    have hH : H (πN n) f = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero (μ:=πN n) (G:=ℝ))
      filter_upwards [he] with x hx
      simp [show f x = 0 from hx]
    change ENNReal.ofReal (H (πN n) f - t * log t) ≤ _
    simp [hH, ← hz]
  let g := fun x => f x / t
  have hg : Density (πN n) g := by
    refine ⟨hf.div_const t, hf0.mono (fun x hx => div_nonneg hx ht.le),?_⟩
    rw [show g = _ from rfl, integral_div]
    exact div_self ht.ne'
  have hgB : Bdd (πN n) g :=
    ⟨B/t,hB.mono (fun x hx => div_le_div_of_nonneg_right hx ht.le)⟩
  have hgs : Symmetric (πN n) g := by
    intro e
    filter_upwards [hs e] with x hx
    simp [g,hx]
  have he : f = fun x => t * g x := by
    funext x
    exact (mul_div_cancel₀ _ ht.ne').symm
  rw [he,scaled_entropy hg hgB ht,scale_gasD ht,ENNReal.ofReal_mul ht.le,
    mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul_right (h b hp hl n hn g hg hgs hgB) _

end KacRelaxation
