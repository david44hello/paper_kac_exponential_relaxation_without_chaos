-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.LevelMass
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma defect_level_entropy_cap {g : Ω → ℝ} {B : ℝ}
    (hg : Density μ g) (hb : ∀ᵐ x ∂μ, g x ≤ exp B) :
    H μ g ≤ B := by
  have hi : Integrable (fun x => g x * log (g x)) μ :=
    finite_of_bdd hg ⟨exp B, hb⟩
  calc
    H μ g ≤ ∫ x, B * g x ∂μ := by
      unfold H
      apply integral_mono_ae hi ((density_integrable hg).const_mul B)
      filter_upwards [hg.nonneg, hb] with x hx hxb
      change g x * log (g x) ≤ B * g x
      rcases hx.eq_or_lt with hz | hp
      · simp [← hz]
      · rw [mul_comm B]
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact (Real.log_le_log hp hxb).trans_eq (Real.log_exp B)
    _ = B := by rw [integral_const_mul, hg.mass, mul_one]

theorem defect_level {P : (Ω → ℝ) → Ω → ℝ} {S : (Ω → ℝ) → Prop}
    (act : Action μ P) (stable : Stable S) {A C : ℝ} (ha : 1024 ≤ A) (hc : 1024*C ≤ A)
    (hd : Defect μ S P C) {f : Ω → ℝ} (hf : Part μ f) (hs : S f)
    (hcap : ∀ᵐ x ∂μ, f x ≤ exp A) (hm : mass μ f ≤ 1) :
    plusH μ (P f) ≤ A / 256 * mass μ f := by
  let m := mass μ f
  have hm0 : 0 ≤ m := by
    change 0 ≤ ∫ x, f x ∂μ
    exact integral_nonneg_of_ae hf.nonneg
  change m ≤ 1 at hm
  change plusH μ (P f) ≤ A / 256 * m
  rcases hm0.eq_or_lt with hzero | hpos
  · have hPf := act.maps f hf
    have hint : (∫ x, P f x ∂μ) = 0 :=
      (act.integral f hf).trans hzero.symm
    have hPf0 : P f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hPf.nonneg hPf.integrable).mp hint
    have hplus : plusH μ (P f) = 0 := by
      unfold plusH
      calc
        _ = ∫ _x : Ω, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hPf0] with x hx
          change P f x = 0 at hx
          simp [hx]
        _ = 0 := by simp
    simp [hplus, ← hzero]
  let q := -log m
  have hq : 0 ≤ q := by
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hm)
  have hexpq : exp q = m⁻¹ := by
    change exp (-log m) = m⁻¹
    rw [Real.exp_neg, Real.exp_log hpos]
  have hexpnq : exp (-q) = m := by
    rw [Real.exp_neg, hexpq, inv_inv]
  let G : Ω → ℝ := fun x => m⁻¹ * f x
  have hinv : 0 ≤ m⁻¹ := inv_nonneg.mpr hpos.le
  have hG : Part μ G := hf.scale hinv
  have hGmass : (∫ x, G x ∂μ) = 1 := by
    dsimp only [G]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'
  have hGd : Density μ G := ⟨hG.meas, hG.nonneg, hGmass⟩
  have hGs : S G := stable f hs (fun z => m⁻¹ * z)
  have hGcap : ∀ᵐ x ∂μ, G x ≤ exp (A + q) := by
    filter_upwards [hcap] with x hx
    rw [Real.exp_add, hexpq, mul_comm (exp A)]
    exact mul_le_mul_of_nonneg_left hx hinv
  have hHG : H μ G ≤ A + q :=
    defect_level_entropy_cap hGd hGcap
  have hPG := act.maps G hG
  have hPGmass : (∫ x, P G x ∂μ) = 1 :=
    (act.integral G hG).trans hGmass
  have hPGcap : ∀ᵐ x ∂μ, P G x ≤ exp (A + q) :=
    act.cap G hG (exp (A + q)) hGcap
  have hHPG : H μ (P G) ≤ (1 / 512 : ℝ) * (A + q) := by
    have hdef := hd G hGd hG.bdd hGs
    linarith only [hdef, hHG, hc, hq]
  have hlevel := level_mass (μ := μ) (G := P G) (A := A) (q := q)
    (ε := (1 : ℝ) / 512) (by linarith only [ha]) hq (by norm_num)
    hPG.meas hPG.nonneg hPGcap hPGmass hHPG
  have hscale : P f =ᵐ[μ] fun x => m * P G x := by
    have he : (fun x => m * G x) = f := by
      funext x
      change m * (m⁻¹ * f x) = f x
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have h := act.scale G hG m hpos.le
    rw [he] at h
    exact h
  calc
    plusH μ (P f) =
        m * (∫ x, P G x * log (1 + exp (-q) * P G x) ∂μ) := by
      unfold plusH
      rw [hexpnq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hscale] with x hx
      change P f x = m * P G x at hx
      simp only [hx, mul_assoc]
    _ ≤ m * (1 / 512 * A + 2) :=
      mul_le_mul_of_nonneg_left hlevel hpos.le
    _ ≤ m * (A / 256) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      linarith only [ha]
    _ = A / 256 * m := mul_comm _ _

end Tightening

end KacRelaxation
