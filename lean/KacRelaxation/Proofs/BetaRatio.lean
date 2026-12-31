-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Fourth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma continuous_betaKernel {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Continuous (betaKernel a b) := by
  show Continuous (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1))
  exact (continuous_id.rpow_const fun _ => Or.inr (sub_nonneg.mpr ha)).mul
    ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (sub_nonneg.mpr hb))

private lemma betaKernel_nonneg {a b u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ betaKernel a b u := by
  unfold betaKernel
  exact mul_nonneg (Real.rpow_nonneg hu0 (a - 1))
    (Real.rpow_nonneg (sub_nonneg.mpr hu1) (b - 1))

private lemma betaKernel_le_on_Icc {a b s u : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs' : s ≤ 1) (hu0 : 0 ≤ u) (hus : u ≤ s) :
    betaKernel a b u ≤ s ^ (a - 1) := by
  unfold betaKernel
  have h1 : u ^ (a - 1) ≤ s ^ (a - 1) :=
    Real.rpow_le_rpow hu0 hus (sub_nonneg.mpr ha)
  have h2 : (1 - u) ^ (b - 1) ≤ 1 := by
    calc (1 - u) ^ (b - 1)
        ≤ (1 : ℝ) ^ (b - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (sub_nonneg.mpr hb)
      _ = 1 := Real.one_rpow (b - 1)
  have h2_nonneg : 0 ≤ (1 - u) ^ (b - 1) :=
    Real.rpow_nonneg (by linarith) (b - 1)
  have hs_nonneg : 0 ≤ s ^ (a - 1) :=
    Real.rpow_nonneg (by linarith) (a - 1)
  calc u ^ (a - 1) * (1 - u) ^ (b - 1)
      ≤ s ^ (a - 1) * 1 := mul_le_mul h1 h2 h2_nonneg hs_nonneg
    _ = s ^ (a - 1) := mul_one _

private lemma betaKernel_ge_on_mid {a b u : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu1 : (1 / 4 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) :
    (1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1) ≤ betaKernel a b u := by
  unfold betaKernel
  have h1 : (1 / 4 : ℝ) ^ (a - 1) ≤ u ^ (a - 1) :=
    Real.rpow_le_rpow (by norm_num) hu1 (sub_nonneg.mpr ha)
  have h2 : (1 / 4 : ℝ) ^ (b - 1) ≤ (1 - u) ^ (b - 1) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (sub_nonneg.mpr hb)
  exact mul_le_mul h1 h2
    (Real.rpow_nonneg (by norm_num) (b - 1))
    (Real.rpow_nonneg (by linarith) (a - 1))

theorem beta_ratio {a b s : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ u in Ioc (0:ℝ) s, betaKernel a b u) / (∫ u in Ioc (0:ℝ) 1, betaKernel a b u)
      ≤ 4^(a+b) * s^a := by
  rw [← intervalIntegral.integral_of_le hs.le,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (betaKernel a b) := continuous_betaKernel ha hb
  have hnum : ∫ u in (0 : ℝ)..s, betaKernel a b u ≤ s ^ a := by
    calc ∫ u in (0 : ℝ)..s, betaKernel a b u
        ≤ ∫ _ in (0 : ℝ)..s, s ^ (a - 1) := by
          apply intervalIntegral.integral_mono_on hs.le
            (hcont.intervalIntegrable 0 s)
            ((continuous_const : Continuous fun _ : ℝ => s ^ (a - 1)).intervalIntegrable 0 s)
          intro u hu
          exact betaKernel_le_on_Icc ha hb hs' hu.1 hu.2
      _ = (s - 0) * s ^ (a - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = s ^ (1 : ℝ) * s ^ (a - 1) := by
          rw [sub_zero, Real.rpow_one]
      _ = s ^ (1 + (a - 1)) := (Real.rpow_add hs 1 (a - 1)).symm
      _ = s ^ a := by congr 1; ring
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hmid : (1 / 4 : ℝ) ^ (a + b) ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2), betaKernel a b u := by
    have hmid_const :
        (1 / 2 - 1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1)) ≤
          ∫ u in (1 / 4 : ℝ)..(1 / 2), betaKernel a b u := by
      calc (1 / 2 - 1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1))
          = ∫ _ in (1 / 4 : ℝ)..(1 / 2), (1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2), betaKernel a b u := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                ((continuous_const : Continuous fun _ : ℝ =>
                  (1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1)).intervalIntegrable (1 / 4) (1 / 2))
                (hcont.intervalIntegrable (1 / 4) (1 / 2))
              intro u hu
              exact betaKernel_ge_on_mid ha hb hu.1 hu.2
    have heq :
        (1 / 2 - 1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1)) =
          (1 / 4 : ℝ) ^ (a + b - 1) := by
      calc (1 / 2 - 1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1))
          = (1 / 4 : ℝ) ^ (1 : ℝ) * ((1 / 4 : ℝ) ^ (a - 1) * (1 / 4 : ℝ) ^ (b - 1)) := by
              rw [Real.rpow_one]
              congr 1
              norm_num
        _ = (1 / 4 : ℝ) ^ (1 : ℝ) * (1 / 4 : ℝ) ^ ((a - 1) + (b - 1)) := by
              rw [← Real.rpow_add hq (a - 1) (b - 1)]
        _ = (1 / 4 : ℝ) ^ (1 + ((a - 1) + (b - 1))) := by
              rw [← Real.rpow_add hq 1 ((a - 1) + (b - 1))]
        _ = (1 / 4 : ℝ) ^ (a + b - 1) := by congr 1; ring
    have hpow : (1 / 4 : ℝ) ^ (a + b) ≤ (1 / 4 : ℝ) ^ (a + b - 1) := by
      have h1 : (1 / 4 : ℝ) ^ (a + b) = (1 / 4 : ℝ) ^ (a + b - 1) * (1 / 4 : ℝ) := by
        calc (1 / 4 : ℝ) ^ (a + b)
            = (1 / 4 : ℝ) ^ ((a + b - 1) + 1) := by congr 1; ring
          _ = (1 / 4 : ℝ) ^ (a + b - 1) * (1 / 4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_add hq (a + b - 1) 1
          _ = (1 / 4 : ℝ) ^ (a + b - 1) * (1 / 4 : ℝ) := by rw [Real.rpow_one]
      have hnonneg : 0 ≤ (1 / 4 : ℝ) ^ (a + b - 1) := Real.rpow_nonneg hq.le (a + b - 1)
      linarith
    linarith
  have hsplit1 :
      (∫ u in (0 : ℝ)..(1 / 4), betaKernel a b u) +
        (∫ u in (1 / 4 : ℝ)..1, betaKernel a b u) =
        ∫ u in (0 : ℝ)..1, betaKernel a b u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 4))
      (hcont.intervalIntegrable (1 / 4) 1)
  have hsplit2 :
      (∫ u in (1 / 4 : ℝ)..(1 / 2), betaKernel a b u) +
        (∫ u in (1 / 2 : ℝ)..1, betaKernel a b u) =
        ∫ u in (1 / 4 : ℝ)..1, betaKernel a b u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (1 / 4) (1 / 2))
      (hcont.intervalIntegrable (1 / 2) 1)
  have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4), betaKernel a b u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      betaKernel_nonneg hu.1 (by linarith [hu.2])
  have hnn2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, betaKernel a b u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      betaKernel_nonneg (by linarith [hu.1]) hu.2
  have hden : (1 / 4 : ℝ) ^ (a + b) ≤ ∫ u in (0 : ℝ)..1, betaKernel a b u := by linarith
  have hden_pos : 0 < ∫ u in (0 : ℝ)..1, betaKernel a b u :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hq (a + b)) hden
  have h4mul : (4 : ℝ) ^ (a + b) * (1 / 4 : ℝ) ^ (a + b) = 1 := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h41 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
    rw [h41, Real.one_rpow]
  have h1le : 1 ≤ (4 : ℝ) ^ (a + b) * ∫ u in (0 : ℝ)..1, betaKernel a b u := by
    calc (1 : ℝ)
        = (4 : ℝ) ^ (a + b) * (1 / 4 : ℝ) ^ (a + b) := h4mul.symm
      _ ≤ (4 : ℝ) ^ (a + b) * ∫ u in (0 : ℝ)..1, betaKernel a b u :=
          mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg (by norm_num) (a + b))
  rw [div_le_iff₀ hden_pos]
  calc ∫ u in (0 : ℝ)..s, betaKernel a b u
      ≤ s ^ a := hnum
    _ = s ^ a * 1 := (mul_one _).symm
    _ ≤ s ^ a * ((4 : ℝ) ^ (a + b) * ∫ u in (0 : ℝ)..1, betaKernel a b u) :=
        mul_le_mul_of_nonneg_left h1le (Real.rpow_nonneg hs.le a)
    _ = (4 : ℝ) ^ (a + b) * s ^ a * ∫ u in (0 : ℝ)..1, betaKernel a b u := by ring

end KacRelaxation
