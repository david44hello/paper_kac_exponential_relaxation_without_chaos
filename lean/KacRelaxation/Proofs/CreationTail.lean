-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.ExpTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma creation_tail_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} {f g : Ω → ℝ} {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hf : ∀ᵐ v ∂μ.restrict s, 0 ≤ f v)
    (hfg : ∀ᵐ v ∂μ.restrict s, f v ≤ K * g v)
    (hg : (∫⁻ v, ENNReal.ofReal (g v) ∂μ) ≤ ENNReal.ofReal M) :
    (∫ v in s, f v ∂μ) ≤ K * M := by
  by_cases hi : Integrable f (μ.restrict s)
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hM)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi hf, ENNReal.ofReal_mul hK]
    calc
      (∫⁻ v in s, ENNReal.ofReal (f v) ∂μ) ≤
          ∫⁻ v in s, ENNReal.ofReal K * ENNReal.ofReal (g v) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hfg] with v hv
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal hv
      _ ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal (g v) ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal K * (∫⁻ v, ENNReal.ofReal (g v) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal M :=
        mul_le_mul_of_nonneg_left hg (by positivity)
  · rw [integral_undef hi]
    exact mul_nonneg hK hM

private lemma creation_tail_pointwise {p a C d L x : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hC : 1 ≤ C)
    (habs : ∀ y : ℝ, 0 ≤ y → y ≤ C * exp (a * y ^ p))
    (hd : d ≤ a / (3 : ℝ) ^ p)
    (hL : 0 ≤ L) (hx : 0 ≤ x) (hxl : L / 3 ≤ x) :
    x ≤ (C * exp (-(d * L ^ p))) * exp (2 * a * x ^ p) := by
  have hsmall : d * L ^ p ≤ a * x ^ p := by
    calc
      d * L ^ p ≤ a / (3 : ℝ) ^ p * L ^ p :=
        mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hL _)
      _ = a * (L / 3) ^ p := by
        rw [Real.div_rpow hL (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ a * x ^ p :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hxl hp.le) ha.le
  refine (habs x hx).trans ?_
  rw [mul_assoc C (exp _) (exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ C)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma creation_tail_rpow (r γ : ℝ) (hr : 0 ≤ r) :
    (r ^ 2) ^ (γ / 2) = r ^ γ := by
  calc
    (r ^ 2) ^ (γ / 2) = (r ^ (2 : ℝ)) ^ (γ / 2) := by
      rw [Real.rpow_two]
    _ = r ^ ((2 : ℝ) * (γ / 2)) := (Real.rpow_mul hr _ _).symm
    _ = r ^ γ := by
      rw [show (2 : ℝ) * (γ / 2) = γ by ring]

theorem creation_tail {γ : ℝ} {b : Kernel} (hγ : 0 < γ) (hc : Creation γ b) :
    ∃ T A d : ℝ, 0 < T ∧ 1 ≤ A ∧ 0 < d ∧ d ≤ 1/2 ∧
    ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), GasSolution γ b F → Bdd (πN n) (F 0) →
    ∀ t L : ℝ, T ≤ t → 48 ≤ L →
      tailEnergy (πN n) (F t) (L/3) ≤ A * exp (-(d * L ^ (γ/2))) := by
  obtain ⟨c, T, M, hc0, hT, hM, hcreate⟩ := hc
  let p : ℝ := γ / 2
  let a : ℝ := c * T / 2
  have hp : 0 < p := by
    unfold p
    positivity
  have ha : 0 < a := by
    unfold a
    positivity
  obtain ⟨C, hC, habs⟩ := exp_absorb hp ha
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  let d : ℝ := min (1 / 2) (a / (3 : ℝ) ^ p)
  have hd : 0 < d := by
    unfold d
    exact lt_min (by norm_num) (by positivity)
  have hdhalf : d ≤ 1 / 2 := min_le_left _ _
  have hddiv : d ≤ a / (3 : ℝ) ^ p := min_le_right _ _
  have haeq : 2 * a = c * T := by
    unfold a
    ring
  refine ⟨T, max 1 (C * M), d, hT, le_max_left _ _, hd, hdhalf, ?_⟩
  intro n F hF hB t L ht hL
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have hL0 : 0 ≤ L := by linarith
  have hnonneg : ∀ᵐ v ∂πN n, 0 ≤ F t v := by
    rcases hF with ⟨_, hcut⟩ | hlim
    · exact (hcut.1.1 t ht0.le).nonneg
    · exact (hlim.1 t ht0.le).nonneg
  have hm := hcreate n F hF hB t ht0
  rw [min_eq_right ht] at hm
  let S : Set (Gas n) := {v | L / 3 ≤ ‖v 0‖ ^ 2}
  have hs : MeasurableSet S := by
    unfold S
    exact measurableSet_le measurable_const
      (show Measurable (fun v : Gas n => ‖v 0‖ ^ 2) by fun_prop)
  have hFn : ∀ᵐ v ∂(πN n).restrict S, 0 ≤ F t v :=
    ae_restrict_of_ae hnonneg
  calc
    tailEnergy (πN n) (F t) (L/3) ≤
        (C * exp (-(d * L ^ p))) * M := by
      refine creation_tail_integral (μ := πN n) (s := S)
        (f := fun v : Gas n => ‖v 0‖ ^ 2 * F t v)
        (g := fun v : Gas n => exp (c * T * ‖v 0‖ ^ γ) * F t v)
        (K := C * exp (-(d * L ^ p))) (M := M)
        (mul_nonneg hC0 (Real.exp_pos _).le) hM.le ?_ ?_ hm
      · filter_upwards [hFn] with v hv
        exact mul_nonneg (sq_nonneg _) hv
      · filter_upwards [ae_restrict_mem hs, hFn] with v hv hvF
        change L / 3 ≤ ‖v 0‖ ^ 2 at hv
        have hb := creation_tail_pointwise hp ha hC habs hddiv hL0
          (sq_nonneg ‖v 0‖) hv
        have hpow : (‖v 0‖ ^ 2) ^ p = ‖v 0‖ ^ γ :=
          creation_tail_rpow _ _ (norm_nonneg _)
        rw [haeq, hpow] at hb
        exact (mul_le_mul_of_nonneg_right hb hvF).trans_eq (mul_assoc _ _ _)
    _ = C * M * exp (-(d * L ^ p)) := by ring
    _ ≤ max 1 (C * M) * exp (-(d * L ^ (γ / 2))) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end KacRelaxation
