-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.Tail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma density_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hf : Density μ F) : Integrable F μ := by
  by_contra h
  have h0 : ∫ x, F x ∂μ = 0 := integral_undef h
  linarith [hf.mass]

private lemma integrable_abs_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun v => |f v - g v|) μ := by
  refine (hf.sub hg).norm.congr (ae_of_all μ fun v => ?_)
  simp only [Real.norm_eq_abs, Pi.sub_apply]

private lemma integrable_comp_permute {n : ℕ} (e : Equiv.Perm (Idx n)) {f : Gas n → ℝ}
    (hf : Integrable f (πN n)) : Integrable (fun v => f (v ∘ e)) (πN n) := by
  have hmp := gas_permute e
  have hf' : Integrable f (Measure.map (fun v : Gas n => v ∘ e) (πN n)) := by
    rwa [hmp.map_eq]
  exact (integrable_map_measure hf'.aestronglyMeasurable hmp.measurable.aemeasurable).mp hf'

private lemma integral_comp_permute {n : ℕ} (e : Equiv.Perm (Idx n)) {f : Gas n → ℝ}
    (hf : AEStronglyMeasurable f (πN n)) :
    ∫ v, f (v ∘ e) ∂πN n = ∫ v, f v ∂πN n := by
  have hmp := gas_permute e
  have hf' : AEStronglyMeasurable f (Measure.map (fun v : Gas n => v ∘ e) (πN n)) := by
    rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hf', hmp.map_eq]

private lemma shell_coord_rpow_le {n : ℕ} {k : ℝ} (hk : 0 ≤ k) {v : Gas n}
    (hv : energy v = 3 * Count n) : ‖v 0‖ ^ (2 * k) ≤ (3 * Count n) ^ k := by
  have hle : ‖v 0‖ ^ 2 ≤ 3 * Count n := by
    rw [← hv, energy]
    exact Finset.single_le_sum (f := fun i : Idx n => ‖v i‖ ^ 2)
      (fun i _ => sq_nonneg (‖v i‖)) (Finset.mem_univ (0 : Idx n))
  have h2 : ‖v 0‖ ^ (2 : ℝ) = ‖v 0‖ ^ 2 := by
    simpa using Real.rpow_natCast (‖v 0‖) 2
  rw [Real.rpow_mul (norm_nonneg (v 0)), h2]
  exact Real.rpow_le_rpow (sq_nonneg _) hle hk

theorem maxwell_limit {b : Kernel} {k C : ℝ} (hk : 2 ≤ k) (hC : 0 < C)
    (hcut : Cutoff b → CutMoments b k C)
    (htr : ∀ᶠ m : ℕ in atTop, CutMoments (truncate b m) k C) : MaxwellMoments b k := by
  refine ⟨C, hC, fun n F hF t ht => ?_⟩
  rcases hF with ⟨hcb, hsol⟩ | ⟨hFdens, _, G, hG, hL1⟩
  · exact hcut hcb n F hsol t ht
  · have hk0 : 0 ≤ k := by linarith
    have he : ∀ᵐ v ∂πN n, energy v = 3 * Count n := (gas_shell n).mono fun _ h => h.1
    have hFint : Integrable (fun v => ‖v 0‖ ^ (2 * k) * F t v) (πN n) :=
      coord_integrable (hFdens t ht) he 0 k hk0
    have hFint0 : Integrable (F t) (πN n) := density_integrable (hFdens t ht)
    have hdiff : ∀ m : ℕ, |moment (πN n) (G m t) k - moment (πN n) (F t) k| ≤
        (3 * Count n) ^ k * ∫ v, |G m t v - F t v| ∂πN n := by
      intro m
      have hGdens : Density (πN n) (G m t) := (hG m).1.1.1 t ht
      have hGint : Integrable (fun v => ‖v 0‖ ^ (2 * k) * G m t v) (πN n) :=
        coord_integrable hGdens he 0 k hk0
      have hGint0 : Integrable (G m t) (πN n) := density_integrable hGdens
      have hsub_int : Integrable (fun v => ‖v 0‖ ^ (2 * k) * (G m t v - F t v)) (πN n) :=
        (hGint.sub hFint).congr (ae_of_all (πN n) fun v => (mul_sub _ _ _).symm)
      have habs_int : Integrable (fun v => ‖v 0‖ ^ (2 * k) * |G m t v - F t v|) (πN n) := by
        refine hsub_int.norm.congr (ae_of_all (πN n) fun v => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v 0)) _)]
      have hL1_int : Integrable (fun v => |G m t v - F t v|) (πN n) :=
        integrable_abs_sub hGint0 hFint0
      have hrhs_int : Integrable (fun v => (3 * Count n) ^ k * |G m t v - F t v|) (πN n) :=
        hL1_int.const_mul _
      have heq : moment (πN n) (G m t) k - moment (πN n) (F t) k =
          ∫ v, ‖v 0‖ ^ (2 * k) * (G m t v - F t v) ∂πN n := by
        unfold moment
        rw [← integral_sub hGint hFint]
        congr 1
        ext v
        ring
      calc |moment (πN n) (G m t) k - moment (πN n) (F t) k|
          = |∫ v, ‖v 0‖ ^ (2 * k) * (G m t v - F t v) ∂πN n| := by rw [heq]
        _ ≤ ∫ v, |‖v 0‖ ^ (2 * k) * (G m t v - F t v)| ∂πN n := by
            have hnorm := norm_integral_le_integral_norm
              (μ := πN n) (fun v => ‖v 0‖ ^ (2 * k) * (G m t v - F t v))
            simpa only [Real.norm_eq_abs] using hnorm
        _ = ∫ v, ‖v 0‖ ^ (2 * k) * |G m t v - F t v| ∂πN n := by
            congr 1
            ext v
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v 0)) _)]
        _ ≤ ∫ v, (3 * Count n) ^ k * |G m t v - F t v| ∂πN n := by
            refine integral_mono_ae habs_int hrhs_int ?_
            filter_upwards [he] with v hv
            exact mul_le_mul_of_nonneg_right (shell_coord_rpow_le hk0 hv) (abs_nonneg _)
        _ = (3 * Count n) ^ k * ∫ v, |G m t v - F t v| ∂πN n :=
            integral_const_mul _ _
    have hmul : Tendsto (fun m => (3 * Count n) ^ k * ∫ v, |G m t v - F t v| ∂πN n)
        atTop (𝓝 0) := by
      have h := (hL1 t ht).const_mul ((3 * Count n) ^ k)
      rwa [mul_zero] at h
    have htend : Tendsto (fun m => moment (πN n) (G m t) k)
        atTop (𝓝 (moment (πN n) (F t) k)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hmul
      rw [Real.norm_eq_abs]
      exact hdiff m
    have hev : ∀ᶠ m : ℕ in atTop, moment (πN n) (G m t) k ≤ C * moment (πN n) (F 0) k := by
      filter_upwards [htr] with m hm
      have hle := hm n (G m) (hG m).1 t ht
      rwa [(hG m).2] at hle
    exact le_of_tendsto htend hev

theorem cut_symm_limit {γ : ℝ} {b : Kernel}
    (hcut : Cutoff b → CutSymmetry γ b)
    (htr : ∀ᶠ m : ℕ in atTop, CutSymmetry γ (truncate b m))
    {n : ℕ} {F : ℝ → Gas n → ℝ} (hF : GasSolution γ b F) :
    ∀ t, 0 ≤ t → Symmetric (πN n) (F t) := by
  intro t ht
  rcases hF with ⟨hcb, hsol⟩ | ⟨hFdens, _, G, hG, hL1⟩
  · exact hcut hcb n F hsol t ht
  · intro e
    have hFint : Integrable (F t) (πN n) := density_integrable (hFdens t ht)
    have hFcomp : Integrable (fun v => F t (v ∘ e)) (πN n) :=
      integrable_comp_permute e hFint
    have hFdiff : Integrable (fun v => |F t (v ∘ e) - F t v|) (πN n) :=
      integrable_abs_sub hFcomp hFint
    have hev : ∀ᶠ m : ℕ in atTop,
        ∫ v, |F t (v ∘ e) - F t v| ∂πN n ≤ 2 * ∫ v, |G m t v - F t v| ∂πN n := by
      filter_upwards [htr] with m hm
      have hsym : ∀ᵐ v ∂πN n, G m t (v ∘ e) = G m t v := hm n (G m) (hG m).1 t ht e
      have hGint : Integrable (G m t) (πN n) := density_integrable ((hG m).1.1.1 t ht)
      have herr_int : Integrable (fun v => |G m t v - F t v|) (πN n) :=
        integrable_abs_sub hGint hFint
      have herr_comp : Integrable (fun v => |G m t (v ∘ e) - F t (v ∘ e)|) (πN n) :=
        integrable_comp_permute e herr_int
      have htri : ∀ᵐ v ∂πN n,
          |F t (v ∘ e) - F t v| ≤ |G m t (v ∘ e) - F t (v ∘ e)| + |G m t v - F t v| := by
        filter_upwards [hsym] with v hv
        have h1 : |F t (v ∘ e) - G m t v| = |G m t (v ∘ e) - F t (v ∘ e)| := by
          rw [hv, abs_sub_comm]
        calc |F t (v ∘ e) - F t v|
            ≤ |F t (v ∘ e) - G m t v| + |G m t v - F t v| := abs_sub_le _ _ _
          _ = |G m t (v ∘ e) - F t (v ∘ e)| + |G m t v - F t v| := by rw [h1]
      calc ∫ v, |F t (v ∘ e) - F t v| ∂πN n
          ≤ ∫ v, (|G m t (v ∘ e) - F t (v ∘ e)| + |G m t v - F t v|) ∂πN n :=
            integral_mono_ae hFdiff (herr_comp.add herr_int) htri
        _ = (∫ v, |G m t (v ∘ e) - F t (v ∘ e)| ∂πN n) +
              (∫ v, |G m t v - F t v| ∂πN n) :=
            integral_add herr_comp herr_int
        _ = (∫ v, |G m t v - F t v| ∂πN n) + (∫ v, |G m t v - F t v| ∂πN n) := by
            rw [integral_comp_permute e herr_int.aestronglyMeasurable]
        _ = 2 * ∫ v, |G m t v - F t v| ∂πN n := by ring
    have h2 : Tendsto (fun m => 2 * ∫ v, |G m t v - F t v| ∂πN n) atTop (𝓝 0) := by
      have h := (hL1 t ht).const_mul (2 : ℝ)
      rwa [mul_zero] at h
    have hle : ∫ v, |F t (v ∘ e) - F t v| ∂πN n ≤ 0 := ge_of_tendsto h2 hev
    have hge : 0 ≤ ∫ v, |F t (v ∘ e) - F t v| ∂πN n :=
      integral_nonneg fun _ => abs_nonneg _
    have hzero : ∫ v, |F t (v ∘ e) - F t v| ∂πN n = 0 := le_antisymm hle hge
    have hae : (fun v => |F t (v ∘ e) - F t v|) =ᵐ[πN n] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all (πN n) fun _ => abs_nonneg _) hFdiff).mp hzero
    filter_upwards [hae] with v hv
    have hv' : |F t (v ∘ e) - F t v| = 0 := hv
    exact sub_eq_zero.mp (abs_eq_zero.mp hv')

end KacRelaxation
