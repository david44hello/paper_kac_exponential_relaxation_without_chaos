-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

theorem entropy_identity (p : Temp) (n : ℕ) (hZ : 0 < p.Z n)
    (hw : ∀ x : ℝ, 0 < p.d ∧ p.d ≤ p.w x ∧ p.w x ≤ 2 ∧
      0 ≤ p.posterior x ∧ p.posterior x ≤ 1)
    (hf : Density (σ n) (p.F n)) (hs : Symmetric (σ n) (p.F n)) :
    h (σ n) (p.F n) =
      (∫ v, log (p.w (v 0)) * p.F n v ∂σ n) - log (p.Z n) / Count n := by
  have hpos (x : ℝ) : 0 < p.w x :=
    lt_of_lt_of_le (hw x).1 (hw x).2.1
  have hlog (v : Walk n) :
      log (p.F n v) = (∑ i, log (p.w (v i))) - log (p.Z n) := by
    have hraw : 0 < p.raw v := by
      unfold raw
      exact Finset.prod_pos fun i _ => hpos (v i)
    have hprod : log (p.raw v) = ∑ i, log (p.w (v i)) := by
      unfold raw
      apply Real.log_prod
      intro i _
      exact (hpos (v i)).ne'
    rw [F, Real.log_div hraw.ne' hZ.ne', hprod]
  let C : ℝ := max (-log p.d) (log 2)
  have hbound (x : ℝ) : |log (p.w x)| ≤ C := by
    have hlo := Real.log_le_log (hw x).1 (hw x).2.1
    have hhi := Real.log_le_log (hpos x) (hw x).2.2.1
    have h₁ : -log p.d ≤ C := le_max_left _ _
    have h₂ : log 2 ≤ C := le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [h₁, hlo], hhi.trans h₂⟩
  have hF : Integrable (p.F n) (σ n) := density_integrable hf
  let g : Idx n → Walk n → ℝ :=
    fun i v => log (p.w (v i)) * p.F n v
  have hg (i : Idx n) : Integrable (g i) (σ n) := by
    apply (hF.norm.const_mul C).mono'
    · have hm : Measurable (fun v : Walk n => log (p.w (v i))) := by
        unfold w
        fun_prop
      exact (hm.mul hf.meas).aestronglyMeasurable
    · filter_upwards with v
      change ‖log (p.w (v i)) * p.F n v‖ ≤ C * ‖p.F n v‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbound (v i)) (norm_nonneg _)
  have hcoord (i : Idx n) :
      (∫ v, g i v ∂σ n) = ∫ v, g 0 v ∂σ n := by
    let e : Equiv.Perm (Idx n) := Equiv.swap (0 : Idx n) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    have hp := walk_permute e
    have hm : AEStronglyMeasurable (g 0)
        ((σ n).map (fun v : Walk n => v ∘ e)) := by
      rw [hp.map_eq]
      exact (hg 0).aestronglyMeasurable
    have hmap := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [hs e] with v hv
    change log (p.w (v i)) * p.F n v =
      log (p.w (v (e 0))) * p.F n (v ∘ e)
    rw [he, hv]
  have hsum : Integrable (fun v => ∑ i, g i v) (σ n) := by
    apply integrable_finsetSum
    intro i _
    exact hg i
  have hsum_eq :
      (∫ v, (∑ i, g i v) ∂σ n) =
        Count n * (∫ v, g 0 v ∂σ n) := by
    calc
      _ = ∑ i : Idx n, ∫ v, g i v ∂σ n := by
        apply integral_finsetSum
        intro i _
        exact hg i
      _ = ∑ _i : Idx n, ∫ v, g 0 v ∂σ n := by
        exact Finset.sum_congr rfl fun i _ => hcoord i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Idx, Fintype.card_fin,
          nsmul_eq_mul, Count]
  have hH : H (σ n) (p.F n) =
      Count n * (∫ v, g 0 v ∂σ n) - log (p.Z n) := by
    calc
      H (σ n) (p.F n) =
          ∫ v, (∑ i, g i v) - log (p.Z n) * p.F n v ∂σ n := by
        unfold H
        apply integral_congr_ae
        filter_upwards with v
        change p.F n v * log (p.F n v) =
          (∑ i, log (p.w (v i)) * p.F n v) - log (p.Z n) * p.F n v
        rw [hlog v, mul_comm (p.F n v), sub_mul, Finset.sum_mul]
      _ = _ := by
        rw [integral_sub hsum (hF.const_mul (log (p.Z n))), hsum_eq,
          integral_const_mul, hf.mass, mul_one]
  have hc : Count n ≠ 0 := by
    unfold Count
    positivity
  change H (σ n) (p.F n) / Count n =
    (∫ v, g 0 v ∂σ n) - log (p.Z n) / Count n
  rw [hH, sub_div, mul_div_cancel_left₀ _ hc]

end Temp

end KacRelaxation
