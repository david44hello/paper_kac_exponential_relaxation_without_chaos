-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.UniformWalk
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem coord_pair_integral {n : ℕ} (F : Walk n → ℝ)
    (hf : Density (σ n) F) (hs : Symmetric (σ n) F) (hf' : ∀ v, 0 ≤ F v)
    (q : ℝ → ℝ) (hq : Continuous q) (hb : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    let R := fun v : Walk n => F v * (q (v 0) + q (v 1))
    Measurable R ∧ (∀ v, 0 ≤ R v) ∧ Integrable R (σ n) ∧
    (∫ v, R v ∂σ n) = 2 * ∫ v, q (v 0) * F v ∂σ n := by
  intro R
  let g := fun (i : Idx n) (v : Walk n) => q (v i) * F v
  have hm (i : Idx n) : Measurable (g i) := by
    have hi : Measurable (fun v : Walk n => v i) := measurable_pi_apply i
    exact (hq.measurable.comp hi).mul hf.meas
  have hnonneg (i : Idx n) (v : Walk n) : 0 ≤ g i v :=
    mul_nonneg (hb (v i)).1 (hf' v)
  have hint (i : Idx n) : Integrable (g i) (σ n) := by
    refine (density_integrable hf).mono' (hm i).aestronglyMeasurable ?_
    filter_upwards with v
    change ‖g i v‖ ≤ F v
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg i v)]
    exact mul_le_of_le_one_left (hf' v) (hb (v i)).2
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 1
  have he : e 0 = 1 := Equiv.swap_apply_left _ _
  have hp := walk_permute e
  have hswap : (∫ v, g 0 v ∂σ n) = ∫ v, g 1 v ∂σ n := by
    calc
      _ = ∫ v, g 0 v ∂(σ n).map (fun v : Walk n => v ∘ e) := by
        rw [hp.map_eq]
      _ = ∫ v, g 0 (v ∘ e) ∂σ n :=
        integral_map hp.measurable.aemeasurable (hm 0).aestronglyMeasurable
      _ = ∫ v, g 1 v ∂σ n := by
        apply integral_congr_ae
        filter_upwards [hs e] with v hv
        change q (v (e 0)) * F (v ∘ e) = q (v 1) * F v
        rw [he, hv]
  have hR : R = fun v => g 0 v + g 1 v := by
    funext v
    change F v * (q (v 0) + q (v 1)) = q (v 0) * F v + q (v 1) * F v
    rw [mul_comm (F v), add_mul]
  rw [hR]
  refine ⟨(hm 0).add (hm 1), ?_, (hint 0).add (hint 1), ?_⟩
  · intro v
    exact add_nonneg (hnonneg 0 v) (hnonneg 1 v)
  · change (∫ v, g 0 v + g 1 v ∂σ n) = 2 * ∫ v, g 0 v ∂σ n
    rw [integral_add (hint 0) (hint 1), ← hswap, two_mul]

end KacRelaxation
