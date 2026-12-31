-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleAverage

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Sphere

theorem radius_bounded {n : ℕ} (e : Edge n) :
    (Measurable (radiusWeight e) ∧ ∀ᵐ x ∂σ n, |radiusWeight e x| ≤ 5 + Count n) ∧
    (Measurable (radiusDrift e) ∧ ∀ᵐ x ∂σ n, |radiusDrift e x| ≤ 4 + 2 * Count n) ∧
    (Measurable (radiusSq e) ∧ ∀ᵐ x ∂σ n, |radiusSq e x| ≤ Count n) := by
  have hsq : Measurable (radiusSq e) := by
    unfold radiusSq
    fun_prop
  have hnonneg (x : Walk n) : 0 ≤ radiusSq e x := by
    unfold radiusSq
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hne : e.1 ≠ e.2.val :=
    ne_of_lt (Finset.mem_Ioi.mp e.2.property)
  have hle : ∀ᵐ x ∂σ n, radiusSq e x ≤ Count n := by
    filter_upwards [walk_shell n] with x hx
    calc
      radiusSq e x =
          ∑ i ∈ ({e.1, e.2.val} : Finset (Idx n)), ‖x i‖ ^ 2 := by
        simp [radiusSq, hne, Real.norm_eq_abs, sq_abs]
      _ ≤ energy x := by
        unfold energy
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg ‖x i‖)
      _ = Count n := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hsq, ?_⟩
  · unfold radiusWeight
    fun_prop
  · filter_upwards [hle] with x hx
    change |5 + radiusSq e x| ≤ 5 + Count n
    rw [abs_le]
    constructor <;> linarith [hnonneg x]
  · unfold radiusDrift
    fun_prop
  · filter_upwards [hle] with x hx
    change |4 - 2 * radiusSq e x| ≤ 4 + 2 * Count n
    rw [abs_le]
    constructor <;> linarith [hnonneg x]
  · filter_upwards [hle] with x hx
    rw [abs_of_nonneg (hnonneg x)]
    exact hx

theorem weight_integrable {n : ℕ} {g w : Walk n → ℝ} {B : ℝ}
    (hi : Integrable g (σ n)) (hm : Measurable w)
    (hb : ∀ᵐ x ∂σ n, |w x| ≤ B) :
    Integrable (fun x => w x * g x) (σ n) := by
  refine (hi.norm.const_mul B).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  change ‖w x * g x‖ ≤ B * ‖g x‖
  rw [norm_mul, Real.norm_eq_abs (w x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end Sphere

end KacRelaxation
