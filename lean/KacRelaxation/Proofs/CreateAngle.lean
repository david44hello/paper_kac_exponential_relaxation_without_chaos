-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SubsetSum
public import KacRelaxation.Proofs.MirrorMean
public import KacRelaxation.Proofs.GramEnergy

@[expose] public section
noncomputable section
open Real Set MeasureTheory InnerProductGeometry

namespace KacRelaxation.Create

/-- Mean change of a function of the energies when the transverse part takes both signs. -/
def balanced (ψ : ℝ → ℝ) (e x y δ z : ℝ) :=
  ((ψ (e+(x-δ*(x-y)+z)) + ψ (e+(x-δ*(x-y)-z)))/2 - ψ (e+x)) +
  ((ψ (e+(y+δ*(x-y)-z)) + ψ (e+(y+δ*(x-y)+z)))/2 - ψ (e+y))

lemma balanced_neg (ψ : ℝ → ℝ) (e x y δ z : ℝ) :
    balanced ψ e x y δ (-z) = balanced ψ e x y δ z := by
  unfold balanced
  rw [sub_neg_eq_add,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg]
  ring

/-- Energies after the collision and after the mirrored collision with the same angle. -/
lemma pair_average {v w u : V} (h : v-w ≠ 0) (hu : ‖u‖ = 1) :
    let δ := fraction (angle (v-w) u)
    let x := ‖v‖^2
    let y := ‖w‖^2
    ∃ z : ℝ, z^2 ≤ 4*δ*(1-δ)*x*y ∧ |z| ≤ x-δ*(x-y) ∧ |z| ≤ y+δ*(x-y) ∧
      ∀ ψ e, (pairChange ψ e v w u + pairChange ψ e v w (mirror (v-w) u))/2 =
        balanced ψ e x y δ z := by
  intro δ x y
  let a := cos (angle (v-w) u)
  let m := ‖v-w‖ * inner ℝ (v+w) u
  let ζ := (m-(x-y)*a)/2
  let T := mirror (v-w) u
  have hT : ‖T‖ = 1 := by rw [mirror_norm h,hu]
  have p₁ : ‖post v w u‖^2 = (x+y+m)/2 := post_sq v w u hu
  have p₂ : ‖post v w (-u)‖^2 = (x+y-m)/2 := by
    have := post_energy v w u hu
    change _ = x+y at this
    linarith
  have hm : ‖v-w‖ * inner ℝ (v+w) T = 2*(x-y)*a - m := mirror_dot h hu
  have p₃ : ‖post v w T‖^2 = (x+y+(2*(x-y)*a-m))/2 := by rw [post_sq v w T hT,hm]
  have p₄ : ‖post v w (-T)‖^2 = (x+y-(2*(x-y)*a-m))/2 := by
    have := post_energy v w T hT
    change _ = x+y at this
    linarith
  have hz : ζ^2 ≤ (1-a^2)*x*y := by
    have hg := transverse_variance v w u hu
    have hr := norm_pos_iff.mpr h
    have he : inner ℝ (v-w) u = ‖v-w‖ * a := by
      unfold a
      rw [cos_angle,hu,mul_one]
      field_simp
    have hd : inner ℝ (v+w) (v-w) = x-y := by
      rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm w v,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      ring
    rw [hd,he] at hg
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖v-w‖ ^ 2 by positivity)
    unfold ζ m
    linarith only [hg]
  have n₁ := sq_nonneg ‖post v w u‖
  have n₂ := sq_nonneg ‖post v w (-u)‖
  have n₃ := sq_nonneg ‖post v w T‖
  have n₄ := sq_nonneg ‖post v w (-T)‖
  rcases le_total 0 a with ha | ha
  · have hδ : δ = (1-a)/2 := by change (1-|a|)/2 = _; rw [abs_of_nonneg ha]
    have hA : x-δ*(x-y) = (x+y+(x-y)*a)/2 := by rw [hδ]; ring
    have hB : y+δ*(x-y) = (x+y-(x-y)*a)/2 := by rw [hδ]; ring
    refine ⟨ζ,hz.trans_eq (by rw [hδ]; ring),?_,?_,fun ψ e => ?_⟩
    · rw [abs_le,hA]; unfold ζ; constructor <;> linarith
    · rw [abs_le,hB]; unfold ζ; constructor <;> linarith
    · unfold balanced pairChange
      rw [p₁,p₂,p₃,p₄,hA,hB,show (x+y+(x-y)*a)/2+ζ = (x+y+m)/2 by unfold ζ; ring,
        show (x+y+(x-y)*a)/2-ζ = (x+y+(2*(x-y)*a-m))/2 by unfold ζ; ring,
        show (x+y-(x-y)*a)/2-ζ = (x+y-m)/2 by unfold ζ; ring,
        show (x+y-(x-y)*a)/2+ζ = (x+y-(2*(x-y)*a-m))/2 by unfold ζ; ring]
      ring
  · have hδ : δ = (1+a)/2 := by change (1-|a|)/2 = _; rw [abs_of_nonpos ha]; ring
    have hA : x-δ*(x-y) = (x+y-(x-y)*a)/2 := by rw [hδ]; ring
    have hB : y+δ*(x-y) = (x+y+(x-y)*a)/2 := by rw [hδ]; ring
    refine ⟨ζ,hz.trans_eq (by rw [hδ]; ring),?_,?_,fun ψ e => ?_⟩
    · rw [abs_le,hA]; unfold ζ; constructor <;> linarith
    · rw [abs_le,hB]; unfold ζ; constructor <;> linarith
    · unfold balanced pairChange
      rw [p₁,p₂,p₃,p₄,hA,hB,show (x+y+(x-y)*a)/2+ζ = (x+y+m)/2 by unfold ζ; ring,
        show (x+y+(x-y)*a)/2-ζ = (x+y+(2*(x-y)*a-m))/2 by unfold ζ; ring,
        show (x+y-(x-y)*a)/2-ζ = (x+y-m)/2 by unfold ζ; ring,
        show (x+y-(x-y)*a)/2+ζ = (x+y-(2*(x-y)*a-m))/2 by unfold ζ; ring]
      ring

end KacRelaxation.Create
