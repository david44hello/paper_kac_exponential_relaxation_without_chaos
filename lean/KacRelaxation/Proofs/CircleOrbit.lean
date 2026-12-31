-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma idx_zero_cases (i : Idx 0) : i = 0 ∨ i = 1 := by
  have hi : ∀ j : Idx 0, j = 0 ∨ j = 1 := by decide
  exact hi i

private lemma walk_zero_ext {x y : Walk 0}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  funext i
  rcases idx_zero_cases i with rfl | rfl
  · exact h₀
  · exact h₁

private lemma turn_zero_coord (x : Walk 0) (θ : ℝ) :
    turn 0 1 x θ 0 = cos θ * x 0 - sin θ * x 1 := by
  have hne : (0 : Idx 0) ≠ 1 := by decide
  simp [turn, hne]

private lemma turn_one_coord (x : Walk 0) (θ : ℝ) :
    turn 0 1 x θ 1 = sin θ * x 0 + cos θ * x 1 := by
  simp [turn]

private lemma turn_zero_measurable (x : Walk 0) :
    Measurable (turn 0 1 x) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  rcases idx_zero_cases i with rfl | rfl
  · simp only [turn_zero_coord]
    exact (Real.continuous_cos.mul continuous_const).sub
      (Real.continuous_sin.mul continuous_const)
  · simp only [turn_one_coord]
    exact (Real.continuous_sin.mul continuous_const).add
      (Real.continuous_cos.mul continuous_const)

private lemma turn_zero_comp (x : Walk 0) (φ θ : ℝ) :
    turn 0 1 (turn 0 1 x φ) θ = turn 0 1 x (φ + θ) := by
  apply walk_zero_ext
  · simp only [turn_zero_coord, turn_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [turn_zero_coord, turn_one_coord, Real.cos_add, Real.sin_add]
    ring

private lemma turn_zero_period (x : Walk 0) (θ : ℝ) :
    turn 0 1 x (2 * π + θ) = turn 0 1 x θ := by
  rw [add_comm (2 * π) θ]
  simp only [turn, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma energy_zero_coords (x : Walk 0) (hx : energy x = 2) :
    x 0 ^ 2 + x 1 ^ 2 = 2 := by
  change (∑ i : Fin 2, ‖x i‖ ^ 2) = 2 at hx
  simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hx

private lemma orbit_parameter_nonneg (x y : Walk 0)
    (hx : energy x = 2) (hy : energy y = 2)
    (hxy : x 1 * y 0 ≤ x 0 * y 1) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ 2 * π ∧ turn 0 1 x φ = y := by
  have hx' := energy_zero_coords x hx
  have hy' := energy_zero_coords y hy
  let c : ℝ := (x 0 * y 0 + x 1 * y 1) / 2
  let s : ℝ := (x 0 * y 1 - x 1 * y 0) / 2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    calc
      _ = (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) / 4 := by
        dsimp [c, s]
        ring
      _ = 1 := by
        rw [hx', hy']
        norm_num
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxy) (by norm_num)
  have hc₁ : -1 ≤ c := by
    nlinarith only [hcs, sq_nonneg s, sq_nonneg (c + 1)]
  have hc₂ : c ≤ 1 := by
    nlinarith only [hcs, sq_nonneg s, sq_nonneg (c - 1)]
  have hcos : cos (arccos c) = c := Real.cos_arccos hc₁ hc₂
  have hsin : sin (arccos c) = s := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith only [hcs],
      Real.sqrt_sq hs]
  refine ⟨arccos c, Real.arccos_nonneg c, ?_, ?_⟩
  · linarith [Real.arccos_le_pi c, Real.pi_pos]
  · apply walk_zero_ext
    · rw [turn_zero_coord, hcos, hsin]
      calc
        _ = (x 0 ^ 2 + x 1 ^ 2) * y 0 / 2 := by
          dsimp [c, s]
          ring
        _ = y 0 := by rw [hx']; ring
    · rw [turn_one_coord, hcos, hsin]
      calc
        _ = (x 0 ^ 2 + x 1 ^ 2) * y 1 / 2 := by
          dsimp [c, s]
          ring
        _ = y 1 := by rw [hx']; ring

private lemma volume_inter_Ico_translate (S : Set ℝ) (hS : MeasurableSet S)
    (c a b : ℝ) :
    volume ((fun t : ℝ => c + t) ⁻¹' S ∩ Ico a b) =
      volume (S ∩ Ico (c + a) (c + b)) := by
  have hp : MeasurePreserving (fun t : ℝ => c + t) volume volume :=
    measurePreserving_add_left volume c
  have he :
      (fun t : ℝ => c + t) ⁻¹' (S ∩ Ico (c + a) (c + b)) =
        (fun t : ℝ => c + t) ⁻¹' S ∩ Ico a b := by
    ext t
    simp [Set.mem_Ico]
  rw [← he, ← Measure.map_apply hp.measurable (hS.inter measurableSet_Ico),
    hp.map_eq]

private lemma volume_inter_Ico_split (S : Set ℝ) (hS : MeasurableSet S)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume (S ∩ Ico a c) =
      volume (S ∩ Ico a b) + volume (S ∩ Ico b c) := by
  have hu : S ∩ Ico a c = (S ∩ Ico a b) ∪ (S ∩ Ico b c) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨ht, hat, htc⟩
      rcases lt_or_ge t b with htb | hbt
      · exact Or.inl ⟨ht, hat, htb⟩
      · exact Or.inr ⟨ht, hbt, htc⟩
    · rintro (⟨ht, hat, htb⟩ | ⟨ht, hbt, htc⟩)
      · exact ⟨ht, hat, htb.trans_le hbc⟩
      · exact ⟨ht, hab.trans hbt, htc⟩
  have hd : Disjoint (S ∩ Ico a b) (S ∩ Ico b c) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ht'.2.1) ht.2.2
  rw [hu, measure_union hd (hS.inter measurableSet_Ico)]

private lemma volume_periodic_shift (S : Set ℝ) (hS : MeasurableSet S)
    (T φ : ℝ) (h₀ : 0 ≤ φ) (hT : φ ≤ T)
    (hper : (fun t : ℝ => T + t) ⁻¹' S = S) :
    volume (S ∩ Ico 0 T) =
      volume ((fun t : ℝ => φ + t) ⁻¹' S ∩ Ico 0 T) := by
  have hwrap := volume_inter_Ico_translate S hS T 0 φ
  rw [hper, add_zero, add_comm T φ] at hwrap
  have hle : T ≤ φ + T := by linarith
  rw [volume_inter_Ico_translate S hS φ 0 T, add_zero,
    volume_inter_Ico_split S hS h₀ hT,
    volume_inter_Ico_split S hS hT hle, ← hwrap]
  exact add_comm _ _

private lemma angleLaw_turn_shift (x : Walk 0) (φ : ℝ)
    (h₀ : 0 ≤ φ) (hφ : φ ≤ 2 * π) :
    angleLaw.map (turn 0 1 x) =
      angleLaw.map (turn 0 1 (turn 0 1 x φ)) := by
  ext A hA
  rw [Measure.map_apply (turn_zero_measurable x) hA,
    Measure.map_apply (turn_zero_measurable (turn 0 1 x φ)) hA]
  let S : Set ℝ := turn 0 1 x ⁻¹' A
  have hS : MeasurableSet S := (turn_zero_measurable x) hA
  have hper : (fun t : ℝ => 2 * π + t) ⁻¹' S = S := by
    ext t
    simp only [S, Set.mem_preimage, turn_zero_period]
  have hshift :
      turn 0 1 (turn 0 1 x φ) ⁻¹' A =
        (fun t : ℝ => φ + t) ⁻¹' S := by
    ext t
    simp only [S, Set.mem_preimage, turn_zero_comp]
  have hSh : MeasurableSet ((fun t : ℝ => φ + t) ⁻¹' S) := by
    rw [← hshift]
    exact (turn_zero_measurable (turn 0 1 x φ)) hA
  rw [hshift]
  change angleLaw S = angleLaw ((fun t : ℝ => φ + t) ⁻¹' S)
  unfold angleLaw
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hS, Measure.restrict_apply hSh,
    volume_periodic_shift S hS (2 * π) φ h₀ hφ hper]

theorem walk_orbit_same (x y : Walk 0) (hx : energy x = 2) (hy : energy y = 2) :
    angleLaw.map (turn 0 1 x) = angleLaw.map (turn 0 1 y) := by
  rcases le_total (x 1 * y 0) (x 0 * y 1) with hxy | hyx
  · obtain ⟨φ, h₀, hφ, he⟩ := orbit_parameter_nonneg x y hx hy hxy
    rw [← he]
    exact angleLaw_turn_shift x φ h₀ hφ
  · have h' : y 1 * x 0 ≤ y 0 * x 1 := by
      rw [mul_comm (y 1) (x 0), mul_comm (y 0) (x 1)]
      exact hyx
    obtain ⟨φ, h₀, hφ, he⟩ := orbit_parameter_nonneg y x hy hx h'
    rw [← he]
    exact (angleLaw_turn_shift y φ h₀ hφ).symm

end KacRelaxation
