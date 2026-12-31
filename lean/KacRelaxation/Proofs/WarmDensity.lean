-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Factors
public import KacRelaxation.Proofs.SlowOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {e : Edge n} {i j : Idx n} {L M : ℝ} {p : Family n}

theorem Ends.ne (h : Ends e i j) : i ≠ j := by
  have hn := (Finset.mem_Ioi.mp e.2.property).ne
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn
  · exact hn.symm

theorem Ends.radius (h : Ends e i j) (x : Walk n) : radiusSq e x = x i ^ 2 + x j ^ 2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact add_comm _ _

def warmCut (R : ℝ) (g : ℝ → ℝ) (t : ℝ) := if 1/4 ≤ R - t^2 then g t else 0

theorem warm_box {g : ℝ → ℝ} (hg : Boxed g M) (R : ℝ) : Boxed (warmCut R g) M := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const (by fun_prop)) hg.meas
    measurable_const, fun t => ?_⟩
  unfold warmCut
  split
  · exact hg.bound _
  · exact ⟨le_rfl, (hg.bound t).1.trans (hg.bound t).2⟩

theorem partner_density (ha : Arcsine) (he : Ends e i j) (v : Walk n)
    (hv : 0 < radiusSq e v) {g : ℝ → ℝ} (hg : Boxed g M)
    (hi : Integrable g volume) (hu : (∫ t, g t) ≤ 1) :
    (∫ θ, warmCut (radiusSq e v) g (turn e.1 e.2.val v θ i) ∂angleLaw) ≤ 1 := by
  let R := radiusSq e v
  have hb := warm_box hg R
  rw [ha n e i j he v hv (warmCut R g) hb.meas
    ⟨M, fun t => (abs_of_nonneg (hb.bound t).1).trans_le (hb.bound t).2⟩]
  let u := fun t => warmCut R g t / (π * √(R - t^2))
  have hp (t) : 0 ≤ u t := div_nonneg (hb.bound t).1 (by positivity)
  have hle (t) : u t ≤ g t := by
    unfold u warmCut
    split
    next ht =>
      have hs : 1/2 ≤ √(R - t^2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have hprod := mul_le_mul Real.pi_gt_three.le hs (by norm_num) Real.pi_pos.le
      exact div_le_self (hg.bound t).1 (by linarith)
    next =>
      rw [zero_div]
      exact (hg.bound t).1
  have hint : Integrable u volume := by
    refine hi.mono' (hb.meas.div (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hp t)]
    exact hle t
  exact (integral_mono hint.restrict hi.restrict hle).trans
    ((setIntegral_le_integral hi (ae_of_all _ fun x => (hg.bound x).1)).trans hu)

theorem partner_pattern (he : Ends e i j) (L : ℝ) (v : Walk n) (θ : ℝ)
    (hi : i ∈ fast L (turn e.1 e.2.val v θ)) (hj : j ∉ fast L (turn e.1 e.2.val v θ)) :
    fast L (turn e.1 e.2.val v θ) = insert i (away e L v) := by
  rw [← away_turn e L v θ]
  ext k
  by_cases hki : k = i
  · simp [hki, hi]
  by_cases hkj : k = j
  · simp [hkj, he.ne.symm, away, hj]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [away, hki, hkj]

theorem partner_value (hp : ∀ A, Factor A (p A)) (he : Ends e i j) (L : ℝ) (v : Walk n)
    (θ : ℝ) :
    let A := insert i (away e L v)
    let y := turn e.1 e.2.val v θ
    p A i y = p A i (Function.update v i (y i)) := by
  intro A y
  apply (hp A).localize
  intro k hk
  rcases Finset.mem_insert.mp hk with h|h
  · subst k
    rw [Function.update_self]
  simp only [away, Finset.mem_erase] at h
  have hki : k ≠ i := by
    rcases he with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact h.2.1
    · exact h.1
  simp only [y, turn, Function.update_of_ne hki, Function.update_of_ne h.1,
    Function.update_of_ne h.2.1]

end KacRelaxation.Sphere
