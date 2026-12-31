-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WarmSum
public import KacRelaxation.Proofs.SlowSum
public import KacRelaxation.Proofs.BadStates

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L K : ℝ} {f : Field n}

/-- The remaining estimate to be proved separately on each choice of observed coordinates. -/
def ProjectionBound (L : ℝ) (f : Field n) (A : Finset (Idx n)) : Prop :=
  ∃ p, Factor A p ∧
    H (σ n) (piece L A f) - 3 * (∫ v, load A v * piece L A f v ∂σ n) ≤
      (∫ v, total A p v * piece L A f v ∂σ n) + (6 * L / Count n) * ∑ e, slow L A f e

theorem boxed_linear (ha : Arcsine) (hm : MaskEstimate)
    (hf : Boxed f (exp (K * Count n))) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hk : 0 ≤ K) (hL : 8 ≤ L) (hp : ∀ A, ProjectionBound L f A) :
    ENNReal.ofReal (h (σ n) f) ≤ ENNReal.ofReal (7*L) * walkD f +
      ENNReal.ofReal (31 * (1+K) * tailEnergy (σ n) f (L/2)) := by
  have hL' : 0 < L := by linarith
  have hn : 0 < Count n := by unfold Count; positivity
  have ht := tail_nonneg hf L
  by_cases hfin : walkD f = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)), top_add]
    exact le_top
  unfold ProjectionBound at hp
  choose p hfac hbound using hp
  have hfast := fast_sum ha hfac hf hd hs (exp_pos _) hL hfin
  have hslow := slow_sum hm hf hd hs (exp_pos _) hL hfin
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun A _ => hbound A)
  rw [Finset.sum_add_distrib] at hsum
  have hh := (bad_sum hf hs hk hL).trans
    (add_le_add_left (hsum.trans (add_le_add hfast hslow)) _)
  have hfinal : h (σ n) f ≤ 7 * L * (walkD f).toReal +
      31 * (1 + K) * tailEnergy (σ n) f (L/2) := by
    rw [h, div_le_iff₀ hn]
    refine hh.trans ?_
    unfold cost
    have he : L * (4 / L) = 4 := by field_simp
    have hm' := congrArg (fun x => x * Count n * tailEnergy (σ n) f (L/2)) he
    linarith only [hm', mul_nonneg hk (mul_nonneg hn.le ht)]
  refine (ENNReal.ofReal_le_ofReal hfinal).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

theorem clip_linear (ha : Arcsine) (hm : MaskEstimate)
    (hp : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Field n) (K L : ℝ), 0 ≤ K → 8 ≤ L →
      Boxed f (exp (K * Count n)) → Density (σ n) f → ∀ A, ProjectionBound L f A) :
    WalkLinear := by
  refine ⟨31, by norm_num, ?_⟩
  intro n hn f K L hk hL hd hs hc
  let B := exp (K * Count n)
  let g := fun x => min B (max 0 (f x))
  have hbox : Boxed g B := by
    refine ⟨measurable_const.min (measurable_const.max hd.meas), fun x => ?_⟩
    exact ⟨le_min (exp_pos _).le (le_max_left ..), min_le_left ..⟩
  have he : g =ᵐ[σ n] f := by
    filter_upwards [hd.nonneg, hc] with x hx hx'
    exact (min_eq_right (max_le (exp_pos _).le hx')).trans (max_eq_right hx)
  have hd' : Density (σ n) g :=
    ⟨hbox.meas, (hbox.part _).nonneg, (integral_congr_ae he).trans hd.mass⟩
  have hs' : Symmetric (σ n) g := by
    intro p
    filter_upwards [hs p] with x hx
    simp only [g, hx]
  have hh : h (σ n) g = h (σ n) f := by
    unfold h H
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have ht : tailEnergy (σ n) g (L/2) = tailEnergy (σ n) f (L/2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [hx]
  have hw : walkD g = walkD f := by
    let _ := walk_probability n
    let _ := angleLaw_probability
    have hp' := pair_ae (P := fun x => g x = f x)
      (measurableSet_eq_fun hbox.meas hd.meas) he
    unfold walkD
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hp'] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with θ hθ
    rw [hθ.1, hθ.2]
  rw [← hh, ← ht, ← hw]
  exact boxed_linear ha hm hbox hd' hs' hk hL (hp n hn g K L hk hL hbox hd')

end KacRelaxation.Sphere
