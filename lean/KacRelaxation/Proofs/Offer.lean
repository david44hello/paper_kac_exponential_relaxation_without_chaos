-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WarmDensity
public import KacRelaxation.Proofs.LogTestBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {e : Edge n} {i j : Idx n} {L M B : ℝ} {p : Family n} {f : Field n}

theorem Factor.score_box {A : Finset (Idx n)} {q : Idx n → Field n} (hq : Factor A q) :
    ∃ M, ∀ i, Boxed (score q i) M := by
  obtain ⟨M,hM⟩ := hq.bounded
  refine ⟨log (max 1 M), fun i => ⟨(measurable_const.max (hq.meas i)).log, fun v => ?_⟩⟩
  have hh := le_max_left (1:ℝ) (q i v)
  exact ⟨Real.log_nonneg hh, Real.log_le_log (zero_lt_one.trans_le hh)
    (max_le_max le_rfl (hM i v))⟩

theorem offer_box (hp : ∀ A, Factor A (p A)) (L : ℝ) (i j : Idx n) :
    ∃ M, Boxed (offer L p i j) M := by
  choose b hb using fun A => (hp A).score_box
  let g := fun v : Walk n => score (p (fast L v)) i v
  have hg : Measurable g := by
    have he : g = fun v => ∑ A : Finset (Idx n), (if fast L v = A then score (p A) i v else 0) := by
      funext v
      simp [g]
    rw [he]
    exact Finset.measurable_fun_sum _ fun A _ =>
      Measurable.ite (fast_set L A) (hb A i).meas measurable_const
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  have hi : Measurable (fun v : Walk n => v i ^ 2) := (measurable_pi_apply i).pow_const 2
  have hj : Measurable (fun v : Walk n => v j ^ 2) := (measurable_pi_apply j).pow_const 2
  refine ⟨max 0 M, ⟨Measurable.ite ((measurableSet_lt measurable_const hi).inter
    ((measurableSet_le measurable_const hj).inter (measurableSet_le hj measurable_const)))
    hg measurable_const, fun v => ?_⟩⟩
  unfold offer
  split
  · have hv := (hb (fast L v) i).bound v
    exact ⟨hv.1, hv.2.trans ((hM (Set.mem_range_self _)).trans (le_max_right _ _))⟩
  · exact ⟨le_rfl, le_max_left _ _⟩

theorem offer_orbit (ha : Arcsine) (hp : ∀ A, Factor A (p A)) (he : Ends e i j)
    (hf : Boxed f B) (hL : 8 ≤ L) (v : Walk n) :
    circle e (fun x => offer L p i j x * f x) v ≤ charge L f e v := by
  let _ := angleLaw_probability
  let y := turn e.1 e.2.val v
  let R := radiusSq e v
  have hr (θ : ℝ) : R = y θ i ^ 2 + y θ j ^ 2 :=
    (circle_radius e v θ).symm.trans (he.radius (y θ))
  rcases lt_or_ge R L with hsmall|hhigh
  · have hzero (θ : ℝ) : offer L p i j (y θ) = 0 := by
      exact if_neg (fun h => by linarith [h.1, hr θ, sq_nonneg (y θ j)])
    change (∫ θ, offer L p i j (y θ) * f (y θ) ∂angleLaw) ≤ _
    simp only [hzero, zero_mul, integral_zero]
    exact charge_nonneg hf _ _ _
  let A := insert i (away e L v)
  let g := fun t : ℝ => p A i (Function.update v i t)
  have hgm : Measurable g := (hp A).meas i |>.comp (by
    apply measurable_pi_lambda
    intro k
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hki]
      exact measurable_const)
  obtain ⟨M,hM⟩ := (hp A).bounded
  have hg : Boxed g M := ⟨hgm, fun t => ⟨(hp A).nonneg _ _, hM _ _⟩⟩
  have hu := (hp A).unit i (Finset.mem_insert_self ..) v
  let z := fun θ => warmCut R g (y θ i)
  have hz : Boxed z M := (warm_box hg R).precomp
    ((measurable_pi_apply i).comp (turn_meas e v))
  obtain ⟨_,hs⟩ := offer_box hp L i j
  have hbound (θ : ℝ) : exp (offer L p i j (y θ)) ≤ 1 + z θ := by
    unfold offer
    split
    next h =>
      have hfast := (mem_fast L (y θ) i).mpr h.1
      have hslow : j ∉ fast L (y θ) := by simpa only [mem_fast, not_lt] using h.2.2
      have ht : fast L (y θ) = A := partner_pattern he L v θ hfast hslow
      have hu' : p A i (y θ) = g (y θ i) := partner_value hp he L v θ
      have hz' : z θ = g (y θ i) := if_pos (by linarith [hr θ, h.2.1])
      rw [score, ht, hu', hz', exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      exact max_le (le_add_of_nonneg_right (hg.bound _).1) (le_add_of_nonneg_left zero_le_one)
    next =>
      rw [Real.exp_zero]
      exact le_add_of_nonneg_right (hz.bound θ).1
  rw [charge, if_pos hhigh]
  exact test_bound (hf.orbit e v) (hs.orbit e v) hz hbound
    (partner_density ha he v (show 0 < R by linarith) hg hu.1 hu.2)

theorem offer_mean (ha : Arcsine) (hp : ∀ A, Factor A (p A)) (he : Ends e i j)
    (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) :
    (∫ v, offer L p i j v * f v ∂σ n) ≤ cost L f := by
  let _ := walk_probability n
  obtain ⟨M,hm⟩ := offer_box hp L i j
  have h := hm.product hf
  have hc := circle_integral e h.meas h.integrable
  have hu := charge_mean hf hd hs hb hL hfin e
  rw [← hc.2]
  exact (integral_mono hc.1 hu.1 (offer_orbit ha hp he hf hL)).trans hu.2

end KacRelaxation.Sphere
