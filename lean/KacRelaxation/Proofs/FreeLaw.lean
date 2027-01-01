-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.DirectionLaw
public import KacRelaxation.Proofs.FastLimit
public import KacRelaxation.Proofs.FastPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {i j : Idx n}

lemma post_affine {r : ℝ} (hr : 0 ≤ r) (m a b u : V) : post (m+r • a) (m+r • b) u = m+r • post a b u := by
  unfold post
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  module

lemma rebuild_change (hij : i ≠ j) (v : Gas n) (p : V × ℝ) (u : V) :
    rebuild (changePair i j v u) p = changePair i j (rebuild v p) u := by
  have hr : 0 ≤ √(p.2-(Count n)⁻¹*‖p.1‖^2)/√(3*Count n) := by positivity
  funext k
  unfold rebuild
  by_cases h1 : k = j
  · subst h1
    simp only [changePair,Function.update_self]
    exact (post_affine hr _ _ _ _).symm
  by_cases h2 : k = i
  · subst h2
    simp only [changePair,Function.update_of_ne h1,Function.update_self]
    exact (post_affine hr _ _ _ _).symm
  simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2]

lemma scale_ae (n : ℕ) : ∀ᵐ x ∂free n, 0 < scale x := by
  have h1 : ∀ᵐ x ∂free n, energy (gasRadial x) = 3*Count n ∧ ∑ i, gasRadial x i = 0 :=
    ae_of_ae_map (radial_meas n).aemeasurable (gas_shell n)
  have hN : 0 < Count n := by unfold Count; positivity
  filter_upwards [h1] with x hx
  refine lt_of_le_of_ne (scale_nonneg x) fun h => ?_
  have h2 : energy (gasRadial x) = 0 := by
    unfold energy
    exact Finset.sum_eq_zero fun i _ => by rw [radial_eq,← h,zero_smul,norm_zero]; norm_num
  rw [h2] at hx
  linarith [hx.1]

/-- A mean over independent normal velocities, taken first over the momentum and the energy. -/
lemma free_split {g : Gas n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂free n = ∫⁻ v, ∫⁻ y, g (rebuild v (∑ i, y i,energy y)) ∂free n ∂πN n := by
  rw [← direction_law n (fun v p => g (rebuild v p)) (hg.comp rebuild_meas)]
  refine lintegral_congr_ae ?_
  filter_upwards [scale_ae n] with x hx
  rw [rebuild_radial x hx]

/-- Exchange of two means for a composed function, in general form. -/
lemma swap_means {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure B} {ν : Measure C} [SFinite μ] [SFinite ν] {g : D → ℝ≥0∞} (hg : Measurable g)
    {f : A × B → D} (hf : Measurable f) {r : C → A} (hr : Measurable r) :
    ∫⁻ u, ∫⁻ y, g (f (r y,u)) ∂ν ∂μ = ∫⁻ y, ∫⁻ u, g (f (r y,u)) ∂μ ∂ν :=
  lintegral_lintegral_swap (hg.comp (hf.comp ((hr.comp measurable_snd).prodMk measurable_fst))).aemeasurable

lemma mean_meas {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {ν : Measure C} [SFinite ν] {g : D → ℝ≥0∞} (hg : Measurable g) {f : A × B → D} (hf : Measurable f)
    {r : C → B} (hr : Measurable r) : Measurable fun v => ∫⁻ y, g (f (v,r y)) ∂ν :=
  (hg.comp (hf.comp (measurable_fst.prodMk (hr.comp measurable_snd)))).lintegral_prod_right'

lemma state_meas : Measurable fun x : Gas n => ((∑ k, x k,energy x) : V × ℝ) :=
  (Finset.measurable_fun_sum _ fun k _ => measurable_pi_apply k).prodMk energy_meas

lemma free_mean {g : Gas n → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun v : Gas n => ∫⁻ y, g (rebuild v (∑ i, y i,energy y)) ∂free n := by
  have hp : IsProbabilityMeasure (free n) := by unfold free; infer_instance
  exact mean_meas (f:=Function.uncurry rebuild) hg rebuild_meas state_meas

lemma free_turned {g : Gas n → ℝ≥0∞} (hg : Measurable g) (i j : Idx n) :
    Measurable fun x : Gas n => ∫⁻ u, g (changePair i j x u) ∂angular := by
  have _ := angle_probability
  exact (hg.comp (gas_change_meas i j)).lintegral_prod_right'

lemma free_swap (hij : i ≠ j) {g : Gas n → ℝ≥0∞} (hg : Measurable g) (v : Gas n) :
    ∫⁻ u, ∫⁻ y, g (rebuild (changePair i j v u) (∑ k, y k,energy y)) ∂free n ∂angular =
      ∫⁻ y, ∫⁻ u, g (changePair i j (rebuild v (∑ k, y k,energy y)) u) ∂angular ∂free n := by
  have _ := angle_probability
  have hp : IsProbabilityMeasure (free n) := by unfold free; infer_instance
  simp_rw [rebuild_change hij]
  have h2 : Measurable fun p : V × ℝ => rebuild v p := rebuild_meas.comp (measurable_const.prodMk measurable_id)
  exact swap_means (f:=fun z : Gas n × V => changePair i j z.1 z.2) hg (gas_change_meas i j) (h2.comp state_meas)

/-- Independent normal velocities keep their law under a collision with a uniform direction. -/
theorem free_collision (h : CollisionGeometry) : FreeCollision := by
  intro n i j hij g hg
  rw [free_split hg,h.uniform n i j hij _ (free_mean hg),free_split (free_turned hg i j)]
  exact lintegral_congr fun v => free_swap hij hg v

end KacRelaxation.Fast
