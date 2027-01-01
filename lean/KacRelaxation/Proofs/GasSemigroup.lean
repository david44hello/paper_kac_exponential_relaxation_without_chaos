-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasKernel
public import KacRelaxation.Proofs.SplitCost

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening

variable {n : ℕ} {γ q c : ℝ} {b : KacRelaxation.Kernel} {φ : Gas n → ℝ} {M : ℝ}

/-- On the sphere the rates are bounded, so they fit for a suitable frequency q. -/
lemma hits_bound (hb : Cutoff b) (hγ : 0 ≤ γ) (n : ℕ) : ∃ q : ℝ, 0 < q ∧
    ∀ x : Gas n, energy x = 3*Count n → hits γ b ((Count n-1)⁻¹/q) x univ ≤ 1 := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  have hN1 : 0 < Count n-1 := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  have hN : 0 < Count n := by linarith
  refine ⟨(Count n-1)⁻¹*(Count n*Count n)*A,by positivity,fun x hx => ?_⟩
  set c := (Count n-1)⁻¹/((Count n-1)⁻¹*(Count n*Count n)*A) with hc
  have hc0 : 0 ≤ c := by positivity
  have h0 := hits_lintegral (γ:=γ) hb.1 c (g:=fun _ : Gas n => 1) measurable_const x
  rw [lintegral_one] at h0
  rw [h0]
  have h1 (i j : Idx n) : ∫⁻ u, ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)*1 ∂angular ≤
      ENNReal.ofReal ((Count n*Count n)⁻¹) := by
    calc _ ≤ ∫⁻ _u : V, ENNReal.ofReal ((Count n*Count n)⁻¹) ∂angular := lintegral_mono fun u => by
          rw [mul_one,← ENNReal.ofReal_mul hc0]
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (ha i j x hx u).2 hc0).trans (le_of_eq ?_))
          rw [hc]
          field_simp
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  calc _ ≤ ∑ _i : Idx n, ∑ _j : Idx n, ENNReal.ofReal ((Count n*Count n)⁻¹) :=
        Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => h1 i j).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = 1 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have e : ((n+2:ℕ):ℝ≥0∞) = ENNReal.ofReal (Count n) := (ENNReal.ofReal_natCast _).symm
      rw [e,← ENNReal.ofReal_mul hN.le,← ENNReal.ofReal_mul hN.le,← ENNReal.ofReal_one]
      congr 1
      field_simp

/-- The mean of a bounded function over the collisions. -/
lemma hits_integral (hb : Cutoff b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) {x : Gas n} (hE : energy x = 3*Count n)
    (hφ : Measurable φ) (hM : ∀ y, |φ y| ≤ M) :
    ∫ y, φ y ∂hits γ b c x = ∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ u, c*rate γ b (x i) (x j) u*φ (changePair i j x u) ∂angular := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  have hw (i j : Idx n) : Measurable fun u => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u) :=
    slice_meas (weight_meas hb.1 c i j) x
  have hT (i j : Idx n) : Measurable (changePair i j x) := slice_meas (gas_change_meas i j) x
  have hfin (i j : Idx n) : IsFiniteMeasure
      (angular.withDensity fun u => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b:=ENNReal.ofReal c*ENNReal.ofReal A)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_)
    calc _ ≤ ∫⁻ _u : V, ENNReal.ofReal c*ENNReal.ofReal A ∂angular :=
          lintegral_mono fun u => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (ha i j x hE u).2)
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have hi (i j : Idx n) : Integrable φ
      ((angular.withDensity fun u => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)).map (changePair i j x)) :=
    (integrable_const M).mono' hφ.aestronglyMeasurable (ae_of_all _ hM)
  unfold hits
  rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.mpr fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_map (hT i j).aemeasurable hφ.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul (hw i j)
    (ae_of_all _ fun u => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)).toReal*φ (changePair i j x u) = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (ha i j x hE u).1]

/-- The generator of the master equation is q times one step minus the identity. -/
lemma collision_generator (hb : Cutoff b) (hγ : 0 ≤ γ) (hq : 0 < q) {x : Gas n} (hE : energy x = 3*Count n)
    (hx : hits γ b ((Count n-1)⁻¹/q) x univ ≤ 1) (hφ : Measurable φ) (hM : ∀ y, |φ y| ≤ M) :
    q*(jumpMean (collisionKernel (γ:=γ) hb.1 ((Count n-1)⁻¹/q) n) φ x-φ x) = gasGenerator γ b φ x := by
  have hN1 : 0 < Count n-1 := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  set c := (Count n-1)⁻¹/q with hc
  have hc0 : 0 ≤ c := by positivity
  have hf : IsFiniteMeasure (hits γ b c x) := ⟨hx.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable φ (hits γ b c x) := (integrable_const M).mono' hφ.aestronglyMeasurable (ae_of_all _ hM)
  have hd : Integrable φ ((1-hits γ b c x univ) • Measure.dirac x) :=
    ((integrable_const M).mono' hφ.aestronglyMeasurable (ae_of_all _ hM)).smul_measure
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have h1 : jumpMean (collisionKernel (γ:=γ) hb.1 c n) φ x =
      ∫ y, φ y ∂hits γ b c x+(1-(hits γ b c x univ).toReal)*φ x := by
    change ∫ y, φ y ∂collisionLaw γ b c x = _
    rw [collisionLaw_of x hx,integral_add_measure hi hd,integral_smul_measure,integral_dirac,smul_eq_mul,
      ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top,ENNReal.toReal_one]
  have h2 : ∫ y, (φ y-φ x) ∂hits γ b c x = ∫ y, φ y ∂hits γ b c x-(hits γ b c x univ).toReal*φ x := by
    rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul]
    rfl
  have h3 := hits_integral hb hγ hc0 hE (φ:=fun y => φ y-φ x) (M:=2*M) (hφ.sub_const _) fun y =>
    (abs_sub _ _).trans (by linarith [hM x,hM y])
  have h4 : jumpMean (collisionKernel (γ:=γ) hb.1 c n) φ x-φ x = ∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ u, c*rate γ b (x i) (x j) u*(φ (changePair i j x u)-φ x) ∂angular := by
    rw [← h3,h2,h1]
    ring
  rw [h4]
  unfold gasGenerator
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change q*(c*rate γ b (x i) (x j) u*(φ (changePair i j x u)-φ x)) =
    (Count n-1)⁻¹*(rate γ b (x i) (x j) u*(φ (changePair i j x u)-φ x))
  have e : q*c = (Count n-1)⁻¹ := by rw [hc]; field_simp
  rw [← e]
  ring

/-- The solution semigroup of the master equation with bounded rates exists. -/
theorem bounded_semigroup : BoundedSemigroup := by
  intro γ b hγ hb
  choose q hq hR using fun n => hits_bound (γ:=γ) hb hγ n
  have hc (n : ℕ) : ∀ᵐ x ∂πN n, hits γ b ((Count n-1)⁻¹/q n) x univ ≤ 1 :=
    (gas_shell n).mono fun x hx => hR n x hx.1
  have hB (n : ℕ) := collision_balanced (γ:=γ) hb.1 ((Count n-1)⁻¹/q n) n (hc n)
  refine ⟨fun n => let _ := gas_probability n; evolve (hB n) (q n),fun n => ?_⟩
  let _ := gas_probability n
  have sol (f : Gas n → ℝ) (hf : Density (πN n) f) (hs : Symmetric (πN n) f) :
      CutSolution γ b (fun t => evolve (hB n) (q n) t f) := by
    have hi := density_integrable hf
    refine ⟨⟨fun t ht => ⟨evolve_meas (hB n) (q n) t f,evolve_nonneg (hB n) (hq n).le ht hi hf.nonneg,by
      rw [evolve_mass (hB n) (q n) t hi,hf.mass]⟩,fun φ hφ hBd t ht => ?_⟩,fun e => ?_⟩
    · obtain ⟨M,hM⟩ := hBd
      have h1 := evolve_master (hB n) (q n) hi hφ hM t
      have e (s : ℝ) : ∫ x, q n*(jumpMean (collisionKernel (γ:=γ) hb.1 ((Count n-1)⁻¹/q n) n) φ x-φ x)*
          evolve (hB n) (q n) s f x ∂πN n = ∫ v, gasGenerator γ b φ v*evolve (hB n) (q n) s f v ∂πN n :=
        integral_congr_ae ((gas_shell n).mono fun x hx => by
          change q n*(jumpMean (collisionKernel (γ:=γ) hb.1 ((Count n-1)⁻¹/q n) n) φ x-φ x)*
            evolve (hB n) (q n) s f x = gasGenerator γ b φ x*evolve (hB n) (q n) s f x
          rw [collision_generator hb hγ (hq n) hx.1 (hR n x hx.1) hφ hM])
      simp only [e] at h1
      exact h1
    · have h0 := evolve_zero (hB n) (q n) hi
      filter_upwards [h0,(gas_permute e).quasiMeasurePreserving.ae h0,hs e] with v a1 a2 a3
      rw [a1]
      exact Eq.trans a2 a3
  exact ⟨kernel_evolution (hB n) (hq n).le (stable_symmetric _) fun t ht f hf hs =>
    cutoff_symmetry Fast.collision_geometry hγ hb n _ (sol f hf hs) t ht,sol⟩

end KacRelaxation.Relax
