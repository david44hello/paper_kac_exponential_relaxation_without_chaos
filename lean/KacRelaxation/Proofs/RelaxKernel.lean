-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasLaw
public import KacRelaxation.Proofs.GasFatou
public import KacRelaxation.Proofs.GasDynamics
public import KacRelaxation.Proofs.MovingDiss
public import KacRelaxation.Proofs.DissFatou
public import KacRelaxation.Proofs.FastFatou
public import KacRelaxation.Proofs.EvolutionRate

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening
variable {n : ℕ} {γ a m B : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- The kernel that is m for angles in (0,a] and zero otherwise. -/
def step (a m : ℝ) : Kernel := (Ioc 0 a).indicator fun _ => m

lemma step_lower (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : Lower (step a m) a m :=
  ⟨ha,ha',hm,fun θ hθ => by unfold step; rw [indicator_of_mem hθ]⟩

lemma step_angular (hm : 0 < m) : Angular (step a m) :=
  ⟨measurable_const.indicator measurableSet_Ioc,fun _ _ => indicator_nonneg (fun _ _ => hm.le) _⟩

lemma step_profile (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : Profile (step a m) := by
  refine ⟨step_angular hm,step a m,step_angular hm,?_,⟨1,1,one_pos,one_pos,fun θ _ => by simp⟩,?_,?_⟩
  · intro x hx y hy hxy
    by_cases h : y ∈ Ioc 0 a
    · have h1 : x ∈ Ioc 0 a := ⟨hx.1,hxy.trans h.2⟩
      unfold step; rw [indicator_of_mem h,indicator_of_mem h1]
    · unfold step; rw [indicator_of_notMem h]; exact indicator_nonneg (fun _ _ => hm.le) _
  · -- positive mass
    let g := fun θ : ℝ => ENNReal.ofReal (step a m θ * θ^2 * sin θ)
    have hlow : (∫⁻ θ in Ioo (0:ℝ) a, ENNReal.ofReal (m*θ^2*sin θ)) ≤ angularMass (fun θ => step a m θ * θ^2) := by
      unfold angularMass
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_)
        (lintegral_mono_set (fun θ hθ => ⟨hθ.1,hθ.2.le.trans ha'⟩))
      have e : step a m θ = m := indicator_of_mem (show θ ∈ Ioc 0 a from ⟨hθ.1,hθ.2.le⟩) _
      dsimp only
      rw [e]
    refine lt_of_lt_of_le ?_ hlow
    rw [setLIntegral_pos_iff (by fun_prop)]
    have hs : Function.support (fun θ => ENNReal.ofReal (m*θ^2*sin θ)) ∩ Ioo (0:ℝ) a = Ioo 0 a := by
      refine inter_eq_right.mpr fun θ hθ => ?_
      have h1 := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le ha')
      have h2 : 0 < θ := hθ.1
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [hs,Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr ha
  · unfold angularMass
    calc _ ≤ ∫⁻ _θ in Ioc (0:ℝ) π, ENNReal.ofReal (m*π^2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ENNReal.ofReal_le_ofReal ?_
          have h1 : step a m θ ≤ m := indicator_le_self' (fun _ _ => hm.le) θ
          have h2 : 0 ≤ step a m θ := indicator_nonneg (fun _ _ => hm.le) θ
          have h3 : θ^2 ≤ π^2 := pow_le_pow_left₀ hθ.1.le hθ.2 2
          have h4 := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
          have h5 : step a m θ*θ^2 ≤ m*π^2 := mul_le_mul h1 h3 (sq_nonneg _) hm.le
          exact (mul_le_of_le_one_right (by positivity) (sin_le_one θ)).trans h5
      _ < ∞ := by
          rw [setLIntegral_const,Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma step_le (hb : Angular b) (hl : Lower b a m) (v w u : V) :
    rate γ (step a m) v w u ≤ rate γ b v w u := by
  have hθ : InnerProductGeometry.angle (v-w) u ∈ Icc (0:ℝ) π :=
    ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold step
  by_cases h : InnerProductGeometry.angle (v-w) u ∈ Ioc 0 a
  · rw [indicator_of_mem h]; exact hl.2.2.2 _ h
  · rw [indicator_of_notMem h]; exact hb.2 _ hθ

/-- Loss of entropy along the evolution, with the minorant of the kernel. -/
theorem entropy_loss (h : CollisionGeometry) (hγ : 0 ≤ γ) (hb : Cutoff b) (hl : Lower b a m)
    (hF : CutSolution γ b F) (hB : 0 < B) (h0 : ∀ᵐ v ∂πN n, F 0 v ≤ B) :
    Dissipates (fun t => H (πN n) (F t)/Count n) (fun t => gasD γ (step a m) (F t)) := by
  let _ := gas_probability n
  obtain ⟨q,hq⟩ := cut_jump h hγ hb n
  have hc := jump_cap hq hF.1 hB.le h0
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hε' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (j : ℕ) := smooth_gas_law h hb hγ change_perm hq (cutoff_symmetry h hγ hb) hF (hε j) hB hc
  have hst := step_angular (a:=a) hl.2.2.1
  refine diss_of_limit (fun j => (hd j).1) (fun t ht => ?_) (fun t ht => ?_) (fun j => (hd j).2)
  · have := (entropy_convergence (F:=fun _ => F t) hB (hF.1.1 t ht) (fun _ => hF.1.1 t ht)
      (fun _ => hc t ht) (by simp)).2
    exact this.div_const _
  · have h1 := gas_fatou (γ:=γ) h (by intro x y X Y ε; exact moving_diss) hst (B:=fun _ => step a m)
      (fun _ => hst) (fun v w u => Eventually.of_forall fun _ => rfl) (hF.1.1 t ht) (fun _ => hF.1.1 t ht)
      (by simp) hε' hε
    refine h1.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))
    unfold smoothGasD flow
    refine ENNReal.div_le_div_right (lintegral_mono fun v => lintegral_mono fun u => ?_) 4
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (step_le hb.1 hl _ _ _)) le_rfl

/-- The Markov semigroup of the master equation with bounded collision rates, on the symmetric densities. It is
proved in GasSemigroup (bounded_semigroup). -/
def BoundedSemigroup : Prop :=
  ∀ (γ : ℝ) (b : Kernel), 0 ≤ γ → Cutoff b → ∃ P : GasFlow, ∀ n,
    Evolution (πN n) (Symmetric (πN n)) (P n) ∧
    ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)

/-- Every solution is given by the semigroup, also a limit of solutions with truncated rates. -/
theorem propagates (h : CollisionGeometry) (hγ : 0 ≤ γ) (hb : Cutoff b) {P : GasFlow}
    (hP : ∀ n, Evolution (πN n) (Symmetric (πN n)) (P n) ∧
      ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)) :
    Propagates γ b P := by
  have cut (n : ℕ) (F : ℝ → Gas n → ℝ) (hF : CutSolution γ b F) (t : ℝ) (ht : 0 ≤ t) :
      F t =ᵐ[πN n] P n t (F 0) := by
    obtain ⟨q,hq⟩ := cut_jump h hγ hb n
    have h0 := hF.1.1 0 le_rfl
    exact jump_unique hq hF.1 ((hP n).2 (F 0) h0 hF.2).1 ((hP n).1.init (F 0) h0 hF.2).symm t ht
  refine ⟨fun n => (hP n).1,fun n F hF t ht => ?_⟩
  rcases hF with ⟨_,hF⟩ | ⟨hd,hs,G,hG,hl⟩
  · exact cut n F hF t ht
  let _ := gas_probability n
  obtain ⟨A,hA0,hA⟩ := hb.bound
  obtain ⟨M,hM⟩ := exists_nat_ge A
  have hgen (k : ℕ) (hk : M ≤ k) : gasGenerator (n:=n) γ (fun θ => min (b θ) (k:ℝ)) = gasGenerator γ b := by
    funext φ v
    unfold gasGenerator rate
    have he (z u : V) : min (b (InnerProductGeometry.angle z u)) (k:ℝ) = b (InnerProductGeometry.angle z u) := by
      refine min_eq_left ((hA _ ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩).trans ?_)
      exact hM.trans (by exact_mod_cast hk)
    simp only [he]
  have hsol (k : ℕ) (hk : M ≤ k) : G k t =ᵐ[πN n] P n t (F 0) := by
    obtain ⟨h1,h2⟩ := hG k
    have h3 : CutSolution γ b (G k) := by
      unfold CutSolution at h1 ⊢; rw [hgen k hk] at h1; exact h1
    have := cut n (G k) h3 t ht
    rwa [h2] at this
  have hPd := (hP n).1.density t ht (F 0) (hd 0 le_rfl) hs
  have h4 : Tendsto (fun k => ∫ v, |G k t v - F t v| ∂πN n) atTop (𝓝 (∫ v, |P n t (F 0) v - F t v| ∂πN n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with k hk
    exact integral_congr_ae ((hsol k hk).mono fun v hv => by dsimp only; rw [hv])
  have h5 := tendsto_nhds_unique (hl t ht) h4
  have hi : Integrable (fun v => |P n t (F 0) v - F t v|) (πN n) :=
    ((density_integrable hPd).sub (density_integrable (hd t ht))).abs
  have h6 := (integral_eq_zero_iff_of_nonneg (fun v => abs_nonneg _) hi).mp h5.symm
  exact h6.mono fun v hv => by
    have : |P n t (F 0) v - F t v| = 0 := hv
    linarith [abs_eq_zero.mp this]

end KacRelaxation.Relax
