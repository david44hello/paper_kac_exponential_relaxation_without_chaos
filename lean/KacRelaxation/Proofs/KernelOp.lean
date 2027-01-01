-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.JumpFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : ProbabilityTheory.Kernel Ω Ω} [IsMarkovKernel κ] {f g φ : Ω → ℝ} {M : ℝ}

/-- Detailed balance of a Markov kernel with a probability measure. -/
def Balanced (μ : Measure Ω) (κ : ProbabilityTheory.Kernel Ω Ω) : Prop := (μ ⊗ₘ κ).map Prod.swap = μ ⊗ₘ κ

lemma balanced_stationary (h : Balanced μ κ) : κ ∘ₘ μ = μ := by
  rw [← Measure.snd_compProd]
  have h1 : (μ ⊗ₘ κ).snd = ((μ ⊗ₘ κ).map Prod.swap).fst := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [h1,h,Measure.fst_compProd]

/-- The mean over one jump. -/
def jumpMean (κ : ProbabilityTheory.Kernel Ω Ω) (f : Ω → ℝ) (x : Ω) : ℝ := ∫ y, f y ∂κ x

lemma jumpMean_ae (h : Balanced μ κ) (hf : Integrable f μ) : ∀ᵐ x ∂μ, Integrable f (κ x) :=
  Measure.ae_integrable_of_integrable_comp (by rwa [balanced_stationary h])

lemma jumpMean_congr (h : Balanced μ κ) (hfg : f =ᵐ[μ] g) : jumpMean κ f =ᵐ[μ] jumpMean κ g := by
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, f y = g y := Measure.ae_ae_of_ae_comp (by rwa [balanced_stationary h])
  filter_upwards [h1] with x hx
  exact integral_congr_ae hx

lemma pair_int (h : Balanced μ κ) (hf : Integrable f μ) : Integrable (fun p : Ω × Ω => f p.2) (μ ⊗ₘ κ) :=
  (Measure.integrable_compProd_snd_iff (by rw [balanced_stationary h]; exact hf.1)).mpr
    (by rwa [balanced_stationary h])

lemma jumpMean_int (h : Balanced μ κ) (hf : Integrable f μ) : Integrable (jumpMean κ f) μ := by
  have h1 := pair_int h hf
  unfold Measure.compProd at h1
  exact h1.integral_compProd

/-- One jump is symmetric in L². -/
lemma jumpMean_dual (h : Balanced μ κ) (hf : Integrable f μ) (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) :
    ∫ x, φ x*jumpMean κ f x ∂μ = ∫ x, jumpMean κ φ x*f x ∂μ := by
  have h1 : Integrable (fun p : Ω × Ω => φ p.1*f p.2) (μ ⊗ₘ κ) :=
    (pair_int h hf).bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hM p.1)
  have h2 : Integrable (fun p : Ω × Ω => φ p.2*f p.1) (μ ⊗ₘ κ) := by
    have h3 : Integrable (fun p : Ω × Ω => φ p.1*f p.2) ((μ ⊗ₘ κ).map Prod.swap) := by
      unfold Balanced at h
      rwa [h]
    exact h3.comp_measurable measurable_swap
  have e1 := Measure.integral_compProd h1
  have e2 := Measure.integral_compProd h2
  have e3 : ∫ p, φ p.1*f p.2 ∂(μ ⊗ₘ κ) = ∫ p, φ p.2*f p.1 ∂(μ ⊗ₘ κ) := by
    have h3 : AEStronglyMeasurable (fun p : Ω × Ω => φ p.1*f p.2) ((μ ⊗ₘ κ).map Prod.swap) := by
      unfold Balanced at h
      rw [h]
      exact h1.1
    have h4 := integral_map measurable_swap.aemeasurable h3
    unfold Balanced at h
    rw [h] at h4
    exact h4
  rw [e1,e2] at e3
  unfold jumpMean
  simp only [← integral_const_mul,← integral_mul_const]
  exact e3

lemma jumpMean_mass (h : Balanced μ κ) (hf : Integrable f μ) : ∫ x, jumpMean κ f x ∂μ = ∫ x, f x ∂μ := by
  have h1 := jumpMean_dual h hf (φ:=fun _ => 1) measurable_const (M:=1) (by simp)
  have h2 (x : Ω) : jumpMean κ (fun _ => 1) x = 1 := by simp [jumpMean]
  simpa only [h2,one_mul] using h1

lemma jumpMean_norm (h : Balanced μ κ) (hf : Integrable f μ) : ∫ x, |jumpMean κ f x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  rw [← jumpMean_mass h hf.abs]
  exact integral_mono (jumpMean_int h hf).abs (jumpMean_int h hf.abs) fun x => abs_integral_le_integral_abs

/-- One jump as an operator on L¹. -/
def jumpOp (h : Balanced μ κ) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (jumpMean_int h (L1.integrable_coeFn f)).toL1 _
      map_add' := fun f g => by
        rw [← Integrable.toL1_add,Integrable.toL1_eq_toL1_iff]
        filter_upwards [jumpMean_congr h (Lp.coeFn_add f g),jumpMean_ae h (L1.integrable_coeFn f),
          jumpMean_ae h (L1.integrable_coeFn g)] with x h1 h2 h3
        rw [h1]
        exact integral_add h2 h3
      map_smul' := fun r f => by
        rw [RingHom.id_apply,← Integrable.toL1_smul,Integrable.toL1_eq_toL1_iff]
        filter_upwards [jumpMean_congr h (Lp.coeFn_smul r f)] with x h1
        rw [h1]
        exact integral_const_mul r _ }
    1 fun f => by
      rw [one_mul,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
      refine le_trans (le_of_eq ?_) (jumpMean_norm h (L1.integrable_coeFn f))
      refine integral_congr_ae ?_
      filter_upwards [Integrable.coeFn_toL1 (jumpMean_int h (L1.integrable_coeFn f))] with x hx
      exact congrArg abs hx

lemma jumpOp_ae (h : Balanced μ κ) (F : Lp ℝ 1 μ) : jumpOp h F =ᵐ[μ] jumpMean κ F :=
  Integrable.coeFn_toL1 (jumpMean_int h (L1.integrable_coeFn F))

/-- The state after the time t, as a function. -/
def evolve (h : Balanced μ κ) (q t : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  open Classical in if hf : Integrable f μ then jumpFlow (jumpOp h) q t (hf.toL1 f) else 0

lemma evolve_of (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) :
    evolve h q t f = jumpFlow (jumpOp h) q t (hf.toL1 f) := by
  unfold evolve
  rw [dite_eq_left hf]

lemma evolve_meas (h : Balanced μ κ) (q t : ℝ) (f : Ω → ℝ) : Measurable (evolve h q t f) := by
  unfold evolve
  split_ifs
  · exact (Lp.stronglyMeasurable _).measurable
  · exact measurable_const

lemma evolve_int (h : Balanced μ κ) (q t : ℝ) (f : Ω → ℝ) : Integrable (evolve h q t f) μ := by
  unfold evolve
  split_ifs
  · exact L1.integrable_coeFn _
  · exact integrable_zero _ _ _

end KacRelaxation.Relax
