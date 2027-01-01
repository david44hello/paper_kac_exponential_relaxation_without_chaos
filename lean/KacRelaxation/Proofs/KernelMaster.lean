-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.KernelFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : ProbabilityTheory.Kernel Ω Ω} [IsMarkovKernel κ] {f g φ : Ω → ℝ} {M q s t : ℝ}

/-- A symmetry of the kernel is a symmetry of the evolution. -/
lemma evolve_symm (h : Balanced μ κ) (q t : ℝ) {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ)
    (hκ : ∀ x, κ (σ x) = (κ x).map σ) (hf : Integrable f μ) (hs : ∀ᵐ x ∂μ, f (σ x) = f x) :
    ∀ᵐ x ∂μ, evolve h q t f (σ x) = evolve h q t f x := by
  let S : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ := (Lp.compMeasurePreservingₗᵢ ℝ σ hσ).toContinuousLinearMap
  have hS (F : Lp ℝ 1 μ) : S F =ᵐ[μ] F ∘ σ := Lp.coeFn_compMeasurePreserving F hσ
  have hc : Commute S (jumpOp h) := by
    refine ContinuousLinearMap.ext fun F => Lp.ext ?_
    change S (jumpOp h F) =ᵐ[μ] jumpOp h (S F)
    filter_upwards [hS (jumpOp h F),hσ.quasiMeasurePreserving.ae (jumpOp_ae h F),jumpOp_ae h (S F),
      jumpMean_congr h (hS F)] with x h1 h2 h3 h4
    rw [h1,h3,h4]
    change jumpOp h F (σ x) = jumpMean κ (F ∘ σ) x
    rw [h2]
    unfold jumpMean
    rw [hκ x,integral_map hσ.measurable.aemeasurable (Lp.stronglyMeasurable F).aestronglyMeasurable]
    rfl
  have h1 := jumpFlow_commute (q:=q) (t:=t) hc
  have h2 : S (hf.toL1 f) = hf.toL1 f := by
    refine Lp.ext ?_
    filter_upwards [hS (hf.toL1 f),hσ.quasiMeasurePreserving.ae (Integrable.coeFn_toL1 hf),Integrable.coeFn_toL1 hf,hs]
      with x a1 a2 a3 a4
    rw [a1,a3,← a4]
    exact a2
  have h3 : S (jumpFlow (jumpOp h) q t (hf.toL1 f)) = jumpFlow (jumpOp h) q t (hf.toL1 f) := by
    have h4 := congrArg (fun A : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ => A (hf.toL1 f)) h1.eq
    change S (jumpFlow (jumpOp h) q t (hf.toL1 f)) = jumpFlow (jumpOp h) q t (S (hf.toL1 f)) at h4
    rw [h4,h2]
  rw [evolve_of h q t hf]
  have h5 := hS (jumpFlow (jumpOp h) q t (hf.toL1 f))
  rw [h3] at h5
  exact h5.mono fun x hx => hx.symm

/-- The mean of a bounded test as a functional on L¹. -/
def testOp (μ : Measure Ω) [IsProbabilityMeasure μ] (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  have hi (F : Lp ℝ 1 μ) : Integrable (fun x => φ x*F x) μ :=
    (L1.integrable_coeFn F).bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hM)
  LinearMap.mkContinuous
    { toFun := fun F => ∫ x, φ x*F x ∂μ
      map_add' := fun F G => by
        rw [← integral_add (hi F) (hi G)]
        refine integral_congr_ae ((Lp.coeFn_add F G).mono fun x hx => ?_)
        change φ x*(F+G) x = φ x*F x+φ x*G x
        rw [hx]
        exact mul_add _ _ _
      map_smul' := fun r F => by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul r F).mono fun x hx => ?_)
        change φ x*(r • F) x = r*(φ x*F x)
        rw [hx]
        change φ x*(r*F x) = _
        ring }
    M fun F => by
      rw [L1.norm_eq_integral_norm,← integral_const_mul]
      refine norm_integral_le_of_norm_le ((L1.integrable_coeFn F).norm.const_mul M) (ae_of_all _ fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

lemma testOp_apply (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) (F : Lp ℝ 1 μ) :
    testOp μ hφ hM F = ∫ x, φ x*F x ∂μ := rfl

/-- The master equation against a bounded test. -/
theorem evolve_master (h : Balanced μ κ) (q : ℝ) (hf : Integrable f μ) (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M)
    (t : ℝ) :
    IntervalIntegrable (fun s => ∫ x, q*(jumpMean κ φ x-φ x)*evolve h q s f x ∂μ) volume 0 t ∧
    ∫ x, φ x*evolve h q t f x ∂μ = ∫ x, φ x*evolve h q 0 f x ∂μ+
      ∫ s in (0:ℝ)..t, ∫ x, q*(jumpMean κ φ x-φ x)*evolve h q s f x ∂μ := by
  let l := testOp μ hφ hM
  let U : ℝ → Lp ℝ 1 μ := fun s => jumpFlow (jumpOp h) q s (hf.toL1 f)
  have hU (s : ℝ) : HasDerivAt U (q • (jumpOp h (U s)-U s)) s := jumpFlow_deriv _ _ _ _
  have hd (s : ℝ) : HasDerivAt (fun r => l (U r)) (l (q • (jumpOp h (U s)-U s))) s :=
    l.hasFDerivAt.comp_hasDerivAt s (hU s)
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun s => (hU s).continuousAt
  have hmb (x : Ω) : |jumpMean κ φ x| ≤ M := by
    unfold jumpMean
    have h1 := norm_integral_le_of_norm_le_const (μ:=κ x) (f:=φ) (C:=M) (ae_of_all _ hM)
    rwa [probReal_univ,mul_one] at h1
  have e (s : ℝ) : l (q • (jumpOp h (U s)-U s)) = ∫ x, q*(jumpMean κ φ x-φ x)*evolve h q s f x ∂μ := by
    have i0 := L1.integrable_coeFn (U s)
    have i1 : Integrable (fun x => φ x*U s x) μ := i0.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hM)
    have hJ : AEStronglyMeasurable (jumpMean κ φ) μ :=
      (jumpMean_int h ((integrable_const M).mono' hφ.aestronglyMeasurable (ae_of_all _ hM))).1
    have i2 : Integrable (fun x => jumpMean κ φ x*U s x) μ := i0.bdd_mul hJ (ae_of_all _ hmb)
    have e1 : l (jumpOp h (U s)) = ∫ x, jumpMean κ φ x*U s x ∂μ := by
      rw [testOp_apply,← jumpMean_dual h i0 hφ hM]
      exact integral_congr_ae ((jumpOp_ae h (U s)).mono fun x hx => by
        change φ x*jumpOp h (U s) x = φ x*jumpMean κ (U s) x
        rw [hx])
    rw [map_smul,map_sub,e1,testOp_apply,← integral_sub i2 i1,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change q*(jumpMean κ φ x*U s x-φ x*U s x) = q*(jumpMean κ φ x-φ x)*evolve h q s f x
    rw [evolve_of h q s hf]
    ring
  have hc : Continuous fun s => l (q • (jumpOp h (U s)-U s)) :=
    l.continuous.comp ((((jumpOp h).continuous.comp hUc).sub hUc).const_smul q)
  have hint : IntervalIntegrable (fun s => l (q • (jumpOp h (U s)-U s))) volume 0 t := hc.intervalIntegrable 0 t
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun s _ => hd s) hint
  simp only [e] at h1 hint
  refine ⟨hint,?_⟩
  have e2 (s : ℝ) : l (U s) = ∫ x, φ x*evolve h q s f x ∂μ := by rw [evolve_of h q s hf]; rfl
  rw [e2,e2] at h1
  linarith

/-- The evolution of a symmetric Markov kernel has all properties that the proof of Theorem 5.1 uses. -/
theorem kernel_evolution (h : Balanced μ κ) (hq : 0 ≤ q) {S : (Ω → ℝ) → Prop} (hS : Stable S)
    (hsym : ∀ t, 0 ≤ t → ∀ f, Density μ f → S f → S (evolve h q t f)) : Evolution μ S (evolve h q) where
  stable := hS
  act := fun t ht =>
    have hi {f : Ω → ℝ} (hf : Part μ f) : Integrable f μ := by
      obtain ⟨B,hB⟩ := hf.bdd
      refine (integrable_const B).mono' hf.meas.aestronglyMeasurable ?_
      filter_upwards [hf.nonneg,hB] with x h1 h2
      rwa [Real.norm_eq_abs,abs_of_nonneg h1]
    { maps := fun f hf => ⟨evolve_meas h q t f,evolve_nonneg h hq ht (hi hf) hf.nonneg,by
        obtain ⟨B,hB⟩ := hf.bdd
        exact ⟨B,evolve_cap h hq ht (hi hf) hB⟩⟩
      integral := fun f hf => evolve_mass h q t (hi hf)
      cap := fun f hf b hb => evolve_cap h hq ht (hi hf) hb
      scale := fun f hf r _ => evolve_scale h q t (hi hf) r
      add := fun f g hf hg => evolve_add h q t (hi hf) (hi hg)
      congr := fun f g hf _ hfg => by rw [evolve_congr h q t (hi hf) hfg] }
  init := fun f hf _ => evolve_zero h q (density_integrable hf)
  density := fun t ht f hf _ => ⟨evolve_meas h q t f,evolve_nonneg h hq ht (density_integrable hf) hf.nonneg,by
    rw [evolve_mass h q t (density_integrable hf),hf.mass]⟩
  symmetry := hsym
  restart := fun s t _ _ f hf _ => by rw [evolve_restart h q s t (density_integrable hf)]
  contract := fun t ht f g hf _ hg _ => evolve_contract h hq ht (density_integrable hf) (density_integrable hg)

end KacRelaxation.Relax
