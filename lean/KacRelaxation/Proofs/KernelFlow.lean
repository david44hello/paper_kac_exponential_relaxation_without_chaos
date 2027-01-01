-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.KernelOp
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : ProbabilityTheory.Kernel Ω Ω} [IsMarkovKernel κ] {f g φ : Ω → ℝ} {M q s t : ℝ}

lemma evolve_class (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) :
    (evolve_int h q t f).toL1 _ = jumpFlow (jumpOp h) q t (hf.toL1 f) := by
  have h1 := (Integrable.toL1_eq_toL1_iff _ _ (evolve_int h q t f)
    (L1.integrable_coeFn (jumpFlow (jumpOp h) q t (hf.toL1 f)))).mpr (ae_of_all _ fun x => by rw [evolve_of h q t hf])
  rw [h1]
  exact Integrable.toL1_coeFn _ _

lemma evolve_congr (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) (hfg : f =ᵐ[μ] g) :
    evolve h q t f = evolve h q t g := by
  have hg := hf.congr hfg
  rw [evolve_of h q t hf,evolve_of h q t hg,(Integrable.toL1_eq_toL1_iff f g hf hg).mpr hfg]

lemma evolve_zero (h : Balanced μ κ) (q : ℝ) (hf : Integrable f μ) : evolve h q 0 f =ᵐ[μ] f := by
  rw [evolve_of h q 0 hf,jumpFlow_zero]
  exact Integrable.coeFn_toL1 hf

lemma evolve_restart (h : Balanced μ κ) (q s t : ℝ) (hf : Integrable f μ) :
    evolve h q (s+t) f = evolve h q t (evolve h q s f) := by
  rw [evolve_of h q (s+t) hf,evolve_of h q t (evolve_int h q s f),evolve_class h q s hf,jumpFlow_add]
  rfl

lemma evolve_add (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    evolve h q t (fun x => f x+g x) =ᵐ[μ] fun x => evolve h q t f x+evolve h q t g x := by
  have hfg : Integrable (fun x => f x+g x) μ := hf.add hg
  have e : hfg.toL1 (fun x => f x+g x) = hf.toL1 f+hg.toL1 g := Integrable.toL1_add f g hf hg
  rw [evolve_of h q t hfg,evolve_of h q t hf,evolve_of h q t hg,e,map_add]
  exact Lp.coeFn_add _ _

lemma evolve_scale (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) (r : ℝ) :
    evolve h q t (fun x => r*f x) =ᵐ[μ] fun x => r*evolve h q t f x := by
  have hr : Integrable (fun x => r*f x) μ := hf.const_mul r
  have e : hr.toL1 (fun x => r*f x) = r • hf.toL1 f := Integrable.toL1_smul f hf r
  rw [evolve_of h q t hr,evolve_of h q t hf,e,map_smul]
  exact Lp.coeFn_smul _ _

lemma evolve_nonneg (h : Balanced μ κ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hf : Integrable f μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ evolve h q t f x := by
  have hT : MapsTo (jumpOp h) {F : Lp ℝ 1 μ | 0 ≤ F} {F : Lp ℝ 1 μ | 0 ≤ F} := fun F hF => by
    have h1 : 0 ≤ᵐ[μ] F := (Lp.coeFn_nonneg F).mpr hF
    have h2 : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, 0 ≤ F y := Measure.ae_ae_of_ae_comp (by rwa [balanced_stationary h])
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [jumpOp_ae h F,h2] with x h3 h4
    rw [h3]
    exact integral_nonneg_of_ae h4
  have h1 : hf.toL1 f ∈ {F : Lp ℝ 1 μ | 0 ≤ F} := by
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [Integrable.coeFn_toL1 hf,h0] with x h3 h4
    rw [h3]
    exact h4
  have hs (r : ℝ) (hr : 0 ≤ r) (F : Lp ℝ 1 μ) (hF : F ∈ {F : Lp ℝ 1 μ | 0 ≤ F}) : r • F ∈ {F : Lp ℝ 1 μ | 0 ≤ F} := by
    have h1 : 0 ≤ᵐ[μ] F := (Lp.coeFn_nonneg F).mpr hF
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [Lp.coeFn_smul r F,h1] with x h2 h3
    rw [h2]
    exact mul_nonneg hr h3
  have ha (F : Lp ℝ 1 μ) (hF : F ∈ {F : Lp ℝ 1 μ | 0 ≤ F}) (G : Lp ℝ 1 μ) (hG : G ∈ {F : Lp ℝ 1 μ | 0 ≤ F}) :
      F+G ∈ {F : Lp ℝ 1 μ | 0 ≤ F} := by
    have h1 : 0 ≤ᵐ[μ] F := (Lp.coeFn_nonneg F).mpr hF
    have h2 : 0 ≤ᵐ[μ] G := (Lp.coeFn_nonneg G).mpr hG
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [Lp.coeFn_add F G,h1,h2] with x h3 h4 h5
    rw [h3]
    exact add_nonneg h4 h5
  have h2 := jumpFlow_cone (T:=jumpOp h) (C:={F : Lp ℝ 1 μ | 0 ≤ F}) isClosed_Ici
    (show (0 : Lp ℝ 1 μ) ∈ {F : Lp ℝ 1 μ | 0 ≤ F} from le_refl (0 : Lp ℝ 1 μ))
    ha hs hT hq ht h1
  rw [evolve_of h q t hf]
  exact (Lp.coeFn_nonneg _).mpr h2

lemma evolve_mass (h : Balanced μ κ) (q t : ℝ) (hf : Integrable f μ) : ∫ x, evolve h q t f x ∂μ = ∫ x, f x ∂μ := by
  have e (F : Lp ℝ 1 μ) : L1.integralCLM F = ∫ x, F x ∂μ := by
    rw [← L1.integral_eq,L1.integral_eq_integral]
  have h1 := jumpFlow_invariant (T:=jumpOp h) (q:=q) (t:=t) (L1.integralCLM (μ:=μ) (E:=ℝ)) (fun F => by
    rw [e,e,integral_congr_ae (jumpOp_ae h F)]
    exact jumpMean_mass h (L1.integrable_coeFn F)) (hf.toL1 f)
  rw [e,e,integral_congr_ae (Integrable.coeFn_toL1 hf)] at h1
  rw [evolve_of h q t hf]
  exact h1

lemma evolve_const (h : Balanced μ κ) (q t r : ℝ) : evolve h q t (fun _ => r) =ᵐ[μ] fun _ => r := by
  have hr : Integrable (fun _ : Ω => r) μ := integrable_const r
  have e : jumpOp h (hr.toL1 fun _ => r) = hr.toL1 fun _ => r := by
    refine Lp.ext ?_
    filter_upwards [jumpOp_ae h (hr.toL1 fun _ => r),jumpMean_congr h (Integrable.coeFn_toL1 hr),
      Integrable.coeFn_toL1 hr] with x h1 h2 h3
    rw [h1,h2,h3]
    simp [jumpMean]
  rw [evolve_of h q t hr,jumpFlow_fixed e]
  exact Integrable.coeFn_toL1 hr

lemma evolve_cap (h : Balanced μ κ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hf : Integrable f μ) {b : ℝ} (hb : ∀ᵐ x ∂μ, f x ≤ b) :
    ∀ᵐ x ∂μ, evolve h q t f x ≤ b := by
  have hn : Integrable (fun x => (-1)*f x) μ := hf.const_mul (-1)
  have h1 := evolve_nonneg h hq ht ((integrable_const b).add hn) (hb.mono fun x hx => by
    change 0 ≤ b+(-1)*f x
    linarith)
  filter_upwards [h1,evolve_add h q t (integrable_const b) hn,evolve_scale h q t hf (-1),evolve_const h q t b]
    with x h2 h3 h4 h5
  have h2 : 0 ≤ evolve h q t (fun x => b+(-1)*f x) x := h2
  rw [h3,h4,h5] at h2
  linarith

lemma evolve_contract (h : Balanced μ κ) (hq : 0 ≤ q) (ht : 0 ≤ t) (hf : Integrable f μ) (hg : Integrable g μ) :
    distOne μ (evolve h q t f) (evolve h q t g) ≤ distOne μ f g := by
  have hn : Integrable (fun x => (-1)*g x) μ := hg.const_mul (-1)
  let u := fun x => f x+(-1)*g x
  have hu : Integrable u μ := hf.add hn
  have h1 : ∀ᵐ x ∂μ, evolve h q t f x-evolve h q t g x = evolve h q t u x := by
    filter_upwards [evolve_add h q t hf hn,evolve_scale h q t hg (-1)] with x h2 h3
    have h2 : evolve h q t u x = evolve h q t f x+evolve h q t (fun x => (-1)*g x) x := h2
    rw [h2,h3]
    ring
  have hun : Integrable (fun x => (-1)*u x) μ := hu.const_mul (-1)
  have ha : Integrable (fun x => |u x|) μ := hu.abs
  have p1 := evolve_nonneg h hq ht (ha.add hu) (ae_of_all _ fun x => by
    change 0 ≤ |u x|+u x
    linarith [neg_abs_le (u x)])
  have p2 := evolve_nonneg h hq ht (ha.add hun) (ae_of_all _ fun x => by
    change 0 ≤ |u x|+(-1)*u x
    linarith [le_abs_self (u x)])
  have h4 : ∀ᵐ x ∂μ, |evolve h q t f x-evolve h q t g x| ≤ evolve h q t (fun x => |u x|) x := by
    filter_upwards [h1,p1,p2,evolve_add h q t ha hu,evolve_add h q t ha hun,evolve_scale h q t hu (-1)]
      with x a1 a2 a3 a4 a5 a6
    have a2 : 0 ≤ evolve h q t (fun x => |u x|+u x) x := a2
    have a3 : 0 ≤ evolve h q t (fun x => |u x|+(-1)*u x) x := a3
    rw [a4] at a2
    rw [a5,a6] at a3
    rw [a1]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h5 := integral_mono_ae ((evolve_int h q t f).sub (evolve_int h q t g)).abs (evolve_int h q t _) h4
  rw [evolve_mass h q t ha] at h5
  refine h5.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
  change |f x+(-1)*g x| = |f x-g x|
  congr 1
  ring

end KacRelaxation.Relax
