-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutGain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {b : Kernel} {γ q : ℝ}

private theorem perm_mean (e : Equiv.Perm (Idx n)) {φ f : Gas n → ℝ}
    (hp : Test φ) (hf : Density (πN n) f) :
    meanTest (πN n) (fun v => f (v ∘ e)) φ =
      meanTest (πN n) f (fun v => φ (v ∘ e.symm)) := by
  have he := gas_permute e.symm
  have h := (hp.1.mul (hf.meas.comp (gas_permute e).measurable))
  have hint := integral_map he.measurable.aemeasurable
    (h.aestronglyMeasurable (μ := (πN n).map (fun v => v ∘ e.symm)))
  rw [he.map_eq] at hint
  simpa only [meanTest, Pi.mul_apply, Function.comp_def, Equiv.symm_apply_apply] using hint

theorem gas_symmetric {J : (Gas n → ℝ) → Gas n → ℝ}
    (hj : Jump (πN n) (gasGenerator γ b) J q)
    (hperm : ∀ (e : Equiv.Perm (Idx n)) (φ : Gas n → ℝ),
      J (fun v => φ (v ∘ e)) = fun v => J φ (v ∘ e))
    {F : ℝ → Gas n → ℝ} (hF : CutSolution γ b F) :
    ∀ t : ℝ, 0 ≤ t → Symmetric (πN n) (F t) := by
  have htf : TestFlow (πN n) J q F :=
    fun _ => gain_equation hj hF.1
  intro t ht e
  let G := fun s (v : Gas n) => F s (v ∘ e)
  have hd (s : ℝ) (hs : 0 ≤ s) : Density (πN n) (G s) := by
    have hf := hF.1.1 s hs
    have he := gas_permute e
    refine ⟨hf.meas.comp he.measurable, he.quasiMeasurePreserving.ae hf.nonneg, ?_⟩
    have h := integral_map he.measurable.aemeasurable
      (hf.meas.aestronglyMeasurable (μ := (πN n).map (fun v => v ∘ e)))
    rw [he.map_eq, hf.mass] at h
    exact h.symm
  have htg : TestFlow (πN n) J q G := by
    intro φ hp
    let ψ := fun v => φ (v ∘ e.symm)
    have hψ : Test ψ :=
      ⟨hp.1.comp (gas_permute e.symm).measurable, fun v => hp.2 _⟩
    have heq (r : ℝ) (hr : 0 ≤ r) :
        meanTest (πN n) (G r) φ = meanTest (πN n) (F r) ψ :=
      perm_mean e hp (hF.1.1 r hr)
    refine ⟨(htf ψ hψ).1.congr (fun r hr => heq r hr), ?_⟩
    intro r hr
    have hgn : meanTest (πN n) (G r) (J φ) =
        meanTest (πN n) (F r) (J ψ) := by
      unfold ψ
      rw [hperm]
      exact perm_mean e (hj.maps φ hp) (hF.1.1 r hr.le)
    rw [hgn, heq r hr.le]
    refine ((htf ψ hψ).2 r hr).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    exact heq s hs.le
  have hreg {U : ℝ → Gas n → ℝ} (h : ∀ s, 0 ≤ s → Density (πN n) (U s))
      (s : ℝ) (hs : 0 ≤ s) :=
    And.intro (h s hs).meas (And.intro (density_integrable (h s hs)) (h s hs).nonneg)
  have h0 : G 0 =ᵐ[πN n] F 0 := hF.2 e
  filter_upwards [jump_order hj htg htf hd (hreg hF.1.1) h0.le t ht,
    jump_order hj htf htg hF.1.1 (hreg hd) h0.symm.le t ht] with x hx hy
  exact le_antisymm hx hy

theorem permute_gain
    (h : ∀ (e : Equiv.Perm (Idx n)) (φ : Gas n → ℝ) (v : Gas n),
      gasGenerator γ b (fun w => φ (w ∘ e)) v = gasGenerator γ b φ (v ∘ e))
    (e : Equiv.Perm (Idx n)) (φ : Gas n → ℝ) :
    gasGain γ b q (fun v => φ (v ∘ e)) = fun v => gasGain γ b q φ (v ∘ e) := by
  funext v
  have he : energy (v ∘ e) = energy v := Equiv.sum_comp e (fun i => ‖v i‖ ^ 2)
  rw [gasGain, gasGain, h, he]

end KacRelaxation
