-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkGain
public import KacRelaxation.Proofs.JumpOrder
public import KacRelaxation.Proofs.AngleFlip
public import KacRelaxation.Proofs.PermSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {n : ℕ}

theorem gain_perm (e : Equiv.Perm (Idx n)) (φ : Walk n → ℝ) :
    walkGain (fun v => φ (v ∘ e)) = (fun v => walkGain φ (v ∘ e)) := by
  funext v
  let f := fun i j => ∫ θ, φ (turn i j v θ ∘ e) ∂angleLaw
  have hs (i j : Idx n) (h : i ≠ j) : f i j = f j i := by
    have he := angle_flip (fun θ => φ (turn i j v θ ∘ e))
    simpa only [f, turn_flip i j h] using he.symm
  unfold walkGain
  apply congrArg (2 / (Count n * (Count n - 1)) * ·)
  refine (perm_sum_pairs e f hs).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  simp only [f, turn_perm e i j (ne_of_lt (Finset.mem_Ioi.mp hj))]

private theorem perm_mean (e : Equiv.Perm (Idx n)) {φ f : Walk n → ℝ}
    (hp : Test φ) (hf : Density (σ n) f) :
    meanTest (σ n) (fun v => f (v ∘ e)) φ =
      meanTest (σ n) f (fun v => φ (v ∘ e.symm)) := by
  have he := walk_permute e.symm
  have h := (hp.1.mul (hf.meas.comp (walk_permute e).measurable))
  have hint := integral_map he.measurable.aemeasurable
    (h.aestronglyMeasurable (μ := (σ n).map (fun v => v ∘ e.symm)))
  rw [he.map_eq] at hint
  simpa only [meanTest, Pi.mul_apply, Function.comp_def, Equiv.symm_apply_apply] using hint

theorem walk_symmetry {F : ℝ → Walk n → ℝ} (hF : WalkSolution F) :
    ∀ t : ℝ, 0 ≤ t → Symmetric (σ n) (F t) := by
  have hj := walk_jump n
  have htf : TestFlow (σ n) walkGain (Count n) F :=
    fun _ => gain_equation hj hF.1
  intro t ht e
  let G := fun s (v : Walk n) => F s (v ∘ e)
  have hd (s : ℝ) (hs : 0 ≤ s) : Density (σ n) (G s) := by
    have hf := hF.1.1 s hs
    have he := walk_permute e
    refine ⟨hf.meas.comp he.measurable, he.quasiMeasurePreserving.ae hf.nonneg, ?_⟩
    have h := integral_map he.measurable.aemeasurable
      (hf.meas.aestronglyMeasurable (μ := (σ n).map (fun v => v ∘ e)))
    rw [he.map_eq, hf.mass] at h
    exact h.symm
  have htg : TestFlow (σ n) walkGain (Count n) G := by
    intro φ hp
    let ψ := fun v => φ (v ∘ e.symm)
    have hψ : Test ψ :=
      ⟨hp.1.comp (walk_permute e.symm).measurable, fun v => hp.2 _⟩
    have heq (r : ℝ) (hr : 0 ≤ r) :
        meanTest (σ n) (G r) φ = meanTest (σ n) (F r) ψ :=
      perm_mean e hp (hF.1.1 r hr)
    refine ⟨(htf ψ hψ).1.congr (fun r hr => heq r hr), ?_⟩
    intro r hr
    have hgn : meanTest (σ n) (G r) (walkGain φ) =
        meanTest (σ n) (F r) (walkGain ψ) := by
      unfold ψ
      rw [gain_perm]
      exact perm_mean e (hj.maps φ hp) (hF.1.1 r hr.le)
    rw [hgn, heq r hr.le]
    refine ((htf ψ hψ).2 r hr).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    exact heq s hs.le
  have hreg {U : ℝ → Walk n → ℝ} (h : ∀ s, 0 ≤ s → Density (σ n) (U s))
      (s : ℝ) (hs : 0 ≤ s) :=
    And.intro (h s hs).meas (And.intro (density_integrable (h s hs)) (h s hs).nonneg)
  have h0 : G 0 =ᵐ[σ n] F 0 := hF.2 e
  filter_upwards [jump_order hj htg htf hd (hreg hF.1.1) h0.le t ht,
    jump_order hj htf htg hF.1.1 (hreg hd) h0.symm.le t ht] with x hx hy
  exact le_antisymm hx hy

theorem walk_cap {F : ℝ → Walk n → ℝ} (hf : WalkSolution F)
    {K : ℝ} (h0 : Capped (σ n) (F 0) K) :
    ∀ t : ℝ, 0 ≤ t → Capped (σ n) (F t) K := by
  let _ := walk_probability n
  exact jump_cap (walk_jump n) hf.1 (exp_pos _).le h0

end KacRelaxation
