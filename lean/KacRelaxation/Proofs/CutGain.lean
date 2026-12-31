-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutSum
public import KacRelaxation.Proofs.JumpOrder

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {b : Kernel} {γ q : ℝ}

def gasGain (γ : ℝ) (b : Kernel) (q : ℝ) (φ : Gas n → ℝ) (v : Gas n) :=
  if energy v = 3 * Count n then φ v + gasGenerator γ b φ v / q else φ v

theorem gas_jump (h : Balance) (hb : Cutoff b) (hγ : 0 ≤ γ) (hq : 0 < q)
    (hint : ∀ φ : Gas n → ℝ, Test φ → ∀ v, energy v = 3 * Count n →
      gasGenerator γ b φ v ∈ Icc (-q * φ v) (q * (1 - φ v))) :
    Jump (πN n) (gasGenerator γ b) (gasGain γ b q) q := by
  let _ := gas_probability n
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro φ hp
    constructor
    · apply Measurable.ite (measurableSet_eq_fun (by unfold energy; fun_prop) measurable_const)
      · exact hp.1.add ((gas_generator_meas hb.1 γ hp.1).div_const q)
      · exact hp.1
    intro v
    unfold gasGain
    split_ifs with hv
    · have ha := hint φ hp v hv
      constructor
      · rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hq]
        linarith only [ha.1]
      · rw [← le_sub_iff_add_le', div_le_iff₀ hq]
        linarith only [ha.2]
    exact hp.2 v
  · intro φ hp
    have hu (v) : |φ v| ≤ 1 := by rw [abs_of_nonneg (hp.2 v).1]; exact (hp.2 v).2
    obtain ⟨D,hD⟩ := gas_generator_bound (n := n) hb hγ hu
    have hi : Integrable (gasGenerator γ b φ) (πN n) := by
      refine (integrable_const D).mono' (gas_generator_meas hb.1 γ hp.1).aestronglyMeasurable ?_
      exact hD.mono fun v hv => by rwa [Real.norm_eq_abs]
    have hφ : Integrable φ (πN n) := by
      exact (integrable_const (1:ℝ)).mono' hp.1.aestronglyMeasurable
        (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hu v)
    have he : gasGain γ b q φ =ᵐ[πN n] (fun v => φ v + gasGenerator γ b φ v / q) := by
      filter_upwards [gas_shell n] with v hv
      rw [gasGain, if_pos hv.1]
    rw [integral_congr_ae he, integral_add hφ (hi.div_const q), integral_div,
      gas_stationary h hb hγ hp, zero_div, add_zero]
  · intro φ _
    filter_upwards [gas_shell n] with v hv
    rw [gasGain, if_pos hv.1, add_sub_cancel_left, mul_div_cancel₀ _ hq.ne']

end KacRelaxation
