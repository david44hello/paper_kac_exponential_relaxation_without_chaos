-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedTransfer
public import KacRelaxation.Proofs.FixedScale
public import KacRelaxation.Proofs.FixedReduction

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- Two remaining fixed-size estimates on the reference shells. -/
def ShellEstimates (γ a m : ℝ) : Prop :=
  ∃ A p κ D : ℝ, 0 < A ∧ 0 < p ∧ 0 < κ ∧ 0 < D ∧ ∀ n : ℕ, n ≤ 2 →
    Gap (πN n) (jumps n γ (base a m)) A ∧
    Expansion (πN n) (jumps n γ (base a m)) p κ D

theorem fixed_comparison (h : CollisionGeometry) (est : ShellEstimates γ a m) :
    FixedShell γ a m := by
  obtain ⟨A,p,κ,D,hA,hp,hk,hD,he⟩ := est
  obtain ⟨C,hC,hh⟩ := from_expansion hA hp hk hD
  refine fixed_of_normalized (C:=C*96+1) (by linarith) ?_
  intro b hb hl n hn f hf hs hB
  let _ := gas_probability n
  obtain ⟨hG,hE⟩ := he n hn
  have hi := hh _ _ hG hE f hf hB (jumps_meas _ (base_angular a hl.2.2.1) hf.meas)
    (jumps_nonneg h _ _ hf)
  refine hi.trans ?_
  calc
    _ ≤ ENNReal.ofReal C * (96 * gasD γ b f) :=
      mul_le_mul_right (jump_control h γ hb.1 hl hn hf.meas hs) _
    _ = ENNReal.ofReal (C*96) * gasD γ b f := by
      rw [ENNReal.ofReal_mul hC.le,mul_assoc]
      norm_num
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

theorem lower_from_estimates (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (h : CollisionGeometry) (est : ShellEstimates γ a m) : OrderLower γ a m :=
  order_lower_of_fixed hγ hg heat blocks law (fixed_comparison h est)

end Shell

end KacRelaxation
