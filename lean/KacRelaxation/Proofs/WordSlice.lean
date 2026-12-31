-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TangentSlice
public import KacRelaxation.Proofs.WordMeasure

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

/-- The projection, lift and frames are chosen once at the starting point.
They can then be held fixed while varying the starting point and parameters. -/
theorem word_slice {x : Gas n} (hx : x ∈ shellSet n)
    {w : List (Label n)} {I : Cut n} (hw : w ∈ words (rankLength n) I) :
    ∃ (B : Fin w.length → Frame) (Q : Gas n →L[ℝ] tangent x)
      (L : tangent x →L[ℝ] (Fin w.length → Op)),
      (∀ z : tangent x, Q z = z) ∧ endpoint w B 0 x = x ∧
      squareJac Q L (fderiv ℝ (fun A => endpoint w B A x) 0) = 1 ∧
      (∀ p : Gas n × (Fin w.length → Op), AnalyticAt ℝ (fun q => endpoint w B q.2 q.1) p) ∧
      ∀ y ∈ shellSet n, ∀ A, endpoint w B A y ∈ shellSet n := by
  obtain ⟨B,hB,hD⟩ := endpoint_rank hx hw
  obtain ⟨Q,L,hQ,hL⟩ := unit_minor _ hD
  exact ⟨B,Q,L,hQ,hB,hL,endpoint_analytic w B,fun _ hy => endpoint_on_shell hy w B⟩

end Shell

end KacRelaxation
