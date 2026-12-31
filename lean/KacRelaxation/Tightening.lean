-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

def base (f : Ω → ℝ) (a : ℝ) (x : Ω) : ℝ :=
  if f x < exp a then f x else 0

def top (a : ℝ) (i : ℕ) : ℝ := a * ((i:ℝ)+2)

def strip (f : Ω → ℝ) (a : ℝ) (i : ℕ) (x : Ω) : ℝ :=
  if exp (a*((i:ℝ)+1)) ≤ f x ∧ f x < exp (top a i) then f x else 0

def eta (x : ℝ) := x * log x - x + 1
def plusH (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x * log (1 + f x) ∂μ
def square (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, (f x - 1)^2 ∂μ

def Gap (μ : Measure Ω) (S : (Ω → ℝ) → Prop) (P : (Ω → ℝ) → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ f, Part μ f → S f →
    square μ (P f) ≤ (mass μ f - 1)^2 + (128 * exp a)⁻¹ * square μ f

def Defect (μ : Measure Ω) (S : (Ω → ℝ) → Prop) (P : (Ω → ℝ) → Ω → ℝ) (C : ℝ) : Prop :=
  ∀ f, Density μ f → Bdd μ f → S f → H μ (P f) ≤ H μ f / 1024 + C

end KacRelaxation.Tightening
