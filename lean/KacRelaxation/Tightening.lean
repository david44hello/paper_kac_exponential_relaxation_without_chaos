-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

structure Part (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  bdd : Bdd μ f

def base (f : Ω → ℝ) (a : ℝ) (x : Ω) : ℝ :=
  if f x < exp a then f x else 0

def top (a : ℝ) (i : ℕ) : ℝ := a * ((i:ℝ)+2)

def strip (f : Ω → ℝ) (a : ℝ) (i : ℕ) (x : Ω) : ℝ :=
  if exp (a*((i:ℝ)+1)) ≤ f x ∧ f x < exp (top a i) then f x else 0

def eta (x : ℝ) := x * log x - x + 1
def plusH (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x * log (1 + f x) ∂μ
def square (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, (f x - 1)^2 ∂μ
def mass (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x ∂μ

/-- Basic properties of one step of a positive, mass-preserving linear evolution
on bounded nonnegative functions, formulated up to null sets. -/
structure Action (μ : Measure Ω) (P : (Ω → ℝ) → Ω → ℝ) : Prop where
  maps : ∀ f, Part μ f → Part μ (P f)
  integral : ∀ f, Part μ f → mass μ (P f) = mass μ f
  cap : ∀ f, Part μ f → ∀ b : ℝ, (∀ᵐ x ∂μ, f x ≤ b) → ∀ᵐ x ∂μ, P f x ≤ b
  scale : ∀ f, Part μ f → ∀ r : ℝ, 0 ≤ r → P (fun x => r * f x) =ᵐ[μ] fun x => r * P f x
  add : ∀ f g, Part μ f → Part μ g → P (fun x => f x + g x) =ᵐ[μ] fun x => P f x + P g x
  congr : ∀ f g, Part μ f → Part μ g → f =ᵐ[μ] g → P f =ᵐ[μ] P g

/-- Stability of a class such as the permutation-invariant functions. -/
def Stable (S : (Ω → ℝ) → Prop) : Prop :=
  ∀ f, S f → ∀ g : ℝ → ℝ, S (fun x => g (f x))

def Gap (μ : Measure Ω) (S : (Ω → ℝ) → Prop) (P : (Ω → ℝ) → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ f, Part μ f → S f →
    square μ (P f) ≤ (mass μ f - 1)^2 + (128 * exp a)⁻¹ * square μ f

def Defect (μ : Measure Ω) (S : (Ω → ℝ) → Prop) (P : (Ω → ℝ) → Ω → ℝ) (C : ℝ) : Prop :=
  ∀ f, Density μ f → Bdd μ f → S f → H μ (P f) ≤ H μ f / 1024 + C

end KacRelaxation.Tightening
