-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Heat

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ}

def fast (L : ℝ) (v : Walk n) : Finset (Idx n) := Finset.univ.filter fun i => L < v i ^ 2
def warm (L : ℝ) (v : Walk n) : Finset (Idx n) :=
  Finset.univ.filter fun i => 1 / 4 ≤ v i ^ 2 ∧ v i ^ 2 ≤ L

def load (A : Finset (Idx n)) (v : Walk n) := ∑ i ∈ A, v i ^ 2
def good (L : ℝ) (v : Walk n) := load (fast L v) v ≤ Count n / 2
def selected (L : ℝ) (A : Finset (Idx n)) : Set (Walk n) :=
  {v | fast L v = A ∧ load A v ≤ Count n / 2}
def piece (L : ℝ) (A : Finset (Idx n)) (f : Field n) := (selected L A).indicator f
def eligible (A : Finset (Idx n)) (e : Edge n) := e.1 ∉ A ∧ e.2.val ∉ A
instance (A : Finset (Idx n)) (e : Edge n) : Decidable (eligible A e) := by
  unfold eligible
  infer_instance

def high (L : ℝ) (i : Idx n) (v : Walk n) := if L/2 ≤ v i ^ 2 then v i ^ 2 else 0
def excess (L : ℝ) (v : Walk n) := ∑ i, high L i v

/-- A common upper bound for the two types of circle costs. -/
def charge (L : ℝ) (f : Field n) (e : Edge n) (v : Walk n) :=
  defect e f v + if L ≤ radiusSq e v then circle e f v else 0

def cost (L : ℝ) (f : Field n) :=
  (walkD f).toReal + 4 / L * tailEnergy (σ n) f (L/2)

end KacRelaxation.Sphere
