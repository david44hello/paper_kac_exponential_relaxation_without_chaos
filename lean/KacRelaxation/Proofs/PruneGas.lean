-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedEven
public import KacRelaxation.Proofs.PruneSpread

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

abbrev Label (n : ℕ) := Equiv.Perm (Idx n)

def resample (i j : Idx n) (x : Gas n) := angular.map (changePair i j x)

def resampling (e : Label n) := resample (e 0) (e 1)

def fastPair (e : Label n) : Set (Gas n) :=
  {x | (1:ℝ)/2 ≤ ‖x (e 0) - x (e 1)‖}

lemma fast_meas (e : Label n) : MeasurableSet (fastPair e) :=
  measurableSet_le measurable_const (by fun_prop)

private lemma right_slice {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (g : X → Y → Z) (hg : Measurable (Function.uncurry g)) (y : Y) :
    Measurable (fun x => g x y) := by
  have hy : Measurable (fun x : X => (x,y)) := measurable_id.prodMk measurable_const
  exact hg.comp hy

lemma resample_same (i j : Idx n) (hij : i ≠ j) (x : Gas n) :
    ∀ᵐ y ∂resample i j x, resample i j y = resample i j x := by
  let _ := angle_probability
  obtain ⟨w,hw⟩ := angular_unit.exists
  have hm := right_slice (changePair i j) (gas_change_meas i j) w
  have h : ∀ᵐ y ∂resample i j x, changePair i j y w = changePair i j x w := by
    rw [resample,ae_map_iff (change_meas i j x).aemeasurable (measurableSet_eq_fun hm measurable_const)]
    exact angular_unit.mono fun u hu => change_change hij x u w hu
  filter_upwards [h] with y hy
  have he : changePair i j y = changePair i j x := by
    funext u
    rw [← change_change hij y w u hw,hy,change_change hij x w u hw]
  rw [resample,resample,he]

theorem resample_law (h : CollisionGeometry) (e : Label n) :
    RefreshLaw (πN n) (resampling e) := by
  let _ := angle_probability
  let i := e 0
  let j := e 1
  have hij : i ≠ j := e.injective.ne Fin.zero_ne_one
  have hp (x : Gas n) : IsProbabilityMeasure (resample i j x) :=
    Measure.isProbabilityMeasure_map_iff (change_meas i j x).aemeasurable |>.mpr angle_probability
  have hm (S : Set (Gas n)) (hS : MeasurableSet S) :
      Measurable (fun x => resample i j x S) := by
    simp_rw [resample,Measure.map_apply (change_meas i j _) hS]
    exact measurable_measure_prodMk_left ((gas_change_meas i j) hS)
  refine ⟨hp,fun S hS => (hm S hS).ennreal_toReal,?_,resample_same i j hij⟩
  intro S hS
  have he : (∫⁻ x, resample i j x S ∂πN n) = πN n S := by
    have H := (gas_refresh h hij).map_eq
    have hv := congrArg (fun ν : Measure (Gas n) => ν S) H
    rw [Measure.map_apply (gas_change_meas i j) hS, Measure.prod_apply
      ((gas_change_meas i j) hS)] at hv
    simp_rw [resample,Measure.map_apply (change_meas i j _) hS]
    exact hv
  have ht : ∀ᵐ x ∂πN n, resample i j x S < ∞ :=
    ae_of_all _ fun x => by let _ := hp x; exact measure_lt_top _ _
  exact (integral_toReal (hm S hS).aemeasurable ht).trans (congrArg ENNReal.toReal he)

end Shell

end KacRelaxation
