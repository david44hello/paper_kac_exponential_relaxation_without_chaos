-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedEntropy
public import KacRelaxation.Proofs.GasPerm
public import KacRelaxation.Proofs.GasPairAE

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- A uniformly positive part of the angular law on the assumed interval. -/
def base (a m : ℝ) : Kernel := (Ioc 0 a).indicator (fun _ => m)

lemma base_angular (a : ℝ) (hm : 0 < m) : Angular (base a m) :=
  ⟨measurable_const.indicator measurableSet_Ioc, fun _ _ =>
    indicator_nonneg (fun _ _ => hm.le) _⟩

lemma base_le (hb : Angular b) (hl : Lower b a m) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    base a m θ ≤ b θ := by
  unfold base
  by_cases he : θ ∈ Ioc 0 a
  · rw [indicator_of_mem he]
    exact hl.2.2.2 θ he
  rw [indicator_of_notMem he]
  exact hb.2 θ hθ

def pairJump (γ : ℝ) (b : Kernel) (i j : Idx n) (x : Gas n) :=
  (angular.withDensity (fun u => ENNReal.ofReal (rate γ b (x i) (x j) u))).map (changePair i j x)

/-- Every ordered pair appears with the same multiplicity. -/
def jumps (n : ℕ) (γ : ℝ) (b : Kernel) (x : Gas n) :=
  ∑ e : Equiv.Perm (Idx n), pairJump γ b (e 0) (e 1) x

def pairCharge (γ : ℝ) (b : Kernel) (i j : Idx n) (f : Gas n → ℝ) (x : Gas n) :=
  ∫⁻ u, ENNReal.ofReal (rate γ b (x i) (x j) u) *
    diss (f (changePair i j x u)) (f x) ∂angular

lemma diss_measurable {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun x => diss (u x) (v x)) := by
  have h0 : Measurable (fun _ : X => (0 : ℝ)) := measurable_const
  unfold diss
  exact Measurable.ite (measurableSet_eq_fun hu hv) measurable_const
    (Measurable.ite ((measurableSet_eq_fun hu h0).union (measurableSet_eq_fun hv h0))
      measurable_const ((hu.sub hv).mul (hu.log.sub hv.log)).ennreal_ofReal)

private lemma slice_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (g : X → Y → Z) (hg : Measurable (Function.uncurry g)) (x : X) :
    Measurable (g x) := by
  have hx : Measurable (fun u : Y => (x,u)) := measurable_const.prodMk measurable_id
  exact hg.comp hx

lemma change_meas (i j : Idx n) (x : Gas n) : Measurable (changePair i j x) :=
  slice_left (changePair i j) (gas_change_meas i j) x

lemma rate_meas (i j : Idx n) (γ : ℝ) (hb : Angular b) (x : Gas n) :
    Measurable (fun u => ENNReal.ofReal (rate γ b (x i) (x j) u)) :=
  slice_left (fun (v : Gas n) u => ENNReal.ofReal (rate γ b (v i) (v j) u))
    (gas_rate_meas i j γ hb).ennreal_ofReal x

lemma charge_meas (γ : ℝ) (hb : Angular b) (hf : Measurable f) (i j : Idx n) :
    Measurable (pairCharge γ b i j f) := by
  let _ := angle_probability
  apply Measurable.lintegral_prod_right
  exact (gas_rate_meas i j γ hb).ennreal_ofReal.mul
    (diss_measurable (hf.comp (gas_change_meas i j)) (hf.comp measurable_fst))

lemma jumps_cost (γ : ℝ) (hb : Angular b) (hf : Measurable f) :
    localCost (jumps n γ b) f =
      fun x => ∑ e : Equiv.Perm (Idx n), pairCharge γ b (e 0) (e 1) f x := by
  funext x
  unfold localCost jumps
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl ?_
  intro e _
  have hr := rate_meas (e 0) (e 1) γ hb x
  have hg : Measurable (fun y => diss (f y) (f x)) := diss_measurable hf measurable_const
  have hh := change_meas (e 0) (e 1) x
  rw [pairJump,lintegral_map hg hh]
  exact lintegral_withDensity_eq_lintegral_mul angular hr (hg.comp hh)

lemma jumps_meas (γ : ℝ) (hb : Angular b) (hf : Measurable f) :
    Measurable (localCost (jumps n γ b) f) := by
  rw [jumps_cost γ hb hf]
  exact Finset.measurable_fun_sum _ (fun e _ => charge_meas γ hb hf _ _)

lemma jumps_nonneg (h : CollisionGeometry) (γ : ℝ) (b : Kernel) (hf : Density (πN n) f) :
    ∀ᵐ x ∂πN n, ∀ᵐ y ∂jumps n γ b x, 0 ≤ f y := by
  let _ := angle_probability
  have hi (e : Equiv.Perm (Idx n)) := Measure.ae_ae_of_ae_prod
    (both_gas_states h (e.injective.ne (show (0 : Idx n) ≠ 1 from Fin.zero_ne_one)) hf.nonneg)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  apply ae_finsetSum_measure_iff.mpr
  intro e _
  apply (ae_map_iff (change_meas _ _ x).aemeasurable
    (measurableSet_le measurable_const hf.meas)).mpr
  exact ((hx e).mono fun u hu => hu.2).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

end Shell

end KacRelaxation
