-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.KernelMaster
public import KacRelaxation.Proofs.GasBounds
public import KacRelaxation.Proofs.CollisionAngle
public import KacRelaxation.Proofs.RelaxKernel

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening

variable {n : ℕ} {γ q c : ℝ} {b : KacRelaxation.Kernel} {φ : Gas n → ℝ} {M : ℝ}

/-- All collisions out of one state, weighted with c times their rate. -/
def hits (γ : ℝ) (b : KacRelaxation.Kernel) (c : ℝ) (x : Gas n) : Measure (Gas n) :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (angular.withDensity fun u => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)).map (changePair i j x)

lemma weight_meas (hb : Angular b) (c : ℝ) (i j : Idx n) :
    Measurable fun z : Gas n × V => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (z.1 i) (z.1 j) z.2) :=
  (gas_rate_meas i j γ hb).ennreal_ofReal.const_mul _

/-- A weighted image of a law, for abstract spaces. -/
lemma image_lintegral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) {W : Y → ℝ≥0∞} {T : Y → X}
    {g : X → ℝ≥0∞} (hW : Measurable W) (hT : Measurable T) (hg : Measurable g) :
    ∫⁻ x, g x ∂(ν.withDensity W).map T = ∫⁻ u, W u*g (T u) ∂ν := by
  rw [lintegral_map hg hT]
  exact lintegral_withDensity_eq_lintegral_mul ν hW (hg.comp hT)

lemma slice_meas {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {f : X × Y → Z}
    (hf : Measurable f) (x : X) : Measurable fun y => f (x,y) := hf.comp measurable_prodMk_left

lemma hits_lintegral (hb : Angular b) (c : ℝ) {g : Gas n → ℝ≥0∞} (hg : Measurable g) (x : Gas n) :
    ∫⁻ y, g y ∂hits γ b c x = ∑ i, ∑ j ∈ Finset.Ioi i,
      ∫⁻ u, ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)*g (changePair i j x u) ∂angular := by
  have h1 (i j : Idx n) : Measurable (changePair i j x) := slice_meas (gas_change_meas i j) x
  have h2 (i j : Idx n) : Measurable fun u => ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u) :=
    slice_meas (weight_meas hb c i j) x
  unfold hits
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun j _ => image_lintegral angular (h2 i j) (h1 i j) hg

lemma hits_meas (hb : Angular b) (c : ℝ) {g : Gas n → Gas n → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun x => ∫⁻ y, g x y ∂hits γ b c x := by
  let _ := angle_probability
  have h1 (x : Gas n) : Measurable (g x) := hg.comp measurable_prodMk_left
  simp only [hits_lintegral hb c (h1 _)]
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact Measurable.lintegral_prod_right' (f:=fun z : Gas n × V =>
    ENNReal.ofReal c*ENNReal.ofReal (rate γ b (z.1 i) (z.1 j) z.2)*g z.1 (changePair i j z.1 z.2))
    ((weight_meas hb c i j).mul (hg.comp (measurable_fst.prodMk (gas_change_meas i j))))

lemma hits_total_meas (hb : Angular b) (c : ℝ) : Measurable fun x : Gas n => hits γ b c x univ := by
  have h := hits_meas (γ:=γ) hb c (g:=fun (_ _ : Gas n) => 1) measurable_const
  simpa only [lintegral_one] using h

/-- One step: a collision, or nothing. If the rates are too large for c, nothing happens. -/
def collisionLaw (γ : ℝ) (b : KacRelaxation.Kernel) (c : ℝ) (x : Gas n) : Measure (Gas n) :=
  open Classical in if hits γ b c x univ ≤ 1 then hits γ b c x+(1-hits γ b c x univ) • Measure.dirac x
    else Measure.dirac x

lemma collisionLaw_of (x : Gas n) (hx : hits γ b c x univ ≤ 1) :
    collisionLaw γ b c x = hits γ b c x+(1-hits γ b c x univ) • Measure.dirac x := by
  unfold collisionLaw
  rw [ite_eq_left hx]

lemma collisionLaw_meas (hb : Angular b) (c : ℝ) : Measurable (collisionLaw (n:=n) γ b c) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h1 : Measurable fun x : Gas n => hits γ b c x s := by
    have h := hits_meas (γ:=γ) hb c (g:=fun (_ : Gas n) y => s.indicator 1 y)
      ((measurable_one.indicator hs).comp measurable_snd)
    simpa only [lintegral_indicator_one hs] using h
  have h2 := hits_total_meas (n:=n) (γ:=γ) hb c
  have h3 : Measurable fun x : Gas n => s.indicator (1 : Gas n → ℝ≥0∞) x := measurable_one.indicator hs
  have e : (fun x : Gas n => collisionLaw γ b c x s) = fun x => open Classical in
      if hits γ b c x univ ≤ 1 then hits γ b c x s+(1-hits γ b c x univ)*s.indicator 1 x else s.indicator 1 x := by
    funext x
    unfold collisionLaw
    split_ifs
    · rw [add_apply,smul_apply,Measure.dirac_apply' _ hs,smul_eq_mul]
    · rw [Measure.dirac_apply' _ hs]
  rw [e]
  exact Measurable.ite (measurableSet_le h2 measurable_const) (h1.add ((measurable_const.sub h2).mul h3)) h3

/-- The collision kernel. -/
def collisionKernel (hb : Angular b) (c : ℝ) (n : ℕ) : ProbabilityTheory.Kernel (Gas n) (Gas n) :=
  ⟨collisionLaw γ b c,collisionLaw_meas hb c⟩

instance (hb : Angular b) (c : ℝ) (n : ℕ) : IsMarkovKernel (collisionKernel (γ:=γ) hb c n) := ⟨fun x => ⟨by
  change collisionLaw γ b c x univ = 1
  unfold collisionLaw
  split_ifs with h
  · rw [add_apply,smul_apply,measure_univ (μ:=Measure.dirac x),smul_eq_mul,mul_one]
    exact add_tsub_cancel_of_le h
  · exact measure_univ⟩⟩

/-- The collisions of one pair are symmetric in time. -/
lemma pair_swap (hb : Angular b) (c : ℝ) {i j : Idx n} (hij : i ≠ j) {g : Gas n → Gas n → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x, ∫⁻ u, ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)*g x (changePair i j x u) ∂angular ∂πN n =
    ∫⁻ x, ∫⁻ u, ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)*g (changePair i j x u) x ∂angular ∂πN n := by
  have h := gas_balance Fast.collision_geometry n i j hij γ b hb g hg
  unfold flow at h
  simp only [mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [h]

/-- Detailed balance of the collision kernel with the uniform law, if the rates fit almost everywhere. -/
theorem collision_balanced (hb : Angular b) (c : ℝ) (n : ℕ) (hc : ∀ᵐ x ∂πN n, hits γ b c x univ ≤ 1) :
    Balanced (πN n) (collisionKernel (γ:=γ) hb c n) := by
  let _ := gas_probability n
  let _ := angle_probability
  have key (g : Gas n → Gas n → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
      ∫⁻ x, ∫⁻ y, g x y ∂collisionKernel (γ:=γ) hb c n x ∂πN n =
        (∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ x, ∫⁻ u, ENNReal.ofReal c*ENNReal.ofReal (rate γ b (x i) (x j) u)*
          g x (changePair i j x u) ∂angular ∂πN n)+∫⁻ x, (1-hits γ b c x univ)*g x x ∂πN n := by
    have h1 (x : Gas n) : Measurable (g x) := hg.comp measurable_prodMk_left
    have h2 : ∫⁻ x, ∫⁻ y, g x y ∂collisionKernel (γ:=γ) hb c n x ∂πN n =
        ∫⁻ x, (∫⁻ y, g x y ∂hits γ b c x)+(1-hits γ b c x univ)*g x x ∂πN n := by
      refine lintegral_congr_ae (hc.mono fun x hx => ?_)
      change ∫⁻ y, g x y ∂collisionLaw γ b c x = _
      rw [collisionLaw_of x hx,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac' _ (h1 x),smul_eq_mul]
    rw [h2,lintegral_add_left (hits_meas hb c hg)]
    congr 1
    simp only [hits_lintegral hb c (h1 _)]
    have h3 (i j : Idx n) : Measurable fun x : Gas n => ∫⁻ u, ENNReal.ofReal c*
        ENNReal.ofReal (rate γ b (x i) (x j) u)*g x (changePair i j x u) ∂angular :=
      Measurable.lintegral_prod_right' (f:=fun z : Gas n × V =>
        ENNReal.ofReal c*ENNReal.ofReal (rate γ b (z.1 i) (z.1 j) z.2)*g z.1 (changePair i j z.1 z.2))
        ((weight_meas hb c i j).mul (hg.comp (measurable_fst.prodMk (gas_change_meas i j))))
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => h3 i j]
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => h3 i j
  unfold Balanced
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg' : Measurable fun p : Gas n × Gas n => g p.swap := hg.comp measurable_swap
  rw [lintegral_map hg measurable_swap,Measure.lintegral_compProd hg',Measure.lintegral_compProd hg]
  have a1 := key (fun x y => g (y,x)) (hg.comp measurable_swap)
  have a2 := key (fun x y => g (x,y)) hg
  refine a1.trans (Eq.trans ?_ a2.symm)
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact (pair_swap hb c (Finset.mem_Ioi.mp hj).ne (g:=fun x y => g (x,y)) hg).symm

end KacRelaxation.Relax
