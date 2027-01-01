-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneAngular
public import KacRelaxation.Proofs.PruneResult
public import KacRelaxation.Proofs.FixedEven

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ} {γ a m ε : ℝ} {b : Kernel} {u : Gas n → ℝ}

/-- Square of a difference. -/
def gapSq (u : Gas n → ℝ) (x z : Gas n) : ℝ≥0∞ := ENNReal.ofReal ((u x-u z)^2)

lemma gapSq_meas (hu : Measurable u) : Measurable (Function.uncurry (gapSq u)) := by
  have h1 : Measurable fun p : Gas n × Gas n => u p.1 := hu.comp measurable_fst
  have h2 : Measurable fun p : Gas n × Gas n => u p.2 := hu.comp measurable_snd
  exact ((h1.sub h2).pow_const 2).ennreal_ofReal

lemma gapSq_split (u : Gas n → ℝ) (x y z : Gas n) : gapSq u x z ≤ 2*gapSq u x y+2*gapSq u y z := by
  unfold gapSq
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((u x-u y)-(u y-u z))])

/-- States in which the two velocities of the pair differ by at least ε. -/
def apart (ε : ℝ) (e : Label n) : Set (Gas n) := {x | ε ≤ ‖x (e 0)-x (e 1)‖}

lemma apart_meas (ε : ℝ) (e : Label n) : MeasurableSet (apart ε e) :=
  measurableSet_le measurable_const (by fun_prop)

/-- Mean square change of a function when one pair gets a new uniform direction. -/
def turnCost (ε : ℝ) (e : Label n) (u : Gas n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (apart ε e).indicator (fun x => ∫⁻ s, gapSq u x (changePair (e 0) (e 1) x s) ∂angular) x ∂πN n

/-- Mean of a function at the end of a sequence of such steps. The walk stops when a pair is too close. -/
def walk (ε : ℝ) : List (Label n) → (Gas n → ℝ≥0∞) → Gas n → ℝ≥0∞
  | [], h => h
  | e::w, h => (apart ε e).indicator fun x => ∫⁻ s, walk ε w h (changePair (e 0) (e 1) x s) ∂angular

lemma walk_meas (ε : ℝ) (w : List (Label n)) {G : Gas n → Gas n → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    Measurable fun p : Gas n × Gas n => walk ε w (G p.1) p.2 := by
  have _ := angle_probability
  induction w with
  | nil => exact hG
  | cons e w ih =>
    have a1 : Measurable fun q : (Gas n × Gas n) × V => (q.1.2,q.2) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have a0 : Measurable fun q : Gas n × V => changePair (e 0) (e 1) q.1 q.2 := gas_change_meas (e 0) (e 1)
    have a2 := a0.comp a1
    have a3 : Measurable fun q : (Gas n × Gas n) × V => q.1.1 := measurable_fst.comp measurable_fst
    have h1 := a3.prodMk a2
    have h2 := (ih.comp h1).lintegral_prod_right' (ν:=angular)
    exact h2.indicator (measurable_snd (apart_meas ε e))

lemma walk_split (ε : ℝ) (w : List (Label n)) {g h : Gas n → ℝ≥0∞} {c : ℝ≥0∞} (hh : ∀ z, g z ≤ c+2*h z) (x : Gas n) :
    walk ε w g x ≤ c+2*walk ε w h x := by
  have _ := angle_probability
  induction w generalizing x with
  | nil => exact hh x
  | cons e w ih =>
    by_cases hx : x ∈ apart ε e
    · simp only [walk,indicator_of_mem hx]
      refine (lintegral_mono fun s => ih _).trans ?_
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul' _ _ (by norm_num)]
    · simp only [walk,indicator_of_notMem hx]
      exact zero_le

/-- The mean square change along the walk is controlled by the changes in the single steps. -/
theorem walk_cost (h : CollisionGeometry) (ε : ℝ) (hu : Measurable u) (w : List (Label n)) :
    (∫⁻ x, walk ε w (gapSq u x) x ∂πN n) ≤ 2^w.length*(w.map fun e => turnCost ε e u).sum := by
  have _ := angle_probability
  induction w with
  | nil =>
    refine (lintegral_congr fun x => ?_).trans_le (lintegral_zero.trans_le zero_le)
    simp only [walk,gapSq,sub_self]
    norm_num
  | cons e w ih =>
    have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
    have hG : Measurable fun y : Gas n => walk ε w (gapSq u y) y :=
      (walk_meas ε w (gapSq_meas hu)).comp (measurable_id.prodMk measurable_id)
    have hp : Measurable fun q : Gas n × V => gapSq u q.1 (changePair (e 0) (e 1) q.1 q.2) :=
      (gapSq_meas hu).comp (measurable_fst.prodMk (gas_change_meas (e 0) (e 1)))
    have h1 (x : Gas n) : walk ε (e::w) (gapSq u x) x ≤
        2*(apart ε e).indicator (fun x => ∫⁻ s, gapSq u x (changePair (e 0) (e 1) x s) ∂angular) x+
          2*∫⁻ s, walk ε w (gapSq u (changePair (e 0) (e 1) x s)) (changePair (e 0) (e 1) x s) ∂angular := by
      by_cases hx : x ∈ apart ε e
      · simp only [walk,indicator_of_mem hx]
        refine (lintegral_mono fun s => walk_split ε w (gapSq_split u x (changePair (e 0) (e 1) x s)) _).trans ?_
        have hs : Measurable fun s : V => 2*gapSq u x (changePair (e 0) (e 1) x s) :=
          (hp.comp (measurable_const.prodMk measurable_id)).const_mul 2
        rw [lintegral_add_left hs,lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
      · simp only [walk,indicator_of_notMem hx]
        exact zero_le
    have hm : Measurable fun x : Gas n => 2*(apart ε e).indicator (fun x =>
        ∫⁻ s, gapSq u x (changePair (e 0) (e 1) x s) ∂angular) x :=
      ((hp.lintegral_prod_right' (ν:=angular)).indicator (apart_meas ε e)).const_mul 2
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left hm,lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num),
      ← h.uniform n (e 0) (e 1) he _ hG,List.map_cons,List.sum_cons,List.length_cons,pow_succ',mul_add]
    have h2 : (1:ℝ≥0∞) ≤ 2^w.length := one_le_pow₀ (by norm_num)
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le h2)
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl ih

end KacRelaxation.Shell
