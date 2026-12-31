-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellWeight

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tell

open Peel
open Sphere (Boxed)
open Tightening (eta)
variable {n k : ℕ} {a B d C : ℝ} {f : Gas n → ℝ} {T : Finset (Idx n)}
  {r : Frame T k} {ν : Measure (Data T)}

open Classical in
/-- The weight of a told set with little energy, as a function of the told velocities. -/
def shareData (a : ℝ) (T : Finset (Idx n)) (x : Data T) : ℝ :=
  if observed x ≤ Count n then toldData a T x else 0

lemma observed_meas (T : Finset (Idx n)) : Measurable (observed (A:=T)) := by
  unfold observed; fun_prop

lemma shareData_meas (a : ℝ) (T : Finset (Idx n)) : Measurable (shareData a T) := by
  classical
  unfold shareData
  exact Measurable.ite (measurableSet_le (observed_meas T) measurable_const)
    (toldData_meas a T) measurable_const

lemma shareData_eq (a : ℝ) (hT : 16*T.card ≤ n+2) {v : Gas n} (hv : energy v = 3*Count n) :
    shareData a T (readout T v) = share a T v := by
  classical
  unfold shareData share good
  rw [observed_readout,toldData_eq a T hv]
  simp only [hT,true_and]

lemma shareData_bound (ha : 0 ≤ a) (x : Data T) : 0 ≤ shareData a T x ∧ shareData a T x ≤ 1 := by
  classical
  unfold shareData
  split
  · rename_i h
    have h1 : 0 ≤ ∏ i, chance a (x i) := Finset.prod_nonneg fun _ _ => chance_nonneg ha _
    have h2 : (∏ i, chance a (x i)) ≤ 1 := by
      refine (Finset.prod_induction (fun i => chance a (x i)) (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
        (fun p q hp hq => ⟨mul_nonneg hp.1 hq.1,?_⟩) ⟨zero_le_one,le_rfl⟩
        fun i _ => ⟨chance_nonneg ha _,chance_le_one a _⟩).2
      nlinarith [hp.1,hp.2,hq.1,hq.2]
    have h3 : exp (-a*(3*Count n - observed x)) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ Count n := by unfold Count; positivity
      nlinarith)
    exact ⟨mul_nonneg h1 (exp_pos _).le,by unfold toldData; nlinarith [exp_pos (-a*(3*Count n - observed x))]⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- A function of the told velocities times another function, on the sphere. -/
lemma formula_product (hp : Polar r ν) {φ : Data T → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) {g : Gas n → ℝ} (hg : Measurable g) (hi : Integrable g (πN n)) :
    Integrable (fun x => φ x * avg r g x) ν ∧
      (∫ v, φ (readout T v) * g v ∂πN n) = ∫ x, φ x * avg r g x ∂ν := by
  have hm : Measurable (fun v => φ (readout T v)) := hφ.comp (readout_meas T)
  have hi' : Integrable (fun v => φ (readout T v) * g v) (πN n) :=
    weight_int hi hm (ae_of_all _ fun v => hM _)
  obtain ⟨h1,h2⟩ := hp.formula (fun v => φ (readout T v) * g v) (hm.mul hg) hi'
  have he : avg r (fun v => φ (readout T v) * g v) = fun x => φ x * avg r g x := by
    funext x
    unfold avg
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [r.read_fill])
  rw [he] at h1 h2
  exact ⟨h1,h2⟩

lemma weight_two (v : Gas n) : weight 2 v = 1 + tripleEnergy v := by
  unfold weight
  rw [show (2:ℝ)/2 = 1 by norm_num,rpow_one]

lemma triple_nonneg (v : Gas n) : 0 ≤ tripleEnergy v := by
  unfold tripleEnergy; dsimp only; positivity

/-- Entropy of the untold velocities, in terms of their triples. -/
theorem portion_split (ht : TripleLaw) (hC : 1 ≤ C) (hw : Homogeneous C) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hp : Polar r ν) (hT : 16*T.card ≤ n+2) (ha : 0 ≤ a) (hf : Boxed f B) (hs : invariant f) :
    portion a f T ≤ (∫ v, share a T v * eta (avg r f (readout T v)) ∂πN n) +
      4*C*Count n*∫ v, share a T v * (weight 2 v * gap f v) ∂πN n := by
  let _ := gas_probability n
  let _ := gas_probability k
  have hν := hp.probability
  have hshell : ∀ᵐ v ∂πN n, shareData a T (readout T v) = share a T v :=
    (gas_shell n).mono fun v hv => shareData_eq a hT hv.1
  have hM (x : Data T) : |shareData a T x| ≤ 1 := by
    rw [abs_of_nonneg (shareData_bound ha x).1]; exact (shareData_bound ha x).2
  have hsm := shareData_meas a T
  have hηf : Measurable (fun v => eta (f v)) := eta_meas.comp hf.meas
  have hηi := eta_int (n:=n) hf
  have havg : Measurable (avg r f) := r.avg_meas hf.meas
  have hAv (x : Data T) : avg r f x ∈ Icc 0 B := (hf.precomp (r.fill_meas x)).mean
  have hBa : Boxed (fun v => avg r f (readout T v)) B :=
    ⟨havg.comp (readout_meas T),fun v => hAv _⟩
  have hm : Measurable (fun v : Gas n => weight 2 v * gap f v) := by
    have : Measurable (weight 2 (n:=n)) := by unfold weight tripleEnergy; fun_prop
    exact this.mul (gap_meas hf)
  have hgi := weighted_gap_int ht hn (show (0:ℝ) ≤ 2 by norm_num) hf
  obtain ⟨i1,e1⟩ := formula_product hp hsm hM hηf hηi
  obtain ⟨i2,e2⟩ := formula_product hp hsm hM (g:=fun v => eta (avg r f (readout T v)))
    (eta_meas.comp hBa.meas) (eta_int hBa)
  obtain ⟨i3,e3⟩ := formula_product hp hsm hM hm hgi
  have c1 : portion a f T = ∫ x, shareData a T x * avg r (fun v => eta (f v)) x ∂ν := by
    rw [← e1]
    exact integral_congr_ae (hshell.mono fun v hv => by dsimp only; rw [hv])
  have c2 : (∫ v, share a T v * eta (avg r f (readout T v)) ∂πN n) =
      ∫ x, shareData a T x * avg r (fun v => eta (avg r f (readout T v))) x ∂ν := by
    rw [← e2]
    exact integral_congr_ae (hshell.mono fun v hv => by dsimp only; rw [hv])
  have c3 : (∫ v, share a T v * (weight 2 v * gap f v) ∂πN n) =
      ∫ x, shareData a T x * avg r (fun v => weight 2 v * gap f v) x ∂ν := by
    rw [← e3]
    exact integral_congr_ae (hshell.mono fun v hv => by dsimp only; rw [hv])
  rw [c1,c2,c3,← integral_const_mul,← integral_add i2 (i3.const_mul _)]
  refine integral_mono i1 (i2.add (i3.const_mul _)) fun x => ?_
  dsimp only [Pi.add_apply]
  by_cases hx : observed x ≤ Count n
  swap
  · have : shareData a T x = 0 := by unfold shareData; rw [ite_eq_right hx]
    rw [this]; simp
  have hvar := variance_lower r hT hx
  have hv0 : 0 ≤ variance k x := by linarith
  let g := fun y => f (fill r x y)
  have hg : Boxed g B := hf.precomp (r.fill_meas x)
  have hgs : invariant g := fun e y => by
    change f (fill r x (y ∘ e)) = f (fill r x y)
    rw [r.fill_perm,hs]
  have h1 : avg r (fun v => eta (f v)) x = rawEntropy (πN k) g + eta (avg r f x) := by
    have j1 : Integrable (fun y => g y * log (g y) - g y) (πN k) := hg.entropy.sub hg.integrable
    change (∫ y, (g y * log (g y) - g y + 1) ∂πN k) = _
    rw [integral_add j1 (integrable_const 1),integral_sub hg.entropy hg.integrable]
    unfold rawEntropy H eta
    change _ = _ + ((∫ y, g y ∂πN k) * log (∫ y, g y ∂πN k) - (∫ y, g y ∂πN k) + 1)
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
    ring
  have h2 : avg r (fun v => eta (avg r f (readout T v))) x = eta (avg r f x) := by
    change (∫ y, eta (avg r f (readout T (fill r x y))) ∂πN k) = _
    simp only [r.read_fill,integral_const,probReal_univ,one_smul]
  have h3 : rawEntropy (πN k) g ≤ 4*C*Count n*avg r (fun v => weight 2 v * gap f v) x := by
    have b1 := hw hk hg hgs
    have b2 : (∫ y, weight 2 y * gap g y ∂πN k) ≤ 4*avg r (fun v => weight 2 v * gap f v) x := by
      have hj := weighted_gap_int ht hk (show (0:ℝ) ≤ 2 by norm_num) hg
      have he (y : Gas k) : weight 2 (fill r x y) * gap f (fill r x y) =
          (1+variance k x*tripleEnergy y) * gap g y := by
        rw [weight_two,r.energy_fill hv0,← r.gap_fill hv0]
      unfold avg
      simp only [he]
      rw [← integral_const_mul]
      have hv1 : 0 ≤ variance k x := hv0
      have hj2 : Integrable (fun y : Gas k => (1+variance k x*tripleEnergy y) * gap g y) (πN k) := by
        have h0 := weighted_gap_int ht hk (show (0:ℝ) ≤ 0 by norm_num) hg
        have e (y : Gas k) : (1+variance k x*tripleEnergy y) * gap g y =
            variance k x*(weight 2 y * gap g y) + (1-variance k x)*(weight 0 y * gap g y) := by
          rw [weight_two]
          have : weight 0 y = 1 := by unfold weight; rw [zero_div,rpow_zero]
          rw [this]; ring
        simp only [e]
        exact (hj.const_mul _).add (h0.const_mul _)
      refine integral_mono hj (hj2.const_mul 4) fun y => ?_
      dsimp only
      have hgn := gap_nonneg hg y
      rw [weight_two,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hgn
      have := mul_le_mul_of_nonneg_right hvar (triple_nonneg y)
      linarith
    have hsize : Count k ≤ Count n := by linarith [r.count,Nat.cast_nonneg (α:=ℝ) T.card]
    have hpos : 0 ≤ ∫ y, weight 2 y * gap g y ∂πN k := integral_nonneg fun y =>
      mul_nonneg (weight_pos _ _).le (gap_nonneg hg y)
    have hk0 : 0 ≤ Count k := by unfold Count; positivity
    have hC0 : 0 ≤ C := by linarith
    calc _ ≤ C*Count k*(∫ y, weight 2 y * gap g y ∂πN k) := b1
      _ ≤ C*Count n*(4*avg r (fun v => weight 2 v * gap f v) x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsize hC0) b2 hpos (by positivity)
      _ = _ := by ring
  rw [h1,h2]
  have := mul_le_mul_of_nonneg_left h3 (shareData_bound ha x).1
  linarith

end KacRelaxation.Tell
