-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelMask

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

lemma average_int (ht : TripleLaw) (hn : 2 ≤ n) (hm : Measurable f)
    (hi : Integrable f (πN n)) :
    Integrable (average f) (πN n) ∧ (∫ v, average f v ∂πN n) = ∫ v, f v ∂πN n := by
  let _ := gas_probability n
  have h := ht n hn f hm hi
  exact ⟨integrable_condExp.congr h, (integral_congr_ae h.symm).trans
    (integral_condExp (outside_le n))⟩

lemma weighted_gap_int (ht : TripleLaw) (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hf : Boxed f B) :
    Integrable (fun v => weight γ v * gap f v) (πN n) := by
  let _ := gas_probability n
  obtain ⟨hi,_⟩ := average_int ht hn hf.meas hf.integrable
  have hm : Measurable (average f) := by
    let _ := gas_probability 1
    exact ((hf.meas.comp (redraw_meas n)).stronglyMeasurable.integral_prod_right'
      (ν := πN 1)).measurable
  have ha : Boxed (average f) B :=
    ⟨hm,fun v => by let _ := gas_probability 1; exact (orbit_box hf v).mean⟩
  have he := (average_int ht hn (f:=fun z => f z * log (f z))
    (hf.meas.mul hf.meas.log) hf.entropy).1
  have hi' : Integrable (gap f) (πN n) := he.sub ha.entropy
  refine weight_int (B:=(1 + 36 * Count n)^(γ/2)) hi' ?_ ?_
  · unfold weight tripleEnergy
    fun_prop
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_pos (weight_pos _ _)]
  obtain ⟨hp,hb,_⟩ := four_shell v hv.1 hv.2
  exact rpow_le_rpow (by linarith) (by linarith) (by linarith)

lemma gap_cost (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f B) (hd : Density (πN n) f) (hγ : 0 ≤ γ) :
    (∫ v, weight γ v * gap f v ∂πN n) = tripleCost γ f := by
  rw [field_cost (exterior_energy hn) hq hd ⟨B,ae_of_all _ (fun z => (hf.bound z).2)⟩ hγ]
  apply integral_congr_ae
  filter_upwards [gap_eq ht hn hf] with v hv
  rw [hv]
  rfl

def large (n : ℕ) (L : ℝ) : Set (Gas n) := {v | L < tripleSq v}

lemma large_meas (n : ℕ) (L : ℝ) : MeasurableSet (large n L) :=
  (isOpen_lt continuous_const (show Continuous (tripleSq (n:=n)) by unfold tripleSq; fun_prop)).measurableSet

lemma large_point (hL : 48 ≤ L) (v : Gas n) :
    (large n L).indicator (fun _ => (1:ℝ)) v ≤
      3 / L * (high L 0 v + high L 1 v + high L 2 v) := by
  have h0 : 0 < L := by linarith
  by_cases hv : v ∈ large n L
  · rw [indicator_of_mem hv,div_mul_eq_mul_div,le_div_iff₀ h0]
    change L < ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 at hv
    unfold high
    split_ifs <;> linarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖,sq_nonneg ‖v 2‖]
  rw [indicator_of_notMem hv]
  exact mul_nonneg (by positivity) (add_nonneg
    (add_nonneg (high_nonneg ..) (high_nonneg ..)) (high_nonneg ..))

lemma large_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    (∫ v, (large n L).indicator f v ∂πN n) ≤ 9/L * tailEnergy (πN n) f (L/3) := by
  let _ := gas_probability n
  have hi := high_int hf L
  let g := fun i (v : Gas n) => high L i v * f v
  have hu : Integrable (fun v => g 0 v + g 1 v + g 2 v) (πN n) :=
    ((hi 0).add (hi 1)).add (hi 2)
  refine (integral_mono (hf.integrable.indicator (large_meas n L)) (hu.const_mul (3/L)) ?_).trans ?_
  · intro v
    have h := mul_le_mul_of_nonneg_right (large_point hL v) (hf.bound v).1
    by_cases hv : v ∈ large n L <;> simpa [hv,mul_assoc,add_mul,g] using h
  · unfold g
    have h01 : Integrable (fun v => high L 0 v * f v + high L 1 v * f v) (πN n) :=
      (hi 0).add (hi 1)
    rw [integral_const_mul,integral_add h01 (hi 2),
      integral_add (hi 0) (hi 1)]
    simp only [high_mean hf hs]
    exact le_of_eq (by ring)

lemma charge_integral (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f B) (hd : Density (πN n) f) (hs : Symmetric (πN n) f)
    (hγ : 0 ≤ γ) (hL : 48 ≤ L) :
    Integrable (charge γ L f) (πN n) ∧
    (∫ v, charge γ L f v ∂πN n) ≤ tripleCost γ f +
      (4*L)^(γ/2) * (9/L * tailEnergy (πN n) f (L/3)) := by
  let _ := gas_probability n
  let S := large n L
  have hm := large_meas n L
  obtain ⟨hi,he⟩ := average_int ht hn (hf.meas.indicator hm) (hf.integrable.indicator hm)
  have heq : charge γ L f = fun v =>
      weight γ v * gap f v + (4*L)^(γ/2) * average (S.indicator f) v := by
    funext v
    unfold charge average
    congr 2
    by_cases h : L < tripleSq v
    · rw [ite_eq_left h]
      apply integral_congr_ae
      filter_upwards [redraw_energy hn v] with y hy
      exact (indicator_of_mem (show redraw v y ∈ S from lt_of_lt_of_eq h hy.2.symm) f).symm
    rw [ite_eq_right h]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [redraw_energy hn v] with y hy
    have hz : redraw v y ∉ S := fun hh => h (lt_of_lt_of_eq hh hy.2)
    rw [indicator_of_notMem hz,Pi.zero_apply]
  rw [heq]
  have hj := weighted_gap_int ht hn hγ hf
  refine ⟨hj.add (hi.const_mul _),?_⟩
  rw [integral_add hj (hi.const_mul _),integral_const_mul,gap_cost ht hq hn hf hd hγ,he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (large_mean hf hs hL)
    (rpow_nonneg (by linarith) _))

def slow (γ L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  if eligible A then ∫ v, weight γ v * gap (piece L A f) v ∂πN n else 0

lemma slow_nonneg (hf : Boxed f B) (γ L : ℝ) (A : Finset (Idx n)) :
    0 ≤ slow γ L f A :=
  ite_nonneg (integral_nonneg fun v => mul_nonneg (weight_pos _ _).le
    (gap_nonneg (piece_box hf L A) v)) le_rfl

theorem slow_sum (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f B) (hd : Density (πN n) f) (hs : Symmetric (πN n) f)
    (hγ : 0 ≤ γ) (hL : 48 ≤ L) :
    (∑ A, slow γ L f A) ≤ tripleCost γ f +
      (4*L)^(γ/2) * (9/L * tailEnergy (πN n) f (L/3)) := by
  obtain ⟨hc,hc'⟩ := charge_integral ht hq hn hf hd hs hγ hL
  let g := fun A (v : Gas n) => if eligible A then weight γ v * gap (piece L A f) v else 0
  have hi (A) : Integrable (g A) (πN n) := by
    by_cases h : eligible A
    · simpa only [g,ite_eq_left h] using weighted_gap_int ht hn hγ (piece_box hf L A)
    · simp [g,h]
  have he (A) : slow γ L f A = ∫ v, g A v ∂πN n := by
    by_cases h : eligible A <;> simp [slow,g,h]
  simp only [he]
  rw [← integral_finsetSum _ (fun A _ => hi A)]
  exact (integral_mono (integrable_finsetSum _ (fun A _ => hi A))
    hc (sum_charge hn hγ hf hL)).trans hc'

end KacRelaxation.Peel
