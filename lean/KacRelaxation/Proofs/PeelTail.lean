-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelSet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def high (L : ℝ) (i : Idx n) (v : Gas n) :=
  if L/3 ≤ ‖v i‖^2 then ‖v i‖^2 else 0

def excess (L : ℝ) (v : Gas n) := ∑ i, high L i v

lemma high_nonneg (L : ℝ) (i : Idx n) (v : Gas n) : 0 ≤ high L i v :=
  ite_nonneg (sq_nonneg _) le_rfl

lemma excess_nonneg (L : ℝ) (v : Gas n) : 0 ≤ excess L v :=
  Finset.sum_nonneg (fun _ _ => high_nonneg ..)

lemma high_meas (L : ℝ) (i : Idx n) : Measurable (high L i) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma load_le_excess (hL : 48 ≤ L) (v : Gas n) : load (fast L v) v ≤ excess L v := by
  have he : load (fast L v) v = ∑ i ∈ fast L v, high L i v := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (ite_eq_left (show L/3 ≤ ‖v i‖^2 by linarith [mem_fast.mp hi])).symm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => high_nonneg ..)

lemma weight_int {g w : Gas n → ℝ} (hi : Integrable g (πN n)) (hm : Measurable w)
    (hb : ∀ᵐ x ∂πN n, |w x| ≤ B) : Integrable (fun x => w x * g x) (πN n) := by
  refine (hi.norm.const_mul B).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul,Real.norm_eq_abs (w x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma load_piece_int (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    Integrable (fun v => load A v * piece L A f v) (πN n) := by
  let _ := gas_probability n
  refine weight_int (B:=3*Count n) (piece_box hf L A).integrable (load_meas A) ?_
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_nonneg (load_nonneg A v)]
  exact (load_le A v).trans_eq hv.1

lemma high_int (hf : Boxed f B) (L : ℝ) (i : Idx n) :
    Integrable (fun v => high L i v * f v) (πN n) := by
  let _ := gas_probability n
  refine weight_int (B:=3*Count n) hf.integrable (high_meas L i) ?_
  filter_upwards [gas_shell n] with v hv
  rw [abs_of_nonneg (high_nonneg _ _ _)]
  have hb := (load_le {i} v).trans_eq hv.1
  simp only [load,Finset.sum_singleton] at hb
  unfold high
  split
  · exact hb
  · exact (sq_nonneg _).trans hb

lemma perm_int {g : Gas n → ℝ} (hg : Measurable g) (e : Equiv.Perm (Idx n)) :
    (∫ v, g (v ∘ e) ∂πN n) = ∫ v, g v ∂πN n := by
  have hp := gas_permute e
  have he := integral_map (μ := πN n) hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm

lemma high_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ) (i : Idx n) :
    (∫ v, high L i v * f v ∂πN n) = tailEnergy (πN n) f (L/3) := by
  let e := Equiv.swap (0 : Idx n) i
  have hm : MeasurableSet {v : Gas n | L / 3 ≤ ‖v 0‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [tailEnergy,← integral_indicator hm]
  have he := perm_int ((high_meas L (0:Idx n)).mul hf.meas) e
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hs e] with v hv
    rw [Pi.mul_apply,hv]
    simp only [high,Function.comp_apply,e,Equiv.swap_apply_left]
  · apply integral_congr_ae
    filter_upwards with v
    simp only [Pi.mul_apply,Set.indicator,mem_ofPred_eq,high,ite_mul,zero_mul]

lemma excess_mean (hf : Boxed f B) (hs : Symmetric (πN n) f) (L : ℝ) :
    Integrable (fun v => excess L v * f v) (πN n) ∧
    (∫ v, excess L v * f v ∂πN n) = Count n * tailEnergy (πN n) f (L/3) := by
  simp only [excess,Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ => high_int hf L i,?_⟩
  rw [integral_finsetSum _ (fun i _ => high_int hf L i)]
  simp only [high_mean hf hs,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Count]

def budget (L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  max 0 (H (πN n) (piece L A f))

lemma piece_sum (hf : Boxed f (exp (K*Count n))) (hs : Symmetric (πN n) f)
    (hk : 0 ≤ K) (hL : 48 ≤ L) :
    H (πN n) f ≤ (∑ A, budget L f A) + K * (Count n * tailEnergy (πN n) f (L/3)) := by
  let _ := gas_probability n
  obtain ⟨hi,he⟩ := excess_mean hf hs L
  let u := fun (A : Finset (Idx n)) (v : Gas n) => piece L A f v * log (piece L A f v)
  have hu (A) : Integrable (u A) (πN n) := (piece_box hf L A).entropy
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum (fun A _ =>
    show (∫ v, u A v ∂πN n) ≤ budget L f A from le_max_right ..)) le_rfl)
  rw [← integral_finsetSum _ (fun A _ => hu A),← he,← integral_const_mul,
    ← integral_add (integrable_finsetSum _ (fun A _ => hu A)) (hi.const_mul _)]
  apply integral_mono hf.entropy ((integrable_finsetSum _ (fun A _ => hu A)).add (hi.const_mul _))
  intro v
  have hv := (hf.bound v).1
  have hx := excess_nonneg L v
  change f v * log (f v) ≤ (∑ A, u A v) + K * (excess L v * f v)
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases hg : load (fast L v) v ≤ Count n
    · have hm : v ∈ selected L (fast L v) := ⟨rfl,hg⟩
      simp only [u,piece,indicator_of_mem hm]
      exact le_add_of_nonneg_right (by positivity)
    have hm : v ∉ selected L (fast L v) := fun h => hg h.2
    simp only [u,piece,indicator_of_notMem hm,zero_mul,zero_add]
    rcases hv.eq_or_lt with h|h
    · simp [← h]
    have he' : Count n ≤ excess L v := (le_of_not_ge hg).trans (load_le_excess hL v)
    have hlog := (Real.log_le_iff_le_exp h).mpr (hf.bound v).2
    rw [← mul_assoc,mul_comm (f v)]
    exact mul_le_mul_of_nonneg_right (hlog.trans (mul_le_mul_of_nonneg_left he' hk)) hv
  · intro A _ ha
    have hm : v ∉ selected L A := fun h => ha h.1.symm
    simp [u,piece,indicator_of_notMem hm]
  · simp

end KacRelaxation.Peel
