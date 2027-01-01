-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

section general
variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  {μ ν ρ : Measure E} {c : ℝ≥0∞}

/-- Law of the sum of k independent copies. -/
def cpow (μ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | k+1 => μ ∗ cpow μ k

instance cpow_probability [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (cpow μ k) := by
  induction k with
  | zero => unfold cpow; infer_instance
  | succ k ih => unfold cpow; infer_instance

lemma cconv_le [SFinite ρ] (h : μ ≤ c • ν) : μ ∗ ρ ≤ c • (ν ∗ ρ) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    Measure.lintegral_conv hm,Measure.lintegral_conv hm]
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

lemma cconv_left [SFinite μ] [SFinite ν] [SFinite ρ] : μ ∗ (ν ∗ ρ) = ν ∗ (μ ∗ ρ) := by
  rw [← Measure.conv_assoc,Measure.conv_comm μ ν,Measure.conv_assoc]

lemma cpow_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    cpow (μ ∗ ν) k = cpow μ k ∗ cpow ν k := by
  induction k with
  | zero => simp only [cpow]; rw [Measure.dirac_zero_conv]
  | succ k ih =>
    simp only [cpow]
    rw [ih,Measure.conv_assoc,Measure.conv_assoc,cconv_left (μ:=ν)]

end general

/-- The uniform law on the unit interval. -/
def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)
def half : Measure ℝ := (2:ℝ≥0∞) • volume.restrict (Ico 0 (1/2))
def coin : Measure ℝ := (2⁻¹:ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (1/2))

instance : IsProbabilityMeasure unitLaw := ⟨by
  unfold unitLaw
  rw [Measure.restrict_apply_univ,Real.volume_Ico]; norm_num⟩

instance : IsProbabilityMeasure half := ⟨by
  unfold half
  rw [smul_apply,Measure.restrict_apply_univ,Real.volume_Ico,smul_eq_mul,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

instance : IsProbabilityMeasure coin := ⟨by
  unfold coin
  rw [smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul,one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

lemma shift_half {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a : ℝ) :
    ∫⁻ x in Ico 0 (1/2), f (x+a) = ∫⁻ x in Ico a (a+1/2), f x := by
  have h := (measurePreserving_add_right volume a).setLIntegral_comp_preimage
    (measurableSet_Ico (a:=a) (b:=a+1/2)) hf
  rw [← h]
  congr 2
  ext x
  simp only [mem_preimage,mem_Ico]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

lemma coin_integral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂coin = 2⁻¹*(f 0 + f (1/2)) := by
  unfold coin
  rw [lintegral_smul_measure,lintegral_add_measure,lintegral_dirac' _ hf,lintegral_dirac' _ hf,smul_eq_mul]

lemma unit_split : unitLaw = half ∗ coin := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_conv hf]
  have h1 (x : ℝ) : ∫⁻ y, f (x+y) ∂coin = 2⁻¹*(f (x+0) + f (x+1/2)) :=
    coin_integral _ (hf.comp (measurable_const_add x))
  simp_rw [h1]
  have hm (a : ℝ) : Measurable fun x => f (x+a) := hf.comp (measurable_add_const a)
  unfold half unitLaw
  have hs : Measurable fun x => f (x+0) + f (x+1/2) := (hm 0).add (hm _)
  rw [lintegral_smul_measure,lintegral_const_mul _ hs,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul,lintegral_add_left (hm 0),
    shift_half hf,shift_half hf]
  have hu : Ico (0:ℝ) 1 = Ico 0 (0+1/2) ∪ Ico (1/2) (1/2+1/2) := by
    rw [zero_add,Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]; norm_num
  rw [hu,lintegral_union measurableSet_Ico]
  exact Set.disjoint_left.mpr fun x h1 h2 => by
    have := h1.2; have := h2.1; linarith

lemma pascal_sum (j : ℕ) (a : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range (j+2), ((j+1).choose i : ℝ≥0∞)*a i =
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ≥0∞)*(a i + a (i+1)) := by
  have h1 : ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ≥0∞)*a i =
      a 0 + ∑ i ∈ Finset.range (j+1), (j.choose (i+1) : ℝ≥0∞)*a (i+1) := by
    have h2 := Finset.sum_range_succ (fun i => (j.choose i : ℝ≥0∞)*a i) (j+1)
    have h3 := Finset.sum_range_succ' (fun i => (j.choose i : ℝ≥0∞)*a i) (j+1)
    rw [h2,Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at h3
    rw [h3,add_comm]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,h1,Finset.sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_mul]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul]
  rw [Finset.sum_add_distrib]
  ring

lemma coin_pow (j : ℕ) : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂cpow coin j =
    ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ≥0∞)*((2⁻¹)^j*f (i/2)) := by
  induction j with
  | zero =>
    intro f hf
    simp only [cpow]
    rw [lintegral_dirac' _ hf]
    simp
  | succ j ih =>
    intro f hf
    simp only [cpow]
    rw [Measure.lintegral_conv hf]
    have h1 (x : ℝ) := ih (fun y => f (x+y)) (hf.comp (measurable_const_add x))
    simp_rw [h1]
    have hs : Measurable fun x : ℝ => ∑ i ∈ Finset.range (j+1),
        (j.choose i : ℝ≥0∞)*((2⁻¹)^j*f (x+(i:ℝ)/2)) :=
      Finset.measurable_fun_sum _ fun i _ => ((hf.comp (measurable_add_const _)).const_mul _).const_mul _
    rw [coin_integral _ hs,pascal_sum j,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add,show (1/2:ℝ)+(i:ℝ)/2 = ((i+1:ℕ):ℝ)/2 by push_cast; ring,pow_succ]
    ring

lemma central_small (n : ℕ) : ((n.centralBinom:ℝ)/4^n)^2*(2*n+1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n:ℝ)+1)*(n+1).centralBinom = 2*(2*n+1)*n.centralBinom := by exact_mod_cast h
    have e : ((n+1).centralBinom:ℝ)/4^(n+1) = (n.centralBinom:ℝ)/4^n*((2*n+1)/(2*n+2)) := by
      rw [pow_succ,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
      linear_combination 2*4^n*h'
    rw [e,mul_pow]
    have h2 : ((2*(n:ℝ)+1)/(2*n+2))^2*(2*((n+1:ℕ):ℝ)+1) ≤ 2*n+1 := by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      push_cast
      have : (0:ℝ) ≤ n := n.cast_nonneg
      nlinarith
    calc _ = ((n.centralBinom:ℝ)/4^n)^2*(((2*(n:ℝ)+1)/(2*n+2))^2*(2*((n+1:ℕ):ℝ)+1)) := by ring
      _ ≤ ((n.centralBinom:ℝ)/4^n)^2*(2*n+1) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ 1 := ih

lemma binom_central (j i : ℕ) : (j.choose i:ℝ)/2^j ≤ ((j/2).centralBinom:ℝ)/4^(j/2) := by
  have e4 (n : ℕ) : (4:ℝ)^n = 2^(2*n) := by rw [pow_mul]; norm_num
  rcases Nat.even_or_odd' j with ⟨n,rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left n (by norm_num),e4]
    gcongr
    exact Nat.choose_le_centralBinom i n
  · have hd : (2*n+1)/2 = n := by omega
    rw [hd,e4,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2*n+1).choose i ≤ 2*n.centralBinom := by
      rcases i with _ | i
      · have := n.centralBinom_pos
        rw [Nat.choose_zero_right]; omega
      · rw [Nat.choose_succ_succ']
        have a1 := Nat.choose_le_centralBinom i n
        have a2 := Nat.choose_le_centralBinom (i+1) n
        omega
    have h2 : ((2*n+1).choose i:ℝ) ≤ 2*n.centralBinom := by exact_mod_cast h1
    have h3 : (0:ℝ) < 2^(2*n) := by positivity
    nlinarith

lemma binom_small {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    (j.choose i:ℝ≥0∞)*(2⁻¹)^j ≤ ENNReal.ofReal (1/√j) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h1 := binom_central j i
  let q := ((j/2).centralBinom:ℝ)/4^(j/2)
  have hq : 0 ≤ q := by unfold q; positivity
  have h2 : q^2*(2*((j/2:ℕ):ℝ)+1) ≤ 1 := central_small (j/2)
  have h3 : (j:ℝ) ≤ 2*((j/2:ℕ):ℝ)+1 := by
    have : j ≤ 2*(j/2)+1 := by omega
    exact_mod_cast this
  have h4 : q ≤ 1/√j := by
    rw [le_div_iff₀ (sqrt_pos.mpr hj')]
    refine abs_le_one_iff_mul_self_le_one.mpr ?_ |> fun h => (le_abs_self _).trans h
    calc q*√j*(q*√j) = q^2*(√j*√j) := by ring
      _ = q^2*j := by rw [mul_self_sqrt hj'.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h2
  have e : (j.choose i:ℝ≥0∞)*(2⁻¹)^j = ENNReal.ofReal ((j.choose i:ℝ)/2^j) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,← inv_pow,
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (h1.trans h4)

lemma half_coin {j : ℕ} (hj : 1 ≤ j) : half ∗ cpow coin j ≤ ENNReal.ofReal (2/√j) • volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    Measure.lintegral_conv hm]
  let f := s.indicator (1 : ℝ → ℝ≥0∞)
  have h1 (x : ℝ) := coin_pow j (fun y => f (x+y)) (hm.comp (measurable_const_add x))
  change ∫⁻ x, ∫⁻ y, f (x+y) ∂cpow coin j ∂half ≤ _
  simp_rw [h1]
  have hmi (i : ℕ) : Measurable fun x : ℝ => f (x+(i:ℝ)/2) := hm.comp (measurable_add_const _)
  unfold half
  rw [lintegral_smul_measure,lintegral_finsetSum _ (fun i _ => ((hmi i).const_mul _).const_mul _),smul_eq_mul]
  have h2 (i : ℕ) : ∫⁻ x in Ico 0 (1/2), (j.choose i:ℝ≥0∞)*((2⁻¹)^j*f (x+(i:ℝ)/2)) ≤
      ENNReal.ofReal (1/√j)*∫⁻ x in Ico ((i:ℝ)/2) (((i+1:ℕ):ℝ)/2), f x := by
    simp_rw [← mul_assoc]
    rw [lintegral_const_mul _ (hmi i),shift_half hm,show (i:ℝ)/2+1/2 = ((i+1:ℕ):ℝ)/2 by push_cast; ring]
    exact mul_le_mul' (binom_small hj i) le_rfl
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h2 i)).trans ?_
  have hmono : Monotone fun i : ℕ => (i:ℝ)/2 := fun a b hab => by
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    change (a:ℝ)/2 ≤ b/2
    linarith
  have hd : Pairwise (Function.onFun Disjoint fun i : ℕ => Ico ((i:ℝ)/2) (((i+1:ℕ):ℝ)/2)) :=
    hmono.pairwise_disjoint_on_Ico_succ
  rw [← Finset.mul_sum,← lintegral_biUnion_finset (fun a _ b _ hab => hd hab) (fun _ _ => measurableSet_Ico),
    ← mul_assoc,show 2/√(j:ℝ) = 2*(1/√j) by ring,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

lemma conv_volume {μ : Measure ℝ} [IsProbabilityMeasure μ] : μ ∗ (volume : Measure ℝ) = volume := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_conv hf]
  simp_rw [lintegral_add_left_eq_self (μ:=(volume : Measure ℝ)) f]
  rw [lintegral_const,measure_univ,mul_one]

/-- The sum of j independent uniform variables has a density of at most 2/√j. -/
theorem unit_pow {j : ℕ} (hj : 1 ≤ j) : cpow unitLaw j ≤ ENNReal.ofReal (2/√j) • volume := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e : cpow unitLaw (k+1) = (half ∗ cpow coin (k+1)) ∗ cpow half k := by
    rw [unit_split,cpow_conv]
    change (half ∗ cpow half k) ∗ cpow coin (k+1) = _
    rw [Measure.conv_assoc,Measure.conv_assoc,Measure.conv_comm (cpow half k)]
  rw [e]
  refine (cconv_le (half_coin hj)).trans_eq ?_
  rw [Measure.conv_comm,conv_volume]

end KacRelaxation.Fast
