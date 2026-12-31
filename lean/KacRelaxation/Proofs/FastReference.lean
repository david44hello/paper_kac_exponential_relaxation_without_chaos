-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastBudget

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l C₀ h : ℝ} {G ρ : Gas n → ℝ≥0∞} {B : ℝ≥0∞}

/-- Change of the reference density at one point. -/
lemma rel_change {a r : ℝ≥0∞} (ha : a ≠ ∞) (hr : r ≠ ∞) (hC : 1 ≤ C₀) (h : r ≤ ENNReal.ofReal C₀) :
    rel a 1 ≤ rel a r + ENNReal.ofReal (log C₀)*a + 1 := by
  rcases eq_or_ne r 0 with h0 | h0
  · rcases eq_or_ne a 0 with h1 | h1
    · rw [h1,rel_zero ENNReal.one_ne_top]; exact le_add_self
    · rw [rel_top h0 h1]; simp
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos h0 hr
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hrC : r.toReal ≤ C₀ := ENNReal.toReal_le_of_le_ofReal (by linarith) h
  have hlog : log r.toReal ≤ log C₀ := log_le_log hr0 hrC
  have hl0 : 0 ≤ log C₀ := log_nonneg hC
  have hc := cost_nonneg (b:=r.toReal) ha0 hr0.le fun h => absurd h hr0.ne'
  rw [rel_of fun h => absurd h one_ne_zero,rel_of fun h => absurd h h0]
  nth_rewrite 3 [← ENNReal.ofReal_toReal ha]
  rw [← ENNReal.ofReal_mul hl0,← ENNReal.ofReal_add hc (by positivity),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.toReal_ofReal zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left hlog ha0
  unfold cost
  rw [log_one]
  linarith

/-- The conditional means have a smaller relative cost. -/
lemma hide_rel (hl : 0 < l) (hG : Measurable G) (hρ : Measurable ρ) (hB : B ≠ ∞)
    (hGB : ∀ x, G x ≤ B) (hρB : ∀ x, ρ x ≤ B) (J : Finset (Idx n)) (x : Gas n) :
    rel (hide l J G x) (hide l J ρ x) ≤ hide l J (fun y => rel (G y) (ρ y)) x := by
  let _ := slow_probability hl
  exact avg_cost (μ:=fun _ : Idx n => slowLaw l) (hG.comp (mix_right l x))
    (hρ.comp (mix_right l x)) hB (fun _ => hGB _) (fun _ => hρB _) Jᶜ x

lemma normal_energy : ∃ K : ℝ, 0 < K ∧
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal) ≤ ENNReal.ofReal K := by
  have hm := IsGaussian.memLp_two_id (μ:=normal)
  have hi : Integrable (fun z : V => ‖z‖^2) normal := by
    have := hm.integrable_norm_pow (by norm_num)
    simpa using this
  refine ⟨(∫ z, ‖z‖^2 ∂normal)+1,by
    have : 0 ≤ ∫ z, ‖z‖^2 ∂normal := integral_nonneg fun _ => sq_nonneg _
    linarith,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma band_energy (hl : 0 < l) (i : Idx n) (x : Gas n) :
    band (l/2) l i x ≤ ENNReal.ofReal (2/l) * ENNReal.ofReal (‖x i‖^2) := by
  unfold band
  split
  · rename_i h
    rw [← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal,div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith [h.1]
  · exact zero_le

lemma band_sum (hl : 0 < l) (x : Gas n) (hx : energy x ≤ 4*Count n) :
    (∑ i, band (l/2) l i x) ≤ ENNReal.ofReal (8*Count n/l) := by
  refine (Finset.sum_le_sum fun i _ => band_energy hl i x).trans ?_
  rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change 2/l*energy x ≤ _
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/l by positivity)
  refine this.trans_eq (by ring)

lemma band_normal (hl : 0 < l) {K : ℝ} (hK0 : 0 < K)
    (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal) ≤ ENNReal.ofReal K) (i : Idx n) :
    (∫⁻ x, band (l/2) l i x ∂free n) ≤ ENNReal.ofReal (2*K/l) := by
  refine (lintegral_mono (band_energy hl i)).trans ?_
  have hm : Measurable (fun x : Gas n => ENNReal.ofReal (‖x i‖^2)) := by fun_prop
  rw [lintegral_const_mul _ hm]
  have he := (measurePreserving_eval (fun _ : Idx n => normal) i).lintegral_comp
    (f:=fun z : V => ENNReal.ofReal (‖z‖^2)) (by fun_prop)
  change (∫⁻ x : Gas n, ENNReal.ofReal (‖x i‖^2) ∂free n) = _ at he
  rw [he]
  refine (mul_le_mul' le_rfl hK).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div])

/-- Entropy bounds for the data of a density, from a reference density with bounded means. -/
theorem budget_of_reference {K : ℝ} (hK0 : 0 < K)
    (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal) ≤ ENNReal.ofReal K)
    (hl : 1 ≤ l) (hG : Measurable G) (hρ : Measurable ρ) (hB : B ≠ ∞)
    (hGB : ∀ x, G x ≤ B) (hρB : ∀ x, ρ x ≤ B) (hC : 1 ≤ C₀) (hh : 0 ≤ h)
    (hR : ∀ J : Finset (Idx n), 2*J.card ≤ n+8 → ∀ x, hide l J ρ x ≤ ENNReal.ofReal C₀)
    (hmass : (∫⁻ x, G x ∂free n) ≤ 1) (hE : Contained G)
    (hER : ∀ x, rel (G x) (ρ x) ≠ 0 → energy x ≤ 4*Count n)
    (hH : (∫⁻ x, rel (G x) (ρ x) ∂free n) ≤ ENNReal.ofReal h) :
    Budget l G (8*(h+log C₀+1)+2*K) := by
  have hl0 : 0 < l := by linarith
  have hN : 0 < Count n := by unfold Count; positivity
  have hlog : 0 ≤ log C₀ := log_nonneg hC
  have hGρ : Measurable (fun y => rel (G y) (ρ y)) := cost_comp hG hρ
  have hone (J : Finset (Idx n)) : Sees l J (fun _ : Gas n => (1:ℝ≥0∞)) := fun _ _ _ => rfl
  -- the bound with a weight that sees only the data
  have main (J : Finset (Idx n)) (hJ : 2*J.card ≤ n+8) (w : Gas n → ℝ≥0∞) (hw : Measurable w)
      (hs : Sees l J w) : (∫⁻ x, w x * rel (hide l J G x) 1 ∂free n) ≤
        (∫⁻ x, w x * rel (G x) (ρ x) ∂free n) + ENNReal.ofReal (log C₀) * (∫⁻ x, w x * G x ∂free n) +
          ∫⁻ x, w x ∂free n := by
    have hhG := hide_meas (G:=G) J hl0 hG
    have hhR := hide_meas (G:=fun y => rel (G y) (ρ y)) J hl0 hGρ
    have e1 : (∫⁻ x, w x * rel (G x) (ρ x) ∂free n) =
        ∫⁻ x, w x * hide l J (fun y => rel (G y) (ρ y)) x ∂free n := by
      have := hide_mean hl0 hGρ hw hs
      simpa only [mul_comm] using this
    have e2 : (∫⁻ x, w x * G x ∂free n) = ∫⁻ x, w x * hide l J G x ∂free n := by
      have := hide_mean hl0 hG hw hs
      simpa only [mul_comm] using this
    have m1 : Measurable (fun x => w x * hide l J (fun y => rel (G y) (ρ y)) x) := hw.mul hhR
    have m2 : Measurable (fun x => w x * hide l J G x) := hw.mul hhG
    have m3 : Measurable (fun x => ENNReal.ofReal (log C₀) * (w x * hide l J G x)) :=
      measurable_const.mul m2
    have m4 : Measurable (fun x => w x * hide l J (fun y => rel (G y) (ρ y)) x +
      ENNReal.ofReal (log C₀) * (w x * hide l J G x)) := m1.add m3
    rw [e1,e2,← lintegral_const_mul _ m2,← lintegral_add_left m1,← lintegral_add_left m4]
    refine lintegral_mono fun x => ?_
    have hGf : hide l J G x ≠ ∞ := ne_top_of_le_ne_top hB (hide_le J hl0 hGB x)
    have hρf : hide l J ρ x ≠ ∞ := ne_top_of_le_ne_top hB (hide_le J hl0 hρB x)
    have := (rel_change hGf hρf hC (hR J hJ x)).trans
      (add_le_add (add_le_add (hide_rel hl0 hG hρ hB hGB hρB J x) le_rfl) le_rfl)
    refine (mul_le_mul' (le_refl (w x)) this).trans (le_of_eq ?_)
    ring
  constructor
  · intro J hJ
    have := main J (by omega) (fun _ => 1) measurable_const (hone J)
    simp only [one_mul] at this
    refine this.trans ?_
    refine (add_le_add (add_le_add hH (mul_le_mul' le_rfl hmass)) (by simp :
      (∫⁻ _x : Gas n, (1:ℝ≥0∞) ∂free n) ≤ ENNReal.ofReal 1)).trans ?_
    rw [mul_one,← ENNReal.ofReal_add hh hlog,← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro J hJ
    let q := ENNReal.ofReal (8*Count n/l)
    have hw (i : Idx n) : Measurable (band (l/2) l i : Gas n → ℝ≥0∞) := band_meas _ _ i
    have hs (i : Idx n) : Sees l (insert i J) (band (l/2) l i) := fun x y hxy => by
      unfold band; rw [hxy i (Or.inr (Or.inr (Finset.mem_insert_self i J)))]
    have hi (i : Idx n) := main (insert i J)
      (by have := Finset.card_insert_le i J; omega) (band (l/2) l i) (hw i) (hs i)
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    have swap (F : Gas n → ℝ≥0∞) (hF : Measurable F) (hF' : ∀ x, F x ≠ 0 → energy x ≤ 4*Count n) :
        (∑ i, ∫⁻ x, band (l/2) l i x * F x ∂free n) ≤ q * ∫⁻ x, F x ∂free n := by
      have hm (i : Idx n) : Measurable (fun x => band (l/2) l i x * F x) := (hw i).mul hF
      rw [← lintegral_finsetSum _ fun i _ => hm i,← lintegral_const_mul _ hF]
      refine lintegral_mono fun x => ?_
      rw [← Finset.sum_mul]
      rcases eq_or_ne (F x) 0 with h0 | h0
      · rw [h0]; simp
      exact mul_le_mul' (band_sum hl0 x (hF' x h0)) le_rfl
    have s1 := (swap _ hGρ hER).trans (mul_le_mul' le_rfl hH)
    have s2 := (swap _ hG hE).trans (mul_le_mul' le_rfl hmass)
    have s3 : (∑ i, ∫⁻ x, band (l/2) l i x ∂free n) ≤ ENNReal.ofReal (Count n*(2*K/l)) := by
      refine (Finset.sum_le_sum fun i _ => band_normal hl0 hK0 hK i).trans ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ENNReal.ofReal_mul hN.le,ENNReal.ofReal_natCast]
    refine (add_le_add (add_le_add s1 (mul_le_mul' le_rfl s2)) s3).trans ?_
    unfold q
    rw [mul_one,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hlog,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (8*(h+log C₀+1)+2*K)*Count n/l = 8*Count n/l*h + log C₀*(8*Count n/l) +
        Count n*(2*K/l) + 8*Count n/l := by ring
    rw [e]
    have : 0 ≤ 8*Count n/l := by positivity
    linarith

end KacRelaxation.Fast
