-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.NearCap

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Near

open Create
variable {n : ℕ} {γ A a m ρ : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- Decay to a small number from small steps in time. -/
lemma relax_steps {E : ℝ → ℝ} {t₀ T K c R M : ℝ} (hc : 0 ≤ c) (hT : t₀ ≤ T)
    (hM : ∀ s, t₀ ≤ s → s ≤ T → |E s - K| ≤ M)
    (h : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → E t ≤ E s + (t-s)*(c*K - c*E s) + R*(t-s)^2) :
    E T ≤ K + exp (-c*(T-t₀))*(E t₀ - K) := by
  let y := fun x => exp (c*x)*(E (t₀+x)-K)
  have hexp (z : ℝ) (hz : 0 ≤ z) : |exp (-z) - (1-z)| ≤ z^2 := by
    have h1 := add_one_le_exp (-z)
    rw [abs_of_nonneg (by linarith)]
    have h2 : exp (-z)*(1+z) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp z) (exp_pos (-z)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at this
      linarith
    have h3 : 0 < 1+z := by linarith
    have h4 : exp (-z) ≤ 1/(1+z) := by rwa [le_div_iff₀ h3]
    have h5 : 1/(1+z) ≤ 1-z+z^2 := by
      rw [div_le_iff₀ h3]
      nlinarith [pow_nonneg hz 3]
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t₀ le_rfl hT)
  have key := small_steps (u:=y) (C:=0) (R:=exp (c*(T-t₀))*(|R|+c^2*M)) (T:=T-t₀)
    (by linarith) (fun s t hs hst ht => by
      have h1 := h (t₀+s) (t₀+t) (by linarith) (by linarith) (by linarith)
      have e1 : t₀+t-(t₀+s) = t-s := by ring
      rw [e1] at h1
      let q := E (t₀+s)-K
      have hq : |q| ≤ M := hM (t₀+s) (by linarith) (by linarith)
      have hz : 0 ≤ c*(t-s) := mul_nonneg hc (by linarith)
      have h2 : (1-c*(t-s))*q ≤ exp (-(c*(t-s)))*q + (c*(t-s))^2*M := by
        have h3 : |(1-c*(t-s)-exp (-(c*(t-s))))*q| ≤ (c*(t-s))^2*M := by
          rw [abs_mul]
          refine mul_le_mul ?_ hq (abs_nonneg _) (sq_nonneg _)
          rw [abs_sub_comm]; exact hexp _ hz
        have := (le_abs_self _).trans h3
        linarith
      have h4 : E (t₀+t)-K ≤ exp (-(c*(t-s)))*q + (|R|+c^2*M)*(t-s)^2 := by
        have h5 : R*(t-s)^2 ≤ |R| * (t-s)^2 := mul_le_mul_of_nonneg_right (le_abs_self R) (sq_nonneg _)
        have h6 : E (t₀+t)-K ≤ (1-c*(t-s))*q + |R| * (t-s)^2 := by unfold q; linarith
        linarith
      have h7 := mul_le_mul_of_nonneg_left h4 (exp_pos (c*t)).le
      have e2 : exp (c*t)*exp (-(c*(t-s))) = exp (c*s) := by rw [← exp_add]; congr 1; ring
      have h8 : exp (c*t) ≤ exp (c*(T-t₀)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hc)
      have h9 : 0 ≤ (|R|+c^2*M)*(t-s)^2 := by positivity
      have h10 := mul_le_mul_of_nonneg_right h8 h9
      change exp (c*t)*(E (t₀+t)-K) ≤ exp (c*s)*q + 0*(t-s) + _
      calc _ ≤ exp (c*t)*exp (-(c*(t-s)))*q + exp (c*t)*((|R|+c^2*M)*(t-s)^2) := by linarith
        _ ≤ _ := by rw [e2]; linarith)
  have e3 : y (T-t₀) = exp (c*(T-t₀))*(E T-K) := by unfold y; congr 3; ring
  have e4 : y 0 = E t₀-K := by unfold y; simp
  rw [e3,e4,zero_mul,add_zero] at key
  have h11 := mul_le_mul_of_nonneg_left key (exp_pos (-c*(T-t₀))).le
  rw [← mul_assoc,← exp_add,show -c*(T-t₀)+c*(T-t₀) = 0 by ring,exp_zero,one_mul] at h11
  linarith

/-- The first two particles have a distance less than ρ. -/
def close (ρ : ℝ) (v : Gas n) : ℝ := {v : Gas n | ‖v 0 - v 1‖ < ρ}.indicator 1 v

lemma close_set (ρ : ℝ) : MeasurableSet {v : Gas n | ‖v 0 - v 1‖ < ρ} := by
  have : Measurable (fun v : Gas n => ‖v 0 - v 1‖) := by fun_prop
  exact measurableSet_lt this measurable_const

lemma close_meas (ρ : ℝ) : Measurable (close (n:=n) ρ) := measurable_one.indicator (close_set ρ)

lemma close_range (ρ : ℝ) (v : Gas n) : 0 ≤ close ρ v ∧ close ρ v ≤ 1 := by
  unfold close
  by_cases h : v ∈ {v : Gas n | ‖v 0 - v 1‖ < ρ}
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

/-- Mean fourth power in one state. -/
def fourth (v : Gas n) : ℝ := ‖v 0‖^4 + (Count n)⁻¹*∑ j, ‖v j‖^4

lemma fourth_nonneg (v : Gas n) : 0 ≤ fourth v := by
  unfold fourth Count; positivity

/-- In a state without very fast particles, the first particle has many partners at a distance. -/
lemma many_far (hγ : 0 < γ) (hg : γ ≤ 1) {R : ℝ} (hR : 1 ≤ R) (hρ1 : ρ ≤ 1) {v : Gas n}
    (hE : energy v = 3*Count n) (hP : ∑ i, v i = 0) (hv : ‖v 0 - v 1‖ < ρ)
    (h4 : 8*fourth v ≤ R^2) :
    Count n/R^2 ≤ ∑ j ∈ (Finset.univ.erase 0).erase 1, ‖v 0 - v j‖^γ := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  have hR0 : 0 < R := by linarith
  let S := (Finset.univ.erase (0:Idx n)).erase 1
  have h01 : (1:Idx n) ∈ Finset.univ.erase (0:Idx n) :=
    Finset.mem_erase.mpr ⟨Fin.zero_ne_one.symm,Finset.mem_univ _⟩
  have split (g : Idx n → ℝ) : ∑ j, g j = g 0 + (g 1 + ∑ j ∈ S, g j) := by
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ (0:Idx n)),← Finset.add_sum_erase _ g h01]
  have h1 : ∑ j, ‖v 0 - v j‖^2 = Count n*‖v 0‖^2 + 3*Count n := by
    have e (j : Idx n) : ‖v 0 - v j‖^2 = ‖v 0‖^2 - 2*inner ℝ (v 0) (v j) + ‖v j‖^2 :=
      norm_sub_sq_real _ _
    simp only [e]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← inner_sum,hP,inner_zero_right,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change Count n*_ - _ + energy v = _
    rw [hE]; ring
  have h2 : 2*Count n ≤ ∑ j ∈ S, ‖v 0 - v j‖^2 := by
    have := split fun j => ‖v 0 - v j‖^2
    rw [h1,sub_self,norm_zero] at this
    have h3 : ‖v 0 - v 1‖^2 ≤ 1 := by nlinarith [norm_nonneg (v 0 - v 1)]
    have h5 : 0 ≤ Count n*‖v 0‖^2 := by positivity
    linarith
  have hpt (j : Idx n) : ‖v 0 - v j‖^2 ≤ R^2*‖v 0 - v j‖^γ + ‖v 0 - v j‖^4/R^2 := by
    let x := ‖v 0 - v j‖
    have hx : 0 ≤ x := norm_nonneg _
    change x^2 ≤ R^2*x^γ + x^4/R^2
    have hxγ : 0 ≤ x^γ := rpow_nonneg hx _
    rcases le_total x R with h | h
    · have h5 : x^2 ≤ R^2*x^γ := by
        rcases le_total x 1 with h1 | h1
        · have a1 : x^2 ≤ x^γ := by
            rw [← rpow_two]
            rcases hx.eq_or_lt with h0 | h0
            · rw [← h0,zero_rpow two_ne_zero,zero_rpow hγ.ne']
            · exact rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
          have a2 : 1 ≤ R^2 := one_le_pow₀ hR
          nlinarith
        · have a1 : 1 ≤ x^γ := one_le_rpow h1 hγ.le
          have a2 : x^2 ≤ R^2 := pow_le_pow_left₀ hx h 2
          nlinarith [sq_nonneg R]
      have : 0 ≤ x^4/R^2 := by positivity
      linarith
    · have h5 : x^2 ≤ x^4/R^2 := by
        rw [le_div_iff₀ (by positivity)]
        have : R^2 ≤ x^2 := pow_le_pow_left₀ hR0.le h 2
        nlinarith [sq_nonneg x]
      have : 0 ≤ R^2*x^γ := by positivity
      linarith
  have h5 : ∑ j ∈ S, ‖v 0 - v j‖^4 ≤ 8*(Count n*fourth v) := by
    have h6 (j : Idx n) : ‖v 0 - v j‖^4 ≤ 8*(‖v 0‖^4+‖v j‖^4) := by
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v 0) (v j)) 4
      refine a1.trans ?_
      nlinarith [sq_nonneg (‖v 0‖-‖v j‖),sq_nonneg (‖v 0‖^2-‖v j‖^2),sq_nonneg (‖v 0‖+‖v j‖),
        mul_nonneg (sq_nonneg (‖v 0‖+‖v j‖)) (sq_nonneg (‖v 0‖-‖v j‖)),
        mul_nonneg (add_nonneg (sq_nonneg ‖v 0‖) (sq_nonneg ‖v j‖)) (sq_nonneg (‖v 0‖-‖v j‖))]
    calc _ ≤ ∑ j, ‖v 0 - v j‖^4 := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ ∑ j, 8*(‖v 0‖^4+‖v j‖^4) := Finset.sum_le_sum fun j _ => h6 j
      _ = _ := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
            Fintype.card_fin,nsmul_eq_mul]
          unfold fourth
          have : Count n ≠ 0 := by linarith
          change 8*(Count n*_ + _) = _
          field_simp
  have h7 := Finset.sum_le_sum fun j (_ : j ∈ S) => hpt j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h7
  have h8 : (∑ j ∈ S, ‖v 0 - v j‖^4)/R^2 ≤ Count n := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Count n by linarith)
    linarith
  rw [div_le_iff₀ (by positivity)]
  change Count n ≤ (∑ j ∈ S, ‖v 0 - v j‖^γ)*R^2
  linarith

end KacRelaxation.Near
