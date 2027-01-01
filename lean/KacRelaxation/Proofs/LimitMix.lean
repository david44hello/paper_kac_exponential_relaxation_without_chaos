-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LimitCube

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

/-- If the law L contains a multiple of the law U and the sums of copies of U spread out, then the sums of
copies of L spread out as well. One copy of L is kept for the case that no part comes from U. -/
theorem split_conc {L U κ : Measure (V × ℝ)} [IsProbabilityMeasure L] [IsProbabilityMeasure U]
    [IsFiniteMeasure κ] {p δ M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M)
    (hS : L = ENNReal.ofReal p • U + κ) (hκ : κ univ = ENNReal.ofReal (1-p))
    (h1 : Conc δ L (ENNReal.ofReal M))
    (h2 : ∀ j : ℕ, 1 ≤ j → Conc δ (pw U j) (ENNReal.ofReal (M/(j:ℝ)^2))) (k : ℕ) :
    ∀ j : ℕ, Conc δ (L ∗ (pw U j ∗ pw L k)) (ENNReal.ofReal (4*M/((j:ℝ)+1+p/4*k)^2)) := by
  induction k with
  | zero =>
    intro j
    have e : pw U j ∗ pw L 0 = pw U j := Measure.conv_dirac_zero _
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e' : L ∗ pw U 0 = L := Measure.conv_dirac_zero _
      rw [e']
      intro c
      refine (h1 c).trans (ENNReal.ofReal_le_ofReal ?_)
      norm_num
      linarith
    · intro c
      refine ((h2 j hj).conv L c).trans ?_
      rw [measure_univ,mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      rw [Nat.cast_zero,mul_zero,add_zero,div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : ((j:ℝ)+1)^2 ≤ 4*(j:ℝ)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a1 hM.le]
  | succ k ih =>
    intro j
    have e : L ∗ (pw U j ∗ pw L (k+1)) = ENNReal.ofReal p • (L ∗ (pw U (j+1) ∗ pw L k)) +
        κ ∗ (L ∗ (pw U j ∗ pw L k)) := by
      have e1 : pw L (k+1) = ENNReal.ofReal p • (U ∗ pw L k) + κ ∗ pw L k := by
        change L ∗ pw L k = _
        nth_rewrite 1 [hS]
        rw [Measure.add_conv,Measure.conv_smul_left]
      have e2 : pw U (j+1) ∗ pw L k = pw U j ∗ (U ∗ pw L k) := by
        change (U ∗ pw U j) ∗ pw L k = _
        rw [Measure.conv_assoc,conv_left]
      rw [e1,e2,Measure.conv_add,Measure.conv_smul_right,Measure.conv_add,
        Measure.conv_smul_right,conv_left (μ:=pw U j) (ν:=κ),conv_left (μ:=L) (ν:=κ)]
    intro c
    rw [e,add_apply,smul_apply,smul_eq_mul]
    refine (add_le_add (mul_le_mul' le_rfl (ih (j+1) c)) ((ih j).conv κ c)).trans ?_
    rw [hκ,← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    let s := (j:ℝ)+1+p/4*k
    have hs : 1 ≤ s := by
      have : 0 ≤ (j:ℝ)+p/4*k := by positivity
      unfold s; linarith
    have := mul_le_mul_of_nonneg_left (average_step (show 0 < p/4 by positivity)
      (show 4*(p/4) ≤ p by linarith) hs) (show 0 ≤ 4*M by positivity)
    have e3 : ((j+1:ℕ):ℝ)+1+p/4*k = s+1 := by push_cast; unfold s; ring
    have e4 : (j:ℝ)+1+p/4*((k+1:ℕ):ℝ) = s+p/4 := by push_cast; unfold s; ring
    rw [e3,e4]
    change p*(4*M/(s+1)^2) + 4*M/s^2*(1-p) ≤ _
    calc _ = 4*M*(p/(s+1)^2 + (1-p)/s^2) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- Sums of k independent copies of a law on V × ℝ with a bounded density that is at least a multiple of
Lebesgue measure on a cube have a density of at most a multiple of 1/(k+1)². -/
theorem spread_pow {L : Measure (V × ℝ)} [IsProbabilityMeasure L] {A : ℝ} (hA : 0 < A)
    (hU : L ≤ ENNReal.ofReal A • volume) {c : V × ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hc : ENNReal.ofReal p • cube c ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ,
      Conc δ (pw L (k+1)) (ENNReal.ofReal (C*δ^4/((k:ℝ)+1)^2)) := by
  obtain ⟨Q,hQ,hq⟩ := cube_pow
  let M₀ := 9*(A+Q)
  have hM₀ : 0 < M₀ := by positivity
  refine ⟨4*M₀*(4/p)^2,by positivity,fun δ hδ k => ?_⟩
  have hM : 0 < M₀*δ^4 := by positivity
  let κ := L - ENNReal.ofReal p • cube c
  have _ : IsFiniteMeasure (ENNReal.ofReal p • cube c) := isFiniteMeasure_of_le L hc
  have hS : L = ENNReal.ofReal p • cube c + κ := by
    rw [add_comm]; exact (Measure.sub_add_cancel_of_le hc).symm
  have hκu : κ univ = ENNReal.ofReal (1-p) := by
    unfold κ
    rw [Measure.sub_apply MeasurableSet.univ hc,smul_apply,measure_univ,measure_univ,smul_eq_mul,mul_one,
      ENNReal.ofReal_sub _ hp.le,ENNReal.ofReal_one]
  have _ : IsFiniteMeasure κ := ⟨by rw [hκu]; exact ENNReal.ofReal_lt_top⟩
  have h1 : Conc δ L (ENNReal.ofReal (M₀*δ^4)) := fun a => by
    refine (hU _).trans ?_
    rw [smul_apply,smul_eq_mul]
    refine (mul_le_mul' le_rfl (near_volume δ hδ a)).trans ?_
    rw [← ENNReal.ofReal_mul hA.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ Q*δ^4 := by positivity
    unfold M₀
    nlinarith
  have h2 (j : ℕ) (hj : 1 ≤ j) : Conc δ (pw (cube c) j) (ENNReal.ofReal (M₀*δ^4/(j:ℝ)^2)) := fun a => by
    rw [pw_cpow]
    refine (hq c j hj _).trans ?_
    rw [smul_apply,smul_eq_mul]
    refine (mul_le_mul' le_rfl (near_volume δ hδ a)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ A*δ^4 := by positivity
    unfold M₀
    nlinarith
  intro a
  have h := split_conc hp hp1 hM hS hκu h1 h2 k 0 a
  have e : L ∗ (pw (cube c) 0 ∗ pw L k) = pw L (k+1) := by
    change L ∗ (Measure.dirac 0 ∗ pw L k) = L ∗ pw L k
    rw [Measure.dirac_zero_conv]
  rw [e] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.cast_zero,zero_add,div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : (0:ℝ) ≤ k := k.cast_nonneg
  have h3 : (k:ℝ)+1 ≤ 4/p*(1+p/4*k) := by
    have : 4/p*(1+p/4*k) = 4/p+k := by field_simp
    rw [this]
    have : 1 ≤ 4/p := by rw [le_div_iff₀ hp]; linarith
    linarith
  have h4 : ((k:ℝ)+1)^2 ≤ (4/p*(1+p/4*k))^2 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow] at h4
  calc 4*(M₀*δ^4)*((k:ℝ)+1)^2 ≤ 4*(M₀*δ^4)*((4/p)^2*(1+p/4*k)^2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end KacRelaxation.Fast
