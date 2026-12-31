-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastRel
public import KacRelaxation.Proofs.Transition

@[expose] public section
noncomputable section
open Real Set
open scoped ENNReal

namespace KacRelaxation.Fast

/-- From a signed inequality to one between nonnegative terms. -/
lemma sign_split {a b Y Z x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : (a-b)*x + Y ≤ Z) :
    ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal (-x) +
      ENNReal.ofReal Y ≤
    ENNReal.ofReal a * ENNReal.ofReal (-x) + ENNReal.ofReal b * ENNReal.ofReal x +
      ENNReal.ofReal Z := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx),mul_zero,mul_zero,add_zero,zero_add,
      ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_add (by positivity) hY,
      ← ENNReal.ofReal_add (by positivity) hZ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    rw [ENNReal.ofReal_of_nonpos hx,mul_zero,mul_zero,add_zero,zero_add,
      ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_add (by positivity) hY,
      ← ENNReal.ofReal_add (by positivity) hZ]
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable {a b p q S₀ : ℝ}

private lemma cost_scaled (hp : 0 < p) : p*(a/p*log (a/p) - a/p + 1) = cost a p :=
  (cost_eta hp).symm

/-- The three bounds for the entropy flux between two states, including empty states. -/
lemma flux_real (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpa : p = 0 → a = 0)
    (hqb : q = 0 → b = 0) (hab : a = 0 ↔ b = 0) :
    (a-b)*(log q - log p) ≤ cost a p + cost b q ∧
    (0 < q → 5 ≤ S₀ → (0 < p → log p - log q ≤ S₀) →
      (a-b)*(log q - log p) + exp (-S₀)/2*cost p q ≤ 2*(cost a p + cost b q)) ∧
    (0 < q → 0 < p → S₀ ≤ log p - log q →
      (a-b)*(log q - log p) + a*(log p - log q) ≤ 2*cost b q + 2*exp (-S₀/2)*p) := by
  have hcost (y : ℝ) : cost 0 y = y := by simp [cost]
  rcases hp.eq_or_lt with h0 | hp
  · have ha0 := hpa h0.symm
    have hb0 := hab.mp ha0
    rw [← h0,ha0,hb0,hcost,hcost]
    refine ⟨by simpa using hq,fun hq' h5 _ => ?_,fun _ h => absurd h (lt_irrefl _)⟩
    have : exp (-S₀) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  rcases hq.eq_or_lt with h0 | hq
  · have hb0 := hqb h0.symm
    have ha0 := hab.mpr hb0
    rw [← h0,ha0,hb0,hcost,hcost]
    exact ⟨by simpa using hp.le,fun h => absurd h (lt_irrefl _),fun h => absurd h (lt_irrefl _)⟩
  have h := transition_cost p q (a/p) (b/q) hp hq (div_nonneg ha hp.le) (div_nonneg hb hq.le)
  dsimp only at h
  rw [cost_scaled hp,cost_scaled hq,mul_div_cancel₀ a hp.ne',mul_div_cancel₀ b hq.ne',
    log_div hp.ne' hq.ne'] at h
  obtain ⟨h1,h2,h3⟩ := h
  have e : -(a-b)*(log p - log q) = (a-b)*(log q - log p) := by ring
  rw [e] at h1 h2 h3
  refine ⟨h1,fun _ h5 hS => ?_,fun _ _ hS => ?_⟩
  · have := h2 S₀ h5 (hS hp)
    unfold cost at this ⊢
    linarith
  · have h4 : exp (-(log p - log q)/2) ≤ exp (-S₀/2) := exp_le_exp.mpr (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg zero_le_two hp.le)
    have h6 : 2*q*(b/q*log (b/q) - b/q + 1) = 2*cost b q := by
      rw [← cost_scaled (a:=b) hq]; ring
    rw [h6] at h3
    linarith

/-- Growth and loss of the logarithm between two states. -/
def up (p q : ℝ≥0∞) := ENNReal.ofReal (log q.toReal - log p.toReal)

variable {f₁ f₂ g₁ g₂ : ℝ≥0∞}

lemma up_neg (p q : ℝ≥0∞) : ENNReal.ofReal (-(log q.toReal - log p.toReal)) = up q p := by
  unfold up; congr 1; ring

theorem flux_bounds (h₁ : f₁ ≠ ∞) (h₂ : f₂ ≠ ∞) (hg₁ : g₁ ≠ ∞) (hg₂ : g₂ ≠ ∞)
    (h01 : g₁ = 0 → f₁ = 0) (h02 : g₂ = 0 → f₂ = 0) (h12 : f₁ = 0 ↔ f₂ = 0) :
    f₁*up g₁ g₂ + f₂*up g₂ g₁ ≤ f₁*up g₂ g₁ + f₂*up g₁ g₂ + (rel f₁ g₁ + rel f₂ g₂) ∧
    (g₂ ≠ 0 → 5 ≤ S₀ → (g₁ ≠ 0 → log g₁.toReal - log g₂.toReal ≤ S₀) →
      f₁*up g₁ g₂ + f₂*up g₂ g₁ + ENNReal.ofReal (exp (-S₀)/2)*rel g₁ g₂ ≤
        f₁*up g₂ g₁ + f₂*up g₁ g₂ + 2*(rel f₁ g₁ + rel f₂ g₂)) ∧
    (g₂ ≠ 0 → g₁ ≠ 0 → 5 ≤ S₀ → S₀ ≤ log g₁.toReal - log g₂.toReal →
      f₁*up g₁ g₂ + f₂*up g₂ g₁ + f₁*up g₂ g₁ ≤
        f₁*up g₂ g₁ + f₂*up g₁ g₂ + (2*rel f₂ g₂ + ENNReal.ofReal (2*exp (-S₀/2))*g₁)) := by
  have t0 {x : ℝ≥0∞} (hx : x ≠ ∞) : x.toReal = 0 ↔ x = 0 := by
    rw [ENNReal.toReal_eq_zero_iff]; simp [hx]
  have a0 := ENNReal.toReal_nonneg (a:=f₁)
  have b0 := ENNReal.toReal_nonneg (a:=f₂)
  have p0 := ENNReal.toReal_nonneg (a:=g₁)
  have q0 := ENNReal.toReal_nonneg (a:=g₂)
  have c₁ : g₁.toReal = 0 → f₁.toReal = 0 := fun h => (t0 h₁).mpr (h01 ((t0 hg₁).mp h))
  have c₂ : g₂.toReal = 0 → f₂.toReal = 0 := fun h => (t0 h₂).mpr (h02 ((t0 hg₂).mp h))
  obtain ⟨r1,r2,r3⟩ := flux_real (S₀:=S₀) a0 b0 p0 q0 c₁ c₂ (by rw [t0 h₁,t0 h₂]; exact h12)
  have n₁ := cost_nonneg a0 p0 c₁
  have n₂ := cost_nonneg b0 q0 c₂
  have e₁ : ENNReal.ofReal f₁.toReal = f₁ := ENNReal.ofReal_toReal h₁
  have e₂ : ENNReal.ofReal f₂.toReal = f₂ := ENNReal.ofReal_toReal h₂
  have two : ENNReal.ofReal 2 = 2 := by simp
  rw [rel_of h01,rel_of h02]
  refine ⟨?_,fun h h5 hS => ?_,fun h h' h5 hS => ?_⟩
  · have := sign_split a0 b0 le_rfl (add_nonneg n₁ n₂) (show (f₁.toReal-f₂.toReal)*(log g₂.toReal-log g₁.toReal)+0 ≤
      cost f₁.toReal g₁.toReal + cost f₂.toReal g₂.toReal by linarith)
    rw [up_neg,e₁,e₂,ENNReal.ofReal_zero,add_zero,ENNReal.ofReal_add n₁ n₂] at this
    exact this
  · have hpos : 0 < g₂.toReal := ENNReal.toReal_pos h hg₂
    have n₃ : 0 ≤ cost g₁.toReal g₂.toReal := cost_nonneg p0 q0 fun h => absurd h hpos.ne'
    have hk : 0 ≤ exp (-S₀)/2 := by positivity
    have := sign_split a0 b0 (mul_nonneg hk n₃) (mul_nonneg zero_le_two (add_nonneg n₁ n₂))
      (r2 hpos h5 fun hp => hS fun h => by rw [h] at hp; exact lt_irrefl _ hp)
    rw [up_neg,e₁,e₂,ENNReal.ofReal_mul hk,ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_add n₁ n₂,two] at this
    rw [rel_of fun h' => absurd h' h]
    exact this
  · have hpos : 0 < g₂.toReal := ENNReal.toReal_pos h hg₂
    have hpos' : 0 < g₁.toReal := ENNReal.toReal_pos h' hg₁
    have hx : 0 ≤ log g₁.toReal - log g₂.toReal := by linarith
    have hk : 0 ≤ 2*exp (-S₀/2) := by positivity
    have := sign_split a0 b0 (mul_nonneg a0 hx)
      (add_nonneg (mul_nonneg zero_le_two n₂) (mul_nonneg hk p0)) (r3 hpos hpos' hS)
    rw [up_neg,e₁,e₂,ENNReal.ofReal_mul a0,ENNReal.ofReal_add (mul_nonneg zero_le_two n₂)
      (mul_nonneg hk p0),ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul hk,two,e₁,
      ENNReal.ofReal_toReal hg₁] at this
    exact this

end KacRelaxation.Fast
