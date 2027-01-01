-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellSplit

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Peel
variable {n k : ℕ} {a C : ℝ} {T : Finset (Idx n)} {r : Frame T k}

/-- Stirling's formula for the Gamma function, as two bounds. -/
def Stirling : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (x-1/2)*log x - x - C ≤ log (Real.Gamma x) ∧ log (Real.Gamma x) ≤ (x-1/2)*log x - x + C

/-- Logarithm of the ratio of the law of the told data on the sphere and for independent normal
velocities. -/
def logRatio (a : ℝ) (k : ℕ) (x : Data T) : ℝ :=
  -a*(3*Count n - observed x) + logRef k x + 3*Count k/2*log (1+2*a) +
    3*T.card/2*log (2*π) + observed x/2

/-- Energy of the told particles against its mean. -/
def surplus (a : ℝ) (x : Data T) : ℝ :=
  observed x - 3*T.card/(1+2*a) - 3*(1-1/(1+2*a))*Count n

lemma log_quotient {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    -((z-y)^2/z) ≤ y*log (z/y) + y - z := by
  have h := add_one_le_exp (-(log (z/y)))
  rw [exp_neg,exp_log (by positivity),inv_div] at h
  have h2 : 1 - y/z ≤ log (z/y) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  have e : y*(1-y/z)+y-z = -((z-y)^2/z) := by field_simp; ring
  linarith

lemma quotient_one {X : ℝ} (hX : 0 < X) : (X+3/2)/X - 1 = 3/2/X := by
  field_simp; ring

set_option maxHeartbeats 1200000 in
/-- The computation with real numbers only. Here g and h are the logarithms of the two values of
the Gamma function. -/
lemma ratio_core {N M m e p t g h C : ℝ} (hC : 0 < C) (hMN : M+m = N) (hM4 : 4 ≤ M) (hm0 : 0 ≤ m)
    (hmN : 16*m ≤ N) (he0 : 0 ≤ e) (heN : e ≤ N) (hp0 : 0 ≤ p) (hpe : p ≤ m*e) (ht1 : 1 ≤ t) (ht3 : t ≤ 3)
    (hg : (3*(N-1)/2-1/2)*log (3*(N-1)/2) - 3*(N-1)/2 - C ≤ g)
    (hh : h ≤ (3*(M-1)/2-1/2)*log (3*(M-1)/2) - 3*(M-1)/2 + C) :
    -(2*C+100)*(1 + ((e-3*m/t-3*(1-1/t)*N)^2 + p)/N) ≤
      -((t-1)/2)*(3*N-e) + (g - h - 3*m/2*log (π*(3*N)) + 3/2*log (N/M) +
        (3*(N-1)-3*m-2)/2*log (1-(e+p/M)/(3*N))) + 3*M/2*log t + 3*m/2*log (2*π) + e/2 := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hMN2 : N ≤ 2*M := by linarith
  obtain ⟨P,hP⟩ : ∃ P, P = p/M := ⟨_,rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPM : P*M = p := by rw [hP]; field_simp
  have hP8 : P ≤ N/8 := by
    rw [hP,div_le_iff₀ hM0]
    have h1 : m*e ≤ N/16*N := mul_le_mul (by linarith) heN he0 (by linarith)
    nlinarith
  obtain ⟨E,hE⟩ : ∃ E, E = 3*N-e-P := ⟨_,rfl⟩
  have hEN : N ≤ E := by linarith
  have hE3 : E ≤ 3*N := by linarith
  have hE0 : 0 < E := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨y,hy⟩ : ∃ y, y = 3*(M-1)/2 := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X, X = 3*(N-1)/2 := ⟨_,rfl⟩
  obtain ⟨z,hz⟩ : ∃ z, z = E*t/2 := ⟨_,rfl⟩
  rw [← hX] at hg
  rw [← hy] at hh
  have hy1 : 1 ≤ y := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hy0 : 0 < y := by linarith
  have hX0 : 0 < X := by linarith
  have hEt : N*1 ≤ E*t := mul_le_mul hEN ht1 zero_le_one hE0.le
  have hNz : N/2 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hquot : 1-(e+p/M)/(3*N) = E/(3*N) := by
    rw [← hP,hE]; field_simp; ring
  have e2' : (3*(N-1)-3*m-2)/2 = y-1 := by linarith
  rw [hquot,e2']
  obtain ⟨L,hL⟩ : ∃ L, L = log (3*N/2) := ⟨_,rfl⟩
  have hNX : 3*N/2 = X+3/2 := by linarith
  have hl1 : log (π*(3*N)) = log (2*π) + L := by
    rw [hL,← log_mul (by positivity) (by positivity)]; congr 1; ring
  have hl2 : log (E/(3*N)) = log (z/y) + log y - log t - L := by
    have a1 : log (E/(3*N)) = log E - (log 2 + L) := by
      rw [hL,log_div hE0.ne' (by positivity),← log_mul two_ne_zero (by positivity)]
      congr 2; ring
    have a2 : log z = log E + log t - log 2 := by
      rw [hz,log_div (by positivity) two_ne_zero,log_mul hE0.ne' ht0.ne']
    rw [a1,log_div hz0.ne' hy0.ne',a2]
    ring
  have hl3 : 0 ≤ log (N/M) := log_nonneg (by rw [one_le_div hM0]; linarith)
  have hlt0 : 0 ≤ log t := log_nonneg ht1
  have q1 : -4 ≤ (X-1/2)*(log X - L) := by
    have h1 : log ((X+3/2)/X) ≤ (X+3/2)/X - 1 := log_le_sub_one_of_pos (by positivity)
    rw [quotient_one hX0,log_div (by positivity) hX0.ne',← hNX,← hL] at h1
    have h3 : (X-1/2)*(L-log X) ≤ (X-1/2)*(3/2/X) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (X-1/2)*(3/2/X) ≤ 3/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hX0]; linarith
    linarith
  have q2 : 0 ≤ L - log y := by
    rw [hL]; exact sub_nonneg.mpr (log_le_log hy0 (by linarith))
  have q3 : log (z/y) ≤ 8 := by
    have h0 : E*t ≤ 3*N*3 := mul_le_mul hE3 ht3 ht0.le (by linarith)
    have h1 : z ≤ 9*y := by linarith
    have h2 : z/y ≤ 9 := by rwa [div_le_iff₀ hy0]
    linarith [log_le_sub_one_of_pos (show 0 < z/y by positivity)]
  have q4 := log_quotient hy0 hz0
  obtain ⟨Y,hY⟩ : ∃ Y, Y = e-3*m/t-3*(1-1/t)*N := ⟨_,rfl⟩
  have q5 : z - y = 3/2 - t/2*(Y + P) := by
    have a1 : t*Y = e*t-3*m-3*(t-1)*N := by rw [hY]; field_simp
    have a2 : z = (3*N-e-P)*t/2 := by rw [hz,hE]
    rw [a2,hy]
    linear_combination (1/2:ℝ)*a1 - (3/2:ℝ)*hMN
  have hP2 : P^2 ≤ p := by
    rw [← hPM]
    have : P ≤ M := by linarith
    have h1 := mul_le_mul_of_nonneg_left this hP0
    rw [sq]; exact h1
  rw [← hY]
  obtain ⟨Ψ,hΨ⟩ : ∃ Ψ, Ψ = (Y^2+p)/N := ⟨_,rfl⟩
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; positivity
  have hΨN : Ψ*N = Y^2+p := by rw [hΨ]; field_simp
  have q6 : (z-y)^2/z ≤ 80*Ψ + 20 := by
    rw [div_le_iff₀ hz0]
    have h1 : (z-y)^2 ≤ 9/2 + 9*(Y^2+p) := by
      have b1 : (z-y)^2 ≤ 2*(3/2)^2 + 2*(t/2*(Y+P))^2 := by
        rw [q5]; nlinarith [sq_nonneg (3/2 + t/2*(Y+P))]
      have b2 : (t/2*(Y+P))^2 ≤ (9/4)*(Y+P)^2 := by
        rw [mul_pow]
        have ht9 : t^2 ≤ 9 := by
          have := pow_le_pow_left₀ ht0.le ht3 2
          linarith
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have b3 : (Y+P)^2 ≤ 2*Y^2+2*P^2 := by nlinarith [sq_nonneg (Y-P)]
      linarith
    have h5 : (80*Ψ+20)*(N/2) ≤ (80*Ψ+20)*z := mul_le_mul_of_nonneg_left hNz (by linarith)
    have h7 : 0 ≤ Y^2+p := by positivity
    linarith
  have q7 : t*P/2 ≤ 4*Ψ := by
    have h1 : P*N ≤ 2*p := by
      have := mul_le_mul_of_nonneg_left hMN2 hP0
      rw [← hPM]; linarith
    have h2 : P*N ≤ 2*(Ψ*N) := by linarith [sq_nonneg Y]
    have h3 : P ≤ 2*Ψ := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.mp hn) hN0
      linarith
    have h4 : t*P ≤ 3*P := mul_le_mul_of_nonneg_right ht3 hP0
    linarith
  have key : -((t-1)/2)*(3*N-e) + (g - h - 3*m/2*log (π*(3*N)) + 3/2*log (N/M) +
        (y-1)*log (E/(3*N))) + 3*M/2*log t + 3*m/2*log (2*π) + e/2 =
      (g - ((X-1/2)*log X - X)) - (h - ((y-1/2)*log y - y)) + (X-1/2)*(log X - L) + (1/2)*(L-log y) +
      (y*log (z/y) + y - z) - log (z/y) + 3/2*log (N/M) + 5/2*log t - t*P/2 + 3/2 := by
    rw [hl1,hl2]
    have a1 : 3*m/2 = X-y := by linarith
    have a2 : 3*M/2 = y+3/2 := by linarith
    have a3 : z = (3*N-e-P)*t/2 := by rw [hz,hE]
    rw [a1,a2,a3]
    linear_combination hNX
  rw [key]
  rw [← hΨ]
  have h9 : -(2*C+100)*(1+Ψ) ≤ -(2*C+100) - 100*Ψ := by
    have : 0 ≤ C*Ψ := mul_nonneg hC.le hΨ0
    linarith
  linarith

/-- The law of the told data on the sphere is not much smaller than the law for independent
velocities. -/
theorem ratio_lower (hS : Stirling) : ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (T : Finset (Idx n)) (_ : Frame T k)
    (a : ℝ), 0 ≤ a → a ≤ 1 → 2 ≤ k → 16*T.card ≤ n+2 → ∀ x : Data T, observed x ≤ Count n →
    -C*(1 + (surplus a x^2 + ‖∑ i, x i‖^2)/Count n) ≤ logRatio a k x := by
  obtain ⟨C,hC,hS⟩ := hS
  refine ⟨2*C+100,by positivity,fun n k T r a ha ha1 hk hT x hx => ?_⟩
  have hM4 : 4 ≤ Count k := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold Count; push_cast; linarith
  have hN4 : 4 ≤ Count n := by
    have := r.count
    linarith [Nat.cast_nonneg (α:=ℝ) T.card]
  have hmN : 16*(T.card:ℝ) ≤ Count n := by unfold Count; exact_mod_cast hT
  obtain ⟨g1,_⟩ := hS (3*(Count n-1)/2) (by linarith)
  obtain ⟨_,g2⟩ := hS (3*(Count k-1)/2) (by linarith)
  have main := ratio_core (t:=1+2*a) (p:=‖∑ i, x i‖^2) hC r.count hM4 (Nat.cast_nonneg _) hmN
    (observed_nonneg x) hx (sq_nonneg _) (momentum_bound x) (by linarith) (by linarith) g1 g2
  refine main.trans (le_of_eq ?_)
  unfold logRatio logRef base dim used
  have e1 : (3*(Count n-1)-3*(T.card:ℝ))/2 = 3*(Count k-1)/2 := by rw [← r.count]; ring
  rw [e1]
  ring

end KacRelaxation.Tell
