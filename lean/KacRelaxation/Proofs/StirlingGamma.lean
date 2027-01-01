-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
open Real

namespace KacRelaxation.Tell

private lemma nonneg_of_deriv_on_ray {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (ha : f a = 0)
    (h : ∀ x : ℝ, a ≤ x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    0 ≤ f b := by
  have hd : DifferentiableOn ℝ f (Set.Ici a) := by
    intro x hx
    obtain ⟨d, hd, _⟩ := h x hx
    exact hd.differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro x hx
    obtain ⟨d, hd', hd0⟩ := h x (interior_subset hx)
    rw [hd'.deriv]
    exact hd0
  exact ha.ge.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab)

private lemma log_difference_bounds (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    2 * (y - x) / (y + x) ≤ log y - log x ∧
    log y - log x ≤ (y / x - x / y) / 2 := by
  constructor
  · apply sub_nonneg.mp
    refine nonneg_of_deriv_on_ray hxy
      (fun z => log z - log x - 2 * (z - x) / (z + x)) (by simp) ?_
    intro z hz
    have hz0 : 0 < z := hx.trans_le hz
    have hzx : 0 < z + x := by positivity
    have hi := hasDerivAt_id' z
    have hc := hasDerivAt_const z x
    refine ⟨_, ((Real.hasDerivAt_log hz0.ne').sub_const (log x)).sub
      (((hi.sub hc).const_mul 2).div (hi.add hc) hzx.ne'), ?_⟩
    calc
      0 ≤ (z - x) ^ 2 / (z * (z + x) ^ 2) := by positivity
      _ = _ := by
        simp only [Pi.sub_apply, Pi.add_apply]
        field_simp <;> ring
  · apply sub_nonneg.mp
    refine nonneg_of_deriv_on_ray hxy
      (fun z => (z / x - x / z) / 2 - (log z - log x)) (by simp) ?_
    intro z hz
    have hz0 : 0 < z := hx.trans_le hz
    have hi := hasDerivAt_id' z
    have hc := hasDerivAt_const z x
    refine ⟨_, (((hi.div_const x).sub (hc.div hi hz0.ne')).div_const 2).sub
      ((Real.hasDerivAt_log hz0.ne').sub_const (log x)), ?_⟩
    calc
      0 ≤ (z - x) ^ 2 / (2 * x * z ^ 2) := by positivity
      _ = _ := by field_simp <;> ring

private lemma log_unit_step_bounds (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1 / 2) * (log (x + 1) - log x) ∧
    (x + 1 / 2) * (log (x + 1) - log x) ≤
      1 + (1 / x - 1 / (x + 1)) := by
  obtain ⟨hl, hu⟩ := log_difference_bounds x (x + 1) hx (by linarith)
  have hm : 0 ≤ x + 1 / 2 := by positivity
  constructor
  · calc
      1 = (x + 1 / 2) * (2 * (x + 1 - x) / (x + 1 + x)) := by
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hm
  · calc
      _ ≤ (x + 1 / 2) * (((x + 1) / x - x / (x + 1)) / 2) :=
        mul_le_mul_of_nonneg_left hu hm
      _ = 1 + (1 / x - 1 / (x + 1)) / 4 := by
        field_simp <;> ring
      _ ≤ _ := by
        have hi := one_div_le_one_div_of_le hx (show x ≤ x + 1 by linarith)
        linarith

private lemma bounded_of_unit_step (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 1 2))
    (hs : ∀ x : ℝ, 1 ≤ x →
      f x - 1 / x ≤ f (x + 1) - 1 / (x + 1) ∧ f (x + 1) ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → -C ≤ f x ∧ f x ≤ C := by
  have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, le_rfl, by norm_num⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn hne hc.abs
  have hbase : ∀ x : ℝ, 1 ≤ x → x ≤ 2 →
      -(|f a| + 1) ≤ f x - 1 / x ∧ f x ≤ |f a| := by
    intro x hx hx2
    have habs : |f x| ≤ |f a| := ha ⟨hx, hx2⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hinv : 1 / x ≤ 1 := by
      apply (div_le_iff₀ hx0).mpr
      simpa using hx
    exact ⟨by linarith, hhi⟩
  have haux : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ (n : ℝ) + 2 →
      -(|f a| + 1) ≤ f x - 1 / x ∧ f x ≤ |f a| := by
    intro n
    induction n with
    | zero =>
      intro x hx hx2
      exact hbase x hx (by simpa using hx2)
    | succ n ih =>
      intro x hx hxn
      by_cases hx2 : x ≤ 2
      · exact hbase x hx hx2
      · have hx1 : 1 ≤ x - 1 := by linarith
        have hxn' : x - 1 ≤ (n : ℝ) + 2 := by
          rw [Nat.cast_succ] at hxn
          linarith
        obtain ⟨hlo, hhi⟩ := ih (x - 1) hx1 hxn'
        obtain ⟨hsl, hsu⟩ := hs (x - 1) hx1
        rw [sub_add_cancel] at hsl hsu
        exact ⟨hlo.trans hsl, hsu.trans hhi⟩
  refine ⟨|f a| + 1, by positivity, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  obtain ⟨hlo, hhi⟩ := haux n x hx (by linarith)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hinv : 0 < 1 / x := by positivity
  constructor <;> linarith

/-- Stirling's formula for the Gamma function, as two bounds with a bounded error. -/
theorem stirling_gamma : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (x-1/2)*log x - x - C ≤ log (Real.Gamma x) ∧ log (Real.Gamma x) ≤ (x-1/2)*log x - x + C := by
  let E : ℝ → ℝ := fun x => log (Real.Gamma x) - ((x - 1 / 2) * log x - x)
  have hc : ContinuousOn E (Set.Icc 1 2) := by
    have hG : ContinuousOn (fun x : ℝ => log (Real.Gamma x)) (Set.Ioi 0) :=
      Real.convexOn_log_Gamma.continuousOn isOpen_Ioi
    have hi : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := by
      intro x hx
      exact lt_of_lt_of_le zero_lt_one hx.1
    have hl : ContinuousOn log (Set.Icc (1 : ℝ) 2) := by
      intro x hx
      have hx0 : 0 < x := hi hx
      exact (Real.continuousAt_log hx0.ne').continuousWithinAt
    have hlin : ContinuousOn (fun x : ℝ => x - 1 / 2) (Set.Icc 1 2) := by
      fun_prop
    exact (hG.mono hi).sub ((hlin.mul hl).sub continuousOn_id)
  have hs : ∀ x : ℝ, 1 ≤ x →
      E x - 1 / x ≤ E (x + 1) - 1 / (x + 1) ∧ E (x + 1) ≤ E x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hrec : log (Real.Gamma (x + 1)) = log x + log (Real.Gamma x) := by
      rw [Real.Gamma_add_one]
      · exact Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne'
      · exact hx0.ne'
    obtain ⟨hl, hu⟩ := log_unit_step_bounds x hx0
    dsimp only [E]
    rw [hrec]
    constructor
    · linarith only [hu]
    · linarith only [hl]
  obtain ⟨C, hC, hbound⟩ := bounded_of_unit_step E hc hs
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨hlo, hhi⟩ := hbound x hx
  dsimp only [E] at hlo hhi
  constructor <;> linarith

end KacRelaxation.Tell
