-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

private lemma count_pos (n : ℕ) : 0 < Count n := by
  unfold Count
  positivity

private lemma count_succ (n : ℕ) : Count (n+1) = Count n + 1 := by
  simp only [Count, Nat.cast_add, Nat.cast_one]
  ring

private lemma count_inv_limit :
    Tendsto (fun n : ℕ => (Count n)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto Count atTop atTop :=
    (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 2)
  exact tendsto_inv_atTop_zero.comp ht

private lemma sqrt_count_ratio_limit :
    Tendsto (fun n : ℕ => √(Count (n+1)) / √(Count n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) + (Count n)⁻¹)
      atTop (𝓝 (1 + 0 : ℝ)) :=
    tendsto_const_nhds.add count_inv_limit
  rw [add_zero] at ht
  have hu := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp ht
  rw [Real.sqrt_one] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  change √(1 + (Count n)⁻¹) = √(Count (n+1)) / √(Count n)
  rw [← Real.sqrt_div (count_pos (n+1)).le, count_succ, add_div,
    div_self (count_pos n).ne', one_div]

private lemma local_scaled {s : ℕ → ℝ → ℝ} (hs : LocalNormal s) :
    ∃ c : ℝ, 0 < c ∧
      (∀ z : ℝ, Tendsto (fun n => √(Count n) * s n (Count n - z))
        atTop (𝓝 c)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
        0 ≤ √(Count n) * s n (Count n - z) ∧
        √(Count n) * s n (Count n - z) ≤ c + c / 8) := by
  rcases hs with ⟨_, hs0, c, b, hc, hb, herr⟩
  refine ⟨c, hc, ?_, ?_⟩
  · intro z
    have he : Tendsto (fun n : ℕ => -(z^2) / (b * Count n))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (-(z^2) / b) * (Count n)⁻¹)
          atTop (𝓝 ((-(z^2) / b) * 0)) :=
        tendsto_const_nhds.mul count_inv_limit
      rw [mul_zero] at ht
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      rw [← div_eq_mul_inv, div_div]
    have hgauss : Tendsto (fun n : ℕ => c * exp (-(z^2) / (b * Count n)))
        atTop (𝓝 (c * exp 0)) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp he)
    rw [Real.exp_zero, mul_one] at hgauss
    have herror : Tendsto (fun n : ℕ =>
        √(Count n) * s n (Count n - z) -
          c * exp (-(z^2) / (b * Count n))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr ?_
      intro ε hε
      filter_upwards [herr (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hn z) (half_lt_self hε)
    have hsum := herror.add hgauss
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    exact sub_add_cancel _ _
  · filter_upwards [herr (c / 8) (by positivity)] with n hn
    intro z
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (hs0 _ _), ?_⟩
    have he : -(z^2) / (b * Count n) ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr
        (div_nonneg (sq_nonneg z) (mul_nonneg hb.le (count_pos n).le))
    have hfactor := Real.exp_le_exp.mpr he
    rw [Real.exp_zero] at hfactor
    have hmul := mul_le_mul_of_nonneg_left hfactor hc.le
    have hdiff := (abs_le.mp (hn z)).2
    linarith only [hmul, hdiff]

private lemma scaled_quotient (a b u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    a / b = (u * a) / (v * b) * (v / u) := by
  rw [div_mul_div_comm, mul_right_comm u a v, mul_right_comm v b u,
    mul_comm v u, mul_div_mul_left _ _ (mul_ne_zero hu hv)]

private lemma ratio_scaled (s : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ratio s n x =
      (√(Count n) * s n (Count n - (x^2 - 1))) /
        (√(Count (n+1)) * s (n+1) (Count (n+1))) *
        (√(Count (n+1)) / √(Count n)) := by
  have hx : Count (n+1) - x^2 = Count n - (x^2 - 1) := by
    rw [count_succ]
    ring
  rw [ratio, hx]
  exact scaled_quotient _ _ _ _
    (Real.sqrt_pos.mpr (count_pos n)).ne'
    (Real.sqrt_pos.mpr (count_pos (n+1))).ne'

theorem local_ratio {s : ℕ → ℝ → ℝ} (hs : LocalNormal s) :
    (∀ x : ℝ, Tendsto (fun n => ratio s n x) atTop (𝓝 1)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ ratio s n x ∧ ratio s n x ≤ 2) := by
  obtain ⟨c, hc, hlim, hbnd⟩ := local_scaled hs
  have hcenter : Tendsto (fun n : ℕ => √(Count n) * s n (Count n))
      atTop (𝓝 c) := by
    simpa only [sub_zero] using hlim 0
  have hden : Tendsto (fun n : ℕ =>
      √(Count (n+1)) * s (n+1) (Count (n+1))) atTop (𝓝 c) :=
    hcenter.comp (tendsto_add_atTop_nat 1)
  constructor
  · intro x
    have ht : Tendsto (fun n : ℕ =>
        (√(Count n) * s n (Count n - (x^2 - 1))) /
          (√(Count (n+1)) * s (n+1) (Count (n+1))) *
          (√(Count (n+1)) / √(Count n)))
        atTop (𝓝 (c / c * 1)) :=
      ((hlim (x^2 - 1)).div hden hc.ne').mul sqrt_count_ratio_limit
    rw [div_self hc.ne', one_mul] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (ratio_scaled s n x).symm
  · have hdenpos : ∀ᶠ n : ℕ in atTop,
        0 < √(Count (n+1)) * s (n+1) (Count (n+1)) :=
      hden.eventually_mem (Ioi_mem_nhds hc)
    have hu : Tendsto (fun n : ℕ =>
        (c + c / 8) / (√(Count (n+1)) * s (n+1) (Count (n+1))) *
          (√(Count (n+1)) / √(Count n)))
        atTop (𝓝 ((c + c / 8) / c * 1)) :=
      (tendsto_const_nhds.div hden hc.ne').mul sqrt_count_ratio_limit
    have hlt : (c + c / 8) / c * 1 < 2 := by
      rw [mul_one, div_lt_iff₀ hc]
      linarith
    have hevent : ∀ᶠ n : ℕ in atTop,
        (c + c / 8) / (√(Count (n+1)) * s (n+1) (Count (n+1))) *
          (√(Count (n+1)) / √(Count n)) < 2 :=
      hu.eventually_mem (Iio_mem_nhds hlt)
    filter_upwards [hbnd, hdenpos, hevent] with n hn hd hu'
    intro x
    rw [ratio_scaled]
    have hfac : 0 ≤ √(Count (n+1)) / √(Count n) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    obtain ⟨hlo, hhi⟩ := hn (x^2 - 1)
    refine ⟨mul_nonneg (div_nonneg hlo hd.le) hfac, ?_⟩
    exact le_trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhi hd.le) hfac)
      hu'.le

theorem normalizer_limit {s g : ℕ → ℝ → ℝ} {p : Temp} (hs : LocalNormal s)
    (hg : LocalNormal g) (h : p.Coarea s g) : p.ZLimit := by
  obtain ⟨a, ha, hslim, _⟩ := local_scaled hs
  obtain ⟨b, hb, hglim, _⟩ := local_scaled hg
  have hnum : Tendsto (fun n : ℕ => √(Count n) * s n (Count n))
      atTop (𝓝 a) := by
    simpa only [sub_zero] using hslim 0
  have hden : Tendsto (fun n : ℕ => √(Count n) * g n (Count n))
      atTop (𝓝 b) := by
    simpa only [sub_zero] using hglim 0
  have hdiv : Tendsto (fun n : ℕ => s n (Count n) / g n (Count n))
      atTop (𝓝 (a / b)) := by
    refine (hnum.div hden hb.ne').congr' (Eventually.of_forall fun n => ?_)
    exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (count_pos n)).ne'
  have hab : 0 < a / b := div_pos ha hb
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < s n (Count n) / g n (Count n) :=
    hdiv.eventually_mem (Ioi_mem_nhds hab)
  have hlog : Tendsto (fun n : ℕ => log (s n (Count n) / g n (Count n)))
      atTop (𝓝 (log (a / b))) :=
    (Real.continuousAt_log hab.ne').tendsto.comp hdiv
  have ht := hlog.mul count_inv_limit
  rw [mul_zero] at ht
  have hu : Tendsto (fun n : ℕ =>
      -p.α + log (s n (Count n) / g n (Count n)) * (Count n)⁻¹)
      atTop (𝓝 (-p.α + 0)) :=
    tendsto_const_nhds.add ht
  rw [add_zero] at hu
  unfold ZLimit
  refine hu.congr' ?_
  filter_upwards [hpos] with n hn
  rw [h.1 n, Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp,
    add_div, mul_div_assoc, div_self (count_pos n).ne', mul_one,
    ← div_eq_mul_inv]

end Temp

end KacRelaxation
