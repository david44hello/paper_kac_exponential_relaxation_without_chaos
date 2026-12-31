-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

private lemma scale_log_cutoff {k : ℝ} (hk : 1 < k) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      2 * (k + 1) * log T < T / 4 := by
  let b := 16 * (k + 1)
  have hb : 0 < b := by
    dsimp [b]
    linarith
  refine ⟨max 2 (b ^ 2), le_max_left _ _, ?_⟩
  intro T hT
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hs : 0 < √T := Real.sqrt_pos.2 hTpos
  have hbs : b ≤ √T := by
    calc
      b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ √T := Real.sqrt_le_sqrt ((le_max_right _ _).trans hT)
  have hprod := mul_le_mul_of_nonneg_right hbs hs.le
  rw [Real.mul_self_sqrt hTpos.le] at hprod
  have hlog : log T = 2 * log (√T) := by
    calc
      log T = log (√T * √T) := by rw [Real.mul_self_sqrt hTpos.le]
      _ = 2 * log (√T) := by
        rw [Real.log_mul hs.ne' hs.ne', two_mul]
  have hlt : log (√T) < √T := by
    linarith only [Real.log_le_sub_one_of_pos hs]
  calc
    2 * (k + 1) * log T = 4 * (k + 1) * log (√T) := by
      rw [hlog]
      ring
    _ < 4 * (k + 1) * √T :=
      mul_lt_mul_of_pos_left hlt (by linarith only [hk])
    _ = b * √T / 4 := by
      dsimp [b]
      ring
    _ ≤ T / 4 := by linarith only [hprod]

private lemma scale_temperature {k G T₀ u M : ℝ} (hk : 1 < k) (hG : 1 ≤ G)
    (h₀ : 2 ≤ T₀) (hu : 0 < u) (hu₀ : u ≤ 1 / (8 * T₀ ^ (k - 1)))
    (hM : 4 * G ≤ M) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ^ (k - 1) = M / (32 * G * u) ∧
      1 / (8 * u) ≤ T ^ (k - 1) := by
  have hGpos : 0 < G := by linarith
  have hMpos : 0 < M := by linarith
  have h₀pos : 0 < T₀ := by linarith
  have hbase : 0 < M / (32 * G * u) := by positivity
  have hlow : 1 / (8 * u) ≤ M / (32 * G * u) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * u)
      (by positivity : 0 < 32 * G * u)]
    calc
      1 * (32 * G * u) = 4 * G * (8 * u) := by ring
      _ ≤ M * (8 * u) := mul_le_mul_of_nonneg_right hM (by positivity)
  have hcut : T₀ ^ (k - 1) ≤ 1 / (8 * u) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * u)]
    calc
      T₀ ^ (k - 1) * (8 * u) = u * (8 * T₀ ^ (k - 1)) := by ring
      _ ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 8 * T₀ ^ (k - 1))).mp hu₀
  let T := (M / (32 * G * u)) ^ (1 / (k - 1))
  have hTpos : 0 < T := by
    dsimp [T]
    positivity
  have hpow : T ^ (k - 1) = M / (32 * G * u) := by
    dsimp [T]
    rw [← Real.rpow_mul hbase.le, div_mul_cancel₀ _ (sub_pos.mpr hk).ne',
      Real.rpow_one]
  have hlowT : 1 / (8 * u) ≤ T ^ (k - 1) := by
    rw [hpow]
    exact hlow
  refine ⟨T, ?_, hpow, hlowT⟩
  by_contra! h
  exact (not_lt_of_ge (hcut.trans hlowT))
    (Real.rpow_lt_rpow hTpos.le h (sub_pos.mpr hk))

private lemma scale_mixture {u T : ℝ} (hu : 0 < u) (hu₀ : u ≤ 1 / 16)
    (hT : 2 ≤ T) :
    ∃ p : Temp, p.T = T ∧ p.δ * T = 8 * u := by
  have hTpos : 0 < T := by linarith
  let δ := 8 * u / T
  have hd : 0 < δ := by
    dsimp [δ]
    positivity
  have hdt : δ * T = 8 * u := div_mul_cancel₀ _ hTpos.ne'
  have hs : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_iff₀ hTpos]
    linarith
  have hc : 0 < 1 - δ := by linarith
  let a := (1 - δ * T) / (1 - δ)
  have hcold : 1 / 2 ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ hc]
    linarith only [hdt, hu₀, hd]
  have hcool : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hT hd.le, hd]
  have hunit : (1 - δ) * a + δ * T = 1 := by
    dsimp [a]
    rw [mul_comm (1 - δ), div_mul_cancel₀ _ hc.ne']
    ring
  exact ⟨⟨δ, a, T, hd, hs, hcold, hcool, hT, hunit⟩, rfl, hdt⟩

private lemma scale_log_bound {k u : ℝ} (p : Temp) (hu : 0 < u)
    (hδ : p.δ * p.T = 8 * u) (hlow : 1 / (8 * u) ≤ p.T ^ (k - 1)) :
    p.L ≤ (k + 1) * log p.T := by
  have hT : 0 < p.T := by linarith [p.large]
  have hd : 0 < p.δ := p.hot
  have harg : p.T / p.δ ≤ p.T ^ (k + 1) := by
    calc
      p.T / p.δ = p.T * p.T * (1 / (8 * u)) := by
        rw [← hδ]
        field_simp <;> ring
      _ ≤ p.T * p.T * p.T ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = p.T ^ (k + 1) := by
        rw [Real.rpow_sub hT, Real.rpow_add hT, Real.rpow_one]
        field_simp <;> ring
  calc
    p.L ≤ log (p.T ^ (k + 1)) :=
      Real.log_le_log (div_pos hT hd) harg
    _ = (k + 1) * log p.T := Real.log_rpow hT _

private lemma scale_log_ratio {k G u M : ℝ} (p : Temp)
    (hk : 1 < k) (hG : 1 ≤ G) (hu : 0 < u) (hM : 0 < M)
    (hpow : p.T ^ (k - 1) = M / (32 * G * u))
    (hL : p.L ≤ (k + 1) * log p.T) :
    p.L ≤ ((k + 1) / (k - 1)) * log (M / u) := by
  have hT : 0 < p.T := by linarith [p.large]
  have hk₁ : 0 < k - 1 := sub_pos.mpr hk
  have hden : u ≤ 32 * G * u := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 32 * G by linarith) hu.le
  have hle : p.T ^ (k - 1) ≤ M / u := by
    rw [hpow]
    exact div_le_div_of_nonneg_left hM.le hu hden
  have hlog : (k - 1) * log p.T ≤ log (M / u) := by
    rw [← Real.log_rpow hT]
    exact Real.log_le_log (by positivity) hle
  have hratio : 0 < (k + 1) / (k - 1) :=
    div_pos (by linarith) hk₁
  calc
    p.L ≤ (k + 1) * log p.T := hL
    _ = ((k + 1) / (k - 1)) * ((k - 1) * log p.T) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hk₁.ne']
    _ ≤ ((k + 1) / (k - 1)) * log (M / u) :=
      mul_le_mul_of_nonneg_left hlog hratio.le

private lemma scale_entropy {k u : ℝ} (p : Temp) (hu : 0 < u)
    (hδ : p.δ * p.T = 8 * u) (hL : p.L ≤ (k + 1) * log p.T)
    (hcut : 2 * (k + 1) * log p.T < p.T / 4) :
    u < p.δ * p.T / 2 - 2 * p.δ * p.L := by
  have hsmall : 2 * p.L < p.T / 4 := by
    rw [mul_assoc] at hcut
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 2)) hcut
  calc
    u < p.δ * p.T / 4 := by
      rw [hδ]
      linarith only [hu]
    _ = p.δ * p.T / 2 - p.δ * (p.T / 4) := by ring
    _ < p.δ * p.T / 2 - p.δ * (2 * p.L) := by
      linarith only [mul_lt_mul_of_pos_left hsmall p.hot]
    _ = p.δ * p.T / 2 - 2 * p.δ * p.L := by ring

private lemma scale_moment {k G u M : ℝ} (p : Temp)
    (hG : 0 < G) (hu : 0 < u) (hM : 4 * G ≤ M)
    (hδ : p.δ * p.T = 8 * u)
    (hpow : p.T ^ (k - 1) = M / (32 * G * u)) :
    G * (1 + p.δ * p.T ^ k) < M := by
  have hT : 0 < p.T := by linarith [p.large]
  have hhot : G * (p.δ * p.T ^ k) = M / 4 := by
    calc
      G * (p.δ * p.T ^ k) = G * (p.δ * p.T) * p.T ^ (k - 1) := by
        rw [Real.rpow_sub hT, Real.rpow_one]
        field_simp <;> ring
      _ = M / 4 := by
        rw [hδ, hpow]
        field_simp <;> ring
  rw [mul_add, mul_one, hhot]
  linarith only [hG, hM]

private lemma scale_weight {k G u M : ℝ} (p : Temp)
    (hk : 1 < k) (hG : 0 < G) (hu : 0 < u) (hM : 0 < M)
    (hδ : p.δ * p.T = 8 * u)
    (hpow : p.T ^ (k - 1) = M / (32 * G * u)) :
    p.δ = 8 * (32 * G) ^ (1 / (k - 1)) * (u ^ k / M) ^ (1 / (k - 1)) := by
  have hT : 0 < p.T := by linarith [p.large]
  have hA : 0 < 32 * G := by positivity
  have hB : 0 < u ^ k / M := by positivity
  have hinv : (k - 1) * (1 / (k - 1)) = 1 := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr hk).ne']
  have hprod : 32 * G * (u ^ k / M) * p.T ^ (k - 1) = u ^ (k - 1) := by
    rw [hpow, Real.rpow_sub hu, Real.rpow_one]
    field_simp <;> ring
  have hrootT : (p.T ^ (k - 1)) ^ (1 / (k - 1)) = p.T := by
    rw [← Real.rpow_mul hT.le, hinv, Real.rpow_one]
  have hscale :
      (32 * G) ^ (1 / (k - 1)) * (u ^ k / M) ^ (1 / (k - 1)) * p.T = u := by
    calc
      _ = (32 * G * (u ^ k / M) * p.T ^ (k - 1)) ^ (1 / (k - 1)) := by
        rw [Real.mul_rpow (mul_pos hA hB).le
          (Real.rpow_pos_of_pos hT (k - 1)).le,
          Real.mul_rpow hA.le hB.le, hrootT]
      _ = u := by
        rw [hprod, ← Real.rpow_mul hu.le, hinv, Real.rpow_one]
  apply mul_right_cancel₀ hT.ne'
  calc
    p.δ * p.T = 8 * u := hδ
    _ = 8 * ((32 * G) ^ (1 / (k - 1)) *
        (u ^ k / M) ^ (1 / (k - 1)) * p.T) :=
      congrArg (fun x : ℝ => 8 * x) hscale.symm
    _ = _ := by ring

theorem scale_choice {k G : ℝ} (hk : 1 < k) (hG : 1 ≤ G) :
    ∃ C M₀ h₀ : ℝ, 0 < C ∧ 0 < M₀ ∧ 0 < h₀ ∧ ∀ u M : ℝ, 0 < u → u ≤ h₀ → M₀ ≤ M →
      ∃ p : Temp, u < p.δ*p.T/2 - 2*p.δ*p.L ∧
        G*(1+p.δ*p.T^k) < M ∧
        32*p.δ*p.L ≤ C * (u^k/M) ^ (1/(k-1)) * log (M/u) := by
  obtain ⟨T₀, h₀, hcut⟩ := scale_log_cutoff hk
  have h₀pos : 0 < T₀ := by linarith
  have hGpos : 0 < G := by linarith
  let D := 8 * (32 * G) ^ (1 / (k - 1))
  let B := (k + 1) / (k - 1)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hB : 0 < B := div_pos (by linarith) (sub_pos.mpr hk)
  refine ⟨32 * D * B, 4 * G, min (1 / 16) (1 / (8 * T₀ ^ (k - 1))),
    by positivity, by positivity, lt_min (by norm_num) (by positivity), ?_⟩
  intro u M hu hu₀ hM
  have hMpos : 0 < M := by linarith
  obtain ⟨T, hT, hpow, hlow⟩ :=
    scale_temperature hk hG h₀ hu (hu₀.trans (min_le_right _ _)) hM
  obtain ⟨p, hpT, hδ⟩ :=
    scale_mixture hu (hu₀.trans (min_le_left _ _)) (h₀.trans hT)
  subst T
  have hL := scale_log_bound p hu hδ hlow
  refine ⟨p, scale_entropy p hu hδ hL (hcut p.T hT),
    scale_moment p hGpos hu hM hδ hpow, ?_⟩
  have hbound : p.L ≤ B * log (M / u) :=
    scale_log_ratio p hk hG hu hMpos hpow hL
  have hweight : p.δ = D * (u ^ k / M) ^ (1 / (k - 1)) :=
    scale_weight p hk hGpos hu hMpos hδ hpow
  calc
    32 * p.δ * p.L ≤ 32 * p.δ * (B * log (M / u)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num) p.hot.le)
    _ = 32 * D * B * (u ^ k / M) ^ (1 / (k - 1)) * log (M / u) := by
      rw [hweight]
      ring

end Temp

end KacRelaxation
