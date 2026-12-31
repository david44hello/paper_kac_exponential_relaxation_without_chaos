-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapTime
public import KacRelaxation.Proofs.Halving
public import KacRelaxation.Proofs.HalfLife
public import KacRelaxation.Proofs.ActionEntropy
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Ω → ℝ) → Prop} {P : Flow Ω}

theorem entropy_congr {f g : Ω → ℝ} (h : f =ᵐ[μ] g) : H μ f = H μ g := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [hx]

/-- The spectral gap and the additive-error estimate give a single halving time
for every particle number and every bounded symmetric initial density. -/
theorem uniform_half {Q : GasFlow}
    (he : ∀ n, Evolution (πN n) (Symmetric (πN n)) (Q n))
    (hs : Spectral Q) (hd : Forgets Q) :
    ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (f : Gas n → ℝ), Density (πN n) f →
      Bdd (πN n) f → Symmetric (πN n) f → H (πN n) (Q n T f) ≤ H (πN n) f / 2 := by
  obtain ⟨C, hC⟩ := hd
  let a := max 1024 (1024*C)
  obtain ⟨T₁, hT₁⟩ := hC (1/1024) (by norm_num) (by norm_num)
  obtain ⟨T₂, hT₂⟩ := spectral_gap_time he hs a
  let T := max 1 (max T₁ T₂)
  have ht : 0 < T := lt_of_lt_of_le one_pos (le_max_left ..)
  have ht₁ : T₁ ≤ T := le_trans (le_max_left ..) (le_max_right ..)
  have ht₂ : T₂ ≤ T := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨T, ht, ?_⟩
  intro n f hf hb hsym
  let _ := gas_probability n
  have hdef : Defect (πN n) (Symmetric (πN n)) (Q n T) C := by
    intro g hg hbg hsg
    convert hT₁ T ht₁ ht.le n g hg hbg hsg using 1
    ring
  exact halve ((he n).act T ht.le) (he n).stable (le_max_left ..) (le_max_right ..)
    hdef (hT₂ T ht₂ ht.le n (gas_probability n)) hf hb hsym

theorem evolution_rate (he : Evolution μ S P)
    {T : ℝ} (hT : 0 < T)
    (half : ∀ f, Density μ f → Bdd μ f → S f → H μ (P T f) ≤ H μ f / 2)
    {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) (hs : S f) :
    ∀ t, 0 ≤ t → H μ (P t f) ≤ expFactor (log 2 / T) t * H μ f := by
  have hi := entropy_congr (he.init f hf hs)
  have hpart : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hp (s : ℝ) (h : 0 ≤ s) := ((he.act s h).maps f hpart).bdd
  have hm (s t : ℝ) (hs₀ : 0 ≤ s) (hst : s ≤ t) : H μ (P t f) ≤ H μ (P s f) := by
    have hts := sub_nonneg.mpr hst
    have hr := he.restart s (t-s) hs₀ hts f hf hs
    rw [add_sub_cancel] at hr
    exact (entropy_congr hr).le.trans
      ((he.act _ hts).entropy_le (he.density s hs₀ f hf hs) (hp s hs₀))
  have hm₂ (s : ℝ) (hs₀ : 0 ≤ s) : H μ (P (s+T) f) ≤ H μ (P s f) / 2 := by
    rw [entropy_congr (he.restart s T hs₀ hT.le f hf hs)]
    exact half _ (he.density s hs₀ f hf hs) (hp s hs₀) (he.symmetry s hs₀ f hf hs)
  intro t ht
  have h := entropy_halving_decay hT (fun s => H μ (P s f))
    (H_nonneg (he.density 0 le_rfl f hf hs)) hm hm₂ t ht
  rw [hi] at h
  exact h

end KacRelaxation.Tightening
