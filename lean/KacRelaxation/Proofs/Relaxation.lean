-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EvolutionRate
public import KacRelaxation.Proofs.EntropyFatou
public import KacRelaxation.Proofs.L1Subseq
public import KacRelaxation.Proofs.Truncate
public import KacRelaxation.Proofs.TruncateEntropy

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Ω → ℝ) → Prop} {P : Flow Ω}

theorem finite_entropy_rate (he : Evolution μ S P)
    {T : ℝ} (hT : 0 < T)
    (half : ∀ f, Density μ f → Bdd μ f → S f → H μ (P T f) ≤ H μ f / 2)
    {f : Ω → ℝ} (hf : Density μ f) (hs : S f) (hi : FiniteH μ f)
    {t : ℝ} (ht : 0 ≤ t) :
    FiniteH μ (P t f) ∧ H μ (P t f) ≤ expFactor (log 2 / T) t * H μ f := by
  let g := fill μ f
  have hd (j : ℕ) : Density μ (g j) := (fill_density hf j).1
  have hb (j : ℕ) : Bdd μ (g j) := (fill_density hf j).2.1
  have hsg (j : ℕ) : S (g j) :=
    he.stable f hs (fun y => min y (j : ℝ) + (1 - mass μ (clip f j)))
  have hlim := fill_tendsto hf
  have hE := dominated_entropy hf hi hd (fun j => (fill_density hf j).2.2) hlim.1
  have hl : Tendsto (fun j => distOne μ (P t (g j)) (P t f)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim.2
      (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun j => he.contract t ht (g j) f (hd j) (hsg j) hf hs)
  have hpf := he.density t ht f hf hs
  have hpg (j : ℕ) := he.density t ht (g j) (hd j) (hsg j)
  obtain ⟨k, hk, hae⟩ := distOne_subseq hpf hpg hl
  have hpb (j : ℕ) : Bdd μ (P t (g j)) :=
    ((he.act t ht).maps (g j) ⟨(hd j).meas, (hd j).nonneg, hb j⟩).bdd
  exact entropy_fatou hpf (fun j => hpg (k j)) (fun j => hpb (k j)) hae
    (mul_nonneg (by unfold expFactor; positivity) (H_nonneg hf))
    (tendsto_const_nhds.mul (hE.comp hk.tendsto_atTop))
    (fun j => evolution_rate he hT half (hd (k j)) (hb (k j)) (hsg (k j)) t ht)

/-- Both angular regimes use the same implication from a uniform spectral gap
and a uniform additive-error bound for the identified evolution. -/
theorem relaxation_of_forgets {γ : ℝ} {b : Kernel} {Q : GasFlow}
    (he : Propagates γ b Q) (hs : Spectral Q) (hd : Forgets Q) :
    ∃ c : ℝ, 0 < c ∧ Relaxation γ b c := by
  obtain ⟨T, hT, half⟩ := uniform_half he.1 hs hd
  refine ⟨log 2 / T, div_pos (log_pos (by norm_num)) hT, ?_⟩
  intro n F hF hi t ht
  letI := gas_probability n
  have hzero : Density (πN n) (F 0) ∧ Symmetric (πN n) (F 0) := by
    rcases hF with ⟨_, hcut, hsym⟩ | ⟨hlim, hsym, _⟩
    · exact ⟨hcut.1 0 le_rfl, hsym⟩
    · exact ⟨hlim 0 le_rfl, hsym⟩
  have hEq := he.2 n F hF t ht
  obtain ⟨hfin, hdec⟩ := finite_entropy_rate (he.1 n) hT (half n) hzero.1 hzero.2 hi ht
  constructor
  · apply Integrable.congr hfin
    filter_upwards [hEq] with x hx
    simp only [hx]
  · unfold h
    rw [entropy_congr hEq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdec (by unfold Count; positivity)

end KacRelaxation.Tightening
