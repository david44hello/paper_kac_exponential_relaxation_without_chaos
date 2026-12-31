-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.StretchStep
public import KacRelaxation.Proofs.StretchSelect
public import KacRelaxation.Proofs.StretchError
public import KacRelaxation.Proofs.StretchTime
public import KacRelaxation.Proofs.CreationTail
public import KacRelaxation.Proofs.ProfileLower
public import KacRelaxation.Proofs.GasConsequences

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem hard_decay_of_creation {γ a m : ℝ} {b : Kernel}
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hb : Profile b) (hl : Lower b a m)
    (hstat : Static γ a m) (entropy : GasEntropyLaw γ b)
    (creation : Creation γ b) : HardDecay γ b := by
  obtain ⟨A, hA, hpoint⟩ := hstat
  obtain ⟨T, M, d, hT, hM, hd, hd', htail⟩ := creation_tail hγ creation
  have hp : 0 < γ/2 := by positivity
  have hpl : γ/2 ≤ 1 := by linarith
  obtain ⟨B, hB, herr⟩ := stretch_error hp hpl hd hd' hA hM
  obtain ⟨R, hR, hsel⟩ := stretch_select hp hpl hd
  have hB' : 1 ≤ B := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hB
  obtain ⟨C, hC, htime⟩ := stretch_time hp hT hB' (zero_lt_one.trans_le hA)
    (show 0 < 4*R by positivity)
  refine ⟨C, hC, ?_⟩
  intro n F K hK hF hcap t ht
  let _ := gas_probability n
  have hdens : ∀ r : ℝ, 0 ≤ r → Density (πN n) (F r) := by
    rcases hF with hcut | hlim
    · exact hcut.2.1.1
    · exact hlim.1
  obtain ⟨hprop, hdiss⟩ := entropy n F K hK hF hcap
  have hbd (s : ℝ) (hs : 0 ≤ s) : h (πN n) (F s) ≤ K :=
    entropy_cap (hdens s hs) (hprop s hs).1
  refine ⟨finite_of_bdd (hdens t ht.le) ⟨_, (hprop t ht.le).1⟩,
    htime K (fun s => h (πN n) (F s)) hK hbd ?_ t ht⟩
  have hBig : 0 < B * (1+K) := by have := zero_lt_one.trans_le hB'; positivity
  have hmax : K ≤ B * (1+K) / exp 1 := by
    rw [le_div_iff₀ (exp_pos _), mul_comm K]
    exact mul_le_mul hB (by linarith) hK (zero_le_one.trans hB')
  refine stretch_step hp hpl hT.le (exp_pos (A*(1+K))) hBig hR hdiss
    (fun r hr => ⟨div_nonneg (H_nonneg (hdens r hr)) (by unfold Count; positivity),
      (hbd r hr).trans hmax⟩) (fun x => hsel x _) ?_
  intro r L hr hL hfinite
  have hr0 := hT.le.trans hr
  have ht' := htail n F hF ⟨_, hcap⟩ r L hr hL
  have hraw := hpoint b hb hl n (F r) K L hK hL (hdens r hr0)
    (hprop r hr0).2 (hprop r hr0).1 hfinite
  rw [costFactor, if_neg hγ.ne', add_assoc] at hraw
  exact hraw.trans (add_le_add le_rfl (herr K L _ hK hL ht'))

/-- Positive-power branch of Theorem 4.1, conditional on the comparison,
dissipation and moment creation estimates. -/
theorem thm_hs_positive {γ : ℝ} {b : Kernel}
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hb : Profile b)
    (few : ∀ a m, Lower b a m → FewParticles γ a m) (weights : WeightedTriples)
    (cold : ∀ a m, Lower b a m → ColdTriples γ a m) (linear : GasLinear γ)
    (entropy : GasEntropyLaw γ b) (creation : Creation γ b) : HardDecay γ b := by
  obtain ⟨a, m, hl⟩ := profile_lower hb
  have ho := order_of_triples hγ.le hγ' weights (cold a m hl) (few a m hl)
  exact hard_decay_of_creation hγ hγ' hb hl
    (static_of_linear hγ.le hγ' linear (cold a m hl) ho) entropy creation

end KacRelaxation
