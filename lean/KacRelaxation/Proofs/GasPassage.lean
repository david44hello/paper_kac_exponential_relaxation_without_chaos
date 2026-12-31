-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasApprox
public import KacRelaxation.Proofs.GasSmooth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

def StableEntropy : Prop :=
  ∀ {n : ℕ} {f : Gas n → ℝ} {F : ℕ → Gas n → ℝ} {B : ℝ}, 0 < B →
    Density (πN n) f → (∀ j, Density (πN n) (F j)) → (∀ j, ∀ᵐ v ∂πN n, F j v ≤ B) →
    Tendsto (fun j => ∫ v, |F j v - f v| ∂πN n) atTop (𝓝 0) →
    (∀ᵐ v ∂πN n, f v ≤ B) ∧
      Tendsto (fun j : ℕ => smoothH (πN n) (1/((j:ℝ)+1)) (F j)) atTop (𝓝 (H (πN n) f))

theorem gas_law_of_limits (h : CollisionGeometry) (hs : StableDiss) (he : StableEntropy)
    (hp : ∀ n, ChangeCommutes n)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hj : ∀ b, Cutoff b → ∀ n, ∃ q, Jump (πN n) (gasGenerator γ b) (gasGain γ b q) q)
    (hsym : ∀ b, Cutoff b → CutSymmetry γ b) {b : Kernel} (hb : Profile b) :
    GasEntropyLaw γ b := by
  intro n F K _ hF hcap
  let _ := gas_probability n
  obtain ⟨hf,B,G,hB,hG,h0,hr,hl⟩ := gas_approximation hb hF
  let A := exp (K * Count n)
  have ha : 0 < A := exp_pos _
  have hc (j : ℕ) : ∀ t, 0 ≤ t → ∀ᵐ v ∂πN n, G j t v ≤ A := by
    obtain ⟨q,hq⟩ := hj _ (hB j) n
    refine jump_cap hq (hG j).1 ha.le ?_
    rw [h0 j]
    exact hcap
  have hent (t : ℝ) (ht : 0 ≤ t) :=
    he (F := fun j => G j t) ha (hf t ht) (fun j => (hG j).1.1 _ ht)
      (fun j => hc j t ht) (hl t ht)
  have hsym' := cut_symm_limit (hsym b)
    ((eventually_ge_atTop 1).mono fun _ hm => hsym _ (truncated_cutoff hb hm)) hF
  refine ⟨fun t ht => ⟨(hent t ht).1, hsym' t ht⟩, ?_⟩
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hε' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (j : ℕ) := smooth_gas_law h (hB j) hγ (hp n)
    (hj _ (hB j) n).choose_spec (hsym _ (hB j)) (hG j) (hε j) ha (hc j)
  refine diss_of_limit (fun j => (hd j).1) ?_ ?_ (fun j => (hd j).2)
  · intro t ht
    exact (hent t ht).2.div_const _
  · intro t ht
    exact gas_fatou h hs hb.1 (F := fun j => G j t) (fun j => (hB j).1) hr
      (hf t ht) (fun j => (hG j).1.1 _ ht) (hl t ht) hε' hε

end KacRelaxation
