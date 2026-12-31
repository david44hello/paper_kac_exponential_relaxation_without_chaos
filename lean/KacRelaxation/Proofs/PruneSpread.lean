-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneMany

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ι → Ω → Measure Ω}
  {fast : ι → Set Ω} {q d : ℝ} {S B : Set Ω}

/-- A finite family of possible branches can be kept in the extra index T.
The upper bound is only needed at the initial index. -/
def Spreads (μ : Measure Ω) (K : ι → Ω → Measure Ω) (fast : ι → Set Ω)
    (Y : Set Ω) (T : Type*) (l : ℕ) (C δ : ℝ) :=
  ∀ S : Set Ω, MeasurableSet S → S ⊆ Y →
    ∃ t₀ : T, ∃ F : ℕ → T → Ω → ℝ≥0∞,
      (∀ t x, x ∈ S → 1 ≤ F 0 t x) ∧
      (∀ j t x, x ∈ Y → ∃ i, x ∈ fast i ∧ ∃ t',
        (∫⁻ y, F j t' y ∂K i x) ≤ F (j+1) t x) ∧
      ∀ x ∈ Y, F l t₀ x ≤ ENNReal.ofReal ((C * μ.real S ^ δ)^l)

lemma ratio_power {x y δ R : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : δ < 1) (hR : 0 < R) (h : x ≤ R * y * x ^ δ) :
    x ≤ R ^ (1/(1-δ)) * y ^ (1/(1-δ)) := by
  have he := sub_pos.mpr hδ
  have hle : x ^ (1-δ) ≤ R*y := by
    rw [rpow_sub hx,rpow_one]
    exact (div_le_iff₀ (rpow_pos_of_pos hx _)).mpr h
  have hm := rpow_le_rpow (rpow_nonneg hx.le _) hle
    (by positivity : (0:ℝ) ≤ 1/(1-δ))
  rwa [← rpow_mul hx.le, mul_div_cancel₀ _ he.ne',rpow_one,mul_rpow hR.le hy] at hm

lemma spread_loss {T : Type*} {Y : Set Ω} {l : ℕ} {C δ : ℝ}
    (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hd : 0 < d) (hl' : 0 < l) (hC : 0 < C)
    (hw : Spreads μ K fast Y T l C δ)
    (hS : MeasurableSet S) (hSY : S ⊆ Y) (hB : MeasurableSet B)
    (hstay : ∀ x ∈ S, ∀ i, x ∈ fast i → d ≤ (K i x).real B)
    (hpos : 0 < μ.real S) :
    μ.real S ≤ (1 + l * Fintype.card ι * 2 * C / d) * μ.real B * μ.real S ^ δ := by
  let z := C * μ.real S ^ δ
  have hz : 0 < z := by unfold z; positivity
  let q := 2*z
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : z < q := by unfold q; linarith
  have hnull : core K fast S q l = ∅ := by
    obtain ⟨t,F,h0,hstep,hu⟩ := hw S hS hSY
    apply eq_empty_of_forall_notMem
    intro x hx
    have hlo := survive hSY hl hf hq hS F h0 hstep l t x hx
    have hle := hlo.trans (hu x (hSY (core_subset K fast S q l hx)))
    have hlt := pow_lt_pow_left₀ hq' hz.le hl'.ne'
    exact (not_le_of_gt hlt) ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg hz.le _)).mp hle)
  have hle := many_loss hl hf hd hq hS hB hstay l
  rw [hnull,measureReal_empty,zero_add] at hle
  refine hle.trans ?_
  dsimp only [q,z]
  have : 0 ≤ μ.real B * μ.real S ^ δ :=
    mul_nonneg measureReal_nonneg (rpow_nonneg hpos.le _)
  simp only [div_eq_mul_inv]
  linarith only [this]

theorem expansion_of_spread {T : Type*} {Y : Set Ω} {l : ℕ} {C δ p : ℝ}
    {P : Ω → Measure Ω}
    (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hd : 0 < d) (hl' : 0 < l) (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ < 1)
    (hw : Spreads μ K fast Y T l C δ) (hY : MeasurableSet Y) (hy : ∀ᵐ x ∂μ, x ∈ Y)
    (hstay : ∀ B : Set Ω, MeasurableSet B → ∀ x ∈ Y, P x Bᶜ < ENNReal.ofReal p →
      ∀ i, x ∈ fast i → d ≤ (K i x).real B) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ Expansion μ P p κ D := by
  let R := 1 + l * (Fintype.card ι:ℝ) * 2 * C / d
  have hR : 0 < R := by unfold R; positivity
  have hδ1 := sub_pos.mpr hδ'
  have hκ : 1 < 1/(1-δ) := (one_lt_div hδ1).mpr (by linarith)
  refine ⟨1/(1-δ)-1,R ^ (1/(1-δ)),by linarith,by positivity,?_⟩
  intro A B hA hB hP
  let S := A ∩ Y ∩ ⋂ i, ((fast i)ᶜ ∪ {x | d ≤ (K i x).real B})
  have hS : MeasurableSet S := (hA.inter hY).inter (MeasurableSet.iInter fun i =>
    (hf i).compl.union (measurableSet_le measurable_const ((hl i).meas B hB)))
  have hAS : μ.real A = μ.real S := by
    apply measureReal_congr
    filter_upwards [hy,hP] with x hx hpx
    refine ⟨fun ha => ⟨⟨ha,hx⟩,mem_iInter.mpr fun i => ?_⟩,fun h => h.1.1⟩
    by_cases hi : x ∈ fast i
    · exact Or.inr (hstay B hB x hx (hpx ha) i hi)
    · exact Or.inl hi
  rw [hAS, show 1 + (1/(1-δ)-1) = 1/(1-δ) by ring]
  rcases (measureReal_nonneg (μ:=μ) (s:=S)).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (by positivity) (rpow_nonneg measureReal_nonneg _)
  refine ratio_power h measureReal_nonneg hδ' hR (spread_loss hl hf hd hl' hC hw hS
    (fun _ hx => hx.1.2) hB ?_ h)
  intro x hx i hi
  exact (mem_iInter.mp hx.2 i).resolve_left fun hn => hn hi

end Shell

end KacRelaxation
