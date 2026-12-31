-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedGap
public import KacRelaxation.Proofs.FixedSum
public import KacRelaxation.Proofs.FixedGeometric

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

/-- Transition from escape of sets and a quadratic spectral gap to the
entropy inequality. The constant is uniform in the space and the jump law. -/
theorem from_expansion {A : ℝ} (ha : 0 < A) (hp : 0 < p) (hk : 0 < κ) (hd : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [MeasurableSpace X] (ν : Measure X)
      [IsProbabilityMeasure ν] (Q : X → Measure X), Gap ν Q A → Expansion ν Q p κ D →
      ∀ F : X → ℝ, Density ν F → Bdd ν F → Measurable (localCost Q F) →
      (∀ᵐ x ∂ν, ∀ᵐ y ∂Q x, 0 ≤ F y) →
        ENNReal.ofReal (H ν F) ≤ ENNReal.ofReal C * production ν Q F := by
  let s := (1+κ/2)/(1+κ)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity : 0 < 1+κ)).mpr (by linarith)
  have hs1 : 0 < 1-s := by linarith
  obtain ⟨M,r,hM,hr,hr',hgeo⟩ :=
    fixed_geometric (s:=s) hk (mul_div_cancel₀ _ (by positivity : (1+κ) ≠ 0))
  let T := max 0 (max (log 4 / s) (log 2 / (1-s)))
  have hT : 0 ≤ T := le_max_left _ _
  have h4 : log 4 ≤ s*T := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : log 2 ≤ (1-s)*T := by
    rw [mul_comm]
    exact (div_le_iff₀ hs1).mp ((le_max_right _ _).trans (le_max_right _ _))
  let B := (√(exp T)+1)^2 + M*D*(1-r)⁻¹
  have hr1 := sub_pos.mpr hr'
  have hB : 0 < B := by unfold B; positivity
  let C := B*(2*A) + (p*((1-s)/2))⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro X _ ν _ Q hgap he F hF hb hm hn
  by_cases ht : production ν Q F = ∞
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top
  let G := fun x => (localCost Q F x).toReal
  have hG : Measurable G := hm.ennreal_toReal
  have hGi : Integrable G ν := integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht
  have hG0 : ∀ᵐ x ∂ν, 0 ≤ G x := ae_of_all _ (fun x => ENNReal.toReal_nonneg)
  have hfin := ae_lt_top hm ht
  have heq : ∀ᵐ x ∂ν, localCost Q F x = ENNReal.ofReal (G x) :=
    hfin.mono (fun x hx => (ENNReal.ofReal_toReal hx.ne).symm)
  have hint : (∫ x, G x ∂ν) = (production ν Q F).toReal :=
    integral_toReal hm.aemeasurable hfin
  let z := ∫ x, rootCost F x ∂ν
  have hz : 0 ≤ z := integral_nonneg (fun _ => sq_nonneg _)
  have hi : Integrable (rootCost F) ν := (root_variance hF).1
  have hc (i : ℕ) : (∫ x, charge F G s p (T+i) x ∂ν) ≤ M*D*z*r^i := by
    rw [charge_integral hF.meas hG]
    have hsep : log 2 ≤ (1-s)*(T+i) := h2.trans (by gcongr; simp)
    have hl := level_measure hF.meas hG heq hn he hp hs hs' (by positivity) hsep
    have h4i : 4 ≤ exp (s*(T+i)) :=
      (log_le_iff_le_exp (by norm_num)).mp (h4.trans (by gcongr; simp))
    have hmass := high_mass hF hi h4i
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (hgeo T hT i _ z D measureReal_nonneg hz hd.le hmass.1 hmass.2)
  have hle := summed hF hb hi hG hG0 hGi hT hp hs' (by positivity) hr.le hr' hc
  rw [hint] at hle
  have hroot : z ≤ 2*A*(production ν Q F).toReal := root_integral ha hF hn hgap ht
  have hbound : H ν F ≤ C*(production ν Q F).toReal := by
    refine hle.trans ?_
    calc
      _ = B*z + (p*((1-s)/2))⁻¹ * (production ν Q F).toReal := by unfold B z; ring
      _ ≤ B*(2*A*(production ν Q F).toReal) +
          (p*((1-s)/2))⁻¹ * (production ν Q F).toReal := by gcongr
      _ = _ := by unfold C; ring
  have h := ENNReal.ofReal_le_ofReal hbound
  rwa [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal ht] at h

end Shell

end KacRelaxation
