-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem profile_lower {b : Kernel} (hb : Profile b) :
    ∃ a m, Lower b a m := by
  obtain ⟨_, b₀, hb₀, hanti, hcomp, hmass, _⟩ := hb
  obtain ⟨c, C, hc, _, hbounds⟩ := hcomp
  have hpos : ∃ θ ∈ Ioc (0 : ℝ) π, 0 < b₀ θ := by
    by_contra hn
    apply ne_of_gt hmass
    unfold angularMass
    calc
      _ = ∫⁻ _θ in Ioc (0 : ℝ) π, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        have hmem : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) π),
            θ ∈ Ioc (0 : ℝ) π :=
          ae_restrict_mem measurableSet_Ioc
        filter_upwards [hmem] with θ hθ
        have hz : b₀ θ = 0 :=
          le_antisymm (le_of_not_gt (fun h => hn ⟨θ, hθ, h⟩))
            (hb₀.2 θ ⟨hθ.1.le, hθ.2⟩)
        simp [hz]
      _ = 0 := by simp
  obtain ⟨a, ha, hpa⟩ := hpos
  refine ⟨a, c * b₀ a, ha.1, ha.2, mul_pos hc hpa, ?_⟩
  intro θ hθ
  have hθπ : θ ∈ Ioc (0 : ℝ) π := ⟨hθ.1, hθ.2.trans ha.2⟩
  exact (mul_le_mul_of_nonneg_left (hanti hθπ ha hθ.2) hc.le).trans
    (hbounds θ hθπ).1

end KacRelaxation
