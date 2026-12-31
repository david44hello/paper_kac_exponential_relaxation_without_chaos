-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.MaxwellDrift
public import KacRelaxation.Proofs.MaxwellLimit
public import KacRelaxation.Proofs.MaxwellBound
public import KacRelaxation.Proofs.CutBound
public import KacRelaxation.Proofs.ProfileLower

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {k C : ℝ} {b : Kernel}

theorem truncated_cutoff (hb : Profile b) {m : ℕ} (hm : 1 ≤ m) : Cutoff (truncate b m) := by
  obtain ⟨a,r,ha,ha',hr,hl⟩ := profile_lower hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  refine ⟨⟨hb.1.1.min measurable_const, fun θ h => le_min (hb.1.2 θ h) hm'.le⟩,
    ⟨a,min r m,ha,ha',lt_min hr hm',fun θ h => min_le_min (hl θ h) le_rfl⟩,
    ⟨m,fun θ _ => min_le_right ..⟩⟩

theorem scale_generator {n : ℕ} (b : Kernel) (d : ℝ) (φ : Gas n → ℝ) (v : Gas n) :
    gasGenerator 0 (fun θ => d * b θ) φ v = d * gasGenerator 0 b φ v := by
  unfold gasGenerator
  rw [mul_left_comm d]
  simp only [rate, Real.rpow_zero, one_mul, mul_assoc, integral_const_mul, Finset.mul_sum]

theorem scale_pair (b : Kernel) (d k : ℝ) (v w : V) :
    maxwellPair (fun θ => d * b θ) k v w = d * maxwellPair b k v w := by
  simp only [maxwellPair, rate, Real.rpow_zero, one_mul, mul_assoc, integral_const_mul]

theorem uniform_maxwell (hk : 2 ≤ k) (hC : 0 < C)
    (hpair : ∀ b, Cutoff b → ∃ d : ℝ, 0 < d ∧
      MaxwellPairEstimate (fun θ => d * b θ) k 1 C)
    (hs : ∀ b, Cutoff b → CutSymmetry 0 b) (hb : Profile b) :
    MaxwellMoments b k := by
  obtain ⟨B,hB,hdrift⟩ := maxwell_drift_half hk zero_lt_one hC angular_unit
  have hall (p : Kernel) (hp : Cutoff p) : CutMoments p k (max 1 (2*B)) := by
    obtain ⟨d,hd,h⟩ := hpair p hp
    have hgen : MaxwellDrift p k (1/(2*d)) (B/d) := by
      intro n v hv
      have hle := hdrift _ h n v hv
      rw [scale_generator] at hle
      apply le_of_mul_le_mul_left _ hd
      convert hle using 1
      field_simp
      <;> ring
    have heq : B / d / (1/(2*d)) = 2 * B := by field_simp
    rw [← heq]
    exact maxwell_bound hk (by positivity) (by positivity) (hs p hp) hgen (bounded_generator hp hk)
  refine maxwell_limit hk (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (hall b) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hall _ (truncated_cutoff hb hm)

end KacRelaxation
