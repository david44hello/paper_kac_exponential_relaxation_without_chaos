-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

open Metric MeasureTheory.Measure Module
variable {n : ℕ}

theorem rests_ball (A : Finset (Idx n)) {r : ℝ} (hr : 0 ≤ r) :
    rests A r = select A ⁻¹' closedBall 0 r := by
  ext v
  simp only [rests, mem_setOf_eq, mem_preimage, mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg hr, select]
  exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i,hi⟩⟩

theorem local_volume_bounds (h : ProjectionLaw) : LocalVolumes := by
  intro n hn A hA
  obtain ⟨p,hp,h0,hi,hμ⟩ := h n hn A hA
  let X := ↥A → V
  have hdim : finrank ℝ X = 3 * A.card := by
    simp [X, Module.finrank_pi_fintype, V, finrank_euclideanSpace, Nat.mul_comm]
  let V₀ := volume.real (closedBall (0:X) 1)
  have hv : 0 < V₀ := by
    apply ENNReal.toReal_pos
    · exact (measure_closedBall_pos volume (0:X) zero_lt_one).ne'
    · exact measure_closedBall_lt_top.ne
  have hh : ∀ᶠ x in 𝓝 (0:X), p x ∈ Icc (p 0 / 2) (2 * p 0) :=
    hp.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r₀,hr₀,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨V₀ * (p 0 / 2), V₀ * (2 * p 0), r₀, by positivity, by positivity, hr₀, ?_⟩
  intro r hr' hr''
  let S := closedBall (0:X) r
  have hs : ∀ x ∈ S, p x ∈ Icc (p 0/2) (2*p 0) :=
    fun _ hx => hr (closedBall_subset_closedBall hr'' hx)
  have hv' : volume.real S = r ^ (3 * A.card) * V₀ := by
    rw [← hdim]
    exact addHaar_real_closedBall' volume (0:X) hr'.le
  have hconst (c : ℝ) : (∫ _x in S, c) = V₀ * c * r ^ (3 * A.card) := by
    rw [setIntegral_const, smul_eq_mul, hv']
    ring
  rw [rests_ball A hr'.le, hμ _ measurableSet_closedBall, ← hconst, ← hconst]
  have hs' : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  exact ⟨setIntegral_mono_on (integrableOn_const hs') hi.integrableOn measurableSet_closedBall
      (fun x hx => (hs x hx).1),
    setIntegral_mono_on hi.integrableOn (integrableOn_const hs') measurableSet_closedBall
      (fun x hx => (hs x hx).2)⟩

end KacRelaxation.Cluster
