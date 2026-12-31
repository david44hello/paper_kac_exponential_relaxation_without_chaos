-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterEntropy
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {t : ℝ}

def missing (t : ℝ) (v : Gas n) (i : Idx n) := 1 - point t (v i)
def available (t : ℝ) (v : Gas n) := missing t v 0 + missing t v 1

theorem missing_box (t : ℝ) (i : Idx n) :
    Sphere.Boxed (fun v : Gas n => missing t v i) 1 :=
  ⟨measurable_const.sub ((point_meas t).comp (measurable_pi_apply i)),
    fun v => ⟨sub_nonneg.mpr (point_le _ _), sub_le_self _ (point_nonneg ..)⟩⟩

theorem available_box (n : ℕ) (t : ℝ) : Sphere.Boxed (available (n := n) t) 2 := by
  have h₁ := missing_box t (0 : Idx n)
  have h₂ := missing_box t (1 : Idx n)
  exact ⟨h₁.meas.add h₂.meas, fun x =>
    ⟨add_nonneg (h₁.bound x).1 (h₂.bound x).1,
      (add_le_add (h₁.bound x).2 (h₂.bound x).2).trans (by norm_num)⟩⟩

private theorem pair_loss (v w u : V) (t : ℝ) (hu : ‖u‖ = 1) :
    point t v + point t w - (point t (post v w u) + point t (post v w (-u))) ≤
      (1 - point t v) + (1 - point t w) := by
  have h₁ := point_nonneg t (post v w u)
  have h₂ := point_nonneg t (post v w (-u))
  rcases (point_nonneg t v).eq_or_lt with hv|hv
  · linarith [point_le t w]
  rcases (point_nonneg t w).eq_or_lt with hw|hw
  · linarith [point_le t v]
  have hcap (x : V) : 1 - ‖x‖ ^ 2 / exp (-t) ^ 2 ≤ point t x := by
    rw [point, div_pow]
    exact le_max_right ..
  have he (x : V) (hx : 0 < point t x) : point t x = 1 - ‖x‖ ^ 2 / exp (-t) ^ 2 := by
    unfold point at hx ⊢
    rw [max_eq_right (lt_of_not_ge fun h => hx.not_ge (max_le le_rfl h)).le, div_pow]
  have hh := congrArg (· / exp (-t) ^ 2) (post_energy v w u hu)
  simp only [add_div] at hh
  linarith only [he v hv, he w hw, hcap (post v w u), hcap (post v w (-u)),
    hh, point_le t v, point_le t w]

theorem score_loss (v : Gas n) (u : V) (hu : ‖u‖ = 1) (t : ℝ) :
    level t v - level t (changePair 0 1 v u) ≤ available t v := by
  let i : Idx n := 0
  let j : Idx n := 1
  have hij : i ≠ j := Fin.zero_ne_one
  have hi : i ∈ (Finset.univ : Finset (Idx n)) := Finset.mem_univ _
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  let w := changePair i j v u
  let g := fun k => point t (v k) - point t (w k)
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j, g k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hkj,hh⟩ := Finset.mem_erase.mp hk
    simp only [g, w, changePair, Function.update_of_ne hkj,
      Function.update_of_ne (Finset.mem_erase.mp hh).1, sub_self]
  rw [level, level, ← Finset.sum_sub_distrib]
  change ∑ k, g k ≤ (1 - point t (v i)) + (1 - point t (v j))
  rw [← Finset.add_sum_erase _ g hi, ← Finset.add_sum_erase _ g hj, hz]
  simp only [g, w, changePair, Function.update_of_ne hij, Function.update_self]
  linarith only [pair_loss (v i) (v j) u t hu]

theorem cluster_log_loss (v : Gas n) (u : V) (hu : ‖u‖ = 1) (ht : 0 < t) :
    log (trial t v) - log (trial t (changePair 0 1 v u)) ≤ 6 * t * available t v := by
  rw [trial_log ht.le, trial_log ht.le, sub_sub_sub_cancel_right, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (score_loss v u hu t) (by positivity)

end KacRelaxation.Cluster
