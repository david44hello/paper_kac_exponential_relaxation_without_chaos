-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PermSum
public import KacRelaxation.Proofs.Axial

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}
theorem change_perm (e : Equiv.Perm (Idx n)) (i j : Idx n) (hij : i ≠ j)
    (v : Gas n) (u : V) :
    changePair i j (v ∘ e) u = changePair (e i) (e j) v u ∘ e := by
  let _ := hij
  funext k
  simp only [changePair, Function.comp_apply]
  by_cases hkj : k = j
  · subst hkj
    simp
  · have hekj : e k ≠ e j := e.injective.ne hkj
    by_cases hki : k = i
    · subst hki
      simp [hkj, hekj]
    · have heki : e k ≠ e i := e.injective.ne hki
      simp [hkj, hekj, hki, heki]

private lemma post_comm (v w u : V) : post w v u = post v w u := by
  simp only [post, add_comm w v, norm_sub_rev w v]

private lemma changePair_swap (i j : Idx n) (hij : i ≠ j) (v : Gas n) (u : V) :
    changePair j i v (-u) = changePair i j v u := by
  funext k
  simp only [changePair]
  by_cases hki : k = i
  · subst hki
    simp [hij]
    exact post_comm (v k) (v j) u
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
      exact post_comm (v i) (v k) (-u)
    · simp [hki, hkj]

private lemma angle_neg_neg_eq (x y : V) :
    InnerProductGeometry.angle (-x) (-y) = InnerProductGeometry.angle x y := by
  simp [InnerProductGeometry.angle]

private lemma rate_swap (γ : ℝ) (b : Kernel) (v w u : V) :
    rate γ b w v (-u) = rate γ b v w u := by
  unfold rate
  rw [norm_sub_rev w v, ← neg_sub v w, angle_neg_neg_eq]

private lemma integral_angular_neg (g : V → ℝ) :
    (∫ u, g (-u) ∂angular) = ∫ u, g u ∂angular := by
  let T := LinearIsometryEquiv.neg ℝ (E := V)
  have hm : MeasurableEmbedding T := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  exact (angular_isometry T).integral_comp hm g

private lemma pair_integral_swap (γ : ℝ) (b : Kernel) (ψ : Gas n → ℝ) (v : Gas n)
    (i j : Idx n) (hij : i ≠ j) :
    (∫ u, rate γ b (v i) (v j) u * (ψ (changePair i j v u) - ψ v) ∂angular) =
      ∫ u, rate γ b (v j) (v i) u * (ψ (changePair j i v u) - ψ v) ∂angular := by
  rw [← integral_angular_neg (fun u => rate γ b (v j) (v i) u * (ψ (changePair j i v u) - ψ v))]
  congr 1
  funext u
  rw [rate_swap γ b (v i) (v j) u, changePair_swap i j hij v u]

theorem gas_generator_perm (e : Equiv.Perm (Idx n)) (γ : ℝ) (b : Kernel)
    (φ : Gas n → ℝ) (v : Gas n) :
    gasGenerator γ b (fun w => φ (w ∘ e)) v = gasGenerator γ b φ (v ∘ e) := by
  unfold gasGenerator
  congr 1
  let f : Idx n → Idx n → ℝ := fun i j =>
    ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u ∘ e) - φ (v ∘ e)) ∂angular
  have hsymm : ∀ i j, i ≠ j → f i j = f j i := fun i j hij =>
    pair_integral_swap γ b (fun w => φ (w ∘ e)) v i j hij
  have hrhs :
      (∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ u, rate γ b ((v ∘ e) i) ((v ∘ e) j) u *
          (φ (changePair i j (v ∘ e) u) - φ (v ∘ e)) ∂angular) =
      ∑ i, ∑ j ∈ Finset.Ioi i, f (e i) (e j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    change (∫ u, rate γ b (v (e i)) (v (e j)) u *
        (φ (changePair i j (v ∘ e) u) - φ (v ∘ e)) ∂angular) =
      ∫ u, rate γ b (v (e i)) (v (e j)) u *
        (φ (changePair (e i) (e j) v u ∘ e) - φ (v ∘ e)) ∂angular
    congr 1
    funext u
    rw [change_perm e i j hij v u]
  rw [hrhs]
  exact (perm_sum_pairs e f hsymm).symm

end KacRelaxation
