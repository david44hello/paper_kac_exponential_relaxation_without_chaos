-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SubsetSum
public import KacRelaxation.Proofs.MirrorMean

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Create

variable {n : ℕ} {γ ε c K : ℝ} {b : Kernel} {ψ : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {W : ℕ → ℝ} {v : Gas n}

def pairMean (γ : ℝ) (b : Kernel) (ψ : ℝ → ℝ) (e : ℝ) (v w : V) :=
  ∫ u, rate γ b v w u * pairChange ψ e v w u ∂angular

/-- One half of a symmetric upper bound for the mean change in a pair collision. -/
def share (ε c K : ℝ) (J : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (e x y : ℝ) :=
  ε * J x (e+x+y) + K*(1+x)*ψ e + ((-c + ε*(1+y)) * J x (e+x) + K*(1+y)*ψ (e+x))

lemma pair_integrable (hb : Cutoff b) (hψ : Continuous ψ) (γ e : ℝ) (v w : V) :
    Integrable (fun u => rate γ b v w u * pairChange ψ e v w u) angular := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := hb.bound
  have h : Continuous (pairChange ψ e v w) := by unfold pairChange post; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn h.continuousOn
  have hθ := angle_fixed_measurable (v-w)
  have hr : 0 ≤ ‖v-w‖^γ := rpow_nonneg (norm_nonneg _) _
  refine (integrable_const (μ := angular) (‖v-w‖^γ*A*M)).mono'
    (((measurable_const.mul (hb.1.1.comp hθ)).mul h.measurable).aestronglyMeasurable) ?_
  filter_upwards [angular_unit] with u hu
  have hd : angle (v-w) u ∈ Icc (0:ℝ) π := ⟨angle_nonneg .., angle_le_pi ..⟩
  have hb0 := hb.1.2 _ hd
  rw [norm_mul,Real.norm_eq_abs (rate γ b v w u),rate,abs_of_nonneg (mul_nonneg hr hb0)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ hd) hr)
    (hM u (by simpa [Metric.mem_sphere] using hu)) (norm_nonneg _) (by positivity)

theorem generator_level (hb : Cutoff b) (hψ : Continuous ψ) (γ : ℝ) (W : ℕ → ℝ) (v : Gas n) :
    gasGenerator γ b (level W ψ) v = (Count n - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * pairMean γ b ψ (Peel.load t v) (v i) (v j) := by
  unfold gasGenerator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have he : (fun u => rate γ b (v i) (v j) u * (level W ψ (changePair i j v u) - level W ψ v))
      =ᵐ[angular] fun u => ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * (rate γ b (v i) (v j) u * pairChange ψ (Peel.load t v) (v i) (v j) u) := by
    filter_upwards [angular_unit] with u hu
    rw [level_change hij W ψ v hu,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [integral_congr_ae he,integral_finsetSum _
    (fun t _ => (pair_integrable hb hψ γ _ _ _).const_mul _)]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

lemma sum_groups (h : Idx n → Finset (Idx n) → ℝ) :
    (∑ i, ∑ t ∈ (Finset.univ.erase i).powerset, h i t) = ∑ D, ∑ i ∈ D, h i (D.erase i) := by
  rw [swap_inside,Finset.powerset_univ]

lemma load_erase {i : Idx n} {D : Finset (Idx n)} (h : i ∈ D) (v : Gas n) :
    Peel.load (D.erase i) v + ‖v i‖^2 = Peel.load D v := by
  rw [← load_insert (Finset.notMem_erase _ _),Finset.insert_erase h]

/-- Production attached to a group. -/
def fastSum (J : ℝ → ℝ → ℝ) (D : Finset (Idx n)) (v : Gas n) :=
  ∑ i ∈ D, J (‖v i‖^2) (Peel.load D v)

lemma shares_first (ε : ℝ) (J : ℝ → ℝ → ℝ) (W : ℕ → ℝ) (v : Gas n) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
      W (t.card+1) * (ε * J (‖v i‖^2) (Peel.load t v + ‖v i‖^2 + ‖v j‖^2))) =
    ∑ D : Finset (Idx n), ε * ((D.card-1 : ℕ) : ℝ) * W (D.card-1) * fastSum J D v := by
  have h (i : Idx n) : (∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
      W (t.card+1) * (ε * J (‖v i‖^2) (Peel.load t v + ‖v i‖^2 + ‖v j‖^2))) =
      ∑ D ∈ (Finset.univ.erase i).powerset,
        ε * (D.card : ℝ) * W D.card * J (‖v i‖^2) (Peel.load D v + ‖v i‖^2) := by
    rw [swap_inside]
    refine Finset.sum_congr rfl fun D _ => ?_
    have he : ∀ j ∈ D, W ((D.erase j).card+1) *
        (ε * J (‖v i‖^2) (Peel.load (D.erase j) v + ‖v i‖^2 + ‖v j‖^2)) =
        W D.card * (ε * J (‖v i‖^2) (Peel.load D v + ‖v i‖^2)) := by
      intro j hj
      rw [Finset.card_erase_add_one hj,add_right_comm,load_erase hj]
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
    ring
  simp only [h]
  rw [sum_groups]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [fastSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [load_erase hi,Finset.card_erase_of_mem hi]

lemma shares_loss (ε c K : ℝ) (J : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (W : ℕ → ℝ) (v : Gas n) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
      W (t.card+1) * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load t v + ‖v i‖^2) +
        K*(1+‖v j‖^2)*ψ (Peel.load t v + ‖v i‖^2))) =
    ∑ D : Finset (Idx n), ∑ i ∈ D, ∑ j ∈ (Finset.univ.erase i) \ (D.erase i),
      W D.card * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load D v) +
        K*(1+‖v j‖^2)*ψ (Peel.load D v)) := by
  refine (Finset.sum_congr rfl fun i _ => swap_outside _ _).trans ?_
  rw [sum_groups]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_erase_add_one hi,load_erase hi]

lemma rest_card {D : Finset (Idx n)} {i : Idx n} (hi : i ∈ D) :
    ((((Finset.univ.erase i) \ (D.erase i)).card : ℕ) : ℝ) = Count n - D.card := by
  have h : (Finset.univ.erase i) \ (D.erase i) = Finset.univ \ D := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  rw [h,eq_sub_iff_add_eq]
  unfold Count
  exact_mod_cast hc

lemma energy_total (hv : energy v = 3 * Count n) : (∑ j : Idx n, (1+‖v j‖^2)) = 4 * Count n := by
  unfold energy at hv
  rw [Finset.sum_add_distrib,hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one]
  change Count n + _ = _
  ring

def groupBound (ε c K : ℝ) (J : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (W : ℕ → ℝ) (v : Gas n)
    (D : Finset (Idx n)) :=
  ε * ((D.card-1 : ℕ) : ℝ) * W (D.card-1) * fastSum J D v +
  W D.card * ((-c * (Count n - D.card) + 4*ε*Count n) * fastSum J D v +
    4*K*Count n * D.card * ψ (Peel.load D v)) +
  4*K*Count n * (Count n - 1) * W (D.card+1) * ψ (Peel.load D v)

/-- The bound on pairs, summed over all groups in one state on the energy shell. -/
theorem generator_upper (hb : Cutoff b) (hψ : Continuous ψ) (hψ0 : ∀ e, 0 ≤ ψ e)
    (hJ : ∀ x e, 0 ≤ J x e) (hW : ∀ k, 0 ≤ W k) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hp : ∀ e, 0 ≤ e → ∀ v w : V, pairMean γ b ψ e v w ≤
      share ε c K J ψ e (‖v‖^2) (‖w‖^2) + share ε c K J ψ e (‖w‖^2) (‖v‖^2))
    (hv : energy v = 3 * Count n) :
    (Count n - 1) * gasGenerator γ b (level W ψ) v ≤ ∑ D, groupBound ε c K J ψ W v D := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let q := fun i j => ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
    W (t.card+1) * share ε c K J ψ (Peel.load t v) (‖v i‖^2) (‖v j‖^2)
  have h₁ : (Count n - 1) * gasGenerator γ b (level W ψ) v ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, (q i j + q j i) := by
    rw [generator_level hb hψ,← mul_assoc,mul_inv_cancel₀ (by linarith),one_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold q
    rw [Finset.erase_right_comm (a:=j) (b:=i),← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hp _ (Peel.load_nonneg _ _) _ _) (hW _)
  refine h₁.trans ?_
  rw [sum_directed]
  have hsplit : (∑ i, ∑ j ∈ Finset.univ.erase i, q i j) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * (ε * J (‖v i‖^2) (Peel.load t v + ‖v i‖^2 + ‖v j‖^2))) +
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * (K*(1+‖v i‖^2)*ψ (Peel.load t v))) +
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load t v + ‖v i‖^2) +
          K*(1+‖v j‖^2)*ψ (Peel.load t v + ‖v i‖^2))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun t _ => ?_
    unfold share
    ring
  have h₂ : (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
      W (t.card+1) * (K*(1+‖v i‖^2)*ψ (Peel.load t v))) ≤
      ∑ D : Finset (Idx n), 4*K*Count n * (Count n - 1) * W (D.card+1) * ψ (Peel.load D v) := by
    calc
      _ ≤ ∑ i : Idx n, ∑ _j ∈ Finset.univ.erase i, ∑ t : Finset (Idx n),
          W (t.card+1) * (K*(1+‖v i‖^2)*ψ (Peel.load t v)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => ?_
        exact mul_nonneg (hW _) (mul_nonneg (mul_nonneg hK (by positivity)) (hψ0 _))
      _ = ∑ i : Idx n, ∑ t : Finset (Idx n), (1+‖v i‖^2) *
          ((Count n - 1) * (K * W (t.card+1) * ψ (Peel.load t v))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hc : ((n+2-1 : ℕ) : ℝ) = Count n - 1 := by
          unfold Count
          rw [Nat.cast_sub (by omega)]
          simp
        rw [hc]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_mul,energy_total hv]
        ring
  have h₃ : (∑ D : Finset (Idx n), ∑ i ∈ D, ∑ j ∈ (Finset.univ.erase i) \ (D.erase i),
      W D.card * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load D v) +
        K*(1+‖v j‖^2)*ψ (Peel.load D v))) ≤
      ∑ D : Finset (Idx n), W D.card * ((-c * (Count n - D.card) + 4*ε*Count n) * fastSum J D v +
        4*K*Count n * D.card * ψ (Peel.load D v)) := by
    refine Finset.sum_le_sum fun D _ => ?_
    have hpt : ∀ i ∈ D, (∑ j ∈ (Finset.univ.erase i) \ (D.erase i),
        W D.card * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load D v) +
          K*(1+‖v j‖^2)*ψ (Peel.load D v))) ≤
        W D.card * ((-c * (Count n - D.card) + 4*ε*Count n) * J (‖v i‖^2) (Peel.load D v) +
          4*K*Count n * ψ (Peel.load D v)) := by
      intro i hi
      let U := (Finset.univ.erase i) \ (D.erase i)
      have hS : (∑ j ∈ U, (1+‖v j‖^2)) ≤ 4 * Count n := by
        rw [← energy_total hv]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => by positivity)
      have he : (∑ j ∈ U, W D.card * ((-c + ε*(1+‖v j‖^2)) * J (‖v i‖^2) (Peel.load D v) +
          K*(1+‖v j‖^2)*ψ (Peel.load D v))) =
          W D.card * ((-c * (Count n - D.card) + ε * ∑ j ∈ U, (1+‖v j‖^2)) *
            J (‖v i‖^2) (Peel.load D v) + K * (∑ j ∈ U, (1+‖v j‖^2)) * ψ (Peel.load D v)) := by
        rw [← rest_card hi,← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,
          Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
        ring
      change (∑ j ∈ U, _) ≤ _
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (hW _)
      have a₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hε)
        (hJ (‖v i‖^2) (Peel.load D v))
      have a₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hK)
        (hψ0 (Peel.load D v))
      linarith only [a₁,a₂]
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      fastSum]
    ring
  rw [hsplit,shares_first,shares_loss]
  refine (add_le_add (add_le_add le_rfl h₂) h₃).trans_eq ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold groupBound
  ring

end KacRelaxation.Create
