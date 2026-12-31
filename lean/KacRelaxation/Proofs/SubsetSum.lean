-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelSet
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation.Create

variable {n : ℕ}

section
variable {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]

/-- Choose an element and then a set without it, or a set and then an element outside. -/
lemma swap_outside (U : Finset ι) (g : ι → Finset ι → M) :
    (∑ j ∈ U, ∑ t ∈ (U.erase j).powerset, g j t) = ∑ t ∈ U.powerset, ∑ j ∈ U \ t, g j t := by
  apply Finset.sum_comm'
  intro j t
  simp only [Finset.mem_powerset,Finset.mem_sdiff,Finset.subset_erase]
  tauto

/-- The same choice, recorded by the union. -/
lemma swap_inside (U : Finset ι) (g : ι → Finset ι → M) :
    (∑ j ∈ U, ∑ t ∈ (U.erase j).powerset, g j t) =
      ∑ D ∈ U.powerset, ∑ j ∈ D, g j (D.erase j) := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨insert p.1 p.2,p.1⟩) (fun p => ⟨p.2,p.1.erase p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,t⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powerset,Finset.subset_erase] at h ⊢
    exact ⟨Finset.insert_subset h.1 h.2.1,Finset.mem_insert_self ..⟩
  · rintro ⟨D,j⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powerset] at h ⊢
    exact ⟨h.1 h.2,Finset.erase_subset_erase _ h.1⟩
  · rintro ⟨j,t⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powerset,Finset.subset_erase] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨D,j⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powerset] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨j,t⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powerset,Finset.subset_erase] at h
    simp [Finset.erase_insert h.2.2]

end

lemma sum_two {i j : Idx n} (hij : i ≠ j) (F : Finset (Idx n) → ℝ) :
    (∑ A, F A) = ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
      (F t + F (insert j t) + (F (insert i t) + F (insert i (insert j t)))) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have h₁ : (∑ A, F A) = ∑ A ∈ (insert i (Finset.univ.erase i)).powerset, F A := by
    rw [Finset.insert_erase (Finset.mem_univ i),Finset.powerset_univ]
  have h₂ (G : Finset (Idx n) → ℝ) : (∑ A ∈ (Finset.univ.erase i).powerset, G A) =
      ∑ t ∈ ((Finset.univ.erase i).erase j).powerset, (G t + G (insert j t)) := by
    conv_lhs => rw [← Finset.insert_erase hj]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase _ _),Finset.sum_add_distrib]
  rw [h₁,Finset.sum_powerset_insert (Finset.notMem_erase _ _),h₂,h₂ (fun t => F (insert i t)),
    ← Finset.sum_add_distrib]

/-- Undirected pairs, counted once in each direction. -/
lemma sum_directed (q : Idx n → Idx n → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (q i j + q j i)) = ∑ i, ∑ j ∈ Finset.univ.erase i, q i j := by
  have h : (∑ i : Idx n, ∑ j ∈ Finset.Ioi i, q j i) = ∑ i, ∑ j ∈ Finset.Iio i, q i j := by
    apply Finset.sum_comm'
    simp
  simp only [Finset.sum_add_distrib]
  rw [h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu : (Finset.univ.erase i : Finset (Idx n)) = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ne_iff_gt_or_lt
  rw [hu,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun j h h' =>
    (lt_asymm (Finset.mem_Ioi.mp h) (Finset.mem_Iio.mp h'))

/-- Weighted sum over groups of particles. -/
def level (W : ℕ → ℝ) (ψ : ℝ → ℝ) (v : Gas n) :=
  ∑ A : Finset (Idx n), W A.card * ψ (Peel.load A v)

def pairChange (ψ : ℝ → ℝ) (e : ℝ) (v w u : V) :=
  (ψ (e + ‖post v w u‖^2) + ψ (e + ‖post v w (-u)‖^2)) - (ψ (e + ‖v‖^2) + ψ (e + ‖w‖^2))

lemma load_insert {i : Idx n} {t : Finset (Idx n)} (h : i ∉ t) (v : Gas n) :
    Peel.load (insert i t) v = Peel.load t v + ‖v i‖^2 := by
  rw [Peel.load,Finset.sum_insert h,add_comm]
  rfl

lemma level_change {i j : Idx n} (hij : i ≠ j) (W : ℕ → ℝ) (ψ : ℝ → ℝ) (v : Gas n) {u : V}
    (hu : ‖u‖ = 1) :
    level W ψ (changePair i j v u) - level W ψ v =
      ∑ t ∈ ((Finset.univ.erase i).erase j).powerset,
        W (t.card+1) * pairChange ψ (Peel.load t v) (v i) (v j) u := by
  have hi : changePair i j v u i = post (v i) (v j) u := by
    simp only [changePair,Function.update_of_ne hij,Function.update_self]
  have hj : changePair i j v u j = post (v i) (v j) (-u) := by
    simp only [changePair,Function.update_self]
  unfold level
  rw [← Finset.sum_sub_distrib,sum_two hij]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_powerset.mp ht
  have hti : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht' h)).2).1 rfl
  have htj : j ∉ t := fun h => (Finset.mem_erase.mp (ht' h)).1 rfl
  have hij' : i ∉ insert j t := by simp [hij,hti]
  have he : Peel.load t (changePair i j v u) = Peel.load t v := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := fun h => hti (h ▸ hk)
    have hkj : k ≠ j := fun h => htj (h ▸ hk)
    simp only [changePair,Function.update_of_ne hkj,Function.update_of_ne hki]
  have hs := post_energy (v i) (v j) u hu
  have hs' : Peel.load t v + ‖post (v i) (v j) (-u)‖^2 + ‖post (v i) (v j) u‖^2 =
      Peel.load t v + ‖v j‖^2 + ‖v i‖^2 := by linarith only [hs]
  simp only [load_insert hij',load_insert hti,load_insert htj,he,hi,hj,
    Finset.card_insert_of_notMem hti,Finset.card_insert_of_notMem htj,hs',pairChange]
  ring

end KacRelaxation.Create
