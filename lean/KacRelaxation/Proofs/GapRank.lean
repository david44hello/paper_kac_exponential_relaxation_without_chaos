-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WordRank
public import KacRelaxation.Proofs.WordAnalytic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ}

/-- Along the path with the maps B no pair of the word has equal velocities. -/
def Clear : (w : List (Label n)) → (Fin w.length → Frame) → Gas n → Prop
  | [], _, _ => True
  | e::w, B, x => deltaMap e x ≠ 0 ∧ Clear w (fun i => B i.succ) (edgeChart e (B 0) 0 x)

/-- A turn of one pair in the plane of two vectors. -/
abbrev Turn (n : ℕ) := Label n × V × V

def turnVector (y : Gas n) (q : Turn n) : Gas n := mixed y (q.1 0) (q.1 1) (q.1 0) (q.1 1) q.2.1 q.2.2

def still (w : List (Label n)) : Fin w.length → Frame := fun _ => LinearIsometryEquiv.refl ℝ V

lemma still_end (w : List (Label n)) (y : Gas n) : endpoint w (still w) 0 y = y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change endpoint w (still w) 0 (edgeChart e (LinearIsometryEquiv.refl ℝ V) 0 y) = y
    rw [chart_zero]
    exact ih

lemma still_clear (w : List (Label n)) (y : Gas n) (h : ∀ e ∈ w, deltaMap e y ≠ 0) : Clear w (still w) y := by
  induction w with
  | nil => trivial
  | cons e w ih =>
    refine ⟨h e List.mem_cons_self,?_⟩
    change Clear w (still w) (edgeChart e (LinearIsometryEquiv.refl ℝ V) 0 y)
    rw [chart_zero]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- Small turns of the pairs of the list, one after the other, move the state in each direction that
the single turns span. -/
lemma loop_rank (l : List (Turn n)) (y : Gas n) : ∀ z ∈ Submodule.span ℝ {t | ∃ q ∈ l, t = turnVector y q}, ∀ d : Gas n,
    ∃ A : Fin (l.map Prod.fst).length → Op, ∀ f : ℝ → Gas n, f 0 = y → HasDerivAt f d 0 →
      HasDerivAt (fun t : ℝ => endpoint (l.map Prod.fst) (still _) (t • A) (f t)) (d+z) 0 := by
  induction l with
  | nil =>
    intro z hz d
    have h0 : z = 0 := by simpa using hz
    refine ⟨Fin.elim0,fun f _ hf => ?_⟩
    rw [h0,add_zero]
    exact hf
  | cons q l ih =>
    intro z hz d
    have hset : {t | ∃ p ∈ q::l, t = turnVector y p} = insert (turnVector y q) {t | ∃ p ∈ l, t = turnVector y p} := by
      ext t
      simp only [List.mem_cons,exists_eq_or_imp,Set.mem_insert_iff,Set.mem_ofPred_eq]
    rw [hset,Submodule.mem_span_insert] at hz
    obtain ⟨c,z',hz',rfl⟩ := hz
    obtain ⟨A,hA⟩ := ih z' hz' (d+c • turnVector y q)
    refine ⟨Fin.cons (generator q.2.1 q.2.2 c) A,fun f h0 hf => ?_⟩
    have h1 := chart_derivative q.1 q.2.1 q.2.2 c f d hf
    rw [h0] at h1
    have h2 := hA _ (by erw [h0,zero_smul ℝ (generator q.2.1 q.2.2 c),chart_zero]) h1
    rw [← add_assoc]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change endpoint (q.1::l.map Prod.fst) (Fin.cons (LinearIsometryEquiv.refl ℝ V) (still _)) (t • Fin.cons _ A) (f t) = _
    rw [endpoint_cons]

lemma label_exists {i j : Idx n} (hij : i ≠ j) : ∃ e : Label n, e 0 = i ∧ e 1 = j := by
  let s : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hne : i ≠ s 1 := fun h => Fin.zero_ne_one (s.injective (hs.trans h))
  refine ⟨s.trans (Equiv.swap (s 1) j),?_,?_⟩
  · change Equiv.swap (s 1) j (s 0) = i
    rw [hs,Equiv.swap_apply_of_ne_of_ne hne hij]
  · exact Equiv.swap_apply_left _ _

/-- Finitely many turns span what all turns span. -/
lemma turn_list (y : Gas n) (Q : Set (Turn n)) : ∃ l : List (Turn n), (∀ q ∈ l, q ∈ Q) ∧
    Submodule.span ℝ {t | ∃ q ∈ l, t = turnVector y q} = Submodule.span ℝ (turnVector y '' Q) := by
  obtain ⟨S,hS,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (turnVector y '' Q)).mp
    (IsNoetherian.noetherian (R:=ℝ) (Submodule.span ℝ (turnVector y '' Q)))
  have hc : ∀ t : S, ∃ q ∈ Q, turnVector y q = t := fun t => hS t.2
  choose g hg hg' using hc
  refine ⟨S.attach.toList.map g,fun q hq => ?_,?_⟩
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact hg t
  · rw [he]
    congr 1
    ext t
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
      rw [hg']
      exact r.2
    · intro ht
      exact ⟨g ⟨t,ht⟩,List.mem_map.mpr ⟨⟨t,ht⟩,by simp,rfl⟩,(hg' ⟨t,ht⟩).symm⟩

/-- A linear functional of the state is given by one vector for each particle. -/
lemma dual_vectors (f : Gas n →ₗ[ℝ] ℝ) : ∃ p : Gas n, (∀ i v, f (Pi.single i v) = inner ℝ (p i) v) ∧
    ∀ z, f z = ∑ i, inner ℝ (p i) (z i) := by
  let g (i : Idx n) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f.comp (LinearMap.single ℝ (fun _ : Idx n => V) i))
  have h (i : Idx n) (v : V) : f (Pi.single i v) = inner ℝ ((InnerProductSpace.toDual ℝ V).symm (g i)) v := by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨fun i => (InnerProductSpace.toDual ℝ V).symm (g i),h,fun z => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => h i (z i)

/-- When one pair is not on a line with any other particle, the turns of the pairs span all directions
that keep the momentum and the energy. -/
lemma base_span (y : Gas n) {i j : Idx n} (h0 : y i ≠ y j)
    (hk : ∀ k, k ≠ i → k ≠ j → ∀ a b : ℝ, a • (y i-y j)+b • (y k-y i) = 0 → a = 0 ∧ b = 0)
    (z : Gas n) (hz : centeredTangent y z) :
    z ∈ Submodule.span ℝ (turnVector y '' {q | deltaMap q.1 y ≠ 0}) := by
  by_contra hn
  obtain ⟨f,hf,hZ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p,hp,hs⟩ := dual_vectors f
  have hrel (k l : Idx n) (hkl : y k ≠ y l) : ∃ c : ℝ, p k-p l = c • (y k-y l) := by
    have hne : k ≠ l := fun h => hkl (congrArg y h)
    obtain ⟨e,he0,he1⟩ := label_exists hne
    have hd : deltaMap e y = y k-y l := by rw [← he0,← he1]; rfl
    have hd0 : y k-y l ≠ 0 := sub_ne_zero.mpr hkl
    have hv (v : V) : ‖y k-y l‖^2*inner ℝ (p k-p l) v = inner ℝ (p k-p l) (y k-y l)*inner ℝ (y k-y l) v := by
      have hm : f (turnVector y (e,y k-y l,v)) = 0 := by
        have h1 : f (turnVector y (e,y k-y l,v)) ∈ Submodule.map f (Submodule.span ℝ
            (turnVector y '' {q | deltaMap q.1 y ≠ 0})) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨_,by
            change deltaMap e y ≠ 0
            rw [hd]; exact hd0,rfl⟩)
        rw [hZ] at h1
        exact (Submodule.mem_bot ℝ).mp h1
      have hdip (w : V) : f (dip k l w) = inner ℝ (p k-p l) w := by
        change f (Pi.single k w-Pi.single l w) = _
        rw [map_sub,hp,hp,inner_sub_left]
      simp only [turnVector,mixed,he0,he1] at hm
      rw [map_sub,map_smul,map_smul,hdip,hdip,real_inner_self_eq_norm_sq,smul_eq_mul,smul_eq_mul] at hm
      rw [real_inner_comm (y k-y l) v] at hm
      linarith
    have hn2 : ‖y k-y l‖^2 ≠ 0 := by positivity
    refine ⟨inner ℝ (p k-p l) (y k-y l)/‖y k-y l‖^2,ext_inner_right ℝ fun v => ?_⟩
    rw [real_inner_smul_left,div_mul_eq_mul_div,← hv]
    field_simp
  obtain ⟨c,hc⟩ := hrel i j h0
  have hall (k : Idx n) : p k = p i+c • (y k-y i) := by
    by_cases h1 : k = i
    · rw [h1,sub_self,smul_zero,add_zero]
    by_cases h2 : k = j
    · rw [h2,← neg_sub (y i) (y j),smul_neg,← hc]; abel
    have hki : y k ≠ y i := fun h => one_ne_zero (hk k h1 h2 0 1 (by rw [h]; simp)).2
    have hkj : y k ≠ y j := fun h => one_ne_zero (hk k h1 h2 1 1 (by rw [h]; simp)).2
    obtain ⟨r,hr⟩ := hrel k i hki
    obtain ⟨t,ht⟩ := hrel k j hkj
    have h3 := hk k h1 h2 (c-t) (r-t) (by
      have e1 : c • (y i-y j) = t • (y k-y j)-r • (y k-y i) := by rw [← hc,← hr,← ht]; abel
      rw [sub_smul,e1]
      module)
    have h4 : r = c := by linarith [h3.1,h3.2]
    rw [← h4,← hr]; abel
  refine hf ?_
  rw [hs]
  have h1 (k : Idx n) : inner ℝ (p k) (z k) = inner ℝ (p i-c • y i) (z k)+c*inner ℝ (y k) (z k) := by
    rw [hall k,inner_add_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_sub_left]
    simp only [conj_trivial]
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k,Finset.sum_add_distrib,← inner_sum,← Finset.mul_sum,hz.1,hz.2,
    inner_zero_right,mul_zero,add_zero]

/-- The closest pair of different velocities has no velocity in its middle. -/
lemma closest_pair {x : Gas n} (hx : x ∈ shellSet n) : ∃ i j : Idx n, x i ≠ x j ∧
    ∀ k, x k-(1/2:ℝ) • (x i+x j) ≠ 0 := by
  classical
  let S := (Finset.univ : Finset (Idx n × Idx n)).filter fun q => x q.1 ≠ x q.2
  have hS : S.Nonempty := by
    by_contra hne
    have hall (i : Idx n) : x i = x 0 := by
      by_contra h
      exact hne ⟨(i,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have h1 := hx.2
    rw [Finset.sum_congr rfl fun i _ => hall i,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h1
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h1
    have h2 : x 0 = 0 := (smul_eq_zero.mp h1).resolve_left (by positivity)
    have h3 := hx.1
    have h4 : energy x = 0 := by
      unfold energy
      exact Finset.sum_eq_zero fun i _ => by rw [hall i,h2,norm_zero]; norm_num
    rw [h4] at h3
    have h5 : 0 < Count n := by unfold Count; positivity
    linarith
  obtain ⟨⟨i,j⟩,hq,hmin⟩ := Finset.exists_min_image S (fun q => ‖x q.1-x q.2‖) hS
  have hij : x i ≠ x j := (Finset.mem_filter.mp hq).2
  refine ⟨i,j,hij,fun k hk => ?_⟩
  have h1 : x i-x k = (1/2:ℝ) • (x i-x j) := by
    rw [sub_eq_zero.mp hk]; module
  have h0 : 0 < ‖x i-x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hij)
  have h2 : ‖x i-x k‖ = 1/2*‖x i-x j‖ := by rw [h1,norm_smul]; norm_num
  have h3 : x i ≠ x k := fun h => by
    have h5 : ‖x i-x k‖ = 0 := by rw [h,sub_self,norm_zero]
    linarith
  have h4 := hmin (i,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩)
  simp only at h4
  linarith

/-- A vector of given length that is not on a line with any of finitely many vectors. -/
lemma turn_choice {d : V} (hd : d ≠ 0) (c : Idx n → V) (hc : ∀ k, c k ≠ 0) :
    ∃ q : V, ‖q‖ = ‖d‖ ∧ ∀ k, ∀ a b : ℝ, a • q+b • c k = 0 → a = 0 ∧ b = 0 := by
  have hex : ∃ v : V, ∀ k, v ∉ Submodule.span ℝ {c k} := by
    by_contra h
    push Not at h
    obtain ⟨k,hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p:=fun k : Idx n => Submodule.span ℝ {c k})
      (Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (h v))
    have h1 := finrank_span_singleton (K:=ℝ) (hc k)
    rw [hk,finrank_top,finrank_euclideanSpace,Fintype.card_fin] at h1
    omega
  obtain ⟨v,hv⟩ := hex
  have hv0 : v ≠ 0 := fun h => hv 0 (h ▸ Submodule.zero_mem _)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  refine ⟨(‖d‖/‖v‖) • v,?_,fun k a b h => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  have ha : a = 0 := by
    by_contra ha
    refine hv k (Submodule.mem_span_singleton.mpr ⟨-(b/(a*(‖d‖/‖v‖))),?_⟩)
    have hq : a*(‖d‖/‖v‖) ≠ 0 := mul_ne_zero ha (by positivity)
    have h1 : (a*(‖d‖/‖v‖)) • v = -(b • c k) := by
      rw [← smul_smul]; exact eq_neg_of_add_eq_zero_left h
    calc -(b/(a*(‖d‖/‖v‖))) • c k = (a*(‖d‖/‖v‖))⁻¹ • -(b • c k) := by
          rw [← neg_smul,smul_smul]; congr 1; field_simp
      _ = v := by rw [← h1,inv_smul_smul₀ hq]
  refine ⟨ha,?_⟩
  rw [ha,zero_smul,zero_add] at h
  exact (smul_eq_zero.mp h).resolve_right (hc k)

/-- From each state of the shell there is a sequence of turns of pairs with different velocities, such that
small changes of the turns move the final state in all directions that keep the momentum and the energy. -/
theorem fast_path {x : Gas n} (hx : x ∈ shellSet n) : ∃ (w : List (Label n)) (B : Fin w.length → Frame),
    Clear w B x ∧ ∀ z, centeredTangent (endpoint w B 0 x) z →
      ∃ A, HasDerivAt (fun t : ℝ => endpoint w B (t • A) x) z 0 := by
  obtain ⟨i,j,hij,hmid⟩ := closest_pair hx
  have hne : i ≠ j := fun h => hij (congrArg x h)
  obtain ⟨e,he0,he1⟩ := label_exists hne
  have hd : deltaMap e x = x i-x j := by rw [← he0,← he1]; rfl
  have hd0 : x i-x j ≠ 0 := sub_ne_zero.mpr hij
  obtain ⟨q,hq,hind⟩ := turn_choice hd0 _ hmid
  let B₀ : Frame := (Submodule.span ℝ {(x i-x j)-q})ᗮ.reflection
  have hB : B₀ (x i-x j) = q := Submodule.reflection_sub hq.symm
  let y := edgeChart e B₀ 0 x
  have hy : y = x+dip i j ((1/2:ℝ) • (q-(x i-x j))) := by
    change x+halfDip e (angleOp 0 (B₀ (deltaMap e x))-deltaMap e x) = _
    rw [angle_zero,one_op,hd,hB,map_smul,← he0,← he1]
    rfl
  have hyi : y i = x i+(1/2:ℝ) • (q-(x i-x j)) := by rw [hy]; simp [dip,hne]
  have hyj : y j = x j-(1/2:ℝ) • (q-(x i-x j)) := by rw [hy]; simp [dip,hne.symm,sub_eq_add_neg]
  have hyk (k : Idx n) (h1 : k ≠ i) (h2 : k ≠ j) : y k = x k := by rw [hy]; simp [dip,h1,h2]
  have hyd : y i-y j = q := by rw [hyi,hyj]; module
  have hq0 : q ≠ 0 := norm_pos_iff.mp (hq ▸ norm_pos_iff.mpr hd0)
  obtain ⟨l,hl,hspan⟩ := turn_list y {q | deltaMap q.1 y ≠ 0}
  have htan (z : Gas n) (hz : centeredTangent y z) : z ∈ Submodule.span ℝ {t | ∃ q ∈ l, t = turnVector y q} := by
    rw [hspan]
    refine base_span y (sub_ne_zero.mp (hyd ▸ hq0)) (fun k h1 h2 a b hab => ?_) z hz
    have h3 := hind k (a-b/2) b (by
      rw [hyd,hyk k h1 h2,hyi] at hab
      rw [← hab]
      module)
    exact ⟨by linarith [h3.1,h3.2],h3.2⟩
  refine ⟨e::l.map Prod.fst,Fin.cons B₀ (still _),⟨?_,?_⟩,fun z hz => ?_⟩
  · rw [hd]; exact hd0
  · change Clear _ (still _) y
    refine still_clear _ _ fun e' he' => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he'
    exact hl p hp
  · have hend : endpoint (e::l.map Prod.fst) (Fin.cons B₀ (still _)) 0 x = y := by
      change endpoint _ (still _) 0 y = y
      exact still_end _ _
    rw [hend] at hz
    obtain ⟨A,hA⟩ := loop_rank l y z (htan z hz) 0
    refine ⟨Fin.cons 0 A,?_⟩
    have h1 := hA (fun _ => y) rfl (hasDerivAt_const _ _)
    rw [zero_add] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change endpoint (e::l.map Prod.fst) (Fin.cons B₀ (still _)) (t • Fin.cons 0 A) x = _
    rw [endpoint_cons]
    have ht : t • (0 : Op) = 0 := smul_zero (A := Op) t
    rw [ht]

end KacRelaxation.Shell
