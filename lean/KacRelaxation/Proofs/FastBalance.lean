-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastFlux
public import KacRelaxation.Proofs.Axial

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ S₀ : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j p q : Idx n}
  {Φ Ψ : Gas n → Gas n → ℝ≥0∞}

/-- A pointwise inequality that is symmetric in the two states holds for the fluxes. -/
lemma flux_compare (h : FreeCollision) (hij : i ≠ j) (hb : Angular b)
    (hΦ : Measurable (Function.uncurry Φ)) (hΨ : Measurable (Function.uncurry Ψ))
    (hle : ∀ᵐ x ∂free n, ∀ᵐ u ∂angular,
      Φ x (changePair i j x u) + Φ (changePair i j x u) x ≤
        Ψ x (changePair i j x u) + Ψ (changePair i j x u) x) :
    flux γ b i j Φ ≤ flux γ b i j Ψ := by
  have h1 : flux γ b i j (fun x y => Φ x y + Φ y x) ≤ flux γ b i j (fun x y => Ψ x y + Ψ y x) :=
    lintegral_mono_ae (hle.mono fun x hx => lintegral_mono_ae (hx.mono fun u hu =>
      mul_le_mul' le_rfl hu))
  rw [flux_add hb hΦ,flux_add hb hΨ,← flux_swap h hij hb hΦ,← flux_swap h hij hb hΨ,← two_mul,
    ← two_mul] at h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h1

/-- The order of the two particles does not matter. -/
lemma outflow_comm (hij : i ≠ j) (x : Gas n) :
    outflow γ b i j Ψ x = outflow γ b j i Ψ x := by
  have hm := angular_isometry (LinearIsometryEquiv.neg ℝ)
  have hs := hm.lintegral_comp_emb
    (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).toHomeomorph.measurableEmbedding
    (fun u => hit γ b j i x u * Ψ x (changePair j i x u))
  unfold outflow
  rw [← hs]
  refine lintegral_congr fun u => ?_
  change _ = hit γ b j i x (-u) * Ψ x (changePair j i x (-u))
  have h1 : hit γ b j i x (-u) = hit γ b i j x u := by
    unfold hit rate
    rw [norm_sub_rev (x j) (x i),← neg_sub (x i) (x j),angle_neg_neg]
  have h2 (z : V) : post (x j) (x i) z = post (x i) (x j) z := by
    unfold post
    rw [norm_sub_rev (x j) (x i),add_comm (x j) (x i)]
  have h3 : changePair j i x (-u) = changePair i j x u := by
    funext k
    unfold changePair
    rw [h2,h2,neg_neg]
    exact congrFun (Function.update_comm hij.symm _ _ _) k
  rw [h1,h3]

lemma flux_comm (hij : i ≠ j) (Ψ : Gas n → Gas n → ℝ≥0∞) : flux γ b i j Ψ = flux γ b j i Ψ :=
  lintegral_congr fun x => outflow_comm hij x

lemma sum_ordered (q : Idx n → Idx n → ℝ≥0∞) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (q i j + q j i)) = ∑ i, ∑ j ∈ Finset.univ.erase i, q i j := by
  have h : (∑ i : Idx n, ∑ j ∈ Finset.Ioi i, q j i) = ∑ i, ∑ j ∈ Finset.Iio i, q i j := by
    apply Finset.sum_comm'
    simp
  simp only [Finset.sum_add_distrib]
  rw [h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : (Finset.univ.erase i : Finset (Idx n)) = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ne_iff_gt_or_lt
  rw [hu,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun j h h' =>
    (lt_asymm (Finset.mem_Ioi.mp h) (Finset.mem_Iio.mp h'))

lemma change_other (x : Gas n) (u : V) (k : Idx n) (h1 : k ≠ i) (h2 : k ≠ j) :
    changePair i j x u k = x k := by
  simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2]

section Meas
variable (hl : 0 < l) (hG : Measurable G)
include hl hG

lemma up_joint : Measurable (Function.uncurry fun x y : Gas n => up (seen l G x) (seen l G y)) := by
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  exact up_meas.comp ((hg.comp measurable_fst).prodMk (hg.comp measurable_snd))

lemma down_joint : Measurable (Function.uncurry fun x y : Gas n => up (seen l G y) (seen l G x)) := by
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  exact up_meas.comp ((hg.comp measurable_snd).prodMk (hg.comp measurable_fst))

lemma drop_meas (I : Finset (Idx n)) (p : Idx n) :
    Measurable (fun x => drop S₀ (hide l I G x) (seen l G x) (lost l G p x)) := by
  have hf := hide_meas (G:=G) I hl hG
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hh := lost_meas hl hG p
  unfold drop
  exact (measurable_const.mul (((mild_meas S₀).comp (hg.prodMk hh)).mul (cost_comp hg hh))).add
    (((sharp_meas S₀).comp (hg.prodMk hh)).mul (hf.mul (up_meas.comp (hh.prodMk hg))))

lemma rest_meas (p : Idx n) :
    Measurable (fun x => rest₀ S₀ (seen l G x) (lost l G p x)) := by
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hh := lost_meas hl hG p
  unfold rest₀
  exact ((sharp_meas S₀).comp (hg.prodMk hh)).mul (measurable_const.mul hg)

lemma gain_joint (I : Finset (Idx n)) (p q : Idx n) :
    Measurable (Function.uncurry (gainOf l L S₀ G I p q)) :=
  (fall_meas l L p q).mul ((drop_meas hl hG I p).comp measurable_fst)

lemma waste_joint (p q : Idx n) : Measurable (Function.uncurry (wasteOf l L S₀ G p q)) :=
  (fall_meas l L p q).mul ((rest_meas hl hG p).comp measurable_fst)

lemma error_joint (i j : Idx n) : Measurable (Function.uncurry (error l G i j)) :=
  (move_meas l i j).mul ((cost_comp (hide_meas {i,j} hl hG) (hide_meas ∅ hl hG)).comp measurable_fst)
end Meas

lemma same_seen {x y : Gas n} (h : Same l {i,j} x y) : seen l G x = seen l G y :=
  hide_sees l ∅ G x y fun k hk => h k (by
    rcases hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact absurd hk (Finset.notMem_empty _))

/-- Growth of the entropy of the data in the collisions of one pair, against gains and errors. -/
theorem pair_balance (h : FreeCollision) (hl : 0 < l) (hij : i ≠ j) (h5 : 5 ≤ S₀) (hb : Angular b)
    (hG : Measurable G) (hB : B ≠ ∞) (hGB : ∀ x, G x ≤ B) (hc : Conserved G) :
    flux γ b i j (fun x y => G x * up (seen l G x) (seen l G y)) +
      (flux γ b i j (gainOf l L S₀ G {i,j} i j) + flux γ b j i (gainOf l L S₀ G {i,j} j i)) ≤
    flux γ b i j (fun x y => G x * up (seen l G y) (seen l G x)) +
      (2*flux γ b i j (error l G i j) +
        (flux γ b i j (wasteOf l L S₀ G i j) + flux γ b j i (wasteOf l L S₀ G j i))) := by
  have hf := hide_meas (G:=G) {i,j} hl hG
  have hu := up_joint hl hG
  have hd := down_joint hl hG
  have e1 := flux_mean (γ:=γ) (i:=i) (j:=j) hl hb hG hu fun x y x' y' h1 h2 => by
    rw [same_seen h1,same_seen h2]
  have e2 := flux_mean (γ:=γ) (i:=i) (j:=j) hl hb hG hd fun x y x' y' h1 h2 => by
    rw [same_seen h1,same_seen h2]
  have mu : Measurable (Function.uncurry fun x y => hide l {i,j} G x * up (seen l G x) (seen l G y)) :=
    (hf.comp measurable_fst).mul hu
  have md : Measurable (Function.uncurry fun x y => hide l {i,j} G x * up (seen l G y) (seen l G x)) :=
    (hf.comp measurable_fst).mul hd
  have g1 := gain_joint (L:=L) (S₀:=S₀) hl hG {i,j} i j
  have g2 := gain_joint (L:=L) (S₀:=S₀) hl hG {i,j} j i
  have w1 := waste_joint (L:=L) (S₀:=S₀) hl hG i j
  have w2 := waste_joint (L:=L) (S₀:=S₀) hl hG j i
  have er := error_joint hl hG i j
  have er2 : Measurable (Function.uncurry fun x y => 2*error l G i j x y) := measurable_const.mul er
  rw [e1,e2,flux_comm hij.symm (gainOf l L S₀ G {i,j} j i),
    flux_comm hij.symm (wasteOf l L S₀ G j i),← flux_const hb er,← flux_add hb g1,← flux_add hb w1,
    ← flux_add hb er2,← flux_add hb mu,← flux_add hb md]
  refine flux_compare h hij hb (mu.add (g1.add g2)) (md.add (er2.add (w1.add w2))) ?_
  have hz := hide_zero hl hG {i,j}
  filter_upwards [hz,ae_change h hij hz] with x h1 h2
  filter_upwards [h2,angular_unit] with u h3 hu
  have := collision_bound (L:=L) (S₀:=S₀) hl hij h5 hB hGB (fun k => change_other x u k) h1 h3
    (hide_conserved hG hc hij x hu)
  dsimp only at this ⊢
  calc
    _ = _ := by ring
    _ ≤ _ := this
    _ = _ := by ring

end KacRelaxation.Fast
