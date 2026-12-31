-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellCouple

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Fast
variable {n : ℕ} {a l σ D : ℝ} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {S T : Finset (Idx n)}

/-- Adding one element to a set, counted in two ways. -/
lemma count_twice (q : Finset (Idx n) → ℝ≥0∞) (s : ℕ) :
    ((s+1 : ℕ) : ℝ≥0∞) * ∑ J ∈ Finset.powersetCard (s+1) Finset.univ, q J =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), ∑ i ∈ Sᶜ, q (insert i S) := by
  have h1 : ((s+1 : ℕ) : ℝ≥0∞) * ∑ J ∈ Finset.powersetCard (s+1) Finset.univ, q J =
      ∑ J ∈ Finset.powersetCard (s+1) (Finset.univ : Finset (Idx n)), ∑ _i ∈ J, q J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const,(Finset.mem_powersetCard.mp hJ).2,nsmul_eq_mul]
  rw [h1,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,i⟩ h
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp h
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_erase_of_mem h2,(Finset.mem_powersetCard.mp h1).2]; rfl
    · exact Finset.mem_compl.mpr (Finset.notMem_erase i J)
  · rintro ⟨S,i⟩ h
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp h
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp h2),(Finset.mem_powersetCard.mp h1).2]
    · exact Finset.mem_insert_self i S
  · rintro ⟨J,i⟩ h
    have h2 := (Finset.mem_sigma.mp h).2
    dsimp only
    rw [Finset.insert_erase h2]
  · rintro ⟨S,i⟩ h
    have h2 := Finset.mem_compl.mp (Finset.mem_sigma.mp h).2
    dsimp only
    rw [Finset.erase_insert h2]
  · rintro ⟨J,i⟩ h
    have h2 := (Finset.mem_sigma.mp h).2
    dsimp only
    rw [Finset.insert_erase h2]

/-- Growth of the mean over all sets with a given number of elements. -/
lemma level_mean {q : Finset (Idx n) → ℝ≥0∞} {M : ℕ} {K : ℝ≥0∞}
    (h : ∀ S, S.card ≤ M → (∑ i ∈ Sᶜ, q (insert i S)) ≤ Sᶜ.card*(q S + K)) (s : ℕ) (hs : s ≤ M+1) :
    (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), q S) ≤
      ((n+2).choose s : ℝ≥0∞) * (q ∅ + s*K) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h0 := ih (by omega)
    have h1 := count_twice q s
    have h2 : (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), ∑ i ∈ Sᶜ, q (insert i S)) ≤
        ((n+2-s : ℕ) : ℝ≥0∞) * (((n+2).choose s : ℝ≥0∞) * (q ∅ + ((s+1:ℕ):ℝ≥0∞)*K)) := by
      calc _ ≤ ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)),
            ((n+2-s : ℕ) : ℝ≥0∞) * (q S + K) := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hc := (Finset.mem_powersetCard.mp hS).2
              have := h S (by omega)
              rwa [Finset.card_compl,Fintype.card_fin,hc] at this
        _ = ((n+2-s : ℕ) : ℝ≥0∞) * ((∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), q S) +
              ((n+2).choose s : ℝ≥0∞)*K) := by
              rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_powersetCard,
                Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        _ ≤ _ := by
              refine mul_le_mul' le_rfl ((add_le_add h0 le_rfl).trans (le_of_eq ?_))
              push_cast; ring
    rw [← h1] at h2
    have hc : ((n+2).choose (s+1) : ℝ≥0∞) * ((s+1:ℕ):ℝ≥0∞) = ((n+2).choose s : ℝ≥0∞) * ((n+2-s:ℕ):ℝ≥0∞) := by
      exact_mod_cast Nat.choose_succ_right_eq (n+2) s
    have hne : ((s+1:ℕ):ℝ≥0∞) ≠ 0 := by simp
    have hnt : ((s+1:ℕ):ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [← ENNReal.mul_le_mul_iff_right hne hnt]
    refine h2.trans (le_of_eq ?_)
    calc _ = (((n+2).choose s : ℝ≥0∞) * ((n+2-s:ℕ):ℝ≥0∞)) * (q ∅ + ((s+1:ℕ):ℝ≥0∞)*K) := by ring
      _ = _ := by rw [← hc]; ring

/-- Mean number of elements of the random set. -/
lemma coin_mean (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (∑ S : Finset (Idx n), coin σ S) = 1 ∧ (∑ S : Finset (Idx n), coin σ S * S.card) = Count n*σ := by
  classical
  have h (r : Idx n → ℝ) : (∑ S : Finset (Idx n), coin σ S * ∏ i ∈ Sᶜ, r i) =
      ∏ i, (σ + (1-σ)*r i) := by
    have h := Finset.prod_add (fun _ : Idx n => σ) (fun i => (1-σ)*r i) Finset.univ
    rw [Finset.powerset_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold coin
    rw [Finset.prod_const,← Finset.compl_eq_univ_sdiff,Finset.prod_mul_distrib,Finset.prod_const]
    ring
  constructor
  · have := h fun _ => 1
    simpa using this
  · have h2 (i : Idx n) : (∑ S : Finset (Idx n), coin σ S * if i ∈ S then 1 else 0) = σ := by
      have := h fun j => if j = i then 0 else 1
      have e1 (S : Finset (Idx n)) : (∏ j ∈ Sᶜ, if j = i then (0:ℝ) else 1) = if i ∈ S then 1 else 0 := by
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]
          exact Finset.prod_eq_one fun j hj => ite_eq_right fun h => Finset.mem_compl.mp hj (by rw [h]; exact hi)
        · rw [ite_eq_right hi]
          exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (ite_eq_left rfl)
      simp only [e1] at this
      rw [this,Finset.prod_eq_single i (fun j _ hj => by rw [ite_eq_right hj]; ring)
        fun h => absurd (Finset.mem_univ i) h]
      simp
    have e2 (S : Finset (Idx n)) : coin σ S * S.card = ∑ i, coin σ S * if i ∈ S then 1 else 0 := by
      rw [← Finset.mul_sum]
      congr 1
      simp
    simp only [e2]
    rw [Finset.sum_comm]
    simp only [h2]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Mean over the small random sets. -/
lemma coin_level {q : Finset (Idx n) → ℝ≥0∞} {M : ℕ} {K : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (h : ∀ S, S.card ≤ M → (∑ i ∈ Sᶜ, q (insert i S)) ≤ Sᶜ.card*(q S + ENNReal.ofReal K)) :
    (∑ S : Finset (Idx n), if S.card ≤ M then ENNReal.ofReal (coin σ S) * q S else 0) ≤
      q ∅ + ENNReal.ofReal (Count n*σ*K) := by
  classical
  let c := fun s : ℕ => ENNReal.ofReal (σ^s*(1-σ)^(n+2-s))
  have hcoin (S : Finset (Idx n)) : ENNReal.ofReal (coin σ S) = c S.card := by
    unfold coin c; rw [Finset.card_compl,Fintype.card_fin]
  have hsplit (g : Finset (Idx n) → ℝ≥0∞) : (∑ S : Finset (Idx n), g S) =
      ∑ s ∈ Finset.range (n+3), ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), g S := by
    have := Finset.sum_powerset (Finset.univ : Finset (Idx n)) g
    rwa [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at this
  have hcard {s : ℕ} {S : Finset (Idx n)} (hS : S ∈ Finset.powersetCard s Finset.univ) : S.card = s :=
    (Finset.mem_powersetCard.mp hS).2
  obtain ⟨m1,m2⟩ := coin_mean (n:=n) hσ hσ1
  have hc0 := coin_nonneg (n:=n) hσ hσ1
  have e1 : (∑ S : Finset (Idx n), ENNReal.ofReal (coin σ S)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => hc0 S,m1,ENNReal.ofReal_one]
  have e2 : (∑ S : Finset (Idx n), ENNReal.ofReal (coin σ S) * (S.card : ℝ≥0∞)) =
      ENNReal.ofReal (Count n*σ) := by
    rw [← m2,ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hc0 S) (Nat.cast_nonneg _)]
    exact Finset.sum_congr rfl fun S _ => by rw [ENNReal.ofReal_mul (hc0 S),ENNReal.ofReal_natCast]
  have hN : 0 ≤ Count n := by unfold Count; positivity
  calc (∑ S : Finset (Idx n), if S.card ≤ M then ENNReal.ofReal (coin σ S) * q S else 0)
      ≤ ∑ S : Finset (Idx n), ENNReal.ofReal (coin σ S) * (q ∅ + S.card*ENNReal.ofReal K) := by
        rw [hsplit,hsplit]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hs : s ≤ M
        · calc _ = c s * ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)), q S := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun S hS => ?_
                rw [hcoin,hcard hS,ite_eq_left hs]
            _ ≤ c s * (((n+2).choose s : ℝ≥0∞) * (q ∅ + s*ENNReal.ofReal K)) :=
                mul_le_mul' le_rfl (level_mean h s (by omega))
            _ = ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)),
                  ENNReal.ofReal (coin σ S) * (q ∅ + S.card*ENNReal.ofReal K) := by
                have : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Idx n)),
                    ENNReal.ofReal (coin σ S) * (q ∅ + S.card*ENNReal.ofReal K) =
                      c s * (q ∅ + s*ENNReal.ofReal K) := fun S hS => by rw [hcoin,hcard hS]
                rw [Finset.sum_congr rfl this,Finset.sum_const,Finset.card_powersetCard,
                  Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                ring
        · refine (le_of_eq ?_).trans zero_le
          exact Finset.sum_eq_zero fun S hS => by rw [hcard hS,ite_eq_right hs]
    _ = (∑ S : Finset (Idx n), ENNReal.ofReal (coin σ S)) * q ∅ +
          (∑ S : Finset (Idx n), ENNReal.ofReal (coin σ S) * (S.card : ℝ≥0∞)) * ENNReal.ofReal K := by
        rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by rw [e1,e2,one_mul,← ENNReal.ofReal_mul (mul_nonneg hN hσ)]

/-- Four sets that cover a set, each with about one quarter of the elements. -/
lemma cut_half (A : Finset (Idx n)) {m : ℕ} (h : A.card ≤ 2*m) :
    ∃ A₁ ⊆ A, A₁.card ≤ m ∧ (A \ A₁).card ≤ m := by
  by_cases h1 : A.card ≤ m
  · exact ⟨A,subset_rfl,h1,by simp⟩
  · obtain ⟨A₁,h2,h3⟩ := Finset.exists_subset_card_eq (s:=A) (n:=m) (by omega)
    exact ⟨A₁,h2,h3.le,by rw [Finset.card_sdiff_of_subset h2]; omega⟩

/-- Exact growth when one more velocity is known. -/
lemma know_one (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hGB : ∀ x, G x ≤ B)
    {i : Idx n} (hi : i ∉ S) :
    (∫⁻ x, rel (hide l (insert i S) G x) 1 ∂free n) =
      (∫⁻ x, rel (hide l (insert i S) G x) (hide l S G x) ∂free n) +
        ∫⁻ x, rel (hide l S G x) 1 ∂free n := by
  let _ := slow_probability hl
  let μ := fun _ : Idx n => slowLaw l
  have hm (I : Finset (Idx n)) := hide_meas (G:=G) I hl hG
  have e1 (I : Finset (Idx n)) : (∫⁻ x, rel (hide l I G x) 1 ∂free n) =
      ∫⁻ y, ∫⁻ b, rel (avg μ Iᶜ (fun z => G (mix l y z)) b) 1 ∂slowGas n l ∂free n := by
    rw [free_int hl (fun x => rel (hide l I G x) 1) (cost_comp (hm I) measurable_const)]
    refine lintegral_congr fun y => lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    dsimp only
    rw [hide_mix I y hb]
  have e2 : (∫⁻ x, rel (hide l (insert i S) G x) (hide l S G x) ∂free n) =
      ∫⁻ y, ∫⁻ b, rel (avg μ (insert i S)ᶜ (fun z => G (mix l y z)) b)
        (avg μ Sᶜ (fun z => G (mix l y z)) b) ∂slowGas n l ∂free n := by
    rw [free_int hl (fun x => rel (hide l (insert i S) G x) (hide l S G x))
      (cost_comp (hm _) (hm _))]
    refine lintegral_congr fun y => lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    dsimp only
    rw [hide_mix _ y hb,hide_mix _ y hb]
  have hmeas : Measurable (fun y => ∫⁻ b, rel (avg μ (insert i S)ᶜ (fun z => G (mix l y z)) b)
        (avg μ Sᶜ (fun z => G (mix l y z)) b) ∂slowGas n l) := by
    have h1 : Measurable (fun p : Gas n × Gas n => rel (hide l (insert i S) G (mix l p.1 p.2))
        (hide l S G (mix l p.1 p.2))) :=
      rel_meas.comp (((hm _).comp (mix_meas l)).prodMk ((hm _).comp (mix_meas l)))
    have h2 := h1.lintegral_prod_right' (ν:=slowGas n l)
    refine (congrArg Measurable (funext fun y => ?_)).mpr h2
    refine lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    dsimp only
    rw [hide_mix _ y hb,hide_mix _ y hb]
  rw [e1,e1,e2,← lintegral_add_left hmeas]
  refine lintegral_congr fun y => ?_
  exact chain_step (μ:=μ) (hG.comp (mix_right l y)) hB (fun _ => hGB _) hi hB1

/-- Growth summed over all particles that are not known. -/
lemma know_more (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hGB : ∀ x, G x ≤ B)
    (hD : 0 ≤ D) (hbud : Budget l G D) (hS : 4*S.card ≤ n+2) :
    (∑ i ∈ Sᶜ, ∫⁻ x, rel (hide l (insert i S) G x) 1 ∂free n) ≤
      Sᶜ.card*((∫⁻ x, rel (hide l S G x) 1 ∂free n) + ENNReal.ofReal (8*D/Count n)) := by
  let g := fun i => ∫⁻ x, rel (hide l (insert i S) G x) (hide l S G x) ∂free n
  let m := (n+5)/4
  have hA : Sᶜ.card ≤ 2*(2*m) := by
    rw [Finset.card_compl,Fintype.card_fin]; unfold m; omega
  obtain ⟨A,hA0,hA1,hA2⟩ := cut_half Sᶜ hA
  obtain ⟨A₁,h10,h11,h12⟩ := cut_half A hA1
  obtain ⟨A₂,h20,h21,h22⟩ := cut_half (Sᶜ \ A) hA2
  have part {J : Finset (Idx n)} (hJ : J ⊆ Sᶜ) (hJm : J.card ≤ m) : (∑ i ∈ J, g i) ≤ ENNReal.ofReal D := by
    have hd : Disjoint J S := Finset.disjoint_left.mpr fun i h1 h2 => Finset.mem_compl.mp (hJ h1) h2
    have h1 := slow_information (w:=fun _ => 1) hl hG hB hB1 hGB S J hd measurable_const
      (fun _ _ _ => rfl)
    simp only [one_mul] at h1
    refine h1.trans (hbud.total _ ?_)
    have := Finset.card_union_le J S
    unfold m at hJm; omega
  have hsum : (∑ i ∈ Sᶜ, g i) ≤ 4*ENNReal.ofReal D := by
    rw [← Finset.sum_sdiff hA0,← Finset.sum_sdiff h10,← Finset.sum_sdiff h20]
    have p1 := part (J:=A \ A₁) (Finset.sdiff_subset.trans hA0) h12
    have p2 := part (h10.trans hA0) h11
    have p3 := part ((Finset.sdiff_subset.trans Finset.sdiff_subset : (Sᶜ \ A) \ A₂ ⊆ Sᶜ)) h22
    have p4 := part (h20.trans Finset.sdiff_subset) h21
    refine (add_le_add (add_le_add p3 p4) (add_le_add p1 p2)).trans (le_of_eq ?_)
    ring
  have he : (∑ i ∈ Sᶜ, ∫⁻ x, rel (hide l (insert i S) G x) 1 ∂free n) =
      (∑ i ∈ Sᶜ, g i) + Sᶜ.card*∫⁻ x, rel (hide l S G x) 1 ∂free n := by
    rw [Finset.sum_congr rfl fun i hi => know_one hl hG hB hB1 hGB (Finset.mem_compl.mp hi),
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [he,mul_add,add_comm]
  refine add_le_add le_rfl (hsum.trans ?_)
  have hN : 0 < Count n := by unfold Count; positivity
  have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : Count n/2 ≤ (Sᶜ.card : ℝ) := by
    have h5 : n+2 ≤ 2*Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    have : ((n+2:ℕ):ℝ) ≤ 2*(Sᶜ.card:ℝ) := by exact_mod_cast h5
    unfold Count; linarith
  have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 8*D/Count n by positivity)
  have e : Count n/2*(8*D/Count n) = 4*D := by field_simp; ring
  linarith

/-- The information of the fast data together with a small random set of slow velocities. -/
theorem random_information (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B)
    (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D) (hbud : Budget l G D) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then
      ENNReal.ofReal (coin σ S) * ∫⁻ x, rel (hide l S G x) 1 ∂free n else 0) ≤
        info l G + ENNReal.ofReal (8*σ*D) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have := coin_level (M:=(n+2)/4) (K:=8*D/Count n) (by positivity) hσ hσ1
    (q:=fun S => ∫⁻ x, rel (hide l S G x) 1 ∂free n) fun S hS =>
      know_more hl hG hB hB1 hGB hD hbud (by omega)
  refine this.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  field_simp

end KacRelaxation.Tell
