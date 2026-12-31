-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterSet
public import KacRelaxation.Proofs.NearSmall
public import KacRelaxation.Proofs.EvolutionRate

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Crowd

open Sphere (Boxed)
open Tightening
open Tell (eta_nonneg eta_meas)
variable {n m : ℕ} {a B r γ ρ ε : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- An event that is improbable from each initial state carries little entropy. -/
theorem move_weight {P : (Gas n → ℝ) → Gas n → ℝ} (act : Action (πN n) P) {φ : Gas n → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ v, 0 ≤ φ v) (hφ1 : ∀ v, φ v ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ g : Gas n → ℝ, Density (πN n) g → Bdd (πN n) g → Symmetric (πN n) g →
      (∫ v, φ v*P g v ∂πN n) ≤ ε)
    (hf : Density (πN n) f) (hb : Bdd (πN n) f) (hs : Symmetric (πN n) f) :
    (∫ v, φ v*eta (P f v) ∂πN n) ≤ ε*H (πN n) f := by
  let _ := gas_probability n
  have hfp : Part (πN n) f := ⟨hf.meas,hf.nonneg,hb⟩
  have hP := act.maps f hfp
  have hdP : Density (πN n) (P f) := ⟨hP.meas,hP.nonneg,(act.integral f hfp).trans hf.mass⟩
  let g := fun v => eta (f v)
  have hg : Part (πN n) g := hfp.eta_part
  have hPg := act.maps g hg
  have hall : ∀ᵐ v ∂πN n, ∀ q : ℚ, (q:ℝ)*P f v + 1 ≤ P g v + exp q :=
    ae_all_iff.mpr fun q => pushed_tangent act hfp q
  have hle : ∀ᵐ v ∂πN n, eta (P f v) ≤ P g v := by
    filter_upwards [hall,hP.nonneg] with v hv hv0
    exact eta_sup hv0 fun q => hv q
  have hφb (v) : |φ v| ≤ 1 := by rw [abs_of_nonneg (hφ0 v)]; exact hφ1 v
  have i1 : Integrable (fun v => φ v*eta (P f v)) (πN n) :=
    Peel.weight_int hP.eta_part.integrable hφ (ae_of_all _ hφb)
  have i2 : Integrable (fun v => φ v*P g v) (πN n) := Peel.weight_int hPg.integrable hφ (ae_of_all _ hφb)
  have hH : (∫ v, g v ∂πN n) = H (πN n) f := int_eta hf hb
  have h1 : (∫ v, φ v*eta (P f v) ∂πN n) ≤ ∫ v, φ v*P g v ∂πN n :=
    integral_mono_ae i1 i2 (hle.mono fun v hv => mul_le_mul_of_nonneg_left hv (hφ0 v))
  refine h1.trans ?_
  have hM0 : 0 ≤ H (πN n) f := H_nonneg hf
  rcases hM0.eq_or_lt with h0 | hM
  · -- no entropy at the start
    have h2 : (∫ v, P g v ∂πN n) = 0 := by
      have := act.integral g hg
      unfold mass at this; rw [this,hH,← h0]
    have h3 : (∫ v, φ v*P g v ∂πN n) ≤ ∫ v, P g v ∂πN n :=
      integral_mono_ae i2 hPg.integrable (hPg.nonneg.mono fun v hv => mul_le_of_le_one_left hv (hφ1 v))
    rw [← h0,mul_zero]; linarith
  let M := H (πN n) f
  let G := fun v => M⁻¹*g v
  have hG : Part (πN n) G := by
    refine ⟨measurable_const.mul hg.meas,hg.nonneg.mono fun v hv => mul_nonneg (inv_pos.mpr hM).le hv,?_⟩
    obtain ⟨Q,hQ⟩ := hg.bdd
    exact ⟨M⁻¹*Q,hQ.mono fun v hv => mul_le_mul_of_nonneg_left hv (inv_pos.mpr hM).le⟩
  have hGd : Density (πN n) G := by
    refine ⟨hG.meas,hG.nonneg,?_⟩
    unfold G; rw [integral_const_mul,hH]; exact inv_mul_cancel₀ hM.ne'
  have hGs : Symmetric (πN n) G := fun e => (hs e).mono fun v hv => by
    change M⁻¹*eta (f (v ∘ e)) = M⁻¹*eta (f v); rw [hv]
  have h2 := h G hGd hG.bdd hGs
  have h3 := act.scale g hg M⁻¹ (inv_pos.mpr hM).le
  have h4 : (∫ v, φ v*P G v ∂πN n) = M⁻¹*∫ v, φ v*P g v ∂πN n := by
    rw [← integral_const_mul]
    exact integral_congr_ae (h3.mono fun v hv => by
      change φ v*P (fun x => M⁻¹*g x) v = _; rw [hv]; ring)
  rw [h4,inv_mul_le_iff₀ hM] at h2
  linarith

/-- In a crowded state many pairs are close. -/
lemma crowd_pairs (hm : n+2 ≤ 2*m) (hn : 18 ≤ n) (v : Gas n) :
    (crowd n r m).indicator 1 v ≤ 5/(Count n)^2*
      ∑ i, ∑ j ∈ Finset.univ.erase i, {v : Gas n | ‖v i - v j‖ < 2*r}.indicator (1 : Gas n → ℝ) v := by
  classical
  have hN : 20 ≤ Count n := by
    have : (18:ℝ) ≤ n := by exact_mod_cast hn
    unfold Count; push_cast; linarith
  have h0 (i j : Idx n) : 0 ≤ {v : Gas n | ‖v i - v j‖ < 2*r}.indicator (1 : Gas n → ℝ) v :=
    indicator_nonneg (fun _ _ => zero_le_one) v
  by_cases hv : v ∈ crowd n r m
  swap
  · rw [indicator_of_notMem hv]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
  rw [indicator_of_mem hv,Pi.one_apply]
  obtain ⟨c,hc⟩ := hv
  let A := Finset.univ.filter fun j => ‖v j - c‖ < r
  have hA : m ≤ A.card := hc
  have h1 : (A.card:ℝ)*((A.card:ℝ)-1) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, {v : Gas n | ‖v i - v j‖ < 2*r}.indicator (1 : Gas n → ℝ) v := by
    calc _ = ∑ i ∈ A, ∑ _j ∈ A.erase i, (1:ℝ) := by
          rw [Finset.sum_congr rfl fun i hi => by
            rw [Finset.sum_const,Finset.card_erase_of_mem hi,nsmul_eq_mul,mul_one],
            Finset.sum_const,nsmul_eq_mul]
          have : 1 ≤ A.card := by omega
          rw [Nat.cast_sub this]; simp
      _ ≤ ∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, {v : Gas n | ‖v i - v j‖ < 2*r}.indicator (1 : Gas n → ℝ) v := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase i (Finset.subset_univ A)) fun j _ _ => h0 i j)
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          have h2 : ‖v i - v j‖ < 2*r := by
            calc _ = ‖(v i-c)-(v j-c)‖ := by congr 1; abel
              _ ≤ ‖v i-c‖+‖v j-c‖ := norm_sub_le _ _
              _ < _ := by linarith
          rw [indicator_of_mem (show v ∈ {v : Gas n | ‖v i - v j‖ < 2*r} from h2)]; simp
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => h0 i j
  have h2 : Count n/2 ≤ (A.card:ℝ) := by
    have : n+2 ≤ 2*A.card := by omega
    have : Count n ≤ 2*(A.card:ℝ) := by unfold Count; exact_mod_cast this
    linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h3 : Count n/2*(Count n/2-1) ≤ (A.card:ℝ)*((A.card:ℝ)-1) :=
    mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Mean over one pair, for symmetric densities. -/
lemma pair_mean {g : Gas n → ℝ} (hg : Density (πN n) g) (hs : Symmetric (πN n) g) {i j : Idx n}
    (hij : i ≠ j) (ρ : ℝ) :
    (∫ v, {v : Gas n | ‖v i - v j‖ < ρ}.indicator (1 : Gas n → ℝ) v*g v ∂πN n) =
      ∫ v, Near.close ρ v*g v ∂πN n := by
  classical
  obtain ⟨e,he0,he1⟩ : ∃ e : Equiv.Perm (Idx n), e i = 0 ∧ e j = 1 := by
    let e₁ := Equiv.swap i (0:Idx n)
    let k := e₁ j
    have hk : k ≠ 0 := fun h => hij (e₁.injective (by rw [Equiv.swap_apply_left]; exact h.symm))
    refine ⟨e₁.trans (Equiv.swap k 1),?_,?_⟩
    · rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hk.symm Fin.zero_ne_one]
    · rw [Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
  have hS : MeasurableSet {v : Gas n | ‖v i - v j‖ < ρ} := by
    have : Measurable (fun v : Gas n => ‖v i - v j‖) := by fun_prop
    exact measurableSet_lt this measurable_const
  rw [← Peel.perm_int (g:=fun v => {v : Gas n | ‖v i - v j‖ < ρ}.indicator (1 : Gas n → ℝ) v*g v)
    ((measurable_one.indicator hS).mul hg.meas) e]
  refine integral_congr_ae ((hs e).mono fun v hv => ?_)
  change {v : Gas n | ‖v i - v j‖ < ρ}.indicator (1 : Gas n → ℝ) (v ∘ e)*g (v ∘ e) = Near.close ρ v*g v
  rw [hv]
  congr 1
  rw [Near.close_eq]
  by_cases h : ‖v 0 - v 1‖ < ρ
  · rw [ite_eq_left h,indicator_of_mem (show v ∘ e ∈ {v : Gas n | ‖v i - v j‖ < ρ} by
      change ‖v (e i) - v (e j)‖ < ρ; rw [he0,he1]; exact h)]; rfl
  · rw [ite_eq_right h,indicator_of_notMem (show v ∘ e ∉ {v : Gas n | ‖v i - v j‖ < ρ} by
      change ¬‖v (e i) - v (e j)‖ < ρ; rw [he0,he1]; exact h)]

/-- Crowded states are improbable if close pairs are. -/
lemma crowd_mean {g : Gas n → ℝ} (hg : Density (πN n) g) (hs : Symmetric (πN n) g)
    (hm : n+2 ≤ 2*m) (hn : 18 ≤ n) (h : (∫ v, Near.close (2*r) v*g v ∂πN n) ≤ ε) (hε : 0 ≤ ε) :
    (∫ v, (crowd n r m).indicator 1 v*g v ∂πN n) ≤ 5*ε := by
  let _ := gas_probability n
  have hN : 0 < Count n := by unfold Count; positivity
  have hgi := density_integrable hg
  let S := fun i j : Idx n => {v : Gas n | ‖v i - v j‖ < 2*r}
  have hS (i j : Idx n) : MeasurableSet (S i j) := by
    have : Measurable (fun v : Gas n => ‖v i - v j‖) := by fun_prop
    exact measurableSet_lt this measurable_const
  have ii (U : Set (Gas n)) (hU : MeasurableSet U) :
      Integrable (fun v => U.indicator (1 : Gas n → ℝ) v*g v) (πN n) := by
    refine Peel.weight_int hgi (measurable_one.indicator hU) (B:=1) (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]; simp
    · rw [indicator_of_notMem hv]; simp
  have hsum : Integrable (fun v => ∑ i, ∑ j ∈ Finset.univ.erase i, (S i j).indicator (1 : Gas n → ℝ) v*g v)
      (πN n) := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii _ (hS i j)
  have h1 : (∫ v, (crowd n r m).indicator 1 v*g v ∂πN n) ≤ 5/(Count n)^2*
      ∫ v, ∑ i, ∑ j ∈ Finset.univ.erase i, (S i j).indicator (1 : Gas n → ℝ) v*g v ∂πN n := by
    rw [← integral_const_mul]
    refine integral_mono_ae (ii _ (crowd_meas r m)) (hsum.const_mul _) (hg.nonneg.mono fun v hv => ?_)
    have := mul_le_mul_of_nonneg_right (crowd_pairs (r:=r) hm hn v) hv
    refine this.trans (le_of_eq ?_)
    dsimp only
    rw [mul_assoc]
    simp only [Finset.sum_mul]; rfl
  refine h1.trans ?_
  have h2 : (∫ v, ∑ i, ∑ j ∈ Finset.univ.erase i, (S i j).indicator (1 : Gas n → ℝ) v*g v ∂πN n) ≤
      (Count n)^2*ε := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii _ (hS i j)]
    have h3 (i : Idx n) : (∫ v, ∑ j ∈ Finset.univ.erase i, (S i j).indicator (1 : Gas n → ℝ) v*g v ∂πN n) ≤
        Count n*ε := by
      rw [integral_finsetSum _ fun j _ => ii _ (hS i j)]
      calc _ ≤ ∑ _j ∈ Finset.univ.erase i, ε := Finset.sum_le_sum fun j hj => by
            rw [pair_mean hg hs (Finset.ne_of_mem_erase hj).symm]; exact h
        _ ≤ ∑ _j : Idx n, ε := Finset.sum_le_univ_sum_of_nonneg fun _ => hε
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change Count n*(Count n*ε) = _; ring
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 5/(Count n)^2 by positivity)
  refine h4.trans (le_of_eq ?_)
  field_simp

/-- Probability that too much is told, in one state. -/
lemma excessive_bound (ha : 0 ≤ a) (v : Gas n) (hE : energy v = 3*Count n) :
    0 ≤ Tell.excessive a v ∧ Tell.excessive a v ≤ 1 ∧
      Tell.excessive a v ≤ a*(48 + (Count n)⁻¹*∑ j, ‖v j‖^4) := by
  classical
  have hN : 0 < Count n := by unfold Count; positivity
  have h1 : Tell.excessive a v = ∑ T, (Tell.told a T v - Tell.share a T v) := by
    unfold Tell.excessive; rw [Finset.sum_sub_distrib,Tell.told_sum]
  have hsh (T : Finset (Idx n)) := Tell.share_nonneg ha T v
  have hle : (∑ T, Tell.share a T v) ≤ 1 := by
    rw [← Tell.told_sum a v]; exact Finset.sum_le_sum fun T _ => Tell.share_le ha T v
  refine ⟨by unfold Tell.excessive; linarith,by
    unfold Tell.excessive; linarith [Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => hsh T],?_⟩
  -- Markov for the number and the energy of the told particles
  let u := fun i : Idx n => 16/Count n + ‖v i‖^2/Count n
  have hu (i) : 0 ≤ u i := by unfold u; positivity
  have h2 (T : Finset (Idx n)) : Tell.told a T v - Tell.share a T v ≤ Tell.told a T v*∑ i ∈ T, u i := by
    have ht := Tell.told_nonneg ha T v
    by_cases hg : Tell.good T v
    · have : Tell.share a T v = Tell.told a T v := ite_eq_left hg
      rw [this,sub_self]; exact mul_nonneg ht (Finset.sum_nonneg fun i _ => hu i)
    · have : Tell.share a T v = 0 := ite_eq_right hg
      rw [this,sub_zero]
      refine le_mul_of_one_le_right ht ?_
      unfold u
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div]
      have h3 : 0 ≤ (T.card:ℝ)*(16/Count n) := by positivity
      have h4 : 0 ≤ (∑ i ∈ T, ‖v i‖^2)/Count n := by positivity
      by_cases hc : 16*T.card ≤ n+2
      · have hl : Count n < Peel.load T v := by
          by_contra hn; exact hg ⟨hc,not_lt.mp hn⟩
        have : 1 ≤ (∑ i ∈ T, ‖v i‖^2)/Count n := by rw [one_le_div hN]; exact hl.le
        linarith
      · have : Count n ≤ 16*(T.card:ℝ) := by
          have : n+2 ≤ 16*T.card := by omega
          unfold Count; exact_mod_cast this
        have : 1 ≤ (T.card:ℝ)*(16/Count n) := by rw [mul_div_assoc',one_le_div hN]; linarith
        linarith
  have h5 (i : Idx n) : (∑ T : Finset (Idx n), Tell.told a T v*if i ∈ T then 1 else 0) = Tell.chance a (v i) := by
    let p := fun j => Tell.chance a (v j)
    let q := fun j => if j = i then 0 else exp (-a*‖v j‖^2)
    have h := Finset.prod_add p q Finset.univ
    have e1 : (∏ j, (p j+q j)) = Tell.chance a (v i) := by
      rw [Finset.prod_eq_single i (fun j _ hj => by
        unfold p q Tell.chance; rw [ite_eq_right hj]; ring) fun h => absurd (Finset.mem_univ i) h]
      unfold p q; rw [ite_eq_left rfl,add_zero]
    rw [e1,Finset.powerset_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold Tell.told
    rw [← Finset.compl_eq_univ_sdiff,mul_assoc]
    congr 1
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi,mul_one]
      exact Finset.prod_congr rfl fun j hj => by
        unfold q; rw [ite_eq_right fun h => Finset.mem_compl.mp hj (by rw [h]; exact hi)]
    · rw [ite_eq_right hi,mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by unfold q; exact ite_eq_left rfl)).symm
  rw [h1]
  calc _ ≤ ∑ T, Tell.told a T v*∑ i ∈ T, u i := Finset.sum_le_sum fun T _ => h2 T
    _ = ∑ i, u i*Tell.chance a (v i) := by
        have e2 (T : Finset (Idx n)) : Tell.told a T v*∑ i ∈ T, u i =
            ∑ i, u i*(Tell.told a T v*if i ∈ T then 1 else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T),Finset.mul_sum]
          rw [Finset.sum_eq_zero (s:=Finset.univ.filter fun i => i ∉ T) fun i hi => by
            rw [ite_eq_right (Finset.mem_filter.mp hi).2]; ring,add_zero]
          refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
          rw [ite_eq_left (Finset.mem_filter.mp hi).2]; ring
        simp only [e2]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,h5]
    _ ≤ ∑ i, u i*(a*‖v i‖^2) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Tell.chance_upper a (v i)) (hu i)
    _ = _ := by
        have e3 (i : Idx n) : u i*(a*‖v i‖^2) = a*(16/Count n*‖v i‖^2 + (Count n)⁻¹*‖v i‖^4) := by
          unfold u; field_simp
        simp only [e3]
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        change a*(16/Count n*energy v + _) = _
        rw [hE]; congr 2; field_simp; norm_num

end KacRelaxation.Crowd
