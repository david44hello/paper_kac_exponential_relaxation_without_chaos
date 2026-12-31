-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterMove
public import KacRelaxation.Proofs.TellEntropy

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Crowd

open Sphere (Boxed)
open Tightening (eta)
open Peel (Data readout eligible)
open Tell (eta_nonneg eta_meas eta_int share share_int)
variable {n m : ℕ} {a B r γ d C₁ C₂ Y : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- One threshold with a small layer. -/
lemma thin_layer (hf : Boxed f B) (hn : 38 ≤ n) (r : ℝ) :
    ∃ m : ℕ, n+2 ≤ 2*m ∧ 4*(m+3) ≤ 3*(n+2) ∧
      Count n*(∫ v, (crowd n r m \ crowd n r (m+3)).indicator (fun w => eta (f w)) v ∂πN n) ≤
        32*∫ v, (crowd n r ((n+3)/2)).indicator (fun w => eta (f w)) v ∂πN n := by
  classical
  let _ := gas_probability n
  let m₀ := (n+3)/2
  let k := (n+2)/8
  let U := fun i : ℕ => crowd n r (m₀+i) \ crowd n r (m₀+i+3)
  have hη := eta_int (n:=n) hf
  have hU (i : ℕ) : MeasurableSet (U i) := (crowd_meas r _).diff (crowd_meas r _)
  have h0 (v : Gas n) : 0 ≤ eta (f v) := eta_nonneg (hf.bound v).1
  let J := fun i => ∫ v, (U i).indicator (fun w => eta (f w)) v ∂πN n
  let X := ∫ v, (crowd n r m₀).indicator (fun w => eta (f w)) v ∂πN n
  have hpt (v : Gas n) : (∑ i ∈ Finset.range k, (U i).indicator (fun w => eta (f w)) v) ≤
      3*(crowd n r m₀).indicator (fun w => eta (f w)) v := by
    by_cases hv : v ∈ crowd n r m₀
    swap
    · rw [indicator_of_notMem hv,mul_zero]
      exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h : v ∈ U i => hv (crowd_mono (Nat.le_add_right m₀ i) h.1)) _).le
    rw [indicator_of_mem hv]
    let A := (Finset.range k).filter fun i => v ∈ U i
    have hA : A.card ≤ 3 := by
      rcases A.eq_empty_or_nonempty with h | h
      · rw [h]; simp
      let i₀ := A.min' h
      have hi₀ := (Finset.mem_filter.mp (A.min'_mem h)).2
      have hsub : A ⊆ Finset.Ico i₀ (i₀+3) := fun i hi => by
        refine Finset.mem_Ico.mpr ⟨A.min'_le i hi,?_⟩
        by_contra hn'
        have h1 := (Finset.mem_filter.mp hi).2.1
        exact hi₀.2 (crowd_mono (by omega) h1)
      exact (Finset.card_le_card hsub).trans (by simp)
    calc _ = ∑ i ∈ A, eta (f v) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : v ∈ U i
          · rw [indicator_of_mem h,ite_eq_left h]
          · rw [indicator_of_notMem h,ite_eq_right h]
      _ = A.card*eta (f v) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (h0 v)
  have hJi (i : ℕ) : Integrable (fun v => (U i).indicator (fun w => eta (f w)) v) (πN n) := hη.indicator (hU i)
  have hXi : Integrable (fun v => (crowd n r m₀).indicator (fun w => eta (f w)) v) (πN n) :=
    hη.indicator (crowd_meas r m₀)
  have hsum : (∑ i ∈ Finset.range k, J i) ≤ 3*X := by
    unfold J X
    rw [← integral_finsetSum _ fun i _ => hJi i,← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun i _ => hJi i) (hXi.const_mul 3) hpt
  have hk : 0 < k := by unfold k; omega
  obtain ⟨i,hi,hiJ⟩ : ∃ i ∈ Finset.range k, k*J i ≤ ∑ i ∈ Finset.range k, J i := by
    by_contra hn'
    push Not at hn'
    have h1 : (∑ i ∈ Finset.range k, ∑ i ∈ Finset.range k, J i) < ∑ i ∈ Finset.range k, k*J i :=
      Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hk⟩ hn'
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at h1
    exact lt_irrefl _ h1
  have hik := Finset.mem_range.mp hi
  refine ⟨m₀+i,by unfold m₀; omega,by unfold m₀; unfold k at hik; omega,?_⟩
  have hJ0 : 0 ≤ J i := integral_nonneg fun v => indicator_nonneg (fun w _ => h0 w) v
  have hNk : Count n ≤ 8*((k:ℝ)+1) := by
    have : n+2 ≤ 8*(k+1) := by unfold k; omega
    unfold Count; exact_mod_cast this
  have hk5 : (5:ℝ) ≤ k := by
    have : 5 ≤ k := by unfold k; omega
    exact_mod_cast this
  change Count n*J i ≤ 32*X
  have q1 := mul_le_mul_of_nonneg_right hNk hJ0
  have q2 : 8*((k:ℝ)+1)*J i ≤ 48/5*(k*J i) := by
    have := mul_le_mul_of_nonneg_right hk5 hJ0
    linarith
  have q3 := hiJ.trans hsum
  have q4 : 0 ≤ X := integral_nonneg fun v => indicator_nonneg (fun w _ => h0 w) v
  linarith

/-- The entropy of one state of the evolution, with all errors. -/
theorem state_bound (hγ : 0 < γ) (hg : γ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hn : 38 ≤ n) (ht : Peel.TripleLaw) (hC₁ : 0 ≤ C₁) (hf : Boxed f B) (hs : Peel.invariant f)
    (hd : Density (πN n) f) {M R : (T : Finset (Idx n)) → Data T → ℝ}
    (hrec : ∀ T, eligible T → 16*T.card ≤ n+2 → Tell.Record a C₁ C₂ d B f T (M T) (R T))
    (hY : (∑ T, if eligible T then ∫ v, share a T v*eta (M T (readout T v)) ∂πN n else 0) ≤ Y)
    {D : ℝ} (hD : (∫ v, meanWeight γ v*entropyField f v ∂πN n) ≤ D) :
    H (πN n) f ≤ (1+64*C₁/a)*(∫ v, (crowd n r ((n+3)/2)).indicator (fun w => eta (f w)) v ∂πN n) +
      (∫ v, Tell.excessive a v*eta (f v) ∂πN n) + 2*Y + 8 + 32*C₁/(a*r^γ)*(Count n*D) := by
  classical
  let _ := gas_probability n
  have hn2 : 2 ≤ n := by omega
  have hN : 0 < Count n := by unfold Count; positivity
  obtain ⟨m,hm1,hm2,hm3⟩ := thin_layer hf hn r
  let g := thin r (m+3) f
  have hgb : Boxed g (max B 1) := thin_box hf
  have hgs : Peel.invariant g := thin_invariant hs
  have h0 (v : Gas n) : 0 ≤ eta (f v) := eta_nonneg (hf.bound v).1
  have hηf := eta_int (n:=n) hf
  have hηg := eta_int (n:=n) hgb
  let X := ∫ v, (crowd n r ((n+3)/2)).indicator (fun w => eta (f w)) v ∂πN n
  have hcm := crowd_meas (n:=n) r
  have hrγ : 0 < r^γ := rpow_pos_of_pos hr _
  -- replace the density in the crowded states
  have s1 : H (πN n) f ≤ X + ∫ v, eta (g v) ∂πN n := by
    have e1 : H (πN n) f = ∫ v, eta (f v) ∂πN n := by
      have i1 : Integrable (fun v => f v * log (f v) - f v) (πN n) := hf.entropy.sub hf.integrable
      unfold eta H
      rw [integral_add i1 (integrable_const 1),integral_sub hf.entropy hf.integrable,hd.mass]
      simp
    rw [e1,← integral_add (hηf.indicator (hcm _)) hηg]
    refine integral_mono hηf ((hηf.indicator (hcm _)).add hηg) fun v => ?_
    change eta (f v) ≤ (crowd n r ((n+3)/2)).indicator (fun w => eta (f w)) v + eta (thin r (m+3) f v)
    by_cases hv : v ∈ crowd n r (m+3)
    · have hv' : v ∈ crowd n r ((n+3)/2) := crowd_mono (by omega) hv
      rw [indicator_of_mem hv']
      have : thin r (m+3) f v = 1 := ite_eq_left hv
      rw [this,eta_one,add_zero]
    · have : thin r (m+3) f v = f v := ite_eq_right hv
      rw [this]
      exact le_add_of_nonneg_left (indicator_nonneg (fun w _ => h0 w) v)
  -- told sets
  have s2 : (∫ v, eta (g v) ∂πN n) ≤ 2*(∑ T, if eligible T then Tell.portion a g T else 0) +
      ∫ v, Tell.excessive a v*eta (g v) ∂πN n := Tell.eta_portions ha.le hgb hgs
  have hexm : Measurable (Tell.excessive (n:=n) a) := by
    unfold Tell.excessive
    exact measurable_const.sub (Finset.measurable_fun_sum _ fun T _ => Tell.share_meas a T)
  have hexb : ∀ᵐ v ∂πN n, |Tell.excessive a v| ≤ 1 := (gas_shell n).mono fun v hv => by
    obtain ⟨e1,e2,_⟩ := excessive_bound ha.le v hv.1
    rw [abs_of_nonneg e1]; exact e2
  have s3 : (∫ v, Tell.excessive a v*eta (g v) ∂πN n) ≤ ∫ v, Tell.excessive a v*eta (f v) ∂πN n := by
    refine integral_mono_ae (Peel.weight_int hηg hexm hexb) (Peel.weight_int hηf hexm hexb)
      ((gas_shell n).mono fun v hv => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (excessive_bound ha.le v hv.1).1
    change eta (thin r (m+3) f v) ≤ _
    unfold thin; split
    · rw [eta_one]; exact h0 v
    · exact le_rfl
  -- one told set
  let G := fun v => Peel.weight 2 v*Peel.gap g v
  have hG0 (v) : 0 ≤ G v := mul_nonneg (Peel.weight_pos _ _).le (Peel.gap_nonneg hgb v)
  have hGi : Integrable G (πN n) := Peel.weighted_gap_int ht hn2 (by norm_num) hgb
  have s4 : (∑ T, if eligible T then Tell.portion a g T else 0) ≤ Y + 4 +
      C₁*Count n*∫ v, exp (-a*tripleSq v)*G v ∂πN n := by
    let zT := fun T : Finset (Idx n) => ∫ v, share a T v*f v ∂πN n
    let uT := fun T : Finset (Idx n) => ∫ v, share a T v ∂πN n
    have hsh (T : Finset (Idx n)) (v : Gas n) : 0 ≤ share a T v := Tell.share_nonneg ha.le T v
    have hsum1 (v : Gas n) : (∑ T, share a T v) ≤ 1 := by
      rw [← Tell.told_sum a v]; exact Finset.sum_le_sum fun T _ => Tell.share_le ha.le T v
    have kz (T) : Integrable (fun v => share a T v*f v) (πN n) := share_int ha.le T hf.integrable
    have ku (T) : Integrable (fun v => share a T v) (πN n) := by
      have := share_int ha.le T (integrable_const (μ:=πN n) (1:ℝ)); simpa using this
    have hz1 : (∑ T, zT T) ≤ 1 := by
      unfold zT
      rw [← integral_finsetSum _ fun T _ => kz T]
      refine (integral_mono (integrable_finsetSum _ fun T _ => kz T) hf.integrable fun v => ?_).trans_eq hd.mass
      dsimp only
      rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (hf.bound v).1 (hsum1 v)
    have hu1 : (∑ T, uT T) ≤ 1 := by
      unfold uT
      rw [← integral_finsetSum _ fun T _ => ku T]
      refine (integral_mono (integrable_finsetSum _ fun T _ => ku T) (integrable_const (1:ℝ)) hsum1).trans_eq ?_
      simp
    have hz0 (T) : 0 ≤ zT T := integral_nonneg fun v => mul_nonneg (hsh T v) (hf.bound v).1
    have hu0 (T) : 0 ≤ uT T := integral_nonneg fun v => hsh T v
    have hGT (T) : Integrable (fun v => share a T v*G v) (πN n) := share_int ha.le T hGi
    have hone (T : Finset (Idx n)) : (if eligible T then Tell.portion a g T else 0) ≤
        (if eligible T then ∫ v, share a T v*eta (M T (readout T v)) ∂πN n else 0) + 2*zT T + 2*uT T +
          C₁*Count n*∫ v, (if eligible T then share a T v else 0)*G v ∂πN n := by
      by_cases hT : eligible T
      swap
      · simp only [hT,ite_false,zero_mul,integral_zero,mul_zero,add_zero,zero_add]
        linarith [hz0 T,hu0 T]
      simp only [hT,ite_true]
      by_cases hT2 : 16*T.card ≤ n+2
      swap
      · have hs0 (v : Gas n) : share a T v = 0 := ite_eq_right fun h => hT2 h.1
        unfold Tell.portion
        simp only [hs0,zero_mul,integral_zero,mul_zero,add_zero,zero_add]
        linarith [hz0 T,hu0 T]
      have hr' := hrec T hT hT2
      refine (hr'.split g (max B 1) hgb hgs (thin_le fun v => (hf.bound v).1)).trans (add_le_add ?_ le_rfl)
      have hMi : Boxed (fun v : Gas n => |M T (readout T v)|) (|d|+|B|) := by
        refine ⟨(hr'.Mm.comp (Peel.readout_meas T)).abs,fun v => ⟨abs_nonneg _,?_⟩⟩
        obtain ⟨q1,q2⟩ := hr'.Mb (readout T v)
        exact abs_le.mpr ⟨by linarith [neg_abs_le d,abs_nonneg B],by linarith [le_abs_self B,abs_nonneg d]⟩
      have hM1 := hr'.mean (fun _ => 1) measurable_const ⟨1,by simp⟩
      simp only [one_mul] at hM1
      have hMm : Measurable (fun v : Gas n => M T (readout T v)) := hr'.Mm.comp (Peel.readout_meas T)
      have k2 : Integrable (fun v => share a T v*M T (readout T v)) (πN n) := share_int ha.le T
        (hMi.integrable.mono' hMm.aestronglyMeasurable (ae_of_all _ fun v => (Real.norm_eq_abs _).le))
      have k1 : Integrable (fun v => share a T v*eta (M T (readout T v))) (πN n) := by
        refine share_int ha.le T ?_
        have hc : Continuous eta := by unfold eta; exact (continuous_mul_log.sub continuous_id).add continuous_const
        obtain ⟨Q,hQ⟩ := (isCompact_Icc (a:=d) (b:=B)).exists_bound_of_continuousOn hc.continuousOn
        exact (integrable_const Q).mono' (eta_meas.comp hMm).aestronglyMeasurable
          (ae_of_all _ fun v => hQ _ (hr'.Mb _))
      have e2 : (∫ v, share a T v*(eta (M T (readout T v))+2*M T (readout T v)+2) ∂πN n) =
          (∫ v, share a T v*eta (M T (readout T v)) ∂πN n) + 2*zT T + 2*uT T := by
        have e3 : (fun v => share a T v*(eta (M T (readout T v))+2*M T (readout T v)+2)) = fun v =>
            (share a T v*eta (M T (readout T v)) + 2*(share a T v*M T (readout T v))) + 2*share a T v := by
          funext v; ring
        have k3 : Integrable (fun v => share a T v*eta (M T (readout T v)) + 2*(share a T v*M T (readout T v)))
            (πN n) := k1.add (k2.const_mul 2)
        rw [e3,integral_add k3 ((ku T).const_mul 2),integral_add k1 (k2.const_mul 2),integral_const_mul,
          integral_const_mul,← hM1]
      exact e2.le
    refine (Finset.sum_le_sum fun T _ => hone T).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.mul_sum]
    have hGe (T) : Integrable (fun v => (if eligible T then share a T v else 0)*G v) (πN n) := by
      by_cases hT : eligible T
      · simp only [hT,ite_true]; exact hGT T
      · simp only [hT,ite_false,zero_mul]; exact integrable_zero _ _ _
    have hexpi : Integrable (fun v => exp (-a*tripleSq v)*G v) (πN n) := by
      refine Peel.weight_int hGi (by unfold tripleSq; fun_prop) (B:=1) (ae_of_all _ fun v => ?_)
      rw [abs_of_pos (exp_pos _)]
      refine exp_le_one_iff.mpr ?_
      have : 0 ≤ tripleSq v := by rw [Tell.tripleSq_eq]; positivity
      nlinarith
    have h5 : (∑ T, ∫ v, (if eligible T then share a T v else 0)*G v ∂πN n) ≤
        ∫ v, exp (-a*tripleSq v)*G v ∂πN n := by
      rw [← integral_finsetSum _ fun T _ => hGe T]
      refine integral_mono (integrable_finsetSum _ fun T _ => hGe T) hexpi fun v => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Tell.eligible_share hn2 ha.le v) (hG0 v)
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C₁*Count n by positivity)
    linarith
  -- the triples
  let U := crowd n r m \ crowd n r (m+3)
  let e := fun w => U.indicator (fun w => eta (f w)) w
  have hUm : MeasurableSet U := (hcm m).diff (hcm (m+3))
  have hei : Integrable e (πN n) := hηf.indicator hUm
  have hem : Measurable e := (eta_meas.comp hf.meas).indicator hUm
  obtain ⟨avi,ave⟩ := Peel.average_int ht hn2 hem hei
  have hbd : Bdd (πN n) f := ⟨B,ae_of_all _ fun v => (hf.bound v).2⟩
  have hmi := mean_int (γ:=γ) hd hbd hγ.le
  have hgap := Peel.gap_eq ht hn2 hf
  have s5 : (∫ v, exp (-a*tripleSq v)*G v ∂πN n) ≤ 16/(a*r^γ)*D + 1/a*∫ v, e v ∂πN n := by
    have hmi' : Integrable (fun v => meanWeight γ v*Peel.gap f v) (πN n) :=
      hmi.congr (hgap.mono fun v hv => by dsimp only; rw [hv])
    have hRi : Integrable (fun v => 16/(a*r^γ)*(meanWeight γ v*Peel.gap f v) + 1/a*Peel.average e v) (πN n) :=
      (hmi'.const_mul _).add (avi.const_mul _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (exp_pos _).le (hG0 v)) hRi
      (ae_of_all _ fun v => triple_cost hγ hg hr hr1 hm2 ha ha1 hn2 hf v)).trans ?_
    rw [integral_add (hmi'.const_mul _) (avi.const_mul _),integral_const_mul,integral_const_mul,ave]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    refine le_trans (le_of_eq (integral_congr_ae (hgap.mono fun v hv => ?_))) hD
    dsimp only; rw [hv]
  have s6 : C₁*Count n*(1/a*∫ v, e v ∂πN n) ≤ 32*C₁/a*X := by
    have := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ C₁/a by positivity)
    calc _ = C₁/a*(Count n*∫ v, e v ∂πN n) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have s7 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ C₁*Count n by positivity)
  have e7 : C₁*Count n*(16/(a*r^γ)*D + 1/a*∫ v, e v ∂πN n) =
      16*C₁/(a*r^γ)*(Count n*D) + C₁*Count n*(1/a*∫ v, e v ∂πN n) := by ring
  rw [e7] at s7
  have e8 : (1+64*C₁/a)*X = X + 2*(32*C₁/a*X) := by ring
  have e9 : 32*C₁/(a*r^γ)*(Count n*D) = 2*(16*C₁/(a*r^γ)*(Count n*D)) := by ring
  change _ ≤ (1+64*C₁/a)*X + _ + 2*Y + 8 + _
  rw [e8,e9]
  linarith

end KacRelaxation.Crowd
