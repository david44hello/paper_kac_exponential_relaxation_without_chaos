-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellAverage
public import KacRelaxation.Proofs.FastFatou

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tell

open Fast
variable {n : ℕ} {a l σ D d B K : ℝ} {f : Gas n → ℝ} {S T : Finset (Idx n)}

open Classical in
/-- Probability of the told set T when the random set S is small. -/
def smallTold (a l σ : ℝ) (T : Finset (Idx n)) (x : Gas n) : ℝ :=
  ∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then coin σ S * choose a l σ S T x else 0

lemma smallTold_range (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hal : a*l ≤ σ) (T : Finset (Idx n))
    (x : Gas n) : 0 ≤ smallTold a l σ T x ∧ smallTold a l σ T x ≤ told a T x := by
  classical
  have h0 (S : Finset (Idx n)) : 0 ≤ coin σ S * choose a l σ S T x :=
    mul_nonneg (coin_nonneg hσ.le hσ1 S) (choose_nonneg ha hσ hal S T x)
  unfold smallTold
  constructor
  · exact Finset.sum_nonneg fun S _ => by split; exacts [h0 S,le_rfl]
  · rw [← coin_choose (a:=a) (l:=l) hσ T x]
    exact Finset.sum_le_sum fun S _ => by split; exacts [le_rfl,h0 S]

lemma smallTold_meas (a l σ : ℝ) (T : Finset (Idx n)) : Measurable (smallTold a l σ T) := by
  classical
  unfold smallTold
  refine Finset.measurable_fun_sum _ fun S _ => ?_
  by_cases h : S.card ≤ (n+2)/4
  · simp only [h,ite_true]; exact measurable_const.mul (choose_meas a l σ S T)
  · simp only [h,ite_false]; exact measurable_const

lemma factor_continuous {v : Gas n} (h : ∀ i, ‖v i‖^2 ≠ l) (i : Idx n) :
    ContinuousAt (fun x => factor a l σ S T x i) v := by
  classical
  have hc : Continuous (fun x : Gas n => ‖x i‖^2) := by fun_prop
  have hp : Continuous (fun x : Gas n => chance a (x i)) := by unfold chance; fun_prop
  rcases lt_or_gt_of_ne (h i) with h1 | h1
  · have hg : ContinuousAt (fun x : Gas n => if i ∈ S then
        (if i ∈ T then chance a (x i)/σ else 1 - chance a (x i)/σ) else (if i ∈ T then (0:ℝ) else 1)) v := by
      split_ifs
      · exact (hp.div_const σ).continuousAt
      · exact (continuous_const.sub (hp.div_const σ)).continuousAt
      · exact continuousAt_const
      · exact continuousAt_const
    refine hg.congr ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with x hx
    unfold factor
    exact (ite_eq_right (not_lt.mpr hx.le)).symm
  · have hg : ContinuousAt (fun x : Gas n => if i ∈ T then chance a (x i) else 1 - chance a (x i)) v := by
      split_ifs
      · exact hp.continuousAt
      · exact (continuous_const.sub hp).continuousAt
    refine hg.congr ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h1)] with x hx
    unfold factor
    exact (ite_eq_left hx).symm

lemma smallTold_continuous {v : Gas n} (h : ∀ i, ‖v i‖^2 ≠ l) (T : Finset (Idx n)) :
    ContinuousAt (smallTold a l σ T) v := by
  classical
  unfold smallTold
  refine tendsto_finsetSum _ fun S _ => ?_
  by_cases hS : S.card ≤ (n+2)/4
  · simp only [hS,ite_true]
    exact continuousAt_const.mul (tendsto_finsetProd _ fun i _ => factor_continuous h i)
  · simp only [hS,ite_false]; exact continuousAt_const

/-- Keep only the told velocities. -/
def keep (T : Finset (Idx n)) (x : Gas n) : Gas n := fun i => if i ∈ T then x i else 0

lemma keep_continuous (T : Finset (Idx n)) : Continuous (keep T) := by
  refine continuous_pi fun i => ?_
  unfold keep
  by_cases h : i ∈ T
  · simp only [h,ite_true]; fun_prop
  · simp only [h,ite_false]; exact continuous_const

lemma keep_local (T : Finset (Idx n)) (ψ : Gas n → ℝ) : Local T (fun x => ψ (keep T x)) := fun x y h => by
  have : keep T x = keep T y := by
    funext i; unfold keep
    by_cases hi : i ∈ T
    · simp only [hi,ite_true]; exact h i hi
    · simp only [hi,ite_false]
  dsimp only; rw [this]

lemma local_keep {θ : Gas n → ℝ} (h : Local T θ) (x : Gas n) : θ (keep T x) = θ x :=
  h _ _ fun i hi => by unfold keep; rw [ite_eq_left hi]

/-- Tests of the told velocities are close to continuous tests. -/
lemma approximate {θ : Gas n → ℝ} (hm : Measurable θ) (hθ : Local T θ) {M : ℝ} (hM : ∀ x, |θ x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) : ∃ ψ : Gas n → ℝ, Continuous ψ ∧ Local T ψ ∧ (∀ x, |ψ x| ≤ M) ∧
      (∫ x, |θ x - ψ x| ∂πN n) ≤ ε ∧ (∫ x, |θ x - ψ x| ∂free n) ≤ ε := by
  let _ := gas_probability n
  let μ := (πN n + free n).map (keep T)
  have hk := (keep_continuous (n:=n) T).measurable
  obtain ⟨g,hg,_⟩ := (bounded_int (μ:=μ) hm hM).exists_boundedContinuous_integral_sub_le hε
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let h := fun x => max (-M) (min M (g x))
  have hc : Continuous h := continuous_const.max (continuous_const.min g.continuous)
  have hb (x : Gas n) : |h x| ≤ M := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let ψ := fun x => h (keep T x)
  have hψ : Continuous ψ := hc.comp (keep_continuous T)
  have hd (x : Gas n) : |θ x - h x| ≤ |θ x - g x| := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hM x)
    have e : θ x = max (-M) (min M (θ x)) := by rw [min_eq_right h2,max_eq_right h1]
    have a1 := abs_max_sub_max_le_abs (min M (θ x)) (min M (g x)) (-M)
    have a2 := abs_min_sub_min_le_max M (θ x) M (g x)
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at a2
    calc _ = |max (min M (θ x)) (-M) - max (min M (g x)) (-M)| := by
          rw [max_comm _ (-M),max_comm _ (-M),← e]
      _ ≤ _ := a1.trans a2
  have hdi (m : Measure (Gas n)) [IsFiniteMeasure m] : Integrable (fun x => |θ x - h x|) m :=
    ((bounded_int hm hM).sub (bounded_int hc.measurable hb)).abs
  have hgi (m : Measure (Gas n)) [IsFiniteMeasure m] : Integrable (fun x => |θ x - g x|) m :=
    ((bounded_int hm hM).sub (bounded_int (M:=‖g‖) g.continuous.measurable fun x => by
      rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x)).abs
  have hψi (m : Measure (Gas n)) [IsFiniteMeasure m] : Integrable (fun x => |θ x - ψ x|) m :=
    ((bounded_int hm hM).sub (bounded_int hψ.measurable fun x => hb _)).abs
  have htot : (∫ x, |θ x - ψ x| ∂πN n) + ∫ x, |θ x - ψ x| ∂free n ≤ ε := by
    rw [← integral_add_measure (hψi _) (hψi _)]
    have e1 : (∫ x, |θ x - ψ x| ∂(πN n + free n)) = ∫ x, |θ x - h x| ∂μ := by
      have hmm : Measurable (fun x => |θ x - h x|) := (hm.sub hc.measurable).abs
      rw [integral_map hk.aemeasurable hmm.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x => by
        change |θ x - h (keep T x)| = |θ (keep T x) - h (keep T x)|
        rw [local_keep hθ])
    rw [e1]
    refine le_trans (integral_mono (hdi _) (hgi _) hd) ?_
    simpa only [Real.norm_eq_abs] using hg
  have n1 : 0 ≤ ∫ x, |θ x - ψ x| ∂πN n := integral_nonneg fun _ => abs_nonneg _
  have n2 : 0 ≤ ∫ x, |θ x - ψ x| ∂free n := integral_nonneg fun _ => abs_nonneg _
  exact ⟨ψ,hψ,keep_local T h,fun x => hb _,by linarith,by linarith⟩

/-- The dual inequality for the told data at a fixed shell. -/
lemma shell_told (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hal : a*l ≤ σ) (hl : 0 < l)
    {G : Gas n → ℝ≥0∞} {B' : ℝ≥0∞} (hG : Measurable G) (hB : B' ≠ ∞) (hB1 : 1 ≤ B')
    (hGB : ∀ x, G x ≤ B') (hD : 0 ≤ D) (hbud : Budget l G D)
    {θ : Finset (Idx n) → Gas n → ℝ} (hθm : ∀ T, Measurable (θ T)) (hθ : ∀ T, Local T (θ T))
    {M : ℝ} (hM : ∀ T x, |θ T x| ≤ M) :
    (∑ T, ∫ x, smallTold a l σ T x * θ T x * (G x).toReal ∂free n) -
      (∑ T, ∫ x, smallTold a l σ T x * (exp (θ T x) - 1) ∂free n) ≤ (info l G).toReal + 8*σ*D := by
  classical
  have hGi := (hG.ennreal_toReal)
  have hGf (x) : (G x).toReal ≤ B'.toReal := ENNReal.toReal_mono hB (hGB x)
  have hc0 (S T : Finset (Idx n)) (x : Gas n) := choose_nonneg ha hσ hal S T x
  have hc1 (S T : Finset (Idx n)) (x : Gas n) : choose a l σ S T x ≤ 1 := by
    rw [← choose_sum a l σ S x]
    exact Finset.single_le_sum (f:=fun T => choose a l σ S T x) (fun T _ => hc0 S T x) (Finset.mem_univ T)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ 0)
  have i1 (S T : Finset (Idx n)) : Integrable (fun x => choose a l σ S T x * θ T x * (G x).toReal) (free n) := by
    refine bounded_int (M:=1*M*B'.toReal) (((choose_meas a l σ S T).mul (hθm T)).mul hGi) fun x => ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hc0 S T x),abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul (mul_le_mul (hc1 S T x) (hM T x) (abs_nonneg _) zero_le_one) (hGf x)
      ENNReal.toReal_nonneg (by positivity)
  have i2 (S T : Finset (Idx n)) : Integrable (fun x => choose a l σ S T x * (exp (θ T x) - 1)) (free n) := by
    refine bounded_int (M:=1*(exp M+1)) ((choose_meas a l σ S T).mul
      ((measurable_exp.comp (hθm T)).sub_const 1)) fun x => ?_
    rw [abs_mul,abs_of_nonneg (hc0 S T x)]
    have h1 : |exp (θ T x) - 1| ≤ exp M+1 := by
      have := exp_le_exp.mpr ((le_abs_self _).trans (hM T x))
      exact abs_le.mpr ⟨by linarith [exp_pos (θ T x),exp_pos M],by linarith⟩
    exact mul_le_mul (hc1 S T x) h1 (abs_nonneg _) zero_le_one
  have expand (g : Finset (Idx n) → Gas n → ℝ) (hg : ∀ S T, Integrable
      (fun x => choose a l σ S T x * g T x) (free n)) :
      (∑ T, ∫ x, smallTold a l σ T x * g T x ∂free n) =
        ∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then
          coin σ S * ∑ T, ∫ x, choose a l σ S T x * g T x ∂free n else 0 := by
    have h1 (T : Finset (Idx n)) : (∫ x, smallTold a l σ T x * g T x ∂free n) =
        ∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then
          coin σ S * ∫ x, choose a l σ S T x * g T x ∂free n else 0 := by
      unfold smallTold
      simp only [Finset.sum_mul]
      rw [integral_finsetSum _ fun S _ => ?_]
      · refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.card ≤ (n+2)/4
        · simp only [hS,ite_true,mul_assoc]; rw [integral_const_mul]
        · simp only [hS,ite_false,zero_mul,integral_zero]
      · by_cases hS : S.card ≤ (n+2)/4
        · simp only [hS,ite_true,mul_assoc]; exact (hg S T).const_mul _
        · simp only [hS,ite_false,zero_mul]; exact integrable_zero _ _ _
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card ≤ (n+2)/4
    · simp only [hS,ite_true]; rw [Finset.mul_sum]
    · simp only [hS,ite_false,Finset.sum_const_zero]
  have e1 : (∑ T, ∫ x, smallTold a l σ T x * θ T x * (G x).toReal ∂free n) =
      ∑ T, ∫ x, smallTold a l σ T x * (θ T x * (G x).toReal) ∂free n := by simp only [mul_assoc]
  rw [e1,expand (fun T x => θ T x * (G x).toReal) (fun S T => by simpa only [mul_assoc] using i1 S T),
    expand (fun T x => exp (θ T x) - 1) i2,← Finset.sum_sub_distrib]
  have hrand := random_information hl hG hB hB1 hGB hD hbud hσ.le hσ1
  have hfinS (S : Finset (Idx n)) (hS : S.card ≤ (n+2)/4) :
      (∫⁻ x, rel (hide l S G x) 1 ∂free n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbud.total S (by omega))
  have hinf : info l G ≠ ∞ := (info_real hl hG hB hGB).1
  have h8 : 0 ≤ 8*σ*D := by positivity
  calc _ ≤ ∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then
        coin σ S * (∫⁻ x, rel (hide l S G x) 1 ∂free n).toReal else 0 := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S.card ≤ (n+2)/4
        · simp only [hS,ite_true]
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (coin_nonneg hσ.le hσ1 S)
          have := couple_test ha hσ hal hl hG hB hGB S hθm hθ hM (hfinS S hS)
          simpa only [mul_assoc] using this
        · simp only [hS,ite_false,sub_zero]; exact le_rfl
    _ = (∑ S : Finset (Idx n), if S.card ≤ (n+2)/4 then
          ENNReal.ofReal (coin σ S) * ∫⁻ x, rel (hide l S G x) 1 ∂free n else 0).toReal := by
        rw [ENNReal.toReal_sum fun S _ => by
          by_cases hS : S.card ≤ (n+2)/4
          · simp only [hS,ite_true]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinS S hS)
          · simp only [hS,ite_false]; exact ENNReal.zero_ne_top]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.card ≤ (n+2)/4
        · simp only [hS,ite_true]
          rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (coin_nonneg hσ.le hσ1 S)]
        · simp only [hS,ite_false,ENNReal.toReal_zero]
    _ ≤ (info l G + ENNReal.ofReal (8*σ*D)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinf,ENNReal.ofReal_ne_top⟩) hrand
    _ = _ := by rw [ENNReal.toReal_add hinf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h8]

/-- The dual inequality for the told data on the sphere. -/
theorem sphere_told (hdir : Direction) (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hal : a*l ≤ σ)
    (hl : 0 < l) {F : Gas n → ℝ} (hF : Density (πN n) F) (hd : 0 < d) (hf : Measurable f)
    (h1 : ∀ v, d ≤ f v) (h2 : ∀ v, f v ≤ B) (he : f =ᵐ[πN n] F)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ k, free n (shell n (δ k)) ≠ 0) (hs : ∀ᵐ v ∂πN n, ∀ i, ‖v i‖^2 ≠ l) (hD : 0 ≤ D)
    (hbud : ∀ k, Budget l (Fast.lift (n:=n) (δ k) f) D) (hK : ∃ᶠ k in atTop, level l (δ k) f ≤ K)
    {θ : Finset (Idx n) → Gas n → ℝ} (hθm : ∀ T, Measurable (θ T)) (hθ : ∀ T, Local T (θ T))
    {M : ℝ} (hM : ∀ T x, |θ T x| ≤ M) :
    (∑ T, ∫ v, smallTold a l σ T v * θ T v * F v ∂πN n) ≤
      K + 8*σ*D + ∑ T, ∫ x, smallTold a l σ T x * (exp (θ T x) - 1) ∂free n := by
  let _ := gas_probability n
  have hw (T : Finset (Idx n)) (x : Gas n) := smallTold_range (l:=l) ha hσ hσ1 hal T x
  have hw1 (T : Finset (Idx n)) (x : Gas n) : smallTold a l σ T x ≤ 1 := (hw T x).2.trans (told_le_one ha T x)
  have hwm (T : Finset (Idx n)) := smallTold_meas a l σ T
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ 0)
  have hB0 : 0 < B := hd.trans_le ((h1 0).trans (h2 0))
  -- continuous tests
  have cont {ψ : Finset (Idx n) → Gas n → ℝ} (hψc : ∀ T, Continuous (ψ T)) (hψ : ∀ T, Local T (ψ T))
      (hψM : ∀ T x, |ψ T x| ≤ M) : (∑ T, ∫ v, smallTold a l σ T v * ψ T v * F v ∂πN n) ≤
        K + 8*σ*D + ∑ T, ∫ x, smallTold a l σ T x * (exp (ψ T x) - 1) ∂free n := by
    have hlim : Tendsto (fun k => ∑ T, ∫ x, smallTold a l σ T x * ψ T x * (Fast.lift (δ k) f x).toReal ∂free n)
        atTop (𝓝 (∑ T, ∫ v, smallTold a l σ T v * ψ T v * F v ∂πN n)) := by
      refine tendsto_finsetSum _ fun T _ => ?_
      refine shell_limit hdir hF hd hf h1 h2 he hδ hδ0 hpos (M:=M)
        ((hwm T).mul (hψc T).measurable) (fun x => ?_) (hs.mono fun v hv =>
          (smallTold_continuous hv T).mul (hψc T).continuousAt)
      rw [abs_mul,abs_of_nonneg (hw T x).1]
      calc _ ≤ 1*M := mul_le_mul (hw1 T x) (hψM T x) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    refine le_of_tendsto_of_frequently hlim (hK.mono fun k hk => ?_)
    obtain ⟨hBf,hGB⟩ := lift_finite (n:=n) (hpos k) h2
    let B' := max 1 (ENNReal.ofReal B * (free n (shell n (δ k)))⁻¹)
    have := shell_told ha hσ hσ1 hal hl (lift_meas (δ k) hf) (B':=B')
      (max_lt ENNReal.one_lt_top hBf.lt_top).ne (le_max_left _ _)
      (fun x => (hGB x).trans (le_max_right _ _)) hD (hbud k) (fun T => (hψc T).measurable) hψ hψM
    change _ ≤ level l (δ k) f + 8*σ*D at this
    linarith
  -- approximation of measurable tests
  let N := ((Finset.univ : Finset (Finset (Idx n))).card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let Q := N*(B+exp M)+1
  have hQ : 0 < Q := by have := exp_pos M; positivity
  choose ψ p1 p2 p3 p4 p5 using fun T => approximate (hθm T) (hθ T) (hM T) (div_pos hε hQ)
  have hmain := cont p1 p2 p3
  have b1 {m : Measure (Gas n)} [IsFiniteMeasure m] {g : Gas n → ℝ} (hg : Measurable g) {R : ℝ}
      (hR : ∀ x, |g x| ≤ R) (T : Finset (Idx n)) : Integrable (fun x => smallTold a l σ T x * g x) m := by
    refine bounded_int (M:=1*R) ((hwm T).mul hg) fun x => ?_
    rw [abs_mul,abs_of_nonneg (hw T x).1]
    exact mul_le_mul (hw1 T x) (hR x) (abs_nonneg _) zero_le_one
  have c1 (T : Finset (Idx n)) : (∫ v, smallTold a l σ T v * θ T v * F v ∂πN n) ≤
      (∫ v, smallTold a l σ T v * ψ T v * F v ∂πN n) + B*(ε/Q) := by
    have e (g : Gas n → ℝ) : (∫ v, smallTold a l σ T v * g v * F v ∂πN n) =
        ∫ v, smallTold a l σ T v * (g v * f v) ∂πN n :=
      integral_congr_ae (he.mono fun v hv => by dsimp only; rw [hv]; ring)
    have hfa (x : Gas n) : |f x| ≤ B := by rw [abs_of_nonneg (hd.le.trans (h1 x))]; exact h2 x
    have j1 : Integrable (fun v => smallTold a l σ T v * (θ T v * f v)) (πN n) := b1 ((hθm T).mul hf) (R:=M*B) (fun x => by
      rw [Pi.mul_apply,abs_mul]; exact mul_le_mul (hM T x) (hfa x) (abs_nonneg _) hM0) T
    have j2 : Integrable (fun v => smallTold a l σ T v * (ψ T v * f v)) (πN n) := b1 ((p1 T).measurable.mul hf) (R:=M*B) (fun x => by
      rw [Pi.mul_apply,abs_mul]; exact mul_le_mul (p3 T x) (hfa x) (abs_nonneg _) hM0) T
    have j3 : Integrable (fun v => |θ T v - ψ T v|) (πN n) :=
      ((bounded_int (hθm T) (hM T)).sub (bounded_int (p1 T).measurable (p3 T))).abs
    rw [e,e]
    have := mul_le_mul_of_nonneg_left (p4 T) hB0.le
    refine le_trans ?_ (add_le_add le_rfl this)
    rw [← integral_const_mul,← integral_add j2 (j3.const_mul B)]
    refine integral_mono j1 (j2.add (j3.const_mul B)) fun v => ?_
    change smallTold a l σ T v * (θ T v * f v) ≤ smallTold a l σ T v * (ψ T v * f v) + B*|θ T v - ψ T v|
    have a1 : smallTold a l σ T v * ((θ T v - ψ T v)*f v) ≤ 1*(|θ T v - ψ T v| * B) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hw T v).1]
      exact mul_le_mul (hw1 T v) (mul_le_mul_of_nonneg_left (hfa v) (abs_nonneg _))
        (by positivity) zero_le_one
    linarith
  have c2 (T : Finset (Idx n)) : (∫ x, smallTold a l σ T x * (exp (ψ T x) - 1) ∂free n) ≤
      (∫ x, smallTold a l σ T x * (exp (θ T x) - 1) ∂free n) + exp M*(ε/Q) := by
    have be (y : ℝ) (hy : |y| ≤ M) : |exp y - 1| ≤ exp M+1 := by
      have := exp_le_exp.mpr ((le_abs_self _).trans hy)
      exact abs_le.mpr ⟨by linarith [exp_pos y,exp_pos M],by linarith⟩
    have j1 : Integrable (fun x => smallTold a l σ T x * (exp (ψ T x) - 1)) (free n) :=
      b1 ((measurable_exp.comp (p1 T).measurable).sub_const 1)
      (fun x => be _ (p3 T x)) T
    have j2 : Integrable (fun x => smallTold a l σ T x * (exp (θ T x) - 1)) (free n) :=
      b1 ((measurable_exp.comp (hθm T)).sub_const 1) (fun x => be _ (hM T x)) T
    have j3 : Integrable (fun v => |θ T v - ψ T v|) (free n) :=
      ((bounded_int (hθm T) (hM T)).sub (bounded_int (p1 T).measurable (p3 T))).abs
    have := mul_le_mul_of_nonneg_left (p5 T) (exp_pos M).le
    refine le_trans ?_ (add_le_add le_rfl this)
    rw [← integral_const_mul,← integral_add j2 (j3.const_mul (exp M))]
    refine integral_mono j1 (j2.add (j3.const_mul (exp M))) fun x => ?_
    change smallTold a l σ T x * (exp (ψ T x) - 1) ≤
      smallTold a l σ T x * (exp (θ T x) - 1) + exp M*|θ T x - ψ T x|
    have a1 : exp (ψ T x) - exp (θ T x) ≤ exp M*|θ T x - ψ T x| := by
      have h3 : exp (ψ T x) - exp (θ T x) ≤ exp (ψ T x)*(ψ T x - θ T x) := by
        have := mul_le_mul_of_nonneg_left (add_one_le_exp (θ T x - ψ T x)) (exp_pos (ψ T x)).le
        rw [← exp_add,show ψ T x + (θ T x - ψ T x) = θ T x by ring] at this
        linarith
      have h4 : exp (ψ T x) ≤ exp M := exp_le_exp.mpr ((le_abs_self _).trans (p3 T x))
      have h5 : ψ T x - θ T x ≤ |θ T x - ψ T x| := by rw [abs_sub_comm]; exact le_abs_self _
      have h6 := mul_le_mul_of_nonneg_left h5 (exp_pos (ψ T x)).le
      have h7 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (θ T x - ψ T x))
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (hw T x).1
    have a3 : smallTold a l σ T x * (exp M*|θ T x - ψ T x|) ≤ exp M*|θ T x - ψ T x| :=
      mul_le_of_le_one_left (by positivity) (hw1 T x)
    linarith
  have s1 := Finset.sum_le_sum fun T (_ : T ∈ Finset.univ) => c1 T
  have s2 := Finset.sum_le_sum fun T (_ : T ∈ Finset.univ) => c2 T
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at s1 s2
  have hsmall : N*(B*(ε/Q)) + N*(exp M*(ε/Q)) ≤ ε := by
    have e : N*(B*(ε/Q)) + N*(exp M*(ε/Q)) = (N*(B+exp M))*(ε/Q) := by ring
    rw [e,mul_div_assoc',div_le_iff₀ hQ]
    unfold Q
    nlinarith
  change _ ≤ _ + N*(B*(ε/Q)) at s1
  change _ ≤ _ + N*(exp M*(ε/Q)) at s2
  linarith

end KacRelaxation.Tell
