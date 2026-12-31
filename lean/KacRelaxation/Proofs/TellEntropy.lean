-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellSmall

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tell

open Fast
open Peel (Data readout eligible readout_meas)
open Sphere (Boxed)
open Tightening (eta)
variable {n : ℕ} {a l σ d B D K C₁ C₂ C₃ : ℝ} {f : Gas n → ℝ} {T : Finset (Idx n)}

lemma eta_shift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y+1) : eta x ≤ eta y+2*y+2 := by
  have h0 := eta_nonneg hy
  rcases le_total x 1 with h1 | h1
  · have : x*log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx h1)
    unfold eta at h0 ⊢; linarith
  · have h2 : log x ≤ log (y+1) := log_le_log (by linarith) h
    have h3 : 0 ≤ log x := log_nonneg h1
    have h4 : x*log x ≤ (y+1)*log (y+1) := mul_le_mul h h2 h3 (by linarith)
    have h5 : (y+1)*log (y+1) ≤ y*log y + y + 1 := by
      rcases hy.eq_or_lt with h6 | h6
      · rw [← h6]; simp
      · have h7 : log ((y+1)/y) ≤ (y+1)/y-1 := log_le_sub_one_of_pos (by positivity)
        rw [log_div (by linarith) h6.ne'] at h7
        have h8 : (y+1)/y-1 = 1/y := by field_simp; ring
        rw [h8] at h7
        have h9 := mul_le_mul_of_nonneg_left h7 hy
        have h10 : y*(1/y) = 1 := by field_simp
        have h11 : log (y+1) ≤ y := by linarith [log_le_sub_one_of_pos (show 0 < y+1 by linarith)]
        linarith
    unfold eta; linarith

/-- What is needed for one told set: the conditional mean M and the ratio R of the two laws. -/
structure Record (a C₁ C₂ d B : ℝ) (f : Gas n → ℝ) (T : Finset (Idx n)) (M R : Data T → ℝ) : Prop where
  Mm : Measurable M
  Rm : Measurable R
  Mb : ∀ y, d ≤ M y ∧ M y ≤ B
  Rp : ∀ y, 0 < R y
  split : ∀ (g : Gas n → ℝ) (B' : ℝ), Boxed g B' → Peel.invariant g → (∀ v, g v ≤ f v+1) →
    portion a g T ≤ (∫ v, share a T v*(eta (M (readout T v))+2*M (readout T v)+2) ∂πN n) +
      C₁*Count n*∫ v, share a T v*(Peel.weight 2 v*Peel.gap g v) ∂πN n
  mean : ∀ φ : Data T → ℝ, Measurable φ → (∃ Q, ∀ y, |φ y| ≤ Q) →
    (∫ v, share a T v*(φ (readout T v)*f v) ∂πN n) = ∫ v, share a T v*(φ (readout T v)*M (readout T v)) ∂πN n
  ratio : ∀ φ : Data T → ℝ, Measurable φ → (∃ Q, ∀ y, |φ y| ≤ Q) →
    (∫ v, share a T v*φ (readout T v) ∂πN n) = ∫ x, share a T x*(R (readout T x)*φ (readout T x)) ∂free n
  upper : ∃ Q, ∀ y, Peel.observed y ≤ Count n → R y ≤ Q
  lower : ∀ y, Peel.observed y ≤ Count n →
    exp (-C₂*(1 + (surplus a y^2 + ‖∑ i, y i‖^2)/Count n)) ≤ R y

lemma ratio_upper {k : ℕ} {r : Peel.Frame T k} (ha : 0 ≤ a) (hT : 16*T.card ≤ n+2) {y : Data T}
    (hy : Peel.observed y ≤ Count n) : exp (logRatio a k y) ≤
      exp (Peel.base (Count n) (Count k) (3*T.card) + 3*Count k/2*log (1+2*a) + 3*T.card/2*log (2*π) +
        Count n/2) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hused : Peel.used k y < 3*Count n := by have := Peel.used_upper r hT y; linarith
  have h1 := Peel.ref_upper r y
  unfold Peel.reference at h1
  rw [ite_eq_left hused,exp_le_exp] at h1
  refine exp_le_exp.mpr ?_
  unfold logRatio
  have h2 : 0 ≤ a*(3*Count n - Peel.observed y) := mul_nonneg ha (by linarith)
  linarith

theorem make_record (ht : Peel.TripleLaw) {C : ℝ} (hC : 1 ≤ C) (hw : Peel.Homogeneous C)
    (hpro : Peel.ProjectionLaw) (hN : NormalDensity) (hG : NormalTilt) (hn : 2 ≤ n)
    (hlow : ∀ (n k : ℕ) (T : Finset (Idx n)) (_ : Peel.Frame T k) (a : ℝ), 0 ≤ a → a ≤ 1 → 2 ≤ k →
      16*T.card ≤ n+2 → ∀ x : Data T, Peel.observed x ≤ Count n →
      -C₂*(1 + (surplus a x^2 + ‖∑ i, x i‖^2)/Count n) ≤ logRatio a k x)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hf : Boxed f B) (hd : ∀ v, d ≤ f v) (hs : Peel.invariant f)
    (hT : eligible T) (hT2 : 16*T.card ≤ n+2) : ∃ M R, Record a (4*C) C₂ d B f T M R := by
  let _ := gas_probability n
  obtain ⟨k,hk,⟨r⟩⟩ := Peel.make_frame hn hT hT2
  let _ := gas_probability k
  obtain ⟨ν,hp⟩ := hpro hk r
  have hMm := r.avg_meas hf.meas
  have hbox (x : Data T) : Boxed (fun y => f (Peel.fill r x y)) B := hf.precomp (r.fill_meas x)
  have hsd := shareData_meas a T
  have hshell : ∀ᵐ v ∂πN n, shareData a T (readout T v) = share a T v :=
    (gas_shell n).mono fun v hv => shareData_eq a hT2 hv.1
  refine ⟨Peel.avg r f,fun y => exp (logRatio a k y),{
    Mm := hMm, Rm := measurable_exp.comp (logRatio_meas a k T)
    Mb := fun y => ⟨?_,(hbox y).mean.2⟩
    Rp := fun y => exp_pos _
    split := fun g B' hg hgs hgf => ?_
    mean := fun φ hφ ⟨Q,hQ⟩ => ?_
    ratio := fun φ hφ ⟨Q,hQ⟩ => ratio_law hN hG hp hT2 ha hφ hQ
    upper := ⟨_,fun y hy => ratio_upper (r:=r) ha hT2 hy⟩
    lower := fun y hy => exp_le_exp.mpr (hlow n k T r a ha ha1 hk hT2 y hy) }⟩
  · have := integral_mono (integrable_const (μ:=πN k) d) (hbox y).integrable (fun z => hd _)
    rw [integral_const,probReal_univ,one_smul] at this
    exact this
  · refine (portion_split ht hC hw hn hk hp hT2 ha hg hgs).trans (add_le_add ?_ le_rfl)
    have hgb (x : Data T) : Boxed (fun y => g (Peel.fill r x y)) B' := hg.precomp (r.fill_meas x)
    have b1 : Boxed (fun v => Peel.avg r g (readout T v)) B' :=
      ⟨(r.avg_meas hg.meas).comp (readout_meas T),fun v => (hgb _).mean⟩
    have b2 : Boxed (fun v => Peel.avg r f (readout T v)) B :=
      ⟨hMm.comp (readout_meas T),fun v => (hbox _).mean⟩
    refine integral_mono (share_int ha T (eta_int b1)) (share_int ha T
      (((eta_int b2).add (b2.integrable.const_mul 2)).add (integrable_const 2))) fun v => ?_
    refine mul_le_mul_of_nonneg_left ?_ (share_nonneg ha T v)
    refine eta_shift (hgb _).mean.1 (hbox _).mean.1 ?_
    change (∫ y, g (Peel.fill r (readout T v) y) ∂πN k) ≤ (∫ y, f (Peel.fill r (readout T v) y) ∂πN k) + 1
    refine (integral_mono (hgb _).integrable ((hbox _).integrable.add (integrable_const 1))
      fun y => hgf _).trans_eq ?_
    rw [integral_add' (hbox _).integrable (integrable_const 1)]
    simp
  · let ψ := fun y => shareData a T y*φ y
    have hψ : Measurable ψ := hsd.mul hφ
    have hψQ (y) : |ψ y| ≤ Q := by
      change |shareData a T y*φ y| ≤ Q
      rw [abs_mul,abs_of_nonneg (shareData_bound ha y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (shareData_bound ha y).2).trans (hQ y)
    have h1 := (formula_product hp hψ hψQ hf.meas hf.integrable).2
    have hBa : Boxed (fun v => Peel.avg r f (readout T v)) B :=
      ⟨hMm.comp (readout_meas T),fun v => (hbox _).mean⟩
    have h2 := (formula_product hp hψ hψQ hBa.meas hBa.integrable).2
    have h3 (y : Data T) : Peel.avg r (fun v => Peel.avg r f (readout T v)) y = Peel.avg r f y := by
      change (∫ z, Peel.avg r f (readout T (Peel.fill r y z)) ∂πN k) = _
      simp only [r.read_fill,integral_const,probReal_univ,one_smul]
    simp only [h3] at h2
    have h4 := h1.trans h2.symm
    have e (g : Gas n → ℝ) : (∫ v, share a T v*(φ (readout T v)*g v) ∂πN n) =
        ∫ v, ψ (readout T v)*g v ∂πN n :=
      integral_congr_ae (hshell.mono fun v hv => by
        change share a T v*(φ (readout T v)*g v) = shareData a T (readout T v)*φ (readout T v)*g v
        rw [hv]; ring)
    rw [e,e]
    exact h4

lemma young_power {M R c₀ : ℝ} (hM : 0 < M) (hR : 0 < R) (h0 : 0 < c₀) (h1 : c₀ < 1) :
    M^c₀ ≤ M*R + R^(-(c₀/(1-c₀))) := by
  have h2 : 0 < 1-c₀ := by linarith
  have h := geom_mean_le_arith_mean2_weighted h0.le h2.le (mul_pos hM hR).le
    (rpow_nonneg hR.le (-(c₀/(1-c₀)))) (by ring)
  have e : (M*R)^c₀*(R^(-(c₀/(1-c₀))))^(1-c₀) = M^c₀ := by
    rw [mul_rpow hM.le hR.le,← rpow_mul hR.le,mul_assoc,← rpow_add hR]
    have : c₀ + -(c₀/(1-c₀))*(1-c₀) = 0 := by field_simp; ring
    rw [this,rpow_zero,mul_one]
  rw [e] at h
  have h3 : 0 ≤ M*R := (mul_pos hM hR).le
  have h4 : 0 ≤ R^(-(c₀/(1-c₀))) := rpow_nonneg hR.le _
  nlinarith

lemma eta_low {M : ℝ} (hM : 0 < M) : eta M/2 - 2 ≤ M*log M - M * |log M|/2 := by
  unfold eta
  rcases le_total 0 (log M) with h | h
  · rw [abs_of_nonneg h]
    have : 1 ≤ M := by
      by_contra hn
      exact absurd (log_neg hM (not_le.mp hn)) (not_lt.mpr h)
    linarith
  · rw [abs_of_nonpos h]
    have h1 := one_sub_inv_le_log_of_pos hM
    have h2 := mul_le_mul_of_nonneg_left h1 hM.le
    rw [mul_sub,mul_inv_cancel₀ hM.ne',mul_one] at h2
    linarith

/-- The entropy of the told data is bounded by the information of the fast data. -/
theorem told_entropy (hdir : Direction) (hG : NormalTilt) (hC₂ : 0 < C₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (a l σ d B D K C₁ : ℝ) (f F : Gas n → ℝ), 0 ≤ a → a ≤ 1 → 0 < l → 0 < σ → σ ≤ (1/2)^16 →
      a*l ≤ σ → 0 < d → Boxed f B → (∀ v, d ≤ f v) → Density (πN n) F → f =ᵐ[πN n] F → 0 ≤ D →
      ∀ M R : (T : Finset (Idx n)) → Data T → ℝ,
      (∀ T, eligible T → 16*T.card ≤ n+2 → Record a C₁ C₂ d B f T (M T) (R T)) →
      ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k ∧ δ k ≤ 1) → Tendsto δ atTop (𝓝 0) →
      (∀ k, free n (shell n (δ k)) ≠ 0) → (∀ᵐ v ∂πN n, ∀ i, ‖v i‖^2 ≠ l) →
      (∀ k, Budget l (Fast.lift (n:=n) (δ k) f) D) → (∃ᶠ k in atTop, level l (δ k) f ≤ K) →
      (∑ T, if eligible T then ∫ v, share a T v*eta (M T (readout T v)) ∂πN n else 0) ≤
        C*(K+σ*D+1) + C := by
  classical
  obtain ⟨lam,C₄,hlam,hC₄,hmom⟩ := error_moment hG
  let c₁ := lam/C₂
  have hc₁ : 0 < c₁ := by positivity
  let c₀ := c₁/(1+c₁)
  have hc0 : 0 < c₀ := by positivity
  have hc01 : c₀ < 1 := by unfold c₀; rw [div_lt_one (by positivity)]; linarith
  have hcc : c₀/(1-c₀) = c₁ := by unfold c₀; field_simp; ring
  let E₀ := exp lam*C₄
  have hE₀ : 0 < E₀ := by positivity
  refine ⟨2/c₀*(8+E₀)+4,by positivity,?_⟩
  intro n a l σ d B D K C₁ f F ha ha1 hl hσ hσ1 hal hd hf hdf hF he hD M R hrec δ hδ hδ0 hpos hs hbud hK
  let _ := gas_probability n
  have hσ2 : σ ≤ 1 := hσ1.trans (by norm_num)
  have hB : 0 < B := hd.trans_le ((hdf 0).trans (hf.bound 0).2)
  let act := fun T : Finset (Idx n) => eligible T ∧ 16*T.card ≤ n+2
  let LM := |log d|+|log B|
  have hlogM (T) (hT : act T) (y : Data T) : |log (M T y)| ≤ LM := by
    obtain ⟨h1,h2⟩ := (hrec T hT.1 hT.2).Mb y
    have a1 := log_le_log hd h1
    have a2 := log_le_log (hd.trans_le h1) h2
    exact abs_le.mpr ⟨by linarith [neg_abs_le (log d),abs_nonneg (log B)],
      by linarith [le_abs_self (log B),abs_nonneg (log d)]⟩
  -- the test
  let θ := fun (T : Finset (Idx n)) (x : Gas n) =>
    if eligible T ∧ good T x then c₀*log (M T (readout T x)) else 0
  have hθm (T) : Measurable (θ T) := by
    by_cases hT : act T
    · have hm : Measurable (fun x : Gas n => c₀*log (M T (readout T x))) :=
        ((measurable_log.comp (hrec T hT.1 hT.2).Mm).comp (readout_meas T)).const_mul c₀
      have hset : MeasurableSet {x : Gas n | eligible T ∧ good T x} := by
        have : {x : Gas n | eligible T ∧ good T x} = {x | good T x} := by ext x; simp [hT.1]
        rw [this]; exact good_meas T
      exact Measurable.ite hset hm measurable_const
    · have : θ T = fun _ => 0 := by
        funext x; exact ite_eq_right fun h => hT ⟨h.1,h.2.1⟩
      rw [this]; exact measurable_const
  have hθl (T) : Local T (θ T) := fun x y h => by
    have h1 : readout T x = readout T y := funext fun i => h i.val i.property
    have h2 : good T x ↔ good T y := by
      unfold good; rw [← Peel.observed_readout x T,← Peel.observed_readout y T,h1]
    unfold θ; simp only [h1,h2]
  have hLM : 0 ≤ LM := by positivity
  have hθM (T) (x : Gas n) : |θ T x| ≤ LM := by
    unfold θ
    split
    · rename_i h
      rw [abs_mul,abs_of_pos hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc01.le).trans (hlogM T ⟨h.1,h.2.1⟩ _)
    · rw [abs_zero]; exact hLM
  have main := sphere_told (B:=B) hdir ha hσ hσ2 hal hl hF hd hf.meas hdf (fun v => (hf.bound v).2) he hδ hδ0 hpos
    hs hD hbud hK hθm hθl hθM
  have hFi := density_integrable hF
  have bi {m : Measure (Gas n)} [IsFiniteMeasure m] {g : Gas n → ℝ} (hg : Measurable g) {Q : ℝ}
      (hQ : ∀ x, |g x| ≤ Q) : Integrable g m := bounded_int hg hQ
  have hfB (v) : |f v| ≤ B := by rw [abs_of_nonneg (hf.bound v).1]; exact (hf.bound v).2
  have hsh (T : Finset (Idx n)) (v : Gas n) : 0 ≤ share a T v ∧ share a T v ≤ 1 :=
    ⟨share_nonneg ha T v,(share_le ha T v).trans (told_le_one ha T v)⟩
  -- lower bound for the left side, one set at a time
  have left (T) (hT : act T) : c₀*((∫ v, share a T v*eta (M T (readout T v)) ∂πN n)/2 - 2*∫ v, share a T v ∂πN n) ≤
      ∫ v, smallTold a l σ T v*θ T v*F v ∂πN n := by
    have hr := hrec T hT.1 hT.2
    let Lg := fun y => log (M T y)
    have hLgm : Measurable Lg := measurable_log.comp hr.Mm
    have hr1 := readout_meas (n:=n) T
    have e1 : (∫ v, smallTold a l σ T v*θ T v*F v ∂πN n) = ∫ v, smallTold a l σ T v*θ T v*f v ∂πN n :=
      integral_congr_ae (he.mono fun v hv => by dsimp only; rw [hv])
    have hM0 (y) : 0 < M T y := hd.trans_le (hr.Mb y).1
    have hMB (y) : |M T y| ≤ B := by rw [abs_of_pos (hM0 y)]; exact (hr.Mb y).2
    have j1 : Integrable (fun v => share a T v*(Lg (readout T v)*f v)) (πN n) :=
      bi ((share_meas a T).mul ((hLgm.comp hr1).mul hf.meas)) (Q:=1*(LM*B)) fun v => by
        rw [abs_mul,abs_of_nonneg (hsh T v).1,abs_mul]
        exact mul_le_mul (hsh T v).2 (mul_le_mul (hlogM T hT _) (hfB v) (abs_nonneg _) hLM)
          (by positivity) zero_le_one
    have j2 : Integrable (fun v => share a T v*(|Lg (readout T v)| * f v)) (πN n) :=
      bi ((share_meas a T).mul ((hLgm.comp hr1).abs.mul hf.meas)) (Q:=1*(LM*B)) fun v => by
        rw [abs_mul,abs_of_nonneg (hsh T v).1,abs_mul,abs_abs]
        exact mul_le_mul (hsh T v).2 (mul_le_mul (hlogM T hT _) (hfB v) (abs_nonneg _) hLM)
          (by positivity) zero_le_one
    have j3 : Integrable (fun v => smallTold a l σ T v*θ T v*f v) (πN n) :=
      bi (((smallTold_meas a l σ T).mul (hθm T)).mul hf.meas) (Q:=1*LM*B) fun v => by
        have h1 := smallTold_range (l:=l) ha hσ hσ2 hal T v
        rw [abs_mul,abs_mul,abs_of_nonneg h1.1]
        exact mul_le_mul (mul_le_mul (h1.2.trans (told_le_one ha T v)) (hθM T v) (abs_nonneg _) zero_le_one)
          (hfB v) (abs_nonneg _) (by positivity)
    have step1 : c₀*((∫ v, share a T v*(Lg (readout T v)*f v) ∂πN n) -
        (∫ v, share a T v*(|Lg (readout T v)| * f v) ∂πN n)/2) ≤ ∫ v, smallTold a l σ T v*θ T v*f v ∂πN n := by
      rw [← integral_div,← integral_sub j1 (j2.div_const 2),← integral_const_mul]
      refine integral_mono ((j1.sub (j2.div_const 2)).const_mul c₀) j3 fun v => ?_
      change c₀*(share a T v*(Lg (readout T v)*f v) - share a T v*(|Lg (readout T v)| * f v)/2) ≤ _
      by_cases hg : good T v
      · have e2 : share a T v = told a T v := ite_eq_left hg
        have e3 : θ T v = c₀*Lg (readout T v) := ite_eq_left ⟨hT.1,hg⟩
        rw [e2,e3]
        have h1 := half_told ha hσ hσ1 hal hT.2 v
        have h2 := smallTold_range (l:=l) ha hσ hσ2 hal T v
        have h3 : (told a T v - smallTold a l σ T v)*Lg (readout T v) ≤ told a T v/2*|Lg (readout T v)| :=
          (le_abs_self _).trans (by
            rw [abs_mul,abs_of_nonneg (by linarith [h2.2])]
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc0.le (hf.bound v).1)
        linarith
      · have e2 : share a T v = 0 := ite_eq_right hg
        have e3 : θ T v = 0 := ite_eq_right fun h => hg h.2
        rw [e2,e3]; simp
    have m1 := hr.mean Lg hLgm ⟨LM,hlogM T hT⟩
    have m2 := hr.mean (fun y => |Lg y|) hLgm.abs ⟨LM,fun y => by rw [abs_abs]; exact hlogM T hT y⟩
    rw [e1]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0.le) step1
    rw [m1,m2]
    have k0 : Integrable (fun v => share a T v) (πN n) :=
      bi (share_meas a T) (Q:=1) fun v => by rw [abs_of_nonneg (hsh T v).1]; exact (hsh T v).2
    have k1 : Integrable (fun v => share a T v*(Lg (readout T v)*M T (readout T v))) (πN n) :=
      bi ((share_meas a T).mul ((hLgm.comp hr1).mul (hr.Mm.comp hr1))) (Q:=1*(LM*B)) fun v => by
        rw [abs_mul,abs_of_nonneg (hsh T v).1,abs_mul]
        exact mul_le_mul (hsh T v).2 (mul_le_mul (hlogM T hT _) (hMB _) (abs_nonneg _) hLM)
          (by positivity) zero_le_one
    have k2 : Integrable (fun v => share a T v*(|Lg (readout T v)| * M T (readout T v))) (πN n) :=
      bi ((share_meas a T).mul ((hLgm.comp hr1).abs.mul (hr.Mm.comp hr1))) (Q:=1*(LM*B)) fun v => by
        rw [abs_mul,abs_of_nonneg (hsh T v).1,abs_mul,abs_abs]
        exact mul_le_mul (hsh T v).2 (mul_le_mul (hlogM T hT _) (hMB _) (abs_nonneg _) hLM)
          (by positivity) zero_le_one
    have k3 : Integrable (fun v => share a T v*eta (M T (readout T v))) (πN n) :=
      share_int ha T (eta_int (f:=fun v => M T (readout T v)) (B:=B)
        ⟨hr.Mm.comp hr1,fun v => ⟨(hM0 _).le,(hr.Mb _).2⟩⟩)
    rw [← integral_div,← integral_const_mul,← integral_sub (k3.div_const 2) (k0.const_mul 2),
      ← integral_div,← integral_sub k1 (k2.div_const 2)]
    refine integral_mono ((k3.div_const 2).sub (k0.const_mul 2)) (k1.sub (k2.div_const 2)) fun v => ?_
    change share a T v*eta (M T (readout T v))/2 - 2*share a T v ≤
      share a T v*(Lg (readout T v)*M T (readout T v)) - share a T v*(|Lg (readout T v)| * M T (readout T v))/2
    have := mul_le_mul_of_nonneg_left (eta_low (hM0 (readout T v))) (hsh T v).1
    linarith
  -- upper bound for the exponential term, one set at a time
  let W := fun T : Finset (Idx n) => (∫⁻ x in {x | good T x}, ENNReal.ofReal (told a T x*exp (lam*
      ((surplus a (readout T x)^2 + ‖∑ i, readout T x i‖^2)/Count n))) ∂free n)
  have hW := hmom n a ha ha1
  have hWf (T) : W T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f:=W) (fun _ _ => zero_le) (Finset.mem_univ T)).trans hW)
  have right (T) (hT : act T) : (∫ x, smallTold a l σ T x*(exp (θ T x) - 1) ∂free n) ≤
      (∫ v, share a T v*f v ∂πN n) + exp lam*(W T).toReal := by
    have hr := hrec T hT.1 hT.2
    have hr1 := readout_meas (n:=n) T
    have hM0 (y) : 0 < M T y := hd.trans_le (hr.Mb y).1
    have hMB (y) : |M T y| ≤ B := by rw [abs_of_pos (hM0 y)]; exact (hr.Mb y).2
    have m1 := hr.ratio (M T) hr.Mm ⟨B,hMB⟩
    have m2 := hr.mean (fun _ => 1) measurable_const ⟨1,by simp⟩
    simp only [one_mul] at m2
    let Z := fun x : Gas n => share a T x*(R T (readout T x)*M T (readout T x))
    let X := fun x : Gas n => told a T x*exp (lam*
      ((surplus a (readout T x)^2 + ‖∑ i, readout T x i‖^2)/Count n))
    have hX0 (x) : 0 ≤ X x := mul_nonneg (told_nonneg ha T x) (exp_pos _).le
    have hZ0 (x) : 0 ≤ Z x := mul_nonneg (hsh T x).1 (mul_nonneg (hr.Rp _).le (hM0 _).le)
    have hsurp : Measurable (fun x : Gas n => surplus a (readout T x)) := by
      have := (observed_meas T).comp hr1
      unfold surplus; fun_prop
    have hXm : Measurable X := by
      have h1 : Measurable (fun x : Gas n => ∑ i, readout T x i) :=
        Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp hr1
      have := told_meas a T
      unfold X; fun_prop
    have hpt (x : Gas n) : smallTold a l σ T x*(exp (θ T x) - 1) ≤
        Z x + {x | good T x}.indicator (fun x => exp lam*X x) x := by
      by_cases hg : good T x
      · rw [indicator_of_mem (show x ∈ {x | good T x} from hg)]
        have e2 : share a T x = told a T x := ite_eq_left hg
        have e3 : θ T x = c₀*log (M T (readout T x)) := ite_eq_left ⟨hT.1,hg⟩
        have h2 := smallTold_range (l:=l) ha hσ hσ2 hal T x
        have ht0 := told_nonneg ha T x
        have e4 : exp (θ T x) = (M T (readout T x))^c₀ := by
          rw [e3,rpow_def_of_pos (hM0 _),mul_comm]
        have h3 := young_power (hM0 (readout T x)) (hr.Rp (readout T x)) hc0 hc01
        rw [hcc] at h3
        have hobs : Peel.observed (readout T x) ≤ Count n := by rw [Peel.observed_readout]; exact hg.2
        have h4 : (R T (readout T x))^(-c₁) ≤ exp lam*exp (lam*
            ((surplus a (readout T x)^2 + ‖∑ i, readout T x i‖^2)/Count n)) := by
          have h5 := rpow_le_rpow_of_nonpos (exp_pos _) (hr.lower _ hobs) (show -c₁ ≤ 0 by linarith)
          refine h5.trans (le_of_eq ?_)
          rw [← exp_mul,← exp_add]
          congr 1
          unfold c₁; field_simp
        have h6 : smallTold a l σ T x*(exp (θ T x) - 1) ≤ told a T x*exp (θ T x) := by
          have a1 := mul_le_mul_of_nonneg_right h2.2 (exp_pos (θ T x)).le
          linarith [h2.1]
        refine h6.trans ?_
        rw [e4]
        have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h4)) ht0
        refine h7.trans (le_of_eq ?_)
        change _ = share a T x*(R T (readout T x)*M T (readout T x)) + exp lam*(told a T x*_)
        rw [e2]; ring
      · rw [indicator_of_notMem (show x ∉ {x | good T x} from hg),add_zero]
        have e3 : θ T x = 0 := ite_eq_right fun h => hg h.2
        rw [e3,exp_zero,sub_self,mul_zero]
        exact hZ0 x
    -- Z is integrable: it is the density of a finite measure
    have hZi : Integrable Z (free n) := by
      obtain ⟨Q,hQ⟩ := hr.upper
      refine bi ((share_meas a T).mul ((hr.Rm.comp hr1).mul (hr.Mm.comp hr1))) (Q:=|Q| * B) fun x => ?_
      change |share a T x*(R T (readout T x)*M T (readout T x))| ≤ _
      rw [abs_of_nonneg (hZ0 x)]
      by_cases hg : good T x
      · have hobs : Peel.observed (readout T x) ≤ Count n := by rw [Peel.observed_readout]; exact hg.2
        have h1 := mul_le_mul ((hQ _ hobs).trans (le_abs_self Q)) (hr.Mb (readout T x)).2 (hM0 _).le (abs_nonneg _)
        exact (mul_le_of_le_one_left (mul_nonneg (hr.Rp _).le (hM0 _).le) (hsh T x).2).trans h1
      · have e2 : share a T x = 0 := ite_eq_right hg
        have e4 : Z x = 0 := by change share a T x*_ = 0; rw [e2,zero_mul]
        rw [e4]; positivity
    have hXi : IntegrableOn X {x | good T x} (free n) := by
      refine ⟨hXm.aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hX0)]
      exact (hWf T).lt_top
    have hind : Integrable ({x | good T x}.indicator fun x => exp lam*X x) (free n) :=
      (integrable_indicator_iff (good_meas T)).mpr (hXi.const_mul _)
    have hli : Integrable (fun x => smallTold a l σ T x*(exp (θ T x) - 1)) (free n) :=
      bi ((smallTold_meas a l σ T).mul ((measurable_exp.comp (hθm T)).sub_const 1)) (Q:=1*(exp LM+1)) fun x => by
        have h1 := smallTold_range (l:=l) ha hσ hσ2 hal T x
        rw [abs_mul,abs_of_nonneg h1.1]
        refine mul_le_mul (h1.2.trans (told_le_one ha T x)) ?_ (abs_nonneg _) zero_le_one
        have := exp_le_exp.mpr ((le_abs_self _).trans (hθM T x))
        exact abs_le.mpr ⟨by linarith [exp_pos (θ T x),exp_pos LM],by linarith⟩
    refine (integral_mono hli (hZi.add hind) hpt).trans ?_
    rw [integral_add' hZi hind,integral_indicator (good_meas T),integral_const_mul]
    have e5 : (∫ x, Z x ∂free n) = ∫ v, share a T v*f v ∂πN n := by rw [m2,m1]
    have e6 : (∫ x in {x | good T x}, X x ∂free n) = (W T).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hX0) hXm.aestronglyMeasurable
    rw [e5,e6]
  -- the sum over all sets
  have hK0 : 0 ≤ K := by
    obtain ⟨k,hk⟩ := hK.exists
    exact ENNReal.toReal_nonneg.trans hk
  let y := fun T : Finset (Idx n) => if act T then ∫ v, share a T v*eta (M T (readout T v)) ∂πN n else 0
  let u := fun T : Finset (Idx n) => ∫ v, share a T v ∂πN n
  let z := fun T : Finset (Idx n) => ∫ v, share a T v*f v ∂πN n
  have ksh (T) : Integrable (fun v => share a T v) (πN n) :=
    bi (share_meas a T) (Q:=1) fun v => by rw [abs_of_nonneg (hsh T v).1]; exact (hsh T v).2
  have hu0 (T) : 0 ≤ u T := integral_nonneg fun v => (hsh T v).1
  have hz0 (T) : 0 ≤ z T := integral_nonneg fun v => mul_nonneg (hsh T v).1 (hf.bound v).1
  have hsum1 (v : Gas n) : (∑ T, share a T v) ≤ 1 := by
    rw [← told_sum a v]; exact Finset.sum_le_sum fun T _ => share_le ha T v
  have hu1 : (∑ T, u T) ≤ 1 := by
    unfold u
    rw [← integral_finsetSum _ fun T _ => ksh T]
    refine (integral_mono (integrable_finsetSum _ fun T _ => ksh T) (integrable_const (1:ℝ)) hsum1).trans_eq ?_
    simp
  have hz1 : (∑ T, z T) ≤ 1 := by
    have kz (T) : Integrable (fun v => share a T v*f v) (πN n) := share_int ha T hf.integrable
    unfold z
    rw [← integral_finsetSum _ fun T _ => kz T]
    refine (integral_mono (integrable_finsetSum _ fun T _ => kz T) hf.integrable fun v => ?_).trans_eq
      ((integral_congr_ae he).trans hF.mass)
    dsimp only
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (hf.bound v).1 (hsum1 v)
  have hy : (∑ T, if eligible T then ∫ v, share a T v*eta (M T (readout T v)) ∂πN n else 0) = ∑ T, y T := by
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold y act
    by_cases h1 : eligible T
    · by_cases h2 : 16*T.card ≤ n+2
      · simp only [h1,h2,and_self,ite_true]
      · have : ∀ v, share a T v = 0 := fun v => ite_eq_right fun h => h2 h.1
        simp only [h1,h2,and_false,ite_true,ite_false,this,zero_mul,integral_zero]
    · simp only [h1,false_and,ite_false]
  have hθ0 (T) (hT : ¬act T) : θ T = fun _ => 0 := by
    funext x; exact ite_eq_right fun h => hT ⟨h.1,h.2.1⟩
  have hL : (∑ T, c₀*(y T/2 - 2*u T)) ≤ ∑ T, ∫ v, smallTold a l σ T v*θ T v*F v ∂πN n := by
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hT : act T
    · have : y T = ∫ v, share a T v*eta (M T (readout T v)) ∂πN n := ite_eq_left hT
      rw [this]; exact left T hT
    · have : y T = 0 := ite_eq_right hT
      rw [this,hθ0 T hT]
      simp only [mul_zero,zero_mul,integral_zero]
      have := mul_nonneg hc0.le (hu0 T)
      linarith
  have hRt : (∑ T, ∫ x, smallTold a l σ T x*(exp (θ T x) - 1) ∂free n) ≤
      ∑ T, (z T + exp lam*(W T).toReal) := by
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hT : act T
    · exact right T hT
    · rw [hθ0 T hT]
      simp only [exp_zero,sub_self,mul_zero,integral_zero]
      have := hz0 T
      positivity
  have hWs : (∑ T, (W T).toReal) ≤ C₄ := by
    rw [← ENNReal.toReal_sum fun T _ => hWf T]
    exact ENNReal.toReal_le_of_le_ofReal hC₄.le hW
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hRt
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at hL
  have hE1 := mul_le_mul_of_nonneg_left hWs (exp_pos lam).le
  have hfin : c₀*((∑ T, y T)/2 - 2) ≤ K+8*σ*D+1+E₀ := by
    have h1 : c₀*((∑ T, y T)/2 - 2) ≤ c₀*((∑ T, y T)/2 - 2*∑ T, u T) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0.le
    change _ ≤ K+8*σ*D+1+exp lam*C₄
    linarith
  rw [hy]
  have h2 : (∑ T, y T) ≤ 2/c₀*(K+8*σ*D+1+E₀) + 4 := by
    have h3 : (∑ T, y T)/2 - 2 ≤ (K+8*σ*D+1+E₀)/c₀ := by
      rw [le_div_iff₀ hc0]; linarith
    have e : 2/c₀*(K+8*σ*D+1+E₀) = 2*((K+8*σ*D+1+E₀)/c₀) := by ring
    rw [e]; linarith
  refine h2.trans ?_
  have hsD : 0 ≤ σ*D := by positivity
  have h4 : K+8*σ*D+1+E₀ ≤ (8+E₀)*(K+σ*D+1) := by nlinarith [mul_nonneg hE₀.le hK0,mul_nonneg hE₀.le hsD]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2/c₀ by positivity)
  have h6 : 0 ≤ 4*(K+σ*D+1) := by positivity
  have h7 : 0 ≤ 2/c₀*(8+E₀) := by positivity
  linarith

end KacRelaxation.Tell
