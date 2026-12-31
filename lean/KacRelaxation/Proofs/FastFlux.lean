-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ S₀ : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j p q : Idx n}

/-- Density of the data after the particle p has become slow. -/
def lost (l : ℝ) (G : Gas n → ℝ≥0∞) (p : Idx n) (x : Gas n) : ℝ≥0∞ :=
  seen l G (Function.update x p 0)

lemma lost_meas (hl : 0 < l) (hG : Measurable G) (p : Idx n) : Measurable (lost l G p) := by
  have h : Measurable (fun x : Gas n => Function.update x p (0:V)) := by fun_prop
  exact (hide_meas ∅ hl hG).comp h

/-- The particle p leaves the band and both partners are slow afterwards. -/
def falls (l L : ℝ) (p q : Idx n) (x y : Gas n) : Prop :=
  (l < ‖x p‖^2 ∧ ‖x p‖^2 ≤ L) ∧ ‖x q‖^2 ≤ l ∧ ‖y p‖^2 ≤ l ∧ ‖y q‖^2 ≤ l

def fall (l L : ℝ) (p q : Idx n) (x y : Gas n) : ℝ≥0∞ :=
  {z : Gas n × Gas n | falls l L p q z.1 z.2}.indicator 1 (x,y)

lemma fall_one {x y : Gas n} (h : falls l L p q x y) : fall l L p q x y = 1 :=
  indicator_of_mem (show (x,y) ∈ {z : Gas n × Gas n | falls l L p q z.1 z.2} from h) _
lemma fall_zero {x y : Gas n} (h : ¬ falls l L p q x y) : fall l L p q x y = 0 :=
  indicator_of_notMem (show (x,y) ∉ {z : Gas n × Gas n | falls l L p q z.1 z.2} from h) _

/-- The data can change in a collision only if one of the four velocities is fast. -/
def moves (l : ℝ) (i j : Idx n) (x y : Gas n) : Prop :=
  l < ‖x i‖^2 ∨ l < ‖x j‖^2 ∨ l < ‖y i‖^2 ∨ l < ‖y j‖^2

def move (l : ℝ) (i j : Idx n) (x y : Gas n) : ℝ≥0∞ :=
  {z : Gas n × Gas n | moves l i j z.1 z.2}.indicator 1 (x,y)

lemma move_one {x y : Gas n} (h : moves l i j x y) : move l i j x y = 1 :=
  indicator_of_mem (show (x,y) ∈ {z : Gas n × Gas n | moves l i j z.1 z.2} from h) _

lemma coordinate_meas (p : Idx n) : Measurable (fun z : Gas n × Gas n => ‖z.1 p‖^2) ∧
    Measurable (fun z : Gas n × Gas n => ‖z.2 p‖^2) := by
  constructor <;> fun_prop

lemma fall_meas (l L : ℝ) (p q : Idx n) : Measurable (Function.uncurry (fall l L p q)) := by
  have m (p : Idx n) := coordinate_meas (n:=n) p
  have hS : MeasurableSet {z : Gas n × Gas n | falls l L p q z.1 z.2} :=
    ((measurableSet_lt measurable_const (m p).1).inter
      (measurableSet_le (m p).1 measurable_const)).inter
    ((measurableSet_le (m q).1 measurable_const).inter
      ((measurableSet_le (m p).2 measurable_const).inter
        (measurableSet_le (m q).2 measurable_const)))
  exact measurable_one.indicator hS

lemma move_meas (l : ℝ) (i j : Idx n) : Measurable (Function.uncurry (move l i j)) := by
  have m (p : Idx n) := coordinate_meas (n:=n) p
  have hS : MeasurableSet {z : Gas n × Gas n | moves l i j z.1 z.2} :=
    (measurableSet_lt measurable_const (m i).1).union
      ((measurableSet_lt measurable_const (m j).1).union
        ((measurableSet_lt measurable_const (m i).2).union
          (measurableSet_lt measurable_const (m j).2)))
  exact measurable_one.indicator hS

/-- The information on p is not much larger than what the others say. -/
def mild (S₀ : ℝ) (g h : ℝ≥0∞) : Prop := h ≠ 0 ∧ (g ≠ 0 → log g.toReal - log h.toReal ≤ S₀)
def sharp (S₀ : ℝ) (g h : ℝ≥0∞) : Prop := h ≠ 0 ∧ g ≠ 0 ∧ S₀ < log g.toReal - log h.toReal

def mildOne (S₀ : ℝ) (g h : ℝ≥0∞) : ℝ≥0∞ :=
  {z : ℝ≥0∞ × ℝ≥0∞ | mild S₀ z.1 z.2}.indicator 1 (g,h)
def sharpOne (S₀ : ℝ) (g h : ℝ≥0∞) : ℝ≥0∞ :=
  {z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}.indicator 1 (g,h)

lemma gap_meas : Measurable (fun z : ℝ≥0∞ × ℝ≥0∞ => log z.1.toReal - log z.2.toReal) := by
  fun_prop

lemma sharp_meas (S₀ : ℝ) : Measurable (Function.uncurry (sharpOne S₀)) := by
  have h1 : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ | z.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have h2 : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ | z.1 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  exact measurable_one.indicator (h1.inter (h2.inter (measurableSet_lt measurable_const gap_meas)))

lemma mild_meas (S₀ : ℝ) : Measurable (Function.uncurry (mildOne S₀)) := by
  have h1 : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ | z.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have h2 : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ | z.1 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  have h3 : {z : ℝ≥0∞ × ℝ≥0∞ | mild S₀ z.1 z.2} = {z : ℝ≥0∞ × ℝ≥0∞ | z.2 ≠ 0} ∩
      ({z : ℝ≥0∞ × ℝ≥0∞ | z.1 ≠ 0}ᶜ ∪ {z | log z.1.toReal - log z.2.toReal ≤ S₀}) := by
    ext z
    simp only [mild,mem_setOf_eq,mem_inter_iff,mem_union,mem_compl_iff]
    tauto
  exact measurable_one.indicator
    (h3 ▸ h1.inter (h2.compl.union (measurableSet_le gap_meas measurable_const)))

lemma up_meas : Measurable (Function.uncurry up) := by
  unfold up
  exact (((measurable_log.comp (ENNReal.measurable_toReal.comp measurable_snd)).sub
    (measurable_log.comp (ENNReal.measurable_toReal.comp measurable_fst)))).ennreal_ofReal

/-- Loss of information in one transition, for a density f with data densities g before and h after. -/
def drop (S₀ : ℝ) (f g h : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-S₀)/2) * (mildOne S₀ g h * rel g h) + sharpOne S₀ g h * (f * up h g)
def rest₀ (S₀ : ℝ) (g h : ℝ≥0∞) : ℝ≥0∞ := sharpOne S₀ g h * (ENNReal.ofReal (2*exp (-S₀/2)) * g)

lemma drop_bound {f₁ f₂ g₁ g₂ : ℝ≥0∞} (h5 : 5 ≤ S₀)
    (h₁ : f₁ ≠ ∞) (h₂ : f₂ ≠ ∞) (hg₁ : g₁ ≠ ∞) (hg₂ : g₂ ≠ ∞)
    (h01 : g₁ = 0 → f₁ = 0) (h02 : g₂ = 0 → f₂ = 0) (h12 : f₁ = 0 ↔ f₂ = 0) :
    f₁*up g₁ g₂ + f₂*up g₂ g₁ + drop S₀ f₁ g₁ g₂ ≤
      f₁*up g₂ g₁ + f₂*up g₁ g₂ + (2*(rel f₁ g₁ + rel f₂ g₂) + rest₀ S₀ g₁ g₂) := by
  obtain ⟨a1,a2,a3⟩ := flux_bounds (S₀:=S₀) h₁ h₂ hg₁ hg₂ h01 h02 h12
  by_cases hm : mild S₀ g₁ g₂
  · have hs : ¬ sharp S₀ g₁ g₂ := fun hs => not_lt.mpr (hm.2 hs.2.1) hs.2.2
    have e1 : mildOne S₀ g₁ g₂ = 1 := indicator_of_mem (s:={z : ℝ≥0∞ × ℝ≥0∞ | mild S₀ z.1 z.2}) hm _
    have e2 : sharpOne S₀ g₁ g₂ = 0 :=
      indicator_of_notMem (s:={z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}) hs _
    unfold drop rest₀
    rw [e1,e2,one_mul,zero_mul,zero_mul,add_zero,add_zero]
    exact a2 hm.1 h5 hm.2
  have e1 : mildOne S₀ g₁ g₂ = 0 :=
    indicator_of_notMem (s:={z : ℝ≥0∞ × ℝ≥0∞ | mild S₀ z.1 z.2}) hm _
  by_cases hs : sharp S₀ g₁ g₂
  · have e2 : sharpOne S₀ g₁ g₂ = 1 :=
      indicator_of_mem (s:={z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}) hs _
    unfold drop rest₀
    rw [e1,e2,zero_mul,mul_zero,zero_add,one_mul,one_mul]
    refine (a3 hs.1 hs.2.1 h5 hs.2.2.le).trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
    exact mul_le_mul' le_rfl le_add_self
  · have e2 : sharpOne S₀ g₁ g₂ = 0 :=
      indicator_of_notMem (s:={z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}) hs _
    unfold drop rest₀
    rw [e1,e2,zero_mul,mul_zero,zero_mul,zero_mul,add_zero,add_zero,add_zero]
    refine a1.trans (add_le_add le_rfl ?_)
    exact le_mul_of_one_le_left (zero_le) (by norm_num)

variable {x y : Gas n}

/-- After the fall the data are those of the other particles. -/
lemma fall_data (hl : 0 < l) (hpq : p ≠ q) (h : falls l L p q x y)
    (hxy : ∀ k, k ≠ p → k ≠ q → y k = x k) : seen l G y = lost l G p x := by
  refine hide_sees l ∅ G _ _ fun k hk => ?_
  obtain ⟨_,h2,h3,h4⟩ := h
  by_cases h1 : k = p
  · subst h1
    simp only [Function.update_self,norm_zero,Finset.notMem_empty,or_false] at hk
    rcases hk with hk | hk
    · exact absurd hk (not_lt.mpr h3)
    · exact absurd hk (not_lt.mpr (by simpa using hl.le))
  by_cases h5 : k = q
  · subst h5
    simp only [Function.update_of_ne h1,Finset.notMem_empty,or_false] at hk
    rcases hk with hk | hk
    · exact absurd hk (not_lt.mpr h4)
    · exact absurd hk (not_lt.mpr h2)
  rw [Function.update_of_ne h1,hxy k h1 h5]

lemma still_data (h : ¬ moves l i j x y) (hxy : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    seen l G x = seen l G y := by
  refine hide_sees l ∅ G _ _ fun k hk => ?_
  simp only [moves,not_or] at h
  by_cases h1 : k = i
  · subst h1
    simp only [Finset.notMem_empty,or_false] at hk
    exact absurd hk (not_or.mpr ⟨h.1,h.2.2.1⟩)
  by_cases h2 : k = j
  · subst h2
    simp only [Finset.notMem_empty,or_false] at hk
    exact absurd hk (not_or.mpr ⟨h.2.1,h.2.2.2⟩)
  exact (hxy k h1 h2).symm

/-- All terms of one direction p, q. -/
def gainOf (l L S₀ : ℝ) (G : Gas n → ℝ≥0∞) (I : Finset (Idx n)) (p q : Idx n) (x y : Gas n) :=
  fall l L p q x y * drop S₀ (hide l I G x) (seen l G x) (lost l G p x)
def wasteOf (l L S₀ : ℝ) (G : Gas n → ℝ≥0∞) (p q : Idx n) (x y : Gas n) :=
  fall l L p q x y * rest₀ S₀ (seen l G x) (lost l G p x)
def error (l : ℝ) (G : Gas n → ℝ≥0∞) (i j : Idx n) (x y : Gas n) :=
  move l i j x y * rel (hide l {i,j} G x) (seen l G x)

/-- One collision, all cases. -/
lemma collision_bound (hl : 0 < l) (hij : i ≠ j) (h5 : 5 ≤ S₀) (hB : B ≠ ∞) (hGB : ∀ x, G x ≤ B)
    (hxy : ∀ k, k ≠ i → k ≠ j → y k = x k)
    (h01 : seen l G x = 0 → hide l {i,j} G x = 0) (h02 : seen l G y = 0 → hide l {i,j} G y = 0)
    (h12 : hide l {i,j} G x = 0 ↔ hide l {i,j} G y = 0) :
    let f := hide l {i,j} G
    let g := seen l G
    f x*up (g x) (g y) + f y*up (g y) (g x) +
      ((gainOf l L S₀ G {i,j} i j x y + gainOf l L S₀ G {i,j} j i x y) +
       (gainOf l L S₀ G {i,j} i j y x + gainOf l L S₀ G {i,j} j i y x)) ≤
    f x*up (g y) (g x) + f y*up (g x) (g y) +
      (2*(error l G i j x y + error l G i j y x) +
      ((wasteOf l L S₀ G i j x y + wasteOf l L S₀ G j i x y) +
       (wasteOf l L S₀ G i j y x + wasteOf l L S₀ G j i y x))) := by
  intro f g
  have hf (x) : f x ≠ ∞ := ne_top_of_le_ne_top hB (hide_le _ hl hGB x)
  have hg (x) : g x ≠ ∞ := ne_top_of_le_ne_top hB (hide_le _ hl hGB x)
  have hyx : ∀ k, k ≠ i → k ≠ j → x k = y k := fun k h1 h2 => (hxy k h1 h2).symm
  have hmove : moves l i j x y → error l G i j x y + error l G i j y x =
      rel (f x) (g x) + rel (f y) (g y) := fun h => by
    unfold error
    have h' : moves l i j y x := by unfold moves at h ⊢; tauto
    rw [move_one h,move_one h',one_mul,one_mul]
  have z {p q : Idx n} {x y : Gas n} (h : ¬ falls l L p q x y) (I) :
      gainOf l L S₀ G I p q x y = 0 ∧ wasteOf l L S₀ G p q x y = 0 := by
    unfold gainOf wasteOf
    rw [fall_zero h,zero_mul,zero_mul]
    exact ⟨rfl,rfl⟩
  have o {p q : Idx n} {x y : Gas n} (h : falls l L p q x y) (he : g y = lost l G p x) :
      gainOf l L S₀ G {i,j} p q x y = drop S₀ (f x) (g x) (g y) ∧
      wasteOf l L S₀ G p q x y = rest₀ S₀ (g x) (g y) := by
    unfold gainOf wasteOf
    rw [fall_one h,one_mul,one_mul,← he]
    exact ⟨rfl,rfl⟩
  have ex {p q p' q' : Idx n} {x y : Gas n} (h : falls l L p q x y) :
      ¬ falls l L p' q' y x → True := fun _ => trivial
  by_cases c1 : falls l L i j x y
  · have n2 : ¬ falls l L j i x y := fun h => not_lt.mpr c1.2.1 h.1.1
    have n3 : ¬ falls l L i j y x := fun h => not_lt.mpr c1.2.2.1 h.1.1
    have n4 : ¬ falls l L j i y x := fun h => not_lt.mpr c1.2.2.2 h.1.1
    obtain ⟨e1,e2⟩ := o c1 (fall_data hl hij c1 hxy)
    rw [(z n2 _).1,(z n3 _).1,(z n4 _).1,(z n2 {i,j}).2,(z n3 {i,j}).2,(z n4 {i,j}).2,e1,e2,
      hmove (Or.inl c1.1.1)]
    simp only [add_zero]
    exact drop_bound h5 (hf x) (hf y) (hg x) (hg y) h01 h02 h12
  by_cases c2 : falls l L j i x y
  · have n3 : ¬ falls l L i j y x := fun h => not_lt.mpr c2.2.2.2 h.1.1
    have n4 : ¬ falls l L j i y x := fun h => not_lt.mpr c2.2.2.1 h.1.1
    obtain ⟨e1,e2⟩ := o c2 (fall_data hl hij.symm c2 fun k h1 h2 => hxy k h2 h1)
    rw [(z c1 _).1,(z n3 _).1,(z n4 _).1,(z c1 {i,j}).2,(z n3 {i,j}).2,(z n4 {i,j}).2,e1,e2,
      hmove (Or.inr (Or.inl c2.1.1))]
    simp only [add_zero,zero_add]
    exact drop_bound h5 (hf x) (hf y) (hg x) (hg y) h01 h02 h12
  by_cases c3 : falls l L i j y x
  · have n4 : ¬ falls l L j i y x := fun h => not_lt.mpr c3.2.1 h.1.1
    obtain ⟨e1,e2⟩ := o c3 (fall_data hl hij c3 hyx)
    rw [(z c1 _).1,(z c2 _).1,(z n4 _).1,(z c1 {i,j}).2,(z c2 {i,j}).2,(z n4 {i,j}).2,e1,e2,
      hmove (Or.inr (Or.inr (Or.inl c3.1.1)))]
    simp only [add_zero,zero_add]
    have := drop_bound h5 (hf y) (hf x) (hg y) (hg x) h02 h01 h12.symm
    rwa [add_comm (f y*_),add_comm (f y*up (g x) (g y)),add_comm (rel (f y) (g y))] at this
  by_cases c4 : falls l L j i y x
  · obtain ⟨e1,e2⟩ := o c4 (fall_data hl hij.symm c4 fun k h1 h2 => hyx k h2 h1)
    rw [(z c1 _).1,(z c2 _).1,(z c3 _).1,(z c1 {i,j}).2,(z c2 {i,j}).2,(z c3 {i,j}).2,e1,e2,
      hmove (Or.inr (Or.inr (Or.inr c4.1.1)))]
    simp only [add_zero,zero_add]
    have := drop_bound h5 (hf y) (hf x) (hg y) (hg x) h02 h01 h12.symm
    rwa [add_comm (f y*_),add_comm (f y*up (g x) (g y)),add_comm (rel (f y) (g y))] at this
  rw [(z c1 _).1,(z c2 _).1,(z c3 _).1,(z c4 _).1,(z c1 {i,j}).2,(z c2 {i,j}).2,(z c3 {i,j}).2,
    (z c4 {i,j}).2]
  simp only [add_zero]
  by_cases hm : moves l i j x y
  · rw [hmove hm]
    refine (flux_bounds (S₀:=S₀) (hf x) (hf y) (hg x) (hg y) h01 h02 h12).1.trans
      (add_le_add le_rfl ?_)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  · have he : g x = g y := still_data hm hxy
    rw [he]
    exact le_self_add

end KacRelaxation.Fast
