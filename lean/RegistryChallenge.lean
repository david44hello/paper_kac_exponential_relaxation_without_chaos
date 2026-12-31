-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation

/-- There are n+2 particles. This indexing includes the two-particle system. -/
abbrev Idx (n : ℕ) := Fin (n + 2)

abbrev Walk (n : ℕ) := Idx n → ℝ

abbrev Count (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)

def energy {n : ℕ} {X : Type*} [Norm X] (v : Idx n → X) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Uniform Kac sphere, obtained by radial projection of independent normal coordinates. -/
def walkRadial {n : ℕ} (x : Walk n) : Walk n :=
  fun i => √(Count n) / √(energy x) * x i

def σ (n : ℕ) : Measure (Walk n) :=
  (Measure.pi (fun _ : Idx n => stdGaussian ℝ)).map walkRadial

def law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (F x))

structure Density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ᵐ x ∂μ, 0 ≤ F x
  mass : ∫ x, F x ∂μ = 1

/-- Symmetry of a density, up to null sets. -/
def Symmetric {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Idx n), ∀ᵐ v ∂μ, F (v ∘ e) = F v

def Bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᵐ x ∂μ, F x ≤ B

def Capped {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (K : ℝ) : Prop :=
  ∀ᵐ x ∂μ, F x ≤ exp (K * Count n)

def FiniteH {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : Prop :=
  Integrable (fun v => F v * log (F v)) μ

def H {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : ℝ :=
  ∫ v, F v * log (F v) ∂μ

def h {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) : ℝ := H μ F / Count n

def moment {n : ℕ} {X : Type*} [Norm X] [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (k : ℝ) : ℝ :=
  ∫ v, ‖v 0‖ ^ (2 * k) * F v ∂μ

def tailEnergy {n : ℕ} {X : Type*} [Norm X] [MeasurableSpace X] (μ : Measure (Idx n → X))
    (F : (Idx n → X) → ℝ) (L : ℝ) : ℝ :=
  ∫ v in {v | L ≤ ‖v 0‖ ^ 2}, ‖v 0‖ ^ 2 * F v ∂μ

def diss (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if x = 0 ∨ y = 0 then ∞
  else ENNReal.ofReal ((x-y) * (log x - log y))

def turn {n : ℕ} (i j : Idx n) (v : Walk n) (θ : ℝ) : Walk n :=
  Function.update (Function.update v i (cos θ * v i - sin θ * v j)) j
    (sin θ * v i + cos θ * v j)

def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ico 0 (2 * π))

def walkD {n : ℕ} (F : Walk n → ℝ) : ℝ≥0∞ :=
  (∫⁻ v, ∫⁻ θ, diss (F v) (F (turn 0 1 v θ)) ∂angleLaw ∂σ n) / 2

def walkGenerator {n : ℕ} (φ : Walk n → ℝ) (v : Walk n) : ℝ :=
  2 / (Count n - 1) * ∑ i, ∑ j ∈ Finset.Ioi i,
    ∫ θ, φ (turn i j v θ) - φ v ∂angleLaw

/-- The forward equation in integral form, against every bounded measurable test. -/
def Master {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : (Ω → ℝ) → Ω → ℝ) (F : ℝ → Ω → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Density μ (F t)) ∧
  ∀ φ : Ω → ℝ, Measurable φ → (∃ B : ℝ, ∀ x, |φ x| ≤ B) →
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => ∫ v, L φ v * F s v ∂μ) volume 0 t ∧
    (∫ v, φ v * F t v ∂μ) = (∫ v, φ v * F 0 v ∂μ) +
      ∫ s in (0 : ℝ)..t, ∫ v, L φ v * F s v ∂μ

def WalkSolution {n : ℕ} (F : ℝ → Walk n → ℝ) : Prop :=
  Master (σ n) walkGenerator F ∧ Symmetric (σ n) (F 0)

def WalkLinear : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (F : Walk n → ℝ) (K L : ℝ),
    0 ≤ K → 8 ≤ L → Density (σ n) F → Symmetric (σ n) F → Capped (σ n) F K →
    ENNReal.ofReal (h (σ n) F) ≤ ENNReal.ofReal (7*L) * walkD F +
      ENNReal.ofReal (C * (1+K) * tailEnergy (σ n) F (L/2))

def WalkPower (k : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (F : Walk n → ℝ) (K : ℝ),
    0 ≤ K → Density (σ n) F → Symmetric (σ n) F → Capped (σ n) F K →
    ENNReal.ofReal (c * h (σ n) F ^ (1 + 1/(k-1)) /
      ((1+K) * moment (σ n) F k) ^ (1/(k-1))) ≤ walkD F

def WalkDecay (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Walk n → ℝ) (K : ℝ),
    0 ≤ K → WalkSolution F → Capped (σ n) (F 0) K → ∀ t : ℝ, 0 < t →
    FiniteH (σ n) (F t) ∧
      h (σ n) (F t) ≤ C * (1+K) * moment (σ n) (F 0) k * t ^ (-(k-1))

end KacRelaxation

namespace KacRelaxation.Sphere

abbrev Edge (n : ℕ) := Σ i : Idx n, ↥(Finset.Ioi i)
variable {n : ℕ}

def radiusSq (e : Edge n) (v : Walk n) := v e.1 ^ 2 + v e.2.val ^ 2

def spin (e : Edge n) (v u : Walk n) := v e.1 * u e.2.val - v e.2.val * u e.1

def normSq (u : Walk n) := ∑ i, u i ^ 2

def circle (e : Edge n) (f : Walk n → ℝ) (v : Walk n) :=
  ∫ θ, f (turn e.1 e.2.val v θ) ∂angleLaw

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

abbrev Field (n : ℕ) := Walk n → ℝ
abbrev Curve (n : ℕ) := ℝ → Field n

variable {n : ℕ}

def stationary (w : Field n) : Curve n := fun _ => w
def logarithm (F : Curve n) : Curve n := fun t x => log (F t x)
def average (e : Edge n) (F : Curve n) : Curve n := fun t => circle e (F t)
def pairing (u v : Walk n) := ∑ i, u i * v i

/-- A calculus on the sphere of radius sqrt(n+2). The vector field is the
tangential gradient in ambient coordinates. Smoothness is needed only at
positive times. All differential identities are imposed on the shell. -/
structure Calculus (n : ℕ) where
  regular : Curve n → Prop
  dt : Curve n → Curve n
  lap : Field n → Field n
  grad : Field n → Walk n → Walk n
  heat : Field n → Curve n

def Positive (F : Curve n) :=
  ∀ t : ℝ, 0 < t → ∀ x, energy x = Count n → 0 < F t x

def HeatPath (C : Calculus n) (F : Curve n) : Prop :=
  C.regular F ∧ Positive F ∧ ∀ t : ℝ, 0 < t → C.dt F t =ᵐ[σ n] C.lap (F t)

structure Diffusion (C : Calculus n) : Prop where
  mul : ∀ F G, C.regular F → C.regular G → C.regular (F * G)
  sub : ∀ F G, C.regular F → C.regular G → C.regular (F - G)
  log : ∀ F, C.regular F → Positive F → C.regular (logarithm F)
  integ : ∀ F, C.regular F → ∀ t : ℝ, 0 < t → Integrable (F t) (σ n)
  dt_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.dt (F * G) t x = C.dt F t x * G t x + F t x * C.dt G t x
  dt_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.dt (F - G) t x = C.dt F t x - C.dt G t x
  dt_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.dt (logarithm F) t x = C.dt F t x / F t x
  grad_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.grad ((F-G) t) x = C.grad (F t) x - C.grad (G t) x
  grad_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.grad (F t) x = F t x • C.grad (logarithm F t) x
  lap_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.lap ((F*G) t) x = C.lap (F t) x * G t x + F t x * C.lap (G t) x +
      2 * pairing (C.grad (F t) x) (C.grad (G t) x)
  lap_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.lap ((F-G) t) x = C.lap (F t) x - C.lap (G t) x
  lap_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, C.lap (logarithm F t) x =
      C.lap (F t) x / F t x - normSq (C.grad (logarithm F t) x)
  tangent : ∀ F, C.regular F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂σ n, pairing x (C.grad (F t) x) = 0
  grad_integrable : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    Integrable (fun x => F t x * normSq (C.grad (G t) x)) (σ n)
  spin_integrable : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ e : Edge n, Integrable (fun x => F t x * spin e x (C.grad (G t) x) ^ 2) (σ n)
  test_derivative : ∀ F w, C.regular F → C.regular (stationary w) →
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ∫ x, w x * F s x ∂σ n)
      (∫ x, w x * C.dt F t x ∂σ n) t
  green : ∀ F w, C.regular F → C.regular (stationary w) → ∀ t : ℝ, 0 < t →
    Integrable (fun x => w x * C.lap (F t) x) (σ n) ∧
    (∫ x, w x * C.lap (F t) x ∂σ n) = ∫ x, C.lap w x * F t x ∂σ n
  one : C.regular (stationary (fun _ => 1)) ∧ C.lap (fun _ => 1) =ᵐ[σ n] fun _ => 0
  constant : ∀ c : ℝ, C.regular (stationary (fun _ => c)) ∧
    C.lap (fun _ => c) =ᵐ[σ n] fun _ => 0
  coord_sq : ∀ i : Idx n, C.regular (stationary (fun x => x i ^ 2)) ∧
    C.lap (fun x => x i ^ 2) =ᵐ[σ n] fun x => 2 - 2 * x i ^ 2
  lap_add : ∀ f g, C.regular (stationary f) → C.regular (stationary g) →
    C.regular (stationary (f + g)) ∧ C.lap (f + g) =ᵐ[σ n] C.lap f + C.lap g

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

variable {n : ℕ}

/-- A uniformly bounded path of nonnegative functions, right continuous
at zero in L¹. No continuity of the entropy is assumed. -/
structure Trace (F : Curve n) (B : ℝ) : Prop where
  bound : 0 < B
  meas : ∀ t : ℝ, 0 ≤ t → Measurable (F t)
  cap : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂σ n, F t x ∈ Icc (0:ℝ) B
  lim : Tendsto (fun t => ∫ x, |F t x - F 0 x| ∂σ n) (𝓝[>] (0:ℝ)) (𝓝 0)

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- The sharp circle logarithmic Sobolev inequality, in logarithmic variables.
The angle has probability measure dθ/(2π). -/
def Weissler : Prop :=
  ∀ g d : ℝ → ℝ, Function.Periodic g (2 * π) → Continuous d →
    (∀ θ, HasDerivAt g (d θ) θ) →
    (∫ θ, exp (g θ) * g θ ∂angleLaw) -
      (∫ θ, exp (g θ) ∂angleLaw) * log (∫ θ, exp (g θ) ∂angleLaw) ≤
      (∫ θ, exp (g θ) * d θ ^ 2 ∂angleLaw) / 2

variable {n : ℕ}

/-- Differentiation along coordinate rotations for smooth fields. -/
def Rotations (C : Calculus n) : Prop :=
  ∀ U, C.regular U → ∀ t, 0 < t → ∀ e : Edge n, ∀ x, energy x = Count n →
    let y := turn e.1 e.2.val x
    let d := fun θ => spin e (y θ) (C.grad (U t) (y θ))
    Continuous d ∧ ∀ θ, HasDerivAt (fun φ => U t (y φ)) (d θ) θ

/-- Classical heat evolution of an arbitrary bounded probability density.
Use the extension by zero off the sphere for positive times. -/
structure HeatKernel (C : Calculus n) : Prop where
  start : ∀ f, Density (σ n) f → Bdd (σ n) f → C.heat f 0 = f
  heat : ∀ f, Density (σ n) f → Bdd (σ n) f → HeatPath C (C.heat f)
  initial : ∀ f, Density (σ n) f → Bdd (σ n) f → ∃ B, Trace (C.heat f) B
  mean : ∀ f, Density (σ n) f → Bdd (σ n) f →
    ∀ᵐ x ∂σ n, Tendsto (fun t => C.heat f t x) atTop (𝓝 1)
  equivariant : ∀ f, Density (σ n) f → Bdd (σ n) f → ∀ e : Edge n,
    average e (C.heat f) = C.heat (circle e f)

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

variable {n : ℕ}

/-- Measurability of regular functions and their spatial derivatives. -/
def MeasurableFields (C : Calculus n) : Prop :=
  ∀ F, C.regular F → ∀ t : ℝ, 0 < t → Measurable (F t) ∧ Measurable (C.grad (F t))

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

variable {n : ℕ}

def Ends (e : Edge n) (i j : Idx n) := i = e.1 ∧ j = e.2.val ∨ i = e.2.val ∧ j = e.1

/-- The arcsine law for a single coordinate of a uniformly rotated pair. -/
def Arcsine : Prop :=
  ∀ (n : ℕ) (e : Edge n) (i j : Idx n), Ends e i j → ∀ v, 0 < radiusSq e v →
    ∀ g : ℝ → ℝ, Measurable g → (∃ B, ∀ t, |g t| ≤ B) →
      (∫ θ, g (turn e.1 e.2.val v θ i) ∂angleLaw) =
        ∫ t in Ioo (-√(radiusSq e v)) (√(radiusSq e v)),
          g t / (π * √(radiusSq e v - t ^ 2))

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)}

/-- Coordinates retained in an orthogonal projection. -/
abbrev Data (A : Finset (Idx n)) := ↥A → ℝ

def readout (A : Finset (Idx n)) (v : Walk n) : Data A := fun i => v i.val
def observed (a : Data A) := ∑ i, a i ^ 2
def variance (k : ℕ) (a : Data A) := (Count n - observed a) / Count k

/-- An increasing enumeration of the remaining coordinates. -/
structure Frame (A : Finset (Idx n)) (k : ℕ) where
  inc : Idx k ↪o Idx n
  back : Idx n → Idx k
  outside : ∀ i, inc i ∉ A
  left : ∀ i, back (inc i) = i
  right : ∀ j, j ∉ A → inc (back j) = j
  size : k + 2 + A.card = n + 2

def fill (r : Frame A k) (a : Data A) (y : Walk k) : Walk n :=
  fun i => if h : i ∈ A then a ⟨i,h⟩ else √(variance k a) * y (r.back i)

def avg (r : Frame A k) (g : Field n) (a : Data A) :=
  ∫ y, g (fill r a y) ∂σ k

def logConstant (N m : ℝ) :=
  log (Real.Gamma (N / 2)) - log (Real.Gamma ((N-m) / 2)) - m / 2 * log (π * N)

def logReference (N m E : ℝ) :=
  logConstant N m + (N-m-2) / 2 * log (1-E/N)

def reference (a : Data A) :=
  if observed a < Count n then exp (logReference (Count n) A.card (observed a)) else 0

/-- The classical disintegration of surface probability under projection.
The base measure has density with respect to ordinary Lebesgue measure. -/
structure Polar (r : Frame A k) (ν : Measure (Data A)) : Prop where
  probability : IsProbabilityMeasure ν
  law : ν = volume.withDensity (fun a => ENNReal.ofReal (reference a))
  formula : ∀ g : Field n, Measurable g → Integrable g (σ n) →
    Integrable (avg r g) ν ∧ (∫ v, g v ∂σ n) = ∫ a, avg r g a ∂ν

def SphereProjection : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Idx n), 8 * A.card ≤ n + 2 →
    ∃ k, ∃ r : Frame A k, ∃ ν, Polar r ν

def cube {I : Type} (R : ℝ) : Set (I → ℝ) := {x | ∀ i, |x i| ≤ R}

/-- Chain rule for Lebesgue densities on a box, for a density between two
strictly positive constants there and extended by zero outside. -/
def ChainRule : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (R : ℝ), 0 < R →
    ∀ (u : (I → ℝ) → ℝ), Measurable u → Integrable u volume →
    (∃ b B : ℝ, 0 < b ∧ ∀ x ∈ cube R, u x ∈ Icc b B) →
    (∀ x ∉ cube R, u x = 0) →
    ∃ q : I → (I → ℝ) → ℝ, (∀ i, Measurable (q i)) ∧ (∀ i x, 0 ≤ q i x) ∧
      (∃ M, ∀ i x, q i x ≤ M) ∧
      (∀ i x, Integrable (fun t : ℝ => q i (Function.update x i t)) volume ∧
        (∫ t : ℝ, q i (Function.update x i t)) ≤ 1) ∧
      (∀ᵐ x ∂volume, u x = (∫ y, u y) * ∏ i, q i x)

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Classical inputs for the one-dimensional walk. The projection and
rotation laws are for the uniform measure, independently of the density. -/
structure WalkInputs : Prop where
  heat : ∀ n : ℕ, 1 ≤ n → ∃ C : Calculus n,
    Diffusion C ∧ MeasurableFields C ∧ Rotations C ∧ HeatKernel C
  circle : Weissler
  marginal : SphereProjection
  angle : Arcsine
  joint : ChainRule

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Theorem 2.1. Given WalkInputs, N ≥ 3, K ≥ 0 and L ≥ 8, for measurable probability densities invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_linear (hi : WalkInputs) : WalkLinear := by
  sorry

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Corollary 2.2. Given WalkInputs, real k > 1, N ≥ 2 and K ≥ 0, for measurable probability densities invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_power (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkPower k := by
  sorry

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Theorem 2.3. Given WalkInputs, real k > 1, K ≥ 0 and N ≥ 2, for t > 0 along integral walk solutions. These are measurable probability densities at every nonnegative time satisfying the forward equation against all bounded measurable tests, with initial density invariant under permutations and bounded by exp(KN) almost everywhere. -/
theorem walk_relaxation (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkDecay k := by
  sorry

end KacRelaxation.Sphere

end
