-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

section

open Set Real MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation

/-- There are n+2 particles. This indexing includes the two-particle system. -/
abbrev Idx (n : ℕ) := Fin (n + 2)

abbrev V := EuclideanSpace ℝ (Fin 3)

abbrev Walk (n : ℕ) := Idx n → ℝ

abbrev Gas (n : ℕ) := Idx n → V

abbrev Count (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)

abbrev Kernel := ℝ → ℝ

def energy {n : ℕ} {X : Type*} [Norm X] (v : Idx n → X) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Uniform Kac sphere, obtained by radial projection of independent normal coordinates. -/
def walkRadial {n : ℕ} (x : Walk n) : Walk n :=
  fun i => √(Count n) / √(energy x) * x i

def σ (n : ℕ) : Measure (Walk n) :=
  (Measure.pi (fun _ : Idx n => stdGaussian ℝ)).map walkRadial

def center {n : ℕ} (x : Gas n) : Gas n :=
  fun i => x i - (Count n)⁻¹ • ∑ j, x j

def gasRadial {n : ℕ} (x : Gas n) : Gas n :=
  fun i => (√(3 * Count n) / √(energy (center x))) • center x i

/-- Uniform shell with zero momentum, by orthogonal projection followed by normalization. -/
def πN (n : ℕ) : Measure (Gas n) :=
  (Measure.pi (fun _ : Idx n => stdGaussian V)).map gasRadial

def angular : Measure V := (stdGaussian V).map (fun v => ‖v‖⁻¹ • v)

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

def post (v w u : V) : V := (1 / 2 : ℝ) • (v + w + ‖v-w‖ • u)

def changePair {n : ℕ} (i j : Idx n) (v : Gas n) (u : V) : Gas n :=
  Function.update (Function.update v i (post (v i) (v j) u)) j (post (v i) (v j) (-u))

def rate (γ : ℝ) (b : Kernel) (v w u : V) : ℝ :=
  ‖v-w‖ ^ γ * b (InnerProductGeometry.angle (v-w) u)

def gasD {n : ℕ} (γ : ℝ) (b : Kernel) (F : Gas n → ℝ) : ℝ≥0∞ :=
  (∫⁻ v, ∫⁻ u, ENNReal.ofReal (rate γ b (v 0) (v 1) u) *
    diss (F (changePair 0 1 v u)) (F v) ∂angular ∂πN n) / 4

def gasGenerator {n : ℕ} (γ : ℝ) (b : Kernel) (φ : Gas n → ℝ) (v : Gas n) : ℝ :=
  (Count n - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
    ∫ u, rate γ b (v i) (v j) u * (φ (changePair i j v u) - φ v) ∂angular

def CutSolution {n : ℕ} (γ : ℝ) (b : Kernel) (F : ℝ → Gas n → ℝ) : Prop :=
  Master (πN n) (gasGenerator γ b) F ∧ Symmetric (πN n) (F 0)

/-- Pointwise in time L¹ limit of solutions with the same datum and truncated rates. -/
def LimitSolution {n : ℕ} (γ : ℝ) (b : Kernel) (F : ℝ → Gas n → ℝ) : Prop :=
  (∀ t, 0 ≤ t → Density (πN n) (F t)) ∧ Symmetric (πN n) (F 0) ∧
  ∃ G : ℕ → ℝ → Gas n → ℝ,
    (∀ m : ℕ, CutSolution γ (fun θ => min (b θ) (m : ℝ)) (G m) ∧ G m 0 = F 0) ∧
    ∀ t, 0 ≤ t → Tendsto (fun m => ∫ v, |G m t v - F t v| ∂πN n) atTop (𝓝 0)

def Angular (b : Kernel) : Prop :=
  Measurable b ∧ ∀ θ ∈ Icc (0 : ℝ) π, 0 ≤ b θ

def Lower (b : Kernel) (a m : ℝ) : Prop :=
  0 < a ∧ a ≤ π ∧ 0 < m ∧ ∀ θ ∈ Ioc 0 a, m ≤ b θ

def Upper (b : Kernel) (B : ℝ) : Prop :=
  ∀ θ ∈ Ioc (0 : ℝ) π, b θ ≤ B

def Cutoff (b : Kernel) : Prop :=
  Angular b ∧ (∃ a m, Lower b a m) ∧ ∃ B, Upper b B

def ComparableTo (b b₀ : Kernel) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) π, c * b₀ θ ≤ b θ ∧ b θ ≤ C * b₀ θ

def angularMass (b : Kernel) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (0 : ℝ) π, ENNReal.ofReal (b θ * sin θ)

/-- Angular hypotheses of the general three-dimensional particle estimates. -/
def Profile (b : Kernel) : Prop :=
  Angular b ∧ ∃ b₀ : Kernel, Angular b₀ ∧ AntitoneOn b₀ (Ioc 0 π) ∧ ComparableTo b b₀ ∧
    0 < angularMass (fun θ => b₀ θ * θ^2) ∧ angularMass (fun θ => b₀ θ * θ^2) < ∞

def GasSolution {n : ℕ} (γ : ℝ) (b : Kernel) (F : ℝ → Gas n → ℝ) : Prop :=
  (Cutoff b ∧ CutSolution γ b F) ∨ LimitSolution γ b F

def observe {n : ℕ} (l : ℝ) (v : Gas n) : Gas n :=
  fun i => if l < ‖v i‖ ^ 2 then v i else 0

/-- The slow marker is encoded by 0, disjoint from all reported velocities for l > 0. -/
def fastH {n : ℕ} (l : ℝ) (F : Gas n → ℝ) : ℝ≥0∞ :=
  InformationTheory.klDiv ((law (πN n) F).map (observe l))
    ((Measure.pi (fun _ : Idx n => stdGaussian V)).map (observe l))

def expFactor (c t : ℝ) := 2 * exp (-c*t)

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

def Sharp (k : ℝ) : Prop :=
  ∃ C M₀ h₀ : ℝ, 0 < C ∧ 0 < M₀ ∧ 0 < h₀ ∧ ∀ u M : ℝ,
    0 < u → u ≤ h₀ → M₀ ≤ M → ∀ᶠ n : ℕ in atTop, ∃ F : Walk n → ℝ,
    Density (σ n) F ∧ Symmetric (σ n) F ∧ Capped (σ n) F 2 ∧
    moment (σ n) F k ≤ M ∧ u ≤ h (σ n) F ∧
    walkD F ≤ ENNReal.ofReal (C * (u^k/M) ^ (1/(k-1)) * log (M/u))

def HardDecay (γ : ℝ) (b : Kernel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ) (K : ℝ),
    0 ≤ K → GasSolution γ b F → Capped (πN n) (F 0) K → ∀ t : ℝ, 0 < t →
    FiniteH (πN n) (F t) ∧
    h (πN n) (F t) ≤ C * (1+K) * exp (-((exp (-C*(1+K)) * t) ^ (γ/2)))

def MaxwellDecay (b : Kernel) (k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ) (K : ℝ),
    0 ≤ K → GasSolution 0 b F → Capped (πN n) (F 0) K → ∀ t : ℝ, 0 < t →
    FiniteH (πN n) (F t) ∧
    h (πN n) (F t) ≤ C * (1+K) * moment (πN n) (F 0) k * t ^ (-(k-1))

def HardPower (γ k a m : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b : Kernel, Profile b → Lower b a m →
  ∀ (n : ℕ) (F : Gas n → ℝ) (K : ℝ), 0 ≤ K →
    Density (πN n) F → Symmetric (πN n) F → Capped (πN n) F K →
    let δ := (1-γ/2)/(k-1)
    ENNReal.ofReal (exp (-C*(1+K)) * h (πN n) F ^ (1+δ) / moment (πN n) F k ^ δ) ≤
      gasD γ b F ∧
    (γ = 0 → ENNReal.ofReal (C⁻¹ * h (πN n) F ^ (1+δ) /
      ((1+K) * moment (πN n) F k) ^ δ) ≤ gasD γ b F)

def OrderLower (γ a m : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ (n : ℕ) (F : Gas n → ℝ), Density (πN n) F → Symmetric (πN n) F → Bdd (πN n) F →
      ENNReal.ofReal (c * Count n ^ (γ/2-1) * h (πN n) F) ≤ gasD γ b F

/-- Upper bound for the infimum, using arbitrary positive errors and excluding h = 0. -/
def OrderUpper (γ : ℝ) (b : Kernel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ F : Gas n → ℝ,
    Density (πN n) F ∧ Symmetric (πN n) F ∧ Bdd (πN n) F ∧ 0 < h (πN n) F ∧
    gasD γ b F ≤ ENNReal.ofReal ((C * Count n ^ (γ/2-1) + ε) * h (πN n) F)

def Creation (γ : ℝ) (b : Kernel) : Prop :=
  ∃ a T C : ℝ, 0 < a ∧ 0 < T ∧ 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ),
    GasSolution γ b F → Bdd (πN n) (F 0) → ∀ t : ℝ, 0 < t →
    (∫⁻ v, ENNReal.ofReal (exp (a * min t T * ‖v 0‖ ^ γ) * F t v) ∂πN n) ≤
      ENNReal.ofReal C

def Relaxation (γ : ℝ) (b : Kernel) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), GasSolution γ b F → FiniteH (πN n) (F 0) →
    ∀ t : ℝ, 0 ≤ t → FiniteH (πN n) (F t) ∧
    h (πN n) (F t) ≤ expFactor c t * h (πN n) (F 0)

def Average (γ a m B : ℝ) : Prop :=
  ∃ C l₀ : ℝ, ∃ n₀ : ℕ, 0 < C ∧ 0 < l₀ ∧ ∀ b : Kernel,
    Angular b → Lower b a m → Upper b B → ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F : ℝ → Gas n → ℝ), CutSolution γ b F → Bdd (πN n) (F 0) →
    (∃ d : ℝ, 0 < d ∧ ∀ᵐ v ∂πN n, d ≤ F 0 v) →
    ∀ l t : ℝ, l₀ ≤ l → 0 ≤ t →
    (∫⁻ s in Icc t (t+1), fastH l (F s)) ≤
      ENNReal.ofReal (C * l ^ (-(γ/2)) * (H (πN n) (F t)+1))

end KacRelaxation

end

section

open Real Set MeasureTheory

namespace KacRelaxation.Sphere

abbrev Edge (n : ℕ) := Σ i : Idx n, ↥(Finset.Ioi i)

variable {n : ℕ}

def radiusSq (e : Edge n) (v : Walk n) := v e.1 ^ 2 + v e.2.val ^ 2

def spin (e : Edge n) (v u : Walk n) := v e.1 * u e.2.val - v e.2.val * u e.1

def normSq (u : Walk n) := ∑ i, u i ^ 2

def circle (e : Edge n) (f : Walk n → ℝ) (v : Walk n) :=
  ∫ θ, f (turn e.1 e.2.val v θ) ∂angleLaw

end KacRelaxation.Sphere

end

section

open Real Set MeasureTheory Filter Topology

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

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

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

end

section

open MeasureTheory Real Set Filter Topology

open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

structure Part (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  bdd : Bdd μ f

def mass (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x ∂μ

/-- Basic properties of one step of a positive, mass-preserving linear evolution
on bounded nonnegative functions, formulated up to null sets. -/
structure Action (μ : Measure Ω) (P : (Ω → ℝ) → Ω → ℝ) : Prop where
  maps : ∀ f, Part μ f → Part μ (P f)
  integral : ∀ f, Part μ f → mass μ (P f) = mass μ f
  cap : ∀ f, Part μ f → ∀ b : ℝ, (∀ᵐ x ∂μ, f x ≤ b) → ∀ᵐ x ∂μ, P f x ≤ b
  scale : ∀ f, Part μ f → ∀ r : ℝ, 0 ≤ r → P (fun x => r * f x) =ᵐ[μ] fun x => r * P f x
  add : ∀ f g, Part μ f → Part μ g → P (fun x => f x + g x) =ᵐ[μ] fun x => P f x + P g x
  congr : ∀ f g, Part μ f → Part μ g → f =ᵐ[μ] g → P f =ᵐ[μ] P g

/-- Stability of a class such as the permutation-invariant functions. -/
def Stable (S : (Ω → ℝ) → Prop) : Prop :=
  ∀ f, S f → ∀ g : ℝ → ℝ, S (fun x => g (f x))

end KacRelaxation.Tightening

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Sphere

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- A bounded representative, so restriction along a lower-dimensional
sphere can be used without choosing versions on every slice. -/
structure Boxed (f : Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, f x ∈ Icc 0 B

end KacRelaxation.Sphere

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)}

/-- Coordinates retained in an orthogonal projection. -/
abbrev Data (A : Finset (Idx n)) := ↥A → ℝ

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

end

section

open Real Set MeasureTheory Filter Topology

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

end

section

open Real MeasureTheory Filter Topology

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

end

section

open Real Set MeasureTheory Filter Topology

namespace KacRelaxation.Sphere

variable {n : ℕ} {C : Calculus n} {f : Field n}

/-- Measurability of regular functions and their spatial derivatives. -/
def MeasurableFields (C : Calculus n) : Prop :=
  ∀ F, C.regular F → ∀ t : ℝ, 0 < t → Measurable (F t) ∧ Measurable (C.grad (F t))

end KacRelaxation.Sphere

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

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

end

section

open Set MeasureTheory Real Filter Topology ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation

namespace Temp

/-- Density local central limit estimate in the centered sum variable.
The positive amplitude and variance scale are fixed for a given law. -/
def LocalNormal (s : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (s n)) ∧
  (∀ n x, 0 ≤ s n x) ∧
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
    |√(Count n) * s n (Count n - z) - c * exp (-(z^2) / (b * Count n))| ≤ ε

def EnergyPDF (μ : Measure ℝ) (s : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, (Measure.pi (fun _ : Idx n => μ)).map energy = law volume (s n)

end Temp

end KacRelaxation

end

section

open Set MeasureTheory Real Filter Topology ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Temp

/-- A choice of densities of sums of squares, including their off-support values. -/
structure RadialDensities (μ : Measure ℝ) (s : ℕ → ℝ → ℝ) : Prop where
  pdf : EnergyPDF μ s
  measurable : ∀ n, Measurable (s n)
  positive : ∀ n x, 0 < x → 0 < s n x
  zero : ∀ n x, x ≤ 0 → s n x = 0
  cont : ∀ n, ContinuousOn (s n) (Ioi 0)

/-- A continuous, everywhere positive weight with an integrable Gaussian envelope. -/
structure GaussianTilt (μ : Measure ℝ) (w : ℝ → ℝ) (β : ℝ) : Prop where
  continuous : Continuous w
  positive : ∀ x, 0 < w x
  upper : ∃ C : ℝ, ∀ x, w x ≤ C
  exponent : β < 1/2
  prob : IsProbabilityMeasure μ
  formula : μ = law (stdGaussian ℝ) (fun x => exp (β*x^2) * w x)

/-- Density local central limit theorem for sums of squares of iid variables
with unit second moment and a continuous density dominated by a Gaussian. -/
def DensityCLT : Prop :=
  ∀ (μ : Measure ℝ) (w : ℝ → ℝ) (β : ℝ), GaussianTilt μ w β →
    (∫ x, x^2 ∂μ) = 1 → ∀ s, RadialDensities μ s → LocalNormal s

def normWeight (w : ℝ → ℝ) (n : ℕ) := ∫ v, ∏ i, w (v i) ∂σ n

/-- Polar disintegration at positive energy and the first-coordinate marginal.
No convergence or entropy assertion enters these identities. -/
def PolarFormula : Prop :=
  ∀ (μ : Measure ℝ) (w : ℝ → ℝ) (β : ℝ), GaussianTilt μ w β →
    ∃ s g : ℕ → ℝ → ℝ, RadialDensities μ s ∧ RadialDensities (stdGaussian ℝ) g ∧
    (∀ n, s n (Count n) = exp (β * Count n) * normWeight w n * g n (Count n)) ∧
    ∀ n (φ : ℝ → ℝ), Continuous φ →
      s (n+1) (Count (n+1)) *
        (∫ v, φ (v 0) * ((∏ i, w (v i)) / normWeight w (n+1)) ∂σ (n+1)) =
        ∫ x, φ x * s n (Count (n+1) - x^2) ∂μ

end KacRelaxation.Temp

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

/-- Two standard projection formulas for surface probability. -/
structure CollisionGeometry : Prop where
  uniform : ∀ (n : ℕ) (i j : Idx n), i ≠ j →
    ∀ g : Gas n → ℝ≥0∞, Measurable g →
    (∫⁻ x, g x ∂πN n) = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂πN n
  polar : ∀ a : V, a ≠ 0 → ∀ b, Angular b →
    (∫⁻ u, ENNReal.ofReal (b (InnerProductGeometry.angle a u)) ∂angular) = angularMass b / 2

variable {n : ℕ}

def flow (γ : ℝ) (b : Kernel) (i j : Idx n) (g : Gas n → Gas n → ℝ≥0∞) :=
  ∫⁻ v, ∫⁻ u, ENNReal.ofReal (rate γ b (v i) (v j) u) *
    g v (changePair i j v u) ∂angular ∂πN n

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Cluster

open Metric MeasureTheory.Measure Module

variable {n : ℕ}

def select (A : Finset (Idx n)) (v : Gas n) : ↥A → V := fun i => v i.val

/-- Interior regularity of orthogonal projections of the uniform centered
sphere. A density is only needed on the coordinates being retained. -/
def ProjectionLaw : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Idx n), A.card ≤ n →
    ∃ p : (↥A → V) → ℝ, ContinuousAt p 0 ∧ 0 < p 0 ∧ Integrable p volume ∧
      ∀ S, MeasurableSet S → (πN n).real (select A ⁻¹' S) = ∫ x in S, p x

end KacRelaxation.Cluster

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

def Gap (μ : Measure Ω) (P : Ω → Measure Ω) (A : ℝ) :=
  ∀ u : Ω → ℝ, Measurable u → Integrable (fun x => (u x)^2) μ →
    ENNReal.ofReal (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤ ENNReal.ofReal A *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u y-u x)^2) ∂P x ∂μ

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def pairJump (γ : ℝ) (b : Kernel) (i j : Idx n) (x : Gas n) :=
  (angular.withDensity (fun u => ENNReal.ofReal (rate γ b (x i) (x j) u))).map (changePair i j x)

/-- Every ordered pair appears with the same multiplicity. -/
def jumps (n : ℕ) (γ : ℝ) (b : Kernel) (x : Gas n) :=
  ∑ e : Equiv.Perm (Idx n), pairJump γ b (e 0) (e 1) x

end Shell

end KacRelaxation

end

section

open Set MeasureTheory Real Filter Topology

open scoped ENNReal

namespace KacRelaxation

def tripleEnergy {n : ℕ} (v : Gas n) : ℝ :=
  let m := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
  ‖v 0 - m‖^2 + ‖v 1 - m‖^2 + ‖v 2 - m‖^2

def outsideTriple (n : ℕ) : MeasurableSpace (Gas n) :=
  MeasurableSpace.comap (fun v : Gas n => fun i : {i : Idx n // 3 ≤ i.val} => v i.val)
    inferInstance

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def wedgeSq (a b c d : V) : ℝ :=
  ‖a‖^2 * ‖d‖^2 + ‖b‖^2 * ‖c‖^2 - 2 * inner ℝ a c * inner ℝ b d

/-- The square of the matrix (xi−xj)(g_i−g_k)ᵀ − (g_i−g_j)(x_i−x_k)ᵀ. -/
def minorSq (x g : Gas n) (i j k : Idx n) :=
  wedgeSq (x i - x j) (x i - x k) (g i - g j) (g i - g k)

def tripleMean (x : Gas n) : V := (1/3 : ℝ) • (x 0 + x 1 + x 2)

/-- Subtract both the mean and the radial component of the gradient.
Only the first three entries are used. -/
def angularGrad (x g : Gas n) : Gas n :=
  let p := fun i => x i - tripleMean x
  let z := fun i => g i - tripleMean g
  let d := (inner ℝ (p 0) (z 0) + inner ℝ (p 1) (z 1) + inner ℝ (p 2) (z 2)) / tripleEnergy x
  fun i => z i - d • p i

def tripleSq (g : Gas n) : ℝ := ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 + ‖g 2‖ ^ 2

def orbitSquare (x g : Gas n) : ℝ := tripleSq (angularGrad x g)

def centeredTangent (x g : Gas n) : Prop :=
  (∑ i, g i) = 0 ∧ (∑ i, inner ℝ (x i) (g i)) = 0

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def fourEnergy (x : Gas n) (j : Idx n) :=
  tripleEnergy x + 3/4 * ‖x j - tripleMean x‖^2

def blockMean (A : Finset (Idx n)) (x : Gas n) :=
  (A.card : ℝ)⁻¹ • ∑ i ∈ A, x i

def blockEnergy (A : Finset (Idx n)) (x : Gas n) :=
  ∑ i ∈ A, ‖x i - blockMean A x‖ ^ 2

def betaKernel (a b u : ℝ) := u^(a-1) * (1-u)^(b-1)

/-- Squared length fraction of an orthogonal projection of a uniform
sphere point, here on the centered coordinates in a block. -/
def BlockLaw : Prop :=
  ∀ n, 2 ≤ n → ∀ A : Finset (Idx n), A.card = (n+2)/2 →
    let a := 3*((A.card:ℝ)-1)/2
    let b := 3*(Count n - A.card)/2
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      (πN n).real {x | blockEnergy A x ≤ 3 * Count n * s} =
        (∫ u in Ioc (0:ℝ) s, betaKernel a b u) / ∫ u in Ioc (0:ℝ) 1, betaKernel a b u

def offTriple (i : Idx n) := i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def quartetCenter (j : Idx n) (x : Gas n) :=
  (1/4:ℝ) • (x 0 + x 1 + x 2 + x j)

def quartetScale (j : Idx n) (x : Gas n) := √(fourEnergy x j / 12)

def insertFour (j : Idx n) (x : Gas n) (y : Gas 2) : Gas n :=
  let T := fun i => quartetCenter j x + quartetScale j x • y i
  fun i => if i = 0 then T 0 else if i = 1 then T 1 else if i = 2 then T 2
    else if i = j then T 3 else x i

/-- Disintegration of surface measure given the coordinates outside four
specified positions. The last identity is the tower property for the
nested conditioning on exteriors of three and four positions. -/
structure QuartetLaw (j : Idx n) : Prop where
  redraw : MeasurePreserving (Function.uncurry (insertFour j)) ((πN n).prod (πN 2)) (πN n)
  tower : ∀ f : Gas n → ℝ, Integrable f (πN n) →
    ∀ᵐ x ∂πN n, (∫ y, (πN n)[f | outsideTriple n] (insertFour j x y) ∂πN 2) =
      ∫ y, f (insertFour j x y) ∂πN 2

def QuartetLaws : Prop := ∀ n, 2 ≤ n → ∀ j : Idx n, offTriple j → QuartetLaw j

end KacRelaxation

end

section

open MeasureTheory Set Real Filter Topology

open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

def distOne (μ : Measure Ω) (f g : Ω → ℝ) := ∫ x, |f x - g x| ∂μ

abbrev Flow (Ω : Type*) := ℝ → (Ω → ℝ) → Ω → ℝ

/-- Basic evolution properties on the invariant class. -/
structure Evolution (μ : Measure Ω) (S : (Ω → ℝ) → Prop) (P : Flow Ω) : Prop where
  stable : Stable S
  act : ∀ t, 0 ≤ t → Action μ (P t)
  init : ∀ f, Density μ f → S f → P 0 f =ᵐ[μ] f
  density : ∀ t, 0 ≤ t → ∀ f, Density μ f → S f → Density μ (P t f)
  symmetry : ∀ t, 0 ≤ t → ∀ f, Density μ f → S f → S (P t f)
  restart : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, Density μ f → S f →
    P (s+t) f =ᵐ[μ] P t (P s f)
  contract : ∀ t, 0 ≤ t → ∀ f g, Density μ f → S f → Density μ g → S g →
    distOne μ (P t f) (P t g) ≤ distOne μ f g

abbrev GasFlow := ∀ n : ℕ, Flow (Gas n)

end KacRelaxation.Tightening

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Triples

abbrev Field (n : ℕ) := Gas n → ℝ

abbrev Curve (n : ℕ) := ℝ → Field n

variable {n : ℕ}

def massLog (f : Field n) : Field n := fun x => f x * log (f x)

def weight (x : Gas n) : ℝ := 13 + tripleEnergy x

def stationary (w : Field n) : Curve n := fun _ => w

def logarithm (F : Curve n) : Curve n := fun t x => log (F t x)

def pairing (u v : Gas n) := ∑ i, inner ℝ (u i) (v i)

/-- A calculus on the sphere of radius sqrt(3(n+2)) in the centered subspace. The vector field is the
tangential gradient in ambient coordinates. Smoothness is needed only at
positive times. All differential identities are imposed on the shell. -/
structure Calculus (n : ℕ) where
  regular : Curve n → Prop
  dt : Curve n → Curve n
  lap : Field n → Field n
  grad : Field n → Gas n → Gas n
  heat : Field n → Curve n

def Positive (F : Curve n) :=
  ∀ t : ℝ, 0 < t → ∀ x, energy x = 3 * Count n → (∑ i, x i) = 0 → 0 < F t x

def HeatPath (C : Calculus n) (F : Curve n) : Prop :=
  C.regular F ∧ Positive F ∧ ∀ t : ℝ, 0 < t → C.dt F t =ᵐ[πN n] C.lap (F t)

structure Diffusion (C : Calculus n) : Prop where
  mul : ∀ F G, C.regular F → C.regular G → C.regular (F * G)
  sub : ∀ F G, C.regular F → C.regular G → C.regular (F - G)
  log : ∀ F, C.regular F → Positive F → C.regular (logarithm F)
  integ : ∀ F, C.regular F → ∀ t : ℝ, 0 < t → Integrable (F t) (πN n)
  dt_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (F * G) t x = C.dt F t x * G t x + F t x * C.dt G t x
  dt_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (F - G) t x = C.dt F t x - C.dt G t x
  dt_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.dt (logarithm F) t x = C.dt F t x / F t x
  grad_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.grad ((F-G) t) x = C.grad (F t) x - C.grad (G t) x
  grad_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.grad (F t) x = F t x • C.grad (logarithm F t) x
  lap_mul : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap ((F*G) t) x = C.lap (F t) x * G t x + F t x * C.lap (G t) x +
      2 * pairing (C.grad (F t) x) (C.grad (G t) x)
  lap_sub : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap ((F-G) t) x = C.lap (F t) x - C.lap (G t) x
  lap_log : ∀ F, C.regular F → Positive F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, C.lap (logarithm F t) x =
      C.lap (F t) x / F t x - energy (C.grad (logarithm F t) x)
  tangent : ∀ F, C.regular F → ∀ t : ℝ, 0 < t →
    ∀ᵐ x ∂πN n, centeredTangent x (C.grad (F t) x)
  grad_integrable : ∀ F G, C.regular F → C.regular G → ∀ t : ℝ, 0 < t →
    Integrable (fun x => F t x * energy (C.grad (G t) x)) (πN n)
  test_derivative : ∀ F w, C.regular F → C.regular (stationary w) →
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ∫ x, w x * F s x ∂πN n)
      (∫ x, w x * C.dt F t x ∂πN n) t
  green : ∀ F w, C.regular F → C.regular (stationary w) → ∀ t : ℝ, 0 < t →
    Integrable (fun x => w x * C.lap (F t) x) (πN n) ∧
    (∫ x, w x * C.lap (F t) x ∂πN n) = ∫ x, C.lap w x * F t x ∂πN n
  one : C.regular (stationary (fun _ => 1)) ∧ C.lap (fun _ => 1) =ᵐ[πN n] fun _ => 0
  size : 2 ≤ n
  affine : ∀ f g : Field n, C.regular (stationary f) → C.regular (stationary g) →
    ∀ c d : ℝ, C.regular (stationary (fun x => c*f x + d*g x)) ∧
      ∀ᵐ x ∂πN n, C.lap (fun y => c*f y + d*g y) x = c*C.lap f x + d*C.lap g x
  /-- Sum of the coordinate-square Laplacian on a centered sphere over the
  three spatial coordinates, for any zero-sum vector of coefficients. -/
  squares : ∀ a : Idx n → ℝ, (∑ i, a i) = 0 →
    let q := fun x : Gas n => ‖∑ i, a i • x i‖^2
    C.regular (stationary q) ∧ ∀ᵐ x ∂πN n,
      C.lap q x = 6 * (∑ i, (a i)^2) - 2 * (3*(Count n-1)) / (3*Count n) * q x

def logGrad (C : Calculus n) (f : Field n) := C.grad (fun x => Real.log (f x))

def cost (f g : Field n) (w : Field n) :=
  ∫ x, w x * (f x * (Real.log (f x) - Real.log (g x))) ∂πN n

def orbit (C : Calculus n) (f : Field n) (x : Gas n) :=
  f x * orbitSquare x (logGrad C f x)

def excess (C : Calculus n) (f g : Field n) (x : Gas n) :=
  f x * energy (logGrad C f x - logGrad C g x)

end KacRelaxation.Triples

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ}

/-- Pairing in the three positions. Components outside them are ignored. -/
def innerThree (g z : Gas n) :=
  inner ℝ (g 0) (z 0) + inner ℝ (g 1) (z 1) + inner ℝ (g 2) (z 2)

def vertical (x z : Gas n) := z 0 + z 1 + z 2 = 0 ∧ innerThree x z = 0

/-- Dual expression for the squared norm of the derivative on the fiber.
At radius zero the inequality multiplies the expression by zero. -/
def verticalSquare (x g : Gas n) :=
  sSup {a : ℝ | ∃ z, vertical x z ∧ a = 2 * innerThree g z - tripleSq z}

def verticalInfo (C : Calculus n) (f : Field n) (x : Gas n) :=
  f x * verticalSquare x (logGrad C f x)

/-- Basic heat regularization and its L¹ initial trace. -/
structure Trace (F : Curve n) : Prop where
  dens : ∀ t, 0 ≤ t → Density (πN n) (F t)
  cap : ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t → ∀ᵐ x ∂πN n, F t x ≤ B
  init : Tendsto (fun t => ∫ x, |F t x - F 0 x| ∂πN n) (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Smooth averaging on the sphere of the first three particles.
The representative at time zero may be any measurable version of conditional expectation. -/
structure HeatPair (C : Calculus n) (F G : Curve n) : Prop where
  path : HeatPath C F
  projected : HeatPath C G
  trace : Trace F
  traceQ : Trace G
  mean : Tendsto (fun t => H (πN n) (F t)) atTop (𝓝 0)
  cond : ∀ t, 0 ≤ t → G t =ᵐ[πN n] (πN n)[F t | outsideTriple n]
  symm : ∀ t, 0 < t → Symmetric (πN n) (F t)
  equivariant : ∀ t, 0 < t → ∀ e : Equiv.Perm (Idx n), ∀ᵐ x ∂πN n,
    logGrad C (F t) (x ∘ e) = logGrad C (F t) x ∘ e
  constant_on_fibers : ∀ t, 0 < t → ∀ᵐ x ∂πN n, ∀ z,
    vertical x z → innerThree (logGrad C (G t) x) z = 0

def Projection (n : ℕ) : Prop :=
  ∀ (f g : Field n), Density (πN n) f → Bdd (πN n) f →
    g =ᵐ[πN n] (πN n)[f | outsideTriple n] → ∀ r : ℝ → ℝ, Continuous r →
    let w := fun x => r (tripleEnergy x)
    Integrable (fun x => w x * (f x * (log (f x) - log (g x)))) (πN n) ∧
    cost f g w = (∫ x, w x * massLog f x ∂πN n) - ∫ x, w x * massLog g x ∂πN n ∧
    ((∀ u : ℝ, 0 ≤ u → 0 ≤ r u) → 0 ≤ cost f g w)

/-- Conditional Bakry–Émery inequality on spheres of dimension five,
integrated against a nonnegative function of the squared radius. -/
def OrbitLS (C : Calculus n) : Prop :=
  ∀ F G, HeatPair C F G → ∀ t, 0 < t → ∀ r : ℝ → ℝ, Continuous r →
    (∀ u, 0 ≤ u → 0 ≤ r u) →
    cost (F t) (G t) (fun x => r (tripleEnergy x)) ≤
      ∫ x, r (tripleEnergy x) * tripleEnergy x / 8 * verticalInfo C (F t) x ∂πN n

/-- Integrability on compact spheres at positive times. -/
structure Regularity (C : Calculus n) : Prop where
  minor : ∀ F, HeatPath C F → ∀ t, 0 < t → ∀ i j k,
    Integrable (fun x => F t x * minorSq x (logGrad C (F t) x) i j k) (πN n)
  orbit_int : ∀ F, HeatPath C F → ∀ t, 0 < t → ∀ r : ℝ → ℝ, Continuous r →
    Integrable (fun x => r (tripleEnergy x) * orbit C (F t) x) (πN n)
  extra : ∀ F G, HeatPair C F G → ∀ t, 0 < t →
    Integrable (fun x => weight x * excess C (F t) (G t) x) (πN n)

def Inputs : Prop :=
  ∀ n, 2 ≤ n → Projection n ∧ ∃ C : Calculus n,
    Diffusion C ∧ Regularity C ∧ OrbitLS C ∧
    ∀ f : Field n, Density (πN n) f → Symmetric (πN n) f → Bdd (πN n) f →
      C.heat f 0 = f ∧ ∃ G, HeatPair C (C.heat f) G

end KacRelaxation.Triples

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open InnerProductGeometry

/-- A continuous even function of the dot product. It is nonzero at
an interior angle even if the original kernel vanishes at the poles. -/
def EvenProfile (b : Kernel) : Prop :=
  ∃ d : ℝ → ℝ, Continuous d ∧ (∀ x, d (-x) = d x) ∧ (∀ x, 0 ≤ d x) ∧
    (∃ x ∈ Ioo (-1:ℝ) 1, 0 < d x) ∧ ∀ θ ∈ Icc 0 π, b θ = d (cos θ)

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- Fixed-N Poincaré inequality for continuous even nonzero angular
densities. A step of the paper (Lemma 4.7) that is assumed here. See also Carlen, Carvalho
and Loss, Theorem 1.2. Normalizing the angular measure, rescaling the energy from
N to 3N and counting repeated pairs all change the free constant A. -/
def ContinuousGap : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ b : Kernel, EvenProfile b → ∀ n : ℕ, n ≤ 2 →
    ∃ A : ℝ, 0 < A ∧ Gap (πN n) (jumps n γ b) A

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

abbrev Op := V →L[ℝ] V

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open Metric

/-- K. Rogers, Sharp van der Corput estimates and minimal divided differences,
Lemma 1. Analytic functions on a bounded interval, threshold r^k.
The endpoints have Lebesgue measure zero. The constant absorbs d^(-1/k). -/
def IntervalSublevel : Prop :=
  ∀ k : ℕ, 0 < k → ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → ∀ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) →
    (∀ t ∈ closedBall (0:ℝ) δ, d ≤ |iteratedDeriv k g t|) →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    volume ({t | |g t| < r^k} ∩ closedBall (0:ℝ) δ) ≤ ENNReal.ofReal (C*r)

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- Cylindrical cell decomposition for restricted real analytic graphs.
Enclose the two compact sets in coordinate boxes. Order the coordinates
as parameter, value, variable. Cells have connected or empty fibers over
each (parameter,value). No regularity of the two compact sets is needed. -/
def FiberCells : Prop :=
  ∀ {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (g : P × H → H),
    (∀ p, AnalyticAt ℝ g p) → ∀ K : Set P, IsCompact K → ∀ T : Set H, IsCompact T →
    ∃ N : ℕ, ∀ p ∈ K, ∃ U : Fin N → Set H, (∀ i, MeasurableSet (U i)) ∧
      T ⊆ ⋃ i, U i ∧ ∀ i z, IsPreconnected (U i ∩ {t | g (p,t) = z})

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def skewMap : Op →ₗ[ℝ] Op :=
  (LinearMap.id : Op →ₗ[ℝ] Op) - (starL' ℝ (A := Op)).toContinuousLinearMap.toLinearMap

/-- Normalized Haar measure on SO(3) in rotation-vector coordinates.
The value of sinc at zero implements the continuous extension. -/
def axisMeasure : Measure V :=
  (volume.restrict (Metric.closedBall (0:V) π)).withDensity (fun v =>
    ENNReal.ofReal ((Real.sinc (‖v‖ / 2))^2 / (8 * π^2)))

/-- Classical axis-angle integration formula. J identifies a rotation
vector with its skew generator. Haar rotation sends every fixed direction
to the uniform direction. -/
def AxisAngleFormula : Prop :=
  ∃ J : V ≃ₗ[ℝ] LinearMap.range skewMap, ∀ v : V, ∀ g : V → ℝ≥0∞, Measurable g →
    (∫⁻ w, g (NormedSpace.exp (J w : Op) v) ∂axisMeasure) =
      ∫⁻ u, g (‖v‖ • u) ∂angular

end Shell

end KacRelaxation

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def scale (v : Gas n) := √(tripleEnergy v / 9)

def redraw (v : Gas n) (y : Gas 1) : Gas n :=
  let T := fun i => tripleMean v + scale v • y i
  fun i => if i = 0 then T 0 else if i = 1 then T 1 else if i = 2 then T 2 else v i

def average (f : Gas n → ℝ) (v : Gas n) := ∫ y, f (redraw v y) ∂πN 1

/-- Disintegration of the uniform sphere on fixing all coordinates
after the first three. -/
def TripleLaw : Prop :=
  ∀ n, 2 ≤ n → ∀ g : Gas n → ℝ, Measurable g → Integrable g (πN n) →
    (πN n)[g | outsideTriple n] =ᵐ[πN n] average g

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- Projection to the first velocity of a translated and scaled three-particle
shell. The square root is zero outside the ball of radius R. -/
def velocityDensity (m : V) (R : ℝ) (w : V) :=
  4 / (π ^ 2 * R ^ 3) * √(1 - ‖w-m‖^2 / R^2)

/-- Classical marginal formula for uniform surface measure on the five-sphere.
The coordinate projection on the zero-momentum plane has scale √(2/3). -/
def VelocityLaw : Prop :=
  ∀ (m : V) (E : ℝ), 0 < E → ∀ (g : V → ℝ) (M : ℝ), Boxed g M →
    Integrable g volume →
    (∫ y, g (m + √(E/9) • y 0) ∂πN 1) =
      ∫ w, g w * velocityDensity m (√(2 * E / 3)) w

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

/-- Complement coordinates numbered with the first triple in place. -/
structure Frame (A : Finset (Idx n)) (k : ℕ) where
  inc : Idx k ↪ Idx n
  back : Idx n → Idx k
  outside : ∀ i, inc i ∉ A
  left : ∀ i, back (inc i) = i
  right : ∀ j, j ∉ A → inc (back j) = j
  size : k + 2 + A.card = n + 2
  start : inc 0 = 0 ∧ inc 1 = 1 ∧ inc 2 = 2

variable {k : ℕ} {r : Frame A k}

abbrev Data (A : Finset (Idx n)) := ↥A → V

def observed (a : Data A) := ∑ i, ‖a i‖ ^ 2

def offset (k : ℕ) (a : Data A) := -((Count k)⁻¹ • ∑ i, a i)

def used (k : ℕ) (a : Data A) := observed a + ‖∑ i, a i‖ ^ 2 / Count k

def variance (k : ℕ) (a : Data A) := (3 * Count n - used k a) / (3 * Count k)

def fill (r : Frame A k) (a : Data A) (y : Gas k) : Gas n :=
  fun i => if h : i ∈ A then a ⟨i,h⟩ else offset k a + √(variance k a) • y (r.back i)

def avg (r : Frame A k) (g : Gas n → ℝ) (a : Data A) :=
  ∫ y, g (fill r a y) ∂πN k

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

variable {ν : Measure (Data A)}

def dim (n : ℕ) := 3 * (Count n - 1)

def base (N M m : ℝ) :=
  log (Real.Gamma (3 * (N - 1) / 2)) - log (Real.Gamma ((3 * (N - 1) - m) / 2)) -
    m / 2 * log (π * (3 * N)) + 3 / 2 * log (N / M)

def logRef (k : ℕ) (a : Data A) :=
  base (Count n) (Count k) (3 * A.card) +
    (dim n - 3 * A.card - 2) / 2 * log (1 - used k a / (3 * Count n))

def reference (k : ℕ) (a : Data A) :=
  if used k a < 3 * Count n then exp (logRef k a) else 0

/-- Disintegration of surface probability with fixed momentum and energy.
The base variables are the velocities in A, in ordinary Lebesgue measure. -/
structure Polar (r : Frame A k) (ν : Measure (Data A)) : Prop where
  probability : IsProbabilityMeasure ν
  law : ν = volume.withDensity (fun a => ENNReal.ofReal (reference k a))
  formula : ∀ g : Gas n → ℝ, Measurable g → Integrable g (πN n) →
    Integrable (avg r g) ν ∧ (∫ v, g v ∂πN n) = ∫ a, avg r g a ∂ν

def ProjectionLaw : Prop :=
  ∀ {n k : ℕ} {A : Finset (Idx n)}, 2 ≤ k → ∀ r : Frame A k, ∃ ν, Polar r ν

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def cube {I : Type} (R : ℝ) : Set (I → V) := {x | ∀ i, ‖x i‖ ≤ R}

/-- Chain rule for Lebesgue densities on a box, for a density between two
strictly positive constants there and extended by zero outside. -/
def ChainRule : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (R : ℝ), 0 < R →
    ∀ (u : (I → V) → ℝ), Measurable u → Integrable u volume →
    (∃ b B : ℝ, 0 < b ∧ ∀ x ∈ cube R, u x ∈ Icc b B) →
    (∀ x ∉ cube R, u x = 0) →
    ∃ q : I → (I → V) → ℝ, (∀ i, Measurable (q i)) ∧ (∀ i x, 0 ≤ q i x) ∧
      (∃ M, ∀ i x, q i x ≤ M) ∧
      (∀ i x, Integrable (fun t : V => q i (Function.update x i t)) volume ∧
        (∫ t : V, q i (Function.update x i t)) ≤ 1) ∧
      (∀ᵐ x ∂volume, u x = (∫ y, u y) * ∏ i, q i x)

end KacRelaxation.Peel

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation

/-- Hypotheses of the static estimates of Section 4. The field `spectral` is a step of the paper,
Lemma 4.7. The others are outside facts on surface measure, heat flow or analytic maps. -/
structure GasInputs : Prop where
  heat : Triples.Inputs
  blocks : BlockLaw
  quartets : QuartetLaws
  collision : CollisionGeometry
  spectral : Shell.ContinuousGap
  interval : Shell.IntervalSublevel
  cells : Shell.FiberCells
  angle : Shell.AxisAngleFormula
  velocity : Peel.VelocityLaw
  triple : Peel.TripleLaw
  chain : Peel.ChainRule
  projection : Peel.ProjectionLaw

end KacRelaxation

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L : ℝ} {ν : Measure V} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞}

abbrev normal : Measure V := stdGaussian V

def slow (l : ℝ) : Set V := {x | ‖x‖^2 ≤ l}

/-- The velocity law of a particle that is known to be slow. -/
def slowLaw (l : ℝ) : Measure V := normal[|slow l]

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L : ℝ} {G ψ w : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {I J : Finset (Idx n)}

abbrev free (n : ℕ) : Measure (Gas n) := Measure.pi fun _ : Idx n => normal

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ S₀ : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j p q : Idx n}

/-- A collision with a uniform direction keeps the law of independent normal velocities. -/
def FreeCollision : Prop :=
  ∀ (n : ℕ) (i j : Idx n), i ≠ j → ∀ g : Gas n → ℝ≥0∞, Measurable g →
    (∫⁻ x, g x ∂free n) = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂free n

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {δ γ d B : ℝ} {b : Kernel} {i j : Idx n} {f : Gas n → ℝ}

/-- For independent normal velocities the direction of the centred vector is independent of the
momentum and of the energy. -/
def Direction : Prop :=
  ∀ (n : ℕ) (Φ : Gas n → V × ℝ → ℝ≥0∞), Measurable (Function.uncurry Φ) →
    (∫⁻ x, Φ (gasRadial x) (∑ i, x i,energy x) ∂free n) =
      ∫⁻ v, ∫⁻ y, Φ v (∑ i, y i,energy y) ∂free n ∂πN n

/-- A thin shell around the sphere with momentum zero and energy 3N. -/
def shell (n : ℕ) (δ : ℝ) : Set (Gas n) := {x | ‖∑ i, x i‖ < δ ∧ |energy x - 3*Count n| < δ}

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ : ℝ} {K : ℝ≥0∞}

/-- Local limit bounds, a step of the paper (proof of Lemma 5.9) that is assumed here. The laws are the
normal law and the normal law of a velocity with energy at most 8. The pair of the sum of the velocities
and the sum of the energies of k independent copies has a density of at most C/k², and for the normal law with k = N
the density at (0,3N) is at least c/N². -/
structure LocalLimit : Prop where
  upper : ∀ μ : Measure V, (μ = normal ∨ μ = slowLaw 8) → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ (a : V) (e δ : ℝ), 0 < δ →
    (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - a‖ < δ ∧ |∑ i, ‖x i‖^2 - e| < δ} ≤
      ENNReal.ofReal (C*δ^4/(k:ℝ)^2)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ENNReal.ofReal (c*δ^4/(Count n)^2) ≤ free n (shell n δ)

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory ProbabilityTheory Filter Topology InnerProductGeometry

open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {γ : ℝ} {b : Kernel}

/-- Hypotheses of the estimate of the fast data. `localLimit` is a step of the paper, see there. -/
structure FastInputs : Prop where
  geometry : CollisionGeometry
  free : FreeCollision
  direction : Direction
  localLimit : LocalLimit

end KacRelaxation.Fast

end

section

open Real Set MeasureTheory

open scoped ENNReal

namespace KacRelaxation.Tell

open Peel

variable {n k : ℕ} {a C : ℝ} {T : Finset (Idx n)} {r : Frame T k}

/-- Stirling's formula for the Gamma function, as two bounds. -/
def Stirling : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (x-1/2)*log x - x - C ≤ log (Real.Gamma x) ∧ log (Real.Gamma x) ≤ (x-1/2)*log x - x + C

end KacRelaxation.Tell

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Tell

open Peel Fast

variable {n : ℕ} {a s C : ℝ}

/-- Two Gaussian integrals: the mass and the energy of the normal law in three dimensions, weighted
with the exponential of a multiple of the energy. -/
def NormalTilt : Prop :=
  ∀ a : ℝ, -1/2 < a → Integrable (fun v : V => exp (-a*‖v‖^2)) normal ∧
    Integrable (fun v : V => exp (-a*‖v‖^2)*‖v‖^2) normal ∧
    (∫ v, exp (-a*‖v‖^2) ∂normal) = (1+2*a)^(-(3/2):ℝ) ∧
    (∫ v, exp (-a*‖v‖^2)*‖v‖^2 ∂normal) = 3/(1+2*a)*(1+2*a)^(-(3/2):ℝ)

end KacRelaxation.Tell

end

section

open Real Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace KacRelaxation.Tell

open Peel Fast

variable {n k : ℕ} {a B : ℝ} {T : Finset (Idx n)} {r : Frame T k} {ν : Measure (Data T)}

def gauss (v : V) : ℝ := (2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)

/-- The density of the standard normal law in three dimensions. -/
def NormalDensity : Prop := normal = volume.withDensity fun v => ENNReal.ofReal (gauss v)

end KacRelaxation.Tell

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening

variable {n : ℕ} {γ a m B : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- The Markov semigroup of the master equation with bounded collision rates (textbook statement for
bounded generators), on the symmetric densities. -/
def BoundedSemigroup : Prop :=
  ∀ (γ : ℝ) (b : Kernel), 0 ≤ γ → Cutoff b → ∃ P : GasFlow, ∀ n,
    Evolution (πN n) (Symmetric (πN n)) (P n) ∧
    ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)

end KacRelaxation.Relax

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Relax

open Fast Tightening

open Sphere (Boxed)

variable {n : ℕ} {γ a m B d : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- Hypotheses of exponential relaxation, without the uniform gap. `gas` and `fast` contain two steps of the paper. -/
structure RelaxInputs : Prop where
  gas : GasInputs
  fast : FastInputs
  tilt : Tell.NormalTilt
  density : Tell.NormalDensity
  stirling : Tell.Stirling
  semigroup : BoundedSemigroup

end KacRelaxation.Relax

end

section

open Real Set MeasureTheory Filter Topology

open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening Shell

variable {n : ℕ} {γ a m B d Δ : ℝ} {b : Kernel} {i j : Idx n} {u : Gas n → ℝ}

def square₂ (u : Gas n → ℝ) (v w : Gas n) : ℝ := (u v-u w)^2

/-- Quadratic form of the collisions, up to a constant factor. -/
def form (γ : ℝ) (b : Kernel) (u : Gas n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Count n-1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, flow γ b i j (fun v w => ENNReal.ofReal (square₂ u v w))

/-- The spectral gap of Carlen, Carvalho and Loss (Theorem 1.2), uniform in the number of particles,
for angular functions that are continuous and even functions of the cosine and not zero. The energy 3N
in place of N and the normalization of the rates change only the constant. -/
def UniformGap : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b : Kernel, EvenProfile b → ∃ Δ : ℝ, 0 < Δ ∧ ∀ (n : ℕ) (u : Gas n → ℝ),
    Measurable u → (∃ B, ∀ v, |u v| ≤ B) → Symmetric (πN n) u → (∫ v, u v ∂πN n) = 0 →
    ENNReal.ofReal (Δ*∫ v, u v^2 ∂πN n) ≤ form γ b u

end KacRelaxation.Relax

end

namespace KacRelaxation.Sphere

/-- Theorem 2.1. For N ≥ 3, K ≥ 0 and L ≥ 8. -/
theorem walk_linear (hi : WalkInputs) : WalkLinear := by
  sorry

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Corollary 2.2. For real k > 1, N ≥ 2 and K ≥ 0. -/
theorem walk_power (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkPower k := by
  sorry

end KacRelaxation.Sphere

namespace KacRelaxation.Sphere

/-- Theorem 2.3. For real k > 1, N ≥ 2 and every t > 0, along integral solutions of the walk. -/
theorem walk_relaxation (hi : WalkInputs) {k : ℝ} (hk : 1 < k) : WalkDecay k := by
  sorry

end KacRelaxation.Sphere

namespace KacRelaxation

/-- Theorem 3.1. For real k > 1 and all sufficiently large N. -/
theorem power_is_sharp (clt : Temp.DensityCLT) (polar : Temp.PolarFormula) :
    ∀ k : ℝ, 1 < k → Sharp k := by
  sorry

end KacRelaxation

namespace KacRelaxation.Cluster

/-- Theorem 4.3, upper bound with fewer inputs. For every γ ≥ 0, integrable b, N ≥ 3 and every positive error. -/
theorem order_upper (h : CollisionGeometry) (hp : ProjectionLaw)
    {γ : ℝ} {b : Kernel} (hγ : 0 ≤ γ) (hb : Profile b) (hfin : angularMass b < ∞) :
    OrderUpper γ b := by
  sorry

end KacRelaxation.Cluster

namespace KacRelaxation

/-- Theorem 4.3. The lower estimate starts at N = 2. The upper estimate on the infimum takes N ≥ 3 and any positive error. -/
theorem gas_order (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (h : CollisionGeometry) (ccl : Shell.ContinuousGap) (interval : Shell.IntervalSublevel)
    (cells : Shell.FiberCells) (angle : Shell.AxisAngleFormula) (hp : Cluster.ProjectionLaw) :
    (∀ γ a m, 0 ≤ γ → γ ≤ 1 → OrderLower γ a m) ∧
    (∀ γ b, 0 ≤ γ → γ ≤ 1 → Profile b → angularMass b < ∞ → OrderUpper γ b) := by
  sorry

end KacRelaxation

namespace KacRelaxation

/-- Theorem 4.1, hard potentials. For 0 < γ ≤ 1, with or without cut-off. -/
theorem gas_hard (h : GasInputs) (γ : ℝ) (b : Kernel) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Profile b) : HardDecay γ b := by
  sorry

end KacRelaxation

namespace KacRelaxation

/-- Theorem 4.1, Maxwell molecules. For γ = 0 and real k ≥ 2, with or without cut-off. -/
theorem gas_maxwell (h : GasInputs) (b : Kernel) (hb : Profile b) (k : ℝ) (hk : 2 ≤ k) :
    MaxwellDecay b k := by
  sorry

end KacRelaxation

namespace KacRelaxation

/-- Theorem 4.2. The constant depends only on k, γ and the lower bound of b near zero. -/
theorem gas_power (h : GasInputs) (γ k a m : ℝ) (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hk : 1 < k) :
    HardPower γ k a m := by
  sorry

end KacRelaxation

namespace KacRelaxation

/-- Theorem 4.12. With or without cut-off. The only input is the geometry of one collision. -/
theorem gas_creation (h : CollisionGeometry) (γ : ℝ) (b : Kernel) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Profile b ∨ Cutoff b) : Creation γ b := by
  sorry

end KacRelaxation

namespace KacRelaxation.Fast

variable {γ a m U : ℝ}

/-- Corollary 5.7. The constants depend only on γ and the bounds of b. -/
theorem fast_information (inp : FastInputs) (hγ : 0 < γ) (hg : γ ≤ 1) : Average γ a m U := by
  sorry

end KacRelaxation.Fast

namespace KacRelaxation.Relax

variable {γ : ℝ} {b : Kernel}

/-- Theorem 5.1. Exponential relaxation without chaos, for hard potentials with cut-off and all N ≥ 2. -/
theorem exponential_relaxation (inp : RelaxInputs) (gap : UniformGap) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Cutoff b) : ∃ c : ℝ, 0 < c ∧ Relaxation γ b c := by
  sorry

end KacRelaxation.Relax

end
