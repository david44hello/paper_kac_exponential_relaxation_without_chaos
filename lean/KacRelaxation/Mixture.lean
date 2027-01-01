-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation

/-- The three parameters of the two-temperature Gaussian mixture. -/
structure Temp where
  δ : ℝ
  a : ℝ
  T : ℝ
  hot : 0 < δ
  small : δ ≤ 1 / 2
  cold : 1 / 2 ≤ a
  cool : a ≤ 1
  large : 2 ≤ T
  unit : (1-δ)*a + δ*T = 1

namespace Temp

def A (p : Temp) := (1-p.δ) / √p.a
def d (p : Temp) := p.δ / √p.T
def B (p : Temp) := 1/(2*p.a) - 1/(2*p.T)
def α (p : Temp) := 1/2 - 1/(2*p.T)

/-- Divide the mixture density by the standard Gaussian, then strip off the
factor exp(α x²), constant in product on each energy sphere. -/
def w (p : Temp) (x : ℝ) := p.A * exp (-p.B * x^2) + p.d
def posterior (p : Temp) (x : ℝ) := p.d / p.w x
def raw (p : Temp) {n : ℕ} (v : Walk n) := ∏ i, p.w (v i)
def Z (p : Temp) (n : ℕ) := ∫ v, p.raw v ∂σ n
def F (p : Temp) (n : ℕ) (v : Walk n) := p.raw v / p.Z n
def L (p : Temp) := log (p.T / p.δ)

def normal (s : ℝ) : Measure ℝ := (stdGaussian ℝ).map (fun x => √s * x)
def mix (p : Temp) : Measure ℝ :=
  ENNReal.ofReal (1-p.δ) • normal p.a + ENNReal.ofReal p.δ • normal p.T

/-- Density local central limit estimate in the centered sum variable.
The positive amplitude and variance scale are fixed for a given law. -/
def LocalNormal (s : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (s n)) ∧
  (∀ n x, 0 ≤ s n x) ∧
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
    |√(Count n) * s n (Count n - z) - c * exp (-(z^2) / (b * Count n))| ≤ ε

def ratio (s : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  s n (Count (n+1) - x^2) / s (n+1) (Count (n+1))

/-- Coarea identities on a round sphere for the product of the mixture.
The two energy densities are those of the mixture and the reference normal. -/
def Coarea (p : Temp) (s g : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, p.Z n = exp (-p.α * Count n) * (s n (Count n) / g n (Count n))) ∧
  ∀ n (φ : ℝ → ℝ), Continuous φ →
    (∫ v, φ (v 0) * p.F (n+1) v ∂σ (n+1)) =
    ∫ x, φ x * ratio s n x ∂p.mix

/-- Outside ingredients, kept distinct from convergence of conditioned observables. -/
def LocalInputs : Prop :=
  ∀ p : Temp, ∃ s g : ℕ → ℝ → ℝ,
    EnergyPDF p.mix s ∧ EnergyPDF (stdGaussian ℝ) g ∧
    LocalNormal s ∧ LocalNormal g ∧ p.Coarea s g

def Converges (p : Temp) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ → Integrable φ p.mix →
    Tendsto (fun n => ∫ v, φ (v 0) * p.F n v ∂σ n) atTop (𝓝 (∫ x, φ x ∂p.mix))

def ZLimit (p : Temp) : Prop :=
  Tendsto (fun n => log (p.Z n) / Count n) atTop (𝓝 (-p.α))

end Temp
end KacRelaxation
