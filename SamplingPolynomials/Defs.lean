/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions of the paper

J. Ortega-Cerdà, *Sampling and interpolating sequences in finite dimensional spaces*, European
Congress of Mathematics (2018), 373–387 (MR3887776). Page numbers are those of the proceedings.

## Conventions

* A family `𝒵` is a function `Z : ℕ → Finset ℂ`; `Z n` is the `n`-th generation `𝒵(n)`.
* The definitions of the paper have the factor `1 / n`, so they are read for `n ≥ 1`.
* `μ ≤ c dS` for measures is the order of Mathlib. The inequalities `liminf μₙ ≥ μ` and
  `limsup μₙ ≤ μ` are weak: they are tested on nonnegative (bounded) continuous functions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-! ## The spaces `Hₙ` (p. 374) -/

/-- The measure `dS(z) = dm(z) / (π (1 + |z|²)²)`, p. 374. -/
def sphereMeasure : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2))

/-- The square of the norm (1.1): `‖p‖ₙ² = ∫ |p(z)|² / (1 + |z|²)ⁿ dS(z)`. -/
def normSq (n : ℕ) (p : ℂ[X]) : ℝ :=
  ∫ z, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure

/-- The reproducing kernel `Kₙ(z, w) = (n + 1) (1 + z w̄)ⁿ`, p. 376. -/
def bergmanKernel (n : ℕ) (z w : ℂ) : ℂ := (n + 1) * (1 + z * conj w) ^ n

/-- The normalized reproducing kernel `κ_w(z) = √(n + 1) (1 + z w̄)ⁿ / (1 + |w|²)^(n/2)`, p. 376. -/
def normalizedKernel (n : ℕ) (w z : ℂ) : ℂ :=
  √(n + 1) * (1 + z * conj w) ^ n / (√(1 + ‖w‖ ^ 2) ^ n : ℝ)

/-- The scalar product of `Hₙ`, for functions on the plane. -/
def scalarProduct (n : ℕ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z, f z * conj (g z) / ((1 + ‖z‖ ^ 2) ^ n : ℝ) ∂sphereMeasure

/-- The chordal distance `d(z, w) = |z - w| / (√(1 + |z|²) √(1 + |w|²))`, p. 376. -/
def chord (z w : ℂ) : ℝ := ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))

/-- The disc `D(z, ρ)` of the chordal distance, p. 380. -/
def chordDisc (z : ℂ) (ρ : ℝ) : Set ℂ := {w | chord w z < ρ}

/-! ## Sampling and interpolating families (p. 375) -/

/-- The inequalities of Definition 1.1 for one generation `Λ` of points, with the constant `C`. -/
def IsSamplingAt (C : ℝ) (n : ℕ) (Λ : Finset ℂ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ n →
    C⁻¹ / n * ∑ z ∈ Λ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ normSq n p ∧
      normSq n p ≤ C / n * ∑ z ∈ Λ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n

/-- Sampling families (Definition 1.1). -/
def IsSampling (Z : ℕ → Finset ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → IsSamplingAt C n (Z n)

/-- The inequalities of Definition 1.2 for one generation `Λ` of points, with the constant `C`. -/
def IsInterpolatingAt (C : ℝ) (n : ℕ) (Λ : Finset ℂ) : Prop :=
  ∀ a : ℂ → ℂ, C⁻¹ / n * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      ∫ z, ‖∑ w ∈ Λ, a w * (1 + conj w * z) ^ n / (√(1 + ‖w‖ ^ 2) ^ n : ℝ)‖ ^ 2 /
        (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ∧
    ∫ z, ‖∑ w ∈ Λ, a w * (1 + conj w * z) ^ n / (√(1 + ‖w‖ ^ 2) ^ n : ℝ)‖ ^ 2 /
        (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ C / n * ∑ w ∈ Λ, ‖a w‖ ^ 2

/-- Interpolating families (Definition 1.2). -/
def IsInterpolating (Z : ℕ → Finset ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → IsInterpolatingAt C n (Z n)

/-- The reformulation of the interpolation property on p. 375: arbitrary values can be
interpolated with control of the norm. -/
def SolvesInterpolationAt (C : ℝ) (n : ℕ) (Λ : Finset ℂ) : Prop :=
  ∀ v : ℂ → ℂ, ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z ∈ Λ, p.eval z = v z) ∧
    normSq n p ≤ C / n * ∑ z ∈ Λ, ‖v z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n

/-- Uniform separation (p. 376): `|⟨κ_z, κ_w⟩| < 1 - δ` for different points of a generation. -/
def IsUniformlySeparated (Z : ℕ → Finset ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w →
    ‖scalarProduct n (normalizedKernel n z) (normalizedKernel n w)‖ < 1 - δ

/-! ## Measures and transport (p. 377) -/

section Measure

variable {X : Type*} [MeasurableSpace X]

/-- The measure `c⁻¹ ∑_{z ∈ Λ} δ_z`. -/
def pointMeasure (c : ℕ) (Λ : Finset X) : Measure X := (c : ℝ≥0∞)⁻¹ • ∑ z ∈ Λ, Measure.dirac z

/-- The Kantorovich–Wasserstein distance `W(μ, ν)` for the distance `d`: the infimum of
`∬ d(x, y) dρ(x, y)` over the measures `ρ` with marginals `μ` and `ν`. -/
def wasserstein (d : X → X → ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ρ : Measure (X × X)) (_ : ρ.map Prod.fst = μ) (_ : ρ.map Prod.snd = ν),
    ∫⁻ p, ENNReal.ofReal (d p.1 p.2) ∂ρ

/-- The distance `W̃(μ, ν)` of (2.2): the infimum of `∬ d(x, y) d|ρ|(x, y)` over the complex
measures `ρ` with marginals `μ` and `ν`. -/
def complexWasserstein (d : X → X → ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ρ : ComplexMeasure (X × X))
    (_ : ∀ A, MeasurableSet A → ρ (A ×ˢ univ) = ((μ.real A : ℝ) : ℂ))
    (_ : ∀ A, MeasurableSet A → ρ (univ ×ˢ A) = ((ν.real A : ℝ) : ℂ)),
    ∫⁻ p, ENNReal.ofReal (d p.1 p.2) ∂ρ.variation

variable [TopologicalSpace X]

/-- `liminf μₙ ≥ μ`: `∫ h dμ ≤ liminf ∫ h dμₙ` for every nonnegative continuous `h`. -/
def LiminfGE (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ h : X → ℝ≥0, Continuous h → ∫⁻ x, h x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, h x ∂μs n) atTop

/-- `limsup μₙ ≤ μ`: `limsup ∫ h dμₙ ≤ ∫ h dμ` for every nonnegative bounded continuous `h`. -/
def LimsupLE (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ h : X → ℝ≥0, Continuous h → (∃ B, ∀ x, h x ≤ B) →
    limsup (fun n ↦ ∫⁻ x, h x ∂μs n) atTop ≤ ∫⁻ x, h x ∂μ

end Measure

/-! ## Density (p. 380) -/

/-- The quotient `sup_z #(Λ ∩ D(z, ρ)) / ((n + 1) S(D(z, ρ)))`. -/
def discrepancy (n : ℕ) (Λ : Finset ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ z : ℂ, ((Λ : Set ℂ) ∩ chordDisc z ρ).encard / ((n + 1) * sphereMeasure (chordDisc z ρ))

/-- The upper Beurling–Nyquist density `D⁺(𝒵)`, p. 380. The paper prints the two upper limits in
the other order; see `NOTEBOOK.md`. -/
def upperDensity (Z : ℕ → Finset ℂ) : ℝ≥0∞ :=
  limsup (fun R : ℝ ↦ limsup (fun n : ℕ ↦ discrepancy n (Z n) (R / √n)) atTop) atTop

/-- The smallest quotient between the number of points of `Λ` in a disc of radius `ρ` and
`(n + 1) S(D(z, ρ))`. -/
def lowerDiscrepancy (n : ℕ) (Λ : Finset ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨅ z : ℂ, (((Λ : Set ℂ) ∩ chordDisc z ρ).encard : ℝ≥0∞) / ((n + 1) * sphereMeasure (chordDisc z ρ))

/-- The lower Beurling–Nyquist density `D⁻(Z)`, the analogue for sampling of `D⁺(Z)`. -/
def lowerDensity (Z : ℕ → Finset ℂ) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ liminf (fun n : ℕ ↦ lowerDiscrepancy n (Z n) (R / √n)) atTop) atTop

/-! ## The circle (Section 3) -/

/-- The normalized Lebesgue measure `ν` on the circle `𝕋`. -/
def circleMeasure : Measure Circle :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Ioc 0 (2 * Real.pi))).map Circle.exp

/-- The inequalities of Definition 3.1 for one generation of points. -/
def IsCircleSamplingAt (C : ℝ) (n : ℕ) (Λ : Finset Circle) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ n →
    C⁻¹ / n * ∑ z ∈ Λ, ‖p.eval (z : ℂ)‖ ^ 2 ≤
      ∫ θ in (0)..(2 * Real.pi), ‖p.eval (Circle.exp θ : ℂ)‖ ^ 2 ∧
    ∫ θ in (0)..(2 * Real.pi), ‖p.eval (Circle.exp θ : ℂ)‖ ^ 2 ≤
      C / n * ∑ z ∈ Λ, ‖p.eval (z : ℂ)‖ ^ 2

/-- Sampling families for `H_𝕋` (Definition 3.1). -/
def IsCircleSampling (Z : ℕ → Finset Circle) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → IsCircleSamplingAt C n (Z n)

/-- The normalized kernel `(1 - (w̄ z)^(n+1)) / (√(n + 1) (1 - w̄ z))` of Definition 3.2. (For
`z = w` the value in Lean is `0`; the definitions only use its integrals.) -/
def circleKernel (n : ℕ) (w z : Circle) : ℂ :=
  (1 - (conj (w : ℂ) * z) ^ (n + 1)) / (√(n + 1) * (1 - conj (w : ℂ) * z))

/-- The inequalities of Definition 3.2 for one generation of points. -/
def IsCircleInterpolatingAt (C : ℝ) (n : ℕ) (Λ : Finset Circle) : Prop :=
  ∀ a : Circle → ℂ, C⁻¹ * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      ∫ θ in (0)..(2 * Real.pi), ‖∑ w ∈ Λ, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 ∧
    ∫ θ in (0)..(2 * Real.pi), ‖∑ w ∈ Λ, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 ≤
      C * ∑ w ∈ Λ, ‖a w‖ ^ 2

/-- Interpolating families for `H_𝕋` (Definition 3.2). -/
def IsCircleInterpolating (Z : ℕ → Finset Circle) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → IsCircleInterpolatingAt C n (Z n)

open Classical in
/-- The `(n + 1)`-th roots of unity (p. 383). -/
def rootsFamily (n : ℕ) : Finset Circle :=
  Finset.univ.image fun j : Fin (n + 1) ↦ Circle.exp (2 * Real.pi * j / (n + 1))

end SamplingPolynomials
