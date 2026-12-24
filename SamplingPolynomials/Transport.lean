/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Chordal

/-!
# The Kantorovich–Wasserstein distance (p. 377)

The equality `W = W̃` of (2.2), the duality of Kantorovich and Rubinstein, transport plans of the
form `∑ δ_a × w_a dV`, and weak inequalities tested on Lipschitz functions, for compact metric
spaces and for the plane with the chordal distance. See `blueprint/C_transport.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

section Compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The duality theorem of Kantorovich and Rubinstein (p. 381) on a compact space. -/
theorem wasserstein_eq_iSup : wasserstein dist μ ν =
    ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  sorry

/-- The equality (2.2) on a compact space. -/
theorem wasserstein_eq_complexWasserstein :
    wasserstein dist μ ν = complexWasserstein dist μ ν := by
  sorry

/-- The distance `W` is bounded by the cost of the complex plan `∑ₐ δₐ × (w a) dV`. -/
theorem wasserstein_le_of_plan {V : Measure X} {F : Finset X} {w : X → X → ℂ}
    (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein dist μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, dist a y * ‖w a y‖ ∂V) := by
  sorry

end Compact

section Chordal

variable {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The duality theorem of Kantorovich and Rubinstein for the chordal distance. -/
theorem wasserstein_chord_eq_iSup : wasserstein chord μ ν =
    ⨆ (f : ℂ → ℝ) (_ : ∀ z w, |f z - f w| ≤ chord z w),
      ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  sorry

/-- The equality (2.2) for the chordal distance. -/
theorem wasserstein_chord_eq_complexWasserstein :
    wasserstein chord μ ν = complexWasserstein chord μ ν := by
  sorry

/-- The distance `W` is bounded by the cost of the complex plan `∑ₐ δₐ × (w a) dV`, for the
chordal distance. -/
theorem wasserstein_chord_le_of_plan {V : Measure ℂ} {F : Finset ℂ} {w : ℂ → ℂ → ℂ}
    (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : ℂ → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
      ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : ℂ → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
      ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein chord μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, chord a y * ‖w a y‖ ∂V) := by
  sorry

end Chordal

section Test

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The integrals of a bounded Lipschitz function are close if the measures are close (p. 378). -/
theorem lintegral_le_add_wasserstein [SecondCountableTopology X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ≥0} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + L * wasserstein dist μ ν := by
  sorry

/-- It is enough to test `LiminfGE` with nonnegative bounded Lipschitz functions. -/
theorem liminfGE_of_lipschitz {μs : ℕ → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      ∫⁻ x, f x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f x ∂μs n) atTop) : LiminfGE μs μ := by
  sorry

/-- It is enough to test `LimsupLE` with nonnegative bounded Lipschitz functions. -/
theorem limsupLE_of_lipschitz {μs : ℕ → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      limsup (fun n ↦ ∫⁻ x, f x ∂μs n) atTop ≤ ∫⁻ x, f x ∂μ) : LimsupLE μs μ := by
  sorry

end Test

/-- The integrals of a function that is Lipschitz for the chordal distance are close if the
measures are close (p. 378). -/
theorem lintegral_le_add_wasserstein_chord (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℂ → ℝ≥0} {L : ℝ≥0}
    (hf : ∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + L * wasserstein chord μ ν := by
  sorry

/-- It is enough to test `LiminfGE` with functions that are Lipschitz for the chordal distance. -/
theorem liminfGE_of_chord {μs : ℕ → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : ∀ (f : ℂ → ℝ≥0) (L : ℝ≥0), (∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) →
      (∃ B, ∀ x, f x ≤ B) → ∫⁻ x, f x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f x ∂μs n) atTop) :
    LiminfGE μs μ := by
  sorry

/-- It is enough to test `LimsupLE` with functions that are Lipschitz for the chordal distance. -/
theorem limsupLE_of_chord {μs : ℕ → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : ∀ (f : ℂ → ℝ≥0) (L : ℝ≥0), (∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) →
      (∃ B, ∀ x, f x ≤ B) → limsup (fun n ↦ ∫⁻ x, f x ∂μs n) atTop ≤ ∫⁻ x, f x ∂μ) :
    LimsupLE μs μ := by
  sorry

end SamplingPolynomials
