/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting
public import SamplingPolynomials.Weight

/-!
# The strict density condition is sufficient for interpolation

The last paragraph of Section 2.1, quoted in the paper from Lev and Ortega-Cerdà: a separated family
of upper density less than one is interpolating. The proof solves the inhomogeneous Cauchy–Riemann
equation with Hörmander's weighted estimates. See `blueprint/J_sufficiency.md`.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-- One generation of separated points with few points in the discs of radius `R / √n`. -/
theorem exists_solves_of_discrepancy_le {ε R q : ℝ} (hε : 0 < ε) (hR : 0 < R) (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) →
        discrepancy n Λ (R / √n) ≤ ENNReal.ofReal q → SolvesInterpolationAt C n Λ := by
  sorry

/-- **Section 2.1**: a uniformly separated family with `D⁺(Z) < 1` is interpolating, from some
generation on. (The density says nothing about a finite number of generations.) -/
theorem isInterpolatingAt_of_upperDensity_lt_one {Z : ℕ → Finset ℂ} (hs : IsUniformlySeparated Z)
    (h : upperDensity Z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, IsInterpolatingAt C n (Z n) := by
  sorry

end SamplingPolynomials
