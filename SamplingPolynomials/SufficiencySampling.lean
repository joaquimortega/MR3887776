/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting
public import SamplingPolynomials.Weight

/-!
# The strict density condition is sufficient for sampling

The last paragraph of Section 2.1, quoted in the paper from Lev and Ortega-Cerdà: a separated family
of lower density greater than one is sampling. The proof uses the a priori estimate that is dual to
Hörmander's theorem. See `blueprint/J_sufficiency.md`.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-- One generation of separated points with many points in the discs of radius `R / √n`. -/
theorem exists_isSamplingAt_of_le_lowerDiscrepancy {ε R q : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) →
        ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (R / √n) → IsSamplingAt C n Λ := by
  sorry

/-- **Section 2.1**: a uniformly separated family with `D⁻(Z) > 1` is sampling, from some generation
on. (The density says nothing about a finite number of generations.) -/
theorem isSamplingAt_of_one_lt_lowerDensity {Z : ℕ → Finset ℂ} (hs : IsUniformlySeparated Z)
    (h : 1 < lowerDensity Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, IsSamplingAt C n (Z n) := by
  sorry

end SamplingPolynomials
