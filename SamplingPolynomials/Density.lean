/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Main

/-!
# The upper Beurling–Nyquist density (p. 380–382)

Proposition 2.4 with a strict inequality, and the converse construction of a transport plan from
the density condition. See `blueprint/H_density.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- **Proposition 2.4**, with a strict inequality. -/
theorem proposition2_4_strict {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      limsup (fun n : ℕ ↦ discrepancy n (Z n) (R / √n)) atTop ≤ ENNReal.ofReal (1 - δ) := by
  sorry

/-- **Proposition 2.4** as it is printed. -/
theorem proposition2_4 {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, limsup (fun n : ℕ ↦ discrepancy n (Z n) (R / √n)) atTop ≤ 1 := by
  sorry

/-- The upper density of an interpolating family is less than one. -/
theorem IsInterpolating.upperDensity_lt_one {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    upperDensity Z < 1 := by
  sorry

/-- The transport plan of p. 381–382: if all the discs of radius `R / √n` have few points, then the
points can be transported to a measure with small density. -/
theorem exists_transport_of_discs {n : ℕ} {Λ : Finset ℂ} (hΛ : Λ.Nonempty) {R ε : ℝ} (hR : 0 < R)
    (hRn : R ≤ √n) (h : ∀ z : ℂ, (((Λ : Set ℂ) ∩ chordDisc z (R / √n)).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 - ε) * (n + 1)) * sphereMeasure (chordDisc z (R / √n))) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      (Λ.card : ℝ≥0∞) • μ ≤ ENNReal.ofReal ((1 - ε) * (n + 1)) • sphereMeasure ∧
        wasserstein chord (pointMeasure Λ.card Λ) μ ≤ ENNReal.ofReal (R / √n) := by
  sorry

/-- The converse of Proposition 2.4 (p. 381–382): if the upper density is less than one, the
conclusion of Proposition 2.2 for interpolation holds. -/
theorem exists_transport_of_upperDensity_lt_one {Z : ℕ → Finset ℂ} (h : upperDensity Z < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, (Z n).Nonempty →
      ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
        ((Z n).card : ℝ≥0∞) • μ ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
          wasserstein chord (pointMeasure (Z n).card (Z n)) μ ≤ ENNReal.ofReal (C / √n) := by
  sorry

end SamplingPolynomials
