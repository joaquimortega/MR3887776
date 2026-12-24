/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Sections

/-!
# Bessel sequences, sums over the points, and separation (p. 375–376)

The upper inequality in the definitions of sampling and interpolation passes to all lower levels
with the same constant, and bounds the sums `∑ |coh z w|^(2l)` over the points. Then: the two forms
of the uniform separation, the two forms of the interpolation property, and the reduction to
separated families, quoted from Seip on p. 376. See `blueprint/E_counting.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- The normalized kernels at the points of `Λ` are a Bessel sequence of `Hₙ` with bound `B`. -/
@[expose] def IsBesselAt (B : ℝ) (n : ℕ) (Λ : Finset ℂ) : Prop :=
  ∀ F, IsSection n F → ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ B * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure

variable {B C : ℝ} {n : ℕ} {Λ : Finset ℂ}

/-- The left inequality of Definition 1.1 is a Bessel inequality. -/
theorem IsSamplingAt.isBesselAt (hC : 0 < C) (hn : 1 ≤ n) (h : IsSamplingAt C n Λ) :
    IsBesselAt C n Λ := by
  sorry

/-- The right inequality of Definition 1.2 is a Bessel inequality. -/
theorem IsInterpolatingAt.isBesselAt (hC : 0 < C) (hn : 1 ≤ n) (h : IsInterpolatingAt C n Λ) :
    IsBesselAt (2 * C) n Λ := by
  sorry

/-- A Bessel inequality for `Hₙ` gives one for `Hₘ`, `m ≤ n`, with the same constant. -/
theorem IsBesselAt.sum_norm_sq_le (h : IsBesselAt B n Λ) {m : ℕ} (hm : m ≤ n) {F : ℂ → ℂ}
    (hF : IsSection m F) :
    ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ B * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := by
  sorry

/-- The sums of the powers of `|coh z w|` over the points of a Bessel sequence. -/
theorem IsBesselAt.sum_norm_coh_pow_le (h : IsBesselAt B n Λ) {l : ℕ} (hl : l ≤ n) (z : ℂ) :
    ∑ w ∈ Λ, ‖coh w z‖ ^ (2 * l) ≤ B * (n + 1) / (l + 1) := by
  sorry

/-- The estimate used in Schur's test, for sums over the points. -/
theorem IsBesselAt.sum_error_le (h : IsBesselAt B n Λ) {j : ℕ} (hj : n ≤ 2 * j) {P e : ℝ}
    (hP : 0 ≤ P) (he : 0 ≤ e) (z : ℂ) :
    ∑ w ∈ Λ, ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e) ≤ B * (64 * P / (n + 1) + 8 * e) := by
  sorry

/-- The estimate used in Schur's test, for integrals. -/
theorem integral_error_le {j : ℕ} (hj : n ≤ 2 * j) {P e : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (z : ℂ) :
    ∫ w, ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e) ∂sphereMeasure ≤
      (64 * P / (n + 1) + 8 * e) / (n + 1) := by
  sorry

/-- A Bessel inequality for `Hₙ` gives one for `Hₘ`, `m ≥ n`. -/
theorem IsBesselAt.of_le (h : IsBesselAt B n Λ) {m : ℕ} (hm : n ≤ m) :
    IsBesselAt (16 * B) m Λ := by
  sorry

/-! ## Separation -/

/-- The two forms of the uniform separation on p. 376. -/
theorem isUniformlySeparated_iff {Z : ℕ → Finset ℂ} :
    IsUniformlySeparated Z ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w →
      ε / √n ≤ chord z w := by
  sorry

/-- A separated set is a Bessel sequence. -/
theorem exists_isBesselAt_of_separated {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) → IsBesselAt B n Λ := by
  sorry

/-- Interpolating families are uniformly separated (p. 376). -/
theorem IsInterpolating.isUniformlySeparated {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    IsUniformlySeparated Z := by
  sorry

/-- The two forms of the interpolation property (p. 375). -/
theorem isInterpolating_iff_solves {Z : ℕ → Finset ℂ} :
    IsInterpolating Z ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → SolvesInterpolationAt C n (Z n) := by
  sorry

/-- A sampling family contains a uniformly separated sampling family (p. 376). -/
theorem IsSampling.exists_separated {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    ∃ Z' : ℕ → Finset ℂ, (∀ n, Z' n ⊆ Z n) ∧ IsUniformlySeparated Z' ∧ IsSampling Z' := by
  sorry

end SamplingPolynomials
