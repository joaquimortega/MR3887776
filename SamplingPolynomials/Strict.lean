/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting

/-!
# Changing the level (Section 2.1)

If the normalized kernels at the points of `Λ` are a Riesz sequence in `Hₙ`, they are one in
`H_{n-k}` for `k ≤ ε n`; if they are a frame of `Hₙ`, they are one of `H_{n+k}`. The paper quotes
this from Gröchenig, Ortega-Cerdà and Romero (2015), who use weak limits. Here it is proved in `Hₙ`,
with the windows `|coh z w|^(2m) coh z w ^ k`. See `blueprint/F_strict.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- Variation of the windows, in the mean over their centres. -/
theorem integral_abs_window_sub_le (m : ℕ) {A : ℝ} (hA : 0 < A) (x y : ℂ) :
    (2 * m + 1) * ∫ w, |‖coh x w‖ ^ (4 * m) - ‖coh y w‖ ^ (4 * m)| ∂sphereMeasure ≤
      8 * m * (A + 1) * chord x y ^ 2 + 8 / A := by
  sorry

/-- **Riesz sequences are stable under a small decrease of the degree.** -/
theorem exists_riesz_shift {l B : ℝ} (hl : 0 < l) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ n k : ℕ, (k : ℝ) ≤ ε * n → ∀ Λ : Finset ℂ, IsBesselAt B n Λ →
      (∀ a : ℂ → ℂ, l * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure) →
      ∀ a : ℂ → ℂ, l / 4 * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        ((n - k : ℕ) + 1) *
          ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ (n - k)‖ ^ 2 ∂sphereMeasure := by
  sorry

/-- **Frames are stable under a small increase of the degree.** -/
theorem exists_frame_shift {l B : ℝ} (hl : 0 < l) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ n k : ℕ, (k : ℝ) ≤ ε * n → ∀ Λ : Finset ℂ, IsBesselAt B n Λ →
      (∀ F, IsSection n F →
        l * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2) →
      ∀ F, IsSection (n + k) F →
        l / 16 * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  sorry

/-- If `𝒵` is interpolating, so is `𝒵((1 + ε) n)` for some `ε > 0` (Section 2.1). -/
theorem IsInterpolating.exists_shift {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ ε : ℝ, 0 < ε ∧ IsInterpolating fun n ↦ Z ⌊(1 + ε) * n⌋₊ := by
  sorry

/-- If `𝒵` is sampling, so is `𝒵((1 - ε) n)` for some `ε > 0` (Section 2.1). -/
theorem IsSampling.exists_shift {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsSampling fun n ↦ Z ⌈(1 - ε) * n⌉₊ := by
  sorry

end SamplingPolynomials
