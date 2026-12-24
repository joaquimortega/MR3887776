/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Strict
public import SamplingPolynomials.Transport

/-!
# Proposition 2.2 and Theorem 2.1

The proof of Section 2: transport plans built with the dual basis and the dual frame. The version
with `δ = 0` holds for all `n ≥ 1`; the strict one, with `δ > 0`, for `n` large (it is false for
small `n`: see `NOTEBOOK.md`). See `blueprint/G_main.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- The weak form (`δ = 0`) of Proposition 2.2 for interpolation, with all the constants. -/
theorem proposition2_2_interpolation_weak {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (hΛ : Λ.Nonempty) (h : IsInterpolatingAt C n Λ) :
    ∃ β : Measure ℂ, IsProbabilityMeasure β ∧
      (Λ.card : ℝ≥0∞) • β ≤ ((n + 1 : ℕ) : ℝ≥0∞) • sphereMeasure ∧
        wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal √(C / (n + 2)) := by
  sorry

/-- The weak form (`δ = 0`) of Proposition 2.2 for sampling, with all the constants. -/
theorem proposition2_2_sampling_weak {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ}
    (h : IsSamplingAt C n Λ) :
    ∃ c : ℂ → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1) ∧
      IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
        wasserstein chord (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
          sphereMeasure ≤ ENNReal.ofReal (C ^ 2 / √(n + 2)) := by
  sorry

/-- The strict form of Proposition 2.2 for interpolation, uniform in the sets of points. -/
theorem exists_transport_of_isInterpolatingAt {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      Λ.Nonempty → IsInterpolatingAt C n Λ → ∃ β : Measure ℂ, IsProbabilityMeasure β ∧
        (Λ.card : ℝ≥0∞) • β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
          wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal (C' / √n) := by
  sorry

/-- The strict form of Proposition 2.2 for sampling, uniform in the sets of points. -/
theorem exists_transport_of_isSamplingAt {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      IsSamplingAt C n Λ → ∃ c : ℂ → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1 - δ) ∧
        IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein chord (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            sphereMeasure ≤ ENNReal.ofReal (C' / √n) := by
  sorry

/-- **Proposition 2.2, interpolation.** With `δ > 0` the statement holds for `n ≥ n₀`. -/
theorem proposition2_2_interpolation {Z : ℕ → Finset ℂ} (h : IsInterpolating Z)
    (hne : ∀ n : ℕ, 1 ≤ n → (Z n).Nonempty) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ β : Measure ℂ,
        IsProbabilityMeasure β ∧
          ((Z n).card : ℝ≥0∞) • β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
            wasserstein chord (pointMeasure (Z n).card (Z n)) β ≤ ENNReal.ofReal (C / √n) := by
  sorry

/-- **Proposition 2.2, sampling.** With `δ > 0` the statement holds for `n ≥ n₀`. -/
theorem proposition2_2_sampling {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ c : ℂ → ℝ,
        (∀ z ∈ Z n, 0 ≤ c z ∧ c z ≤ 1 - δ) ∧
        IsProbabilityMeasure (∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein chord (∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            sphereMeasure ≤ ENNReal.ofReal (C / √n) := by
  sorry

/-- **Theorem 2.1, sampling.** `liminf n⁻¹ ∑ δ_z ≥ (1 + δ) dS`. -/
theorem theorem2_1_sampling {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      ∃ δ : ℝ, 0 < δ ∧
        LiminfGE (fun n ↦ pointMeasure n (Z n)) (ENNReal.ofReal (1 + δ) • sphereMeasure) := by
  sorry

/-- **Theorem 2.1, interpolation.** `limsup n⁻¹ ∑ δ_z ≤ (1 - δ) dS`. -/
theorem theorem2_1_interpolation {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      ∃ δ : ℝ, 0 < δ ∧
        LimsupLE (fun n ↦ pointMeasure n (Z n)) (ENNReal.ofReal (1 - δ) • sphereMeasure) := by
  sorry

/-- No family is simultaneously sampling and interpolating for the spaces `Hₙ` (p. 383). -/
theorem not_isSampling_and_isInterpolating (Z : ℕ → Finset ℂ) :
    ¬ (IsSampling Z ∧ IsInterpolating Z) := by
  sorry

end SamplingPolynomials
