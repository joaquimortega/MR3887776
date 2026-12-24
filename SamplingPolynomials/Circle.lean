/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Frames
public import SamplingPolynomials.Transport
public import SamplingPolynomials.Toeplitz

/-!
# Polynomials on the circle (Section 3)

The roots of unity are both sampling and interpolating, and the density inequalities of
Theorem 3.3 hold without strict inequality. The hypothesis of separation of the paper is not
needed. See `blueprint/I_circle.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- The normalized Lebesgue measure of the circle is a probability measure. -/
instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  sorry

/-- Integrals over the circle in terms of the angle. -/
theorem integral_circleMeasure (f : Circle → ℝ) (hf : Continuous f) :
    ∫ θ in (0)..(2 * Real.pi), f (Circle.exp θ) = 2 * Real.pi * ∫ z, f z ∂circleMeasure := by
  sorry

/-- The vectors `(z̄ ^ k)`, `0 ≤ k ≤ n`. Their scalar products `∑ (z w̄) ^ k` are the kernel of
`H_𝕋`. -/
@[expose] noncomputable def circleVector (n : ℕ) (z : Circle) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦ conj (z : ℂ) ^ (k : ℕ)

/-- The kernel is a geometric sum. -/
theorem inner_circleVector (n : ℕ) (z w : Circle) :
    inner ℂ (circleVector n z) (circleVector n w) =
      ∑ k ∈ Finset.range (n + 1), ((z : ℂ) * conj (w : ℂ)) ^ k := by
  sorry

/-- The monomials are orthonormal on the circle. -/
theorem isCoherent_circleVector (n : ℕ) :
    IsCoherent circleMeasure (circleVector n) (n + 1) := by
  sorry

/-- Definition 3.1 in terms of the vectors of the kernel. -/
theorem isCircleSamplingAt_iff {C : ℝ} {n : ℕ} {Λ : Finset Circle} :
    IsCircleSamplingAt C n Λ ↔ ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      C⁻¹ / n * ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ 2 * Real.pi * ‖u‖ ^ 2 ∧
        2 * Real.pi * ‖u‖ ^ 2 ≤ C / n * ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 := by
  sorry

/-- Definition 3.2 in terms of the vectors of the kernel. -/
theorem isCircleInterpolatingAt_iff {C : ℝ} {n : ℕ} {Λ : Finset Circle} :
    IsCircleInterpolatingAt C n Λ ↔ ∀ a : Circle → ℂ,
      C⁻¹ * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
          2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a w • circleVector n w‖ ^ 2 ∧
        2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a w • circleVector n w‖ ^ 2 ≤
          C * ∑ w ∈ Λ, ‖a w‖ ^ 2 := by
  sorry

/-! ## The roots of unity (p. 383) -/

/-- The quadrature formula of the roots of unity. -/
theorem sum_rootsFamily (n : ℕ) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    2 * Real.pi / (n + 1) * ∑ z ∈ rootsFamily n, ‖p.eval (z : ℂ)‖ ^ 2 =
      ∫ θ in (0)..(2 * Real.pi), ‖p.eval (Circle.exp θ : ℂ)‖ ^ 2 := by
  sorry

/-- The normalized kernels at the roots of unity are orthogonal. -/
theorem integral_rootsFamily (n : ℕ) (a : Circle → ℂ) :
    2 * Real.pi * ∑ w ∈ rootsFamily n, ‖a w‖ ^ 2 =
      ∫ θ in (0)..(2 * Real.pi),
        ‖∑ w ∈ rootsFamily n, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 := by
  sorry

/-- The roots of unity are a sampling and an interpolating family for `H_𝕋`. -/
theorem rootsFamily_isSampling_and_isInterpolating :
    IsCircleSampling rootsFamily ∧ IsCircleInterpolating rootsFamily := by
  sorry

/-! ## Theorem 3.3 -/

/-- The off-diagonal integral of the kernel, computed with Proposition 3.4 (p. 385). -/
theorem integral_offDiagonal_circle (n : ℕ) :
    ∫ x, ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
      ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure ∂circleMeasure = 2 := by
  sorry

/-- The discretization (3.1): the sum over the points is bounded by the integral. The Bessel
inequality takes the place of the separation. -/
theorem sum_integral_offDiagonal_le {n : ℕ} {Λ : Finset Circle} {B : ℝ}
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2) :
    ∑ z ∈ Λ, ∫ x, ‖(z : ℂ) - x‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n z)‖ ^ 2 / (n + 1) ∂circleMeasure ≤ 4 * B := by
  sorry

/-- The transport estimate for sampling (p. 383–385). -/
theorem exists_circle_transport_of_sampling {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset Circle, IsCircleSamplingAt C n Λ →
      ∃ c : Circle → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1) ∧
        IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein dist (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            circleMeasure ≤ ENNReal.ofReal (C' / √n) := by
  sorry

/-- The transport estimate for interpolation (p. 385). -/
theorem exists_circle_transport_of_interpolating {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset Circle, Λ.Nonempty →
      IsCircleInterpolatingAt C n Λ → ∃ β : Measure Circle, IsProbabilityMeasure β ∧
        (Λ.card : ℝ≥0∞) • β ≤ ((n + 1 : ℕ) : ℝ≥0∞) • circleMeasure ∧
          wasserstein dist (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal (C' / √Λ.card) := by
  sorry

/-- **Theorem 3.3, sampling.** `liminf (n + 1)⁻¹ ∑ δ_z ≥ ν`. -/
theorem theorem3_3_sampling {Z : ℕ → Finset Circle} (h : IsCircleSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      LiminfGE (fun n ↦ pointMeasure (n + 1) (Z n)) circleMeasure := by
  sorry

/-- **Theorem 3.3, interpolation.** `limsup (n + 1)⁻¹ ∑ δ_z ≤ ν`. -/
theorem theorem3_3_interpolation {Z : ℕ → Finset Circle} (h : IsCircleInterpolating Z) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      LimsupLE (fun n ↦ pointMeasure (n + 1) (Z n)) circleMeasure := by
  sorry

end SamplingPolynomials
