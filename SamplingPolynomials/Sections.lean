/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Chordal
public import SamplingPolynomials.Frames

/-!
# The spaces `Hₙ` with their reproducing kernels (Sections 1 and 2)

A polynomial `p` of degree at most `n` is represented by the function
`F(z) = p(z) / (1 + |z|²)^(n/2)`, so that `‖p‖ₙ` is the norm of `F` in `L²(dS)` and the kernel is
`(n + 1) coh z w ^ n`. See `blueprint/D_sections.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- `F(z) = p(z) / (1 + |z|²)^(n/2)` for a polynomial `p ∈ Hₙ`. -/
@[expose] def IsSection (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, F z = p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

variable {n : ℕ} {F G : ℂ → ℂ}

/-- Sections are continuous. -/
theorem IsSection.continuous (hF : IsSection n F) : Continuous F := by
  sorry

/-- Sections are bounded. -/
theorem IsSection.exists_bound (hF : IsSection n F) : ∃ M : ℝ, ∀ z, ‖F z‖ ≤ M := by
  sorry

/-- Linear combinations of sections are sections. -/
theorem isSection_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (a : ι → ℂ)
    (h : ∀ i ∈ s, IsSection n (F i)) : IsSection n fun z ↦ ∑ i ∈ s, a i * F i z := by
  sorry

/-- The product of sections of levels `n` and `m` is a section of level `n + m`. -/
theorem IsSection.mul {m : ℕ} (hF : IsSection n F) (hG : IsSection m G) :
    IsSection (n + m) fun z ↦ F z * G z := by
  sorry

/-- The kernels are sections. -/
theorem isSection_coh_pow (n : ℕ) (w : ℂ) : IsSection n fun z ↦ coh z w ^ n := by
  sorry

/-- The vectors `Φₙ(z)` with `⟨Φₙ(z), Φₙ(w)⟩ = (n + 1) coh z w ^ n`: the coordinates are the
conjugates of the orthonormal monomials `√((n + 1) (n choose k)) z ^ k / (1 + |z|²)^(n/2)`. -/
@[expose] noncomputable def coherentVector (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦
    (√((n + 1) * n.choose k) : ℝ) * conj z ^ (k : ℕ) / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

/-- The scalar products of the vectors `Φₙ(z)` are the values of the kernel. -/
theorem inner_coherentVector (n : ℕ) (z w : ℂ) :
    inner ℂ (coherentVector n z) (coherentVector n w) = (n + 1) * coh z w ^ n := by
  sorry

/-- The monomials are orthogonal in `Hₙ` and `Φₙ` is a coherent system. -/
theorem isCoherent_coherentVector (n : ℕ) :
    IsCoherent sphereMeasure (coherentVector n) (n + 1) := by
  sorry

/-- The sections of level `n` are the functions `z ↦ ⟨Φₙ(z), u⟩`. -/
theorem isSection_iff_exists_inner :
    IsSection n F ↔ ∃ u, ∀ z, F z = inner ℂ (coherentVector n z) u := by
  sorry

/-- The reproducing formula. -/
theorem IsSection.reproducing (hF : IsSection n F) (ζ : ℂ) :
    (n + 1) * ∫ z, coh ζ z ^ n * F z ∂sphereMeasure = F ζ := by
  sorry

/-- `Kₙ` is the reproducing kernel of `Hₙ` (p. 376). -/
theorem scalarProduct_bergmanKernel {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    scalarProduct n (fun z ↦ p.eval z) (fun z ↦ bergmanKernel n z w) = p.eval w := by
  sorry

/-- The scalar products of the normalized kernels. -/
theorem scalarProduct_normalizedKernel (n : ℕ) (z w : ℂ) :
    scalarProduct n (normalizedKernel n z) (normalizedKernel n w) = coh w z ^ n := by
  sorry

/-- Formula (2.1): the weighted modulus of the kernel is a function of the chordal distance. -/
theorem norm_bergmanKernel_div (n : ℕ) (z w : ℂ) :
    ‖bergmanKernel n z w‖ / (√(1 + ‖z‖ ^ 2) ^ n * √(1 + ‖w‖ ^ 2) ^ n) =
      (n + 1) * √(1 - chord z w ^ 2) ^ n := by
  sorry

/-- Definition 1.1 in terms of sections. -/
theorem isSamplingAt_iff {C : ℝ} {Λ : Finset ℂ} :
    IsSamplingAt C n Λ ↔ ∀ F, IsSection n F →
      C⁻¹ / n * ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ∧
        ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ C / n * ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  sorry

/-- Definition 1.2 in terms of sections. -/
theorem isInterpolatingAt_iff {C : ℝ} {Λ : Finset ℂ} :
    IsInterpolatingAt C n Λ ↔ ∀ a : ℂ → ℂ,
      C⁻¹ / n * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤ ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure ∧
        ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure ≤ C / n * ∑ w ∈ Λ, ‖a w‖ ^ 2 := by
  sorry

/-- The Gram matrix of the normalized kernels. -/
theorem integral_norm_sum_coh_sq (n : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    ((n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure : ℝ) =
      ∑ v ∈ Λ, ∑ w ∈ Λ, conj (a v) * a w * coh v w ^ n := by
  sorry

/-- A sampling set has at least `n + 1 = dim Hₙ` points (p. 375). -/
theorem IsSamplingAt.le_card {C : ℝ} {Λ : Finset ℂ} (h : IsSamplingAt C n Λ) :
    n + 1 ≤ Λ.card := by
  sorry

/-- An interpolating set has at most `n + 1 = dim Hₙ` points (p. 375). -/
theorem IsInterpolatingAt.card_le {C : ℝ} (hC : 0 < C) (hn : 1 ≤ n) {Λ : Finset ℂ}
    (h : IsInterpolatingAt C n Λ) : Λ.card ≤ n + 1 := by
  sorry

end SamplingPolynomials
