/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Defs

/-!
# The chordal distance and the measure `dS` (Section 2)

The function `coh z w = (1 + z w̄) / (√(1 + |z|²) √(1 + |w|²))` is the scalar product of the unit
vectors `(1, z) / √(1 + |z|²)` and `(1, w) / √(1 + |w|²)` of `ℂ²`. The weighted kernel of `Hₙ` is
`(n + 1) coh z w ^ n`, and `|coh z w|² = 1 - d(z, w)²`. See `blueprint/A_geometry.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- The scalar product of the unit vectors of `ℂ²` over the points `z` and `w`. -/
@[expose] noncomputable def coh (z w : ℂ) : ℂ :=
  (1 + z * conj w) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) : ℝ)

/-- `coh` is hermitian. -/
theorem conj_coh (z w : ℂ) : conj (coh z w) = coh w z := by
  sorry

/-- `coh z z = 1`. -/
theorem coh_self (z : ℂ) : coh z z = 1 := by
  sorry

/-- `|coh z w|² = 1 - d(z, w)²`. -/
theorem norm_coh_sq (z w : ℂ) : ‖coh z w‖ ^ 2 = 1 - chord z w ^ 2 := by
  sorry

/-- `|coh z w| ≤ 1`. -/
theorem norm_coh_le_one (z w : ℂ) : ‖coh z w‖ ≤ 1 := by
  sorry

/-- `coh` is continuous. -/
theorem continuous_coh : Continuous fun p : ℂ × ℂ ↦ coh p.1 p.2 := by
  sorry

/-- The chordal distance is nonnegative. -/
theorem chord_nonneg (z w : ℂ) : 0 ≤ chord z w := by
  sorry

/-- The chordal distance is symmetric. -/
theorem chord_comm (z w : ℂ) : chord z w = chord w z := by
  sorry

/-- The chordal distance is at most one. -/
theorem chord_le_one (z w : ℂ) : chord z w ≤ 1 := by
  sorry

/-- The chordal distance separates points. -/
theorem chord_eq_zero_iff {z w : ℂ} : chord z w = 0 ↔ z = w := by
  sorry

/-- The triangle inequality for the chordal distance. -/
theorem chord_triangle (z u w : ℂ) : chord z w ≤ chord z u + chord u w := by
  sorry

/-- The chordal distance is continuous. -/
theorem continuous_chord : Continuous fun p : ℂ × ℂ ↦ chord p.1 p.2 := by
  sorry

/-- The defect of multiplicativity of `coh`. -/
theorem norm_coh_sub_mul (z u w : ℂ) :
    ‖coh z w - coh z u * coh u w‖ = chord z u * chord u w := by
  sorry

/-- The product of `coh` around a triangle is close to one. -/
theorem norm_one_sub_triangle_le (x y w : ℂ) :
    ‖1 - coh x y * coh y w * coh w x‖ ≤ 2 * (chord x y ^ 2 + chord x w ^ 2) := by
  sorry

/-! ## Rotations of the sphere (p. 376) -/

/-- The transformation `T(z) = (a z + b) / (-b̄ z + ā)`, p. 376. -/
@[expose] noncomputable def mobius (a b z : ℂ) : ℂ := (a * z + b) / (-conj b * z + conj a)

/-- The transformations `T` are isometries of the chordal distance. -/
theorem chord_mobius {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    chord (mobius a b z) (mobius a b w) = chord z w := by
  sorry

/-- The transformations `T` preserve the measure `dS`. -/
theorem measurePreserving_mobius {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    MeasurePreserving (mobius a b) sphereMeasure sphereMeasure := by
  sorry

/-- The transformations `T` act transitively. -/
theorem exists_mobius_eq_zero (w : ℂ) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ -conj b * w + conj a ≠ 0 ∧ mobius a b w = 0 := by
  sorry

/-- The invariance formula of p. 376: `∫ φ(d(z, w)) dS(z) = ∫ φ(d(z, 0)) dS(z)`. -/
theorem lintegral_comp_chord {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chord z w) ∂sphereMeasure = ∫⁻ z, φ (chord z 0) ∂sphereMeasure := by
  sorry

/-! ## Integrals -/

/-- `d(z, w)²` is uniformly distributed on `[0, 1]`. -/
theorem lintegral_comp_chord_sq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chord z w ^ 2) ∂sphereMeasure = ∫⁻ t in Ioo (0 : ℝ) 1, φ t := by
  sorry

/-- `dS` is a probability measure. -/
instance isProbabilityMeasure_sphereMeasure : IsProbabilityMeasure sphereMeasure := by
  sorry

/-- `S(D(z, ρ)) = ρ²`. -/
theorem sphereMeasure_chordDisc (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    sphereMeasure (chordDisc z ρ) = ENNReal.ofReal (ρ ^ 2) := by
  sorry

/-- `∫ |coh z w|^(2a) dS(z) = 1 / (a + 1)`. -/
theorem integral_norm_coh_pow (a : ℕ) (w : ℂ) :
    ∫ z, ‖coh z w‖ ^ (2 * a) ∂sphereMeasure = 1 / (a + 1) := by
  sorry

/-- `∫ |coh z w|^(2a) d(z, w)² dS(z) = 1 / ((a + 1) (a + 2))`; this is (2.3). -/
theorem integral_norm_coh_pow_mul_chord_sq (a : ℕ) (w : ℂ) :
    ∫ z, ‖coh z w‖ ^ (2 * a) * chord z w ^ 2 ∂sphereMeasure = 1 / ((a + 1) * (a + 2)) := by
  sorry

end SamplingPolynomials
