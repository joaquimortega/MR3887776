/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Sections
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Weights and smooth interpolants on the sphere

Tools for the sufficiency of the density conditions (last paragraph of Section 2.1): sums of
truncated logarithms of the chordal distance, their Laplacian, and a smooth function with given
values at separated points. See `blueprint/J_sufficiency.md`.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-! ## The radial profile -/

/-- The truncated density: constant on `[0, a]`, zero on `[σ, ∞)`, linear between them, and of
integral one. -/
@[expose] noncomputable def bump (a σ t : ℝ) : ℝ := 2 / (σ + a) * max 0 (min 1 ((σ - t) / (σ - a)))

/-- A function of `t = d²` with a logarithmic pole at `0`, zero for `t ≥ σ`, whose spherical
Laplacian is `bump a σ`. -/
theorem exists_profile {a σ : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ioi 0) ∧ (∀ t, σ ≤ t → u t = 0) ∧ (∀ t, 0 < t → 0 ≤ u t) ∧
      (∀ t, 0 < t → t ≤ σ → Real.log (σ / t) - 2 ≤ u t ∧ u t ≤ Real.log (2 * σ / t)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun x ↦ x * (1 - x) * deriv u x) t = bump a σ t := by
  sorry

/-! ## The Laplacian on the sphere -/

/-- `∂∂̄` of a function of the chordal distance to a point. -/
theorem ddbar_comp_chord_sq {h : ℝ → ℝ} {z w : ℂ} (hzw : z ≠ w) (h1 : chord z w < 1)
    (hh : ContDiffAt ℝ 2 h (chord z w ^ 2)) :
    (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ h (chord x w ^ 2)) z =
      deriv (fun x ↦ x * (1 - x) * deriv h x) (chord z w ^ 2) := by
  sorry

/-- `∂∂̄ log (1 + |z|²) = (1 + |z|²)⁻²`. -/
theorem ddbar_log_one_add_norm_sq (z : ℂ) :
    (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ Real.log (1 + ‖x‖ ^ 2)) z = 1 := by
  sorry

/-- The sum of truncated logarithms with poles at the points of `Λ`. -/
theorem exists_potential {a σ : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) (Λ : Finset ℂ) :
    ∃ V : ℂ → ℝ, ContDiffOn ℝ 2 V (Λ : Set ℂ)ᶜ ∧ (∀ z ∉ Λ, 0 ≤ V z) ∧
      (∀ z ∉ Λ, (1 + ‖z‖ ^ 2) ^ 2 * ddbar V z = ∑ w ∈ Λ, bump a σ (chord z w ^ 2)) ∧
        (∀ z ∉ Λ, V z ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2)) ∧
          ∀ z ∉ Λ, ∀ w ∈ Λ, chord z w ^ 2 < σ → Real.log (σ / chord z w ^ 2) - 2 ≤ V z := by
  sorry

/-! ## Separated points -/

/-- The number of separated points in a disc. -/
theorem card_disc_le {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) (z : ℂ) :
    ((Λ.filter fun w ↦ chord z w ^ 2 < T / n).card : ℝ) ≤ (2 * √T / ε + 1) ^ 2 := by
  sorry

/-- A smooth function with given values at separated points, holomorphic near them, with the natural
estimates. -/
theorem exists_smooth_interpolant {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) → ∀ v : ℂ → ℂ, ∃ f : ℂ → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ w ∈ Λ, f w = v w) ∧
        (∀ w ∈ Λ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ f z) ∧
        (∃ M : ℝ, ∀ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ M) ∧
        (∀ z, dbar f z ≠ 0 → ∀ w ∈ Λ, ε / (4 * √n) ≤ chord z w) ∧
        ∫ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
          C / n * ∑ w ∈ Λ, ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n ∧
        Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
          sphereMeasure ∧
        ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
          C * ∑ w ∈ Λ, ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n := by
  sorry

end SamplingPolynomials
