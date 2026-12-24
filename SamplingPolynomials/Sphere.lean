/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Defs

/-!
# The unit sphere and the stereographic projection

The plane with the chordal distance is a part of the sphere `𝕊² ⊂ ℝ³` with half of its distance:
`dist (invStereo z) (invStereo w) = 2 chord z w`. See `blueprint/C_transport.md`.
-/

public section

namespace SamplingPolynomials

-- Copied from `MR3831027/BetaEnsembles/Defs.lean`.
/-- The unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- Copied from `MR3831027/BetaEnsembles/Defs.lean`.
/-- The inverse of the stereographic projection. -/
@[expose] noncomputable def invStereo (z : ℂ) : S2 :=
  ⟨!₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], by
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    field_simp
    rw [h2]
    ring⟩

-- The next three theorems are copied from
-- `MR3831027/BetaEnsembles/Sphere/Stereographic.lean`.
/-- The inverse of the stereographic projection is continuous. -/
theorem continuous_invStereo : Continuous invStereo := by
  have h : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  all_goals
    change Continuous fun z : ℂ ↦ _ / (1 + ‖z‖ ^ 2)
    exact Continuous.div (by fun_prop) (by fun_prop) h

/-- The distance of the sphere in the stereographic coordinate is twice the chordal distance. -/
theorem dist_invStereo (z w : ℂ) : dist (invStereo z) (invStereo w) = 2 * chord z w := by
  have h : ∀ z : ℂ, 0 < 1 + ‖z‖ ^ 2 := fun z ↦ by positivity
  have h2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [chord, ← mul_div_assoc]
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (h z).le,
    Real.sq_sqrt (h w).le]
  have hzw : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := h2 z ▸ (h z).ne'
  have hww : 1 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := h2 w ▸ (h w).ne'
  simp only [invStereo, Fin.sum_univ_three, Matrix.cons_val, Real.dist_eq, sq_abs, h2,
    Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The inverse of the stereographic projection is injective. -/
theorem injective_invStereo : Function.Injective invStereo := by
  intro z w h
  have h1 := dist_invStereo z w
  rw [h, dist_self, chord, eq_comm, mul_eq_zero, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1 | h1
  · exact absurd h1 two_ne_zero
  · exact sub_eq_zero.1 (norm_eq_zero.1 h1)
  · exact absurd h1 (by positivity)

/-- The inverse of the stereographic projection is a measurable embedding. -/
theorem measurableEmbedding_invStereo : MeasurableEmbedding invStereo :=
  continuous_invStereo.measurableEmbedding injective_invStereo

end SamplingPolynomials
