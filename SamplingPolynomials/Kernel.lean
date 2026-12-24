/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Sections

/-!
# Auxiliary facts on the normalized kernel

Continuity, integrability and the moments of `‖coh z w‖` in the second variable, used in the
modules `Counting` and `Strict`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- Continuity of `coh` along two continuous maps. -/
@[fun_prop]
theorem Continuous.coh {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ coh (f x) (g x) :=
  continuous_coh.comp (hf.prodMk hg)

/-- Continuity of `chord` along two continuous maps. -/
@[fun_prop]
theorem Continuous.chord {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ chord (f x) (g x) :=
  continuous_chord.comp (hf.prodMk hg)

/-- `‖coh z w‖` is symmetric. -/
theorem norm_coh_comm (z w : ℂ) : ‖coh z w‖ = ‖coh w z‖ := by
  rw [← conj_coh, Complex.norm_conj]

/-- The powers of `‖coh z w‖` are at most one. -/
theorem norm_coh_pow_le_one (z w : ℂ) (i : ℕ) : ‖coh z w‖ ^ i ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_coh_le_one z w)

/-- The squares of the powers of the chordal distance are at most one. -/
theorem chord_sq_le_one (z w : ℂ) : chord z w ^ 2 ≤ 1 :=
  pow_le_one₀ (chord_nonneg _ _) (chord_le_one _ _)

/-- A bounded continuous function is integrable for a finite measure. -/
theorem integrable_of_continuous_of_norm_le {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : X → E} (hf : Continuous f) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable M (.of_forall hM)

/-- The square of the modulus of a section is integrable. -/
theorem IsSection.integrable_norm_sq {n : ℕ} {F : ℂ → ℂ} (hF : IsSection n F) :
    Integrable (fun z ↦ ‖F z‖ ^ 2) sphereMeasure := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  refine integrable_of_continuous_of_norm_le (by fun_prop) (M := M ^ 2) fun z ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact hM z

/-- The moments of the kernel in the second variable. -/
theorem integral_norm_coh_pow_right (m : ℕ) (v : ℂ) :
    ∫ w, ‖coh v w‖ ^ (2 * m) ∂sphereMeasure = 1 / (m + 1) := by
  rw [← integral_norm_coh_pow m v]
  exact integral_congr_ae (.of_forall fun w ↦ by simp only [norm_coh_comm v w])

/-- The moments of the kernel times the square of the distance, in the second variable. -/
theorem integral_norm_coh_pow_mul_chord_sq_right (m : ℕ) (v : ℂ) :
    ∫ w, ‖coh v w‖ ^ (2 * m) * chord v w ^ 2 ∂sphereMeasure = 1 / ((m + 1) * (m + 2)) := by
  rw [← integral_norm_coh_pow_mul_chord_sq m v]
  exact integral_congr_ae (.of_forall fun w ↦ by simp only [norm_coh_comm v w, chord_comm v w])

/-- The mass of the odd powers of the kernel. -/
theorem integral_norm_coh_le (n : ℕ) (ζ : ℂ) :
    ∫ z, ‖coh ζ z‖ ^ n ∂sphereMeasure ≤ 2 / (n + 1) := by
  have i (j : ℕ) : Integrable (fun z ↦ ‖coh ζ z‖ ^ j) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  calc _ ≤ ∫ z, ‖coh ζ z‖ ^ (2 * (n / 2)) ∂sphereMeasure :=
        integral_mono (i _) (i _)
          fun w ↦ pow_le_pow_of_le_one (norm_nonneg _) (norm_coh_le_one _ _) (by omega)
    _ = 1 / ((n / 2 : ℕ) + 1) := integral_norm_coh_pow_right _ _
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast (by omega : 1 * (n + 1) ≤ 2 * (n / 2 + 1))

/-- Cauchy–Schwarz with a weight. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {w f : X → ℝ}
    (hw : ∀ u, 0 ≤ w u) (h1 : Integrable w μ) (h2 : Integrable (fun u ↦ w u * f u) μ)
    (h3 : Integrable (fun u ↦ w u * f u ^ 2) μ) :
    (∫ u, w u * f u ∂μ) ^ 2 ≤ (∫ u, w u ∂μ) * ∫ u, w u * f u ^ 2 ∂μ := by
  have h (t : ℝ) : 0 ≤ (∫ u, w u ∂μ) * (t * t) +
      (-2 * ∫ u, w u * f u ∂μ) * t + ∫ u, w u * f u ^ 2 ∂μ := by
    have : ∫ u, w u * (f u - t) ^ 2 ∂μ = (∫ u, w u ∂μ) * (t * t) +
      (-2 * ∫ u, w u * f u ∂μ) * t + ∫ u, w u * f u ^ 2 ∂μ := by
      rw [← integral_mul_const, mul_assoc, ← integral_mul_const, ← integral_const_mul,
        ← integral_add (h1.mul_const _) ((h2.mul_const _).const_mul _), ← integral_add _ h3]
      · exact integral_congr_ae (.of_forall fun u ↦ by ring)
      · exact (h1.mul_const _).add ((h2.mul_const _).const_mul _)
    rw [← this]
    exact integral_nonneg fun u ↦ mul_nonneg (hw u) (sq_nonneg _)
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- The norm of `n + 1` as a complex number. -/
theorem norm_natCast_add_one (n : ℕ) : ‖(n + 1 : ℂ)‖ = n + 1 := by
  exact_mod_cast Complex.norm_natCast (n + 1)

/-- A finite combination of kernels is a section. -/
theorem isSection_sum_coh (m : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    IsSection m fun z ↦ ∑ w ∈ Λ, a w * coh z w ^ m :=
  isSection_sum Λ (F := fun w z ↦ coh z w ^ m) a fun w _ ↦ isSection_coh_pow m w

/-- The upper Riesz inequality from a Bessel inequality. -/
theorem sq_mul_integral_norm_sum_coh_le {D : ℝ} (hD : 0 ≤ D) {m : ℕ} {Λ : Finset ℂ}
    (h : ∀ F, IsSection m F → ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ D * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure)
    (a : ℂ → ℂ) :
    ((m : ℝ) + 1) ^ 2 * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ m‖ ^ 2 ∂sphereMeasure ≤
      D * ∑ w ∈ Λ, ‖a w‖ ^ 2 := by
  set S : ℂ → ℂ := fun z ↦ ∑ w ∈ Λ, a w * coh z w ^ m with hS
  set I := ∫ z, ‖S z‖ ^ 2 ∂sphereMeasure with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  have h1 := h S (isSection_sum_coh m Λ a)
  have h2 : (((m + 1) * I : ℝ) : ℂ) = ∑ v ∈ Λ, conj (a v) * S v := by
    rw [hI, integral_norm_sum_coh_sq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have h3 : (m + 1) * I ≤ ∑ v ∈ Λ, ‖a v‖ * ‖S v‖ := by
    calc (m + 1) * I = ‖(((m + 1) * I : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by
          rw [h2]
          exact norm_sum_le_of_le _ fun v _ ↦ by rw [norm_mul, Complex.norm_conj]
  have h4 : ((m + 1) * I) ^ 2 ≤ (∑ v ∈ Λ, ‖a v‖ ^ 2) * (D * I) := by
    calc _ ≤ (∑ v ∈ Λ, ‖a v‖ * ‖S v‖) ^ 2 := by gcongr
      _ ≤ (∑ v ∈ Λ, ‖a v‖ ^ 2) * ∑ v ∈ Λ, ‖S v‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by gcongr
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

end SamplingPolynomials
