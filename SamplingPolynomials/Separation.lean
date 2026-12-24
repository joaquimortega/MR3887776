/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting

/-!
# Reduction to separated families (p. 376)

A sampling family contains a uniformly separated sampling family. The paper quotes this from Seip;
here it is proved with a maximal net at the scale `η / √n`. See `blueprint/E_counting.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

variable {B : ℝ} {n : ℕ} {Λ : Finset ℂ}

/-- The difference of two powers. -/
private theorem norm_pow_sub_pow_le_add (a b : ℂ) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ * n * (‖a‖ ^ (n - 1) + ‖b‖ ^ (n - 1)) := by
  rw [← (Commute.all a b).mul_geom_sum₂ n, norm_mul, mul_assoc]
  gcongr
  refine (norm_sum_le_of_le (f := fun i ↦ a ^ i * b ^ (n - 1 - i)) _
    (n := fun _ ↦ ‖a‖ ^ (n - 1) + ‖b‖ ^ (n - 1)) fun i hi ↦ ?_).trans_eq (by simp [mul_add])
  have hi' : i + (n - 1 - i) = n - 1 := by have := Finset.mem_range.1 hi; omega
  have := norm_nonneg a
  have := norm_nonneg b
  rw [norm_mul, norm_pow, norm_pow]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · calc _ ≤ ‖b‖ ^ i * ‖b‖ ^ (n - 1 - i) := by gcongr
      _ = ‖b‖ ^ (n - 1) := by rw [← pow_add, hi']
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · calc _ ≤ ‖a‖ ^ i * ‖a‖ ^ (n - 1 - i) := by gcongr
      _ = ‖a‖ ^ (n - 1) := by rw [← pow_add, hi']
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The weighted mass of a section around a point. -/
private noncomputable def mass (n : ℕ) (F : ℂ → ℂ) (p : ℂ) : ℝ :=
  ∫ u, ‖coh p u‖ ^ (n - 1) * (2 * chord p u ^ 2 + 2 / n) * ‖F u‖ ^ 2 ∂sphereMeasure

private theorem mass_nonneg (n : ℕ) (F : ℂ → ℂ) (p : ℂ) : 0 ≤ mass n F p :=
  integral_nonneg fun u ↦ by positivity

private theorem integrable_mass {n : ℕ} {F : ℂ → ℂ} (hF : IsSection n F) (p : ℂ) :
    Integrable (fun u ↦ ‖coh p u‖ ^ (n - 1) * (2 * chord p u ^ 2 + 2 / n) * ‖F u‖ ^ 2)
      sphereMeasure := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have h3 := hF.continuous
  refine integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * (2 * 1 + 2 / n) * M ^ 2)
    fun u ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact norm_coh_pow_le_one _ _ _
  · exact chord_sq_le_one _ _
  · exact hM u

/-- The sum of the masses over the points. -/
private theorem sum_mass_le (h : IsBesselAt B n Λ) (hB : 0 ≤ B) (hn : 2 ≤ n) {F : ℂ → ℂ}
    (hF : IsSection n F) :
    ∑ p ∈ Λ, mass n F p ≤ 160 * B / (n + 1) * ∫ u, ‖F u‖ ^ 2 ∂sphereMeasure := by
  have hi := hF.integrable_norm_sq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [mass]
  rw [← integral_finsetSum _ fun p _ ↦ integrable_mass hF p, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun p _ ↦ integrable_mass hF p)
    (hi.const_mul _) fun u ↦ ?_
  simp only [← Finset.sum_mul]
  gcongr
  refine (h.sum_error_le (by omega) zero_le_two (by positivity) u).trans ?_
  have : 8 * (2 / (n : ℝ)) ≤ 32 / (n + 1) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]; linarith
  calc _ ≤ B * (64 * 2 / (n + 1) + 32 / (n + 1)) := by gcongr
    _ = _ := by ring

/-- The pointwise inequality for two close points. -/
private theorem norm_le_of_close (hn : 2 ≤ n) {F : ℂ → ℂ} (hF : IsSection n F) {η : ℝ}
    (_ : 0 ≤ η) {z ζ : ℂ} (hd : chord z ζ ≤ η / √n) :
    ‖F z‖ ≤ ‖F ζ‖ + (n + 1) * (n * (η / √n)) *
      ∫ u, (‖coh z u‖ ^ (n - 1) + ‖coh ζ u‖ ^ (n - 1)) * (chord ζ u * ‖F u‖)
        ∂sphereMeasure := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hcF := hF.continuous
  have : 0 < n := by omega
  set X : ℂ → ℝ := fun u ↦ ‖coh z u‖ ^ (n - 1) + ‖coh ζ u‖ ^ (n - 1)
  have hX0 (u) : 0 ≤ X u := by positivity
  have i2 : Integrable (fun u ↦ X u * (chord ζ u * ‖F u‖)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 2 * (1 * M)) fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hX0 u)
        (mul_nonneg (chord_nonneg _ _) (norm_nonneg _)))]
      have h1 := norm_coh_pow_le_one z u (n - 1)
      have h2 := norm_coh_pow_le_one ζ u (n - 1)
      exact mul_le_mul (by simp only [X]; linarith)
        (mul_le_mul (chord_le_one _ _) (hM u) (norm_nonneg _) zero_le_one)
        (mul_nonneg (chord_nonneg _ _) (norm_nonneg _)) zero_le_two
  have k (p : ℂ) : Integrable (fun u ↦ coh p u ^ n * F u) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * M) fun u ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (hM u) (norm_nonneg _) zero_le_one
  have e : F z - coh z ζ ^ n * F ζ =
      (n + 1) * ∫ u, (coh z u ^ n - (coh z ζ * coh ζ u) ^ n) * F u ∂sphereMeasure := by
    rw [← hF.reproducing z, ← hF.reproducing ζ, mul_left_comm, ← mul_sub,
      ← integral_const_mul, ← integral_sub (k z) ((k ζ).const_mul _)]
    congr 1
    exact integral_congr_ae (.of_forall fun u ↦ by simp only [mul_pow]; ring)
  have b (u : ℂ) : ‖(coh z u ^ n - (coh z ζ * coh ζ u) ^ n) * F u‖ ≤
      n * (η / √n) * (X u * (chord ζ u * ‖F u‖)) := by
    have h2 : ‖coh z ζ * coh ζ u‖ ≤ ‖coh ζ u‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_coh_le_one z ζ)
    have h3 : ‖coh z u ^ n - (coh z ζ * coh ζ u) ^ n‖ ≤
        ‖coh z u - coh z ζ * coh ζ u‖ * n * X u := by
      refine (norm_pow_sub_pow_le_add _ _ n).trans ?_
      simp only [X]
      gcongr
    rw [norm_coh_sub_mul] at h3
    rw [norm_mul]
    calc _ ≤ chord z ζ * chord ζ u * n * X u * ‖F u‖ := by gcongr
      _ ≤ η / √n * chord ζ u * n * X u * ‖F u‖ := by
          have := chord_nonneg ζ u; have := hX0 u; gcongr
      _ = _ := by ring
  have h4 : ‖∫ u, (coh z u ^ n - (coh z ζ * coh ζ u) ^ n) * F u ∂sphereMeasure‖ ≤
      n * (η / √n) * ∫ u, X u * (chord ζ u * ‖F u‖) ∂sphereMeasure := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (i2.const_mul _) (.of_forall b)
  calc ‖F z‖ = ‖coh z ζ ^ n * F ζ + (F z - coh z ζ ^ n * F ζ)‖ := by congr 1; ring
    _ ≤ ‖coh z ζ ^ n * F ζ‖ + ‖F z - coh z ζ ^ n * F ζ‖ := norm_add_le _ _
    _ ≤ ‖F ζ‖ + (n + 1) * (n * (η / √n) * ∫ u, X u * (chord ζ u * ‖F u‖) ∂sphereMeasure) := by
        gcongr
        · rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_coh_pow_le_one _ _ _)
        · rw [e, norm_mul, norm_natCast_add_one]; gcongr
    _ = _ := by ring

/-- Cauchy–Schwarz for the integral in `norm_le_of_close`. -/
private theorem sq_integral_close_le (hn : 2 ≤ n) {F : ℂ → ℂ} (hF : IsSection n F) {z ζ : ℂ}
    (hr : chord z ζ ^ 2 ≤ 1 / n) :
    (∫ u, (‖coh z u‖ ^ (n - 1) + ‖coh ζ u‖ ^ (n - 1)) * (chord ζ u * ‖F u‖)
        ∂sphereMeasure) ^ 2 ≤ 16 / (n + 1) * (mass n F z + mass n F ζ) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hcF := hF.continuous
  have := (norm_nonneg _).trans (hM 0)
  set X : ℂ → ℝ := fun u ↦ ‖coh z u‖ ^ (n - 1) + ‖coh ζ u‖ ^ (n - 1)
  set f : ℂ → ℝ := fun u ↦ chord ζ u * ‖F u‖
  have hX0 (u) : 0 ≤ X u := by positivity
  have hX2 (u) : X u ≤ 2 := by
    have h1 := norm_coh_pow_le_one z u (n - 1)
    have h2 := norm_coh_pow_le_one ζ u (n - 1)
    simp only [X]; linarith
  have hf0 (u) : 0 ≤ f u := mul_nonneg (chord_nonneg _ _) (norm_nonneg _)
  have hfM (u) : f u ≤ 1 * M := by
    exact mul_le_mul (chord_le_one _ _) (hM u) (norm_nonneg _) zero_le_one
  have hXc : Continuous X := by fun_prop
  have hfc : Continuous f := by fun_prop
  have i1 : Integrable X sphereMeasure :=
    integrable_of_continuous_of_norm_le hXc (M := 2) fun u ↦ by
      rw [Real.norm_of_nonneg (hX0 u)]; exact hX2 u
  have i2 : Integrable (fun u ↦ X u * f u) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 2 * (1 * M)) fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hX0 u) (hf0 u))]
      exact mul_le_mul (hX2 u) (hfM u) (hf0 u) zero_le_two
  have i3 : Integrable (fun u ↦ X u * f u ^ 2) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 2 * (1 * M) ^ 2) fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hX0 u) (sq_nonneg _))]
      exact mul_le_mul (hX2 u) (pow_le_pow_left₀ (hf0 u) (hfM u) 2) (sq_nonneg _) zero_le_two
  refine (sq_integral_mul_le hX0 i1 i2 i3).trans ?_
  have hX : ∫ u, X u ∂sphereMeasure ≤ 16 / (n + 1) := by
    have h (p : ℂ) : ∫ u, ‖coh p u‖ ^ (n - 1) ∂sphereMeasure ≤ 8 / (n + 1) := by
      have := integral_error_le (n := n) (j := n - 1) (by omega) le_rfl zero_le_one p
      simp only [zero_mul, zero_add, mul_one, mul_zero, zero_div] at this
      refine (integral_congr_ae (.of_forall fun u ↦ ?_)).trans_le this
      simp only [← conj_coh p u, Complex.norm_conj]
    have i (p : ℂ) : Integrable (fun u ↦ ‖coh p u‖ ^ (n - 1)) sphereMeasure :=
      integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun u ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_coh_pow_le_one _ _ _
    simp only [X]
    rw [integral_add (i z) (i ζ)]
    calc _ ≤ 8 / ((n : ℝ) + 1) + 8 / (n + 1) := add_le_add (h z) (h ζ)
      _ = _ := by ring
  have hT : ∫ u, X u * f u ^ 2 ∂sphereMeasure ≤ mass n F z + mass n F ζ := by
    rw [mass, mass, ← integral_add (integrable_mass hF z) (integrable_mass hF ζ)]
    refine integral_mono i3 ((integrable_mass hF z).add (integrable_mass hF ζ)) fun u ↦ ?_
    have ht : chord ζ u ^ 2 ≤ 2 * chord z u ^ 2 + 2 / n := by
      have h1 := chord_triangle ζ z u
      rw [chord_comm ζ z] at h1
      have h0 := chord_nonneg ζ u
      calc chord ζ u ^ 2 ≤ (chord z ζ + chord z u) ^ 2 := by gcongr
        _ ≤ 2 * chord z u ^ 2 + 2 * chord z ζ ^ 2 := by
            nlinarith [sq_nonneg (chord z ζ - chord z u)]
        _ ≤ 2 * chord z u ^ 2 + 2 * (1 / n) := by gcongr
        _ = _ := by ring
    have ht' : chord ζ u ^ 2 ≤ 2 * chord ζ u ^ 2 + 2 / n := by
      have : 0 ≤ 2 / (n : ℝ) := by positivity
      nlinarith [sq_nonneg (chord ζ u)]
    calc X u * f u ^ 2 = ‖coh z u‖ ^ (n - 1) * chord ζ u ^ 2 * ‖F u‖ ^ 2 +
          ‖coh ζ u‖ ^ (n - 1) * chord ζ u ^ 2 * ‖F u‖ ^ 2 := by simp only [X, f]; ring
      _ ≤ _ := by gcongr
  exact mul_le_mul hX hT (integral_nonneg fun u ↦ mul_nonneg (hX0 u) (sq_nonneg _))
    (by positivity)

/-- The values of a section at two points at distance at most `η / √n`. -/
private theorem norm_sq_le_of_close (hn : 2 ≤ n) {F : ℂ → ℂ} (hF : IsSection n F) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) {z ζ : ℂ} (hd : chord z ζ ≤ η / √n) :
    ‖F z‖ ^ 2 ≤ 2 * ‖F ζ‖ ^ 2 +
      32 * (n + 1) * n * η ^ 2 * (mass n F z + mass n F ζ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : chord z ζ ^ 2 ≤ 1 / n := by
    calc chord z ζ ^ 2 ≤ (η / √n) ^ 2 := by gcongr; exact chord_nonneg _ _
      _ = η ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn0.le]
      _ ≤ 1 / n := by gcongr; exact pow_le_one₀ hη hη1
  have step1 := norm_le_of_close hn hF hη hd
  have step2 := sq_integral_close_le hn hF hr
  set J := ∫ u, (‖coh z u‖ ^ (n - 1) + ‖coh ζ u‖ ^ (n - 1)) * (chord ζ u * ‖F u‖)
    ∂sphereMeasure
  have : 0 ≤ J := integral_nonneg fun u ↦
    mul_nonneg (by positivity) (mul_nonneg (chord_nonneg _ _) (norm_nonneg _))
  calc ‖F z‖ ^ 2 ≤ (‖F ζ‖ + (n + 1) * (n * (η / √n)) * J) ^ 2 := by gcongr
    _ ≤ 2 * ‖F ζ‖ ^ 2 + 2 * ((n + 1) * (n * (η / √n)) * J) ^ 2 := by
        nlinarith [sq_nonneg (‖F ζ‖ - (n + 1) * (n * (η / √n)) * J)]
    _ = 2 * ‖F ζ‖ ^ 2 + 2 * ((n + 1) ^ 2 * n * η ^ 2) * J ^ 2 := by
        have : (n * (η / √(n : ℝ))) ^ 2 = n * η ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hn0.le]; field_simp
        rw [mul_pow, mul_pow, this]; ring
    _ ≤ 2 * ‖F ζ‖ ^ 2 + 2 * ((n + 1) ^ 2 * n * η ^ 2) *
          (16 / (n + 1) * (mass n F z + mass n F ζ)) := by gcongr
    _ = _ := by field_simp; ring

/-- A maximal separated subset. -/
private theorem exists_net (Λ : Finset ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ Λ' ⊆ Λ, (∀ z ∈ Λ', ∀ w ∈ Λ', z ≠ w → r ≤ chord z w) ∧
      ∀ z ∈ Λ, ∃ w ∈ Λ', chord z w < r := by
  classical
  induction Λ using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a Λ ha ih =>
    obtain ⟨Λ', h1, h2, h3⟩ := ih
    by_cases h : ∃ w ∈ Λ', chord a w < r
    · refine ⟨Λ', h1.trans (Finset.subset_insert _ _), h2, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      exacts [h, h3 z hz]
    · push Not at h
      refine ⟨insert a Λ', Finset.insert_subset_insert _ h1, fun z hz w hw hzw ↦ ?_,
        fun z hz ↦ ?_⟩
      · rcases Finset.mem_insert.1 hz with rfl | hz' <;>
          rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact absurd rfl hzw
        · exact h w hw'
        · rw [chord_comm]; exact h z hz'
        · exact h2 z hz' w hw' hzw
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨z, by simp, by rwa [chord_eq_zero_iff.2 rfl]⟩
        · obtain ⟨w, hw, hzw⟩ := h3 z hz
          exact ⟨w, Finset.mem_insert_of_mem hw, hzw⟩

/-- A finite set is separated. -/
private theorem exists_pos_le_chord (Λ : Finset ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε ≤ chord z w := by
  have key (s : Finset (ℂ × ℂ)) (hs : ∀ p ∈ s, 0 < chord p.1 p.2) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ s, ε ≤ chord p.1 p.2 := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨p, hp, h⟩ := s.exists_min_image (fun p ↦ chord p.1 p.2) hne
      exact ⟨_, hs p hp, h⟩
  classical
  obtain ⟨ε, h0, h⟩ := key Λ.offDiag fun p hp ↦ (chord_nonneg _ _).lt_of_ne fun h0 ↦
    (Finset.mem_offDiag.1 hp).2.2 (chord_eq_zero_iff.1 h0.symm)
  exact ⟨ε, h0, fun z hz w hw hzw ↦ h (z, w) (Finset.mem_offDiag.2 ⟨hz, hw, hzw⟩)⟩

/-- The number of points in a disc of radius `1 / √n`. -/
private theorem card_disc_le (h : IsBesselAt B n Λ) (hB : 0 ≤ B) (hn : 1 ≤ n) (ζ : ℂ) {s : Finset ℂ}
    (hs : s ⊆ Λ) (hd : ∀ z ∈ s, chord z ζ ^ 2 ≤ 1 / n) : (s.card : ℝ) ≤ 4 * B := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  have hl' : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) + 1) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * (n / 2 + 1))
  have h1 := h.sum_norm_coh_pow_le (Nat.div_le_self n 2) ζ
  have h2 : B * (n + 1) / ((n / 2 : ℕ) + 1) ≤ 2 * B := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 (z) (hz : z ∈ s) : (1 / 2 : ℝ) ≤ ‖coh z ζ‖ ^ (2 * (n / 2)) := by
    rw [pow_mul, norm_coh_sq]
    have h4 := hd z hz
    have h5 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
    calc (1 / 2 : ℝ) ≤ 1 + (n / 2 : ℕ) * (-(1 / n)) := by
          have : ((n / 2 : ℕ) : ℝ) * (1 / n) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ hn0]; linarith
          linarith
      _ ≤ (1 + -(1 / (n : ℝ))) ^ (n / 2) := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by linarith) (by linarith) _
  have h6 : (s.card : ℝ) * (1 / 2) ≤ ∑ z ∈ Λ, ‖coh z ζ‖ ^ (2 * (n / 2)) := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum s _ _ h3).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
  linarith

/-- One generation. -/
private theorem sum_sq_le_net (h : IsBesselAt B n Λ) (hB : 0 ≤ B) (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {Λ' : Finset ℂ} (hs : Λ' ⊆ Λ)
    (hnet : ∀ z ∈ Λ, ∃ w ∈ Λ', chord z w < η / √n) {F : ℂ → ℂ} (hF : IsSection n F) :
    ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ 8 * B * ∑ z ∈ Λ', ‖F z‖ ^ 2 +
      5120 * B * (1 + 4 * B) * η ^ 2 * n * ∫ u, ‖F u‖ ^ 2 ∂sphereMeasure := by
  classical
  choose! π hπ hd using hnet
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have rep (g : ℂ → ℝ) (hg : ∀ z, 0 ≤ g z) :
      ∑ z ∈ Λ, g (π z) ≤ 4 * B * ∑ w ∈ Λ', g w := by
    rw [← Finset.sum_fiberwise_of_maps_to hπ, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    calc _ = ∑ z ∈ Λ with π z = w, g w :=
          Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.1 hz).2]
      _ = ((Λ.filter fun z ↦ π z = w).card : ℝ) * g w := by simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (hg w)
          refine card_disc_le h hB (by omega) w (Finset.filter_subset _ _) fun z hz ↦ ?_
          obtain ⟨hz', rfl⟩ := Finset.mem_filter.1 hz
          calc chord z (π z) ^ 2 ≤ (η / √n) ^ 2 := by
                have := chord_nonneg z (π z); have := (hd z hz').le; gcongr
            _ = η ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn0.le]
            _ ≤ 1 / n := by gcongr; exact pow_le_one₀ hη hη1
  have hm := sum_mass_le h hB hn hF
  have hm' : ∑ z ∈ Λ, mass n F (π z) ≤ 4 * B * ∑ z ∈ Λ, mass n F z :=
    (rep _ (mass_nonneg n F)).trans <| by
      gcongr; exact fun _ _ _ ↦ mass_nonneg _ _ _
  calc _ ≤ ∑ z ∈ Λ, (2 * ‖F (π z)‖ ^ 2 +
        32 * (n + 1) * n * η ^ 2 * (mass n F z + mass n F (π z))) :=
        Finset.sum_le_sum fun z hz ↦ norm_sq_le_of_close hn hF hη hη1 (hd z hz).le
    _ = 2 * ∑ z ∈ Λ, ‖F (π z)‖ ^ 2 + 32 * (n + 1) * n * η ^ 2 *
          (∑ z ∈ Λ, mass n F z + ∑ z ∈ Λ, mass n F (π z)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ ≤ 2 * (4 * B * ∑ w ∈ Λ', ‖F w‖ ^ 2) + 32 * (n + 1) * n * η ^ 2 *
          (160 * B / (n + 1) * ∫ u, ‖F u‖ ^ 2 ∂sphereMeasure +
            4 * B * (160 * B / (n + 1) * ∫ u, ‖F u‖ ^ 2 ∂sphereMeasure)) := by
        have := rep (fun z ↦ ‖F z‖ ^ 2) fun z ↦ by positivity
        have h3 := hm'.trans (mul_le_mul_of_nonneg_left hm (by positivity))
        gcongr
    _ = _ := by field_simp; ring

/-- A sampling family contains a uniformly separated sampling family (p. 376). -/
theorem IsSampling.exists_separated {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    ∃ Z' : ℕ → Finset ℂ, (∀ n, Z' n ⊆ Z n) ∧ IsUniformlySeparated Z' ∧ IsSampling Z' := by
  obtain ⟨C, hC, h⟩ := h
  set K := 5120 * C * (1 + 4 * C) with hK
  have hK0 : 0 < K := by positivity
  set η := 1 / (1 + 2 * K * C) with hηd
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hηd, div_le_one (by positivity)]; linarith [mul_pos hK0 hC]
  have hηK : K * η ^ 2 * C ≤ 1 / 2 := by
    have h1 : K * C * η ≤ 1 / 2 := by
      rw [hηd, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have : 0 ≤ K * C * η := by positivity
    calc K * η ^ 2 * C = K * C * η * η := by ring
      _ ≤ K * C * η * 1 := by gcongr
      _ ≤ _ := by linarith
  have net (n : ℕ) := exists_net (Z n) (r := if n = 0 then 1 else η / √n) (by
    split_ifs with h0
    · exact one_pos
    · have : 0 < n := Nat.pos_of_ne_zero h0
      positivity)
  choose N hN1 hN2 hN3 using net
  obtain ⟨ε, hε, hsep⟩ := exists_pos_le_chord (Z 1)
  refine ⟨fun n ↦ if n ≤ 1 then Z n else N n, fun n ↦ ?_, ?_, max C (16 * C * C),
    lt_max_of_lt_left hC, fun n hn ↦ ?_⟩
  · beta_reduce; split_ifs
    exacts [subset_rfl, hN1 n]
  · refine isUniformlySeparated_iff.2 ⟨min ε η, lt_min hε hη, fun n hn z hz w hw hzw ↦ ?_⟩
    split_ifs at hz hw with h1
    · obtain rfl : n = 1 := le_antisymm h1 hn
      simpa using Or.inl (hsep z hz w hw hzw)
    · refine le_trans ?_ (hN2 n z hz w hw hzw)
      rw [ite_eq_right (by omega)]
      gcongr; exact min_le_right _ _
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := isSamplingAt_iff.1 (h n hn)
    refine isSamplingAt_iff.2 fun F hF ↦ ?_
    obtain ⟨h1, h2⟩ := hs F hF
    have hsub : (if n ≤ 1 then Z n else N n) ⊆ Z n := by
      split_ifs
      exacts [subset_rfl, hN1 n]
    have hinv : (max C (16 * C * C))⁻¹ ≤ C⁻¹ := inv_anti₀ hC (le_max_left _ _)
    refine ⟨le_trans ?_ h1, ?_⟩
    · gcongr
    · dsimp only
      split_ifs with h1n
      · refine h2.trans ?_
        gcongr; exact le_max_left _ _
      · have hnet := hN3 n
        simp only [ite_eq_right (by omega : ¬ n = 0)] at hnet
        have h3 := sum_sq_le_net ((h n hn).isBesselAt hC hn) hC.le (by omega) hη.le hη1
          (hN1 n) hnet hF
        rw [← hK] at h3
        have h4 : K * η ^ 2 * n * ∫ u, ‖F u‖ ^ 2 ∂sphereMeasure ≤
            1 / 2 * ∑ z ∈ Z n, ‖F z‖ ^ 2 := by
          calc _ ≤ K * η ^ 2 * n * (C / n * ∑ z ∈ Z n, ‖F z‖ ^ 2) := by gcongr
            _ = K * η ^ 2 * C * ∑ z ∈ Z n, ‖F z‖ ^ 2 := by field_simp
            _ ≤ _ := by gcongr
        have h5 : ∑ z ∈ Z n, ‖F z‖ ^ 2 ≤ 16 * C * ∑ z ∈ N n, ‖F z‖ ^ 2 := by linarith
        calc _ ≤ C / n * (16 * C * ∑ z ∈ N n, ‖F z‖ ^ 2) := h2.trans (by gcongr)
          _ = 16 * C * C / n * ∑ z ∈ N n, ‖F z‖ ^ 2 := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _

end SamplingPolynomials
