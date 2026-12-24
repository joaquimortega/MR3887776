/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Sections
public import SamplingPolynomials.Kernel

/-!
# Bessel sequences, sums over the points, and separation (p. 375–376)

The upper inequality in the definitions of sampling and interpolation passes to all lower levels
with the same constant, and bounds the sums `∑ |coh z w|^(2l)` over the points. Then: the two forms
of the uniform separation and the two forms of the interpolation property. The reduction to
separated families is in `Separation`. See `blueprint/E_counting.md`.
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
  intro F hF
  have h1 := (isSamplingAt_iff.1 h F hF).1
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 ≤ ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := integral_nonneg fun z ↦ by positivity
  calc _ = C * n * (C⁻¹ / n * ∑ z ∈ Λ, ‖F z‖ ^ 2) := by field_simp
    _ ≤ C * n * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := by gcongr
    _ ≤ _ := by gcongr; linarith

/-- The norm of a combination of the vectors `Φₙ(w)` is that of the combination of kernels. -/
private theorem norm_sq_sum_smul_coherentVector (n : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    ‖∑ w ∈ Λ, a w • coherentVector n w‖ ^ 2 =
      (n + 1) ^ 2 * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
  rw [← (isCoherent_coherentVector n).integral_norm_sq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have : inner ℂ (coherentVector n z) (∑ w ∈ Λ, a w • coherentVector n w) =
      (n + 1) * ∑ w ∈ Λ, a w * coh z w ^ n := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [inner_smul_right, inner_coherentVector]
    ring
  simp only [this, norm_mul, norm_natCast_add_one, mul_pow]

/-- The right inequality of Definition 1.2 is a Bessel inequality. -/
theorem IsInterpolatingAt.isBesselAt (hC : 0 < C) (hn : 1 ≤ n) (h : IsInterpolatingAt C n Λ) :
    IsBesselAt (2 * C) n Λ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro F hF
  obtain ⟨u, hu⟩ := isSection_iff_exists_inner.1 hF
  have hI : ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure = ‖u‖ ^ 2 := by
    simp only [hu]; exact (isCoherent_coherentVector n).integral_norm_sq u
  set c : ℝ := (√(n + 1))⁻¹ with hc
  have hc2 : c ^ 2 = ((n : ℝ) + 1)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
  let x (w : Λ) : EuclideanSpace ℂ (Fin (n + 1)) := (c : ℂ) • coherentVector n w
  have riesz (a : Λ → ℂ) : ‖∑ w, a w • x w‖ ^ 2 ≤ 2 * C * ∑ w, ‖a w‖ ^ 2 := by
    let b (w : ℂ) : ℂ := if hw : w ∈ Λ then a ⟨w, hw⟩ else 0
    have hb (w : Λ) : b w = a w := by simp [b]
    have e1 : ∑ w, a w • x w = (c : ℂ) • ∑ w ∈ Λ, b w • coherentVector n w := by
      rw [Finset.smul_sum, ← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [x, hb, smul_comm (a w)]
    have e2 : ∑ w, ‖a w‖ ^ 2 = ∑ w ∈ Λ, ‖b w‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ]; simp only [hb]
    have hup := (isInterpolatingAt_iff.1 h b).2
    rw [e1, e2, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc2,
      norm_sq_sum_smul_coherentVector]
    set S := ∑ w ∈ Λ, ‖b w‖ ^ 2
    have : 0 ≤ S := by positivity
    calc _ = (n + 1) * ∫ z, ‖∑ w ∈ Λ, b w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
          field_simp
      _ ≤ (n + 1) * (C / n * S) := by gcongr
      _ ≤ (2 * n) * (C / n * S) := by gcongr; linarith
      _ = 2 * C * S := by field_simp
  have hbes := (sum_norm_inner_sq_le_iff (by positivity)).2 riesz u
  have e3 (w : Λ) : ‖inner ℂ (x w) u‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ‖F w‖ ^ 2 := by
    rw [hu, inner_smul_left, norm_mul, mul_pow, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hc2]
  simp only [e3] at hbes
  rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun w ↦ ‖F w‖ ^ 2),
    inv_mul_le_iff₀ (by positivity)] at hbes
  rw [hI]
  linarith

/-- A Bessel inequality for `Hₙ` gives one for `Hₘ`, `m ≤ n`, with the same constant. -/
theorem IsBesselAt.sum_norm_sq_le (h : IsBesselAt B n Λ) {m : ℕ} (hm : m ≤ n) {F : ℂ → ℂ}
    (hF : IsSection m F) :
    ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ B * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 (w : ℂ) : ∑ z ∈ Λ, ‖F z‖ ^ 2 * ‖coh z w‖ ^ (2 * j) ≤
      B * ((m + j : ℕ) + 1) * ∫ z, ‖F z‖ ^ 2 * ‖coh z w‖ ^ (2 * j) ∂sphereMeasure := by
    have := h _ (hF.mul (isSection_coh_pow j w))
    simpa only [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2] using this
  have i2 : Integrable (fun p : ℂ × ℂ ↦ ‖F p.2‖ ^ 2 * ‖coh p.2 p.1‖ ^ (2 * j))
      (Measure.prod sphereMeasure sphereMeasure) :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := M ^ 2 * 1) fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2) (norm_coh_pow_le_one _ _ _)
        (by positivity) (by positivity)
  have i1 (z : ℂ) : Integrable (fun w ↦ ‖F z‖ ^ 2 * ‖coh z w‖ ^ (2 * j)) sphereMeasure :=
    (integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _).const_mul _
  have h2 := integral_mono (integrable_finsetSum Λ fun z _ ↦ i1 z)
    (i2.integral_prod_left.const_mul _) h1
  rw [integral_finsetSum _ fun z _ ↦ i1 z, integral_const_mul, integral_integral_swap i2] at h2
  simp only [integral_const_mul, integral_norm_coh_pow_right, integral_mul_const] at h2
  rw [← Finset.sum_mul, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- The sums of the powers of `|coh z w|` over the points of a Bessel sequence. -/
theorem IsBesselAt.sum_norm_coh_pow_le (h : IsBesselAt B n Λ) {l : ℕ} (hl : l ≤ n) (z : ℂ) :
    ∑ w ∈ Λ, ‖coh w z‖ ^ (2 * l) ≤ B * (n + 1) / (l + 1) := by
  have := h.sum_norm_sq_le hl (isSection_coh_pow l z)
  simp only [norm_pow, ← pow_mul, mul_comm l 2, integral_norm_coh_pow] at this
  rwa [mul_one_div] at this

/-- The constant of a Bessel inequality is not negative. -/
private theorem IsBesselAt.nonneg (h : IsBesselAt B n Λ) : 0 ≤ B := by
  have h1 := h.sum_norm_coh_pow_le le_rfl 0
  rw [mul_div_cancel_right₀ _ (by positivity)] at h1
  exact (Finset.sum_nonneg fun z _ ↦ by positivity).trans h1

/-- `s ^ l (1 - s) ≤ 1 / (l + 1)`. -/
private theorem pow_mul_one_sub_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (l : ℕ) :
    s ^ l * (1 - s) ≤ 1 / (l + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have h : ((l : ℝ) + 1) * s ^ l ≤ ∑ i ∈ Finset.range (l + 1), s ^ i := by
    have := Finset.card_nsmul_le_sum (Finset.range (l + 1)) (fun i ↦ s ^ i) (s ^ l)
      fun i hi ↦ pow_le_pow_of_le_one h0 h1 (by simp at hi; omega)
    simpa using this
  have h2 := mul_neg_geom_sum s (l + 1)
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 h1), pow_nonneg h0 (l + 1)]

/-- The pointwise estimate behind `sum_error_le` and `integral_error_le`. -/
private theorem error_le {j l : ℕ} (hj : 4 * l ≤ j) {P e : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (w z : ℂ) :
    ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e) ≤ ‖coh w z‖ ^ (2 * l) * (P / (l + 1) + e) := by
  have h0 := norm_nonneg (coh w z)
  have h1 := norm_coh_le_one w z
  have h2 : ‖coh w z‖ ^ j ≤ ‖coh w z‖ ^ (2 * l) * ‖coh w z‖ ^ (2 * l) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  have h3 : ‖coh w z‖ ^ j ≤ ‖coh w z‖ ^ (2 * l) := pow_le_pow_of_le_one h0 h1 (by omega)
  have h4 : ‖coh w z‖ ^ (2 * l) * chord w z ^ 2 ≤ 1 / (l + 1) := by
    rw [show chord w z ^ 2 = 1 - ‖coh w z‖ ^ 2 by rw [norm_coh_sq]; ring, pow_mul]
    exact pow_mul_one_sub_le (by positivity) (pow_le_one₀ h0 h1) l
  calc ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e)
      = P * (‖coh w z‖ ^ j * chord w z ^ 2) + ‖coh w z‖ ^ j * e := by ring
    _ ≤ P * (‖coh w z‖ ^ (2 * l) * ‖coh w z‖ ^ (2 * l) * chord w z ^ 2) +
          ‖coh w z‖ ^ (2 * l) * e := by gcongr
    _ = P * (‖coh w z‖ ^ (2 * l) * (‖coh w z‖ ^ (2 * l) * chord w z ^ 2)) +
          ‖coh w z‖ ^ (2 * l) * e := by ring
    _ ≤ P * (‖coh w z‖ ^ (2 * l) * (1 / (l + 1))) + ‖coh w z‖ ^ (2 * l) * e := by gcongr
    _ = _ := by ring

/-- The constants of both error bounds. -/
private theorem const_le (n : ℕ) {P e : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) :
    (P / ((n / 8 : ℕ) + 1) + e) * (1 / ((n / 8 : ℕ) + 1)) ≤
      (64 * P / (n + 1) + 8 * e) / (n + 1) := by
  have h : (1 : ℝ) / ((n / 8 : ℕ) + 1) ≤ 8 / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 1 * (n + 1) ≤ 8 * (n / 8 + 1))
  calc _ = (P * (1 / ((n / 8 : ℕ) + 1)) + e) * (1 / ((n / 8 : ℕ) + 1)) := by ring
    _ ≤ (P * (8 / (n + 1)) + e) * (8 / (n + 1)) := by gcongr
    _ = _ := by ring

/-- The estimate used in Schur's test, for sums over the points. -/
theorem IsBesselAt.sum_error_le (h : IsBesselAt B n Λ) {j : ℕ} (hj : n ≤ 2 * j) {P e : ℝ}
    (hP : 0 ≤ P) (he : 0 ≤ e) (z : ℂ) :
    ∑ w ∈ Λ, ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e) ≤ B * (64 * P / (n + 1) + 8 * e) := by
  have hB := h.nonneg
  calc _ ≤ ∑ w ∈ Λ, ‖coh w z‖ ^ (2 * (n / 8)) * (P / ((n / 8 : ℕ) + 1) + e) :=
        Finset.sum_le_sum fun w _ ↦ error_le (by omega) hP he w z
    _ ≤ B * (n + 1) / ((n / 8 : ℕ) + 1) * (P / ((n / 8 : ℕ) + 1) + e) := by
        rw [← Finset.sum_mul]
        gcongr
        exact h.sum_norm_coh_pow_le (Nat.div_le_self _ _) z
    _ = B * (n + 1) * ((P / ((n / 8 : ℕ) + 1) + e) * (1 / ((n / 8 : ℕ) + 1))) := by ring
    _ ≤ B * (n + 1) * ((64 * P / (n + 1) + 8 * e) / (n + 1)) := by
        gcongr; exact const_le n hP he
    _ = _ := by field_simp

/-- The estimate used in Schur's test, for integrals. -/
theorem integral_error_le {j : ℕ} (hj : n ≤ 2 * j) {P e : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (z : ℂ) :
    ∫ w, ‖coh w z‖ ^ j * (P * chord w z ^ 2 + e) ∂sphereMeasure ≤
      (64 * P / (n + 1) + 8 * e) / (n + 1) := by
  have hb (w : ℂ) (i : ℕ) : ‖coh w z‖ ^ i ≤ 1 := norm_coh_pow_le_one w z i
  calc _ ≤ ∫ w, ‖coh w z‖ ^ (2 * (n / 8)) * (P / ((n / 8 : ℕ) + 1) + e) ∂sphereMeasure := by
        refine integral_mono (integrable_of_continuous_of_norm_le (by fun_prop) (M := P + e)
          fun w ↦ ?_)
          (integrable_of_continuous_of_norm_le (by fun_prop) (M := P / ((n / 8 : ℕ) + 1) + e)
            fun w ↦ ?_)
          fun w ↦ error_le (by omega) hP he w z
        · have h1 := chord_sq_le_one w z
          rw [Real.norm_of_nonneg (by positivity)]
          calc _ ≤ 1 * (P * 1 + e) := by gcongr; exact hb w j
            _ = _ := by ring
        · rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (by positivity) (hb w _)
    _ = (P / ((n / 8 : ℕ) + 1) + e) * (1 / ((n / 8 : ℕ) + 1)) := by
        rw [integral_mul_const, integral_norm_coh_pow, mul_comm]
    _ ≤ _ := const_le n hP he

/-- Schur's test for the kernel. -/
private theorem isBesselAt_of_schur {K : ℝ} (hK : ∀ z, ∑ w ∈ Λ, ‖coh w z‖ ^ n ≤ K) :
    IsBesselAt (2 * K) n Λ := by
  intro F hF
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  have b1 (ζ : ℂ) (z) : ‖‖coh ζ z‖ ^ n‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have j1 (ζ) : Integrable (fun z ↦ ‖coh ζ z‖ ^ n) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (b1 ζ)
  have hF2 (z) : ‖‖F z‖ ^ 2‖ ≤ M ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hM z
  have j0 : Integrable (fun z ↦ ‖F z‖ ^ 2) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) hF2
  have j3 (ζ) : Integrable (fun z ↦ ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * M ^ 2) fun z ↦ by
      rw [norm_mul]; exact mul_le_mul (b1 ζ z) (hF2 z) (norm_nonneg _) zero_le_one
  have j2 (ζ) : Integrable (fun z ↦ ‖coh ζ z‖ ^ n * ‖F z‖) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * M) fun z ↦ by
      rw [norm_mul, norm_norm]
      exact mul_le_mul (b1 ζ z) (hM z) (norm_nonneg _) zero_le_one
  have cs (ζ) := sq_integral_mul_le (μ := sphereMeasure) (fun z ↦ by positivity)
    (j1 ζ) (j2 ζ) (j3 ζ)
  have pt (ζ) : ‖F ζ‖ ^ 2 ≤ 2 * (n + 1) * ∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 ∂sphereMeasure := by
    have h1 : ‖F ζ‖ ≤ (n + 1) * ∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ∂sphereMeasure := by
      rw [← hF.reproducing ζ, norm_mul, norm_natCast_add_one]
      gcongr
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
      simp only [norm_mul, norm_pow]
    calc _ ≤ ((n + 1) * ∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ∂sphereMeasure) ^ 2 := by gcongr
      _ = (n + 1) ^ 2 * (∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ∂sphereMeasure) ^ 2 := by ring
      _ ≤ (n + 1) ^ 2 * (2 / (n + 1) * ∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 ∂sphereMeasure) :=
          mul_le_mul_of_nonneg_left ((cs ζ).trans (mul_le_mul_of_nonneg_right
            (integral_norm_coh_le n ζ)
            (integral_nonneg fun z ↦ by positivity))) (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ ζ ∈ Λ, 2 * (n + 1) * ∫ z, ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 ∂sphereMeasure :=
        Finset.sum_le_sum fun ζ _ ↦ pt ζ
    _ = 2 * (n + 1) * ∫ z, ∑ ζ ∈ Λ, ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 ∂sphereMeasure := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun ζ _ ↦ j3 ζ]
    _ ≤ 2 * (n + 1) * ∫ z, K * ‖F z‖ ^ 2 ∂sphereMeasure := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun ζ _ ↦ j3 ζ)
          (j0.const_mul _) fun z ↦ ?_) (by positivity)
        simp only [← Finset.sum_mul]
        gcongr; exact hK z
    _ = _ := by rw [integral_const_mul]; ring

/-- A Bessel inequality for `Hₙ` gives one for `Hₘ`, `m ≥ n`. -/
theorem IsBesselAt.of_le (h : IsBesselAt B n Λ) {m : ℕ} (hm : n ≤ m) :
    IsBesselAt (4 * B) m Λ := by
  have half : (1 : ℝ) / ((n / 2 : ℕ) + 1) ≤ 2 / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 1 * (n + 1) ≤ 2 * (n / 2 + 1))
  have hB := h.nonneg
  rw [show 4 * B = 2 * (2 * B) by ring]
  refine isBesselAt_of_schur fun z ↦ ?_
  calc _ ≤ ∑ w ∈ Λ, ‖coh w z‖ ^ (2 * (n / 2)) := Finset.sum_le_sum fun w _ ↦
        pow_le_pow_of_le_one (norm_nonneg _) (norm_coh_le_one _ _) (by omega)
    _ ≤ B * (n + 1) / ((n / 2 : ℕ) + 1) := h.sum_norm_coh_pow_le (Nat.div_le_self _ _) z
    _ = B * (n + 1) * (1 / ((n / 2 : ℕ) + 1)) := by ring
    _ ≤ B * (n + 1) * (2 / (n + 1)) :=
        mul_le_mul_of_nonneg_left half (by positivity)
    _ = _ := by field_simp

/-! ## Separation -/

/-- The two forms of the uniform separation on p. 376. -/
theorem isUniformlySeparated_iff {Z : ℕ → Finset ℂ} :
    IsUniformlySeparated Z ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Z n, ∀ w ∈ Z n, z ≠ w →
      ε / √n ≤ chord z w := by
  have e (n : ℕ) (z w : ℂ) : ‖scalarProduct n (normalizedKernel n z) (normalizedKernel n w)‖ ^ 2 =
      (1 - chord z w ^ 2) ^ n := by
    rw [scalarProduct_normalizedKernel, norm_pow, ← pow_mul, mul_comm n 2, pow_mul, norm_coh_sq,
      chord_comm]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨√δ, by positivity, fun n hn z hz w hw hzw ↦ ?_⟩
    have h1 := h n hn z hz w hw hzw
    set x := ‖scalarProduct n (normalizedKernel n z) (normalizedKernel n w)‖
    have hx : 0 ≤ x := norm_nonneg _
    have h2 : (1 + n * (-chord z w ^ 2) : ℝ) ≤ (1 + -chord z w ^ 2) ^ n := by
      have := pow_le_one₀ (n := 2) (chord_nonneg z w) (chord_le_one z w)
      exact one_add_mul_le_pow (by linarith) n
    rw [← sub_eq_add_neg, ← e] at h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (chord_nonneg _ _) (by positivity), ?_⟩
    rw [mul_pow, Real.sq_sqrt hn0.le]
    nlinarith
  · rintro ⟨ε, hε, h⟩
    have h0 : Real.exp (-(ε ^ 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith [sq_pos_of_pos hε])
    refine ⟨(1 - Real.exp (-(ε ^ 2 / 2))) / 2, by linarith, fun n hn z hz w hw hzw ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine lt_of_le_of_lt (b := Real.exp (-(ε ^ 2 / 2))) ?_ (by linarith)
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    have h1 : ε ^ 2 ≤ n * chord z w ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (h n hn z hz w hw hzw) 2
      rwa [div_pow, Real.sq_sqrt hn0.le, div_le_iff₀' hn0] at this
    have h2 := pow_le_one₀ (n := 2) (chord_nonneg z w) (chord_le_one z w)
    calc _ = (1 - chord z w ^ 2) ^ n := e n z w
      _ ≤ Real.exp (-chord z w ^ 2) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (-chord z w ^ 2)]
      _ = Real.exp (-(n * chord z w ^ 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (2 * -(ε ^ 2 / 2)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [two_mul, Real.exp_add, ← sq]

/-- The integral of a Gaussian in the chordal distance. -/
private theorem integral_exp_chord_le {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ∫ u, Real.exp (-(n / 4) * chord u z ^ 2) ∂sphereMeasure ≤ 4 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : -((n : ℝ) / 4) < 0 := by linarith
  have hc : Continuous fun u ↦ Real.exp (-(n / 4) * chord u z ^ 2) := by fun_prop
  have hi : IntegrableOn (fun t ↦ Real.exp (-(n / 4) * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi ha 0
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun u ↦ (Real.exp_pos _).le)
    hc.aestronglyMeasurable,
    lintegral_comp_chord_sq (φ := fun t ↦ ENNReal.ofReal (Real.exp (-(n / 4) * t))) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((lintegral_mono_set Ioo_subset_Ioi_self).trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi ha]
  congr 1
  rw [mul_zero, Real.exp_zero]
  field_simp

/-- A separated set is a Bessel sequence. -/
theorem exists_isBesselAt_of_separated {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) → IsBesselAt B n Λ := by
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨2 * (16 * Real.exp 1 / δ ^ 2), by positivity, fun n hn Λ hsep ↦
    isBesselAt_of_schur fun z ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set ρ := δ / (2 * √n) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith
  have hρ2 : ρ ^ 2 = δ ^ 2 / (4 * n) := by
    rw [hρ, div_pow, mul_pow, Real.sq_sqrt hn0.le]; ring
  have hm (w : ℂ) : MeasurableSet (chordDisc w ρ) :=
    (isOpen_lt (by fun_prop : Continuous fun u ↦ chord u w) continuous_const).measurableSet
  have hdisj : (Λ : Set ℂ).PairwiseDisjoint fun w ↦ chordDisc w ρ := by
    intro w hw w' hw' hne
    refine Set.disjoint_left.2 fun u (hu : chord u w < ρ) (hu' : chord u w' < ρ) ↦ ?_
    have h1 := chord_triangle w u w'
    rw [chord_comm w u] at h1
    have h2 := hsep w hw w' hw' hne
    have h3 : 2 * ρ = δ / √n := by rw [hρ]; field_simp
    have h4 : δ / √n ≤ ε / √n := by gcongr; exact min_le_left _ _
    linarith
  set g : ℂ → ℝ := fun u ↦ Real.exp (-(n / 4) * chord u z ^ 2) with hg
  have ig : Integrable g sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun u ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have one (w : ℂ) : ‖coh w z‖ ^ n * ρ ^ 2 ≤
      Real.exp 1 * ∫ u in chordDisc w ρ, g u ∂sphereMeasure := by
    have hmeas : sphereMeasure.real (chordDisc w ρ) = ρ ^ 2 := by
      rw [measureReal_def, sphereMeasure_chordDisc w hρ0.le hρ1,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [← integral_const_mul, ← hmeas, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _).integrableOn
      (ig.const_mul _).integrableOn (hm w) fun u (hu : chord u w < ρ) ↦ ?_
    have h1 : chord u z ^ 2 ≤ 2 * chord w z ^ 2 + 2 * ρ ^ 2 := by
      have h2 := chord_triangle u w z
      have h3 := chord_nonneg u z
      calc chord u z ^ 2 ≤ (ρ + chord w z) ^ 2 := by gcongr; linarith
        _ ≤ _ := by nlinarith [sq_nonneg (ρ - chord w z)]
    have h4 : (n : ℝ) * ρ ^ 2 ≤ 1 := by
      have : (n : ℝ) * ρ ^ 2 = δ ^ 2 / 4 := by rw [hρ2]; field_simp
      nlinarith
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (‖coh w z‖ ^ n) ^ 2 = (1 - chord w z ^ 2) ^ n := by
          rw [← pow_mul, mul_comm, pow_mul, norm_coh_sq]
      _ ≤ Real.exp (-chord w z ^ 2) ^ n := by
          gcongr
          · linarith [chord_sq_le_one w z]
          · linarith [Real.add_one_le_exp (-chord w z ^ 2)]
      _ = Real.exp (-(n * chord w z ^ 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (2 * (1 + -(n / 4) * chord u z ^ 2)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]
      _ = (Real.exp 1 * g u) ^ 2 := by
          simp only [hg]
          rw [← Real.exp_add, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hsum : (∑ w ∈ Λ, ‖coh w z‖ ^ n) * ρ ^ 2 ≤ Real.exp 1 * (4 / n) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ ↦ one w).trans ?_
    rw [← Finset.mul_sum, ← integral_biUnion_finset Λ (fun w _ ↦ hm w) hdisj
      fun w _ ↦ ig.integrableOn]
    gcongr
    exact (setIntegral_le_integral ig (.of_forall fun u ↦ (Real.exp_pos _).le)).trans
      (integral_exp_chord_le hn z)
  rw [← le_div_iff₀ (by positivity), hρ2] at hsum
  exact hsum.trans_eq (by field_simp; ring)

/-- The lower Riesz inequality separates the points. -/
private theorem norm_coh_pow_le_of_riesz {l : ℝ} {n : ℕ} {Λ : Finset ℂ}
    (h : ∀ a : ℂ → ℂ, l * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure)
    {z w : ℂ} (hz : z ∈ Λ) (hw : w ∈ Λ) (hzw : z ≠ w) : ‖coh z w‖ ^ n ≤ 1 - l := by
  classical
  obtain ⟨ω, hω, hωc⟩ := RCLike.exists_norm_eq_mul_self (coh z w ^ n)
  have hωc' : conj ω * coh w z ^ n = ‖coh z w ^ n‖ := by
    have := (congrArg conj hωc).symm
    rw [map_mul, map_pow, conj_coh] at this
    exact this.trans (Complex.conj_ofReal _)
  set a : ℂ → ℂ := fun v ↦ if v = z then 1 else if v = w then -ω else 0 with ha
  have haz : a z = 1 := by simp [ha]
  have haw : a w = -ω := by simp [ha, hzw.symm]
  have pair (f : ℂ → ℂ) (hf : ∀ v, a v = 0 → f v = 0) : ∑ v ∈ Λ, f v = f z + f w := by
    rw [← Finset.sum_pair hzw]
    refine (Finset.sum_subset (by simp [Finset.insert_subset_iff, hz, hw]) fun v _ hv ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact hf v (by simp [ha, hv.1, hv.2])
  have hs : ∑ v ∈ Λ, ‖a v‖ ^ 2 = 2 := by
    have := pair (fun v ↦ ((‖a v‖ ^ 2 : ℝ) : ℂ)) fun v hv ↦ by simp [hv]
    rw [haz, haw, norm_neg, hω, norm_one] at this
    norm_num at this
    exact_mod_cast this
  have hg : ∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * coh v u ^ n =
      ((2 - 2 * ‖coh z w ^ n‖ : ℝ) : ℂ) := by
    have inner (v : ℂ) : ∑ u ∈ Λ, conj (a v) * a u * coh v u ^ n =
        conj (a v) * coh v z ^ n + conj (a v) * -ω * coh v w ^ n := by
      rw [pair _ fun u hu ↦ by simp [hu], haz, haw, mul_one]
    rw [pair _ fun v hv ↦ by simp [hv], inner, inner, haz, haw]
    have h1 : conj ω * ω = 1 := by rw [Complex.conj_mul', hω]; simp
    simp only [map_one, map_neg, coh_self, one_pow]
    push_cast
    linear_combination h1 + hωc - hωc'
  have h1 := h a
  have h2 := integral_norm_sum_coh_sq n Λ a
  rw [hg, Complex.ofReal_inj] at h2
  rw [h2, hs, norm_pow] at h1
  linarith

/-- Interpolating families are uniformly separated (p. 376). -/
theorem IsInterpolating.isUniformlySeparated {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    IsUniformlySeparated Z := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨(2 * C)⁻¹, by positivity, fun n hn z hz w hw hzw ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key := norm_coh_pow_le_of_riesz (l := C⁻¹) (n := n) (Λ := Z n) (fun a ↦ by
    have h1 := (isInterpolatingAt_iff.1 (h n hn) a).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hn0]
    have : 0 ≤ C⁻¹ * ∑ w ∈ Z n, ‖a w‖ ^ 2 := by positivity
    linarith) hw hz hzw.symm
  rw [scalarProduct_normalizedKernel, norm_pow]
  have h2 : (2 * C)⁻¹ < C⁻¹ := by gcongr; linarith
  linarith

/-- The interpolation property of one generation, in terms of sections. -/
private theorem solvesInterpolationAt_iff {C : ℝ} {n : ℕ} {Λ : Finset ℂ} :
    SolvesInterpolationAt C n Λ ↔ ∀ b : ℂ → ℂ, ∃ F, IsSection n F ∧ (∀ z ∈ Λ, F z = b z) ∧
      ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ C / n * ∑ z ∈ Λ, ‖b z‖ ^ 2 := by
  set N : ℂ → ℂ := fun z ↦ ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) with hN
  have hN0 (z) : N z ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (Real.sqrt_pos.2 (by positivity)) n).ne'
  have hsq (z : ℂ) (x : ℂ) : ‖x / N z‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := by
    rw [norm_div, div_pow, hN, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
      mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
  have hnorm (p : ℂ[X]) : normSq n p = ∫ z, ‖p.eval z / N z‖ ^ 2 ∂sphereMeasure := by
    simp only [hsq, normSq]
  have hval (v : ℂ → ℂ) : ∑ z ∈ Λ, ‖v z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n =
      ∑ z ∈ Λ, ‖v z / N z‖ ^ 2 := by simp only [hsq]
  constructor
  · intro h b
    obtain ⟨p, hp, hv, hle⟩ := h fun z ↦ b z * N z
    refine ⟨fun z ↦ p.eval z / N z, ⟨p, hp, fun z ↦ rfl⟩, fun z hz ↦ ?_, ?_⟩
    · simp only [hv z hz, mul_div_cancel_right₀ _ (hN0 z)]
    · rw [hnorm, hval] at hle
      simpa only [mul_div_cancel_right₀ _ (hN0 _)] using hle
  · intro h v
    obtain ⟨F, ⟨p, hp, hF⟩, hv, hle⟩ := h fun z ↦ v z / N z
    refine ⟨p, hp, fun z hz ↦ ?_, ?_⟩
    · have := hv z hz
      rwa [hF, div_left_inj₀ (hN0 z)] at this
    · rw [hnorm, hval]
      simpa only [show F = fun z ↦ p.eval z / N z from funext hF] using hle

/-- A lower Riesz inequality allows to interpolate. -/
private theorem solves_of_isInterpolatingAt {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (h : IsInterpolatingAt C n Λ) : SolvesInterpolationAt C n Λ := by
  classical
  have : (0 : ℝ) < n := by exact_mod_cast hn
  refine solvesInterpolationAt_iff.2 fun b ↦ ?_
  have hsq : ((√(n + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n + 1)).ne'
  have hs2 : √((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  let x (w : Λ) : EuclideanSpace ℂ (Fin (n + 1)) :=
    ((√(n + 1) : ℝ) : ℂ)⁻¹ • coherentVector n w
  have low (a : Λ → ℂ) : (n + 1) / (C * n) * ∑ w, ‖a w‖ ^ 2 ≤ ‖∑ w, a w • x w‖ ^ 2 := by
    let a' (w : ℂ) : ℂ := if hw : w ∈ Λ then a ⟨w, hw⟩ else 0
    have ha (w : Λ) : a' w = a w := by simp [a']
    have e1 : ∑ w, a w • x w = ((√(n + 1) : ℝ) : ℂ)⁻¹ • ∑ w ∈ Λ, a' w • coherentVector n w := by
      rw [Finset.smul_sum, ← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [x, ha, smul_comm (a w)]
    have e2 : ∑ w, ‖a w‖ ^ 2 = ∑ w ∈ Λ, ‖a' w‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ]; simp only [ha]
    have hlow := (isInterpolatingAt_iff.1 h a').1
    rw [e1, e2, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
      sq_abs, hs2, norm_sq_sum_smul_coherentVector]
    calc _ = (n + 1) * (C⁻¹ / n * ∑ w ∈ Λ, ‖a' w‖ ^ 2) := by field_simp
      _ ≤ (n + 1) * ∫ z, ‖∑ w ∈ Λ, a' w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by gcongr
      _ = _ := by field_simp
  obtain ⟨y, -, hy, hup⟩ := exists_dual_basis (by positivity) low
  set c : Λ → ℂ := fun w ↦ b w / ((√(n + 1) : ℝ) : ℂ) with hc
  set u := ∑ w, c w • y w with hu
  refine ⟨fun z ↦ inner ℂ (coherentVector n z) u,
    isSection_iff_exists_inner.2 ⟨u, fun z ↦ rfl⟩, fun z hz ↦ ?_, ?_⟩
  · have h1 : inner ℂ (x ⟨z, hz⟩) u = c ⟨z, hz⟩ := by
      rw [hu, inner_sum]
      have (w : Λ) : inner ℂ (x ⟨z, hz⟩) (y w) = if w = ⟨z, hz⟩ then 1 else 0 := by
        rw [← inner_conj_symm, hy]
        split_ifs <;> simp
      simp only [inner_smul_right, this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal] at h1
    calc _ = ((√(n + 1) : ℝ) : ℂ) * c ⟨z, hz⟩ := by rw [← h1, mul_inv_cancel_left₀ hsq]
      _ = b z := by rw [hc]; exact mul_div_cancel₀ _ hsq
  · rw [(isCoherent_coherentVector n).integral_norm_sq]
    refine (hup c).trans ?_
    have e : ∑ w, ‖c w‖ ^ 2 = (∑ z ∈ Λ, ‖b z‖ ^ 2) / (n + 1) := by
      rw [← Finset.sum_coe_sort Λ, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hc, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs2]
    rw [e]
    set S := ∑ z ∈ Λ, ‖b z‖ ^ 2
    have : 0 ≤ S := by positivity
    calc _ = C / n * S * (n / (n + 1)) ^ 2 := by field_simp
      _ ≤ C / n * S * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      _ = _ := mul_one _

/-- Interpolation gives the lower Riesz inequality. -/
private theorem riesz_of_solves {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ}
    (h : SolvesInterpolationAt C n Λ) (a : ℂ → ℂ) :
    n / (C * (n + 1) ^ 2) * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨F, hF, hv, hle⟩ := solvesInterpolationAt_iff.1 h a
  obtain ⟨u, hu⟩ := isSection_iff_exists_inner.1 hF
  have hI : ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure = ‖u‖ ^ 2 := by
    simp only [hu]; exact (isCoherent_coherentVector n).integral_norm_sq u
  set s := ∑ w ∈ Λ, ‖a w‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : inner ℂ (∑ w ∈ Λ, a w • coherentVector n w) u = (s : ℂ) := by
    rw [sum_inner, hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [inner_smul_left, ← hu, hv w hw, Complex.conj_mul']
    push_cast; rfl
  have h2 : s ≤ ‖∑ w ∈ Λ, a w • coherentVector n w‖ * ‖u‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (∑ w ∈ Λ, a w • coherentVector n w) u
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hs0] at this
  set I := ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  have h3 : s ^ 2 ≤ (n + 1) ^ 2 * I * (C / n * s) := by
    calc s ^ 2 ≤ (‖∑ w ∈ Λ, a w • coherentVector n w‖ * ‖u‖) ^ 2 := by gcongr
      _ = (n + 1) ^ 2 * I * ‖u‖ ^ 2 := by rw [mul_pow, norm_sq_sum_smul_coherentVector]
      _ ≤ _ := by rw [← hI]; gcongr
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hI0
  · have h4 : s ≤ (n + 1) ^ 2 * I * (C / n) := by
      refine le_of_mul_le_mul_right ?_ h0
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (n : ℝ) * s ≤ n * ((n + 1) ^ 2 * I * (C / n)) := by gcongr
      _ = _ := by field_simp

/-- The two forms of the interpolation property (p. 375). -/
theorem isInterpolating_iff_solves {Z : ℕ → Finset ℂ} :
    IsInterpolating Z ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → SolvesInterpolationAt C n (Z n) := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun n hn ↦ solves_of_isInterpolatingAt hC hn (h n hn)⟩
  · rintro ⟨C, hC, h⟩
    have gram (n : ℕ) (hn : 1 ≤ n) (a : ℂ → ℂ) : (2 * C)⁻¹ * ∑ w ∈ Z n, ‖a w‖ ^ 2 ≤
        (n + 1) * ∫ z, ‖∑ w ∈ Z n, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (riesz_of_solves hC hn (h n hn) a)
        (by positivity))
      rw [← mul_assoc]
      gcongr
      rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) + 1 ≤ 2 * n)
        (by positivity : (0 : ℝ) ≤ C * (n + 1))]
    have sep : IsUniformlySeparated Z := by
      refine ⟨(4 * C)⁻¹, by positivity, fun n hn z hz w hw hzw ↦ ?_⟩
      have key := norm_coh_pow_le_of_riesz (gram n hn) hw hz hzw.symm
      rw [scalarProduct_normalizedKernel, norm_pow]
      have h2 : (4 * C)⁻¹ < (2 * C)⁻¹ := by gcongr; linarith
      linarith
    obtain ⟨ε, hε, hsep⟩ := isUniformlySeparated_iff.1 sep
    obtain ⟨B, hB, hbes⟩ := exists_isBesselAt_of_separated hε
    refine ⟨max (4 * C) B, lt_max_of_lt_right hB, fun n hn ↦ isInterpolatingAt_iff.2 fun a ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hup := sq_mul_integral_norm_sum_coh_le (D := B * (n + 1)) (m := n) (Λ := Z n)
      (by positivity) (hbes n hn (Z n) (hsep n hn)) a
    set s := ∑ w ∈ Z n, ‖a w‖ ^ 2
    set I := ∫ z, ‖∑ w ∈ Z n, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure
    have hs : 0 ≤ s := by positivity
    have hI : 0 ≤ I := integral_nonneg fun z ↦ by positivity
    constructor
    · refine le_trans ?_ (riesz_of_solves hC hn (h n hn) a)
      refine mul_le_mul_of_nonneg_right ?_ hs
      calc (max (4 * C) B)⁻¹ / n ≤ (4 * C)⁻¹ / n := by gcongr; exact le_max_left _ _
        _ ≤ _ := by
          rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : ((n : ℝ) + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this hC.le]
    · have h2 : (n + 1) * I ≤ B * s := by
        refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < n + 1)
        linarith
      calc I ≤ B / n * s := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hn0]; linarith
        _ ≤ _ := by gcongr; exact le_max_right _ _

end SamplingPolynomials
