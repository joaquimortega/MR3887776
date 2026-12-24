/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Separation
public import SamplingPolynomials.StrictFrame

/-!
# Changing the level (Section 2.1)

If the normalized kernels at the points of `Λ` are a Riesz sequence in `Hₙ`, they are one in
`H_{n-k}` for `k ≤ ε n`; if they are a frame of `Hₙ`, they are one of `H_{n+k}`. The paper quotes
this from Gröchenig, Ortega-Cerdà and Romero (2015), who use weak limits. Here it is proved in `Hₙ`,
with windows: frames are treated in `StrictFrame`. See `blueprint/F_strict.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

local notation "σ" => sphereMeasure

/-- Difference between a power and one, in the unit disc. -/
private theorem norm_pow_sub_one_le {τ : ℂ} (hτ : ‖τ‖ ≤ 1) (k : ℕ) : ‖τ ^ k - 1‖ ≤ k * ‖1 - τ‖ := by
  rw [← mul_geom_sum, norm_mul, mul_comm, ← norm_sub_rev τ 1]
  gcongr
  exact (norm_sum_le_of_le (n := fun _ ↦ 1) _ fun i _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hτ).trans_eq (by simp)

/-- The integrand of `I_{ij}`. -/
private noncomputable def win (m k : ℕ) (v u w : ℂ) : ℂ :=
  (coh v u * coh u w * coh w v) ^ k * ((‖coh v w‖ ^ (2 * m) * ‖coh u w‖ ^ (2 * m) : ℝ) : ℂ)

/-- The integrand is continuous. -/
private theorem continuous_win (m k : ℕ) (v u : ℂ) : Continuous (win m k v u) := by
  unfold win; fun_prop

/-- The integrand is at most one. -/
private theorem norm_win_le (m k : ℕ) (v u w : ℂ) : ‖win m k v u w‖ ≤ 1 := by
  have h1 := norm_coh_le_one v u; have h2 := norm_coh_le_one u w; have h3 := norm_coh_le_one w v
  rw [win, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
    norm_mul]
  have h4 := norm_coh_pow_le_one v w (2 * m); have h5 := norm_coh_pow_le_one u w (2 * m)
  calc _ ≤ (1 * 1 * 1 : ℝ) ^ k * (1 * 1) := by gcongr
    _ = 1 := by simp

/-- The difference between the integrands of `I_{ij}` and of its value at `i = j`. -/
private theorem norm_win_sub_le (m k : ℕ) (v u w : ℂ) :
    ‖win m k v u w - ((‖coh v w‖ ^ (4 * m) : ℝ) : ℂ)‖ ≤
      |‖coh v w‖ ^ (4 * m) - ‖coh u w‖ ^ (4 * m)| +
        (2 * k * chord v u ^ 2 * ‖coh v w‖ ^ (2 * m) +
          2 * k * (‖coh v w‖ ^ (2 * m) * chord v w ^ 2)) := by
  set S := ‖coh v w‖ ^ (2 * m) with hS
  set T := ‖coh u w‖ ^ (2 * m) with hT
  have hS4 : ‖coh v w‖ ^ (4 * m) = S * S := by rw [hS, ← pow_add]; congr 1; ring
  have hT4 : ‖coh u w‖ ^ (4 * m) = T * T := by rw [hT, ← pow_add]; congr 1; ring
  have hS0 : 0 ≤ S := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hS1 : S ≤ 1 := norm_coh_pow_le_one _ _ _
  set τ := coh v u * coh u w * coh w v with hτ
  have hτ1 : ‖τ‖ ≤ 1 := by
    have h1 := norm_coh_le_one v u; have h2 := norm_coh_le_one u w
    have h3 := norm_coh_le_one w v
    rw [hτ, norm_mul, norm_mul]
    calc _ ≤ (1 * 1 * 1 : ℝ) := by gcongr
      _ = 1 := by simp
  have h1 : ‖τ ^ k - 1‖ ≤ k * (2 * (chord v u ^ 2 + chord v w ^ 2)) :=
    (norm_pow_sub_one_le hτ1 k).trans (by gcongr; exact norm_one_sub_triangle_le v u w)
  have h2 : win m k v u w - ((S * S : ℝ) : ℂ) =
      τ ^ k * ((S * (T - S) : ℝ) : ℂ) + (τ ^ k - 1) * ((S * S : ℝ) : ℂ) := by
    rw [win, ← hτ, ← hS, ← hT]; push_cast; ring
  have h3 : S * |T - S| ≤ |S * S - T * T| := by
    rw [show S * S - T * T = (S + T) * (S - T) by ring, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ S + T), abs_sub_comm T S]
    gcongr; linarith
  rw [hS4, hT4, h2]
  calc _ ≤ ‖τ ^ k‖ * (S * |T - S|) + ‖τ ^ k - 1‖ * (S * S) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hS0, abs_of_nonneg (by positivity : 0 ≤ S * S)]
    _ ≤ 1 * |S * S - T * T| + k * (2 * (chord v u ^ 2 + chord v w ^ 2)) * (S * 1) := by
        gcongr
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hτ1
    _ = _ := by ring

/-- The distance of `(2m + 1) ∫ win` to one. -/
private theorem norm_win_sub_one_le (m k : ℕ) {A : ℝ} (hA : 0 < A) (v u : ℂ) :
    ‖(2 * m + 1) * ∫ w, win m k v u w ∂sphereMeasure - 1‖ ≤
      (8 * m * (A + 1) + 4 * k) * chord v u ^ 2 + (8 / A + 4 * k / (m + 2)) := by
  have hd1 (w) : chord v w ^ 2 ≤ 1 := chord_sq_le_one v w
  have i4 : Integrable (fun w ↦ ‖coh v w‖ ^ (4 * m)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have i4' : Integrable (fun w ↦ ‖coh u w‖ ^ (4 * m)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have i2 : Integrable (fun w ↦ ‖coh v w‖ ^ (2 * m)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have i3 : Integrable (fun w ↦ ‖coh v w‖ ^ (2 * m) * chord v w ^ 2) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (hd1 w) (by positivity) zero_le_one
  have iw : Integrable (win m k v u) sphereMeasure :=
    integrable_of_continuous_of_norm_le (continuous_win m k v u) (norm_win_le m k v u)
  have hone : (1 : ℂ) = (2 * m + 1) * ∫ w, ((‖coh v w‖ ^ (4 * m) : ℝ) : ℂ) ∂sphereMeasure := by
    rw [integral_complex_ofReal, show 4 * m = 2 * (2 * m) by ring, integral_norm_coh_pow_right]
    push_cast
    rw [mul_one_div_cancel]
    exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  have id : Integrable (fun w ↦ |‖coh v w‖ ^ (4 * m) - ‖coh u w‖ ^ (4 * m)|) sphereMeasure :=
    (i4.sub i4').abs
  have ir : Integrable (fun w ↦ 2 * k * chord v u ^ 2 * ‖coh v w‖ ^ (2 * m) +
      2 * k * (‖coh v w‖ ^ (2 * m) * chord v w ^ 2)) sphereMeasure :=
    (i2.const_mul _).add (i3.const_mul _)
  have hmain : ‖∫ w, (win m k v u w - ((‖coh v w‖ ^ (4 * m) : ℝ) : ℂ)) ∂sphereMeasure‖ ≤
      ∫ w, |‖coh v w‖ ^ (4 * m) - ‖coh u w‖ ^ (4 * m)| ∂sphereMeasure +
        (2 * k * chord v u ^ 2 * (1 / (m + 1)) + 2 * k * (1 / ((m + 1) * (m + 2)))) := by
    refine (norm_integral_le_of_norm_le (id.add ir) 
      (.of_forall (norm_win_sub_le m k v u))).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add id ir, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul, integral_norm_coh_pow_right, integral_norm_coh_pow_mul_chord_sq_right]
  have hL1 := integral_abs_window_sub_le m hA v u
  have hn : ‖(2 * m + 1 : ℂ)‖ = 2 * m + 1 := by
    rw [show (2 * m + 1 : ℂ) = ((2 * m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  have heq : (2 * m + 1) * ∫ w, win m k v u w ∂sphereMeasure - 1 = (2 * m + 1) *
      ∫ w, (win m k v u w - ((‖coh v w‖ ^ (4 * m) : ℝ) : ℂ)) ∂sphereMeasure := by
    have i4c : Integrable (fun w ↦ ((‖coh v w‖ ^ (4 * m) : ℝ) : ℂ)) sphereMeasure := i4.ofReal
    rw [integral_sub iw i4c, mul_sub, ← hone]
  rw [heq, norm_mul, hn]
  calc _ ≤ (2 * m + 1) * (∫ w, |‖coh v w‖ ^ (4 * m) - ‖coh u w‖ ^ (4 * m)| ∂sphereMeasure +
        (2 * k * chord v u ^ 2 * (1 / (m + 1)) + 2 * k * (1 / ((m + 1) * (m + 2))))) := by
        gcongr
    _ = (2 * m + 1) * ∫ w, |‖coh v w‖ ^ (4 * m) - ‖coh u w‖ ^ (4 * m)| ∂sphereMeasure +
        (4 * k * chord v u ^ 2 * ((2 * m + 1) / (2 * (m + 1))) +
          4 * k / (m + 2) * ((2 * m + 1) / (2 * (m + 1)))) := by field_simp; ring
    _ ≤ (8 * m * (A + 1) * chord v u ^ 2 + 8 / A) +
        (4 * k * chord v u ^ 2 * 1 + 4 * k / (m + 2) * 1) := by
        have : ((2 : ℝ) * m + 1) / (2 * (m + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        gcongr
    _ = _ := by ring

/-- Schur's test for hermitian forms. -/
private theorem norm_form_le {Λ : Finset ℂ} {M : ℂ → ℂ → ℂ} {W : ℂ → ℂ → ℝ} {K : ℝ}
    (hM : ∀ v u, ‖M v u‖ ≤ W v u) (hW : ∀ v u, W v u = W u v)
    (hK : ∀ v, ∑ u ∈ Λ, W u v ≤ K) (a : ℂ → ℂ) :
    ‖∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * M v u‖ ≤ K * ∑ v ∈ Λ, ‖a v‖ ^ 2 := by
  have h0 (v u) : 0 ≤ W v u := (norm_nonneg _).trans (hM v u)
  have h1 : ∑ v ∈ Λ, ∑ u ∈ Λ, W v u * ‖a v‖ ^ 2 ≤ K * ∑ v ∈ Λ, ‖a v‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    gcongr
    simpa only [hW v] using hK v
  have h2 : ∑ v ∈ Λ, ∑ u ∈ Λ, W v u * ‖a u‖ ^ 2 ≤ K * ∑ v ∈ Λ, ‖a v‖ ^ 2 := by
    rw [Finset.sum_comm]
    simpa only [hW] using h1
  calc _ ≤ ∑ v ∈ Λ, ∑ u ∈ Λ, (W v u * ‖a v‖ ^ 2 + W v u * ‖a u‖ ^ 2) / 2 := by
        refine norm_sum_le_of_le _ fun v _ ↦ norm_sum_le_of_le _ fun u _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        calc _ ≤ ‖a v‖ * ‖a u‖ * W v u := by gcongr; exact hM v u
          _ ≤ _ := by nlinarith [mul_nonneg (h0 v u) (sq_nonneg (‖a v‖ - ‖a u‖))]
    _ = (∑ v ∈ Λ, ∑ u ∈ Λ, W v u * ‖a v‖ ^ 2 + ∑ v ∈ Λ, ∑ u ∈ Λ, W v u * ‖a u‖ ^ 2) / 2 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- The quadratic form of the windowed coefficients. -/
private noncomputable def windowForm (n k m : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * coh v u ^ (n - k) * win m k v u w

private theorem integrable_win (m k : ℕ) (v u : ℂ) : Integrable (win m k v u) sphereMeasure :=
  integrable_of_continuous_of_norm_le (continuous_win m k v u) (norm_win_le m k v u)

private theorem integrable_windowForm (n k m : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    Integrable (windowForm n k m Λ a) sphereMeasure :=
  integrable_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun u _ ↦
    (integrable_win m k v u).const_mul _

/-- The Riesz inequality for the windowed coefficients, in the mean over the windows. -/
private theorem le_integral_windowForm {l : ℝ} {n k m : ℕ} {Λ : Finset ℂ} (hkn : k ≤ n)
    (h : ∀ a : ℂ → ℂ, l * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure) (a : ℂ → ℂ) :
    l * ∑ v ∈ Λ, ‖a v‖ ^ 2 * (1 / ((2 * m + k : ℕ) + 1)) ≤
      (∫ w, windowForm n k m Λ a w ∂sphereMeasure).re := by
  let b (w v : ℂ) : ℂ := a v * ((‖coh v w‖ ^ (2 * m) : ℝ) : ℂ) * coh v w ^ k
  set q := windowForm n k m Λ a with hq_def
  have iq : Integrable q sphereMeasure := integrable_windowForm n k m Λ a
  have hq (w : ℂ) : l * ∑ v ∈ Λ, ‖a v‖ ^ 2 * ‖coh v w‖ ^ (2 * (2 * m + k)) ≤ (q w).re := by
    have h1 := h (b w)
    have h2 := integral_norm_sum_coh_sq n Λ (b w)
    have h3 : ∑ v ∈ Λ, ∑ u ∈ Λ, conj (b w v) * b w u * coh v u ^ n = q w := by
      simp only [hq_def, windowForm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have : coh v u ^ n = coh v u ^ (n - k) * coh v u ^ k := by
        rw [← pow_add]; congr 1; omega
      simp only [b, win, map_mul, map_pow, Complex.conj_ofReal, conj_coh, this]
      push_cast; ring
    rw [h3] at h2
    rw [← h2, Complex.ofReal_re]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [b]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have ip (v) (i : ℕ) : Integrable (fun w ↦ ‖coh v w‖ ^ (2 * i)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have := integral_mono ((integrable_finsetSum Λ fun v _ ↦
    (ip v (2 * m + k)).const_mul (‖a v‖ ^ 2)).const_mul l) iq.re hq
  rw [integral_const_mul, integral_finsetSum _ fun v _ ↦ (ip v _).const_mul _] at this
  simp only [integral_const_mul, integral_norm_coh_pow_right] at this
  exact this.trans_eq (integral_re iq)

/-- The inequality before the choice of the constants. -/
private theorem riesz_core {l B A : ℝ} {n k m : ℕ} {Λ : Finset ℂ}
    (hA : 0 < A) (hl : 0 < l) (hkm : k ≤ m)
    (hkn : 2 * k ≤ n) (hB : IsBesselAt B n Λ)
    (h : ∀ a : ℂ → ℂ, l * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure) (a : ℂ → ℂ) :
    (l / 2 - B * (64 * (8 * m * (A + 1) + 4 * k) / (n + 1) + 8 * (8 / A + 4 * k / (m + 2)))) *
      ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤ ((n - k : ℕ) + 1) *
          ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ (n - k)‖ ^ 2 ∂sphereMeasure := by
  set P : ℝ := 8 * m * (A + 1) + 4 * k
  set e : ℝ := 8 / A + 4 * k / (m + 2)
  have hP0 : 0 ≤ P := by positivity
  have he0 : 0 ≤ e := by positivity
  let M (v u : ℂ) : ℂ := coh v u ^ (n - k) *
    ((2 * m + 1) * ∫ w, win m k v u w ∂sphereMeasure - 1)
  let G : ℝ := ((n - k : ℕ) + 1) *
    ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ (n - k)‖ ^ 2 ∂sphereMeasure
  have hG : (G : ℂ) = ∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * coh v u ^ (n - k) :=
    integral_norm_sum_coh_sq (n - k) Λ a
  set q := windowForm n k m Λ a with hq_def
  have iwin := integrable_win m k
  have hint := le_integral_windowForm (m := m) (by omega : k ≤ n) h a
  rw [← hq_def] at hint
  have hq2 : (2 * m + 1) * ∫ w, q w ∂sphereMeasure =
      G + ∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * M v u := by
    simp only [hq_def, windowForm]
    rw [hG, integral_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun u _ ↦ (iwin v u).const_mul _,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_finsetSum _ fun u _ ↦ (iwin v u).const_mul _, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_const_mul]
    simp only [M]; ring
  have hS : ‖∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * M v u‖ ≤
      B * (64 * P / (n + 1) + 8 * e) * ∑ v ∈ Λ, ‖a v‖ ^ 2 := by
    refine norm_form_le (W := fun v u ↦ ‖coh v u‖ ^ (n - k) * (P * chord v u ^ 2 + e))
      (fun v u ↦ ?_) (fun v u ↦ ?_) (fun v ↦ hB.sum_error_le (by omega) hP0 he0 v) a
    · simp only [M]
      rw [norm_mul, norm_pow]
      gcongr
      exact norm_win_sub_one_le m k hA v u
    · rw [norm_coh_comm, chord_comm]
  have h5 : (2 * m + 1) * (∫ w, q w ∂sphereMeasure).re =
      G + (∑ v ∈ Λ, ∑ u ∈ Λ, conj (a v) * a u * M v u).re := by
    have := congrArg Complex.re hq2
    rw [Complex.add_re, Complex.ofReal_re] at this
    rw [← this, show (2 * m + 1 : ℂ) = ((2 * m + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have h6 := (Complex.re_le_norm _).trans hS
  have h7 : l / 2 * ∑ v ∈ Λ, ‖a v‖ ^ 2 ≤ (2 * m + 1) * (∫ w, q w ∂sphereMeasure).re := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hint (by positivity))
    rw [← Finset.sum_mul]
    have hr : (1 : ℝ) / 2 ≤ (2 * m + 1) * (1 / ((2 * m + k : ℕ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ two_pos (by positivity)]
      exact_mod_cast (by omega : 1 * (2 * m + k + 1) ≤ (2 * m + 1) * 2)
    calc _ = l * (∑ v ∈ Λ, ‖a v‖ ^ 2) * (1 / 2) := by ring
      _ ≤ l * (∑ v ∈ Λ, ‖a v‖ ^ 2) * ((2 * m + 1) * (1 / ((2 * m + k : ℕ) + 1))) := by gcongr
      _ = _ := by ring
  change _ ≤ G
  linarith

/-- **Riesz sequences are stable under a small decrease of the degree.** -/
theorem exists_riesz_shift {l B : ℝ} (hl : 0 < l) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ n k : ℕ, (k : ℝ) ≤ ε * n → ∀ Λ : Finset ℂ, IsBesselAt B n Λ →
      (∀ a : ℂ → ℂ, l * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure) →
      ∀ a : ℂ → ℂ, l / 4 * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
        ((n - k : ℕ) + 1) *
          ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ (n - k)‖ ^ 2 ∂sphereMeasure := by
  set A := 1 + 1024 * B / l with hAd
  have hA : 0 < A := by positivity
  have hA1 : 64 * B / A ≤ l / 16 := by
    rw [div_le_iff₀ hA, hAd]
    have : l / 16 * (1 + 1024 * B / l) = l / 16 + 64 * B := by field_simp; ring
    linarith
  set θ := min 1 (l / (16 * (512 * B * (A + 1))))
  have hθ : 0 < θ := by positivity
  have hθ1 : 512 * B * (A + 1) * θ ≤ l / 16 := by
    calc _ ≤ 512 * B * (A + 1) * (l / (16 * (512 * B * (A + 1)))) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set ε := min (min θ (1 / 2)) (min (l / (32 * (256 * B))) (l * θ / (32 * (32 * B))))
  have hε : 0 < ε := by positivity
  have e1 : ε ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : 256 * B * ε ≤ l / 32 := by
    calc _ ≤ 256 * B * (l / (32 * (256 * B))) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = _ := by field_simp
  have e4 : 32 * B * (ε / θ) ≤ l / 32 := by
    calc _ ≤ 32 * B * (l * θ / (32 * (32 * B)) / θ) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = _ := by field_simp
  refine ⟨ε, hε, e2, fun n k hk Λ hBes h a ↦ ?_⟩
  have : 0 ≤ ∑ w ∈ Λ, ‖a w‖ ^ 2 := by positivity
  have hkθ : k ≤ ⌊θ * n⌋₊ := Nat.le_floor (hk.trans (by gcongr))
  have hkn : 2 * k ≤ n := by
    have : (2 : ℝ) * k ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  refine le_trans ?_ (riesz_core hA hl hkθ hkn hBes h a)
  gcongr
  set m := ⌊θ * n⌋₊
  have hm : (m : ℝ) ≤ θ * n := Nat.floor_le (by positivity)
  have hm' : θ * n < m + 1 := Nat.lt_floor_add_one _
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t1 : (m : ℝ) / (n + 1) ≤ θ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t2 : (k : ℝ) / (n + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t3 : (k : ℝ) / (m + 2) ≤ ε / θ := by
    rw [div_le_div_iff₀ (by positivity) hθ]
    calc (k : ℝ) * θ ≤ ε * n * θ := by gcongr
      _ = ε * (θ * n) := by ring
      _ ≤ _ := by gcongr; linarith
  have : B * (64 * (8 * m * (A + 1) + 4 * k) / (n + 1) + 8 * (8 / A + 4 * k / (m + 2))) =
      512 * B * (A + 1) * (m / (n + 1)) + 256 * B * (k / (n + 1)) + 64 * B / A +
        32 * B * (k / (m + 2)) := by ring
  have t4 : 512 * B * (A + 1) * (m / (n + 1)) ≤ 512 * B * (A + 1) * θ := by gcongr
  have t5 : 256 * B * ((k : ℝ) / (n + 1)) ≤ 256 * B * ε := by gcongr
  have t6 : 32 * B * ((k : ℝ) / (m + 2)) ≤ 32 * B * (ε / θ) := by gcongr
  linarith

/-- If `𝒵` is interpolating, so is `𝒵((1 + ε) n)` for some `ε > 0` (Section 2.1). -/
theorem IsInterpolating.exists_shift {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ ε : ℝ, 0 < ε ∧ IsInterpolating fun n ↦ Z ⌊(1 + ε) * n⌋₊ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨ε, hε, hε2, H⟩ := exists_riesz_shift (l := C⁻¹) (B := 2 * C) (by positivity)
    (by positivity)
  refine ⟨ε, hε, 8 * C, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N := ⌊(1 + ε) * n⌋₊
  have hNn : n ≤ N := Nat.le_floor (by nlinarith)
  have hN1 : (N : ℝ) ≤ (1 + ε) * n := Nat.floor_le (by positivity)
  have hNn' : (n : ℝ) ≤ N := by exact_mod_cast hNn
  have hint := h N (hn.trans hNn)
  have hB := hint.isBesselAt hC (hn.trans hNn)
  have h1 := isInterpolatingAt_iff.1 hint
  refine isInterpolatingAt_iff.2 fun a ↦ ?_
  have hlow := H N (N - n) (by rw [Nat.cast_sub hNn]; nlinarith) (Z N) hB (fun a ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 a).1 (by positivity))
    have : (0 : ℝ) ≤ ∑ w ∈ Z N, ‖a w‖ ^ 2 := by positivity
    calc C⁻¹ * ∑ w ∈ Z N, ‖a w‖ ^ 2 = N * (C⁻¹ / N * ∑ w ∈ Z N, ‖a w‖ ^ 2) := by
          have : (0 : ℝ) < N := by linarith
          field_simp
      _ ≤ _ := by gcongr; linarith) a
  rw [Nat.sub_sub_self hNn] at hlow
  have hup := sq_mul_integral_norm_sum_coh_le (m := n) (D := 2 * C * (N + 1)) (by positivity)
    (fun F hF ↦ hB.sum_norm_sq_le hNn hF) a
  set I := ∫ z, ‖∑ w ∈ Z N, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure
  set s := ∑ w ∈ Z N, ‖a w‖ ^ 2
  have : 0 ≤ s := by positivity
  have : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  constructor
  · have h2 : C⁻¹ / 4 * s ≤ 2 * n * I := hlow.trans (by gcongr; linarith)
    calc (8 * C)⁻¹ / n * s = (C⁻¹ / 4 * s) / (2 * n) := by field_simp; ring
      _ ≤ (2 * n * I) / (2 * n) := by gcongr
      _ = I := by field_simp
  · have h2 : (n : ℝ) ^ 2 * I ≤ 8 * C * n * s := by
      calc (n : ℝ) ^ 2 * I ≤ (n + 1) ^ 2 * I := by gcongr; linarith
        _ ≤ 2 * C * (N + 1) * s := hup
        _ ≤ 2 * C * (4 * n) * s := by gcongr; nlinarith
        _ = _ := by ring
    calc I = (n : ℝ) ^ 2 * I / n ^ 2 := by field_simp
      _ ≤ 8 * C * n * s / n ^ 2 := by gcongr
      _ = _ := by field_simp

/-- If `𝒵` is sampling, so is `𝒵((1 - ε) n)` for some `ε > 0` (Section 2.1). -/
theorem IsSampling.exists_shift {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsSampling fun n ↦ Z ⌈(1 - ε) * n⌉₊ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨e, he, he2, H⟩ := exists_frame_shift (l := (2 * C)⁻¹) (B := C) (by positivity) hC
  have h1e : 1 - e / (1 + e) = 1 / (1 + e) := by field_simp; ring
  refine ⟨e / (1 + e), by positivity, by rw [div_lt_one (by positivity)]; linarith,
    64 * C, by positivity, fun n hn ↦ ?_⟩
  beta_reduce
  rw [h1e]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N := ⌈1 / (1 + e) * (n : ℝ)⌉₊
  have hN0 : 1 ≤ N := Nat.one_le_ceil_iff.2 (by positivity)
  have hNn : N ≤ n := Nat.ceil_le.2 <| by
    rw [one_div_mul_eq_div]; exact div_le_self (by positivity) (by linarith)
  have hnN : (n : ℝ) ≤ (1 + e) * N := by
    have := Nat.le_ceil (1 / (1 + e) * (n : ℝ))
    calc (n : ℝ) = (1 + e) * (1 / (1 + e) * n) := by field_simp
      _ ≤ _ := by gcongr
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hs := h N hN0
  have hB := hs.isBesselAt hC hN0
  have hs' := isSamplingAt_iff.1 hs
  refine isSamplingAt_iff.2 fun F hF ↦ ?_
  have hup := hB.of_le hNn F hF
  have hlow := H N (n - N) (by rw [Nat.cast_sub hNn]; linarith) (Z N) hB (fun F hF ↦ by
    have : 0 ≤ ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := integral_nonneg fun z ↦ by positivity
    calc (2 * C)⁻¹ * (N + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure
        ≤ (2 * C)⁻¹ * (2 * N) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := by gcongr; linarith
      _ ≤ (2 * C)⁻¹ * (2 * N) * (C / N * ∑ z ∈ Z N, ‖F z‖ ^ 2) := by gcongr; exact (hs' F hF).2
      _ = _ := by field_simp) F (by rwa [Nat.add_sub_cancel' hNn])
  set I := ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure
  set s := ∑ z ∈ Z N, ‖F z‖ ^ 2
  have : 0 ≤ s := by positivity
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  constructor
  · calc (64 * C)⁻¹ / n * s ≤ (64 * C)⁻¹ / n * (4 * C * (2 * n) * I) := by
          gcongr; exact hup.trans (by gcongr; linarith)
      _ = I / 8 := by field_simp; ring
      _ ≤ I := by linarith
  · have h2 : (2 * C)⁻¹ / 16 * (n / 2) * I ≤ s := le_trans (by gcongr; nlinarith) hlow
    calc I = 64 * C / n * ((2 * C)⁻¹ / 16 * (n / 2) * I) := by field_simp; ring
      _ ≤ _ := by gcongr

end SamplingPolynomials
