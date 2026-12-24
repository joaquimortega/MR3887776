/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting

/-!
# Windows, and frames under an increase of the degree (Section 2.1)

If the normalized kernels at the points of `Λ` are a frame of `Hₙ`, they are one of `H_{n+k}` for
`k ≤ ε n`. The paper quotes this from Gröchenig, Ortega-Cerdà and Romero (2015), who use weak
limits. Here it is proved in `Hₙ`, with the windows `|coh z w|^(2m) coh z w ^ k`. See
`blueprint/F_strict.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

local notation "σ" => sphereMeasure

/-- The bound of `integral_abs_window_sub_le` for one window. -/
private noncomputable def windowBound (m : ℕ) (A D : ℝ) (x w : ℂ) : ℝ :=
  2 * m * ((A + 1) * D ^ 2 * ‖coh w x‖ ^ (2 * m) + ‖coh w x‖ ^ (2 * m) * chord w x ^ 2 / A)

/-- Pointwise variation of the windows. -/
private theorem abs_window_sub_le {m : ℕ} (hm : 0 < m) {A : ℝ} (hA : 0 < A) (x y w : ℂ) :
    |‖coh x w‖ ^ (4 * m) - ‖coh y w‖ ^ (4 * m)| ≤
      windowBound m A (chord x y) x w + windowBound m A (chord x y) y w := by
  set D := chord x y
  have : 0 ≤ D := chord_nonneg _ _
  have hb (x w : ℂ) (i : ℕ) : ‖coh x w‖ ^ i ≤ 1 := norm_coh_pow_le_one x w i
  have chord_sq (z w : ℂ) : chord z w ^ 2 = 1 - ‖coh z w‖ ^ 2 := by rw [norm_coh_sq]; ring
  set s := ‖coh x w‖ ^ 2 with hs
  set t := ‖coh y w‖ ^ 2 with ht
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hs1 : s ≤ 1 := hb _ _ _
  have ht1 : t ≤ 1 := hb _ _ _
  have e1 : ‖coh x w‖ ^ (4 * m) = s ^ (2 * m) := by rw [hs, ← pow_mul]; congr 1; ring
  have e2 : ‖coh y w‖ ^ (4 * m) = t ^ (2 * m) := by rw [ht, ← pow_mul]; congr 1; ring
  have e3 : ‖coh w x‖ ^ (2 * m) = s ^ m := by rw [hs, ← pow_mul, norm_coh_comm]
  have e4 : ‖coh w y‖ ^ (2 * m) = t ^ m := by rw [ht, ← pow_mul, norm_coh_comm]
  have p0 := chord_nonneg x w
  have q0 := chord_nonneg y w
  have hst : |s - t| ≤ D * (chord x w + chord y w) := by
    have h1 : s - t = (chord y w - chord x w) * (chord x w + chord y w) := by
      have := chord_sq x w; have := chord_sq y w; nlinarith
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg p0 q0)]
    gcongr
    have h2 := chord_triangle y x w
    have h3 := chord_triangle x y w
    rw [chord_comm y x] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have amgm (a : ℝ) : 2 * D * a ≤ A * D ^ 2 + a ^ 2 / A := by
    have : 0 ≤ (A * D - a) ^ 2 / A := by positivity
    have h : (A * D - a) ^ 2 / A = A * D ^ 2 - 2 * D * a + a ^ 2 / A := by field_simp; ring
    linarith
  have hx : |s - t| ≤ (A + 1) * D ^ 2 + chord x w ^ 2 / A := by
    have h2 := chord_triangle y x w
    rw [chord_comm y x] at h2
    nlinarith [amgm (chord x w)]
  have hy : |s - t| ≤ (A + 1) * D ^ 2 + chord y w ^ 2 / A := by
    have h2 := chord_triangle x y w
    nlinarith [amgm (chord y w)]
  have hpow : |s ^ (2 * m) - t ^ (2 * m)| ≤ 2 * m * |s - t| * (s ^ m + t ^ m) := by
    have h1 := abs_pow_sub_pow_le s t (2 * m)
    have h2 : max |s| |t| ^ (2 * m - 1) ≤ s ^ m + t ^ m := by
      rw [abs_of_nonneg hs0, abs_of_nonneg ht0]
      have h3 : max s t ^ (2 * m - 1) ≤ max s t ^ m :=
        pow_le_pow_of_le_one (le_max_of_le_left hs0) (max_le hs1 ht1) (by omega)
      refine h3.trans ?_
      rcases max_choice s t with h | h <;> rw [h] <;> [skip; skip]
      · linarith [pow_nonneg ht0 m]
      · linarith [pow_nonneg hs0 m]
    calc _ ≤ |s - t| * (2 * m : ℕ) * max |s| |t| ^ (2 * m - 1) := h1
      _ ≤ |s - t| * (2 * m : ℕ) * (s ^ m + t ^ m) := by gcongr
      _ = _ := by push_cast; ring
  rw [e1, e2]
  simp only [windowBound]
  rw [e3, e4, chord_comm w x, chord_comm w y]
  calc _ ≤ 2 * m * |s - t| * (s ^ m + t ^ m) := hpow
    _ = 2 * m * (|s - t| * s ^ m + |s - t| * t ^ m) := by ring
    _ ≤ 2 * m * (((A + 1) * D ^ 2 + chord x w ^ 2 / A) * s ^ m +
          ((A + 1) * D ^ 2 + chord y w ^ 2 / A) * t ^ m) := by gcongr
    _ = _ := by ring

/-- Variation of the windows, in the mean over their centres. -/
theorem integral_abs_window_sub_le (m : ℕ) {A : ℝ} (hA : 0 < A) (x y : ℂ) :
    (2 * m + 1) * ∫ w, |‖coh x w‖ ^ (4 * m) - ‖coh y w‖ ^ (4 * m)| ∂sphereMeasure ≤
      8 * m * (A + 1) * chord x y ^ 2 + 8 / A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, mul_zero, zero_add, pow_zero, sub_self, abs_zero,
      integral_zero, zero_mul]
    positivity
  set D := chord x y
  have : 0 ≤ D := chord_nonneg _ _
  set g := windowBound m A D with hg_def
  have hb (x w : ℂ) (i : ℕ) : ‖coh x w‖ ^ i ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_coh_le_one x w)
  have hd1 (w x : ℂ) : chord w x ^ 2 ≤ 1 := pow_le_one₀ (chord_nonneg _ _) (chord_le_one _ _)
  have hint1 (x : ℂ) : Integrable (fun w ↦ ‖coh w x‖ ^ (2 * m)) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hb _ _ _
  have hint2 (x : ℂ) : Integrable (fun w ↦ ‖coh w x‖ ^ (2 * m) * chord w x ^ 2)
      sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (hb _ _ _) (hd1 _ _) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hg (x : ℂ) : Integrable (g x) sphereMeasure :=
    (((hint1 x).const_mul _).add ((hint2 x).div_const _)).const_mul _
  have hgi (x : ℂ) : ∫ w, g x w ∂sphereMeasure =
      2 * m * ((A + 1) * D ^ 2 * (1 / (m + 1)) + 1 / ((m + 1) * (m + 2)) / A) := by
    simp only [hg_def, windowBound]
    rw [integral_const_mul, integral_add ((hint1 x).const_mul _) ((hint2 x).div_const _),
      integral_const_mul, integral_div, integral_norm_coh_pow, integral_norm_coh_pow_mul_chord_sq]
  have hmono : ∫ w, |‖coh x w‖ ^ (4 * m) - ‖coh y w‖ ^ (4 * m)| ∂sphereMeasure ≤
      ∫ w, (g x w + g y w) ∂sphereMeasure :=
    integral_mono_of_nonneg (.of_forall fun w ↦ abs_nonneg _) ((hg x).add (hg y))
      (.of_forall fun w ↦ abs_window_sub_le hm hA x y w)
  rw [integral_add (hg x) (hg y), hgi, hgi] at hmono
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc _ ≤ (2 * m + 1) * (2 * m * ((A + 1) * D ^ 2 * (1 / (m + 1)) + 1 / ((m + 1) * (m + 2)) / A) +
        2 * m * ((A + 1) * D ^ 2 * (1 / (m + 1)) + 1 / ((m + 1) * (m + 2)) / A)) := by gcongr
    _ = 8 * m * (A + 1) * D ^ 2 * ((2 * m + 1) / (2 * (m + 1))) +
          8 / A * (m * (2 * m + 1) / (2 * ((m + 1) * (m + 2)))) := by field_simp; ring
    _ ≤ 8 * m * (A + 1) * D ^ 2 * 1 + 8 / A * 1 := by
        gcongr
        · rw [div_le_one (by positivity)]; linarith
        · rw [div_le_one (by positivity)]; nlinarith
    _ = _ := by ring

/-- Difference of powers of numbers in the unit disc. -/
private theorem norm_pow_sub_pow_le' {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  rw [← (Commute.all a b).mul_geom_sum₂ k, norm_mul, mul_comm]
  gcongr
  exact (norm_sum_le_of_le (n := fun _ ↦ 1) _ fun i _ ↦ by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) hb)
      (by positivity) zero_le_one).trans_eq (one_mul 1)).trans_eq (by simp)

/-- `Φₙ` is continuous. -/
private theorem continuous_coherentVector (n : ℕ) : Continuous (coherentVector n) := by
  unfold coherentVector
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
  have : 0 < √(1 + ‖z‖ ^ 2) := by positivity
  exact_mod_cast (pow_pos this n).ne'

/-- The projection of a bounded continuous function is a section. -/
private theorem isSection_proj (n : ℕ) {g : ℂ → ℂ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M) :
    IsSection n fun ζ ↦ (n + 1) * ∫ z, coh ζ z ^ n * g z ∂σ := by
  have hΦ (z) : ‖coherentVector n z‖ ≤ √(n + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), (isCoherent_coherentVector n).norm_sq]
  have hi : Integrable (fun z ↦ g z • coherentVector n z) σ :=
    integrable_of_continuous_of_norm_le (hg.smul (continuous_coherentVector n)) (M := M * √(n + 1))
      fun z ↦ by
      rw [norm_smul]
      exact mul_le_mul (hM z) (hΦ z) (norm_nonneg _) ((norm_nonneg _).trans (hM z))
  refine isSection_iff_exists_inner.2 ⟨∫ z, g z • coherentVector n z ∂σ, fun ζ ↦ ?_⟩
  rw [← integral_inner hi, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [inner_smul_right, inner_coherentVector]
  ring

/-- `D_w(ζ, z)`. -/
private noncomputable def ker (n k m : ℕ) (w ζ z : ℂ) : ℂ :=
  (n + 1) * (‖coh z w‖ ^ (2 * m) : ℝ) * coh w z ^ k -
    (n + k + 1) * (‖coh ζ w‖ ^ (2 * m) : ℝ) * (coh w ζ * coh ζ z) ^ k

/-- The bound of the kernel of the error. -/
private theorem norm_ker_le (n k m : ℕ) (w ζ z : ℂ) :
    ‖ker n k m w ζ z‖ ≤ (n + 1) * |‖coh ζ w‖ ^ (2 * m) - ‖coh z w‖ ^ (2 * m)| +
      (n + 1) * (‖coh ζ w‖ ^ (2 * m) * (k * (chord ζ w * chord ζ z))) +
        k * ‖coh ζ w‖ ^ (2 * m) := by
  set S := ‖coh ζ w‖ ^ (2 * m)
  set T := ‖coh z w‖ ^ (2 * m)
  have hS : 0 ≤ S := by positivity
  have h1 : ‖coh w z ^ k‖ ≤ 1 := by rw [norm_pow]; exact norm_coh_pow_le_one _ _ _
  have h2' : ‖coh w ζ * coh ζ z‖ ≤ 1 := by
    rw [norm_mul]; 
    exact (mul_le_mul (norm_coh_le_one _ _) (norm_coh_le_one _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h2 : ‖(coh w ζ * coh ζ z) ^ k‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h2'
  have h3 : ‖coh w z ^ k - (coh w ζ * coh ζ z) ^ k‖ ≤ k * (chord ζ w * chord ζ z) := by
    have := norm_pow_sub_pow_le' (norm_coh_le_one w z) h2' k
    rwa [norm_coh_sub_mul, chord_comm w ζ] at this
  have e : ker n k m w ζ z = (n + 1) * (((T - S : ℝ) : ℂ) * coh w z ^ k) +
      (n + 1) * ((S : ℂ) * (coh w z ^ k - (coh w ζ * coh ζ z) ^ k)) -
        k * ((S : ℂ) * (coh w ζ * coh ζ z) ^ k) := by
    rw [ker, show ‖coh z w‖ ^ (2 * m) = T from rfl, show ‖coh ζ w‖ ^ (2 * m) = S from rfl]
    push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_natCast_add_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    gcongr; exact mul_le_of_le_one_right (abs_nonneg _) h1
  · rw [norm_mul, norm_natCast_add_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]
    gcongr
  · rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]
    gcongr; exact mul_le_of_le_one_right hS h2

/-- A uniform bound of the kernel of the error. -/
private theorem norm_ker_le_const (n k m : ℕ) (w ζ z : ℂ) :
    ‖ker n k m w ζ z‖ ≤ (n + 1) * 2 + (n + 1) * k + k := by
  refine (norm_ker_le n k m w ζ z).trans ?_
  have h1 := norm_coh_pow_le_one ζ w (2 * m)
  have h2 := norm_coh_pow_le_one z w (2 * m)
  have h3 : 0 ≤ ‖coh ζ w‖ ^ (2 * m) := by positivity
  have h4 : 0 ≤ ‖coh z w‖ ^ (2 * m) := by positivity
  have h5 := chord_nonneg ζ w; have h6 := chord_nonneg ζ z
  have h7 : |‖coh ζ w‖ ^ (2 * m) - ‖coh z w‖ ^ (2 * m)| ≤ 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ ((n : ℝ) + 1) * 2 + (n + 1) * (1 * (k * (1 * 1))) + k * 1 := by
        gcongr <;> exact chord_le_one _ _
    _ = _ := by ring

/-- The kernel of the error is continuous. -/
private theorem continuous_ker (n k m : ℕ) {X : Type*} [TopologicalSpace X] {f g h : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ ker n k m (f x) (g x) (h x) := by
  unfold ker; fun_prop

/-- The mean square of the kernel of the error. -/
private theorem integral_norm_ker_sq_le (n k m : ℕ) {A : ℝ} (hA : 0 < A) (ζ z : ℂ) :
    (2 * m + 1) * ∫ w, ‖ker n k m w ζ z‖ ^ 2 ∂σ ≤ 3 * (n + 1) ^ 2 *
      ((8 * m * (A + 1) + k ^ 2 / (2 * m + 2)) * chord ζ z ^ 2 + (8 / A + (k / (n + 1)) ^ 2)) := by
  set d := chord ζ z
  have := chord_nonneg ζ z
  have i1 : Integrable (fun w ↦ |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)|) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 2) fun w ↦ by
      have h1 := norm_coh_pow_le_one ζ w (4 * m)
      have h2 := norm_coh_pow_le_one z w (4 * m)
      have h3 : 0 ≤ ‖coh ζ w‖ ^ (4 * m) := by positivity
      have h4 : 0 ≤ ‖coh z w‖ ^ (4 * m) := by positivity
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have i2 : Integrable (fun w ↦ ‖coh ζ w‖ ^ (2 * (2 * m)) * chord ζ w ^ 2) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (chord_sq_le_one _ _)
        (by positivity) zero_le_one
  have i3 : Integrable (fun w ↦ ‖coh ζ w‖ ^ (2 * (2 * m))) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have pt (w : ℂ) : ‖ker n k m w ζ z‖ ^ 2 ≤
      3 * (n + 1) ^ 2 * |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)| +
        3 * (n + 1) ^ 2 * k ^ 2 * d ^ 2 * (‖coh ζ w‖ ^ (2 * (2 * m)) * chord ζ w ^ 2) +
          3 * k ^ 2 * ‖coh ζ w‖ ^ (2 * (2 * m)) := by
    have h := norm_ker_le n k m w ζ z
    set S := ‖coh ζ w‖ ^ (2 * m) with hSd
    set T := ‖coh z w‖ ^ (2 * m) with hTd
    have hS : 0 ≤ S := by positivity
    have hT : 0 ≤ T := by positivity
    have e1 : ‖coh ζ w‖ ^ (4 * m) = S ^ 2 := by rw [hSd, ← pow_mul]; congr 1; ring
    have e2 : ‖coh z w‖ ^ (4 * m) = T ^ 2 := by rw [hTd, ← pow_mul]; congr 1; ring
    have e3 : ‖coh ζ w‖ ^ (2 * (2 * m)) = S ^ 2 := by rw [hSd, ← pow_mul]; congr 1; ring
    have h1 : |S - T| ^ 2 ≤ |S ^ 2 - T ^ 2| := by
      rw [show S ^ 2 - T ^ 2 = (S - T) * (S + T) by ring, abs_mul, sq,
        abs_of_nonneg (by positivity : 0 ≤ S + T)]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [e1, e2, e3]
    set a := ((n : ℝ) + 1) * |S - T|
    set b := ((n : ℝ) + 1) * (S * (k * (chord ζ w * d)))
    set c := (k : ℝ) * S
    calc _ ≤ (a + b + c) ^ 2 := by gcongr
      _ ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
      _ = 3 * (n + 1) ^ 2 * |S - T| ^ 2 + 3 * (n + 1) ^ 2 * k ^ 2 * d ^ 2 *
            (S ^ 2 * chord ζ w ^ 2) + 3 * k ^ 2 * S ^ 2 := by ring
      _ ≤ _ := by gcongr
  have i12 : Integrable (fun w ↦ 3 * (n + 1) ^ 2 * |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)| +
      3 * (n + 1) ^ 2 * k ^ 2 * d ^ 2 * (‖coh ζ w‖ ^ (2 * (2 * m)) * chord ζ w ^ 2)) σ :=
    (i1.const_mul _).add (i2.const_mul _)
  have hi : ∫ w, ‖ker n k m w ζ z‖ ^ 2 ∂σ ≤
      3 * (n + 1) ^ 2 * ∫ w, |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)| ∂σ +
        3 * (n + 1) ^ 2 * k ^ 2 * d ^ 2 * (1 / (((2 * m : ℕ) + 1) * ((2 * m : ℕ) + 2))) +
          3 * k ^ 2 * (1 / ((2 * m : ℕ) + 1)) := by
    refine (integral_mono_of_nonneg (.of_forall fun w ↦ by positivity)
      (i12.add (i3.const_mul _)) (.of_forall pt)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add i12 (i3.const_mul _),
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_norm_coh_pow_right, integral_norm_coh_pow_mul_chord_sq_right]
  have hL1 := integral_abs_window_sub_le m hA ζ z
  push_cast at hi
  calc _ ≤ (2 * m + 1) * (3 * (n + 1) ^ 2 *
        ∫ w, |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)| ∂σ +
        3 * (n + 1) ^ 2 * k ^ 2 * d ^ 2 * (1 / ((2 * m + 1) * (2 * m + 2))) +
          3 * k ^ 2 * (1 / (2 * m + 1))) := by gcongr
    _ = 3 * (n + 1) ^ 2 * ((2 * m + 1) *
          ∫ w, |‖coh ζ w‖ ^ (4 * m) - ‖coh z w‖ ^ (4 * m)| ∂σ) +
        3 * (n + 1) ^ 2 * (k ^ 2 / (2 * m + 2) * d ^ 2 + (k / (n + 1)) ^ 2) := by
        field_simp
        ring
    _ ≤ 3 * (n + 1) ^ 2 * (8 * m * (A + 1) * d ^ 2 + 8 / A) +
        3 * (n + 1) ^ 2 * (k ^ 2 / (2 * m + 2) * d ^ 2 + (k / (n + 1)) ^ 2) := by gcongr
    _ = _ := by ring

/-- The windowed function `G_w`. -/
private noncomputable def wfun (k m : ℕ) (F : ℂ → ℂ) (w z : ℂ) : ℂ :=
  F z * (‖coh z w‖ ^ (2 * m) : ℝ) * coh w z ^ k

/-- The modulus of the windowed function. -/
private theorem norm_wfun_sq (k m : ℕ) (F : ℂ → ℂ) (w z : ℂ) :
    ‖wfun k m F w z‖ ^ 2 = ‖F z‖ ^ 2 * ‖coh z w‖ ^ (2 * (2 * m + k)) := by
  rw [wfun, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_coh_comm w z]
  ring

/-- The projection of `G_w`. -/
private noncomputable def pfun (n k m : ℕ) (F : ℂ → ℂ) (w ζ : ℂ) : ℂ :=
  (n + 1) * ∫ z, coh ζ z ^ n * wfun k m F w z ∂σ

/-- The integrand of the bound of the error. -/
private noncomputable def err (n k m : ℕ) (F : ℂ → ℂ) (w ζ z : ℂ) : ℝ :=
  ‖coh ζ z‖ ^ n * (‖F z‖ * ‖ker n k m w ζ z‖) ^ 2

variable {n k m : ℕ} {F : ℂ → ℂ} {M : ℝ}

/-- The windowed function is bounded. -/
private theorem norm_wfun_le (hM : ∀ z, ‖F z‖ ≤ M) (w z : ℂ) : ‖wfun k m F w z‖ ≤ M := by
  rw [wfun, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_coh_pow_le_one z w (2 * m)
  have h2 := norm_coh_pow_le_one w z k
  have hM0 := (norm_nonneg _).trans (hM z)
  calc _ ≤ M * 1 * 1 := by gcongr; exact hM z
    _ = M := by ring

/-- The square of the error at a point. -/
private theorem norm_error_sq_le (hF : IsSection (n + k) F) (hM : ∀ z, ‖F z‖ ≤ M) (w ζ : ℂ) :
    ‖pfun n k m F w ζ - wfun k m F w ζ‖ ^ 2 ≤ 2 / (n + 1) * ∫ z, err n k m F w ζ z ∂σ := by
  have hc := hF.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hK := continuous_ker n k m (f := fun _ : ℂ ↦ w) (g := fun _ ↦ ζ) (h := fun z ↦ z)
    (by fun_prop) (by fun_prop) (by fun_prop)
  set L : ℝ := (n + 1) * 2 + (n + 1) * k + k
  have hL (z) : ‖ker n k m w ζ z‖ ≤ L := norm_ker_le_const n k m w ζ z
  have hfL (z) : ‖F z‖ * ‖ker n k m w ζ z‖ ≤ M * L := by gcongr; exacts [hM z, hL z]
  have k1 : Integrable (fun z ↦ coh ζ z ^ n * wfun k m F w z) σ :=
    integrable_of_continuous_of_norm_le (by unfold wfun; fun_prop) (M := 1 * M) fun z ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (norm_wfun_le hM w z) (norm_nonneg _) zero_le_one
  have k2 : Integrable (fun z ↦ coh ζ z ^ (n + k) * F z) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * M) fun z ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (hM z) (norm_nonneg _) zero_le_one
  have e : pfun n k m F w ζ - wfun k m F w ζ =
      ∫ z, coh ζ z ^ n * (F z * ker n k m w ζ z) ∂σ := by
    have h1 : wfun k m F w ζ = ((n + k + 1) * ((‖coh ζ w‖ ^ (2 * m) : ℝ) * coh w ζ ^ k)) *
        ∫ z, coh ζ z ^ (n + k) * F z ∂σ := by
      have := hF.reproducing ζ
      rw [wfun, ← this]; push_cast; ring
    rw [h1, pfun, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (k1.const_mul _) (k2.const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [wfun, ker]; ring
  have h2 : ‖pfun n k m F w ζ - wfun k m F w ζ‖ ≤
      ∫ z, ‖coh ζ z‖ ^ n * (‖F z‖ * ‖ker n k m w ζ z‖) ∂σ := by
    rw [e]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
    simp only [norm_mul, norm_pow]
  have i1 : Integrable (fun z ↦ ‖coh ζ z‖ ^ n) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_coh_pow_le_one _ _ _
  have i2 : Integrable (fun z ↦ ‖coh ζ z‖ ^ n * (‖F z‖ * ‖ker n k m w ζ z‖)) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * (M * L)) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (hfL z) (by positivity) zero_le_one
  have i3 : Integrable (fun z ↦ ‖coh ζ z‖ ^ n * (‖F z‖ * ‖ker n k m w ζ z‖) ^ 2) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := 1 * (M * L) ^ 2) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (norm_coh_pow_le_one _ _ _) (pow_le_pow_left₀ (by positivity) (hfL z) 2)
        (by positivity) zero_le_one
  calc _ ≤ (∫ z, ‖coh ζ z‖ ^ n * (‖F z‖ * ‖ker n k m w ζ z‖) ∂σ) ^ 2 := by gcongr
    _ ≤ _ := sq_integral_mul_le (fun z ↦ by positivity) i1 i2 i3
    _ ≤ _ := mul_le_mul_of_nonneg_right (integral_norm_coh_le n ζ)
        (integral_nonneg fun z ↦ by positivity)

/-- The integrability of the bound of the error. -/
private theorem integrable_err {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    (hc : Continuous F) (hM : ∀ z, ‖F z‖ ≤ M) {f g h : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Integrable (fun x ↦ err n k m F (f x) (g x) (h x)) μ := by
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hK := continuous_ker n k m hf hg hh
  refine integrable_of_continuous_of_norm_le (by unfold err; fun_prop)
    (M := 1 * (M * ((n + 1) * 2 + (n + 1) * k + k)) ^ 2)
    fun x ↦ ?_
  rw [err, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_ker_le_const n k m (f x) (g x) (h x)
  have h2 := norm_coh_pow_le_one (g x) (h x) n
  gcongr
  exact hM _

/-- The inequality for one window. -/
private theorem window_ineq {l : ℝ} (hl : 0 < l) {Λ : Finset ℂ} (hF : IsSection (n + k) F)
    (hM : ∀ z, ‖F z‖ ≤ M)
    (h : ∀ F, IsSection n F → l * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂σ ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2) (w : ℂ) :
    ∫ z, ‖wfun k m F w z‖ ^ 2 ∂σ ≤
      4 / (l * (n + 1)) * (∑ ζ ∈ Λ, ‖wfun k m F w ζ‖ ^ 2 +
        ∑ ζ ∈ Λ, 2 / (n + 1) * ∫ z, err n k m F w ζ z ∂σ) +
      2 * (2 / (n + 1) * ∫ p : ℂ × ℂ, err n k m F w p.1 p.2 ∂(Measure.prod σ σ)) := by
  have hc := hF.continuous
  have hgc : Continuous (wfun k m F w) := by unfold wfun; fun_prop
  have hP : IsSection n (pfun n k m F w) := isSection_proj n hgc (norm_wfun_le hM w)
  obtain ⟨M', hM'⟩ := hP.exists_bound
  have hpc := hP.continuous
  have j1 : Integrable (fun z ↦ ‖pfun n k m F w z‖ ^ 2) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := M' ^ 2) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hM' z
  have j2 : Integrable (fun z ↦ ‖pfun n k m F w z - wfun k m F w z‖ ^ 2) σ :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := (M' + M) ^ 2) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hM' z) (norm_wfun_le hM w z))
  have sq2 (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖b - a‖ ^ 2 := by
    have : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
      calc ‖a‖ = ‖b - (b - a)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    calc _ ≤ (‖b‖ + ‖b - a‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖b‖ - ‖b - a‖)]
  have s1 : ∫ z, ‖wfun k m F w z‖ ^ 2 ∂σ ≤ 2 * ∫ z, ‖pfun n k m F w z‖ ^ 2 ∂σ +
      2 * ∫ z, ‖pfun n k m F w z - wfun k m F w z‖ ^ 2 ∂σ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (j1.const_mul _) (j2.const_mul _)]
    exact integral_mono_of_nonneg (.of_forall fun z ↦ by positivity)
      ((j1.const_mul _).add (j2.const_mul _)) (.of_forall fun z ↦ sq2 _ _)
  have ie : Integrable (fun p : ℂ × ℂ ↦ err n k m F w p.1 p.2) (Measure.prod σ σ) :=
    integrable_err hc hM continuous_const continuous_fst continuous_snd
  have s2 : ∫ z, ‖pfun n k m F w z - wfun k m F w z‖ ^ 2 ∂σ ≤
      2 / (n + 1) * ∫ p : ℂ × ℂ, err n k m F w p.1 p.2 ∂(Measure.prod σ σ) := by
    rw [integral_prod _ ie, ← integral_const_mul]
    exact integral_mono j2 (ie.integral_prod_left.const_mul _)
      fun ζ ↦ norm_error_sq_le hF hM w ζ
  have s3 : ∑ ζ ∈ Λ, ‖pfun n k m F w ζ‖ ^ 2 ≤ 2 * (∑ ζ ∈ Λ, ‖wfun k m F w ζ‖ ^ 2 +
        ∑ ζ ∈ Λ, 2 / (n + 1) * ∫ z, err n k m F w ζ z ∂σ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ζ _ ↦ ?_
    have h1 := sq2 (pfun n k m F w ζ) (wfun k m F w ζ)
    rw [norm_sub_rev] at h1
    linarith [norm_error_sq_le (m := m) hF hM w ζ]
  have s4 : ∫ z, ‖pfun n k m F w z‖ ^ 2 ∂σ ≤ 1 / (l * (n + 1)) *
      ∑ ζ ∈ Λ, ‖pfun n k m F w ζ‖ ^ 2 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
    exact h _ hP
  calc _ ≤ _ := s1
    _ ≤ 2 * (1 / (l * (n + 1)) * (2 * (∑ ζ ∈ Λ, ‖wfun k m F w ζ‖ ^ 2 +
        ∑ ζ ∈ Λ, 2 / (n + 1) * ∫ z, err n k m F w ζ z ∂σ))) +
      2 * (2 / (n + 1) * ∫ p : ℂ × ℂ, err n k m F w p.1 p.2 ∂(Measure.prod σ σ)) := by
        gcongr; exact s4.trans (by gcongr)
    _ = _ := by ring

/-- The mean of the bound of the error. -/
private theorem integral_err_le {A : ℝ} (hA : 0 < A) (F : ℂ → ℂ) (ζ z : ℂ) :
    (2 * m + 1) * ∫ w, err n k m F w ζ z ∂σ ≤ 3 * (n + 1) ^ 2 * (‖F z‖ ^ 2 *
      (‖coh ζ z‖ ^ n * ((8 * m * (A + 1) + k ^ 2 / (2 * m + 2)) * chord ζ z ^ 2 +
        (8 / A + (k / (n + 1)) ^ 2)))) := by
  have : ∫ w, err n k m F w ζ z ∂σ =
      ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 * ∫ w, ‖ker n k m w ζ z‖ ^ 2 ∂σ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ by simp only [err]; ring)
  rw [this]
  calc _ = ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 * ((2 * m + 1) * ∫ w, ‖ker n k m w ζ z‖ ^ 2 ∂σ) := by ring
    _ ≤ ‖coh ζ z‖ ^ n * ‖F z‖ ^ 2 * _ :=
        mul_le_mul_of_nonneg_left (integral_norm_ker_sq_le n k m hA ζ z) (by positivity)
    _ = _ := by ring

/-- The errors at the points, in the mean over the windows. -/
private theorem sum_integral_err_le {A B η : ℝ} (hA : 0 < A) (hF : IsSection (n + k) F)
    (hM : ∀ z, ‖F z‖ ≤ M)
    {P e : ℝ} (hP : P = 8 * m * (A + 1) + k ^ 2 / (2 * m + 2))
    (he : e = 8 / A + (k / (n + 1)) ^ 2)
    (hη : η = 64 * P / (n + 1) + 8 * e) {Λ : Finset ℂ} (hB : IsBesselAt B n Λ) :
    (2 * m + 1) * ∑ ζ ∈ Λ, ∫ w, ∫ z, err n k m F w ζ z ∂sphereMeasure ∂sphereMeasure ≤
      3 * (n + 1) ^ 2 * (B * η * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure) := by
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hc := hF.continuous
  have := (norm_nonneg _).trans (hM 0)
  have iF := hF.integrable_norm_sq
  have hW (ζ z) : ‖coh ζ z‖ ^ n * (P * chord ζ z ^ 2 + e) ≤ 1 * (P * 1 + e) := by
    have h1 := chord_sq_le_one ζ z
    exact mul_le_mul (norm_coh_pow_le_one _ _ _) (by gcongr) (by positivity) zero_le_one
  have iB (ζ) : Integrable
      (fun z ↦ ‖F z‖ ^ 2 * (‖coh ζ z‖ ^ n * (P * chord ζ z ^ 2 + e))) sphereMeasure :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := M ^ 2 * (1 * (P * 1 + e))) fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM z) 2) (hW ζ z) (by positivity)
        (by positivity)
  have a1 (ζ) : (2 * m + 1) * ∫ w, ∫ z, err n k m F w ζ z ∂σ ∂σ ≤ 3 * (n + 1) ^ 2 *
      ∫ z, ‖F z‖ ^ 2 * (‖coh ζ z‖ ^ n * (P * chord ζ z ^ 2 + e)) ∂σ := by
    have i : Integrable (fun p : ℂ × ℂ ↦ err n k m F p.1 ζ p.2) (Measure.prod σ σ) :=
      integrable_err hc hM continuous_fst continuous_const continuous_snd
    rw [integral_integral_swap i, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (i.integral_prod_right.const_mul _) ((iB ζ).const_mul _)
      fun z ↦ (integral_err_le hA F ζ z).trans_eq (by rw [hP, he])
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun ζ _ ↦ a1 ζ).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun ζ _ ↦ iB ζ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun ζ _ ↦ iB ζ) (iF.const_mul _) fun z ↦ ?_
  simp only [← Finset.mul_sum]
  rw [mul_comm (B * η)]
  gcongr
  exact (hB.sum_error_le (j := n) (by omega) hP0 he0 z).trans_eq (by rw [hη])

/-- The errors in the whole plane, in the mean over the windows. -/
private theorem integral_integral_err_le {A η : ℝ} (hA : 0 < A) (hF : IsSection (n + k) F)
    (hM : ∀ z, ‖F z‖ ≤ M)
    {P e : ℝ} (hP : P = 8 * m * (A + 1) + k ^ 2 / (2 * m + 2))
    (he : e = 8 / A + (k / (n + 1)) ^ 2)
    (hη : η = 64 * P / (n + 1) + 8 * e) :
    (2 * m + 1) * ∫ w, ∫ p : ℂ × ℂ, err n k m F w p.1 p.2
        ∂(Measure.prod sphereMeasure sphereMeasure) ∂sphereMeasure ≤
      3 * (n + 1) ^ 2 * (η / (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure) := by
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hc := hF.continuous
  have := (norm_nonneg _).trans (hM 0)
  have iF := hF.integrable_norm_sq
  have hW (ζ z) : ‖coh ζ z‖ ^ n * (P * chord ζ z ^ 2 + e) ≤ 1 * (P * 1 + e) := by
    have h1 := chord_sq_le_one ζ z
    exact mul_le_mul (norm_coh_pow_le_one _ _ _) (by gcongr) (by positivity) zero_le_one
  have i : Integrable (fun q : ℂ × ℂ × ℂ ↦ err n k m F q.1 q.2.1 q.2.2)
      (Measure.prod σ (Measure.prod σ σ)) :=
    integrable_err hc hM continuous_fst (by fun_prop) (by fun_prop)
  have iB2 : Integrable (fun p : ℂ × ℂ ↦
      ‖F p.2‖ ^ 2 * (‖coh p.1 p.2‖ ^ n * (P * chord p.1 p.2 ^ 2 + e))) (Measure.prod σ σ) :=
    integrable_of_continuous_of_norm_le (by fun_prop) (M := M ^ 2 * (1 * (P * 1 + e))) fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2) (hW _ _) (by positivity)
        (by positivity)
  rw [integral_integral_swap i, ← integral_const_mul]
  refine (integral_mono (i.integral_prod_right.const_mul _) (iB2.const_mul (3 * (n + 1) ^ 2))
    fun p ↦ (integral_err_le hA F p.1 p.2).trans_eq (by rw [hP, he])).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_prod_symm _ iB2, ← integral_const_mul]
  refine integral_mono iB2.integral_prod_right (iF.const_mul _) fun z ↦ ?_
  simp only
  rw [integral_const_mul, mul_comm (η / _), hη]
  gcongr
  exact integral_error_le (j := n) (by omega) hP0 he0 z

/-- The inequality before the choice of the constants. -/
private theorem frame_core {l B A : ℝ} (hA : 0 < A) (hl : 0 < l) (hkm : k ≤ m) {Λ : Finset ℂ}
    (hB : IsBesselAt B n Λ) (hF : IsSection (n + k) F)
    (h : ∀ F, IsSection n F → l * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂σ ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2) :
    (1 / 2 - (24 * B / l + 12) * (64 * (8 * m * (A + 1) + k ^ 2 / (2 * m + 2)) / (n + 1) +
      8 * (8 / A + (k / (n + 1)) ^ 2))) * ∫ z, ‖F z‖ ^ 2 ∂σ ≤
        4 / (l * (n + 1)) * ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hc := hF.continuous
  set P : ℝ := 8 * m * (A + 1) + k ^ 2 / (2 * m + 2) with hP
  set e : ℝ := 8 / A + (k / (n + 1)) ^ 2 with hη_e
  have : 0 ≤ P := by positivity
  have : 0 ≤ e := by positivity
  set η := 64 * P / (n + 1) + 8 * e
  set I := ∫ z, ‖F z‖ ^ 2 ∂σ with hI
  have := (norm_nonneg _).trans (hM 0)
  have := hF.integrable_norm_sq
  -- the errors
  have E1 := sum_integral_err_le (η := η) hA hF hM hP hη_e rfl hB
  have E2 := integral_integral_err_le (η := η) hA hF hM hP hη_e rfl
  rw [← hI] at E1 E2
  -- the integral of the inequalities for the windows
  have iw (ζ) : Integrable (fun w ↦ ‖wfun k m F w ζ‖ ^ 2) σ :=
    integrable_of_continuous_of_norm_le (by unfold wfun; fun_prop) (M := M ^ 2) fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact norm_wfun_le hM w ζ
  have iw2 : Integrable (fun p : ℂ × ℂ ↦ ‖wfun k m F p.1 p.2‖ ^ 2) (Measure.prod σ σ) :=
    integrable_of_continuous_of_norm_le (by unfold wfun; fun_prop) (M := M ^ 2) fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact norm_wfun_le hM _ _
  have jw (ζ) : ∫ w, ‖wfun k m F w ζ‖ ^ 2 ∂σ = ‖F ζ‖ ^ 2 * (1 / ((2 * m + k : ℕ) + 1)) := by
    simp only [norm_wfun_sq, integral_const_mul, integral_norm_coh_pow_right]
  have i1 (ζ) : Integrable (fun w ↦ ∫ z, err n k m F w ζ z ∂σ) σ :=
    (integrable_err (μ := Measure.prod σ σ) hc hM continuous_fst (continuous_const (y := ζ))
      continuous_snd).integral_prod_left
  have i2 : Integrable (fun w ↦ ∫ p : ℂ × ℂ, err n k m F w p.1 p.2 ∂(Measure.prod σ σ)) σ :=
    (integrable_err (μ := Measure.prod σ (Measure.prod σ σ)) (f := fun q ↦ q.1) (g := fun q ↦ q.2.1)
      (h := fun q ↦ q.2.2) hc hM (by fun_prop) (by fun_prop) (by fun_prop)).integral_prod_left
  have r1 : Integrable (fun w ↦ ∑ ζ ∈ Λ, ‖wfun k m F w ζ‖ ^ 2) σ :=
    integrable_finsetSum _ fun ζ _ ↦ iw ζ
  have r2 : Integrable (fun w ↦ ∑ ζ ∈ Λ, 2 / ((n : ℝ) + 1) * ∫ z, err n k m F w ζ z ∂σ) σ :=
    integrable_finsetSum _ fun ζ _ ↦ (i1 ζ).const_mul _
  have r12 : Integrable (fun w ↦ 4 / (l * (n + 1)) * (∑ ζ ∈ Λ, ‖wfun k m F w ζ‖ ^ 2 +
      ∑ ζ ∈ Λ, 2 / ((n : ℝ) + 1) * ∫ z, err n k m F w ζ z ∂σ)) σ := (r1.add r2).const_mul _
  have r3 := (i2.const_mul (2 / ((n : ℝ) + 1))).const_mul 2
  have main := integral_mono_of_nonneg (.of_forall fun w ↦ integral_nonneg fun z ↦ by positivity)
    (r12.add r3) (.of_forall fun w ↦ window_ineq (m := m) hl hF hM h w)
  simp only [Pi.add_apply] at main
  rw [integral_integral_swap iw2, integral_add r12 r3, integral_const_mul, integral_add r1 r2,
    integral_finsetSum _ fun ζ _ ↦ iw ζ, integral_finsetSum _ fun ζ _ ↦ (i1 ζ).const_mul _,
    integral_const_mul, integral_const_mul] at main
  simp only [jw, integral_mul_const, integral_const_mul] at main
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← hI] at main
  set s' := ∑ ζ ∈ Λ, ‖F ζ‖ ^ 2
  set X := ∑ ζ ∈ Λ, ∫ w, ∫ z, err n k m F w ζ z ∂σ ∂σ
  set Y := ∫ w, ∫ p : ℂ × ℂ, err n k m F w p.1 p.2 ∂(Measure.prod σ σ) ∂σ
  set r : ℝ := 1 / ((2 * m + k : ℕ) + 1)
  have hr : 1 / 2 ≤ (2 * m + 1) * r := by
    rw [mul_one_div, div_le_div_iff₀ two_pos (by positivity)]
    exact_mod_cast (by omega : 1 * (2 * m + k + 1) ≤ (2 * m + 1) * 2)
  have hr' : (2 * m + 1) * r ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * m + k + 1)
  have : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  have : 0 ≤ s' := by positivity
  have fin : 1 / 2 * I ≤ 4 / (l * (n + 1)) * (s' + 2 / (n + 1) *
      (3 * (n + 1) ^ 2 * (B * η * I))) + 2 * (2 / (n + 1) *
        (3 * (n + 1) ^ 2 * (η / (n + 1) * I))) := by
    calc 1 / 2 * I ≤ (2 * m + 1) * r * I := by gcongr
      _ = (2 * m + 1) * (I * r) := by ring
      _ ≤ (2 * m + 1) * (4 / (l * (n + 1)) * (s' * r + 2 / (n + 1) * X) +
            2 * (2 / (n + 1) * Y)) := by gcongr
      _ = 4 / (l * (n + 1)) * (s' * ((2 * m + 1) * r) + 2 / (n + 1) * ((2 * m + 1) * X)) +
            2 * (2 / (n + 1) * ((2 * m + 1) * Y)) := by ring
      _ ≤ 4 / (l * (n + 1)) * (s' * 1 + 2 / (n + 1) * (3 * (n + 1) ^ 2 * (B * η * I))) +
            2 * (2 / (n + 1) * (3 * (n + 1) ^ 2 * (η / (n + 1) * I))) := by gcongr
      _ = _ := by rw [mul_one]
  have : 4 / (l * (n + 1)) * (s' + 2 / (n + 1) * (3 * (n + 1) ^ 2 * (B * η * I))) +
      2 * (2 / (n + 1) * (3 * (n + 1) ^ 2 * (η / (n + 1) * I))) =
        4 / (l * (n + 1)) * s' + (24 * B / l + 12) * η * I := by field_simp; ring
  linarith

/-- **Frames are stable under a small increase of the degree.** -/
theorem exists_frame_shift {l B : ℝ} (hl : 0 < l) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ n k : ℕ, (k : ℝ) ≤ ε * n → ∀ Λ : Finset ℂ, IsBesselAt B n Λ →
      (∀ F, IsSection n F →
        l * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2) →
      ∀ F, IsSection (n + k) F →
        l / 16 * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  set H := 24 * B / l + 12 with hH
  have hH0 : 0 < H := by positivity
  -- `A = 1024 H`, `θ = 1 / (8192 H (A + 1))`, `ε = min (θ / (512 H)) (1 / 2)`
  set A := 1024 * H with hAd
  have hA : 0 < A := by positivity
  set θ := 1 / (8192 * H * (A + 1)) with hθd
  have hθ : 0 < θ := by positivity
  have hH12 : 12 ≤ H := by rw [hH]; linarith [show 0 < 24 * B / l by positivity]
  have hθ1 : θ ≤ 1 := by
    rw [hθd, div_le_one (by positivity)]; nlinarith
  set ε := min (θ / (512 * H)) (1 / 2)
  have hε : 0 < ε := by positivity
  have e2 : ε ≤ 1 / 2 := min_le_right _ _
  have e3 : ε ≤ θ / (512 * H) := min_le_left _ _
  have e1 : ε ≤ θ := e3.trans (div_le_self hθ.le (by linarith))
  refine ⟨ε, hε, e2, fun n k hk Λ hBes h F hF ↦ ?_⟩
  have : 0 ≤ ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure := integral_nonneg fun z ↦ by positivity
  have hkθ : k ≤ ⌊θ * n⌋₊ := Nat.le_floor (hk.trans (by gcongr))
  have core := frame_core hA hl hkθ hBes hF h
  rw [← hH] at core
  set m := ⌊θ * n⌋₊
  have hm : (m : ℝ) ≤ θ * n := Nat.floor_le (by positivity)
  have hm' : θ * n < m + 1 := Nat.lt_floor_add_one _
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t1 : (m : ℝ) / (n + 1) ≤ θ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have t2 : (k : ℝ) / (n + 1) ≤ ε := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have t3 : (k : ℝ) / (2 * m + 2) ≤ ε / (2 * θ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k : ℝ) * (2 * θ) ≤ ε * n * (2 * θ) := by gcongr
      _ = ε * (2 * (θ * n)) := by ring
      _ ≤ _ := by gcongr; linarith
  have sm : H * (64 * (8 * m * (A + 1) + k ^ 2 / (2 * m + 2)) / (n + 1) +
      8 * (8 / A + (k / (n + 1)) ^ 2)) ≤ 1 / 4 := by
    calc _ = 512 * H * (A + 1) * (m / (n + 1)) + 64 * H * ((k / (n + 1)) * (k / (2 * m + 2))) +
          64 * H / A + 8 * H * (k / (n + 1)) ^ 2 := by ring
      _ ≤ 512 * H * (A + 1) * θ + 64 * H * (ε * (ε / (2 * θ))) + 64 * H / A +
          8 * H * ε ^ 2 := by gcongr
      _ ≤ 1 / 16 + 1 / 16 + 1 / 16 + 1 / 16 := by
          have a1 : 512 * H * (A + 1) * θ = 1 / 16 := by rw [hθd]; field_simp; norm_num
          have a2 : 64 * H * (ε * (ε / (2 * θ))) ≤ 1 / 16 := by
            calc _ ≤ 64 * H * (1 * (θ / (512 * H) / (2 * θ))) := by gcongr; linarith
              _ = 1 / 16 := by field_simp; norm_num
          have a3 : 64 * H / A = 1 / 16 := by rw [hAd]; field_simp; norm_num
          have a4 : 8 * H * ε ^ 2 ≤ 1 / 16 := by
            calc 8 * H * ε ^ 2 = 8 * H * (ε * ε) := by ring
              _ ≤ 8 * H * (θ / (512 * H) * 1) := by gcongr; linarith
              _ = θ / 64 := by field_simp; norm_num
              _ ≤ _ := by linarith
          linarith
      _ = 1 / 4 := by norm_num
  have q : 1 / 4 * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ 4 / (l * (n + 1)) * ∑ z ∈ Λ, ‖F z‖ ^ 2 :=
    le_trans (by gcongr; linarith) core
  calc _ = l * (n + 1) / 4 * (1 / 4 * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure) := by ring
    _ ≤ l * (n + 1) / 4 * (4 / (l * (n + 1)) * ∑ z ∈ Λ, ‖F z‖ ^ 2) := by gcongr
    _ = _ := by field_simp

end SamplingPolynomials
