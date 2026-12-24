/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Defs
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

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

/-- `1 + |z|²` is positive. -/
private lemma one_add_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

/-- `√(1 + |z|²)` is positive. -/
private lemma sqrt_pos' (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (one_add_pos z)

/-- `√(1 + |z|²)`, as a complex number, is not zero. -/
private lemma sqrt_ne (z : ℂ) : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (sqrt_pos' z).ne'

/-- `√(1 + |z|²)² = 1 + z z̄`. -/
private lemma sqrt_mul_self' (z : ℂ) :
    ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) * (√(1 + ‖z‖ ^ 2) : ℝ) = 1 + z * conj z := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_add_pos z).le, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- `coh` is hermitian. -/
theorem conj_coh (z w : ℂ) : conj (coh z w) = coh w z := by
  simp only [coh, map_div₀, map_add, map_one, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  rw [mul_comm (conj z), mul_comm (√(1 + ‖z‖ ^ 2))]

/-- `coh z z = 1`. -/
theorem coh_self (z : ℂ) : coh z z = 1 := by
  rw [coh, Complex.ofReal_mul, sqrt_mul_self']
  refine div_self fun h ↦ ?_
  rw [← sqrt_mul_self', mul_self_eq_zero] at h
  exact sqrt_ne z h

/-- `|coh z w|² = 1 - d(z, w)²`. -/
theorem norm_coh_sq (z w : ℂ) : ‖coh z w‖ ^ 2 = 1 - chord z w ^ 2 := by
  have h : ‖1 + z * conj w‖ ^ 2 + ‖z - w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h0 : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by positivity
  rw [coh, chord, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    div_pow, mul_pow, Real.sq_sqrt (one_add_pos z).le, Real.sq_sqrt (one_add_pos w).le,
    eq_sub_iff_add_eq,
    ← add_div, h, div_self h0.ne']

/-- `|coh z w| ≤ 1`. -/
theorem norm_coh_le_one (z w : ℂ) : ‖coh z w‖ ≤ 1 := by
  have := norm_coh_sq z w
  nlinarith [norm_nonneg (coh z w), sq_nonneg (chord z w)]

/-- `coh` is continuous. -/
theorem continuous_coh : Continuous fun p : ℂ × ℂ ↦ coh p.1 p.2 := by
  unfold coh
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  exact Complex.ofReal_ne_zero.2 (mul_pos (sqrt_pos' _) (sqrt_pos' _)).ne'

/-- The chordal distance is nonnegative. -/
theorem chord_nonneg (z w : ℂ) : 0 ≤ chord z w := by
  unfold chord
  positivity

/-- The chordal distance is symmetric. -/
theorem chord_comm (z w : ℂ) : chord z w = chord w z := by
  rw [chord, chord, norm_sub_rev, mul_comm]

/-- The square of the chordal distance. -/
theorem chord_sq_eq (z w : ℂ) :
    chord z w ^ 2 = ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [chord, div_pow, mul_pow, Real.sq_sqrt (one_add_pos z).le, Real.sq_sqrt (one_add_pos w).le]

/-- The chordal distance is at most the euclidean one. -/
theorem chord_le_norm (z w : ℂ) : chord z w ≤ ‖z - w‖ := by
  have h : ∀ z : ℂ, 1 ≤ √(1 + ‖z‖ ^ 2) := fun z ↦
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (h z) (h w))

/-- The chordal distance is at most one. -/
theorem chord_le_one (z w : ℂ) : chord z w ≤ 1 := by
  have := norm_coh_sq z w
  nlinarith [chord_nonneg z w, sq_nonneg ‖coh z w‖]

/-- The chordal distance separates points. -/
theorem chord_eq_zero_iff {z w : ℂ} : chord z w = 0 ↔ z = w := by
  rw [chord, div_eq_zero_iff, or_iff_left (mul_pos (sqrt_pos' _) (sqrt_pos' _)).ne', norm_eq_zero,
    sub_eq_zero]

/-- The chordal distance is continuous. -/
theorem continuous_chord : Continuous fun p : ℂ × ℂ ↦ chord p.1 p.2 := by
  unfold chord
  exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦
    (mul_pos (sqrt_pos' _) (sqrt_pos' _)).ne'

/-- The discs of the chordal distance are measurable. -/
theorem measurableSet_chordDisc (z : ℂ) (ρ : ℝ) : MeasurableSet (chordDisc z ρ) :=
  measurableSet_lt (continuous_chord.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

/-- The defect of multiplicativity of `coh`. -/
theorem norm_coh_sub_mul (z u w : ℂ) :
    ‖coh z w - coh z u * coh u w‖ = chord z u * chord u w := by
  have h : coh z w - coh z u * coh u w = (z - u) * conj (w - u) /
      ((√(1 + ‖z‖ ^ 2) * √(1 + ‖u‖ ^ 2)) * (√(1 + ‖u‖ ^ 2) * √(1 + ‖w‖ ^ 2)) : ℝ) := by
    have h1 := sqrt_ne z
    have h2 := sqrt_ne u
    have h3 := sqrt_ne w
    have h4 := sqrt_mul_self' u
    simp only [coh, Complex.ofReal_mul, map_sub]
    field_simp
    rw [sq, h4]
    ring
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
    Complex.norm_conj, norm_sub_rev w u, chord, chord, div_mul_div_comm]

/-- The triangle inequality for the chordal distance. -/
theorem chord_triangle (z u w : ℂ) : chord z w ≤ chord z u + chord u w := by
  have hd : ∀ a b : ℂ, chord a b = ‖(a - b) /
      (√(1 + ‖a‖ ^ 2) * √(1 + ‖b‖ ^ 2) : ℝ)‖ := fun a b ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), chord]
  have h : (z - w) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) : ℝ) =
      (z - u) / (√(1 + ‖z‖ ^ 2) * √(1 + ‖u‖ ^ 2) : ℝ) * coh w u -
        (w - u) / (√(1 + ‖w‖ ^ 2) * √(1 + ‖u‖ ^ 2) : ℝ) * coh z u := by
    have h1 := sqrt_ne z
    have h2 := sqrt_ne u
    have h3 := sqrt_ne w
    have h4 := sqrt_mul_self' u
    simp only [coh, Complex.ofReal_mul]
    field_simp
    rw [sq, h4]
    ring
  rw [hd z w, h, chord_comm u w]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← hd, ← hd]
  exact add_le_add (mul_le_of_le_one_right (chord_nonneg _ _) (norm_coh_le_one _ _))
    (mul_le_of_le_one_right (chord_nonneg _ _) (norm_coh_le_one _ _))

/-- The product of `coh` around a triangle is close to one. -/
theorem norm_one_sub_triangle_le (x y w : ℂ) :
    ‖1 - coh x y * coh y w * coh w x‖ ≤ 2 * (chord x y ^ 2 + chord x w ^ 2) := by
  have h1 : coh x w * coh w x = 1 - (chord x w : ℂ) ^ 2 := by
    rw [← conj_coh x w, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_coh_sq]
    push_cast
    rfl
  have h2 : 1 - coh x y * coh y w * coh w x =
      (chord x w : ℂ) ^ 2 + (coh x w - coh x y * coh y w) * coh w x := by
    linear_combination -h1
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_coh_sub_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 := chord_triangle y x w
  rw [chord_comm y x] at h3
  have h4 : chord x y * chord y w * ‖coh w x‖ ≤ chord x y * (chord x y + chord x w) :=
    (mul_le_of_le_one_right (mul_nonneg (chord_nonneg _ _) (chord_nonneg _ _))
      (norm_coh_le_one _ _)).trans (mul_le_mul_of_nonneg_left h3 (chord_nonneg _ _))
  nlinarith [sq_nonneg (chord x y - chord x w), sq_nonneg (chord x y), sq_nonneg (chord x w)]

/-! ## Rotations of the sphere (p. 376) -/

/-- The transformation `T(z) = (a z + b) / (-b̄ z + ā)`, p. 376. -/
@[expose] noncomputable def mobius (a b z : ℂ) : ℂ := (a * z + b) / (-conj b * z + conj a)

/-- The factor by which `T` changes `1 + |z|²`. -/
theorem one_add_norm_mobius_sq {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z : ℂ}
    (hz : -conj b * z + conj a ≠ 0) :
    1 + ‖mobius a b z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖-conj b * z + conj a‖ ^ 2 := by
  have h0 : ‖-conj b * z + conj a‖ ^ 2 ≠ 0 := by simpa using hz
  rw [mobius, norm_div, div_pow, eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]
  have : ‖-conj b * z + conj a‖ ^ 2 + ‖a * z + b‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im]
    ring
  rw [one_mul, this, h, one_mul]

/-- The relation `‖a‖² + ‖b‖² = 1` written with conjugates. -/
private lemma mul_conj_add {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    a * conj a + b * conj b = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact_mod_cast h

/-- The difference of two values of `T`. -/
theorem mobius_sub_mobius {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    mobius a b z - mobius a b w =
      (z - w) / ((-conj b * z + conj a) * (-conj b * w + conj a)) := by
  rw [mobius, mobius, div_sub_div _ _ hz hw]
  congr 1
  linear_combination (z - w) * mul_conj_add h

/-- The transformations `T` are isometries of the chordal distance. -/
theorem chord_mobius {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    chord (mobius a b z) (mobius a b w) = chord z w := by
  have h1 : 0 < ‖-conj b * z + conj a‖ := norm_pos_iff.2 hz
  have h2 : 0 < ‖-conj b * w + conj a‖ := norm_pos_iff.2 hw
  have := sqrt_pos' z
  have := sqrt_pos' w
  rw [chord, chord, one_add_norm_mobius_sq h hz, one_add_norm_mobius_sq h hw,
    mobius_sub_mobius h hz hw, Real.sqrt_div (one_add_pos z).le, Real.sqrt_div (one_add_pos w).le,
    Real.sqrt_sq h1.le, Real.sqrt_sq h2.le, norm_div, norm_mul]
  generalize ‖-conj b * z + conj a‖ = p at h1 ⊢
  generalize ‖-conj b * w + conj a‖ = q at h2 ⊢
  field_simp

/-- The transformations `T` act transitively. -/
theorem exists_mobius_eq_zero (w : ℂ) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ -conj b * w + conj a ≠ 0 ∧ mobius a b w = 0 := by
  have h1 := sqrt_ne w
  have h2 := sqrt_mul_self' w
  have h3 := sqrt_pos' w
  refine ⟨((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)⁻¹, -w / (√(1 + ‖w‖ ^ 2) : ℝ), ?_, ?_, ?_⟩
  · rw [norm_inv, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg h3.le, inv_pow,
      div_pow, Real.sq_sqrt (one_add_pos w).le, inv_eq_one_div, ← add_div,
      div_self (one_add_pos w).ne']
  · have : -conj (-w / ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)) * w + conj ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)⁻¹ =
        (√(1 + ‖w‖ ^ 2) : ℝ) := by
      simp only [map_div₀, map_neg, map_inv₀, Complex.conj_ofReal]
      field_simp
      rw [sq, h2]
      ring
    rwa [this]
  · rw [mobius, div_eq_zero_iff]
    left
    field_simp
    ring

/-- The density of `dS` is measurable. -/
private lemma measurable_density :
    Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by fun_prop

/-- A nontrivial equation `p z + q = 0` has a null set of solutions. -/
private lemma volume_zero_line {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    volume {z : ℂ | p * z + q = 0} = 0 := by
  refine Set.Subsingleton.measure_zero (fun z hz w hw ↦ ?_) _
  simp only [mem_ofPred_eq] at hz hw
  have h1 : p * (z - w) = 0 := by linear_combination hz - hw
  rcases mul_eq_zero.1 h1 with hp | hp
  · rw [hp, zero_mul, zero_add] at hz
    exact absurd hz (h.resolve_left (not_not.2 hp))
  · exact sub_eq_zero.1 hp

/-- The coefficients of a rotation do not both vanish. -/
private lemma ne_or_ne {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : b ≠ 0 ∨ a ≠ 0 := by
  by_contra! h0
  simp [h0.1, h0.2] at h

/-- `T` is measurable. -/
theorem measurable_mobius (a b : ℂ) : Measurable (mobius a b) := by
  unfold mobius
  fun_prop

/-- The transformations `T` preserve the measure `dS`. -/
theorem measurePreserving_mobius {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    MeasurePreserving (mobius a b) sphereMeasure sphereMeasure := by
  have hab := mul_conj_add h
  refine ⟨measurable_mobius a b, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg (measurable_mobius a b), sphereMeasure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_density
      (g := fun z ↦ g (mobius a b z)) (hg.comp (measurable_mobius a b)),
    lintegral_withDensity_eq_lintegral_mul _ measurable_density hg]
  set U : Set ℂ := {z | -conj b * z + conj a ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hd : ∀ z ∈ U, HasDerivAt (mobius a b) (1 / (-conj b * z + conj a) ^ 2) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun z ↦ a * z + b) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).add_const b
    have h2 : HasDerivAt (fun z ↦ -conj b * z + conj a) (-conj b) z := by
      simpa using ((hasDerivAt_id z).const_mul (-conj b)).add_const (conj a)
    have h3 : a * (-conj b * z + conj a) - (a * z + b) * -conj b = 1 := by
      linear_combination hab
    have h4 := h1.div h2 hz
    rwa [h3] at h4
  have hinj : InjOn (mobius a b) U := fun z hz w hw hzw ↦ by
    have h1 := mobius_sub_mobius h hz hw
    rw [hzw, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (mul_ne_zero hz hw)] at h1
    exact sub_eq_zero.1 h1
  have hUc : volume Uᶜ = 0 := by
    have : Uᶜ = {z | -conj b * z + conj a = 0} := by ext z; simp [hU]
    rw [this]
    exact volume_zero_line (by simpa using ne_or_ne h)
  have hTU : volume (mobius a b '' U)ᶜ = 0 := by
    refine measure_mono_null (t := {w | conj b * w + a = 0}) (fun w hw ↦ ?_)
      (volume_zero_line (by simpa using ne_or_ne h))
    by_contra h0
    refine hw ⟨(conj a * w - b) / (conj b * w + a), ?_, ?_⟩
    · have : -conj b * ((conj a * w - b) / (conj b * w + a)) + conj a = 1 / (conj b * w + a) := by
        rw [eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
        linear_combination hab
      rw [hU, mem_ofPred_eq, this]
      exact one_div_ne_zero h0
    · have : -conj b * ((conj a * w - b) / (conj b * w + a)) + conj a = 1 / (conj b * w + a) := by
        rw [eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
        linear_combination hab
      rw [mobius, this, div_div_eq_mul_div, div_one, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
      linear_combination w * hab
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUo.measurableSet
    (fun z hz ↦ ((hd z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖w‖ ^ 2) ^ 2)) * g w)
  rw [setLIntegral_congr (ae_eq_univ.2 hTU), setLIntegral_univ] at key
  refine Eq.trans ?_ key.symm
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.2 hUc)]
  refine setLIntegral_congr_fun hUo.measurableSet fun z hz ↦ ?_
  have hz' : 0 < ‖-conj b * z + conj a‖ := norm_pos_iff.2 hz
  simp only [Pi.mul_apply]
  rw [(hd z hz).differentiableAt.det_complexToReal_fderiv, (hd z hz).deriv, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), one_add_norm_mobius_sq h hz, abs_of_nonneg (sq_nonneg _),
    norm_div, norm_one, norm_pow]
  congr 2
  generalize ‖-conj b * z + conj a‖ = p at hz' ⊢
  have := one_add_pos z
  field_simp

/-- Almost every point is not the pole of `T`. -/
theorem ae_ne_pole {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∀ᵐ z ∂sphereMeasure, -conj b * z + conj a ≠ 0 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le (ae_iff.2 ?_)
  simpa using volume_zero_line (p := -conj b) (q := conj a) (by simpa using ne_or_ne h)

/-- The invariance formula of p. 376: `∫ φ(d(z, w)) dS(z) = ∫ φ(d(z, 0)) dS(z)`. -/
theorem lintegral_comp_chord {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chord z w) ∂sphereMeasure = ∫⁻ z, φ (chord z 0) ∂sphereMeasure := by
  obtain ⟨a, b, h, hw, h0⟩ := exists_mobius_eq_zero w
  have hc : Measurable fun z : ℂ ↦ chord z 0 :=
    (continuous_chord.comp (continuous_id.prodMk continuous_const)).measurable
  rw [← (measurePreserving_mobius h).lintegral_comp (f := fun z ↦ φ (chord z 0)) (hφ.comp hc)]
  refine lintegral_congr_ae ((ae_ne_pole h).mono fun z hz ↦ ?_)
  dsimp only
  rw [← chord_mobius h hz hw, h0]

/-! ## Integrals -/

/-- `d(z, w)²` is uniformly distributed on `[0, 1]`. -/
theorem lintegral_comp_chord_sq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chord z w ^ 2) ∂sphereMeasure = ∫⁻ t in Ioo (0 : ℝ) 1, φ t := by
  rw [lintegral_comp_chord (φ := fun t ↦ φ (t ^ 2)) (by fun_prop) w, sphereMeasure]
  simp only [chord_sq_eq, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, mul_one]
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_density (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [TauCeti.lintegral_fun_norm_addHaar
    (f := fun r ↦ ENNReal.ofReal (1 / (Real.pi * (1 + r ^ 2) ^ 2)) * φ (r ^ 2 / (1 + r ^ 2)))
    (by fun_prop)]
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2))
      (2 * r / (1 + r ^ 2) ^ 2) (Ioi 0) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h2 := h1.div (h1.const_add 1) (by positivity : (1 : ℝ) + r ^ 2 ≠ 0)
    convert h2.hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) (Ioi 0) := fun r hr s hs hrs ↦ by
    simp only [mem_Ioi] at hr hs
    dsimp only at hrs
    rw [div_eq_div_iff (by positivity) (by positivity)] at hrs
    exact (pow_left_inj₀ hr.le hs.le two_ne_zero).1 (by linarith)
  have himg : (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) '' Ioi 0 = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    · rintro ⟨h0, h1⟩
      have h2 : 0 < 1 - t := by linarith
      refine ⟨√(t / (1 - t)), Real.sqrt_pos.2 (div_pos h0 h2), ?_⟩
      rw [Real.sq_sqrt (div_pos h0 h2).le]
      field_simp
      ring
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj φ
  rw [himg] at key
  rw [key, Complex.volume_ball, Complex.finrank_real_complex, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : (0 : ℝ) < r := hr
  have := Real.pi_pos
  have hc : ((2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal 1 ^ 2 * (NNReal.pi : ℝ≥0∞)) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    simp
  rw [hc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
  congr 2
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp

/-- `dS` is a probability measure. -/
instance isProbabilityMeasure_sphereMeasure : IsProbabilityMeasure sphereMeasure := by
  refine ⟨?_⟩
  have h := lintegral_comp_chord_sq (φ := fun _ ↦ 1) measurable_const 0
  simpa using h

/-- `S(D(z, ρ)) = ρ²`. -/
theorem sphereMeasure_chordDisc (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    sphereMeasure (chordDisc z ρ) = ENNReal.ofReal (ρ ^ 2) := by
  have h := lintegral_comp_chord_sq (φ := (Iio (ρ ^ 2)).indicator 1)
    (measurable_one.indicator measurableSet_Iio) z
  have h2 : ∀ w, (Iio (ρ ^ 2)).indicator (1 : ℝ → ℝ≥0∞) (chord w z ^ 2) =
      (chordDisc z ρ).indicator 1 w := fun w ↦ by
    have : chord w z ^ 2 ∈ Iio (ρ ^ 2) ↔ w ∈ chordDisc z ρ :=
      pow_lt_pow_iff_left₀ (chord_nonneg _ _) h0 two_ne_zero
    by_cases hw : w ∈ chordDisc z ρ
    · rw [indicator_of_mem hw, indicator_of_mem (this.2 hw)]; rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt this.1 hw)]
  simp only [h2] at h
  rw [lintegral_indicator_one (measurableSet_chordDisc z ρ)] at h
  have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [h, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have : Iio (ρ ^ 2) ∩ Ioo 0 1 = Ioo 0 (ρ ^ 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_le h3⟩⟩
  rw [this, Real.volume_Ioo, sub_zero]

/-- The Bochner form of `lintegral_comp_chord_sq`, for a continuous `φ ≥ 0`. -/
theorem integral_comp_chord_sq {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t ∈ Icc 0 1, 0 ≤ φ t)
    (w : ℂ) : ∫ z, φ (chord z w ^ 2) ∂sphereMeasure = ∫ t in (0 : ℝ)..1, φ t := by
  have hc : Continuous fun z : ℂ ↦ chord z w :=
    continuous_chord.comp (continuous_id.prodMk continuous_const)
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ h0 _ ⟨sq_nonneg _, pow_le_one₀ (chord_nonneg _ _) (chord_le_one _ _)⟩)
      (by fun_prop),
    lintegral_comp_chord_sq (φ := fun t ↦ ENNReal.ofReal (φ t)) (by fun_prop) w,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h0 t (Ioo_subset_Icc_self ht)

/-- `∫₀¹ (1 - t)^a dt = 1 / (a + 1)`. -/
private lemma integral_one_sub_pow (a : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ a = 1 / ((a : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ a) 1]
  simp

/-- `∫ |coh z w|^(2a) dS(z) = 1 / (a + 1)`. -/
theorem integral_norm_coh_pow (a : ℕ) (w : ℂ) :
    ∫ z, ‖coh z w‖ ^ (2 * a) ∂sphereMeasure = 1 / (a + 1) := by
  simp only [pow_mul, norm_coh_sq]
  rw [integral_comp_chord_sq (φ := fun t ↦ (1 - t) ^ a) (by fun_prop)
    (fun t ht ↦ pow_nonneg (by linarith [ht.2]) _), integral_one_sub_pow]

/-- `∫ |coh z w|^(2a) d(z, w)² dS(z) = 1 / ((a + 1) (a + 2))`; this is (2.3). -/
theorem integral_norm_coh_pow_mul_chord_sq (a : ℕ) (w : ℂ) :
    ∫ z, ‖coh z w‖ ^ (2 * a) * chord z w ^ 2 ∂sphereMeasure = 1 / ((a + 1) * (a + 2)) := by
  simp only [pow_mul, norm_coh_sq]
  rw [integral_comp_chord_sq (φ := fun t ↦ (1 - t) ^ a * t) (by fun_prop)
    (fun t ht ↦ mul_nonneg (pow_nonneg (by linarith [ht.2]) _) ht.1)]
  have h : ∀ t : ℝ, (1 - t) ^ a * t = (1 - t) ^ a - (1 - t) ^ (a + 1) := fun t ↦ by ring
  simp only [h]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_one_sub_pow,
    integral_one_sub_pow]
  push_cast
  field_simp
  ring

/-- The radius-`ρ` disc has `(n + 1) S(D) = (n + 1) ρ²`. -/
theorem natCast_add_one_mul_sphereMeasure_chordDisc (n : ℕ) (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : ((n : ℝ≥0∞) + 1) * sphereMeasure (chordDisc z ρ) =
      ENNReal.ofReal ((n + 1) * ρ ^ 2) := by
  rw [sphereMeasure_chordDisc z h0 h1, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- The points of `Λ` in a disc, as a filtered finite set. -/
theorem coe_filter_chord_sq_lt (Λ : Finset ℂ) (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Λ.filter fun w ↦ chord z w ^ 2 < ρ ^ 2 : Finset ℂ) : Set ℂ) =
      (Λ : Set ℂ) ∩ chordDisc z ρ := by
  ext w
  simp only [mem_inter_iff, Finset.mem_coe, Finset.coe_filter, chordDisc, mem_ofPred_eq,
    chord_comm w z, pow_lt_pow_iff_left₀ (chord_nonneg _ _) hρ two_ne_zero]

/-- A bound for an integral on the sphere, as a bound for an integral in the plane. -/
theorem lintegral_div_le_of_integral_sphere_le {G : ℂ → ℝ} (hG0 : ∀ z, 0 ≤ G z)
    (hG : Integrable G sphereMeasure) {B : ℝ} (hB : ∫ z, G z ∂sphereMeasure ≤ B) :
    ∫⁻ z, ENNReal.ofReal (G z / (1 + ‖z‖ ^ 2) ^ 2) ≤ ENNReal.ofReal (Real.pi * B) := by
  have h1 : ∫⁻ z, ENNReal.ofReal (G z) ∂sphereMeasure ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hG0)]
    exact ENNReal.ofReal_le_ofReal hB
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  rw [sphereMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  rw [ENNReal.ofReal_mul Real.pi_pos.le]
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ le_of_eq ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  field_simp

end SamplingPolynomials
