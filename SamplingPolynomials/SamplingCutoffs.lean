/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Weight

/-!
# Cut-offs for the sufficiency of the density condition for sampling

The a priori estimate of `SufficiencySampling` holds for compactly supported functions that vanish
near the points. This file builds the two cut-offs that are needed for it, the logarithmic one at
infinity (`cutInf`) and the one near the points (`cutPts`), and shows that the errors that their
gradients produce tend to zero. See `blueprint/J_sufficiency.md`.

## Implementation notes

* The cut-off near the points only uses that `H = p - f` is `C¹` and vanishes on `Λ`; the
  holomorphy of the interpolant near the points is not needed for sampling.
* The integral of the gradient of the logarithmic cut-off is computed with the distribution of
  `d(z, 0)²` for `dS` (`lintegral_comp_chord_sq`), not in polar coordinates.
-/

public section

open MeasureTheory Set Filter AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-- The derivative of the cut-off composed with a function. -/
private lemma norm_fderiv_cutoff_comp_le {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    {M : ℝ} (hM : ∀ t, ‖deriv cutoff t‖ ≤ M) :
    ‖fderiv ℝ (fun x ↦ cutoff (g x)) z‖ ≤ M * ‖fderiv ℝ g z‖ := by
  have hd := (contDiff_cutoff.differentiable (by simp) (g z)).hasDerivAt
  have h : HasFDerivAt (fun x ↦ cutoff (g x)) (deriv cutoff (g z) • fderiv ℝ g z) z :=
    hd.comp_hasFDerivAt z hg.hasFDerivAt
  rw [h.fderiv, norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-! ## The cut-off at infinity -/

/-- The logarithmic cut-off at infinity. -/
@[expose] noncomputable def cutInf (L : ℝ) (z : ℂ) : ℝ := cutoff (Real.log (1 + ‖z‖ ^ 2) / L)

/-- The function `log (1 + |z|²)` is smooth. -/
theorem contDiff_log_one_add : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ by positivity

/-- The cut-off at infinity is smooth. -/
theorem contDiff_cutInf (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutInf L) :=
  contDiff_cutoff.comp (contDiff_log_one_add.div_const L)

/-- A bound of `log (1 + |z|²)` bounds `|z|`. -/
private lemma norm_le_of_log_le {z : ℂ} {L : ℝ} (h : Real.log (1 + ‖z‖ ^ 2) ≤ L) :
    ‖z‖ ≤ Real.exp L := by
  have h1 := (Real.log_le_iff_le_exp (by positivity)).1 h
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]

/-- The cut-off at infinity has compact support. -/
private lemma hasCompactSupport_cutInf {L : ℝ} (hL : 0 < L) : HasCompactSupport (cutInf L) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (Real.exp L)) fun z hz ↦ ?_
  refine cutoff_of_ge ((one_le_div hL).2 (le_of_not_ge fun h ↦ hz ?_))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_log_le h

/-- The gradient of `log (1 + |z|²)`. -/
private lemma norm_fderiv_log_one_add_le (z : ℂ) :
    ‖fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2)) z‖ ≤ 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
  have h0 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log h0.ne'
  rw [h.fderiv, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ h0.le
  refine (norm_nsmul_le).trans ?_
  rw [innerSL_apply_norm]
  norm_num

/-- The gradient of the cut-off at infinity. -/
private lemma norm_fderiv_cutInf_sq_le {M : ℝ} (hM : ∀ t, ‖deriv cutoff t‖ ≤ M) {L : ℝ}
    (hL : 0 < L) (z : ℂ) : ‖fderiv ℝ (cutInf L) z‖ ^ 2 ≤
      {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L}.indicator
        (fun x ↦ 4 * M ^ 2 / L ^ 2 * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2)) z := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg : DifferentiableAt ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z :=
    ((contDiff_log_one_add.div_const L).differentiable (by simp)) z
  by_cases hz : Real.log (1 + ‖z‖ ^ 2) ≤ L
  · rw [indicator_of_mem (show z ∈ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz)]
    have h1 : ‖fderiv ℝ (cutInf L) z‖ ≤ M * (L⁻¹ * (2 * ‖z‖ / (1 + ‖z‖ ^ 2))) := by
      refine (norm_fderiv_cutoff_comp_le hg hM).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      have h2 : fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z =
          L⁻¹ • fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2)) z := by
        simp only [div_eq_inv_mul]
        exact fderiv_const_mul (contDiff_log_one_add.differentiable (by simp) z) _
      rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hL.le]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_log_one_add_le z) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    field_simp
    ring
  · have h0 : deriv cutoff (Real.log (1 + ‖z‖ ^ 2) / L) = 0 :=
      deriv_cutoff_of_notMem fun h ↦ hz (by simpa using (div_le_iff₀ hL).1 h.2)
    have hd := (contDiff_cutoff.differentiable (by simp)
      (Real.log (1 + ‖z‖ ^ 2) / L)).hasDerivAt
    have h1 : HasFDerivAt (cutInf L) (deriv cutoff (Real.log (1 + ‖z‖ ^ 2) / L) •
        fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z) z :=
      hd.comp_hasFDerivAt z hg.hasFDerivAt
    rw [h1.fderiv, h0, zero_smul, norm_zero, indicator_of_notMem
      (show z ∉ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz)]
    simp

/-- `∫ dt / (1 - t) ≤ L` on `(0, 1 - e^(-L)]`. -/
private lemma lintegral_Ioo_inv_one_sub_le {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ t in Ioc (0 : ℝ) (1 - Real.exp (-L)), ENNReal.ofReal (1 - t)⁻¹ ≤ ENNReal.ofReal L := by
  set b : ℝ := 1 - Real.exp (-L) with hb
  have hb0 : 0 ≤ b := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hb1 : b < 1 := sub_lt_self _ (Real.exp_pos _)
  have hc : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Icc 0 b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦
      (sub_pos.2 (ht.2.trans_lt hb1)).ne'
  have hi : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ioc 0 b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h0 : ∀ᵐ t ∂volume.restrict (Ioc 0 b), (0 : ℝ) ≤ (1 - t)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (sub_nonneg.2 (ht.2.trans hb1.le))
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← intervalIntegral.integral_of_le hb0,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) 1, sub_zero,
    integral_inv_of_pos (by linarith) one_pos, one_div, Real.log_inv, hb, sub_sub_cancel,
    Real.log_exp, neg_neg]

/-- The Dirichlet integral of the logarithm over a large disc. -/
private lemma lintegral_norm_sq_div_le {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ z in {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L},
      ENNReal.ofReal (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) ≤ ENNReal.ofReal (Real.pi * L) := by
  set b : ℝ := 1 - Real.exp (-L) with hb
  set φ : ℝ → ℝ≥0∞ := (Iic b).indicator fun t ↦ ENNReal.ofReal (t / (1 - t)) with hφ
  have hφm : Measurable φ := (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iic
  have hm : MeasurableSet {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} :=
    measurableSet_le contDiff_log_one_add.continuous.measurable measurable_const
  have hpt : ∀ z : ℂ, {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L}.indicator
      (fun z ↦ ENNReal.ofReal (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2)) z = ENNReal.ofReal Real.pi *
        (ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) * φ (chord z 0 ^ 2)) := fun z ↦ by
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : chord z 0 ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      rw [chord, div_pow, mul_pow, Real.sq_sqrt h1.le]
      simp
    have h3 : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = (1 + ‖z‖ ^ 2)⁻¹ := by
      field_simp
      ring
    have h4 : chord z 0 ^ 2 ∈ Iic b ↔ Real.log (1 + ‖z‖ ^ 2) ≤ L := by
      rw [mem_Iic, h2, hb, le_sub_comm, h3, Real.log_le_iff_le_exp h1, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos L) h1]
    by_cases hz : Real.log (1 + ‖z‖ ^ 2) ≤ L
    · rw [indicator_of_mem (show z ∈ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz), hφ,
        indicator_of_mem (h4.2 hz), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul Real.pi_pos.le, h2, h3, div_inv_eq_mul,
        div_mul_cancel₀ _ h1.ne']
      congr 1
      field_simp
    · rw [indicator_of_notMem (show z ∉ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz), hφ,
        indicator_of_notMem (mt h4.1 hz), mul_zero, mul_zero]
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  have hc : Measurable fun z : ℂ ↦ φ (chord z 0 ^ 2) :=
    hφm.comp ((continuous_chord.comp
      (continuous_id.prodMk continuous_const)).measurable.pow_const 2)
  have hS : ∫⁻ z, ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) * φ (chord z 0 ^ 2) =
      ∫⁻ t in Ioo (0 : ℝ) 1, φ t := by
    rw [← lintegral_comp_chord_sq hφm 0, sphereMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hd hc]
    rfl
  have hb1 : b < 1 := sub_lt_self _ (Real.exp_pos _)
  rw [← lintegral_indicator hm, lintegral_congr hpt, lintegral_const_mul _ (hd.fun_mul hc), hS,
    ENNReal.ofReal_mul Real.pi_pos.le]
  refine mul_le_mul_right ?_ _
  rw [hφ, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  refine le_trans ?_ (lintegral_Ioo_inv_one_sub_le hL)
  have hsub : Iic b ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 b := fun t ht ↦ ⟨ht.2.1, ht.1⟩
  refine (lintegral_mono_set hsub).trans
    (setLIntegral_mono (by fun_prop) fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (sub_nonneg.2 (ht.2.trans hb1.le)))
    (ht.2.trans hb1.le)

/-! ## The cut-off near the points -/

/-- The gradient of `d(·, w)²` near `w`. -/
private lemma norm_fderiv_chord_sq_le (w : ℂ) {z : ℂ} (hz : ‖z - w‖ ≤ 1) :
    ‖fderiv ℝ (fun x ↦ chord x w ^ 2) z‖ ≤ 3 * ‖z - w‖ := by
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hW : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  set A : ℂ → ℝ := fun x ↦ ‖x - w‖ ^ 2 with hA
  set B : ℂ → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) * (1 + ‖w‖ ^ 2)
  have hB1 : 1 ≤ B z := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))
  have hB0 : 0 < B z := one_pos.trans_le hB1
  have h : HasFDerivAt (fun x ↦ chord x w ^ 2)
      (A z • (-(B z ^ 2)⁻¹ • ((1 + ‖w‖ ^ 2) • (2 • innerSL ℝ z))) +
        (B z)⁻¹ • (2 • (innerSL ℝ (z - w)).comp (ContinuousLinearMap.id ℝ ℂ))) z :=
    hasFDerivAt_chord_sq z w
  rw [h.fderiv, ContinuousLinearMap.comp_id]
  have h2 : ∀ x : ℂ, ‖2 • innerSL ℝ x‖ ≤ 2 * ‖x‖ := fun x ↦
    norm_nsmul_le.trans_eq (by rw [innerSL_apply_norm]; norm_num)
  have h3 : (B z ^ 2)⁻¹ * ((1 + ‖w‖ ^ 2) * (2 * ‖z‖)) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one, pow_two (B z)]
    refine le_trans ?_ (le_mul_of_one_le_left hB0.le hB1)
    have : 2 * ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    change _ ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)
    rw [mul_comm (1 + ‖z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left this hW.le
  have h4 : ‖A z • (-(B z ^ 2)⁻¹ • ((1 + ‖w‖ ^ 2) • (2 • innerSL ℝ z)))‖ ≤ ‖z - w‖ := by
    have hA0 : 0 ≤ A z := sq_nonneg _
    rw [norm_smul, norm_smul, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hA0,
      Real.norm_of_nonneg (sq_nonneg (B z)), Real.norm_of_nonneg hW.le]
    have h5 : (B z ^ 2)⁻¹ * ((1 + ‖w‖ ^ 2) * ‖2 • innerSL ℝ z‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 z) hW.le)
        (by positivity)).trans h3
    refine (mul_le_of_le_one_right hA0 h5).trans ?_
    rw [hA]
    dsimp only
    nlinarith [norm_nonneg (z - w)]
  have h6 : ‖(B z)⁻¹ • (2 • innerSL ℝ (z - w))‖ ≤ 2 * ‖z - w‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hB0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hB1)).trans (h2 _)
  exact (norm_add_le _ _).trans ((add_le_add h4 h6).trans_eq (by ring))

/-- Points that are close in the chordal distance to a point of a finite set are close to it. -/
private lemma norm_sub_le_of_chord_le {z w : ℂ} {B ρ : ℝ} (hB : 1 + ‖w‖ ^ 2 ≤ B) (hρ : 0 ≤ ρ)
    (hρB : ρ * (2 * B) ≤ 1) (h : chord z w ≤ ρ) : ‖z - w‖ ≤ 2 * B * ρ := by
  set Nz := √(1 + ‖z‖ ^ 2) with hNz
  set Nw := √(1 + ‖w‖ ^ 2) with hNw
  have hw1 : 1 ≤ Nw := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hz1 : 1 ≤ Nz := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hwB : Nw ^ 2 ≤ B := by rwa [hNw, Real.sq_sqrt (by positivity)]
  have hwB' : Nw ≤ B := (le_self_pow₀ hw1 two_ne_zero).trans hwB
  have hzw : Nz ≤ Nw + ‖z - w‖ := by
    have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := norm_le_norm_add_norm_sub' z w
    have h2 : ‖w‖ ≤ Nw := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : Nw ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z - w)]
  have h4 : ‖z - w‖ ≤ ρ * (Nz * Nw) := by
    rw [chord, div_le_iff₀ (by positivity)] at h
    exact h
  have h5 : ‖z - w‖ ≤ ρ * ((Nw + ‖z - w‖) * Nw) := h4.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzw (by positivity)) hρ)
  have h6 : ρ * Nw * ‖z - w‖ ≤ ‖z - w‖ / 2 := by
    have : ρ * Nw ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hwB' hρ
      linarith
    nlinarith [norm_nonneg (z - w)]
  nlinarith [mul_le_mul_of_nonneg_left hwB hρ]

/-- The cut-off that vanishes near the points of `Λ`. -/
@[expose] noncomputable def cutPts (Λ : Finset ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  1 - ∑ w ∈ Λ, cutoff (chord z w ^ 2 / ρ ^ 2)

/-- The cut-off near the points is smooth. -/
private lemma contDiff_cutPts (Λ : Finset ℂ) (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutPts Λ ρ) :=
  contDiff_const.sub (ContDiff.sum fun w _ ↦
    contDiff_cutoff.comp ((contDiff_chord_sq w).div_const _))

/-- The radii are so small that the discs of the cut-off do not meet. -/
structure IsCutoffRadius (Λ : Finset ℂ) (δ B ρ : ℝ) : Prop where
  pos : 0 < ρ
  nonneg : 0 ≤ B
  sep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ chord z w
  bound : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B
  small : ρ * (2 * B) ≤ 1
  half : ρ < δ / 2

variable {Λ : Finset ℂ} {δ B ρ : ℝ}

/-- A point of the disc of radius `ρ` around `w ∈ Λ` is far from the other points. -/
theorem IsCutoffRadius.far (h : IsCutoffRadius Λ δ B ρ) {w w' z : ℂ} (hw : w ∈ Λ) (hw' : w' ∈ Λ)
    (hne : w' ≠ w) (hz : chord z w ^ 2 ≤ ρ ^ 2) : δ / 2 ≤ chord z w' := by
  have h1 := (sq_le_sq₀ (chord_nonneg _ _) h.pos.le).1 hz
  have h2 := chord_triangle w' z w
  rw [chord_comm w' z] at h2
  linarith [h.sep w' hw' w hw hne, h.half]

/-- The disc of radius `ρ` around one point does not meet the one around another. -/
private lemma IsCutoffRadius.lt_chord_sq (h : IsCutoffRadius Λ δ B ρ) {w w' z : ℂ} (hw : w ∈ Λ)
    (hw' : w' ∈ Λ) (hne : w' ≠ w) (hz : chord z w ^ 2 ≤ ρ ^ 2) : ρ ^ 2 < chord z w' ^ 2 := by
  have h1 := h.far hw hw' hne hz
  exact pow_lt_pow_left₀ (h.half.trans_le h1) h.pos.le two_ne_zero

/-- In the disc around `w` only the term of `w` is not zero. -/
private lemma IsCutoffRadius.sum_eq_single (h : IsCutoffRadius Λ δ B ρ) {w z : ℂ} (hw : w ∈ Λ)
    (hz : chord z w ^ 2 ≤ ρ ^ 2) :
    ∑ w' ∈ Λ, cutoff (chord z w' ^ 2 / ρ ^ 2) = cutoff (chord z w ^ 2 / ρ ^ 2) := by
  refine Finset.sum_eq_single_of_mem w hw fun w' hw' hne ↦ cutoff_of_ge ?_
  exact (one_le_div (pow_pos h.pos 2)).2 (h.lt_chord_sq hw hw' hne hz).le

/-- The cut-off near the points takes values in `[0, 1]`. -/
private lemma IsCutoffRadius.cutPts_mem (h : IsCutoffRadius Λ δ B ρ) (z : ℂ) :
    cutPts Λ ρ z ∈ Icc (0 : ℝ) 1 := by
  rw [cutPts]
  by_cases hz : ∃ w ∈ Λ, chord z w ^ 2 ≤ ρ ^ 2
  · obtain ⟨w, hw, hz⟩ := hz
    rw [h.sum_eq_single hw hz]
    have := cutoff_mem_Icc (chord z w ^ 2 / ρ ^ 2)
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  · push Not at hz
    rw [Finset.sum_eq_zero fun w hw ↦ cutoff_of_ge ((one_le_div (pow_pos h.pos 2)).2 (hz w hw).le)]
    simp

/-- The cut-off near the points vanishes near each of them. -/
private lemma IsCutoffRadius.cutPts_eventually (h : IsCutoffRadius Λ δ B ρ) {w : ℂ} (hw : w ∈ Λ) :
    ∀ᶠ z in 𝓝 w, cutPts Λ ρ z = 0 := by
  have h0 : chord w w ^ 2 < ρ ^ 2 / 4 := by
    have := h.pos
    rw [chord_eq_zero_iff.2 rfl, zero_pow two_ne_zero]
    positivity
  filter_upwards [(contDiff_chord_sq w).continuous.continuousAt.eventually_lt_const h0] with z hz
  have h1 : chord z w ^ 2 ≤ ρ ^ 2 := by linarith [pow_pos h.pos 2]
  rw [cutPts, h.sum_eq_single hw h1, cutoff_of_le, sub_self]
  rw [div_le_iff₀ (pow_pos h.pos 2)]
  linarith

/-- Where the gradient of the cut-off does not vanish, and how large it is. -/
private lemma IsCutoffRadius.fderiv_cutPts (h : IsCutoffRadius Λ δ B ρ) {M : ℝ}
    (hM : ∀ t, ‖deriv cutoff t‖ ≤ M) {z : ℂ} (hz : fderiv ℝ (cutPts Λ ρ) z ≠ 0) :
    ∃ w ∈ Λ, ρ ^ 2 / 4 ≤ chord z w ^ 2 ∧ chord z w ^ 2 ≤ ρ ^ 2 ∧ ‖z - w‖ ≤ 2 * B * ρ ∧
      ‖fderiv ℝ (cutPts Λ ρ) z‖ ≤ 6 * M * B / ρ := by
  have hρ := h.pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdiff : ∀ w : ℂ, DifferentiableAt ℝ (fun x ↦ chord x w ^ 2 / ρ ^ 2) z := fun w ↦
    (((contDiff_chord_sq w).div_const _).differentiable (by simp)) z
  set F : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ fderiv ℝ (fun x ↦ cutoff (chord x w ^ 2 / ρ ^ 2)) z with hF
  have hsum : fderiv ℝ (cutPts Λ ρ) z = -∑ w ∈ Λ, F w := by
    have h1 : fderiv ℝ (cutPts Λ ρ) z =
        -fderiv ℝ (fun x ↦ ∑ w ∈ Λ, cutoff (chord x w ^ 2 / ρ ^ 2)) z := fderiv_const_sub (1 : ℝ)
    rw [h1, fderiv_fun_sum (A := fun w x ↦ cutoff (chord x w ^ 2 / ρ ^ 2)) fun w _ ↦
      (contDiff_cutoff.differentiable (by simp) _).comp z (hdiff w)]
  have hF0 : ∀ w, F w ≠ 0 → chord z w ^ 2 / ρ ^ 2 ∈ Icc (1 / 4 : ℝ) 1 := fun w hw ↦ by
    by_contra hc
    have h1 : HasFDerivAt (fun x ↦ cutoff (chord x w ^ 2 / ρ ^ 2))
        (deriv cutoff (chord z w ^ 2 / ρ ^ 2) • fderiv ℝ (fun x ↦ chord x w ^ 2 / ρ ^ 2) z) z :=
      (contDiff_cutoff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (hdiff w).hasFDerivAt
    exact hw (by rw [hF]; dsimp only; rw [h1.fderiv, deriv_cutoff_of_notMem hc, zero_smul])
  have h0 : ∑ w ∈ Λ, F w ≠ 0 := fun h0 ↦ hz (by rw [hsum, h0, neg_zero])
  obtain ⟨w, hw, hFw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have h1 := (le_div_iff₀ (pow_pos hρ 2)).1 (hF0 w hFw).1
  have h2 := (div_le_one (pow_pos hρ 2)).1 (hF0 w hFw).2
  have h3 : ‖z - w‖ ≤ 2 * B * ρ := by
    refine norm_sub_le_of_chord_le (h.bound w hw) hρ.le h.small ?_
    exact (sq_le_sq₀ (chord_nonneg _ _) hρ.le).1 h2
  refine ⟨w, hw, by linarith, h2, h3, ?_⟩
  have hsingle : ∑ w' ∈ Λ, F w' = F w := by
    refine Finset.sum_eq_single_of_mem w hw fun w' hw' hne ↦ ?_
    by_contra hc
    have := (div_le_one (pow_pos hρ 2)).1 (hF0 w' hc).2
    exact (h.lt_chord_sq hw hw' hne h2).not_ge this
  rw [hsum, norm_neg, hsingle]
  have h4 : ‖z - w‖ ≤ 1 := h3.trans (by linarith [h.small])
  have h5 : fderiv ℝ (fun x ↦ chord x w ^ 2 / ρ ^ 2) z =
      (ρ ^ 2)⁻¹ • fderiv ℝ (fun x ↦ chord x w ^ 2) z := by
    simp only [div_eq_inv_mul]
    exact fderiv_const_mul ((contDiff_chord_sq w).differentiable (by simp) z) _
  refine (norm_fderiv_cutoff_comp_le (hdiff w) hM).trans ?_
  rw [h5, norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_fderiv_chord_sq_le w h4).trans (mul_le_mul_of_nonneg_left h3 zero_le_three))
    (by positivity)) hM0).trans_eq ?_
  field_simp
  ring

/-! ## The errors of the cut-offs -/

/-- The error of the cut-off at infinity tends to zero. -/
theorem tendsto_error_inf {W : ℂ → ℝ} {C R M : ℝ} (hC : 0 ≤ C)
    (hW : ∀ z, R ≤ ‖z‖ → W z ≤ C) (hM : ∀ t, ‖deriv cutoff t‖ ≤ M) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (W z * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2))
      atTop (𝓝 0) := by
  set K : ℝ := C * (4 * M ^ 2) with hK
  have : 0 ≤ K := mul_nonneg hC (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (K * Real.pi / (k + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K * Real.pi)
    simpa only [mul_one_div, mul_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (4 * Real.log (1 + R ^ 2))] with k hk
  set L : ℝ := (k : ℝ) + 1
  have hL0 : 0 < L := by positivity
  set S : Set ℂ := {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L}
  have hSm : MeasurableSet S :=
    measurableSet_le contDiff_log_one_add.continuous.measurable measurable_const
  have hpt : ∀ z, ENNReal.ofReal (W z * ‖fderiv ℝ (cutInf L) z‖ ^ 2) ≤
      S.indicator (fun z ↦ ENNReal.ofReal (K / L ^ 2) *
        ENNReal.ofReal (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2)) z := by
    intro z
    by_cases h0 : fderiv ℝ (cutInf L) z = 0
    · simp [h0]
    have hR : R ≤ ‖z‖ := by
      by_contra hR
      refine h0 ?_
      have h1 : Real.log (1 + ‖z‖ ^ 2) / L < 1 / 4 := by
        rw [div_lt_iff₀ hL0]
        have h2 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (1 + R ^ 2) :=
          Real.log_le_log (by positivity)
            (by nlinarith [norm_nonneg z, (not_le.1 hR)])
        linarith
      have h3 : cutInf L =ᶠ[𝓝 z] fun _ ↦ 1 :=
        (((contDiff_log_one_add.continuous.div_const L).continuousAt.eventually_lt_const
          h1)).mono fun x hx ↦ cutoff_of_le hx.le
      rw [h3.fderiv_eq]
      exact fderiv_const_apply 1
    have h1 := norm_fderiv_cutInf_sq_le hM hL0 z
    have hz : z ∈ S := by
      by_contra hz
      rw [indicator_of_notMem hz] at h1
      exact h0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h1 (sq_nonneg _))))
    rw [indicator_of_mem hz] at h1 ⊢
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul (hW z hR) h1 (sq_nonneg _) hC).trans_eq ?_
    rw [hK]
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator hSm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_norm_sq_div_le hL0.le) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The error of the cut-off near the points tends to zero. -/
theorem tendsto_error_pts {Λ : Finset ℂ} {W : ℂ → ℝ} {C s B δ M ρ₀ : ℝ} (hC : 0 ≤ C)
    (hs1 : s < 1) (hM : ∀ t, ‖deriv cutoff t‖ ≤ M)
    (hρ : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1)))
    (hW : ∀ k : ℕ, ∀ z, ∀ w ∈ Λ, (ρ₀ / (k + 1)) ^ 2 / 4 ≤ chord z w ^ 2 →
      chord z w ^ 2 ≤ (ρ₀ / (k + 1)) ^ 2 → ‖z - w‖ ≤ 2 * B * (ρ₀ / (k + 1)) →
      W z ≤ C * (ρ₀ / (k + 1)) ^ 2 * (ρ₀ / (k + 1)) ^ (-(2 * s))) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal
      (W z * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2)) atTop (𝓝 0) := by
  set K : ℝ := C * (6 * M * B) ^ 2 with hK
  set A : ℝ := K * (Λ.card * (Real.pi * (2 * B) ^ 2)) with hA
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (A * (ρ₀ / (k + 1)) ^ (2 - 2 * s)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun k : ℕ ↦ ρ₀ / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ₀
      simpa only [mul_one_div, mul_zero] using this
    have h1 : (0 : ℝ) < 2 - 2 * s := by linarith
    have h2 := (h0.rpow_const (p := 2 - 2 * s) (.inr h1.le)).const_mul A
    rwa [Real.zero_rpow h1.ne', mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun k ↦ ?_)
  set ρ : ℝ := ρ₀ / (k + 1) with hρk
  have h := hρ k
  have hρ0 : 0 < ρ := h.pos
  set S : Set ℂ := ⋃ w ∈ Λ, Metric.closedBall w (2 * B * ρ) with hS
  have hSm : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_closedBall
  have hpt : ∀ z, ENNReal.ofReal (W z * ‖fderiv ℝ (cutPts Λ ρ) z‖ ^ 2) ≤
      S.indicator (fun _ ↦ ENNReal.ofReal (K * ρ ^ (-(2 * s)))) z := by
    intro z
    by_cases h0 : fderiv ℝ (cutPts Λ ρ) z = 0
    · simp [h0]
    obtain ⟨w, hw, h1, h2, h3, h4⟩ := h.fderiv_cutPts hM h0
    have hz : z ∈ S := mem_biUnion hw (by rwa [Metric.mem_closedBall, dist_eq_norm])
    have hWz := hW k z w hw h1 h2 h3
    rw [← hρk] at hWz h4
    rw [indicator_of_mem hz]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul hWz (pow_le_pow_left₀ (norm_nonneg _) h4 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [hK, div_pow]
    have hρk' : ρ * (k + 1) = ρ₀ := by rw [hρk, div_mul_cancel₀ _ (by positivity)]
    clear hρk hWz
    clear_value ρ
    subst hρk'
    field_simp
  have hB : 0 ≤ 2 * B * ρ := mul_nonneg (mul_nonneg zero_le_two h.nonneg) hρ0.le
  have hvol : volume S ≤ ENNReal.ofReal (Λ.card * (Real.pi * (2 * B * ρ) ^ 2)) := by
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    simp only [Complex.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_pow hB, mul_comm (ENNReal.ofReal Real.pi),
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const hSm]
  refine (mul_le_mul_right hvol _).trans_eq ?_
  have hK0 : 0 ≤ K := mul_nonneg hC (sq_nonneg _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hK0 (Real.rpow_nonneg hρ0.le _))]
  congr 1
  rw [hA, show (2 : ℝ) - 2 * s = -(2 * s) + 2 by ring, Real.rpow_add hρ0, Real.rpow_two]
  ring


/-! ## The product of the cut-offs -/

/-- `H = p - f` vanishes linearly at the points of `Λ`. -/
theorem exists_norm_le_mul_norm_sub {Λ : Finset ℂ} {H : ℂ → ℂ} (hH : ContDiff ℝ 1 H)
    (h0 : ∀ w ∈ Λ, H w = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Λ, ∀ z, ‖z - w‖ ≤ 1 → ‖H z‖ ≤ L * ‖z - w‖ := by
  have hK : IsCompact (⋃ w ∈ Λ, Metric.closedBall w 1) :=
    Λ.finite_toSet.isCompact_biUnion fun w _ ↦ isCompact_closedBall w 1
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    (hH.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun w hw z hz ↦ ?_⟩
  have h := (convex_closedBall w (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hH.differentiable one_ne_zero) x)
    (fun x hx ↦ (hL x (mem_biUnion hw hx)).trans (le_max_left L 0))
    (Metric.mem_closedBall_self zero_le_one)
    (show z ∈ Metric.closedBall w 1 by rwa [Metric.mem_closedBall, dist_eq_norm])
  rwa [h0 w hw, sub_zero] at h

/-- The product of the cut-off at infinity and the cut-off near the points. -/
@[expose] noncomputable def cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  cutInf (k + 1) z * cutPts Λ (ρ₀ / (k + 1)) z

/-- The product of the cut-offs is of class `C²`. -/
theorem contDiff_cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) :
    ContDiff ℝ 2 (cutBoth Λ ρ₀ k) :=
  ((contDiff_cutInf _).mul (contDiff_cutPts _ _)).of_le (WithTop.coe_le_coe.2 le_top)

/-- The product of the cut-offs has compact support. -/
theorem hasCompactSupport_cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) :
    HasCompactSupport (cutBoth Λ ρ₀ k) :=
  (hasCompactSupport_cutInf (by positivity)).mul_right

variable {ρ₀ : ℝ}

/-- The product of the cut-offs vanishes near the points. -/
theorem cutBoth_eventually (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1))) (k : ℕ)
    {w : ℂ} (hw : w ∈ Λ) : ∀ᶠ z in 𝓝 w, cutBoth Λ ρ₀ k z = 0 :=
  ((hadm k).cutPts_eventually hw).mono fun z hz ↦ by simp only [cutBoth, hz, mul_zero]

/-- The product of the cut-offs is bounded by one. -/
theorem abs_cutBoth_le (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1))) (k : ℕ) (z : ℂ) :
    |cutBoth Λ ρ₀ k z| ≤ 1 := by
  have h1 : cutInf (k + 1) z ∈ Icc (0 : ℝ) 1 := cutoff_mem_Icc _
  have h2 := (hadm k).cutPts_mem z
  rw [cutBoth, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_of_le_one_left h2.1 h1.2).trans h2.2

/-- The gradient of the product is controlled by the gradients of the factors. -/
theorem norm_fderiv_cutBoth_sq_le (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1)))
    (k : ℕ) (z : ℂ) : ‖fderiv ℝ (cutBoth Λ ρ₀ k) z‖ ^ 2 ≤
      2 * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2 +
        2 * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2 := by
  have h1 := ((contDiff_cutInf (k + 1)).differentiable (by simp)) z
  have h2 := ((contDiff_cutPts Λ (ρ₀ / (k + 1))).differentiable (by simp)) z
  have hinf : cutInf (k + 1) z ∈ Icc (0 : ℝ) 1 := cutoff_mem_Icc _
  have hpts := (hadm k).cutPts_mem z
  have h3 : ‖fderiv ℝ (cutBoth Λ ρ₀ k) z‖ ≤
      ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ + ‖fderiv ℝ (cutInf (k + 1)) z‖ := by
    have h4 : fderiv ℝ (cutBoth Λ ρ₀ k) z =
        cutInf (k + 1) z • fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z +
          cutPts Λ (ρ₀ / (k + 1)) z • fderiv ℝ (cutInf (k + 1)) z := fderiv_fun_mul h1 h2
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hinf.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hinf.2
    · rw [norm_smul, Real.norm_of_nonneg hpts.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hpts.2
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (add_sq_le.trans_eq (by ring))

/-- At each point outside `Λ` the cut-offs are eventually one. -/
theorem eventually_cutBoth_eq_one (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1)))
    {z : ℂ} (hz : z ∉ Λ) : ∀ᶠ k : ℕ in atTop, cutBoth Λ ρ₀ k z = 1 := by
  have h1 : ∀ᶠ k : ℕ in atTop, cutInf (k + 1) z = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (4 * Real.log (1 + ‖z‖ ^ 2))] with k hk
    refine cutoff_of_le ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ w ∈ Λ, cutoff (chord z w ^ 2 / (ρ₀ / (k + 1)) ^ 2) = 0 := by
    refine (Λ.eventually_all).2 fun w hw ↦ ?_
    have h3 : 0 < chord z w ^ 2 := by
      refine pow_pos ((chord_nonneg _ _).lt_of_ne fun h4 ↦ ?_) 2
      exact hz (chord_eq_zero_iff.1 h4.symm ▸ hw)
    have h5 : Tendsto (fun k : ℕ ↦ (ρ₀ / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ₀).pow 2
      simpa only [mul_one_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using this
    filter_upwards [h5.eventually_le_const h3] with k hk
    exact cutoff_of_ge ((one_le_div (pow_pos (hadm k).pos 2)).2 hk)
  filter_upwards [h1, h2] with k h1 h2
  rw [cutBoth, cutPts, h1, Finset.sum_eq_zero h2, sub_zero, mul_one]

/-- The radii of the cut-offs. -/
theorem exists_isCutoffRadius {Λ : Finset ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ chord z w) :
    ∃ B ρ₀ : ℝ, 1 ≤ B ∧ (∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B) ∧ (∀ k : ℕ, ρ₀ / (k + 1) ≤ 1) ∧
      ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1)) := by
  set B : ℝ := 1 + ∑ w ∈ Λ, (1 + ‖w‖ ^ 2)
  have hsum0 : 0 ≤ ∑ w ∈ Λ, (1 + ‖w‖ ^ 2) := Finset.sum_nonneg fun w _ ↦ by positivity
  have hB1 : 1 ≤ B := le_add_of_nonneg_right hsum0
  have hB0 : 0 < B := one_pos.trans_le hB1
  have hBw : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B := fun w hw ↦
    (Finset.single_le_sum (f := fun w : ℂ ↦ 1 + ‖w‖ ^ 2) (fun _ _ ↦ by positivity) hw).trans
      (le_add_of_nonneg_left zero_le_one)
  set ρ₀ : ℝ := min (1 / (2 * B)) (min (δ / 4) 1)
  have hρ₀0 : 0 < ρ₀ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hρle : ∀ k : ℕ, ρ₀ / (k + 1) ≤ ρ₀ := fun k ↦
    div_le_self hρ₀0.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
  refine ⟨B, ρ₀, hB1, hBw,
    fun k ↦ (hρle k).trans ((min_le_right _ _).trans (min_le_right _ _)), fun k ↦ ?_⟩
  exact
    { pos := by positivity
      nonneg := hB0.le
      sep := hsep
      bound := hBw
      small := (le_div_iff₀ (by positivity)).1 ((hρle k).trans (min_le_left _ _))
      half := by
        have := (hρle k).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith }

end SamplingPolynomials
