/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The radial profile of the weights and the cut-off

The truncated density `bump a σ` and a function of `t = d²`, with a logarithmic pole at `0`, whose
spherical Laplacian it is; and the smooth cut-off `cutoff` of the two sufficiency proofs. See the
section "Weight" of `blueprint/J_sufficiency.md`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SamplingPolynomials

/-! ## The radial profile -/

/-- The truncated density: constant on `[0, a]`, zero on `[σ, ∞)`, linear between them, and of
integral one. -/
@[expose] noncomputable def bump (a σ t : ℝ) : ℝ := 2 / (σ + a) * max 0 (min 1 ((σ - t) / (σ - a)))

/-- The truncated density is continuous. -/
private lemma continuous_bump {a σ : ℝ} : Continuous (bump a σ) := by
  unfold bump
  fun_prop

/-- The truncated density is not negative. -/
private lemma bump_nonneg {a σ : ℝ} (ha : 0 < a) (h : a < σ) (t : ℝ) : 0 ≤ bump a σ t := by
  have : 0 < σ + a := by linarith
  exact mul_nonneg (div_nonneg zero_le_two this.le) (le_max_left _ _)

/-- The truncated density is at most its value near `0`. -/
private lemma bump_le {a σ : ℝ} (ha : 0 < a) (h : a < σ) (t : ℝ) : bump a σ t ≤ 2 / (σ + a) := by
  have : 0 < σ + a := by linarith
  exact mul_le_of_le_one_right (div_nonneg zero_le_two this.le)
    (max_le zero_le_one (min_le_left _ _))

/-- The truncated density vanishes beyond `σ`. -/
theorem bump_of_ge {a σ t : ℝ} (h : a < σ) (ht : σ ≤ t) : bump a σ t = 0 := by
  have : (σ - t) / (σ - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [bump, max_eq_left ((min_le_right _ _).trans this), mul_zero]

/-- The truncated density has integral one. -/
private lemma integral_bump {a σ : ℝ} (ha : 0 < a) (h : a < σ) :
    ∫ x in (0 : ℝ)..σ, bump a σ x = 1 := by
  have hσa : σ - a ≠ 0 := by linarith
  have hs : σ + a ≠ 0 := by linarith
  have h1 : ∫ x in (0 : ℝ)..a, bump a σ x = ∫ _ in (0 : ℝ)..a, 2 / (σ + a) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha.le] at hx
    have : 1 ≤ (σ - x) / (σ - a) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [hx.2]
    rw [bump, min_eq_left this, max_eq_right zero_le_one, mul_one]
  have h2 : ∫ x in a..σ, bump a σ x = ∫ x in a..σ, 2 / (σ + a) / (σ - a) * (σ - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h.le] at hx
    have h3 : (σ - x) / (σ - a) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [hx.1]
    have h4 : 0 ≤ (σ - x) / (σ - a) := div_nonneg (by linarith [hx.2]) (by linarith)
    rw [bump, min_eq_right h3, max_eq_right h4]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (continuous_bump.intervalIntegrable _ _) (continuous_bump.intervalIntegrable _ _), h1, h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The mass of `bump a σ` beyond `t`: the function `w` of the blueprint. -/
private noncomputable def tailMass (a σ t : ℝ) : ℝ := ∫ x in t..σ, bump a σ x

/-- The derivative of the mass of the tail is minus the density. -/
private lemma hasDerivAt_tailMass (a σ t : ℝ) : HasDerivAt (tailMass a σ) (-bump a σ t) t :=
  intervalIntegral.integral_hasDerivAt_left (continuous_bump.intervalIntegrable _ _)
    continuous_bump.stronglyMeasurable.stronglyMeasurableAtFilter continuous_bump.continuousAt

/-- The mass of the tail is of class `C¹`. -/
private lemma contDiff_tailMass (a σ : ℝ) : ContDiff ℝ 1 (tailMass a σ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_tailMass a σ t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_tailMass a σ t).deriv]
  exact continuous_bump.neg

/-- The mass of the tail vanishes beyond `σ`. -/
private lemma tailMass_of_ge {a σ t : ℝ} (h : a < σ) (ht : σ ≤ t) : tailMass a σ t = 0 := by
  rw [tailMass, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro x hx
    rw [uIcc_of_ge ht] at hx
    exact bump_of_ge h hx.1

/-- The mass of the tail is not negative. -/
private lemma tailMass_nonneg {a σ : ℝ} (ha : 0 < a) (h : a < σ) (t : ℝ) : 0 ≤ tailMass a σ t := by
  rcases le_total t σ with ht | ht
  · exact intervalIntegral.integral_nonneg ht fun x _ ↦ bump_nonneg ha h x
  · rw [tailMass_of_ge h ht]

/-- The mass of the tail is one minus the mass of the beginning. -/
private lemma tailMass_eq {a σ : ℝ} (ha : 0 < a) (h : a < σ) (t : ℝ) :
    tailMass a σ t = 1 - ∫ x in (0 : ℝ)..t, bump a σ x := by
  rw [← integral_bump ha h, tailMass, intervalIntegral.integral_interval_sub_left
    (continuous_bump.intervalIntegrable _ _) (continuous_bump.intervalIntegrable _ _)]

/-- The mass of the tail is at most one. -/
private lemma tailMass_le_one {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (ht : 0 ≤ t) :
    tailMass a σ t ≤ 1 := by
  rw [tailMass_eq ha h]
  linarith [intervalIntegral.integral_nonneg (μ := volume) ht fun x _ ↦ bump_nonneg ha h x]

/-- A lower bound of the mass of the tail. -/
private lemma le_tailMass {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (ht : 0 ≤ t) :
    1 - 2 * t / (σ + a) ≤ tailMass a σ t := by
  have := intervalIntegral.integral_mono_on (μ := volume) ht
    (continuous_bump.intervalIntegrable _ _) intervalIntegrable_const fun x _ ↦ bump_le ha h x
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rw [tailMass_eq ha h, mul_comm 2, mul_div_assoc]
  linarith

/-- The integrand `w(x) / (x (1 - x))` of the profile. -/
private noncomputable def slope (a σ x : ℝ) : ℝ := tailMass a σ x / (x * (1 - x))

/-- The derivative of the profile is of class `C¹` inside `(0, 1)`. -/
private lemma contDiffAt_slope {a σ x : ℝ} (h : a < σ) (hσ : σ ≤ 1 / 2) (hx : 0 < x) :
    ContDiffAt ℝ 1 (slope a σ) x := by
  rcases lt_or_ge x 1 with h1 | h1
  · exact (contDiff_tailMass a σ).contDiffAt.div (by fun_prop)
      (mul_pos hx (by linarith)).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show σ < x by linarith)] with y hy
    rw [slope, tailMass_of_ge h hy.le, zero_div]

/-- The profile `u(t) = ∫_t^σ w(x) / (x (1 - x)) dx`. -/
private noncomputable def profile (a σ t : ℝ) : ℝ := ∫ x in t..σ, slope a σ x

/-- The derivative of the profile is integrable away from `0` and `1`. -/
private lemma intervalIntegrable_slope {a σ s t : ℝ} (h : a < σ) (hσ : σ ≤ 1 / 2) (hs : 0 < s)
    (ht : 0 < t) : IntervalIntegrable (slope a σ) volume s t := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  exact (contDiffAt_slope h hσ ((lt_min hs ht).trans_le hx.1)).continuousAt.continuousWithinAt

/-- The derivative of the profile. -/
private lemma hasDerivAt_profile {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2)
    (ht : 0 < t) : HasDerivAt (profile a σ) (-slope a σ t) t := by
  have hc : ContinuousOn (slope a σ) (Ioi 0) := fun x hx ↦
    (contDiffAt_slope h hσ hx).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_slope h hσ ht (ha.trans h))
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (contDiffAt_slope h hσ ht).continuousAt

/-- The profile is of class `C²` on `(0, ∞)`. -/
private lemma contDiffOn_profile {a σ : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) :
    ContDiffOn ℝ 2 (profile a σ) (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hasDerivAt_profile ha h hσ ht).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine ContDiffOn.congr (f := fun x ↦ -slope a σ x) (fun x hx ↦ ?_) fun x hx ↦
    (hasDerivAt_profile ha h hσ hx).deriv
  exact (contDiffAt_slope h hσ hx).neg.contDiffWithinAt

/-- The profile vanishes beyond `σ`. -/
private lemma profile_of_ge {a σ t : ℝ} (h : a < σ) (ht : σ ≤ t) : profile a σ t = 0 := by
  rw [profile, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro x hx
    rw [uIcc_of_ge ht] at hx
    simp only [slope, tailMass_of_ge h hx.1, zero_div]

/-- The profile is not negative. -/
private lemma profile_nonneg {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) (ht : 0 < t) :
    0 ≤ profile a σ t := by
  rcases le_total t σ with h1 | h1
  · refine intervalIntegral.integral_nonneg h1 fun x hx ↦ ?_
    exact div_nonneg (tailMass_nonneg ha h x)
      (mul_nonneg (ht.le.trans hx.1) (by linarith [hx.2]))
  · rw [profile_of_ge h h1]

/-- The upper bound of the profile, the logarithmic pole. -/
private lemma profile_le {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) (ht : 0 < t)
    (htσ : t ≤ σ) : profile a σ t ≤ Real.log (2 * σ / t) := by
  have hσ0 : 0 < σ := ha.trans h
  have hpos : ∀ x ∈ uIcc t σ, 0 < x ∧ 0 < 1 - x := fun x hx ↦ by
    rw [uIcc_of_le htσ] at hx
    exact ⟨ht.trans_le hx.1, by linarith [hx.2]⟩
  have hi : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * (1 - x))) volume t σ :=
    (continuousOn_const.div (by fun_prop) fun x hx ↦
      (mul_pos (hpos x hx).1 (hpos x hx).2).ne').intervalIntegrable
  have hint : ∫ x in t..σ, 1 / (x * (1 - x)) =
      (Real.log σ - Real.log (1 - σ)) - (Real.log t - Real.log (1 - t)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ Real.log x - Real.log (1 - x)) (fun x hx ↦ ?_) hi
    have h0 := (hpos x hx).1.ne'
    have h1 := (hpos x hx).2.ne'
    convert (Real.hasDerivAt_log h0).sub (((hasDerivAt_id' x).const_sub 1).log h1) using 1
    field_simp
    ring
  have hle : profile a σ t ≤ ∫ x in t..σ, 1 / (x * (1 - x)) := by
    refine intervalIntegral.integral_mono_on htσ (intervalIntegrable_slope h hσ ht hσ0) hi
      fun x hx ↦ ?_
    have hx' := hpos x (by rwa [uIcc_of_le htσ])
    exact div_le_div_of_nonneg_right (tailMass_le_one ha h hx'.1.le)
      (mul_pos hx'.1 hx'.2).le
  refine hle.trans ?_
  have h1 : Real.log (1 - t) ≤ Real.log (2 * (1 - σ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul two_ne_zero (by linarith)] at h1
  rw [hint, Real.log_div (by positivity) ht.ne', Real.log_mul two_ne_zero hσ0.ne']
  linarith

/-- The lower bound of the profile. -/
private lemma le_profile {a σ t : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) (ht : 0 < t)
    (htσ : t ≤ σ) : Real.log (σ / t) - 2 ≤ profile a σ t := by
  have hσ0 : 0 < σ := ha.trans h
  have h0 : (0 : ℝ) ∉ uIcc t σ := by
    rw [uIcc_of_le htσ]
    exact fun hx ↦ ht.not_ge hx.1
  have hi : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume t σ :=
    intervalIntegral.intervalIntegrable_inv (fun x hx hx0 ↦ h0 (hx0 ▸ hx)) continuousOn_id
  have hle : ∫ x in t..σ, (x⁻¹ - 2 / (σ + a)) ≤ profile a σ t := by
    refine intervalIntegral.integral_mono_on htσ (hi.sub intervalIntegrable_const)
      (intervalIntegrable_slope h hσ ht hσ0) fun x hx ↦ ?_
    have hx0 : 0 < x := ht.trans_le hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    calc x⁻¹ - 2 / (σ + a) = (1 - 2 * x / (σ + a)) / x := by field_simp
      _ ≤ tailMass a σ x / x := div_le_div_of_nonneg_right (le_tailMass ha h hx0.le) hx0.le
      _ ≤ slope a σ x := div_le_div_of_nonneg_left (tailMass_nonneg ha h x)
          (mul_pos hx0 hx1) (mul_le_of_le_one_right hx0.le (by linarith))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, integral_inv h0,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  have h2 : (σ - t) * (2 / (σ + a)) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- A function of `t = d²` with a logarithmic pole at `0`, zero for `t ≥ σ`, whose spherical
Laplacian is `bump a σ`. -/
theorem exists_profile {a σ : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ioi 0) ∧ (∀ t, σ ≤ t → u t = 0) ∧ (∀ t, 0 < t → 0 ≤ u t) ∧
      (∀ t, 0 < t → t ≤ σ → Real.log (σ / t) - 2 ≤ u t ∧ u t ≤ Real.log (2 * σ / t)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun x ↦ x * (1 - x) * deriv u x) t = bump a σ t := by
  refine ⟨profile a σ, contDiffOn_profile ha h hσ, fun t ht ↦ profile_of_ge h ht,
    fun t ht ↦ profile_nonneg ha h hσ ht,
    fun t ht htσ ↦ ⟨le_profile ha h hσ ht htσ, profile_le ha h hσ ht htσ⟩, fun t ht ↦ ?_⟩
  have he : (fun x ↦ x * (1 - x) * deriv (profile a σ) x) =ᶠ[𝓝 t] fun x ↦ -tailMass a σ x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    have : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.2 hx.2)).ne'
    rw [(hasDerivAt_profile ha h hσ hx.1).deriv, slope, mul_neg, mul_div_cancel₀ _ this]
  rw [he.deriv_eq, (hasDerivAt_tailMass a σ t).fun_neg.deriv, neg_neg]

/-! ## The cut-off -/

/-- The cut-off `χ`: smooth, equal to `1` on `(-∞, 1/4]` and to `0` on `[1, ∞)`. -/
noncomputable def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((1 - x) * (4 / 3))

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The cut-off takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (x : ℝ) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is bounded by one. -/
theorem abs_cutoff_le_one (x : ℝ) : |cutoff x| ≤ 1 :=
  abs_le.2 ⟨by linarith [(cutoff_mem_Icc x).1], (cutoff_mem_Icc x).2⟩

/-- The cut-off is one on `(-∞, 1/4]`. -/
theorem cutoff_of_le {x : ℝ} (h : x ≤ 1 / 4) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off vanishes on `[1, ∞)`. -/
theorem cutoff_of_ge {x : ℝ} (h : 1 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the cut-off vanishes outside `[1/4, 1]`. -/
theorem deriv_cutoff_of_notMem {x : ℝ} (hx : x ∉ Icc (1 / 4 : ℝ) 1) : deriv cutoff x = 0 := by
  rcases not_and_or.1 hx with h | h
  · have : cutoff =ᶠ[𝓝 x] fun _ ↦ 1 :=
      (eventually_lt_nhds (not_le.1 h)).mono fun y hy ↦ cutoff_of_le hy.le
    rw [this.deriv_eq, deriv_const]
  · have : cutoff =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (eventually_gt_nhds (not_le.1 h)).mono fun y hy ↦ cutoff_of_ge hy.le
    rw [this.deriv_eq, deriv_const]

/-- The derivative of the cut-off vanishes on `(-∞, 1/4)`. -/
theorem deriv_cutoff_of_lt {x : ℝ} (h : x < 1 / 4) : deriv cutoff x = 0 :=
  deriv_cutoff_of_notMem fun hx ↦ h.not_ge hx.1

/-- The derivative of the cut-off vanishes on `[1, ∞)`. -/
theorem deriv_cutoff_of_ge {x : ℝ} (h : 1 ≤ x) : deriv cutoff x = 0 := by
  have : cutoff =ᶠ[𝓝[≥] x] fun _ ↦ 0 :=
    eventually_nhdsWithin_of_forall fun y hy ↦ cutoff_of_ge (h.trans hy)
  exact (uniqueDiffWithinAt_Ici x).eq_deriv _
    (contDiff_cutoff.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const x (Ici x) 0).congr_of_eventuallyEq this (cutoff_of_ge h))

/-- The derivative of the cut-off is bounded. -/
theorem exists_abs_deriv_cutoff_le : ∃ K : ℝ, ∀ x, |deriv cutoff x| ≤ K := by
  have hc : Continuous (deriv cutoff) := contDiff_cutoff.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv cutoff) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1)) fun x hx ↦
      deriv_cutoff_of_notMem hx
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨K, hK⟩

end SamplingPolynomials
