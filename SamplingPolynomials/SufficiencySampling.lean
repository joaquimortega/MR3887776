/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting
public import SamplingPolynomials.Weight
import AnalysisToolkit.Complex.Wirtinger.Basic
import AnalysisToolkit.Dbar.Hormander

/-!
# The strict density condition is sufficient for sampling

The last paragraph of Section 2.1, quoted in the paper from Lev and Ortega-Cerdà: a separated family
of lower density greater than one is sampling. The proof uses the a priori estimate that is dual to
Hörmander's theorem. See `blueprint/J_sufficiency.md`.

## Implementation notes

* The estimate is applied with `τ = q` (so `σ = q R² / n`) and `s = (3q + 1) / (4q)`.
* The cut-off near the points only uses that `H = p - f` is `C¹` and vanishes on `Λ`; the
  holomorphy of the interpolant near the points is not needed for sampling.
* The integral of the gradient of the logarithmic cut-off is computed with the distribution of
  `d(z, 0)²` for `dS` (`lintegral_comp_chord_sq`), not in polar coordinates.
* The limit of the cut-offs is taken in the lower Lebesgue integral, with Fatou's lemma.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-! ## The density and the potential -/

/-- The number of points in a disc, from the lower discrepancy. -/
private lemma mul_le_card_of_le_lowerDiscrepancy {n : ℕ} {Λ : Finset ℂ} {a q : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hq : 0 ≤ q) (h : ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (√a)) (z : ℂ) :
    q * ((n + 1) * a) ≤ (Λ.filter fun w ↦ chord z w ^ 2 < a).card := by
  have h1 := h.trans (iInf_le _ z)
  have hset : (Λ : Set ℂ) ∩ chordDisc z (√a) =
      ((Λ.filter fun w ↦ chord z w ^ 2 < a : Finset ℂ) : Set ℂ) := by
    ext w
    simp only [mem_inter_iff, Finset.mem_coe, Finset.coe_filter, chordDisc, mem_ofPred_eq,
      chord_comm w z, Real.lt_sqrt (chord_nonneg z w)]
  have h0 : (0 : ℝ) < (n + 1) * a := by positivity
  have hmeas : ((n : ℝ≥0∞) + 1) * sphereMeasure (chordDisc z (√a)) =
      ENNReal.ofReal ((n + 1) * a) := by
    rw [sphereMeasure_chordDisc z (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ha1),
      Real.sq_sqrt ha.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hmeas,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 h0).ne')
      (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hq] at h1
  rw [← ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simpa using h1

/-- The lower bound of the sum of the truncated densities. -/
private lemma le_sum_bump {n : ℕ} {Λ : Finset ℂ} {a τ q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hτ : 1 < τ) (hq : 0 ≤ q) (h : ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (√a)) (z : ℂ) :
    2 * q * (n + 1) / (1 + τ) ≤ ∑ w ∈ Λ, bump a (τ * a) (chord z w ^ 2) := by
  have haσ : a < τ * a := lt_mul_of_one_lt_left ha hτ
  have : 0 < τ * a + a := by positivity
  have hcard := mul_le_card_of_le_lowerDiscrepancy ha ha1 hq h z
  have hb : ∀ w ∈ Λ.filter (fun w ↦ chord z w ^ 2 < a),
      bump a (τ * a) (chord z w ^ 2) = 2 / (τ * a + a) := fun w hw ↦ by
    have h1 : 1 ≤ (τ * a - chord z w ^ 2) / (τ * a - a) := by
      rw [one_le_div (sub_pos.2 haσ)]
      linarith [(Finset.mem_filter.1 hw).2]
    rw [bump, min_eq_left h1, max_eq_right zero_le_one, mul_one]
  have h0 : ∀ t, 0 ≤ bump a (τ * a) t := fun t ↦
    mul_nonneg (by positivity) (le_max_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun w ↦ chord z w ^ 2 < a) Λ) fun w _ _ ↦ h0 _)
  rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
  have : (0 : ℝ) < 1 + τ := by linarith
  field_simp
  ring

/-- The sum of the logarithms, where the distances to the points are bounded below. -/
private lemma le_sum_log {Λ : Finset ℂ} {σ V : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hV : V ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2))
    (m : ℂ → ℝ) (hm0 : ∀ w ∈ Λ, 0 < m w) (hm : ∀ w ∈ Λ, m w ≤ chord z w ^ 2) :
    V ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (max 1 (2 * σ / m w)) := by
  refine hV.trans (Finset.sum_le_sum fun w hw ↦ ?_)
  have hw' := (Finset.mem_filter.1 hw).1
  have h0 : 0 < chord z w ^ 2 := (hm0 w hw').trans_le (hm w hw')
  refine Real.log_le_log (by positivity) (le_max_of_le_right ?_)
  exact div_le_div_of_nonneg_left (by positivity) (hm0 w hw') (hm w hw')

/-- The same bound, with all the points. -/
private lemma le_sum_log_all {Λ : Finset ℂ} {σ V : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hV : V ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2))
    (m : ℂ → ℝ) (hm0 : ∀ w ∈ Λ, 0 < m w) (hm : ∀ w ∈ Λ, m w ≤ chord z w ^ 2) :
    V ≤ ∑ w ∈ Λ, Real.log (max 1 (2 * σ / m w)) :=
  (le_sum_log hσ hV m hm0 hm).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ Real.log_nonneg (le_max_left _ _))

/-! ## Cut-offs -/

/-- A smooth step, `1` on `(-∞, 1/4]` and `0` on `[1, ∞)`. -/
private noncomputable def step (t : ℝ) : ℝ := Real.smoothTransition ((1 - t) * (4 / 3))

private lemma contDiff_step : ContDiff ℝ (⊤ : ℕ∞) step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma step_mem (t : ℝ) : step t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma step_of_le {t : ℝ} (ht : t ≤ 1 / 4) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma step_of_ge {t : ℝ} (ht : 1 ≤ t) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma deriv_step_of_notMem {t : ℝ} (ht : t ∉ Icc (1 / 4 : ℝ) 1) : deriv step t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have : step =ᶠ[𝓝 t] fun _ ↦ 1 :=
      (eventually_lt_nhds (not_le.1 h)).mono fun x hx ↦ step_of_le hx.le
    rw [this.deriv_eq, deriv_const]
  · have : step =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (eventually_gt_nhds (not_le.1 h)).mono fun x hx ↦ step_of_ge hx.le
    rw [this.deriv_eq, deriv_const]

private lemma exists_deriv_step_le : ∃ M : ℝ, 0 < M ∧ ∀ t, ‖deriv step t‖ ≤ M := by
  have hc : Continuous (deriv step) := contDiff_step.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv step) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1)) fun t ht ↦
      deriv_step_of_notMem ht
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 1, by positivity, fun t ↦ (hC t).trans (le_max_left _ _)⟩

/-- The derivative of the step composed with a function. -/
private lemma norm_fderiv_step_comp_le {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    {M : ℝ} (hM : ∀ t, ‖deriv step t‖ ≤ M) :
    ‖fderiv ℝ (fun x ↦ step (g x)) z‖ ≤ M * ‖fderiv ℝ g z‖ := by
  have hd := (contDiff_step.differentiable (by simp) (g z)).hasDerivAt
  have h : HasFDerivAt (fun x ↦ step (g x)) (deriv step (g z) • fderiv ℝ g z) z :=
    hd.comp_hasFDerivAt z hg.hasFDerivAt
  rw [h.fderiv, norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-! ## The cut-off at infinity -/

/-- The logarithmic cut-off at infinity. -/
private noncomputable def cutInf (L : ℝ) (z : ℂ) : ℝ := step (Real.log (1 + ‖z‖ ^ 2) / L)

private lemma contDiff_log_one_add : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ by positivity

private lemma contDiff_cutInf (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutInf L) :=
  contDiff_step.comp (contDiff_log_one_add.div_const L)

private lemma norm_le_of_log_le {z : ℂ} {L : ℝ} (h : Real.log (1 + ‖z‖ ^ 2) ≤ L) :
    ‖z‖ ≤ Real.exp L := by
  have h1 := (Real.log_le_iff_le_exp (by positivity)).1 h
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]

private lemma hasCompactSupport_cutInf {L : ℝ} (hL : 0 < L) : HasCompactSupport (cutInf L) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (Real.exp L)) fun z hz ↦ ?_
  refine step_of_ge ((one_le_div hL).2 (le_of_not_ge fun h ↦ hz ?_))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_log_le h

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
private lemma norm_fderiv_cutInf_sq_le {M : ℝ} (hM : ∀ t, ‖deriv step t‖ ≤ M) {L : ℝ}
    (hL : 0 < L) (z : ℂ) : ‖fderiv ℝ (cutInf L) z‖ ^ 2 ≤
      {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L}.indicator
        (fun x ↦ 4 * M ^ 2 / L ^ 2 * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2)) z := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg : DifferentiableAt ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z :=
    ((contDiff_log_one_add.div_const L).differentiable (by simp)) z
  by_cases hz : Real.log (1 + ‖z‖ ^ 2) ≤ L
  · rw [indicator_of_mem (show z ∈ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz)]
    have h1 : ‖fderiv ℝ (cutInf L) z‖ ≤ M * (L⁻¹ * (2 * ‖z‖ / (1 + ‖z‖ ^ 2))) := by
      refine (norm_fderiv_step_comp_le hg hM).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      have h2 : fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z =
          L⁻¹ • fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2)) z := by
        simp only [div_eq_inv_mul]
        exact fderiv_const_mul (contDiff_log_one_add.differentiable (by simp) z) _
      rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hL.le]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_log_one_add_le z) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    field_simp
    ring
  · have h0 : deriv step (Real.log (1 + ‖z‖ ^ 2) / L) = 0 :=
      deriv_step_of_notMem fun h ↦ hz (by simpa using (div_le_iff₀ hL).1 h.2)
    have hd := (contDiff_step.differentiable (by simp)
      (Real.log (1 + ‖z‖ ^ 2) / L)).hasDerivAt
    have h1 : HasFDerivAt (cutInf L) (deriv step (Real.log (1 + ‖z‖ ^ 2) / L) •
        fderiv ℝ (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2) / L) z) z :=
      hd.comp_hasFDerivAt z hg.hasFDerivAt
    rw [h1.fderiv, h0, zero_smul, norm_zero, indicator_of_notMem
      (show z ∉ {x : ℂ | Real.log (1 + ‖x‖ ^ 2) ≤ L} from hz)]
    simp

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

/-- The square of the chordal distance to `w`, as a smooth function. -/
private noncomputable def distSq (w z : ℂ) : ℝ := ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))

private lemma distSq_eq (w z : ℂ) : distSq w z = chord z w ^ 2 := by
  rw [distSq, chord, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private lemma contDiff_distSq (w : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (distSq w) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div
    ((contDiff_const.add (contDiff_norm_sq ℝ)).mul contDiff_const) fun z ↦ by positivity

private lemma norm_fderiv_distSq_le (w : ℂ) {z : ℂ} (hz : ‖z - w‖ ≤ 1) :
    ‖fderiv ℝ (distSq w) z‖ ≤ 3 * ‖z - w‖ := by
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hW : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  set A : ℂ → ℝ := fun x ↦ ‖x - w‖ ^ 2 with hA
  set B : ℂ → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) * (1 + ‖w‖ ^ 2)
  have hAd : HasFDerivAt A ((2 • innerSL ℝ (z - w)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    (hasStrictFDerivAt_norm_sq (z - w)).hasFDerivAt.comp (f := fun x ↦ x - w) z
      ((hasFDerivAt_id z).sub_const w)
  have hBd : HasFDerivAt B ((1 + ‖w‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).mul_const _
  have hB1 : 1 ≤ B z := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))
  have hB0 : 0 < B z := one_pos.trans_le hB1
  have h : HasFDerivAt (distSq w)
      (A z • (-(B z ^ 2)⁻¹ • ((1 + ‖w‖ ^ 2) • (2 • innerSL ℝ z))) +
        (B z)⁻¹ • ((2 • innerSL ℝ (z - w)).comp (ContinuousLinearMap.id ℝ ℂ))) z :=
    hAd.mul ((hasDerivAt_inv hB0.ne').comp_hasFDerivAt z hBd)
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
private noncomputable def cutPts (Λ : Finset ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  1 - ∑ w ∈ Λ, step (distSq w z / ρ ^ 2)

private lemma contDiff_cutPts (Λ : Finset ℂ) (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutPts Λ ρ) :=
  contDiff_const.sub (ContDiff.sum fun w _ ↦ contDiff_step.comp ((contDiff_distSq w).div_const _))

/-- The radii are so small that the discs of the cut-off do not meet. -/
private structure Admissible (Λ : Finset ℂ) (δ B ρ : ℝ) : Prop where
  pos : 0 < ρ
  nonneg : 0 ≤ B
  sep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ chord z w
  bound : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B
  small : ρ * (2 * B) ≤ 1
  half : ρ < δ / 2

variable {Λ : Finset ℂ} {δ B ρ : ℝ}

private lemma Admissible.far (h : Admissible Λ δ B ρ) {w w' z : ℂ} (hw : w ∈ Λ) (hw' : w' ∈ Λ)
    (hne : w' ≠ w) (hz : distSq w z ≤ ρ ^ 2) : δ / 2 ≤ chord z w' := by
  rw [distSq_eq] at hz
  have h1 := (sq_le_sq₀ (chord_nonneg _ _) h.pos.le).1 hz
  have h2 := chord_triangle w' z w
  rw [chord_comm w' z] at h2
  linarith [h.sep w' hw' w hw hne, h.half]

private lemma Admissible.lt_distSq (h : Admissible Λ δ B ρ) {w w' z : ℂ} (hw : w ∈ Λ)
    (hw' : w' ∈ Λ) (hne : w' ≠ w) (hz : distSq w z ≤ ρ ^ 2) : ρ ^ 2 < distSq w' z := by
  have h1 := h.far hw hw' hne hz
  rw [distSq_eq w']
  exact pow_lt_pow_left₀ (h.half.trans_le h1) h.pos.le two_ne_zero

private lemma Admissible.sum_eq_single (h : Admissible Λ δ B ρ) {w z : ℂ} (hw : w ∈ Λ)
    (hz : distSq w z ≤ ρ ^ 2) :
    ∑ w' ∈ Λ, step (distSq w' z / ρ ^ 2) = step (distSq w z / ρ ^ 2) := by
  refine Finset.sum_eq_single_of_mem w hw fun w' hw' hne ↦ step_of_ge ?_
  exact (one_le_div (pow_pos h.pos 2)).2 (h.lt_distSq hw hw' hne hz).le

private lemma Admissible.cutPts_mem (h : Admissible Λ δ B ρ) (z : ℂ) :
    cutPts Λ ρ z ∈ Icc (0 : ℝ) 1 := by
  rw [cutPts]
  by_cases hz : ∃ w ∈ Λ, distSq w z ≤ ρ ^ 2
  · obtain ⟨w, hw, hz⟩ := hz
    rw [h.sum_eq_single hw hz]
    have := step_mem (distSq w z / ρ ^ 2)
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  · push Not at hz
    rw [Finset.sum_eq_zero fun w hw ↦ step_of_ge ((one_le_div (pow_pos h.pos 2)).2 (hz w hw).le)]
    simp

private lemma Admissible.cutPts_eventually (h : Admissible Λ δ B ρ) {w : ℂ} (hw : w ∈ Λ) :
    ∀ᶠ z in 𝓝 w, cutPts Λ ρ z = 0 := by
  have h0 : distSq w w < ρ ^ 2 / 4 := by
    have := h.pos
    simp only [distSq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    positivity
  filter_upwards [(contDiff_distSq w).continuous.continuousAt.eventually_lt_const h0] with z hz
  have h1 : distSq w z ≤ ρ ^ 2 := by linarith [pow_pos h.pos 2]
  rw [cutPts, h.sum_eq_single hw h1, step_of_le, sub_self]
  rw [div_le_iff₀ (pow_pos h.pos 2)]
  linarith

/-- Where the gradient of the cut-off does not vanish, and how large it is. -/
private lemma Admissible.fderiv_cutPts (h : Admissible Λ δ B ρ) {M : ℝ}
    (hM : ∀ t, ‖deriv step t‖ ≤ M) {z : ℂ} (hz : fderiv ℝ (cutPts Λ ρ) z ≠ 0) :
    ∃ w ∈ Λ, ρ ^ 2 / 4 ≤ distSq w z ∧ distSq w z ≤ ρ ^ 2 ∧ ‖z - w‖ ≤ 2 * B * ρ ∧
      ‖fderiv ℝ (cutPts Λ ρ) z‖ ≤ 6 * M * B / ρ := by
  have hρ := h.pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdiff : ∀ w : ℂ, DifferentiableAt ℝ (fun x ↦ distSq w x / ρ ^ 2) z := fun w ↦
    (((contDiff_distSq w).div_const _).differentiable (by simp)) z
  set F : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ fderiv ℝ (fun x ↦ step (distSq w x / ρ ^ 2)) z with hF
  have hsum : fderiv ℝ (cutPts Λ ρ) z = -∑ w ∈ Λ, F w := by
    have h1 : fderiv ℝ (cutPts Λ ρ) z =
        -fderiv ℝ (fun x ↦ ∑ w ∈ Λ, step (distSq w x / ρ ^ 2)) z := fderiv_const_sub (1 : ℝ)
    rw [h1, fderiv_fun_sum (A := fun w x ↦ step (distSq w x / ρ ^ 2)) fun w _ ↦
      (contDiff_step.differentiable (by simp) _).comp z (hdiff w)]
  have hF0 : ∀ w, F w ≠ 0 → distSq w z / ρ ^ 2 ∈ Icc (1 / 4 : ℝ) 1 := fun w hw ↦ by
    by_contra hc
    have h1 : HasFDerivAt (fun x ↦ step (distSq w x / ρ ^ 2))
        (deriv step (distSq w z / ρ ^ 2) • fderiv ℝ (fun x ↦ distSq w x / ρ ^ 2) z) z :=
      (contDiff_step.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (hdiff w).hasFDerivAt
    exact hw (by rw [hF]; dsimp only; rw [h1.fderiv, deriv_step_of_notMem hc, zero_smul])
  have h0 : ∑ w ∈ Λ, F w ≠ 0 := fun h0 ↦ hz (by rw [hsum, h0, neg_zero])
  obtain ⟨w, hw, hFw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have h1 := (le_div_iff₀ (pow_pos hρ 2)).1 (hF0 w hFw).1
  have h2 := (div_le_one (pow_pos hρ 2)).1 (hF0 w hFw).2
  have h3 : ‖z - w‖ ≤ 2 * B * ρ := by
    refine norm_sub_le_of_chord_le (h.bound w hw) hρ.le h.small ?_
    rw [distSq_eq] at h2
    exact (sq_le_sq₀ (chord_nonneg _ _) hρ.le).1 h2
  refine ⟨w, hw, by linarith, h2, h3, ?_⟩
  have hsingle : ∑ w' ∈ Λ, F w' = F w := by
    refine Finset.sum_eq_single_of_mem w hw fun w' hw' hne ↦ ?_
    by_contra hc
    have := (div_le_one (pow_pos hρ 2)).1 (hF0 w' hc).2
    exact (h.lt_distSq hw hw' hne h2).not_ge this
  rw [hsum, norm_neg, hsingle]
  have h4 : ‖z - w‖ ≤ 1 := h3.trans (by linarith [h.small])
  have h5 : fderiv ℝ (fun x ↦ distSq w x / ρ ^ 2) z = (ρ ^ 2)⁻¹ • fderiv ℝ (distSq w) z := by
    simp only [div_eq_inv_mul]
    exact fderiv_const_mul ((contDiff_distSq w).differentiable (by simp) z) _
  refine (norm_fderiv_step_comp_le (hdiff w) hM).trans ?_
  rw [h5, norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_fderiv_distSq_le w h4).trans (mul_le_mul_of_nonneg_left h3 zero_le_three))
    (by positivity)) hM0).trans_eq ?_
  field_simp
  ring

/-! ## The a priori estimate -/

/-- A function on `Ω` times one that vanishes near the complement of `Ω` is continuous. -/
private lemma continuous_of_eventually_zero {E : Type*} [TopologicalSpace E] [Zero E]
    {S : Finset ℂ} {F : ℂ → E} (h : ContinuousOn F (S : Set ℂ)ᶜ)
    (h0 : ∀ w ∈ S, ∀ᶠ z in 𝓝 w, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z ∈ S
  · exact (continuousAt_const (y := (0 : E))).congr ((h0 z hz).mono fun _ h ↦ h.symm)
  · exact h.continuousAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)

/-- The `∂̄` of a cut-off of `H = p - f`. -/
private lemma norm_dbar_mul_sub_le {c : ℂ → ℝ} {p f : ℂ → ℂ} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hc1 : |c z| ≤ 1) (hp : DifferentiableAt ℂ p z) (hf : DifferentiableAt ℝ f z) :
    ‖dbar (fun x ↦ cplx c x * (p x - f x)) z‖ ≤ ‖dbar f z‖ + ‖fderiv ℝ c z‖ * ‖p z - f z‖ := by
  have hcc : DifferentiableAt ℝ (cplx c) z := Complex.ofRealCLM.differentiableAt.comp z hc
  have hpR : DifferentiableAt ℝ p z := hp.restrictScalars ℝ
  have h1 : ‖dbar (cplx c) z‖ ≤ ‖fderiv ℝ c z‖ := by
    have h2 : fderiv ℝ (cplx c) z = Complex.ofRealCLM.comp (fderiv ℝ c z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z hc.hasFDerivAt).fderiv
    have h3 : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (cplx c) z v‖ ≤ ‖fderiv ℝ c z‖ := fun v hv ↦ by
      rw [h2, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact ((fderiv ℝ c z).le_opNorm v).trans_eq (by rw [hv, mul_one])
    rw [dbar, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_mul Complex.I, Complex.norm_I, one_mul]
    have := h3 1 norm_one
    have := h3 Complex.I Complex.norm_I
    norm_num
    linarith
  rw [dbar_mul (g := fun x ↦ p x - f x) hcc (hpR.sub hf), dbar_sub hpR hf,
    dbar_eq_zero_of_differentiableAt hp, zero_sub,
    add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, cplx_apply, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The pointwise bound of `|∂̄γ|²` times the weight. -/
private lemma norm_sq_dbar_mul_sub_exp_le {c : ℂ → ℝ} {p f : ℂ → ℂ} {z : ℂ} {v M N : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc1 : |c z| ≤ 1) (hp : DifferentiableAt ℂ p z)
    (hf : DifferentiableAt ℝ f z) (hM : dbar f z ≠ 0 → v ≤ M) (hN : 0 ≤ N := by positivity) :
    ‖dbar (fun x ↦ cplx c x * (p x - f x)) z‖ ^ 2 * (Real.exp v / N) ≤
      2 * Real.exp M * (‖dbar f z‖ ^ 2 / N) +
        2 * (‖p z - f z‖ ^ 2 * Real.exp v / N * ‖fderiv ℝ c z‖ ^ 2) := by
  have h1 := norm_dbar_mul_sub_le (c := c) (p := p) (f := f) (z := z) hc hc1 hp hf
  have h2 : ‖dbar (fun x ↦ cplx c x * (p x - f x)) z‖ ^ 2 ≤
      2 * ‖dbar f z‖ ^ 2 + 2 * (‖fderiv ℝ c z‖ * ‖p z - f z‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (add_sq_le.trans_eq (by ring))
  have h3 : ‖dbar f z‖ ^ 2 * Real.exp v ≤ Real.exp M * ‖dbar f z‖ ^ 2 := by
    by_cases h0 : dbar f z = 0
    · simp [h0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hM h0)) (sq_nonneg _)
  have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 zero_le_two) hN
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg v))
    hN).trans ?_
  refine le_of_eq_of_le ?_ (add_le_add (h4.trans_eq (by ring)) le_rfl)
  ring

/-- The data of the estimate: the potential, the weight and the function `H = p - f`. -/
private structure Data (n : ℕ) (Λ : Finset ℂ) (s κ M : ℝ) (V : ℂ → ℝ) (p f : ℂ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 V (Λ : Set ℂ)ᶜ
  curv : ∀ z ∉ Λ, κ ≤ (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ s * V x - n * Real.log (1 + ‖x‖ ^ 2)) z
  cont : ContinuousOn (ddbar (fun x ↦ s * V x - n * Real.log (1 + ‖x‖ ^ 2))) (Λ : Set ℂ)ᶜ
  holo : Differentiable ℂ p
  diff : ContDiff ℝ (⊤ : ℕ∞) f
  bound : ∀ z, dbar f z ≠ 0 → z ∉ Λ ∧ s * V z ≤ M

/-- The a priori estimate for `c · (p - f)`, where `c` is a cut-off. -/
private lemma Data.estimate {n : ℕ} {Λ : Finset ℂ} {s κ M : ℝ} {V : ℂ → ℝ} {p f : ℂ → ℂ}
    {c : ℂ → ℝ} (h : Data n Λ s κ M V p f) (hκ : 0 ≤ κ) (hc : ContDiff ℝ 2 c)
    (hcc : HasCompactSupport c) (hc0 : ∀ w ∈ Λ, ∀ᶠ z in 𝓝 w, c z = 0) (hc1 : ∀ z, |c z| ≤ 1) :
    ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (c z ^ 2 *
        (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2))) ≤
      ∫⁻ z, (ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) +
        ENNReal.ofReal (2 * (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ n *
          ‖fderiv ℝ c z‖ ^ 2))) := by
  set ψ : ℂ → ℝ := fun x ↦ s * V x - n * Real.log (1 + ‖x‖ ^ 2) with hψ
  set γ : ℂ → ℂ := fun x ↦ cplx c x * (p x - f x) with hγ
  have hΩ : IsOpen (Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  have hψ2 : ContDiffOn ℝ 2 ψ (Λ : Set ℂ)ᶜ :=
    (contDiffOn_const.mul h.smooth).sub
      (contDiffOn_const.mul (contDiff_log_one_add.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn)
  have hγ2 : ContDiff ℝ 2 γ := (Complex.ofRealCLM.contDiff.comp hc).mul
    (((h.holo.contDiff (n := 2)).restrict_scalars ℝ).sub
      (h.diff.of_le (WithTop.coe_le_coe.2 le_top)))
  have hγc : HasCompactSupport γ :=
    (hcc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_right
  have hγ0 : ∀ w ∈ Λ, γ =ᶠ[𝓝 w] 0 := fun w hw ↦ (hc0 w hw).mono fun z hz ↦ by
    simp [hγ, hz]
  have hγs : tsupport γ ⊆ (Λ : Set ℂ)ᶜ := fun w hw hwΛ ↦
    notMem_tsupport_iff_eventuallyEq.2 (hγ0 w hwΛ) hw
  have hd0 : ∀ w ∈ Λ, ∀ᶠ z in 𝓝 w, dbar γ z = 0 := fun w hw ↦
    (hγ0 w hw).eventuallyEq_nhds.mono fun z hz ↦ (dbar_congr hz).trans (dbar_const 0 z)
  have hexp : ∀ z, Real.exp (ψ z) = Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ n := fun z ↦ by
    simp only [hψ]
    rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have hexpc : ContinuousOn (fun z ↦ Real.exp (ψ z)) (Λ : Set ℂ)ᶜ := hψ2.continuousOn.rexp
  have hdγ : Continuous (dbar γ) := by
    have := hγ2.continuous_fderiv two_ne_zero
    unfold dbar
    fun_prop
  set F1 : ℂ → ℝ := fun z ↦ ddbar ψ z * ‖γ z‖ ^ 2 * Real.exp (ψ z) with hF1
  set F2 : ℂ → ℝ := fun z ↦ ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) with hF2
  have hF1c : Continuous F1 := continuous_of_eventually_zero
    ((h.cont.mul (hγ2.continuous.norm.pow 2).continuousOn).mul hexpc)
    fun w hw ↦ (hγ0 w hw).mono fun z hz ↦ by simp [hF1, hz]
  have hF2c : Continuous F2 := continuous_of_eventually_zero
    ((hdγ.norm.pow 2).continuousOn.mul hexpc)
    fun w hw ↦ (hd0 w hw).mono fun z hz ↦ by simp [hF2, hz]
  have hF1i : Integrable F1 := by
    refine hF1c.integrable_of_hasCompactSupport (hγc.mono fun z hz h0 ↦ hz ?_)
    simp [hF1, h0]
  have hF2i : Integrable F2 := by
    refine hF2c.integrable_of_hasCompactSupport (hγc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport _)))
    by_contra h0
    have h1 := notMem_tsupport_iff_eventuallyEq.1 h0
    exact hz (by simp [hF2, (dbar_congr h1).trans (dbar_const 0 z)])
  have hγn : ∀ z, ‖γ z‖ ^ 2 = c z ^ 2 * ‖p z - f z‖ ^ 2 := fun z ↦ by
    rw [hγ]
    dsimp only
    rw [norm_mul, cplx_apply, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hpt : ∀ z, κ * (c z ^ 2 * (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ (n + 2))) ≤ F1 z ∧ 0 ≤ F1 z := by
    intro z
    by_cases hz : z ∈ Λ
    · have h0 : c z = 0 := (hc0 z hz).self_of_nhds
      simp [hF1, hγn, h0]
    have hN : (0 : ℝ) < (1 + ‖z‖ ^ 2) ^ 2 := by positivity
    have h1 : κ / (1 + ‖z‖ ^ 2) ^ 2 ≤ ddbar ψ z := (div_le_iff₀' hN).2 (h.curv z hz)
    have h2 : 0 ≤ ‖γ z‖ ^ 2 * Real.exp (ψ z) := by positivity
    refine ⟨?_, ?_⟩
    · refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right h1 h2).trans_eq (mul_assoc _ _ _).symm)
      rw [hγn, hexp, pow_add]
      generalize (1 + ‖z‖ ^ 2 : ℝ) = N
      ring
    · simp only [hF1, mul_assoc]
      exact mul_nonneg (le_trans (div_nonneg hκ hN.le) h1) h2
  have hest : ∫ z, F1 z ≤ ∫ z, F2 z :=
    integral_ddbar_mul_norm_sq_mul_exp_le hΩ hψ2 hγ2 hγc hγs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun z ↦ ?_).trans
    (((ofReal_integral_eq_lintegral_ofReal hF1i (ae_of_all _ fun z ↦ (hpt z).2)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hest)).trans
      ((ofReal_integral_eq_lintegral_ofReal hF2i
        (ae_of_all _ fun z ↦ by positivity)).le.trans (lintegral_mono fun z ↦ ?_)))
  · rw [← ENNReal.ofReal_mul hκ]
    exact ENNReal.ofReal_le_ofReal (hpt z).1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hz : z ∈ Λ
  · have h0 : dbar γ z = 0 := (hd0 z hz).self_of_nhds
    simp only [hF2, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul]
    positivity
  have h1 : F2 z = ‖dbar γ z‖ ^ 2 * (Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ n) := by
    rw [← hexp]
  rw [h1]
  exact norm_sq_dbar_mul_sub_exp_le (M := M) ((hc.differentiable two_ne_zero) z) (hc1 z)
    (h.holo z) ((h.diff.differentiable (by simp)) z) fun h0 ↦ (h.bound z h0).2

/-! ## The errors of the cut-offs -/

/-- The error of the cut-off at infinity tends to zero. -/
private lemma tendsto_error_inf {W : ℂ → ℝ} {C R M : ℝ} (hC : 0 ≤ C)
    (hW : ∀ z, R ≤ ‖z‖ → W z ≤ C) (hM : ∀ t, ‖deriv step t‖ ≤ M) :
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
          h1)).mono fun x hx ↦ step_of_le hx.le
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
private lemma tendsto_error_pts {Λ : Finset ℂ} {W : ℂ → ℝ} {C s B δ M ρ₀ : ℝ} (hC : 0 ≤ C)
    (hs1 : s < 1) (hM : ∀ t, ‖deriv step t‖ ≤ M) (hρ : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1)))
    (hW : ∀ k : ℕ, ∀ z, ∀ w ∈ Λ, (ρ₀ / (k + 1)) ^ 2 / 4 ≤ distSq w z →
      distSq w z ≤ (ρ₀ / (k + 1)) ^ 2 → ‖z - w‖ ≤ 2 * B * (ρ₀ / (k + 1)) →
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


/-! ## The limit of the cut-offs -/

/-- `H = p - f` vanishes linearly at the points of `Λ`. -/
private lemma exists_lipschitz_at {Λ : Finset ℂ} {H : ℂ → ℂ} (hH : ContDiff ℝ 1 H)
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

/-! ### The product of the two cut-offs -/

/-- The product of the cut-off at infinity and the cut-off near the points. -/
private noncomputable def cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  cutInf (k + 1) z * cutPts Λ (ρ₀ / (k + 1)) z

private lemma contDiff_cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) :
    ContDiff ℝ 2 (cutBoth Λ ρ₀ k) :=
  ((contDiff_cutInf _).mul (contDiff_cutPts _ _)).of_le (WithTop.coe_le_coe.2 le_top)

private lemma hasCompactSupport_cutBoth (Λ : Finset ℂ) (ρ₀ : ℝ) (k : ℕ) :
    HasCompactSupport (cutBoth Λ ρ₀ k) :=
  (hasCompactSupport_cutInf (by positivity)).mul_right

variable {ρ₀ : ℝ}

private lemma cutBoth_eventually (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1))) (k : ℕ)
    {w : ℂ} (hw : w ∈ Λ) : ∀ᶠ z in 𝓝 w, cutBoth Λ ρ₀ k z = 0 :=
  ((hadm k).cutPts_eventually hw).mono fun z hz ↦ by simp only [cutBoth, hz, mul_zero]

private lemma abs_cutBoth_le (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1))) (k : ℕ) (z : ℂ) :
    |cutBoth Λ ρ₀ k z| ≤ 1 := by
  have h1 : cutInf (k + 1) z ∈ Icc (0 : ℝ) 1 := step_mem _
  have h2 := (hadm k).cutPts_mem z
  rw [cutBoth, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_of_le_one_left h2.1 h1.2).trans h2.2

private lemma norm_fderiv_cutBoth_sq_le (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1)))
    (k : ℕ) (z : ℂ) : ‖fderiv ℝ (cutBoth Λ ρ₀ k) z‖ ^ 2 ≤
      2 * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2 +
        2 * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2 := by
  have h1 := ((contDiff_cutInf (k + 1)).differentiable (by simp)) z
  have h2 := ((contDiff_cutPts Λ (ρ₀ / (k + 1))).differentiable (by simp)) z
  have hinf : cutInf (k + 1) z ∈ Icc (0 : ℝ) 1 := step_mem _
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
private lemma eventually_cutBoth_eq_one (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1)))
    {z : ℂ} (hz : z ∉ Λ) : ∀ᶠ k : ℕ in atTop, cutBoth Λ ρ₀ k z = 1 := by
  have h1 : ∀ᶠ k : ℕ in atTop, cutInf (k + 1) z = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (4 * Real.log (1 + ‖z‖ ^ 2))] with k hk
    refine step_of_le ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ w ∈ Λ, step (distSq w z / (ρ₀ / (k + 1)) ^ 2) = 0 := by
    refine (Λ.eventually_all).2 fun w hw ↦ ?_
    have h3 : 0 < distSq w z := by
      rw [distSq_eq]
      refine pow_pos ((chord_nonneg _ _).lt_of_ne fun h4 ↦ ?_) 2
      exact hz (chord_eq_zero_iff.1 h4.symm ▸ hw)
    have h5 : Tendsto (fun k : ℕ ↦ (ρ₀ / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ₀).pow 2
      simpa only [mul_one_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using this
    filter_upwards [h5.eventually_le_const h3] with k hk
    exact step_of_ge ((one_le_div (pow_pos (hadm k).pos 2)).2 hk)
  filter_upwards [h1, h2] with k h1 h2
  rw [cutBoth, cutPts, h1, Finset.sum_eq_zero h2, sub_zero, mul_one]

/-! ### The bounds of the potential -/

/-- Far from the origin the potential is bounded. -/
private lemma potential_le_far {σ Vz : ℝ} (hσ : 0 < σ) (hB : 1 ≤ B)
    (hBw : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B) {z : ℂ} (hz : 2 * B + 1 ≤ ‖z‖)
    (hV : z ∉ Λ → Vz ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2)) :
    Vz ≤ ∑ _w ∈ Λ, Real.log (max 1 (2 * σ / (1 / (2 * B)) ^ 2)) := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have hm : ∀ w ∈ Λ, (1 / (2 * B)) ^ 2 ≤ chord z w ^ 2 := by
    intro w hw
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hwB := hBw w hw
    have hw1 : ‖w‖ ≤ B := by nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
    have h1 : √(1 + ‖z‖ ^ 2) ≤ 2 * ‖z - w‖ := by
      have h2 : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := Real.sqrt_le_iff.2
        ⟨by positivity, by nlinarith [norm_nonneg z]⟩
      have h3 := norm_sub_norm_le z w
      linarith
    have h4 : √(1 + ‖w‖ ^ 2) ≤ B :=
      Real.sqrt_le_iff.2 ⟨hB0.le, hwB.trans (le_self_pow₀ hB two_ne_zero)⟩
    rw [chord, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul h1 h4 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hz' : z ∉ Λ := fun hz' ↦ by
    have h1 := hm z hz'
    rw [chord_eq_zero_iff.2 rfl] at h1
    have : (0 : ℝ) < (1 / (2 * B)) ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    linarith
  exact le_sum_log_all hσ (hV hz') (fun _ ↦ (1 / (2 * B)) ^ 2) (fun _ _ ↦ by positivity) hm

/-- The potential near one of the points, where the gradient of the cut-off lives. -/
private lemma Admissible.exp_potential_le (h : Admissible Λ δ B ρ) (hδ : 0 < δ) (hρ1 : ρ ≤ 1)
    {σ s Vz : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 2) (hs0 : 0 ≤ s) {w z : ℂ} (hw : w ∈ Λ)
    (h1 : ρ ^ 2 / 4 ≤ distSq w z) (h2 : distSq w z ≤ ρ ^ 2)
    (hV : z ∉ Λ → Vz ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2)) :
    Real.exp (s * Vz) ≤ (4 : ℝ) ^ s *
      Real.exp (s * ∑ _w ∈ Λ, Real.log (max 1 (2 * σ / (δ / 2) ^ 2))) * ρ ^ (-(2 * s)) := by
  set c₀ : ℝ := ∑ _w ∈ Λ, Real.log (max 1 (2 * σ / (δ / 2) ^ 2)) with hc₀
  have hρ0 : 0 < ρ := h.pos
  set m : ℂ → ℝ := fun w' ↦ if w' = w then ρ ^ 2 / 4 else (δ / 2) ^ 2 with hm
  have hm0 : ∀ w' ∈ Λ, 0 < m w' := fun w' _ ↦ by
    simp only [hm]
    split_ifs <;> positivity
  have hmle : ∀ w' ∈ Λ, m w' ≤ chord z w' ^ 2 := fun w' hw' ↦ by
    simp only [hm]
    split_ifs with he
    · rwa [he, ← distSq_eq]
    · exact pow_le_pow_left₀ (by positivity) (h.far hw hw' he h2) 2
  have hz : z ∉ Λ := fun hz ↦ by
    have h4 := (hm0 z hz).trans_le (hmle z hz)
    rw [chord_eq_zero_iff.2 rfl] at h4
    norm_num at h4
  have hVz : Vz ≤ Real.log (4 / ρ ^ 2) + c₀ := by
    refine (le_sum_log_all hσ0 (hV hz) m hm0 hmle).trans ?_
    rw [← Finset.add_sum_erase _ _ hw]
    refine add_le_add ?_ ?_
    · have h4 : (1 : ℝ) ≤ 4 / ρ ^ 2 := by
        rw [one_le_div (by positivity)]
        nlinarith
      refine Real.log_le_log (by positivity) (max_le h4 ?_)
      simp only [hm, ite_true]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hρ0 2]
    · rw [hc₀]
      refine le_trans (Finset.sum_le_sum fun w' hw' ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset w Λ)
          fun _ _ _ ↦ Real.log_nonneg (le_max_left _ _))
      simp only [hm, (Finset.mem_erase.1 hw').1, ite_false, le_refl]
  refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hVz hs0)).trans_eq ?_
  have h5 : Real.exp (s * Real.log (4 / ρ ^ 2)) = (4 : ℝ) ^ s * ρ ^ (-(2 * s)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by positivity),
      Real.div_rpow zero_le_four (sq_nonneg _), Real.rpow_neg hρ0.le, Real.rpow_mul hρ0.le,
      Real.rpow_two, div_eq_mul_inv]
  rw [mul_add, Real.exp_add, h5]
  ring

/-! ### The estimate without compact support -/

/-- The assumptions on the potential, the points and `H = p - f` that are used in the limit. -/
private structure LimitData (n : ℕ) (Λ : Finset ℂ) (s σ δ MH : ℝ) (V : ℂ → ℝ) (p f : ℂ → ℂ) :
    Prop where
  s_nonneg : 0 ≤ s
  s_lt : s < 1
  σ_pos : 0 < σ
  σ_le : σ ≤ 1 / 2
  δ_pos : 0 < δ
  sep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ chord z w
  pot : ∀ z ∉ Λ, V z ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2)
  zero : ∀ w ∈ Λ, p w - f w = 0
  bdd : ∀ z, ‖p z - f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ MH

/-- The radii of the cut-offs. -/
private lemma exists_admissible {Λ : Finset ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ chord z w) :
    ∃ B ρ₀ : ℝ, 1 ≤ B ∧ (∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B) ∧ (∀ k : ℕ, ρ₀ / (k + 1) ≤ 1) ∧
      ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1)) := by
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

variable {n : ℕ} {s κ M σ MH : ℝ} {V : ℂ → ℝ} {p f : ℂ → ℂ}

/-- The error of the cut-off at infinity, for `H`. -/
private lemma LimitData.tendsto_inf (h : LimitData n Λ s σ δ MH V p f) (hB : 1 ≤ B)
    (hBw : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨Md, -, hMd⟩ := exists_deriv_step_le
  have hMH0 : 0 ≤ MH := le_trans (by positivity) (h.bdd 0)
  refine tendsto_error_inf (W := fun z ↦ ‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
    (1 + ‖z‖ ^ 2) ^ n) (R := 2 * B + 1) (C := MH * Real.exp (s *
      ∑ _w ∈ Λ, Real.log (max 1 (2 * σ / (1 / (2 * B)) ^ 2)))) (by positivity) (fun z hz ↦ ?_) hMd
  rw [mul_div_right_comm]
  refine mul_le_mul (h.bdd z) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h.s_nonneg))
    (Real.exp_nonneg _) hMH0
  exact potential_le_far h.σ_pos hB hBw hz (h.pot z)

/-- The error of the cut-off near the points, for `H`. -/
private lemma LimitData.tendsto_pts (h : LimitData n Λ s σ δ MH V p f)
    (hH : ContDiff ℝ 1 fun z ↦ p z - f z) (hρ1 : ∀ k : ℕ, ρ₀ / (k + 1) ≤ 1)
    (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1))) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨Md, -, hMd⟩ := exists_deriv_step_le
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_at hH h.zero
  set c₀ : ℝ := ∑ _w ∈ Λ, Real.log (max 1 (2 * σ / (δ / 2) ^ 2))
  set C₂ : ℝ := L ^ 2 * (4 * B ^ 2) * ((4 : ℝ) ^ s * Real.exp (s * c₀)) with hC₂
  refine tendsto_error_pts (Λ := Λ) (W := fun z ↦ ‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
    (1 + ‖z‖ ^ 2) ^ n) (C := C₂) (by positivity) h.s_lt hMd hadm fun k z w hw h1 h2 h3 ↦ ?_
  have h' := hadm k
  have hρ1' := hρ1 k
  set ρ : ℝ := ρ₀ / (k + 1)
  have hρ0 : 0 < ρ := h'.pos
  have hexp := h'.exp_potential_le h.δ_pos hρ1' h.σ_pos h.σ_le h.s_nonneg hw h1 h2 (h.pot z)
  have hHz : ‖p z - f z‖ ^ 2 ≤ L ^ 2 * (4 * B ^ 2) * ρ ^ 2 := by
    have h4 : ‖z - w‖ ≤ 1 := h3.trans (by linarith [h'.small])
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((hL w hw z h4).trans (mul_le_mul_of_nonneg_left h3 hL0)) 2).trans_eq ?_
    ring
  have hN : (1 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ n := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine (div_le_self (by positivity) hN).trans ?_
  refine (mul_le_mul hHz hexp (Real.exp_nonneg _) (by positivity)).trans_eq ?_
  rw [hC₂]
  ring

/-- The a priori estimate with both cut-offs, the errors separated. -/
private lemma Data.estimate_cutBoth (h : Data n Λ s κ M V p f) (hκ : 0 ≤ κ)
    (hadm : ∀ k : ℕ, Admissible Λ δ B (ρ₀ / (k + 1))) (k : ℕ) :
    ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (cutBoth Λ ρ₀ k z ^ 2 *
        (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2))) ≤
      (∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n))) +
        (4 * (∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
            (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2)) +
          4 * ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
            (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2)) := by
  set W : ℂ → ℝ := fun z ↦ ‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ n
  set a : ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (W z * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2) with ha
  set b : ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (W z * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2) with hb
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by positivity
  have hae : ∀ᵐ z : ℂ, z ∉ Λ := Λ.finite_toSet.countable.ae_notMem volume
  have hWc : ContinuousOn W (Λ : Set ℂ)ᶜ :=
    (((h.holo.continuous.sub h.diff.continuous).norm.pow 2).continuousOn.mul
      (continuousOn_const.mul h.smooth.continuousOn).rexp).div
      (by fun_prop) fun z _ ↦ by positivity
  have hWm : AEMeasurable W := by
    have h1 := hWc.aemeasurable (μ := volume) Λ.finite_toSet.measurableSet.compl
    rwa [Measure.restrict_eq_self_of_ae_mem (s := (Λ : Set ℂ)ᶜ) hae] at h1
  have ham : AEMeasurable a := by
    have h1 := (contDiff_cutInf (k + 1)).continuous_fderiv (by simp)
    exact (hWm.mul (h1.norm.pow 2).aemeasurable).ennreal_ofReal
  have hfd : Continuous (dbar f) := by
    have := h.diff.continuous_fderiv (by simp)
    unfold dbar
    fun_prop
  have hAm : Measurable fun z ↦
      ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) :=
    (continuous_const.mul ((hfd.norm.pow 2).div (by fun_prop)
      fun z ↦ by positivity)).measurable.ennreal_ofReal
  refine (h.estimate hκ (contDiff_cutBoth Λ ρ₀ k) (hasCompactSupport_cutBoth Λ ρ₀ k)
    (fun w hw ↦ cutBoth_eventually hadm k hw) (abs_cutBoth_le hadm k)).trans ?_
  rw [lintegral_add_left hAm]
  refine add_le_add le_rfl ?_
  have hpt : ∀ z, ENNReal.ofReal (2 * (W z * ‖fderiv ℝ (cutBoth Λ ρ₀ k) z‖ ^ 2)) ≤
      4 * a z + 4 * b z := by
    intro z
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
    have h5 := mul_le_mul_of_nonneg_left (norm_fderiv_cutBoth_sq_le hadm k z) (hW0 z)
    simp only [ha, hb, h4]
    rw [← ENNReal.ofReal_mul zero_le_four, ← ENNReal.ofReal_mul zero_le_four,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_four (mul_nonneg (hW0 z) (sq_nonneg _)))
        (mul_nonneg zero_le_four (mul_nonneg (hW0 z) (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left h5 zero_le_two).trans_eq (by ring))
  refine (lintegral_mono hpt).trans_eq ?_
  have h4 : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [lintegral_add_left' (ham.const_mul _), lintegral_const_mul' _ _ h4,
    lintegral_const_mul' _ _ h4]

/-- The estimate for `H = p - f`, without compact support: the limit of the cut-offs. -/
private lemma Data.limit (h : Data n Λ s κ M V p f) (hκ : 0 ≤ κ)
    (hl : LimitData n Λ s σ δ MH V p f) :
    ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal
        (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤
      ∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) := by
  obtain ⟨B, ρ₀, hB1, hBw, hρ1, hadm⟩ := exists_admissible hl.δ_pos hl.sep
  have hHd : ContDiff ℝ 1 fun z ↦ p z - f z :=
    ((h.holo.contDiff (n := 1)).restrict_scalars ℝ).sub
      (h.diff.of_le (WithTop.coe_le_coe.2 le_top))
  set G : ℕ → ℂ → ℝ := fun k z ↦ cutBoth Λ ρ₀ k z ^ 2 *
    (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2)) with hG
  set A := ∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n))
  set e : ℕ → ℝ≥0∞ := fun k ↦
    4 * (∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2)) +
    4 * ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2)
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h4 : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have := (ENNReal.Tendsto.const_mul (hl.tendsto_inf hB1 hBw) (.inr h4)).add
      (ENNReal.Tendsto.const_mul (hl.tendsto_pts hHd hρ1 hadm) (.inr h4))
    simpa only [mul_zero, add_zero] using this
  have hGc : ∀ k, Continuous (G k) := fun k ↦ by
    refine continuous_of_eventually_zero (S := Λ)
      (((contDiff_cutBoth Λ ρ₀ k).continuous.pow 2).continuousOn.mul
      (((hHd.continuous.norm.pow 2).continuousOn.mul
        (continuousOn_const.mul h.smooth.continuousOn).rexp).div
        (by fun_prop) fun z _ ↦ by positivity))
      fun w hw ↦ (cutBoth_eventually hadm k hw).mono fun z hz ↦ ?_
    simp [hG, hz]
  have hlim : ∀ z ∉ Λ, Tendsto (fun k ↦ ENNReal.ofReal (G k z)) atTop (𝓝 (ENNReal.ofReal
      (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2)))) := by
    intro z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutBoth_eq_one hadm hz] with k hk
    simp only [hG, hk, one_pow, one_mul]
  have hfatou : ∫⁻ z, ENNReal.ofReal
      (‖p z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤
      liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (G k z)) atTop := by
    refine le_of_eq_of_le (lintegral_congr_ae
      ((Λ.finite_toSet.countable.ae_notMem volume).mono fun z hz ↦ (hlim z hz).liminf_eq.symm))
      (lintegral_liminf_le fun k ↦ (hGc k).measurable.ennreal_ofReal)
  refine (mul_le_mul_right hfatou _).trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  have hlimA : Tendsto (fun k ↦ A + e k) atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add he0
  exact (liminf_le_liminf (.of_forall fun k ↦ h.estimate_cutBoth hκ hadm k)).trans_eq
    hlimA.liminf_eq

/-! ## The sampling inequality -/

/-- The integral on the sphere of `|H|² / (1 + |z|²)ⁿ`, from the estimate with the potential. -/
private lemma mul_lintegral_sphere_le {n : ℕ} {κ : ℝ} {H : ℂ → ℂ} {G : ℂ → ℝ} {A : ℝ≥0∞}
    (hH : Continuous H)
    (hG : ∀ᵐ z : ℂ, ‖H z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2) ≤ G z)
    (h : ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (G z) ≤ A) :
    ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) ∂sphereMeasure ≤
      ENNReal.ofReal (1 / Real.pi) * A := by
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (‖H z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) := by
    have := hH.measurable
    fun_prop
  have h1 : ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) ∂sphereMeasure ≤
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ z, ENNReal.ofReal (G z) := by
    rw [sphereMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hG.mono fun z hz ↦ ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left hz (by positivity)))
    rw [pow_add]
    generalize (1 + ‖z‖ ^ 2 : ℝ) = N
    ring
  refine (mul_le_mul_right h1 _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right h _

/-- The potential and the weight for one generation. -/
private lemma exists_data {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {ε R q : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (hq : 1 < q) (hnR : 2 * q * R ^ 2 ≤ n)
    (hsep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w)
    (hlow : ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (R / √n)) (p : ℂ[X]) {f : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfar : ∀ z, dbar f z ≠ 0 → ∀ w ∈ Λ, ε / (4 * √n) ≤ chord z w) :
    ∃ V : ℂ → ℝ, (∀ z ∉ Λ, 0 ≤ V z) ∧
      (∀ z ∉ Λ, V z ≤ ∑ w ∈ Λ with chord z w ^ 2 < q * (R ^ 2 / n),
        Real.log (2 * (q * (R ^ 2 / n)) / chord z w ^ 2)) ∧
      Data n Λ ((3 * q + 1) / (4 * q)) ((q - 1) / (2 * (q + 1)) * n)
        ((3 * q + 1) / (4 * q) *
          ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * Real.log (max 1 (32 * q * R ^ 2 / ε ^ 2))))
        V (fun z ↦ p.eval z) f := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := one_pos.trans hq
  set a : ℝ := R ^ 2 / n with ha
  set σ : ℝ := q * a with hσd
  set s : ℝ := (3 * q + 1) / (4 * q) with hsd
  set κ₀ : ℝ := (q - 1) / (2 * (q + 1)) with hκ₀
  set K : ℝ := (2 * √(q * R ^ 2) / ε + 1) ^ 2 with hK
  set M : ℝ := s * (K * Real.log (max 1 (32 * q * R ^ 2 / ε ^ 2))) with hM
  have ha0 : 0 < a := by positivity
  have haσ : a < σ := lt_mul_of_one_lt_left ha0 hq
  have hσ0 : 0 < σ := ha0.trans haσ
  have hσ : σ ≤ 1 / 2 := by
    rw [hσd, ha, mul_div_assoc', div_le_iff₀ hn0]
    linarith
  have ha1 : a ≤ 1 := by linarith
  have hs0 : 0 < s := by positivity
  have hκ0 : 0 < κ₀ := div_pos (by linarith) (by linarith)
  have hsqrt : √a = R / √n := by rw [ha, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.le]
  rw [← hsqrt] at hlow
  obtain ⟨V, hVc, hV0, hVd, hVle, -⟩ := exists_potential ha0 haσ hσ Λ
  have hΩ : IsOpen (Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  set ψ : ℂ → ℝ := fun x ↦ s * V x - n * Real.log (1 + ‖x‖ ^ 2) with hψ
  have hdd : ∀ z ∉ Λ, (1 + ‖z‖ ^ 2) ^ 2 * ddbar ψ z =
      s * (∑ w ∈ Λ, bump a σ (chord z w ^ 2)) - n := by
    intro z hz
    have h1 : ContDiffAt ℝ 2 V z := hVc.contDiffAt (hΩ.mem_nhds hz)
    have h2 : ContDiffAt ℝ 2 (fun x : ℂ ↦ Real.log (1 + ‖x‖ ^ 2)) z :=
      (contDiff_log_one_add.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [hψ, ddbar_sub (φ := fun x ↦ s * V x) (ψ := fun x ↦ (n : ℝ) * Real.log (1 + ‖x‖ ^ 2))
      (contDiffAt_const.mul h1) (contDiffAt_const.mul h2), ddbar_const_mul, ddbar_const_mul,
      mul_sub, mul_left_comm, hVd z hz, mul_left_comm, ddbar_log_one_add_norm_sq, mul_one]
  have hcurv : ∀ z ∉ Λ, κ₀ * n ≤ (1 + ‖z‖ ^ 2) ^ 2 * ddbar ψ z := by
    intro z hz
    rw [hdd z hz]
    have h1 := mul_le_mul_of_nonneg_left (le_sum_bump ha0 ha1 hq hq0.le hlow z) hs0.le
    have h2 : s * (2 * q * (n + 1) / (1 + q)) = (1 + κ₀) * (n + 1) := by
      have : q + 1 ≠ 0 := by positivity
      rw [hsd, hκ₀, add_comm 1 q]
      field_simp
      ring
    nlinarith [mul_nonneg hκ0.le hn0.le]
  have hcont : ContinuousOn (ddbar ψ) (Λ : Set ℂ)ᶜ := by
    have hb : Continuous fun z ↦ ∑ w ∈ Λ, bump a σ (chord z w ^ 2) := by
      refine continuous_finsetSum _ fun w _ ↦ ?_
      have : Continuous fun z ↦ chord z w :=
        continuous_chord.comp (continuous_id.prodMk continuous_const)
      unfold bump
      fun_prop
    have h1 : Continuous fun z ↦
        (s * (∑ w ∈ Λ, bump a σ (chord z w ^ 2)) - n) / (1 + ‖z‖ ^ 2) ^ 2 :=
      ((continuous_const.mul hb).sub continuous_const).div (by fun_prop) fun z ↦ by positivity
    refine h1.continuousOn.congr fun z hz ↦ ?_
    rw [eq_div_iff (by positivity), mul_comm]
    exact hdd z hz
  have hbound : ∀ z, dbar f z ≠ 0 → z ∉ Λ ∧ s * V z ≤ M := by
    intro z hz
    set m : ℝ := (ε / (4 * √n)) ^ 2 with hm
    have hm0 : 0 < m := by positivity
    have hmle : ∀ w ∈ Λ, m ≤ chord z w ^ 2 := fun w hw ↦
      pow_le_pow_left₀ (by positivity) (hfar z hz w hw) 2
    have hzΛ : z ∉ Λ := fun hzΛ ↦ by
      have h1 := hmle z hzΛ
      rw [chord_eq_zero_iff.2 rfl] at h1
      norm_num at h1
      linarith
    refine ⟨hzΛ, mul_le_mul_of_nonneg_left ?_ hs0.le⟩
    refine (le_sum_log hσ0 (hVle z hzΛ) (fun _ ↦ m) (fun _ _ ↦ hm0) hmle).trans ?_
    have h2 : 2 * σ / m = 32 * q * R ^ 2 / ε ^ 2 := by
      rw [hm, hσd, ha, div_pow, mul_pow, Real.sq_sqrt hn0.le]
      field_simp
      ring
    rw [Finset.sum_const, nsmul_eq_mul, h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (le_max_left _ _))
    have h3 := card_disc_le hn hε (mul_nonneg hq0.le (sq_nonneg R)) hsep z
    rwa [mul_div_assoc] at h3
  exact ⟨V, hV0, hVle, hVc, hcurv, hcont, p.differentiable, hf, hbound⟩
/-- The right hand side of the estimate, from the bound of the interpolant. -/
private lemma lintegral_dbar_le {n : ℕ} {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (M : ℝ) {X : ℝ}
    (hdi : Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
      sphereMeasure)
    (hdI : ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ X) :
    ∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) ≤
      ENNReal.ofReal (2 * Real.exp M * Real.pi * X) := by
    have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
      fun_prop
    set g : ℂ → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n with hg
    have hgm : Measurable g := by
      have h1 := hf.continuous_fderiv (by simp)
      have h2 : Continuous (dbar f) := by
        unfold dbar
        fun_prop
      have := h2.measurable
      fun_prop
    have h1 : ∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) =
        ENNReal.ofReal (2 * Real.exp M * Real.pi) * ∫⁻ z, ENNReal.ofReal (g z) ∂sphereMeasure := by
      rw [sphereMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hgm.ennreal_ofReal,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hg]
      have : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun z ↦ by positivity),
      ENNReal.ofReal_mul (p := 2 * Real.exp M * Real.pi) (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hdI) _
private lemma norm_sub_sq_div_le (x y : ℂ) {b : ℝ} (hb : 0 ≤ b := by positivity) :
    ‖x - y‖ ^ 2 / b ≤ 2 * (‖x‖ ^ 2 / b) + 2 * (‖y‖ ^ 2 / b) := by
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (add_sq_le.trans_eq (by ring))

private lemma norm_sq_div_le_sub (x y : ℂ) {b : ℝ} (hb : 0 ≤ b := by positivity) :
    ‖x‖ ^ 2 / b ≤ 2 * (‖x - y‖ ^ 2 / b) + 2 * (‖y‖ ^ 2 / b) := by
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2).trans
    (add_sq_le.trans_eq (by ring))

/-- Bounded weighted squares are integrable on the sphere. -/
private lemma integrable_sphere_div {n : ℕ} {g : ℂ → ℂ} (hg : Continuous g)
    (hB : ∃ B, ∀ z, ‖g z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ B) :
    Integrable (fun z ↦ ‖g z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) sphereMeasure := by
  have : IsFiniteMeasure sphereMeasure := by
    refine ⟨?_⟩
    have h1 := lintegral_comp_chord_sq (φ := fun _ ↦ 1) measurable_const 0
    rw [lintegral_one, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo] at h1
    rw [h1]
    exact ENNReal.ofReal_lt_top
  obtain ⟨B, hB⟩ := hB
  refine .of_bound ((hg.norm.pow 2).div (by fun_prop)
    fun z ↦ by positivity).aestronglyMeasurable B (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hB z

/-- The sampling inequality for one generation, with the constants of the interpolant. -/
private lemma integral_norm_sq_le {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {ε R q C₀ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hq : 1 < q) (hC₀ : 0 < C₀) (hnR : 2 * q * R ^ 2 ≤ n)
    (hsep : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w)
    (hlow : ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (R / √n)) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfv : ∀ w ∈ Λ, f w = p.eval w)
    (hfM : ∃ M : ℝ, ∀ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ M)
    (hfar : ∀ z, dbar f z ≠ 0 → ∀ w ∈ Λ, ε / (4 * √n) ≤ chord z w) {S : ℝ} (hS : 0 ≤ S)
    (hfI : ∫ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ C₀ / n * S)
    (hdi : Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
      sphereMeasure)
    (hdI : ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
      C₀ * S) :
    normSq n p ≤ (4 * Real.exp ((3 * q + 1) / (4 * q) *
        ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * Real.log (max 1 (32 * q * R ^ 2 / ε ^ 2)))) * C₀ /
          ((q - 1) / (2 * (q + 1))) + 2 * C₀) / n * S := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < q := one_pos.trans hq
  set s : ℝ := (3 * q + 1) / (4 * q) with hsd
  set κ₀ : ℝ := (q - 1) / (2 * (q + 1)) with hκ₀
  set M : ℝ := s * ((2 * √(q * R ^ 2) / ε + 1) ^ 2 *
    Real.log (max 1 (32 * q * R ^ 2 / ε ^ 2))) with hM
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [hsd, div_lt_one (by positivity)]
    linarith
  have hκ0 : 0 < κ₀ := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < q * (R ^ 2 / n) := by positivity
  have hσ : q * (R ^ 2 / n) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hn0]
    linarith
  obtain ⟨V, hV0, hVle, hdata⟩ := exists_data hn hε hR hq hnR hsep hlow p hf hfar
  rw [← hsd, ← hκ₀, ← hM] at hdata
  -- the function `H = p - f`
  have hH0 : ∀ w ∈ Λ, p.eval w - f w = 0 := fun w hw ↦ by rw [hfv w hw, sub_self]
  have hsec : IsSection n fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ) := ⟨p, hp, fun _ ↦ rfl⟩
  have hpn : ∀ z : ℂ, ‖p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)‖ ^ 2 =
      ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := fun z ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, ← pow_mul,
      mul_comm n, pow_mul, Real.sq_sqrt (by positivity)]
  obtain ⟨Mp, hMp⟩ := hsec.exists_bound
  obtain ⟨Mf, hMf⟩ := hfM
  have hMH : ∀ z, ‖p.eval z - f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ 2 * Mp ^ 2 + 2 * Mf := fun z ↦ by
    refine (norm_sub_sq_div_le (p.eval z) (f z) (b := (1 + ‖z‖ ^ 2) ^ n)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (mul_le_mul_of_nonneg_left (hMf z) zero_le_two))
    rw [← hpn]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMp z) 2
  have hl : LimitData n Λ s (q * (R ^ 2 / n)) (ε / √n) (2 * Mp ^ 2 + 2 * Mf) V
      (fun z ↦ p.eval z) f :=
    ⟨hs0.le, hs1, hσ0, hσ, by positivity, hsep, hVle, hH0, hMH⟩
  have hlim := hdata.limit (mul_nonneg hκ0.le hn0.le) hl
  have hA := lintegral_dbar_le hf M hdi hdI
  have hHc : Continuous fun z ↦ p.eval z - f z := p.continuous.sub hf.continuous
  have hH := mul_lintegral_sphere_le (n := n) (κ := κ₀ * n)
    (H := fun z ↦ p.eval z - f z) (G := fun z ↦
      ‖p.eval z - f z‖ ^ 2 * Real.exp (s * V z) / (1 + ‖z‖ ^ 2) ^ (n + 2)) hHc
    ((Λ.finite_toSet.countable.ae_notMem volume).mono fun z hz ↦
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp (mul_nonneg hs0.le (hV0 z hz)))) (by positivity)) (hlim.trans hA)
  have hiH := integrable_sphere_div hHc ⟨_, hMH⟩
  have hif := integrable_sphere_div hf.continuous ⟨Mf, hMf⟩
  have hip := integrable_sphere_div (n := n) p.continuous ⟨Mp ^ 2, fun z ↦ by
    rw [← hpn]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMp z) 2⟩
  have hIH : κ₀ * n * ∫ z, ‖p.eval z - f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
      2 * Real.exp M * (C₀ * S) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hiH (ae_of_all _ fun z ↦ by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hκ0.le hn0.le), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hH
    refine hH.trans_eq ?_
    field_simp
  have h1 : normSq n p ≤ 2 * (∫ z, ‖p.eval z - f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure) +
      2 * ∫ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure := by
    rw [normSq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiH.const_mul 2) (hif.const_mul 2)]
    refine integral_mono hip ((hiH.const_mul 2).add (hif.const_mul 2)) fun z ↦ ?_
    exact norm_sq_div_le_sub (p.eval z) (f z)
  have h2 : ∫ z, ‖p.eval z - f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
      2 * Real.exp M * (C₀ * S) / (κ₀ * n) := by
    rw [le_div_iff₀' (mul_pos hκ0 hn0)]
    exact hIH
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two)
    (mul_le_mul_of_nonneg_left hfI zero_le_two)).trans_eq ?_)
  field_simp
  ring

/-- One generation of separated points with many points in the discs of radius `R / √n`. -/
theorem exists_isSamplingAt_of_le_lowerDiscrepancy {ε R q : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) →
        ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (R / √n) → IsSamplingAt C n Λ := by
  obtain ⟨C₀, hC₀, hint⟩ := exists_smooth_interpolant hε
  obtain ⟨B, hB, hbes⟩ := exists_isBesselAt_of_separated hε
  set C₁ : ℝ := 4 * Real.exp ((3 * q + 1) / (4 * q) *
    ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * Real.log (max 1 (32 * q * R ^ 2 / ε ^ 2)))) * C₀ /
      ((q - 1) / (2 * (q + 1))) + 2 * C₀
  refine ⟨max C₁ (2 * B), lt_max_of_lt_right (by positivity), max 1 ⌈2 * q * R ^ 2⌉₊,
    le_max_left _ _, fun n hn Λ hsep hlow ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnR : 2 * q * R ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  intro p hp
  set S : ℝ := ∑ z ∈ Λ, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ ↦ by positivity
  constructor
  · have hF : IsSection n fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ) := ⟨p, hp, fun _ ↦ rfl⟩
    have hpn : ∀ z : ℂ, ‖p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)‖ ^ 2 =
        ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := fun z ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, ← pow_mul,
        mul_comm n, pow_mul, Real.sq_sqrt (by positivity)]
    have h1 := hbes n hn1 Λ hsep _ hF
    simp only [hpn] at h1
    rw [← hS, ← normSq] at h1
    have h2 : 0 ≤ normSq n p := integral_nonneg fun z ↦ by positivity
    have h3 : S ≤ max C₁ (2 * B) * n * normSq n p := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C₁ (2 * B)) hn0.le)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    have hC : 0 < max C₁ (2 * B) := lt_max_of_lt_right (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0, inv_mul_le_iff₀ hC]
    exact h3.trans_eq (by ring)
  · obtain ⟨f, hf, hfv, -, hfM, hfar, hfI, hdi, hdI⟩ :=
      hint n hn1 Λ hsep fun w ↦ p.eval w
    have h1 := integral_norm_sq_le hn1 hε hR hq hC₀ hnR hsep hlow hp hf hfv hfM hfar hS0
      hfI hdi hdI
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hn0.le) hS0)

/-- **Section 2.1**: a uniformly separated family with `D⁻(Z) > 1` is sampling, from some generation
on. (The density says nothing about a finite number of generations.) -/
theorem isSamplingAt_of_one_lt_lowerDensity {Z : ℕ → Finset ℂ} (hs : IsUniformlySeparated Z)
    (h : 1 < lowerDensity Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, IsSamplingAt C n (Z n) := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlySeparated_iff.1 hs
  obtain ⟨c, h1c, hc⟩ := exists_between h
  have hcT : c ≠ ∞ := hc.ne_top
  have hq : 1 < c.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hcT).2 h1c
  obtain ⟨R, hRlim, hR⟩ := ((eventually_lt_of_lt_liminf hc).and (eventually_gt_atTop 0)).exists
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hRlim)
  obtain ⟨C, hC, n₀, hn₀, hmain⟩ :=
    exists_isSamplingAt_of_le_lowerDiscrepancy hε hR hq
  refine ⟨C, hC, max n₀ n₁, hn₀.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  refine hmain n hn0 (Z n) (hsep n (hn₀.trans hn0)) ?_
  rw [ENNReal.ofReal_toReal hcT]
  exact (hn₁ n ((le_max_right _ _).trans hn)).le

end SamplingPolynomials
