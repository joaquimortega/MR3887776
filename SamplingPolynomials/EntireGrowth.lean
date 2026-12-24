/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import AnalysisToolkit.Complex.Polar

/-!
# Entire functions with a weighted `L²` bound are polynomials

An entire function `f` with `∫ |f|² (1 + |z|²)^{-t-1} < ∞` outside a disc is a polynomial of degree
less than `t`.

**Provenance.** `WeightedFekete/Projection.lean` of MR2956927 (same author, Apache-2.0), the
section "Entire functions with a weighted `L²` bound".
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped ComplexConjugate Topology

namespace SamplingPolynomials

/-- Cauchy–Schwarz for the mean value on a circle. -/
private theorem sq_circleAverage_norm_le {f : ℂ → ℂ} (hf : Continuous f) (s : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖) 0 s ^ 2 ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
  have h1 : Continuous fun θ ↦ ‖f (circleMap 0 s θ)‖ := by fun_prop
  have h2 : Continuous fun θ ↦ ‖f (circleMap 0 s θ)‖ ^ 2 := by fun_prop
  simp only [Real.circleAverage_eq_intervalAverage]
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_set_average_le (continuous_pow 2).continuousOn
    isClosed_univ (by simp [Real.pi_pos]) (by simp [ENNReal.mul_eq_top])
    (ae_of_all _ fun _ ↦ mem_univ _)
    h1.integrableOn_uIoc h2.integrableOn_uIoc

/-- The `k`-th Taylor coefficient is controlled by the quadratic mean on a circle. -/
private theorem sq_coeff_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) {s : ℝ}
    (hs : 0 < s) : ‖cauchyPowerSeries f 0 1 k‖ ^ 2 * s ^ (2 * k) ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
  have h1 := (hf.hasFPowerSeriesOnBall 0 (R := 1) one_pos).hasFPowerSeriesAt
  have h2 := (hf.hasFPowerSeriesOnBall 0 (R := s.toNNReal)
    (Real.toNNReal_pos.2 hs)).hasFPowerSeriesAt
  rw [Real.coe_toNNReal _ hs.le, NNReal.coe_one] at *
  have e := h1.eq_formalMultilinearSeries h2
  have h3 := norm_cauchyPowerSeries_le f 0 s k
  rw [← e, abs_of_pos hs] at h3
  change _ ≤ Real.circleAverage (fun z ↦ ‖f z‖) 0 s * s⁻¹ ^ k at h3
  have h4 : ‖cauchyPowerSeries f 0 1 k‖ * s ^ k ≤ Real.circleAverage (fun z ↦ ‖f z‖) 0 s := by
    rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs k)] at h3
  have h5 := (pow_le_pow_left₀ (by positivity) h4 2).trans
    (sq_circleAverage_norm_le hf.continuous s)
  rwa [mul_pow, ← pow_mul, mul_comm k] at h5

/-- A radial lower bound for the weight. -/
private theorem min_mul_rpow_le {t s : ℝ} (hs : 1 ≤ s) :
    min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1) ≤ (1 + s ^ 2) ^ (-t - 1) := by
  have hs2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
  rcases le_total (-t - 1) 0 with h | h
  · calc min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)
        ≤ (2 : ℝ) ^ (-t - 1) * (s ^ 2) ^ (-t - 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (2 * s ^ 2) ^ (-t - 1) := (Real.mul_rpow zero_le_two (by positivity)).symm
      _ ≤ (1 + s ^ 2) ^ (-t - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h
  · calc min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)
        ≤ 1 * (s ^ 2) ^ (-t - 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 + s ^ 2) ^ (-t - 1) := by
          rw [one_mul]
          exact Real.rpow_le_rpow (by positivity) (by linarith) h

/-- The Taylor coefficients of order `≥ t` vanish. -/
private theorem coeff_eq_zero_of_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t R : ℝ}
    (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ)
    {k : ℕ} (hk : t ≤ k) : cauchyPowerSeries f 0 1 k = 0 := by
  by_contra h0
  set F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1) with hFdef
  have hFc : Continuous F := by
    have := hf.continuous
    refine (this.norm.pow 2).mul (Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl ?_)
    positivity
  have hF0 (z) : 0 ≤ F z := by positivity
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set c := ‖cauchyPowerSeries f 0 1 k‖ ^ 2 * min 1 ((2 : ℝ) ^ (-t - 1)) with hc
  have hc0 : 0 < c :=
    mul_pos (pow_pos (norm_pos_iff.2 h0) 2) (lt_min one_pos (by positivity))
  have havg (s : ℝ) (hs : R' ≤ s) : c * s⁻¹ ^ 2 ≤ Real.circleAverage F 0 s := by
    have hs1 : 1 ≤ s := hR'1.trans hs
    have hs0 : 0 < s := one_pos.trans_le hs1
    have e : Real.circleAverage F 0 s =
        (1 + s ^ 2) ^ (-t - 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 s := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at hz
      simp [hFdef, hz, mul_comm]
    have hpow : s⁻¹ ^ 2 ≤ s ^ (2 * k) * (s ^ 2) ^ (-t - 1) := by
      rw [← Real.rpow_natCast s (2 * k), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
        ← Real.rpow_add hs0, inv_pow, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le]
      refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
      push_cast
      linarith
    rw [e]
    calc c * s⁻¹ ^ 2 ≤ c * (s ^ (2 * k) * (s ^ 2) ^ (-t - 1)) :=
          mul_le_mul_of_nonneg_left hpow hc0.le
      _ = (min 1 ((2 : ℝ) ^ (-t - 1)) * (s ^ 2) ^ (-t - 1)) *
          (‖cauchyPowerSeries f 0 1 k‖ ^ 2 * s ^ (2 * k)) := by rw [hc]; ring
      _ ≤ _ := mul_le_mul (min_mul_rpow_le hs1) (sq_coeff_le_circleAverage hf k hs0)
          (by positivity) (by positivity)
  -- the integrals over large discs are bounded
  set M := (∫ z in closedBall 0 R', F z) + ∫ z in (closedBall 0 R)ᶜ, F z
  have hbound (T : ℝ) : ∫ z in ball 0 T, F z ≤ M := by
    have hi1 : IntegrableOn F (closedBall 0 R') :=
      hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hsub : ball (0 : ℂ) T ⊆ closedBall 0 R' ∪ ball 0 T \ closedBall 0 R' := by
      rw [union_sdiff_self]; exact subset_union_right
    have hsub2 : ball (0 : ℂ) T \ closedBall 0 R' ⊆ (closedBall 0 R)ᶜ := fun z hz hz' ↦
      hz.2 (closedBall_subset_closedBall (le_max_left _ _) hz')
    have hi2 : IntegrableOn F (ball 0 T \ closedBall 0 R') := h.mono_set hsub2
    refine (setIntegral_mono_set (hi1.union hi2) (.of_forall hF0) (.of_forall hsub)).trans ?_
    rw [setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_closedBall) hi1 hi2]
    exact add_le_add le_rfl (setIntegral_mono_set h (.of_forall hF0) (.of_forall hsub2))
  -- but they grow logarithmically
  have hlow (T : ℝ) (hT : R' ≤ T) : 2 * Real.pi * c * Real.log (T / R') ≤ M := by
    have hR'0 : 0 < R' := one_pos.trans_le hR'1
    have hT0 : 0 ≤ T := hR'0.le.trans hT
    refine le_trans ?_ (hbound T)
    rw [setIntegral_ball_eq_intervalIntegral_circleAverage 0 hT0
      ((hFc.continuousOn.integrableOn_compact (isCompact_closedBall 0 T)).mono_set
        ball_subset_closedBall)]
    have hg : Continuous fun s ↦ (2 * Real.pi * s) • Real.circleAverage F 0 s :=
      (continuous_const.mul continuous_id).smul (Real.Continuous.circleAverage (c := 0) hFc)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R')
      (hg.intervalIntegrable R' T)]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hR'0.le fun s hs ↦ ?_) ?_
    · exact smul_nonneg (mul_nonneg Real.two_pi_pos.le hs.1)
        (Real.circleAverage_nonneg_of_nonneg fun z _ ↦ hF0 z)
    rw [← integral_inv_of_pos hR'0 (hR'0.trans_le hT), ← intervalIntegral.integral_const_mul]
    have h0T : (0 : ℝ) ∉ uIcc R' T := by
      rw [uIcc_of_le hT]; exact fun h ↦ hR'0.not_ge h.1
    refine intervalIntegral.integral_mono_on hT
      ((intervalIntegral.intervalIntegrable_inv (fun s hs h ↦ h0T (h ▸ hs))
        continuousOn_id).const_mul _) (hg.intervalIntegrable _ _) fun s hs ↦ ?_
    have hs0 : 0 < s := hR'0.trans_le hs.1
    calc 2 * Real.pi * c * s⁻¹ = (2 * Real.pi * s) • (c * s⁻¹ ^ 2) := by
          rw [smul_eq_mul]; field_simp
      _ ≤ _ := smul_le_smul_of_nonneg_left (havg s hs.1) (by positivity)
  have hR'0 : 0 < R' := one_pos.trans_le hR'1
  have hlim : Tendsto (fun T ↦ 2 * Real.pi * c * Real.log (T / R')) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hR'0)).const_mul_atTop
      (by positivity)
  obtain ⟨T, hT1, hT2⟩ :=
    ((hlim.eventually_gt_atTop M).and (eventually_ge_atTop R')).exists
  exact (hlow T hT2).not_gt hT1

/-- An entire function with `∫_{|z| > R} |f|² (1 + |z|²)^{-t-1} < ∞` is a polynomial of degree
`< t`; if `t ≤ 0` it is `0`. -/
theorem exists_polynomial_of_integrableOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t R : ℝ}
    (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-t - 1)) (closedBall 0 R)ᶜ) :
    ∃ p ∈ Polynomial.degreeLT ℂ ⌈t⌉₊, ∀ z, f z = p.eval z := by
  set a := fun k ↦ (cauchyPowerSeries f 0 1).coeff k with ha
  set p : Polynomial ℂ := ∑ k ∈ Finset.range ⌈t⌉₊, Polynomial.C (a k) * Polynomial.X ^ k with hp
  refine ⟨p, Polynomial.mem_degreeLT.2 ?_, fun z ↦ ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    exact fun k hk ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  have hs := (hf.hasFPowerSeriesOnBall 0 (R := 1) one_pos).hasSum (y := z) (by simp)
  rw [zero_add, NNReal.coe_one] at hs
  have hterm (k : ℕ) : (cauchyPowerSeries f 0 1 k fun _ ↦ z) = z ^ k * a k := by
    rw [ha, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  have h0 (k : ℕ) (hk : k ∉ Finset.range ⌈t⌉₊) : z ^ k * a k = 0 := by
    have hk' : t ≤ k := Nat.ceil_le.1 (not_lt.1 fun h' ↦ hk (Finset.mem_range.2 h'))
    have := coeff_eq_zero_of_integrableOn hf h hk'
    rw [← hterm, this, zero_apply]
  simp only [hterm] at hs
  rw [hs.unique (hasSum_sum_of_ne_finset_zero h0), hp, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

end SamplingPolynomials
