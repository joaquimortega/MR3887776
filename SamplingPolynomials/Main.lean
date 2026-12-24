/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Strict
public import SamplingPolynomials.Transport

/-!
# Proposition 2.2 and Theorem 2.1

The proof of Section 2: transport plans built with the dual basis and the dual frame. The version
with `δ = 0` holds for all `n ≥ 1`; the strict one, with `δ > 0`, for `n` large (it is false for
small `n`: see `NOTEBOOK.md`). See `blueprint/G_main.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-- The measure `m⁻¹ ∑ δ_z` over `m > 0` points is a probability measure. -/
theorem isProbabilityMeasure_pointMeasure {X : Type*} [MeasurableSpace X] {Λ : Finset X}
    (hΛ : Λ.Nonempty) : IsProbabilityMeasure (pointMeasure Λ.card Λ) := ⟨by
  have hm0 : (Λ.card : ℝ≥0∞) ≠ 0 := by simpa using hΛ.ne_empty
  simp [pointMeasure, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)]⟩

private theorem continuous_coherentVector (n : ℕ) : Continuous (coherentVector n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_)
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- The normalized kernel `κ_z = Φₙ(z) / √(n + 1)`. -/
private noncomputable def unitVector (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  ((√(n + 1) : ℝ) : ℂ)⁻¹ • coherentVector n z

private theorem norm_sq_inv_sqrt (n : ℕ) : ‖((√(n + 1) : ℝ) : ℂ)⁻¹‖ ^ 2 = (n + 1 : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]

/-- The norm of a combination of normalized kernels. -/
private theorem norm_sq_sum_unitVector (n : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    ‖∑ w ∈ Λ, a w • unitVector n w‖ ^ 2 =
      (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 : ∑ w ∈ Λ, a w • unitVector n w =
      ((√(n + 1) : ℝ) : ℂ)⁻¹ • ∑ w ∈ Λ, a w • coherentVector n w := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _
  have h2 : ∀ z, ‖inner ℂ (coherentVector n z) (∑ w ∈ Λ, a w • coherentVector n w)‖ ^ 2 =
      (n + 1) ^ 2 * ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 := fun z ↦ by
    have : inner ℂ (coherentVector n z) (∑ w ∈ Λ, a w • coherentVector n w) =
        (n + 1 : ℂ) * ∑ w ∈ Λ, a w * coh z w ^ n := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [inner_smul_right, inner_coherentVector, mul_left_comm]
    have hn : ‖(n + 1 : ℂ)‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    rw [this, norm_mul, mul_pow, hn]
  rw [h1, norm_smul, mul_pow, norm_sq_inv_sqrt,
    ← (isCoherent_coherentVector n).integral_norm_sq]
  simp only [h2]
  rw [integral_const_mul, sq, ← mul_assoc, inv_mul_cancel_left₀ hN]

/-- The cost of the plans built with vectors `g` of norm at most `A^{-1/2}`, by (2.3). -/
private theorem sum_cost_le {n : ℕ} {Λ : Finset ℂ} {A : ℝ}
    {g : Λ → EuclideanSpace ℂ (Fin (n + 1))} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) :
    ∑ i : Λ, ∫ y, chord i y * ‖inner ℂ (g i) (coherentVector n y) *
        inner ℂ (coherentVector n y) (unitVector n i)‖ ∂sphereMeasure ≤
      √(Λ.card / A) * √(Λ.card / (n + 2)) := by
  refine ((isCoherent_coherentVector n).sum_integral_cost_le (x := fun i : Λ ↦ (i : ℂ)) hg
    (d := chord) (fun x ↦ (continuous_chord.comp (.prodMk_right x)).measurable)
    chord_nonneg chord_le_one).trans (le_of_eq ?_)
  have h : ∀ z : ℂ, ∫ y, chord z y ^ 2 *
      ‖inner ℂ (coherentVector n y) (coherentVector n z)‖ ^ 2 / (n + 1) ∂sphereMeasure =
        (1 : ℝ) / (n + 2) := fun z ↦ by
    have h1 : ∀ y, chord z y ^ 2 * ‖inner ℂ (coherentVector n y) (coherentVector n z)‖ ^ 2 /
        (n + 1) = (n + 1) * (‖coh y z‖ ^ (2 * n) * chord y z ^ 2) := fun y ↦ by
      have hn : ‖(n + 1 : ℂ)‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
      rw [inner_coherentVector, norm_mul, norm_pow, hn, chord_comm, pow_mul']
      field_simp
    simp only [h1]
    rw [integral_const_mul, integral_norm_coh_pow_mul_chord_sq]
    field_simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]

/-- The cost of a plan `w` which is `c` times the product of the two functions. -/
private theorem sum_cost_plan_le {n : ℕ} {Λ : Finset ℂ} {A : ℝ}
    {g : Λ → EuclideanSpace ℂ (Fin (n + 1))} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹)
    {w : ℂ → ℂ → ℂ} {c : ℂ}
    (hw : ∀ i : Λ, w i = fun y ↦ c * (inner ℂ (g i) (coherentVector n y) *
      inner ℂ (coherentVector n y) (unitVector n i))) :
    ∑ a ∈ Λ, ∫ y, chord a y * ‖w a y‖ ∂sphereMeasure ≤
      ‖c‖ * (√(Λ.card / A) * √(Λ.card / (n + 2))) := by
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sum_cost_le hg) (norm_nonneg c))
  rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [hw]
  rw [norm_mul, mul_left_comm]

/-- The terms of the plans are continuous. -/
private theorem continuous_plan (n : ℕ) (g v : EuclideanSpace ℂ (Fin (n + 1))) (c : ℂ) :
    Continuous fun y ↦
      c * (inner ℂ g (coherentVector n y) * inner ℂ (coherentVector n y) v) :=
  continuous_const.mul ((continuous_const.inner (continuous_coherentVector n)).mul
    ((continuous_coherentVector n).inner continuous_const))

private theorem integrable_plan (n : ℕ) (g v : EuclideanSpace ℂ (Fin (n + 1))) (c : ℂ) :
    Integrable (fun y ↦
      c * (inner ℂ g (coherentVector n y) * inner ℂ (coherentVector n y) v)) sphereMeasure := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y, ‖coherentVector n y‖ ≤ M := ⟨√(n + 1), fun y ↦
    Real.le_sqrt_of_sq_le ((isCoherent_coherentVector n).norm_sq y).le⟩
  refine Integrable.of_bound (continuous_plan n g v c).aestronglyMeasurable
    (‖c‖ * ((‖g‖ * M) * (M * ‖v‖))) (ae_of_all _ fun y ↦ ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y)
  rw [norm_mul, norm_mul]
  gcongr
  · exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM y)
  · exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM y)

private theorem integral_plan (n : ℕ) (g v : EuclideanSpace ℂ (Fin (n + 1))) (c : ℂ) :
    ∫ y, c * (inner ℂ g (coherentVector n y) * inner ℂ (coherentVector n y) v) ∂sphereMeasure =
      c * inner ℂ g v := by
  rw [integral_const_mul, (isCoherent_coherentVector n).integral_eq]

/-- The transport estimate from the lower frame inequality of the kernels alone (p. 379). -/
private theorem transport_of_frame {n : ℕ} {Λ : Finset ℂ} {L : ℝ} (hL : 0 < L)
    (h : ∀ F, IsSection n F → L * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2) :
    ∃ c : ℂ → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1) ∧
      IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
        wasserstein chord (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
          sphereMeasure ≤
            ENNReal.ofReal (Λ.card / (n + 1) * √((L / (n + 1))⁻¹ / (n + 2))) := by
  classical
  have hN : (0 : ℝ) < n + 1 := by positivity
  set A : ℝ := L / (n + 1) with hAdef
  have hA : 0 < A := by positivity
  have hfr : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      A * ‖u‖ ^ 2 ≤ ∑ i : Λ, ‖inner ℂ (unitVector n i) u‖ ^ 2 := fun u ↦ by
    have h1 := h _ (isSection_iff_exists_inner.2 ⟨u, fun _ ↦ rfl⟩)
    rw [(isCoherent_coherentVector n).integral_norm_sq] at h1
    simp only [unitVector, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, norm_sq_inv_sqrt]
    rw [← Finset.mul_sum, Finset.sum_coe_sort Λ fun z ↦ ‖inner ℂ (coherentVector n z) u‖ ^ 2,
      le_inv_mul_iff₀ hN, hAdef, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
    exact h1
  obtain ⟨g, c, hg, hgc, hc, hsum⟩ := (isCoherent_coherentVector n).exists_plan_of_frame
    (x := fun i : Λ ↦ (i : ℂ)) hA hfr
  set c' : ℂ → ℝ := fun z ↦ if h : z ∈ Λ then c ⟨z, h⟩ else 0 with hc'
  have hcc : ∀ i : Λ, c' i = c i := fun i ↦ by simp [hc']
  have hc'0 : ∀ z ∈ Λ, 0 ≤ c' z ∧ c' z ≤ 1 := fun z hz ↦ by
    rw [hcc ⟨z, hz⟩]
    exact hc _
  set w : ℂ → ℂ → ℂ := fun a y ↦ if h : a ∈ Λ then (n + 1 : ℂ)⁻¹ *
      (inner ℂ (g ⟨a, h⟩) (coherentVector n y) *
        inner ℂ (coherentVector n y) (unitVector n a)) else 0 with hw
  have hwi : ∀ i : Λ, w i = fun y ↦ (n + 1 : ℂ)⁻¹ * (inner ℂ (g i) (coherentVector n y) *
      inner ℂ (coherentVector n y) (unitVector n i)) := fun i ↦ by
    funext y
    simp [hw]
  have hint : ∀ a ∈ Λ, Integrable (w a) sphereMeasure := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩]
    exact integrable_plan _ _ _ _
  have hwint : ∀ a ∈ Λ, ∫ y, w a y ∂sphereMeasure = ((c' a / (n + 1) : ℝ) : ℂ) := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩, integral_plan, unitVector, hgc, hcc ⟨a, ha⟩]
    push_cast
    ring
  have hwsum : ∀ y, ∑ a ∈ Λ, w a y = 1 := fun y ↦ by
    have hN' : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [← Finset.sum_coe_sort]
    simp only [hwi, unitVector]
    rw [← Finset.mul_sum, hsum y]
    push_cast
    exact inv_mul_cancel₀ hN'
  have htot : ∑ a ∈ Λ, c' a / (n + 1) = 1 := by
    have h : ∫ y, ∑ a ∈ Λ, w a y ∂sphereMeasure = 1 := by simp [hwsum]
    rw [integral_finsetSum _ hint, Finset.sum_congr rfl hwint] at h
    exact_mod_cast h
  have h0 : ∀ a ∈ Λ, 0 ≤ c' a / (n + 1) := fun a ha ↦ div_nonneg (hc'0 a ha).1 hN.le
  have hprob : IsProbabilityMeasure
      (∑ z ∈ Λ, ENNReal.ofReal (c' z / (n + 1)) • Measure.dirac z) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg h0, htot, ENNReal.ofReal_one]
  refine ⟨c', hc'0, hprob, (wasserstein_chord_le_of_plan (V := sphereMeasure) (F := Λ) (w := w)
    hint (fun f hf ⟨M, hM⟩ ↦ ?_) (fun f _ _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [integral_finsetSum_measure fun z _ ↦ (Integrable.of_bound hf.aestronglyMeasurable M
        (ae_of_all _ hM)).smul_measure ENNReal.ofReal_ne_top, Complex.re_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hwint a ha, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 a ha),
      smul_eq_mul, Complex.re_mul_ofReal, Complex.ofReal_re, mul_comm]
  · simp only [hwsum, mul_one]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  refine (sum_cost_plan_le hg hwi).trans_eq ?_
  have hc1 : ‖(n + 1 : ℂ)⁻¹‖ = (n + 1 : ℝ)⁻¹ := by
    rw [norm_inv]
    exact_mod_cast congrArg (·⁻¹) (Complex.norm_natCast (n + 1))
  have hs : √(Λ.card / A) * √(Λ.card / (n + 2)) = Λ.card * √(A⁻¹ / (n + 2)) := by
    rw [← Real.sqrt_mul (by positivity), show (Λ.card : ℝ) / A * (Λ.card / (n + 2)) =
      (Λ.card : ℝ) ^ 2 * (A⁻¹ / (n + 2)) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hc1, hs]
  ring

/-- The transport estimate from the lower Riesz inequality of the kernels alone (p. 377–378). -/
private theorem transport_of_riesz {n : ℕ} {Λ : Finset ℂ} (hne : Λ.Nonempty) {A : ℝ} (hA : 0 < A)
    (h : ∀ a : ℂ → ℂ, A * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure) :
    ∃ β : Measure ℂ, IsProbabilityMeasure β ∧
      (Λ.card : ℝ≥0∞) • β ≤ ((n + 1 : ℕ) : ℝ≥0∞) • sphereMeasure ∧
        wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal √(A⁻¹ / (n + 2)) := by
  classical
  have hm : (0 : ℝ) < Λ.card := by exact_mod_cast hne.card_pos
  have hriesz : ∀ a : Λ → ℂ,
      A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i : Λ, a i • unitVector n i‖ ^ 2 := fun a ↦ by
    set a' : ℂ → ℂ := fun z ↦ if h : z ∈ Λ then a ⟨z, h⟩ else 0 with ha'
    have haa : ∀ i : Λ, a' i = a i := fun i ↦ by simp [ha']
    have h1 : ∑ i, ‖a i‖ ^ 2 = ∑ w ∈ Λ, ‖a' w‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ fun w ↦ ‖a' w‖ ^ 2]
      simp only [haa]
    have h2 : ∑ i : Λ, a i • unitVector n i = ∑ w ∈ Λ, a' w • unitVector n w := by
      rw [← Finset.sum_coe_sort Λ fun w ↦ a' w • unitVector n w]
      simp only [haa]
    rw [h1, h2, norm_sq_sum_unitVector]
    exact h a'
  obtain ⟨g, q, hg, hgk, hq, hsum⟩ := (isCoherent_coherentVector n).exists_plan_of_riesz
    (x := fun i : Λ ↦ (i : ℂ)) hA hriesz
  set w : ℂ → ℂ → ℂ := fun a y ↦ if h : a ∈ Λ then (Λ.card : ℂ)⁻¹ *
      (inner ℂ (g ⟨a, h⟩) (coherentVector n y) *
        inner ℂ (coherentVector n y) (unitVector n a)) else 0 with hw
  have hwi : ∀ i : Λ, w i = fun y ↦ (Λ.card : ℂ)⁻¹ * (inner ℂ (g i) (coherentVector n y) *
      inner ℂ (coherentVector n y) (unitVector n i)) := fun i ↦ by
    funext y
    simp [hw]
  have hint : ∀ a ∈ Λ, Integrable (w a) sphereMeasure := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩]
    exact integrable_plan _ _ _ _
  have hwint : ∀ a ∈ Λ, ∫ y, w a y ∂sphereMeasure = (((Λ.card : ℝ)⁻¹ : ℝ) : ℂ) := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩, integral_plan, unitVector, hgk]
    push_cast
    ring
  have hwsum : ∀ y, ∑ a ∈ Λ, w a y = ((q y / Λ.card : ℝ) : ℂ) := fun y ↦ by
    rw [← Finset.sum_coe_sort]
    simp only [hwi, unitVector]
    rw [← Finset.mul_sum, hsum y]
    push_cast
    ring
  have hqc : Continuous fun y ↦ q y / Λ.card := by
    have : (fun y ↦ q y / Λ.card) = fun y ↦ (∑ a ∈ Λ, w a y).re :=
      funext fun y ↦ by rw [hwsum, Complex.ofReal_re]
    rw [this]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a ha ↦ ?_)
    rw [hwi ⟨a, ha⟩]
    exact continuous_plan _ _ _ _
  have hq0 : ∀ y, 0 ≤ q y / Λ.card := fun y ↦ div_nonneg (hq y).1 hm.le
  have hqi : Integrable (fun y ↦ q y / Λ.card) sphereMeasure := by
    refine Integrable.of_bound hqc.aestronglyMeasurable ((n + 1) / Λ.card) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hq0 y)]
    exact div_le_div_of_nonneg_right (hq y).2 hm.le
  have htot : ∫ y, q y / Λ.card ∂sphereMeasure = 1 := by
    have h : ∫ y, ∑ a ∈ Λ, w a y ∂sphereMeasure = 1 := by
      rw [integral_finsetSum _ hint, Finset.sum_congr rfl hwint, Finset.sum_const, nsmul_eq_mul]
      exact_mod_cast mul_inv_cancel₀ hm.ne'
    simp only [hwsum] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  set β := sphereMeasure.withDensity fun y ↦ ENNReal.ofReal (q y / Λ.card) with hβ
  have hβp : IsProbabilityMeasure β := by
    refine ⟨?_⟩
    rw [hβ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq0), htot, ENNReal.ofReal_one]
  have hpm := isProbabilityMeasure_pointMeasure hne
  refine ⟨β, hβp, ?_, (wasserstein_chord_le_of_plan (V := sphereMeasure) (F := Λ) (w := w)
    hint (fun f hf ⟨M, hM⟩ ↦ ?_) (fun f _ _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [hβ, ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _), ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun y ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ hm.ne']
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (hq y).2)
  · rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure fun z _ ↦
        Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM), Complex.re_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hwint a ha, integral_dirac, Complex.re_mul_ofReal, Complex.ofReal_re, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, mul_comm]
  · have hqm : Measurable fun y ↦ ENNReal.ofReal (q y / Λ.card) :=
      ENNReal.measurable_ofReal.comp hqc.measurable
    simp only [hwsum, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re, hβ,
      integral_withDensity_eq_integral_toReal_smul hqm (ae_of_all _ fun _ ↦
        ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hq0 y), smul_eq_mul, mul_comm]
  refine (sum_cost_plan_le hg hwi).trans_eq ?_
  have hs : √(Λ.card / A) * √(Λ.card / (n + 2)) = Λ.card * √(A⁻¹ / (n + 2)) := by
    rw [← Real.sqrt_mul (by positivity), show (Λ.card : ℝ) / A * (Λ.card / (n + 2)) =
      (Λ.card : ℝ) ^ 2 * (A⁻¹ / (n + 2)) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [norm_inv, Complex.norm_natCast, hs, inv_mul_cancel_left₀ hm.ne']

/-- The lower Riesz inequality of an interpolating set. -/
private theorem riesz_of_isInterpolatingAt {C : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (h : IsInterpolatingAt C n Λ) (a : ℂ → ℂ) :
    C⁻¹ * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
      (n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (isInterpolatingAt_iff.1 h a).1
  rw [div_mul_eq_mul_div, div_le_iff₀ hn0] at h1
  refine h1.trans ?_
  rw [mul_comm]
  gcongr
  linarith

/-- The frame inequality of a sampling set. -/
private theorem frame_of_isSamplingAt {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (h : IsSamplingAt C n Λ) (F : ℂ → ℂ) (hF : IsSection n F) :
    n / C * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (isSamplingAt_iff.1 h F hF).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm, mul_comm (∑ z ∈ Λ, _)]
  exact h1

/-- A sampling set has at most `C n` points: the trace of the left inequality. -/
private theorem card_le_of_isSamplingAt {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (h : IsSamplingAt C n Λ) : (Λ.card : ℝ) ≤ C * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n + 1 := by positivity
  set e := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  have h1 : ∀ k, ∑ z ∈ Λ, ‖inner ℂ (coherentVector n z) (e k)‖ ^ 2 ≤ C * n := fun k ↦ by
    have h2 := (isSamplingAt_iff.1 h _ (isSection_iff_exists_inner.2
      ⟨e k, fun _ ↦ rfl⟩)).1
    rw [(isCoherent_coherentVector n).integral_norm_sq, e.orthonormal.norm_eq_one, one_pow,
      div_mul_eq_mul_div, div_le_one hn0, inv_mul_le_iff₀ hC] at h2
    exact h2
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h1 k
  rw [Finset.sum_comm] at h3
  simp only [e.sum_sq_norm_inner_left, (isCoherent_coherentVector n).norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  exact le_of_mul_le_mul_right (h3.trans_eq (mul_comm _ _)) hN

/-- The weak form (`δ = 0`) of Proposition 2.2 for interpolation, with all the constants. -/
theorem proposition2_2_interpolation_weak {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {Λ : Finset ℂ} (hΛ : Λ.Nonempty) (h : IsInterpolatingAt C n Λ) :
    ∃ β : Measure ℂ, IsProbabilityMeasure β ∧
      (Λ.card : ℝ≥0∞) • β ≤ ((n + 1 : ℕ) : ℝ≥0∞) • sphereMeasure ∧
        wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal √(C / (n + 2)) := by
  have h1 := transport_of_riesz (n := n) hΛ (inv_pos.2 hC) (riesz_of_isInterpolatingAt hn h)
  rwa [inv_inv] at h1

/-- The weak form (`δ = 0`) of Proposition 2.2 for sampling, with all the constants. -/
theorem proposition2_2_sampling_weak {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ}
    (h : IsSamplingAt C n Λ) :
    ∃ c : ℂ → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1) ∧
      IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
        wasserstein chord (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
          sphereMeasure ≤ ENNReal.ofReal (C ^ 2 / √(n + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hm := card_le_of_isSamplingAt hC hn h
  have hC1 : 1 ≤ C := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ Λ.card := by exact_mod_cast h.le_card
    push_cast at h1
    nlinarith
  obtain ⟨c, hc, hp, hW⟩ := transport_of_frame (div_pos hn0 hC) (frame_of_isSamplingAt hC hn h)
  refine ⟨c, hc, hp, hW.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  set t : ℝ := n / (n + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hN).2 (by linarith)
  have h1 : (n / C / (n + 1 : ℝ))⁻¹ = C / t := by
    rw [ht]
    field_simp
  have h2 : (Λ.card : ℝ) / (n + 1) ≤ C * t := by
    rw [ht, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hm hN.le
  have h3 : √C ≤ C := Real.sqrt_le_iff.2 ⟨hC.le, by nlinarith⟩
  have h4 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ ht0.le]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  have h5 : C * t * (√C / √t / √(n + 2)) = C * (√C * √t) / √(n + 2) := by
    have h6 : t * (√C / √t) = √C * √t := by
      rw [mul_div_left_comm, Real.div_sqrt]
    rw [← mul_div_assoc, mul_assoc, h6]
  rw [h5, sq]
  gcongr
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h4).trans h3

/-- The strict form of Proposition 2.2 for interpolation, uniform in the sets of points. -/
theorem exists_transport_of_isInterpolatingAt {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      Λ.Nonempty → IsInterpolatingAt C n Λ → ∃ β : Measure ℂ, IsProbabilityMeasure β ∧
        (Λ.card : ℝ≥0∞) • β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
          wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal (C' / √n) := by
  obtain ⟨ε, hε, hε2, H⟩ := exists_riesz_shift (inv_pos.2 hC) (by positivity : 0 < 2 * C)
  refine ⟨ε / 2, by positivity, by linarith, √(8 * C), by positivity, max 1 ⌈4 / ε⌉₊,
    le_max_left _ _, fun n hn Λ hne h ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hεn : 4 ≤ ε * n := by
    have h1 : 4 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀' hε] at h1
  set k := ⌊ε * n⌋₊
  have hk1 : (k : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hk2 : ε * n < k + 1 := Nat.lt_floor_add_one _
  have hk3 : (k : ℝ) ≤ n / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hε2 hn0.le]
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hr := H n k hk1 Λ (h.isBesselAt hC hn1) (riesz_of_isInterpolatingAt hn1 h)
  obtain ⟨β, hβ, hle, hW⟩ := transport_of_riesz hne (by positivity : 0 < C⁻¹ / 4) hr
  have hN : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
  refine ⟨β, hβ, hle.trans ?_, hW.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine Measure.le_iff.2 fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast [hN]
    nlinarith
  · rw [← Real.sqrt_div' _ hn0.le]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_div, div_inv_eq_mul, div_le_div_iff₀ (by positivity) hn0, hN]
    nlinarith

/-- The strict form of Proposition 2.2 for sampling, uniform in the sets of points. -/
theorem exists_transport_of_isSamplingAt {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      IsSamplingAt C n Λ → ∃ c : ℂ → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1 - δ) ∧
        IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein chord (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            sphereMeasure ≤ ENNReal.ofReal (C' / √n) := by
  obtain ⟨ε, hε, hε2, H⟩ := exists_frame_shift (by positivity : 0 < (2 * C)⁻¹) hC
  refine ⟨ε / 4, by positivity, by linarith, C * √(48 * C), by positivity, max 1 ⌈2 / ε⌉₊,
    le_max_left _ _, fun n hn Λ h ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hεn : 2 ≤ ε * n := by
    have h1 : 2 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀' hε] at h1
  set k := ⌊ε * n⌋₊
  have hk1 : (k : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hk2 : ε * n < k + 1 := Nat.lt_floor_add_one _
  have hk3 : (k : ℝ) ≤ n / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hε2 hn0.le]
  have hfr : ∀ F, IsSection n F →
      (2 * C)⁻¹ * (n + 1) * ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ ∑ z ∈ Λ, ‖F z‖ ^ 2 := fun F hF ↦ by
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ ↦ sq_nonneg _)) (frame_of_isSamplingAt hC hn1 h F hF)
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hC]
    nlinarith [mul_le_mul_of_nonneg_left hn1' hC.le]
  have hF := H n k hk1 Λ (h.isBesselAt hC hn1) hfr
  have hL : 0 < (2 * C)⁻¹ / 16 * (n + 1) := by positivity
  obtain ⟨c, hc, hp, hW⟩ := transport_of_frame hL hF
  have hN : (((n + k : ℕ) : ℝ)) = n + k := Nat.cast_add _ _
  have hN1 : (0 : ℝ) < (n + k : ℕ) + 1 := by positivity
  set c' : ℂ → ℝ := fun z ↦ c z * ((n + 1) / ((n + k : ℕ) + 1)) with hc'
  have e : ∑ z ∈ Λ, ENNReal.ofReal (c' z / (n + 1)) • Measure.dirac z =
      ∑ z ∈ Λ, ENNReal.ofReal (c z / ((n + k : ℕ) + 1)) • Measure.dirac z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 2
    simp only [hc']
    field_simp
  rw [← e] at hp hW
  refine ⟨c', fun z hz ↦ ⟨mul_nonneg (hc z hz).1 (by positivity), ?_⟩, hp,
    hW.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine (mul_le_of_le_one_left (by positivity) (hc z hz).2).trans ?_
    rw [div_le_iff₀ hN1, hN]
    have h1 : n * (1 + ε) ≤ (n + k : ℝ) + 1 := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by linarith))
    have h2 : 1 ≤ 1 + 3 * ε / 4 - ε ^ 2 / 4 - ε / 2 := by nlinarith
    nlinarith
  · have hm : (Λ.card : ℝ) / ((n + k : ℕ) + 1) ≤ C := by
      rw [div_le_iff₀ hN1, hN]
      refine (card_le_of_isSamplingAt hC hn1 h).trans ?_
      gcongr
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hA : ((2 * C)⁻¹ / 16 * (n + 1) / ((n + k : ℕ) + 1))⁻¹ ≤ 48 * C := by
      have : ((2 * C)⁻¹ / 16 * (n + 1) / ((n + k : ℕ) + 1))⁻¹ =
          32 * C * ((n + k : ℕ) + 1) / (n + 1) := by
        field_simp
        ring
      rw [this, div_le_iff₀ (by positivity), hN]
      nlinarith [mul_le_mul_of_nonneg_left (show (n + k : ℝ) + 1 ≤ 3 / 2 * (n + 1) by linarith)
        (by positivity : 0 ≤ 32 * C)]
    rw [mul_div_assoc C, ← Real.sqrt_div' _ hn0.le]
    refine mul_le_mul hm (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hC.le
    refine (div_le_div_of_nonneg_right hA (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hn0
      (by rw [hN]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- **Proposition 2.2, interpolation.** With `δ > 0` the statement holds for `n ≥ n₀`. -/
theorem proposition2_2_interpolation {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, (Z n).Nonempty → ∃ β : Measure ℂ,
        IsProbabilityMeasure β ∧
          ((Z n).card : ℝ≥0∞) • β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
            wasserstein chord (pointMeasure (Z n).card (Z n)) β ≤ ENNReal.ofReal (C / √n) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨fun n hn ↦ (h n hn).card_le, ?_⟩
  obtain ⟨δ, hδ, -, C', -, n₀, hn₀, H⟩ := exists_transport_of_isInterpolatingAt hC
  exact ⟨δ, hδ, C', n₀, hn₀, fun n hn hne ↦ H n hn _ hne (h n (hn₀.trans hn))⟩

/-- **Proposition 2.2, sampling.** With `δ > 0` the statement holds for `n ≥ n₀`. -/
theorem proposition2_2_sampling {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ c : ℂ → ℝ,
        (∀ z ∈ Z n, 0 ≤ c z ∧ c z ≤ 1 - δ) ∧
        IsProbabilityMeasure (∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein chord (∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            sphereMeasure ≤ ENNReal.ofReal (C / √n) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨fun n hn ↦ (h n hn).le_card, ?_⟩
  obtain ⟨δ, hδ, -, C', -, n₀, hn₀, H⟩ := exists_transport_of_isSamplingAt hC
  exact ⟨δ, hδ, C', n₀, hn₀, fun n hn ↦ H n hn _ (h n (hn₀.trans hn))⟩

/-- The Kantorovich–Wasserstein distance for the chordal distance is symmetric. -/
private theorem wasserstein_chord_comm_le (μ ν : Measure ℂ) :
    wasserstein chord μ ν ≤ wasserstein chord ν μ := by
  refine le_iInf fun ρ ↦ le_iInf₂ fun h1 h2 ↦ ?_
  have hd : Measurable fun p : ℂ × ℂ ↦ ENNReal.ofReal (chord p.1 p.2) :=
    ENNReal.measurable_ofReal.comp continuous_chord.measurable
  refine (iInf_le_of_le (ρ.map Prod.swap) (iInf₂_le_of_le ?_ ?_ (le_of_eq ?_)))
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h1
  · rw [lintegral_map hd measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, chord_comm]

/-- The error term `L * ofReal (C / √n)` of the transport estimates tends to zero. -/
private theorem tendsto_error (L : ℝ≥0) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ (L : ℝ≥0∞) * ENNReal.ofReal (C / √n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ C / √n) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) (ENNReal.tendsto_ofReal h)
    (Or.inr ENNReal.coe_ne_top)
  simpa using this

/-- **Theorem 2.1, sampling.** `liminf n⁻¹ ∑ δ_z ≥ (1 + δ) dS`. -/
theorem theorem2_1_sampling {Z : ℕ → Finset ℂ} (h : IsSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      ∃ δ : ℝ, 0 < δ ∧
        LiminfGE (fun n ↦ pointMeasure n (Z n)) (ENNReal.ofReal (1 + δ) • sphereMeasure) := by
  obtain ⟨hcard, δ, hδ, C, n₀, hn₀, H⟩ := proposition2_2_sampling h
  refine ⟨hcard, ?_⟩
  -- `δ` may be decreased, so that `δ < 1`
  obtain ⟨d, hd0, hd1, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ δ := by
    exact ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      min_le_left _ _⟩
  have hd : 0 < 1 - d := by linarith
  refine ⟨d / (1 - d), div_pos hd0 hd, ?_⟩
  have e : 1 + d / (1 - d) = (1 - d)⁻¹ := by
    field_simp
    ring
  rw [e]
  refine liminfGE_of_chord fun f L hf _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  set I := ∫⁻ x, f x ∂sphereMeasure
  set K := ENNReal.ofReal (1 - d)⁻¹
  have hle : ∀ n ≥ n₀, K * I - K * (L * ENNReal.ofReal (C / √n)) ≤
      ∫⁻ x, f x ∂pointMeasure n (Z n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₀.trans hn
    obtain ⟨c, hc, hp, hW⟩ := H n hn
    set α := ∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z with hα
    have hαμ : α ≤ ENNReal.ofReal (1 - d) • pointMeasure n (Z n) := by
      rw [hα, pointMeasure, smul_smul, Finset.smul_sum]
      refine Finset.sum_le_sum fun z hz ↦ Measure.le_iff.2 fun s _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn0,
        ← ENNReal.ofReal_mul hd.le, ← div_eq_mul_inv]
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div₀ hd.le ((hc z hz).2.trans (by linarith)) hn0 (by linarith)
    have h1 : I ≤ ∫⁻ x, f x ∂α + L * ENNReal.ofReal (C / √n) :=
      (lintegral_le_add_wasserstein_chord sphereMeasure α hf).trans (add_le_add le_rfl
        (mul_le_mul_right ((wasserstein_chord_comm_le _ _).trans hW) _))
    have h2 : K * ∫⁻ x, f x ∂α ≤ ∫⁻ x, f x ∂pointMeasure n (Z n) := by
      refine (mul_le_mul_right (lintegral_mono' hαμ le_rfl) _).trans_eq ?_
      have hK : K * ENNReal.ofReal (1 - d) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne',
          ENNReal.ofReal_one]
      rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hK, one_mul]
    rw [tsub_le_iff_right]
    refine (mul_le_mul_right h1 K).trans ?_
    rw [mul_add]
    exact add_le_add h2 le_rfl
  have hlim : Tendsto (fun n : ℕ ↦ K * I - K * (L * ENNReal.ofReal (C / √n)))
      atTop (𝓝 (K * I)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) (tendsto_error L C)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := K * I)) h1 (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at this
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf ((eventually_ge_atTop n₀).mono hle)

/-- **Theorem 2.1, interpolation.** `limsup n⁻¹ ∑ δ_z ≤ (1 - δ) dS`. -/
theorem theorem2_1_interpolation {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      ∃ δ : ℝ, 0 < δ ∧
        LimsupLE (fun n ↦ pointMeasure n (Z n)) (ENNReal.ofReal (1 - δ) • sphereMeasure) := by
  obtain ⟨hcard, δ, hδ, C, n₀, hn₀, H⟩ := proposition2_2_interpolation h
  have : IsFiniteMeasure (ENNReal.ofReal (1 - δ) • sphereMeasure) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨hcard, δ, hδ, limsupLE_of_chord fun f L hf _ ↦ ?_⟩
  rw [lintegral_smul_measure, smul_eq_mul]
  set I := ∫⁻ x, f x ∂sphereMeasure
  set K := ENNReal.ofReal (1 - δ)
  set e : ℕ → ℝ≥0∞ := fun n ↦ L * ENNReal.ofReal (C / √n)
  set r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((n + 1) / n)
  have hle : ∀ n ≥ n₀, ∫⁻ x, f x ∂pointMeasure n (Z n) ≤ r n * (K * I + e n) := by
    intro n hn
    have hn1 : 1 ≤ n := hn₀.trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rcases (Z n).eq_empty_or_nonempty with he | hne
    · simp [he, pointMeasure]
    obtain ⟨β, _, hβ, hW⟩ := H n hn hne
    have := isProbabilityMeasure_pointMeasure hne
    set m := (Z n).card
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hscale : ∫⁻ x, f x ∂pointMeasure n (Z n) =
        (n : ℝ≥0∞)⁻¹ * m * ∫⁻ x, f x ∂pointMeasure m (Z n) := by
      simp only [pointMeasure, lintegral_smul_measure, smul_eq_mul]
      rw [mul_assoc, ← mul_assoc (m : ℝ≥0∞),
        ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _), one_mul]
    have h1 : (m : ℝ≥0∞) * ∫⁻ x, f x ∂β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) * I := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← lintegral_smul_measure, ← lintegral_smul_measure]
      exact lintegral_mono' hβ le_rfl
    have hr : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n + 1) = r n := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn0,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le), inv_mul_eq_div]
    have hmr : (n : ℝ≥0∞)⁻¹ * m ≤ r n := by
      rw [← hr]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard n hn1)
    have h2 : (n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((1 - δ) * (n + 1)) * I) = r n * (K * I) := by
      rw [mul_comm (1 - δ), ENNReal.ofReal_mul (by positivity), ← hr]
      ring
    rw [hscale]
    refine (mul_le_mul_right (lintegral_le_add_wasserstein_chord _ β hf) _).trans ?_
    rw [mul_add, mul_add (r n)]
    refine add_le_add ?_ ?_
    · rw [mul_assoc, ← h2]
      exact mul_le_mul_right h1 _
    · exact mul_le_mul' hmr (mul_le_mul_right hW _)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at h2
      refine h2.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_one] at this
  have hlim : Tendsto (fun n ↦ r n * (K * I + e n)) atTop (𝓝 (K * I)) := by
    have h1 := (tendsto_const_nhds (x := K * I)).add (tendsto_error L C)
    rw [add_zero] at h1
    have := ENNReal.Tendsto.mul hr (Or.inl one_ne_zero) h1 (Or.inr ENNReal.one_ne_top)
    rwa [one_mul] at this
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup ((eventually_ge_atTop n₀).mono hle)

/-- No family is simultaneously sampling and interpolating for the spaces `Hₙ` (p. 383). -/
theorem not_isSampling_and_isInterpolating (Z : ℕ → Finset ℂ) :
    ¬ (IsSampling Z ∧ IsInterpolating Z) := by
  rintro ⟨⟨C, -, hs⟩, ⟨C', hC', hi⟩⟩
  obtain ⟨δ, hδ, -, K, -, n, hn, H⟩ := exists_transport_of_isInterpolatingAt hC'
  have hcard := (hs n hn).le_card
  obtain ⟨β, hβ, hle, -⟩ := H n le_rfl (Z n) (Finset.card_pos.1 (by omega)) (hi n hn)
  have h1 := hle univ
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at h1
  have h2 : ((Z n).card : ℝ) ≤ (1 - δ) * (n + 1) := by
    rw [← ENNReal.ofReal_natCast] at h1
    refine (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h1).resolve_right fun h ↦ ?_
    have : (0 : ℝ) < (Z n).card := by exact_mod_cast (by omega : 0 < (Z n).card)
    linarith
  have h3 : ((n : ℝ) + 1) ≤ (Z n).card := by exact_mod_cast hcard
  have : 0 < δ * ((n : ℝ) + 1) := by positivity
  linarith

end SamplingPolynomials
