/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting
public import SamplingPolynomials.SamplingCutoffs
import AnalysisToolkit.Dbar.Hormander

/-!
# The strict density condition is sufficient for sampling

The last paragraph of Section 2.1, quoted in the paper from Lev and Ortega-Cerdà: a separated family
of lower density greater than one is sampling. The proof uses the a priori estimate that is dual to
Hörmander's theorem. The cut-offs are in `SamplingCutoffs`. See `blueprint/J_sufficiency.md`.

## Implementation notes

* The estimate is applied with `τ = q` (so `σ = q R² / n`) and `s = (3q + 1) / (4q)`.
* The limit of the cut-offs is taken in the lower Lebesgue integral, with Fatou's lemma.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

variable {Λ : Finset ℂ} {δ B ρ ρ₀ : ℝ}

/-! ## The density and the potential -/

/-- The number of points in a disc, from the lower discrepancy. -/
private lemma mul_le_card_of_le_lowerDiscrepancy {n : ℕ} {Λ : Finset ℂ} {a q : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hq : 0 ≤ q) (h : ENNReal.ofReal q ≤ lowerDiscrepancy n Λ (√a)) (z : ℂ) :
    q * ((n + 1) * a) ≤ (Λ.filter fun w ↦ chord z w ^ 2 < a).card := by
  have h1 := h.trans (iInf_le _ z)
  have h0 : (0 : ℝ) < (n + 1) * a := by positivity
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
  rw [natCast_add_one_mul_sphereMeasure_chordDisc n z (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 ha1), ← coe_filter_chord_sq_lt Λ z (Real.sqrt_nonneg _), hsa,
    Set.encard_coe_eq_coe_finsetCard,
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

/-- The sum of the logarithms is bounded, if the distances to the points are bounded below. -/
private lemma le_sum_log_all {Λ : Finset ℂ} {σ V : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hV : V ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2))
    (m : ℂ → ℝ) (hm0 : ∀ w ∈ Λ, 0 < m w) (hm : ∀ w ∈ Λ, m w ≤ chord z w ^ 2) :
    V ≤ ∑ w ∈ Λ, Real.log (max 1 (2 * σ / m w)) :=
  by
  refine hV.trans ((Finset.sum_le_sum fun w hw ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ Real.log_nonneg (le_max_left _ _)))
  have hw' := (Finset.mem_filter.1 hw).1
  have h0 : 0 < chord z w ^ 2 := (hm0 w hw').trans_le (hm w hw')
  refine Real.log_le_log (by positivity) (le_max_of_le_right ?_)
  exact div_le_div_of_nonneg_left (by positivity) (hm0 w hw') (hm w hw')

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
private lemma IsCutoffRadius.exp_potential_le (h : IsCutoffRadius Λ δ B ρ) (hδ : 0 < δ)
    (hρ1 : ρ ≤ 1)
    {σ s Vz : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 2) (hs0 : 0 ≤ s) {w z : ℂ} (hw : w ∈ Λ)
    (h1 : ρ ^ 2 / 4 ≤ chord z w ^ 2) (h2 : chord z w ^ 2 ≤ ρ ^ 2)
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
    · rwa [he]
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

variable {n : ℕ} {s κ M σ MH : ℝ} {V : ℂ → ℝ} {p f : ℂ → ℂ}

/-- The error of the cut-off at infinity, for `H`. -/
private lemma LimitData.tendsto_inf (h : LimitData n Λ s σ δ MH V p f) (hB : 1 ≤ B)
    (hBw : ∀ w ∈ Λ, 1 + ‖w‖ ^ 2 ≤ B) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutInf (k + 1)) z‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨Md, hMd⟩ := exists_abs_deriv_cutoff_le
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
    (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1))) :
    Tendsto (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (‖p z - f z‖ ^ 2 * Real.exp (s * V z) /
      (1 + ‖z‖ ^ 2) ^ n * ‖fderiv ℝ (cutPts Λ (ρ₀ / (k + 1))) z‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨Md, hMd⟩ := exists_abs_deriv_cutoff_le
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_mul_norm_sub hH h.zero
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
    (hadm : ∀ k : ℕ, IsCutoffRadius Λ δ B (ρ₀ / (k + 1))) (k : ℕ) :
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
  obtain ⟨B, ρ₀, hB1, hBw, hρ1, hadm⟩ := exists_isCutoffRadius hl.δ_pos hl.sep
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
          ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * max 0 (Real.log (32 * (q * R ^ 2) / ε ^ 2))))
        V (fun z ↦ p.eval z) f := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := one_pos.trans hq
  set a : ℝ := R ^ 2 / n with ha
  set σ : ℝ := q * a with hσd
  set s : ℝ := (3 * q + 1) / (4 * q) with hsd
  set κ₀ : ℝ := (q - 1) / (2 * (q + 1)) with hκ₀
  set K : ℝ := (2 * √(q * R ^ 2) / ε + 1) ^ 2 with hK
  set M : ℝ := s * (K * max 0 (Real.log (32 * (q * R ^ 2) / ε ^ 2))) with hM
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
    have hzΛ : z ∉ Λ := fun hzΛ ↦ by
      have h1 := hfar z hz z hzΛ
      rw [chord_eq_zero_iff.2 rfl] at h1
      exact h1.not_gt (by positivity)
    refine ⟨hzΛ, mul_le_mul_of_nonneg_left ?_ hs0.le⟩
    have hR' : (√q * R) ^ 2 = q * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hq0.le]
    have h2 : (√q * R) ^ 2 / n = σ := by rw [hR', hσd, ha, mul_div_assoc]
    have h3 := potential_le_of_far (R := √q * R) (v := V z) hn hε hsep (hfar z hz)
      (by rw [h2]; exact hVle z hzΛ) (by positivity)
    rw [hR'] at h3
    refine h3.trans_eq ?_
    rw [hK, Real.sqrt_mul hq0.le, Real.sqrt_sq hR.le]
  exact ⟨V, hV0, hVle, hVc, hcurv, hcont, p.differentiable, hf, hbound⟩
/-- The right hand side of the estimate, from the bound of the interpolant. -/
private lemma lintegral_dbar_le {n : ℕ} {f : ℂ → ℂ} (M : ℝ) {X : ℝ}
    (hdi : Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
      sphereMeasure)
    (hdI : ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ X) :
    ∫⁻ z, ENNReal.ofReal (2 * Real.exp M * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)) ≤
      ENNReal.ofReal (2 * Real.exp M * Real.pi * X) := by
  have h := lintegral_div_le_of_integral_sphere_le (fun z ↦ by positivity) hdi hdI
  have h2 : (0 : ℝ) ≤ 2 * Real.exp M := by positivity
  rw [mul_assoc (2 * Real.exp M), ENNReal.ofReal_mul h2]
  refine le_of_eq_of_le ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [← ENNReal.ofReal_mul h2]
  congr 2
  field_simp

/-- `|x - y|² ≤ 2 |x|² + 2 |y|²`, divided by a weight. -/
private lemma norm_sub_sq_div_le (x y : ℂ) {b : ℝ} (hb : 0 ≤ b := by positivity) :
    ‖x - y‖ ^ 2 / b ≤ 2 * (‖x‖ ^ 2 / b) + 2 * (‖y‖ ^ 2 / b) := by
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (add_sq_le.trans_eq (by ring))

/-- `|x|² ≤ 2 |x - y|² + 2 |y|²`, divided by a weight. -/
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
  obtain ⟨B, hB⟩ := hB
  refine integrable_of_continuous_of_norm_le ((hg.norm.pow 2).div (by fun_prop)
    fun z ↦ by positivity) (M := B) fun z ↦ ?_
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
        ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * max 0 (Real.log (32 * (q * R ^ 2) / ε ^ 2)))) * C₀ /
          ((q - 1) / (2 * (q + 1))) + 2 * C₀) / n * S := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < q := one_pos.trans hq
  set s : ℝ := (3 * q + 1) / (4 * q) with hsd
  set κ₀ : ℝ := (q - 1) / (2 * (q + 1)) with hκ₀
  set M : ℝ := s * ((2 * √(q * R ^ 2) / ε + 1) ^ 2 *
    max 0 (Real.log (32 * (q * R ^ 2) / ε ^ 2))) with hM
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
      ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := fun z ↦ norm_sq_div_sqrt n _ z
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
  have hA := lintegral_dbar_le M hdi hdI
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
    ((2 * √(q * R ^ 2) / ε + 1) ^ 2 * max 0 (Real.log (32 * (q * R ^ 2) / ε ^ 2)))) * C₀ /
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
        ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := fun z ↦ norm_sq_div_sqrt n _ z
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
