/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Counting
public import SamplingPolynomials.Weight
import SamplingPolynomials.EntireGrowth
import AnalysisToolkit.Complex.RemovableSingularity
import AnalysisToolkit.Complex.WeakDbar
import AnalysisToolkit.Dbar.Hormander

/-!
# The strict density condition is sufficient for interpolation

The last paragraph of Section 2.1, quoted in the paper from Lev and Ortega-Cerdà: a separated family
of upper density less than one is interpolating. The proof solves the inhomogeneous Cauchy–Riemann
equation with Hörmander's weighted estimates. See `blueprint/J_sufficiency.md`.

## Implementation notes

* Hörmander's theorem is applied outside the points with the weight
  `ψ = (n + 2) log (1 + |z|²) - V`; the singularities are removed with the `L²` removable
  singularity theorem, applied to `f - H`, where `H` is the holomorphic representative of `f - U`.
* The estimates of the smooth interpolant are turned into estimates of Lebesgue integrals, and the
  final ones back into integrals for `sphereMeasure`.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-! ## The steps of the proof -/

/-- The bound of the density in a disc: the Laplacian of the potential is at most `q' (n + 1)`. -/
private theorem sum_bump_le {n : ℕ} {Λ : Finset ℂ} {R q θ : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hσ : R ^ 2 / n ≤ 1)
    (hd : discrepancy n Λ (R / √n) ≤ ENNReal.ofReal q) (z : ℂ) :
    ∑ w ∈ Λ, bump (θ * (R ^ 2 / n)) (R ^ 2 / n) (chord z w ^ 2) ≤
      2 * q / (1 + θ) * (n + 1) := by
  classical
  set σ := R ^ 2 / (n : ℝ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ0 : 0 < σ := by positivity
  have hρ : (R / √n) ^ 2 = σ := by rw [div_pow, Real.sq_sqrt hn0.le]
  have hρ0 : 0 ≤ R / √n := by positivity
  have hρ1 : R / √n ≤ 1 :=
    (sq_le_sq₀ hρ0 zero_le_one).1 (by rw [hρ, one_pow]; exact hσ)
  set F := Λ.filter fun w ↦ chord z w ^ 2 < σ with hF
  have hsum : ∑ w ∈ Λ, bump (θ * σ) σ (chord z w ^ 2) ≤ F.card * (2 / (σ + θ * σ)) := by
    have h1 : ∑ w ∈ Λ, bump (θ * σ) σ (chord z w ^ 2) ≤
        ∑ w ∈ Λ, if chord z w ^ 2 < σ then 2 / (σ + θ * σ) else 0 := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs with h
      · unfold bump
        refine mul_le_of_le_one_right (by positivity) (max_le zero_le_one (min_le_left _ _))
      · rw [not_lt] at h
        unfold bump
        have h' : θ * σ < σ := mul_lt_of_lt_one_left hσ0 hθ1
        have : (σ - chord z w ^ 2) / (σ - θ * σ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [max_eq_left ((min_le_right _ _).trans this), mul_zero]
    rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  have hcard : (F.card : ℝ) ≤ q * ((n + 1) * σ) := by
    have hsub : (F : Set ℂ) ⊆ (Λ : Set ℂ) ∩ chordDisc z (R / √n) := by
      intro w hw
      rw [hF, Finset.coe_filter] at hw
      refine ⟨hw.1, ?_⟩
      change chord w z < R / √n
      rw [chord_comm]
      exact (sq_lt_sq₀ (chord_nonneg _ _) hρ0).1 (by rw [hρ]; exact hw.2)
    have h1 := (le_iSup (fun z : ℂ ↦ (((Λ : Set ℂ) ∩ chordDisc z (R / √n)).encard : ℝ≥0∞) /
      ((n + 1) * sphereMeasure (chordDisc z (R / √n)))) z).trans hd
    rw [sphereMeasure_chordDisc z hρ0 hρ1, hρ] at h1
    have hD : ((n : ℝ≥0∞) + 1) * ENNReal.ofReal σ = ENNReal.ofReal ((n + 1) * σ) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hD, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hq] at h1
    have h2 : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (q * ((n + 1) * σ)) := by
      refine le_trans ?_ h1
      have := Set.encard_le_encard hsub
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    rw [← ENNReal.ofReal_natCast] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  refine hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  field_simp

/-- The potential is bounded away from the points. -/
private theorem potential_le_of_far {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) {z : ℂ}
    (hfar : ∀ w ∈ Λ, ε / (4 * √n) ≤ chord z w) {v : ℝ}
    (hv : v ≤ ∑ w ∈ Λ with chord z w ^ 2 < R ^ 2 / n,
      Real.log (2 * (R ^ 2 / n) / chord z w ^ 2)) (hR : 0 < R) :
    v ≤ (2 * R / ε + 1) ^ 2 * max 0 (Real.log (32 * R ^ 2 / ε ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK := card_disc_le hn (T := R ^ 2) hε (sq_nonneg _) hs z
  rw [Real.sqrt_sq hR.le] at hK
  refine hv.trans ((Finset.sum_le_card_nsmul _ _ (max 0 (Real.log (32 * R ^ 2 / ε ^ 2)))
    fun w hw ↦ ?_).trans ?_)
  · rw [Finset.mem_filter] at hw
    have h1 : ε ^ 2 / (16 * n) ≤ chord z w ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hfar w hw.1) 2
      rw [div_pow, mul_pow, Real.sq_sqrt hn0.le] at this
      norm_num at this
      exact this
    have h2 : 0 < chord z w ^ 2 := lt_of_lt_of_le (by positivity) h1
    refine le_max_of_le_right (Real.log_le_log (by positivity) ?_)
    rw [div_le_iff₀ h2]
    calc 2 * (R ^ 2 / n) = 32 * R ^ 2 / ε ^ 2 * (ε ^ 2 / (16 * n)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hK (le_max_left _ _)

/-- A bound for an integral on the sphere, as a bound for an integral in the plane. -/
private theorem lintegral_div_le_of_integral_sphere_le {G : ℂ → ℝ} (hG0 : ∀ z, 0 ≤ G z)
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

/-- A bound for an integral in the plane, as a bound for an integral on the sphere. -/
private theorem integral_sphere_le_of_lintegral_div_le {G : ℂ → ℝ} (hG0 : ∀ z, 0 ≤ G z)
    (hG : Continuous G) {X : ℝ} (hX : 0 ≤ X)
    (h : ∫⁻ z, ENNReal.ofReal (G z / (1 + ‖z‖ ^ 2) ^ 2) ≤ ENNReal.ofReal X) :
    ∫ z, G z ∂sphereMeasure ≤ X / Real.pi := by
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hG.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hX Real.pi_pos.le) ?_
  rw [sphereMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  congr 1
  field_simp

/-- The solution of `∂̄U = ∂̄f` outside the points, with the weight `(1 + |z|²)^{-n-2} e^V`. -/
private theorem exists_dbar_solution {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {V : ℂ → ℝ} {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hV : ContDiffOn ℝ 2 V (Λ : Set ℂ)ᶜ)
    {q' M A : ℝ} (hq' : q' < 1)
    (hdd : ∀ z ∉ Λ, (1 + ‖z‖ ^ 2) ^ 2 * ddbar V z ≤ q' * (n + 1))
    (hM : ∀ z ∉ Λ, dbar f z ≠ 0 → V z ≤ M)
    (hA : ∫⁻ z, ENNReal.ofReal (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) ≤ ENNReal.ofReal A) :
    ∃ U : ℂ → ℂ, IsWeakDbarSol (Λ : Set ℂ)ᶜ U (dbar f) ∧
      ∫⁻ z in (Λ : Set ℂ)ᶜ, ENNReal.ofReal
          (‖U z‖ ^ 2 * (Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2))) ≤
        ENNReal.ofReal (Real.exp M * A / ((1 - q') * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq1 : 0 < 1 - q' := by linarith
  have hΩ : IsOpen (Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  set ψ : ℂ → ℝ := fun z ↦ (n + 2 : ℝ) * Real.log (1 + ‖z‖ ^ 2) - V z with hψ
  set L : ℂ → ℝ := fun z ↦ (1 - q') * n / (1 + ‖z‖ ^ 2) ^ 2 with hL
  have hpos (z : ℂ) : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hlog : ContDiff ℝ 2 fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ (hpos z).ne'
  have hψ2 : ContDiffOn ℝ 2 ψ (Λ : Set ℂ)ᶜ := (contDiff_const.mul hlog).contDiffOn.sub hV
  have hexp (z : ℂ) : Real.exp (-ψ z) = Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2) := by
    have : (n + 2 : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hψ]
    dsimp only
    rw [neg_sub, Real.exp_sub, this, Real.exp_natCast_mul, Real.exp_log (hpos z)]
  have hLψ : ∀ z ∈ (Λ : Set ℂ)ᶜ, L z ≤ ddbar ψ z := by
    intro z hz
    have hVz : ContDiffAt ℝ 2 V z := hV.contDiffAt (hΩ.mem_nhds hz)
    have h1 : (1 + ‖z‖ ^ 2) ^ 2 * ddbar ψ z =
        (n + 2) - (1 + ‖z‖ ^ 2) ^ 2 * ddbar V z := by
      rw [hψ, ddbar_sub (contDiff_const.mul hlog).contDiffAt hVz, ddbar_const_mul, mul_sub,
        mul_left_comm, ddbar_log_one_add_norm_sq, mul_one]
    rw [hL]
    dsimp only
    rw [div_le_iff₀' (by positivity), h1]
    have := hdd z hz
    nlinarith
  have hgc : Continuous (dbar f) := continuous_dbar hf
  have hbound : ∫⁻ z in (Λ : Set ℂ)ᶜ,
      ENNReal.ofReal (‖dbar f z‖ ^ 2 * Real.exp (-ψ z) / L z) ≤
        ENNReal.ofReal (Real.exp M * A / ((1 - q') * n)) := by
    have hc : 0 ≤ Real.exp M / ((1 - q') * n) := by positivity
    calc _ ≤ ∫⁻ z in (Λ : Set ℂ)ᶜ, ENNReal.ofReal (Real.exp M / ((1 - q') * n)) *
          ENNReal.ofReal (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) := by
          refine setLIntegral_mono' hΩ.measurableSet fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul hc]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases h0 : dbar f z = 0
          · simp [h0]
          have e : ‖dbar f z‖ ^ 2 * Real.exp (-ψ z) / L z =
              Real.exp (V z) / ((1 - q') * n) * (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) := by
            rw [hexp, hL, pow_add]
            field_simp
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (hM z hz h0)) (by positivity)
      _ ≤ ENNReal.ofReal (Real.exp M / ((1 - q') * n)) * ENNReal.ofReal A := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans hA)
      _ = _ := by rw [← ENNReal.ofReal_mul hc]; congr 1; ring
  have hL0 (z : ℂ) : 0 < L z := by rw [hL]; exact div_pos (mul_pos hq1 hn0) (by positivity)
  have hLc : Continuous L := by
    rw [hL]
    exact continuous_const.div (by fun_prop) fun z ↦ (pow_pos (hpos z) 2).ne'
  obtain ⟨U, hU, hUle⟩ := exists_isWeakDbarSol_setLIntegral_le hΩ hψ2 hLc.continuousOn
    (fun z _ ↦ hL0 z) hLψ hgc.aestronglyMeasurable (hbound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨U, hU, ?_⟩
  simp only [hexp] at hUle hbound
  exact hUle.trans hbound

/-- Removal of the singularities: the holomorphic function `f - U` outside the points extends to an
entire function with the values of `f` at the points. -/
private theorem exists_entire_extension {Λ : Finset ℂ} {f U H v : ℂ → ℂ}
    (hf : ∀ w ∈ Λ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ f z) (hfv : ∀ w ∈ Λ, f w = v w)
    (hH : DifferentiableOn ℂ H (Λ : Set ℂ)ᶜ)
    (hae : (fun z ↦ f z - U z) =ᵐ[volume.restrict (Λ : Set ℂ)ᶜ] H) {E : ℂ → ℝ}
    (hE : ∀ w ∈ Λ, ∃ c > 0, ∀ᶠ z in 𝓝[≠] w, c / ‖z - w‖ ^ 2 ≤ E z)
    (hU : ∫⁻ z in (Λ : Set ℂ)ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * E z) < ∞) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ w ∈ Λ, h w = v w) ∧ ∀ z ∉ Λ, h z = H z := by
  classical
  have hΩ : IsOpen (Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  refine ⟨fun z ↦ if z ∈ Λ then v z else H z, fun w ↦ ?_, fun w hw ↦ ite_eq_left hw,
    fun z hz ↦ ite_eq_right hz⟩
  by_cases hw : w ∈ Λ
  swap
  · refine ((hH w hw).differentiableAt (hΩ.mem_nhds hw)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hΩ.mem_nhds hw) fun y hy ↦ ite_eq_right hy
  obtain ⟨c, hc, hcE⟩ := hE w hw
  have hfar : ∀ᶠ z in 𝓝 w, z ∉ Λ.erase w :=
    (Λ.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  rw [eventually_nhdsWithin_iff] at hcE
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcE.and ((hf w hw).and hfar))
  have hsub : Metric.ball w r \ {w} ⊆ (Λ : Set ℂ)ᶜ := fun z hz hzΛ ↦
    (hball z hz.1).2.2 (Finset.mem_erase.2 ⟨hz.2, hzΛ⟩)
  have hu : DifferentiableOn ℂ (fun z ↦ f z - H z) (Metric.ball w r \ {w}) := fun z hz ↦
    (((hball z hz.1).2.1).sub
      ((hH z (hsub hz)).differentiableAt (hΩ.mem_nhds (hsub hz)))).differentiableWithinAt
  have hL2 : ∫⁻ z in Metric.ball w r, ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2) < ∞ := by
    have hne : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ w := by
      simp [ae_iff, measure_singleton]
    have hcompl : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ (Λ : Set ℂ)ᶜ :=
      compl_mem_ae_iff.2 (Λ.finite_toSet.measure_zero _)
    have hres : volume.restrict (Λ : Set ℂ)ᶜ = (volume : Measure ℂ) :=
      Measure.restrict_eq_self_of_ae_mem hcompl
    rw [hres] at hae hU
    have h1 : ∫⁻ z in Metric.ball w r, ENNReal.ofReal (‖f z - H z‖ ^ 2 / ‖z - w‖ ^ 2) ≤
        ∫⁻ z in Metric.ball w r, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (‖U z‖ ^ 2 * E z) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae hne,
        ae_restrict_mem measurableSet_ball] with z hz hzw hzb
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← hz, sub_sub_cancel]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := (hball z hzb).1 hzw
      rw [inv_mul_eq_div, le_div_iff₀ hc, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    refine h1.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt hU)
  have hW := differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top
    (Metric.ball_mem_nhds w hr) hu hL2
  have hb : Metric.ball w r ∈ 𝓝 w := Metric.ball_mem_nhds w hr
  have hd : DifferentiableAt ℂ (fun y ↦ f y - Function.update (fun z ↦ f z - H z) w 0 y) w :=
    ((hball w (Metric.mem_ball_self hr)).2.1).sub (hW.differentiableAt hb)
  refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem hb fun y hy ↦ ?_)
  dsimp only
  by_cases hyw : y = w
  · rw [hyw, ite_eq_left hw, Function.update_self, sub_zero, hfv w hw]
  · rw [ite_eq_right (show y ∉ Λ from hsub ⟨hy, hyw⟩), Function.update_of_ne hyw, sub_sub_cancel]

/-- An entire function with finite weighted norm is given by a polynomial of degree at most `n`,
whose norm is controlled. -/
private theorem exists_polynomial_normSq_le {n : ℕ} {h : ℂ → ℂ} (hh : Differentiable ℂ h) {X : ℝ}
    (hX : 0 ≤ X)
    (hI : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤ ENNReal.ofReal X) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z, p.eval z = h z) ∧ normSq n p ≤ X / Real.pi := by
  have hpos (z : ℂ) : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hc : Continuous fun z ↦ ‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2) :=
    (hh.continuous.norm.pow 2).div (by fun_prop) fun z ↦ (pow_pos (hpos z) _).ne'
  have hint : Integrable fun z ↦ ‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by positivity)).1 (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hr (z : ℂ) : ‖h z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-((n : ℝ) + 1) - 1) =
      ‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2) := by
    have e : -((n : ℝ) + 1) - 1 = -((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_neg (hpos z).le, Real.rpow_natCast, div_eq_mul_inv]
  obtain ⟨p, hp, hpe⟩ := exists_polynomial_of_integrableOn hh (t := n + 1) (R := 0)
    (by simp only [hr]; exact hint.integrableOn)
  refine ⟨p, ?_, fun z ↦ (hpe z).symm, ?_⟩
  · have hceil : ⌈(n : ℝ) + 1⌉₊ = n + 1 := by exact_mod_cast Nat.ceil_natCast (n + 1)
    rw [hceil, degreeLT_succ_eq_degreeLE, mem_degreeLE] at hp
    exact Polynomial.natDegree_le_iff_degree_le.2 hp
  have hG : Continuous fun z ↦ ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n :=
    (p.continuous.norm.pow 2).div (by fun_prop) fun z ↦ (pow_pos (hpos z) _).ne'
  refine integral_sphere_le_of_lintegral_div_le (fun z ↦ by positivity) hG hX ?_
  refine le_of_eq_of_le (lintegral_congr fun z ↦ ?_) hI
  rw [← hpe, div_div, ← pow_add]

/-- Near a point the weight is at least a multiple of the inverse square of the distance. -/
private theorem exists_le_weight_near_pole (Λ : Finset ℂ) {V : ℂ → ℝ} {σ : ℝ} (hσ : 0 < σ) {w : ℂ}
    (hV : ∀ z ∉ Λ, chord z w ^ 2 < σ → Real.log (σ / chord z w ^ 2) - 2 ≤ V z)
    (n : ℕ) :
    ∃ c > 0, ∀ᶠ z in 𝓝[≠] w,
      c / ‖z - w‖ ^ 2 ≤ Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2) := by
  set D := (1 + (‖w‖ + 1) ^ 2) ^ (n + 2) with hD
  refine ⟨σ * Real.exp (-2) / D, by positivity, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 w, z ∉ Λ.erase w :=
    (Λ.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have h2 : ∀ᶠ z in 𝓝 w, ‖z - w‖ < min 1 (√σ) := by
    filter_upwards [Metric.ball_mem_nhds w (lt_min one_pos (Real.sqrt_pos.2 hσ))] with z hz
    rwa [mem_ball_iff_norm] at hz
  filter_upwards [nhdsWithin_le_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzw
  have hzΛ : z ∉ Λ := fun h ↦ hz.1 (Finset.mem_erase.2 ⟨hzw, h⟩)
  have hz0 : z - w ≠ 0 := sub_ne_zero.2 hzw
  have hcpos : 0 < chord z w :=
    div_pos (norm_pos_iff.2 hz0) (mul_pos (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_pos.2 (by positivity)))
  have hcle : chord z w ≤ ‖z - w‖ := by
    refine div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
      exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hcσ : chord z w ^ 2 < σ := by
    have := pow_lt_pow_left₀ (hcle.trans_lt (hz.2.trans_le (min_le_right _ _))) hcpos.le
      two_ne_zero
    rwa [Real.sq_sqrt hσ.le] at this
  have hexp : σ * Real.exp (-2) / ‖z - w‖ ^ 2 ≤ Real.exp (V z) := by
    have h3 := Real.exp_le_exp.2 (hV z hzΛ hcσ)
    rw [Real.exp_sub, Real.exp_log (by positivity)] at h3
    refine le_trans ?_ h3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_right_comm]
    gcongr
  have hzD : (1 + ‖z‖ ^ 2) ^ (n + 2) ≤ D := by
    have : ‖z‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z w
      linarith [hz.2.trans_le (min_le_left _ _)]
    rw [hD]
    gcongr
  rw [div_right_comm]
  exact div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hzD

/-- The choice of the parameter of the profile. -/
private theorem exists_param {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 2 * p / (1 + θ) < 1 := by
  refine ⟨(1 + p) / 2, by positivity, by linarith, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- The final estimate of the weighted norm of `h = f - U`. -/
private theorem lintegral_weight_sub_le {n : ℕ} {V : ℂ → ℝ} {f U h : ℂ → ℂ} (hf : Continuous f)
    (hV0 : ∀ᵐ z, 0 ≤ V z) (hae : ∀ᵐ z, h z = f z - U z) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfL : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤ ENNReal.ofReal A)
    (hUL : ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2 * (Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2))) ≤
      ENNReal.ofReal B) :
    ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤
      ENNReal.ofReal (2 * A + 2 * B) := by
  have hle : ∀ᵐ z ∂(volume : Measure ℂ),
      ENNReal.ofReal (‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤
        2 * ENNReal.ofReal (‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) +
        2 * ENNReal.ofReal (‖U z‖ ^ 2 * (Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2))) := by
    filter_upwards [hae, hV0] with z hz hVz
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hz]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖f z - U z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖U z‖ ^ 2 := by
      nlinarith [norm_sub_le (f z) (U z), norm_nonneg (f z - U z), sq_nonneg (‖f z‖ - ‖U z‖)]
    have h3 : ‖U z‖ ^ 2 ≤ ‖U z‖ ^ 2 * Real.exp (V z) :=
      le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp hVz)
    rw [← mul_div_assoc (‖U z‖ ^ 2), ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hm : Measurable fun z ↦ 2 * ENNReal.ofReal (‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) := by
    have := hf.measurable
    fun_prop
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul' le_rfl hfL) (mul_le_mul' le_rfl hUL)

/-- The estimates of the smooth interpolant, as integrals in the plane. -/
private theorem lintegral_interpolant_le {n : ℕ} {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) {Mf : ℝ}
    (hMf : ∀ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ Mf) {A B : ℝ}
    (hA : ∫ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ A)
    (hgint : Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
      sphereMeasure)
    (hB : ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤ B) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤
        ENNReal.ofReal (Real.pi * A) ∧
      ∫⁻ z, ENNReal.ofReal (‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) ≤
        ENNReal.ofReal (Real.pi * B) := by
  have hpos (z : ℂ) : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hfc : Continuous fun z ↦ ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n :=
    (hf.continuous.norm.pow 2).div (by fun_prop) fun z ↦ (pow_pos (hpos z) _).ne'
  have hfint : Integrable (fun z ↦ ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) sphereMeasure :=
    Integrable.of_bound hfc.aestronglyMeasurable Mf (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hMf z)
  constructor
  · refine le_of_eq_of_le (lintegral_congr fun z ↦ ?_)
      (lintegral_div_le_of_integral_sphere_le (fun z ↦ by positivity) hfint hA)
    rw [div_div, ← pow_add]
  · refine le_of_eq_of_le (lintegral_congr fun z ↦ ?_)
      (lintegral_div_le_of_integral_sphere_le (fun z ↦ by positivity) hgint hB)
    congr 1
    field_simp

/-- If `D⁺(Z) < 1`, then from some generation on all the discs of some radius `R / √n` have few
points. -/
private theorem exists_discrepancy_le {Z : ℕ → Finset ℂ} (h : upperDensity Z < 1) :
    ∃ R q : ℝ, 0 < R ∧ q < 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
      discrepancy n (Z n) (R / √n) ≤ ENNReal.ofReal q := by
  obtain ⟨q, hq1, hq2⟩ := exists_between h
  have hqt : q ≠ ∞ := (hq2.trans ENNReal.one_lt_top).ne
  have hq : q.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hqt ENNReal.one_ne_top).2 hq2
  obtain ⟨R, hRq, hR⟩ := ((eventually_lt_of_limsup_lt hq1).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hRq)
  refine ⟨R, q.toReal, hR, hq, N, fun n hn ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hqt]
  exact (hN n hn).le

/-- One generation of separated points with few points in the discs of radius `R / √n`. -/
theorem exists_solves_of_discrepancy_le {ε R q : ℝ} (hε : 0 < ε) (hR : 0 < R) (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) →
        discrepancy n Λ (R / √n) ≤ ENNReal.ofReal q → SolvesInterpolationAt C n Λ := by
  obtain ⟨C₀, hC₀, hint⟩ := exists_smooth_interpolant hε
  set p := max q 0
  have hp0 : 0 ≤ p := le_max_right _ _
  have hp1 : p < 1 := max_lt hq one_pos
  obtain ⟨θ, hθ0, hθ1, hθq⟩ := exists_param hp0 hp1
  set q' := 2 * p / (1 + θ) with hq'def
  have hq' : q' < 1 := hθq
  set M := (2 * R / ε + 1) ^ 2 * max 0 (Real.log (32 * R ^ 2 / ε ^ 2))
  have : 0 < 1 - q' := by linarith
  refine ⟨2 * C₀ * (1 + Real.exp M / (1 - q')), by positivity, max 1 ⌈2 * R ^ 2⌉₊,
    le_max_left _ _, fun n hn Λ hs hd v ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hσ : R ^ 2 / n ≤ 1 / 2 := by
    have : 2 * R ^ 2 ≤ n := Nat.ceil_le.1 ((le_max_right _ _).trans hn)
    rw [div_le_iff₀ hn0]
    linarith
  set σ := R ^ 2 / (n : ℝ) with hσdef
  have hσ0 : 0 < σ := by positivity
  obtain ⟨V, hV, hV0, hVdd, hVup, hVlow⟩ := exists_potential (a := θ * σ) (σ := σ)
    (by positivity) (mul_lt_of_lt_one_left hσ0 hθ1) hσ Λ
  obtain ⟨f, hfs, hfv, hfd, ⟨Mf, hMf⟩, hfar, hfnorm, hgint, hgnorm⟩ := hint n hn1 Λ hs v
  set S := ∑ w ∈ Λ, ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n
  have : 0 ≤ S := Finset.sum_nonneg fun w _ ↦ by positivity
  have hf1 : ContDiff ℝ 1 f := hfs.of_le (by simp)
  obtain ⟨hfL, hgL⟩ := lintegral_interpolant_le hf1 hMf hfnorm hgint hgnorm
  have hdd : ∀ z ∉ Λ, (1 + ‖z‖ ^ 2) ^ 2 * ddbar V z ≤ q' * (n + 1) := by
    intro z hz
    rw [hVdd z hz, hq'def, hσdef]
    exact sum_bump_le hn1 hR hp0 hθ0 hθ1 (by rw [← hσdef]; linarith)
      (hd.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) z
  have hVM : ∀ z ∉ Λ, dbar f z ≠ 0 → V z ≤ M := fun z hz h0 ↦
    potential_le_of_far hn1 hε hs (hfar z h0) (hVup z hz) hR
  obtain ⟨U, hU, hUle⟩ := exists_dbar_solution hn1 hf1 hV hq' hdd hVM hgL
  have hΩ : IsOpen (Λ : Set ℂ)ᶜ := Λ.finite_toSet.isClosed.isOpen_compl
  have hfsol : IsWeakDbarSol (Λ : Set ℂ)ᶜ f (dbar f) :=
    isWeakDbarSol_of_contDiffOn hΩ hf1.contDiffOn
  have h0 : IsWeakDbarSol (Λ : Set ℂ)ᶜ (f - U) 0 :=
    (hfsol.sub hU).congr hΩ.measurableSet (fun _ _ ↦ rfl) (fun z _ ↦ by simp)
  obtain ⟨H, hH, hHae⟩ := h0.exists_differentiableOn_ae_eq hΩ
  have hpole : ∀ w ∈ Λ, ∃ c > 0, ∀ᶠ z in 𝓝[≠] w,
      c / ‖z - w‖ ^ 2 ≤ Real.exp (V z) / (1 + ‖z‖ ^ 2) ^ (n + 2) :=
    fun w hw ↦ exists_le_weight_near_pole Λ hσ0 (hVlow · · w hw) n
  obtain ⟨h, hhd, hhv, hhH⟩ := exists_entire_extension hfd hfv hH hHae hpole
    (hUle.trans_lt ENNReal.ofReal_lt_top)
  have hcompl : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ (Λ : Set ℂ)ᶜ :=
    compl_mem_ae_iff.2 (Λ.finite_toSet.measure_zero _)
  rw [Measure.restrict_eq_self_of_ae_mem hcompl] at hHae hUle
  set X := 2 * (Real.pi * (C₀ / n * S)) +
    2 * (Real.exp M * (Real.pi * (C₀ * S)) / ((1 - q') * n)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hhI : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (n + 2)) ≤ ENNReal.ofReal X := by
    refine lintegral_weight_sub_le hfs.continuous (hcompl.mono hV0) ?_ (by positivity)
      (by positivity) hfL hUle
    filter_upwards [hHae, hcompl] with z hz hzΛ
    rw [hhH z hzΛ, ← hz, Pi.sub_apply]
  obtain ⟨P, hPdeg, hPe, hPnorm⟩ := exists_polynomial_normSq_le hhd hX0 hhI
  refine ⟨P, hPdeg, fun w hw ↦ by rw [hPe, hhv w hw], hPnorm.trans_eq ?_⟩
  rw [hX]
  field_simp

/-- **Section 2.1**: a uniformly separated family with `D⁺(Z) < 1` is interpolating, from some
generation on. (The density says nothing about a finite number of generations.) -/
theorem isInterpolatingAt_of_upperDensity_lt_one {Z : ℕ → Finset ℂ} (hs : IsUniformlySeparated Z)
    (h : upperDensity Z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, IsInterpolatingAt C n (Z n) := by
  obtain ⟨R, q, hR, hq, N, hN⟩ := exists_discrepancy_le h
  obtain ⟨ε, hε, hsep⟩ := isUniformlySeparated_iff.1 hs
  obtain ⟨C, hC, n₀, hn₀, hsolve⟩ := exists_solves_of_discrepancy_le hε hR hq
  set m := max n₀ N
  set Z' : ℕ → Finset ℂ := fun n ↦ if m ≤ n then Z n else ∅ with hZ'
  have hZ'sol : ∀ n : ℕ, 1 ≤ n → SolvesInterpolationAt C n (Z' n) := by
    intro n hn
    by_cases hmn : m ≤ n
    · have e : Z' n = Z n := by rw [hZ']; exact ite_eq_left hmn
      rw [e]
      exact hsolve n ((le_max_left _ _).trans hmn) (Z n) (hsep n hn)
        (hN n ((le_max_right _ _).trans hmn))
    · have e : Z' n = ∅ := by rw [hZ']; exact ite_eq_right hmn
      rw [e]
      intro v
      exact ⟨0, by simp, by simp, by simp [normSq]⟩
  obtain ⟨C', hC', hint⟩ := isInterpolating_iff_solves.2 ⟨C, hC, hZ'sol⟩
  refine ⟨C', hC', m, hn₀.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have e : Z' n = Z n := by rw [hZ']; exact ite_eq_left hn
  exact e ▸ hint n ((hn₀.trans (le_max_left _ _)).trans hn)

end SamplingPolynomials
