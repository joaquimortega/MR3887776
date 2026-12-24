/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Sections
public import SamplingPolynomials.WeightProfile
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Weights and smooth interpolants on the sphere

Tools for the sufficiency of the density conditions (last paragraph of Section 2.1): sums of
truncated logarithms of the chordal distance, their Laplacian, and a smooth function with given
values at separated points. See `blueprint/J_sufficiency.md`. The radial profile (`bump`,
`exists_profile`) is in `SamplingPolynomials.WeightProfile`.

## Implementation notes

* The cut-off of the blueprint is `χ(x) = smoothTransition (4 (1 - x) / 3)`.
-/

public section

open MeasureTheory Set Filter Polynomial AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-! ## The Laplacian on the sphere -/


private lemma chord_sq_eq (z w : ℂ) :
    chord z w ^ 2 = ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [chord, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- `∂∂̄` of `h (s / (1 + s))` with `s = |z|²`: the case of the pole at the origin. -/
private lemma ddbar_radial {h : ℝ → ℝ} {y : ℂ}
    (hh : ContDiffAt ℝ 2 h (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) :
    ddbar (fun x ↦ h (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) y * (1 + ‖y‖ ^ 2) ^ 2 =
      deriv (fun x ↦ x * (1 - x) * deriv h x) (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
  set s := ‖y‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1s : (1 : ℝ) + s ≠ 0 := by positivity
  set t := s / (1 + s) with ht
  have hτ : ∀ x : ℝ, 1 + x ≠ 0 → HasDerivAt (fun x : ℝ ↦ x / (1 + x)) (((1 + x) ^ 2)⁻¹) x := by
    intro x hx
    convert (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) hx using 1
    field_simp
    ring
  have hτc : ContDiffAt ℝ 2 (fun x : ℝ ↦ x / (1 + x)) s :=
    contDiffAt_id.div (by fun_prop) h1s
  have hF : ContDiffAt ℝ 2 (fun x ↦ h (x / (1 + x))) s := by
    exact hh.comp s hτc
  have hev : ∀ᶠ x in 𝓝 s, DifferentiableAt ℝ h (x / (1 + x)) :=
    hτc.continuousAt.eventually ((hh.eventually (by simp)).mono fun _ hv ↦
      hv.differentiableAt (by norm_num))
  have hF' : deriv (fun x ↦ h (x / (1 + x))) =ᶠ[𝓝 s]
      fun x ↦ deriv h (x / (1 + x)) * ((1 + x) ^ 2)⁻¹ := by
    filter_upwards [hev, eventually_ne_nhds (show s ≠ -1 by linarith)] with x hx hx1
    have hx1' : 1 + x ≠ 0 := fun h0 ↦ hx1 (by linarith)
    exact (hx.hasDerivAt.comp x (hτ x hx1')).deriv
  have hh' : DifferentiableAt ℝ (deriv h) t :=
    (hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF'' : HasDerivAt (fun x ↦ deriv h (x / (1 + x)) * ((1 + x) ^ 2)⁻¹)
      (deriv (deriv h) t * ((1 + s) ^ 2)⁻¹ * ((1 + s) ^ 2)⁻¹ +
        deriv h t * (-(2 * (1 + s)) / ((1 + s) ^ 2) ^ 2)) s := by
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + s)) s := by
      convert ((hasDerivAt_id' s).const_add 1).fun_pow 2 using 1
      ring
    exact (hh'.hasDerivAt.comp s (hτ s h1s)).mul (h2.fun_inv (pow_ne_zero 2 h1s))
  have hR : HasDerivAt (fun x ↦ x * (1 - x) * deriv h x)
      ((1 - 2 * t) * deriv h t + t * (1 - t) * deriv (deriv h) t) t := by
    have h2 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t := by
      convert (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1) using 1
      ring
    exact h2.mul hh'.hasDerivAt
  rw [ddbar_comp_norm_sq (F := fun x ↦ h (x / (1 + x))) hF, ← hs, hF'.deriv_eq, hF''.deriv,
    hF'.self_of_nhds, hR.deriv]
  beta_reduce
  rw [← ht, ht]
  field_simp
  ring

/-- `∂∂̄` of a function of the chordal distance to a point. -/
theorem ddbar_comp_chord_sq {h : ℝ → ℝ} {z w : ℂ} (h1 : chord z w < 1)
    (hh : ContDiffAt ℝ 2 h (chord z w ^ 2)) :
    (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ h (chord x w ^ 2)) z =
      deriv (fun x ↦ x * (1 - x) * deriv h x) (chord z w ^ 2) := by
  obtain ⟨a, b, hab, hw, h0⟩ := exists_mobius_eq_zero w
  have hz : -conj b * z + conj a ≠ 0 := by
    intro hz
    have hb : a * w + b = 0 := by
      rw [mobius, div_eq_zero_iff] at h0
      exact h0.resolve_right hw
    have hb' : b = -(a * w) := by linear_combination hb
    have ha : conj a ≠ 0 := by
      intro ha
      rw [map_eq_zero] at ha
      simp [hb', ha] at hab
    have h1 : 1 + z * conj w = 0 := by
      refine (mul_eq_zero.1 (?_ : conj a * (1 + z * conj w) = 0)).resolve_left ha
      rw [hb', map_neg, map_mul] at hz
      linear_combination hz
    have h2 := norm_coh_sq z w
    rw [coh, h1, zero_div, norm_zero] at h2
    nlinarith [chord_nonneg z w]
  have hchord : ∀ x, -conj b * x + conj a ≠ 0 →
      chord x w ^ 2 = ‖mobius a b x‖ ^ 2 / (1 + ‖mobius a b x‖ ^ 2) := by
    intro x hx
    rw [← chord_mobius hab hx hw, h0, chord_sq_eq]
    simp
  have hev : ∀ᶠ x in 𝓝 z, -conj b * x + conj a ≠ 0 :=
    ContinuousAt.eventually_ne (g := fun x ↦ -conj b * x + conj a) (by fun_prop) hz
  have han : AnalyticAt ℂ (mobius a b) z :=
    AnalyticAt.fun_div (by fun_prop) (by fun_prop) hz
  have hder : deriv (mobius a b) z = ((-conj b * z + conj a) ^ 2)⁻¹ := by
    have h1 : a * conj a + b * conj b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      exact_mod_cast hab
    have h2 := (((hasDerivAt_id' z).const_mul a).add_const b).fun_div
      (((hasDerivAt_id' z).const_mul (-conj b)).add_const (conj a)) hz
    refine h2.deriv.trans ?_
    rw [inv_eq_one_div]
    congr 1
    linear_combination h1
  have hφ : ContDiffAt ℝ 2 (fun y : ℂ ↦ h (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) (mobius a b z) := by
    rw [hchord z hz] at hh
    have h1 : ContDiffAt ℝ 2 (fun y : ℂ ↦ ‖y‖ ^ 2) (mobius a b z) :=
      (contDiff_norm_sq ℝ).contDiffAt
    exact hh.comp (mobius a b z) (h1.div (contDiffAt_const.add h1) (by positivity))
  have hcongr : (fun x ↦ h (chord x w ^ 2)) =ᶠ[𝓝 z]
      fun x ↦ h (‖mobius a b x‖ ^ 2 / (1 + ‖mobius a b x‖ ^ 2)) := by
    filter_upwards [hev] with x hx
    rw [hchord x hx]
  rw [ddbar_congr hcongr,
    ddbar_comp_of_analyticAt (φ := fun y ↦ h (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) hφ han]
  rw [hchord z hz] at hh ⊢
  rw [← ddbar_radial hh, one_add_norm_mobius_sq hab hz, hder, norm_inv, norm_pow]
  have : ‖-conj b * z + conj a‖ ≠ 0 := norm_ne_zero_iff.2 hz
  field_simp

/-- `∂∂̄ log (1 + |z|²) = (1 + |z|²)⁻²`. -/
theorem ddbar_log_one_add_norm_sq (z : ℂ) :
    (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ Real.log (1 + ‖x‖ ^ 2)) z = 1 := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hF : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.log (1 + x)) (‖z‖ ^ 2) :=
    (Real.contDiffAt_log.2 h1.ne').comp _ (by fun_prop)
  have hF' : deriv (fun x : ℝ ↦ Real.log (1 + x)) = fun x ↦ (1 + x)⁻¹ := by
    funext x
    rw [deriv_comp_const_add, Real.deriv_log]
  have hF'' : deriv (fun x : ℝ ↦ (1 + x)⁻¹) (‖z‖ ^ 2) = -((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [(((hasDerivAt_id' (‖z‖ ^ 2)).const_add 1).fun_inv h1.ne').deriv, neg_div, one_div]
  rw [ddbar_comp_norm_sq (F := fun x ↦ Real.log (1 + x)) hF, hF', hF'']
  field_simp
  ring


private lemma contDiff_chord_sq (w : ℂ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ chord x w ^ 2 := by
  simp only [chord_sq_eq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : ℂ ↦ ‖x - w‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact h1.div ((contDiff_const.add (contDiff_norm_sq ℝ)).mul contDiff_const)
    fun x ↦ by positivity

/-- `∂∂̄` of a finite sum of `C²` functions. -/
private lemma ddbar_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℝ) {z : ℂ}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) z) :
    ddbar (fun x ↦ ∑ i ∈ s, F i x) z = ∑ i ∈ s, ddbar (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) z := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [ddbar_add (hF i (Finset.mem_insert_self _ _)) (ContDiffAt.sum hs), ih hs]

/-- The sum of truncated logarithms with poles at the points of `Λ`. -/
theorem exists_potential {a σ : ℝ} (ha : 0 < a) (h : a < σ) (hσ : σ ≤ 1 / 2) (Λ : Finset ℂ) :
    ∃ V : ℂ → ℝ, ContDiffOn ℝ 2 V (Λ : Set ℂ)ᶜ ∧ (∀ z ∉ Λ, 0 ≤ V z) ∧
      (∀ z ∉ Λ, (1 + ‖z‖ ^ 2) ^ 2 * ddbar V z = ∑ w ∈ Λ, bump a σ (chord z w ^ 2)) ∧
        (∀ z ∉ Λ, V z ≤ ∑ w ∈ Λ with chord z w ^ 2 < σ, Real.log (2 * σ / chord z w ^ 2)) ∧
          ∀ z ∉ Λ, ∀ w ∈ Λ, chord z w ^ 2 < σ → Real.log (σ / chord z w ^ 2) - 2 ≤ V z := by
  obtain ⟨u, hu, hu0, hupos, hub, hud⟩ := exists_profile ha h hσ
  have hpos : ∀ z ∉ Λ, ∀ w ∈ Λ, 0 < chord z w ^ 2 := fun z hz w hw ↦
    pow_pos ((chord_nonneg z w).lt_of_ne' fun h0 ↦ hz (chord_eq_zero_iff.1 h0 ▸ hw)) 2
  have hle : ∀ z w, chord z w ^ 2 ≤ 1 := fun z w ↦
    pow_le_one₀ (chord_nonneg z w) (chord_le_one z w)
  have hC : ∀ z ∉ Λ, ∀ w ∈ Λ, ContDiffAt ℝ 2 (fun x ↦ u (chord x w ^ 2)) z := by
    intro z hz w hw
    exact (hu.contDiffAt (Ioi_mem_nhds (hpos z hz w hw))).comp z
      ((contDiff_chord_sq w).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hterm : ∀ z ∉ Λ, ∀ w ∈ Λ,
      (1 + ‖z‖ ^ 2) ^ 2 * ddbar (fun x ↦ u (chord x w ^ 2)) z = bump a σ (chord z w ^ 2) := by
    intro z hz w hw
    rcases (hle z w).lt_or_eq with h1 | h1
    · have h2 : chord z w < 1 := (pow_lt_one_iff_of_nonneg (chord_nonneg z w) two_ne_zero).1 h1
      rw [ddbar_comp_chord_sq h2
        (hu.contDiffAt (Ioi_mem_nhds (hpos z hz w hw)))]
      exact hud _ ⟨hpos z hz w hw, h1⟩
    · have h2 : (fun x ↦ u (chord x w ^ 2)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have : ∀ᶠ x in 𝓝 z, σ < chord x w ^ 2 :=
          (contDiff_chord_sq w).continuous.continuousAt.eventually
            (lt_mem_nhds (show σ < chord z w ^ 2 by linarith))
        filter_upwards [this] with x hx
        exact hu0 _ hx.le
      rw [ddbar_congr h2, ddbar_const, mul_zero, h1, bump_of_ge h (by linarith)]
  refine ⟨fun z ↦ ∑ w ∈ Λ, u (chord z w ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (ContDiffAt.sum fun w hw ↦ hC z hz w hw).contDiffWithinAt
  · exact fun z hz ↦ Finset.sum_nonneg fun w hw ↦ hupos _ (hpos z hz w hw)
  · intro z hz
    rw [ddbar_finset_sum Λ (fun w x ↦ u (chord x w ^ 2)) (hC z hz), Finset.mul_sum]
    exact Finset.sum_congr rfl (hterm z hz)
  · intro z hz
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    split_ifs with h1
    · exact (hub _ (hpos z hz w hw) h1.le).2
    · exact (hu0 _ (not_lt.1 h1)).le
  · intro z hz w hw h1
    exact (hub _ (hpos z hz w hw) h1.le).1.trans (Finset.single_le_sum
      (f := fun w ↦ u (chord z w ^ 2)) (fun v hv ↦ hupos _ (hpos z hz v hv)) hw)

/-! ## Separated points -/


private lemma measurableSet_chordDisc (z : ℂ) (ρ : ℝ) : MeasurableSet (chordDisc z ρ) :=
  measurableSet_lt (continuous_chord.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

private lemma sphereMeasure_real_chordDisc_le (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) :
    sphereMeasure.real (chordDisc z ρ) ≤ ρ ^ 2 := by
  rcases le_total ρ 1 with h1 | h1
  · rw [measureReal_def, sphereMeasure_chordDisc z h0 h1, ENNReal.toReal_ofReal (sq_nonneg ρ)]
  · exact measureReal_le_one.trans (one_le_pow₀ h1)

/-- Discs of radius half the separation around separated points do not overlap. -/
private lemma eq_of_chord_lt {Λ : Finset ℂ} {r : ℝ}
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w) {z v w : ℂ} (hv : v ∈ Λ) (hw : w ∈ Λ)
    (h1 : chord z v < r) (h2 : chord z w < r) : v = w := by
  by_contra hne
  have h3 := chord_triangle v z w
  rw [chord_comm v z] at h3
  linarith [hs v hv w hw hne]

/-- The number of separated points in a disc. -/
theorem card_disc_le {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) (z : ℂ) :
    ((Λ.filter fun w ↦ chord z w ^ 2 < T / n).card : ℝ) ≤ (2 * √T / ε + 1) ^ 2 := by
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set S := Λ.filter fun w ↦ chord z w ^ 2 < T / n
  rcases lt_or_ge 1 (ε / √n) with h1 | h1
  · have : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv w hw ↦ ?_
      by_contra hne
      exact (h1.trans_le (hs v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hne)).not_ge
        (chord_le_one v w)
    refine (Nat.cast_le_one.2 this).trans (one_le_pow₀ ?_)
    have : 0 ≤ 2 * √T / ε := by positivity
    linarith
  set r := ε / (2 * √n) with hr
  set q := √T / √n with hq
  have hr0 : 0 < r := by positivity
  have hq0 : 0 ≤ q := by positivity
  have h2r : ε / √n = 2 * r := by
    rw [hr]
    field_simp
  have hsep : ∀ v ∈ Λ, ∀ w ∈ Λ, v ≠ w → 2 * r ≤ chord v w := fun v hv w hw hne ↦
    h2r ▸ hs v hv w hw hne
  have hdisj : (S : Set ℂ).PairwiseDisjoint fun w ↦ chordDisc w r := by
    intro v hv w hw hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
    exact eq_of_chord_lt hsep (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hw).1 hx hx'
  have hsub : (⋃ w ∈ S, chordDisc w r) ⊆ chordDisc z (q + r) := by
    refine iUnion₂_subset fun w hw x hx ↦ ?_
    have h3 : chord z w < q := by
      have h4 := (Finset.mem_filter.1 hw).2
      have h5 : q ^ 2 = T / n := by
        rw [hq, div_pow, Real.sq_sqrt hT, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [← h5] at h4
      exact (pow_lt_pow_iff_left₀ (chord_nonneg _ _) hq0 two_ne_zero).1 h4
    have h6 := chord_triangle x w z
    rw [chord_comm w z] at h6
    change chord x z < q + r
    have h7 : chord x w < r := hx
    linarith
  have hsum : sphereMeasure.real (⋃ w ∈ S, chordDisc w r) = S.card * r ^ 2 := by
    rw [measureReal_biUnion_finset hdisj fun w _ ↦ measurableSet_chordDisc w r,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [measureReal_def, sphereMeasure_chordDisc w hr0.le (by linarith),
      ENNReal.toReal_ofReal (sq_nonneg r)]
  have hmain : S.card * r ^ 2 ≤ (q + r) ^ 2 := by
    rw [← hsum]
    exact (measureReal_mono hsub).trans (sphereMeasure_real_chordDisc_le z (by positivity))
  have he : q + r = (2 * √T / ε + 1) * r := by
    rw [hq, hr]
    field_simp
  rw [he, mul_pow] at hmain
  exact le_of_mul_le_mul_right hmain (pow_pos hr0 2)


/-- The cut-off `χ`: smooth, equal to `1` on `(-∞, 1/4]` and to `0` on `[1, ∞)`. -/
private noncomputable def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((1 - x) * (4 / 3))

private lemma contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

private lemma cutoff_of_le {x : ℝ} (h : x ≤ 1 / 4) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma cutoff_of_ge {x : ℝ} (h : 1 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma abs_cutoff_le_one (x : ℝ) : |cutoff x| ≤ 1 :=
  abs_le.2 ⟨(by linarith [Real.smoothTransition.nonneg ((1 - x) * (4 / 3))] :
    -1 ≤ Real.smoothTransition ((1 - x) * (4 / 3))), Real.smoothTransition.le_one _⟩

private lemma continuous_deriv_cutoff : Continuous (deriv cutoff) :=
  contDiff_cutoff.continuous_deriv (WithTop.coe_le_coe.2 le_top)

private lemma deriv_cutoff_of_lt {x : ℝ} (h : x < 1 / 4) : deriv cutoff x = 0 := by
  have : cutoff =ᶠ[𝓝 x] fun _ ↦ 1 := by
    filter_upwards [Iio_mem_nhds h] with y hy
    exact cutoff_of_le (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

private lemma deriv_cutoff_of_ge {x : ℝ} (h : 1 ≤ x) : deriv cutoff x = 0 := by
  have h1 : EqOn (deriv cutoff) 0 (Ioi 1) := fun y hy ↦ by
    have : cutoff =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < y from hy)] with t ht
      exact cutoff_of_ge (le_of_lt ht)
    rw [this.deriv_eq, deriv_const, Pi.zero_apply]
  exact h1.closure continuous_deriv_cutoff continuous_const (by rwa [closure_Ioi])

private lemma exists_abs_deriv_cutoff_le : ∃ K : ℝ, ∀ x, |deriv cutoff x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_cutoff.continuousOn
  refine ⟨max K 0, fun x ↦ ?_⟩
  rcases lt_or_ge x (1 / 4) with h | h
  · simp [deriv_cutoff_of_lt h]
  rcases le_or_gt x 1 with h' | h'
  · exact (hK x ⟨h, h'⟩).trans (le_max_left _ _)
  · simp [deriv_cutoff_of_ge h'.le]

/-- `∂̄` of a real function composed with `d(·, w)²`. -/
private lemma dbar_comp_chord_sq {φ : ℝ → ℝ} {z w : ℂ}
    (hφ : DifferentiableAt ℝ φ (chord z w ^ 2)) :
    dbar (fun x ↦ (φ (chord x w ^ 2) : ℂ)) z = ((deriv φ (chord z w ^ 2) : ℝ) : ℂ) *
      ((z - w) * (1 + z * conj w) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have hz : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hw : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun x : ℂ ↦ ‖x - w‖ ^ 2)
      (2 • (innerSL ℝ (z - w)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    ((hasFDerivAt_id z).sub_const w).norm_sq
  have h2 : HasFDerivAt (fun x : ℂ ↦ (1 + ‖x‖ ^ 2) * (1 + ‖w‖ ^ 2))
      ((1 + ‖w‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).mul_const _
  have h3 := (hasDerivAt_inv (mul_ne_zero hz hw)).comp_hasFDerivAt z h2
  have h4 := h1.mul h3
  have h5 : HasFDerivAt (fun x ↦ chord x w ^ 2) _ z :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      change chord x w ^ 2 = ‖x - w‖ ^ 2 * ((1 + ‖x‖ ^ 2) * (1 + ‖w‖ ^ 2))⁻¹
      rw [chord_sq_eq, div_eq_mul_inv])
  have h6 := Complex.ofRealCLM.hasFDerivAt.comp z (hφ.hasDerivAt.comp_hasFDerivAt z h5)
  have h7 : fderiv ℝ (fun x ↦ (φ (chord x w ^ 2) : ℂ)) z = _ := h6.fderiv
  have hzz : (1 : ℂ) + z * conj z ≠ 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hz
  have hww : (1 : ℂ) + w * conj w ≠ 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hw
  have hsq : ∀ u : ℂ, ((‖u‖ : ℂ)) ^ 2 = u * conj u := fun u ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have key : ∀ u : ℂ, ((inner ℝ u (1 : ℂ) : ℝ) : ℂ) + Complex.I * (inner ℝ u Complex.I : ℝ)
      = u := fun u ↦ by
    apply Complex.ext <;> simp [Complex.inner]
  rw [dbar, h7]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    nsmul_eq_mul, Function.comp_apply]
  push_cast
  simp only [hsq, map_sub]
  linear_combination (norm := skip) ((deriv φ (chord z w ^ 2) : ℝ) : ℂ) *
    (((1 + z * conj z) * (1 + w * conj w))⁻¹ * key (z - w) -
      (z - w) * (conj z - conj w) * (1 + w * conj w) *
        (((1 + z * conj z) * (1 + w * conj w)) ^ 2)⁻¹ * key z)
  field_simp
  ring

private lemma norm_one_add_mul_conj_le (z w : ℂ) :
    ‖1 + z * conj w‖ ≤ √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) := by
  have h1 : 0 < √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) := by positivity
  have h2 := norm_coh_le_one z w
  rwa [coh, norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, div_le_one h1] at h2

/-- The bound `|∂̄ d(·, w)²| ≤ d / (1 + |z|²)`. -/
private lemma norm_dbar_chord_le (z w : ℂ) :
    ‖(z - w) * (1 + z * conj w) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖w‖ ^ 2) : ℝ) : ℂ)‖ ≤
      chord z w / (1 + ‖z‖ ^ 2) := by
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hw : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : ‖z - w‖ = chord z w * (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) hz]
  have h2 : ‖z - w‖ * ‖1 + z * conj w‖ ≤ chord z w * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    calc ‖z - w‖ * ‖1 + z * conj w‖
        ≤ ‖z - w‖ * (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_one_add_mul_conj_le z w) (norm_nonneg _)
      _ = chord z w * ((√(1 + ‖z‖ ^ 2) * √(1 + ‖z‖ ^ 2)) *
            (√(1 + ‖w‖ ^ 2) * √(1 + ‖w‖ ^ 2))) := by rw [h1]; ring
      _ = chord z w * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
          rw [Real.mul_self_sqrt hz.le, Real.mul_self_sqrt hw.le]
  calc _ ≤ chord z w * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) * (1 + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h2 hz.le
    _ = _ := by ring

/-- The holomorphic function with value `c` at `w` attached to the kernel. -/
private noncomputable def peak (n : ℕ) (w c z : ℂ) : ℂ :=
  c * (1 + z * conj w) ^ n / (((1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ)

private lemma differentiable_peak (n : ℕ) (w c : ℂ) : Differentiable ℂ (peak n w c) := by
  unfold peak
  fun_prop

private lemma peak_self (n : ℕ) (w c : ℂ) : peak n w c w = c := by
  have h : (1 : ℂ) + w * conj w = ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h0 : (((1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by positivity))
  rw [peak, h, ← Complex.ofReal_pow, mul_div_cancel_right₀ _ h0]

private lemma norm_peak_sq_le (n : ℕ) (w c z : ℂ) :
    ‖peak n w c z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ ‖c‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n := by
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hw : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : ‖1 + z * conj w‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_mul_conj_le z w) 2
    rwa [mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hw.le] at this
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 n
  rw [peak, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hw.le n), div_pow, mul_pow, pow_right_comm,
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖c‖ ^ 2 * (‖1 + z * conj w‖ ^ 2) ^ n * (1 + ‖w‖ ^ 2) ^ n
      ≤ ‖c‖ ^ 2 * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) ^ n * (1 + ‖w‖ ^ 2) ^ n := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The smooth interpolant `∑ χ(d(z, w)² / r²) · (peak at w)`. -/
private noncomputable def interpolant (n : ℕ) (r : ℝ) (Λ : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ Λ, (cutoff (chord z w ^ 2 / r ^ 2) : ℂ) * peak n w (v w) z

section Interpolant

variable {n : ℕ} {r : ℝ} {Λ : Finset ℂ} {v : ℂ → ℂ}

private lemma contDiff_cutoff_chord (w : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ (cutoff (chord z w ^ 2 / r ^ 2) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_cutoff.comp ((contDiff_chord_sq w).div_const _))

private lemma contDiff_interpolant : ContDiff ℝ (⊤ : ℕ∞) (interpolant n r Λ v) := by
  refine ContDiff.sum fun w _ ↦ (contDiff_cutoff_chord w).mul ?_
  exact ((differentiable_peak n w (v w)).contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ

private lemma cutoff_chord_of_le (hr : 0 < r) {z w : ℂ} (h : r ≤ chord z w) :
    cutoff (chord z w ^ 2 / r ^ 2) = 0 := by
  refine cutoff_of_ge ?_
  rw [one_le_div (pow_pos hr 2)]
  exact pow_le_pow_left₀ hr.le h 2

/-- Near the disc of `w₀` only the term of `w₀` survives. -/
private lemma interpolant_eq (hr : 0 < r) (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w)
    {z w₀ : ℂ} (hw₀ : w₀ ∈ Λ) (h : chord z w₀ < r) :
    interpolant n r Λ v z = (cutoff (chord z w₀ ^ 2 / r ^ 2) : ℂ) * peak n w₀ (v w₀) z := by
  refine Finset.sum_eq_single_of_mem w₀ hw₀ fun w hw hne ↦ ?_
  have : r ≤ chord z w := le_of_not_gt fun h' ↦ hne (eq_of_chord_lt hs hw hw₀ h' h)
  rw [cutoff_chord_of_le hr this, Complex.ofReal_zero, zero_mul]

private lemma interpolant_eventuallyEq (hr : 0 < r)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w) {w₀ : ℂ} (hw₀ : w₀ ∈ Λ) :
    interpolant n r Λ v =ᶠ[𝓝 w₀] peak n w₀ (v w₀) := by
  have h0 : chord w₀ w₀ ^ 2 = 0 := by rw [chord_eq_zero_iff.2 rfl, zero_pow two_ne_zero]
  have hc := (contDiff_chord_sq w₀).continuous.continuousAt (x := w₀)
  have h1 : ∀ᶠ z in 𝓝 w₀, chord z w₀ ^ 2 < r ^ 2 / 4 :=
    hc.eventually (gt_mem_nhds (by
      change chord w₀ w₀ ^ 2 < r ^ 2 / 4
      rw [h0]
      positivity))
  filter_upwards [h1] with z hz
  have h2 : chord z w₀ < r := (pow_lt_pow_iff_left₀ (chord_nonneg _ _) hr.le two_ne_zero).1
    (by nlinarith [pow_pos hr 2])
  have h3 : chord z w₀ ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hr 2)]
    linarith
  rw [interpolant_eq hr hs hw₀ h2, cutoff_of_le h3, Complex.ofReal_one, one_mul]

private lemma norm_interpolant_sq_le (hr : 0 < r)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w) (z : ℂ) :
    ‖interpolant n r Λ v z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤
      ∑ w ∈ Λ, (chordDisc w r).indicator (fun _ ↦ ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n) z := by
  have h0 : ∀ w ∈ Λ,
      0 ≤ (chordDisc w r).indicator (fun _ ↦ ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n) z :=
    fun w _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  by_cases h : ∃ w ∈ Λ, chord z w < r
  · obtain ⟨w, hw, h⟩ := h
    refine le_trans ?_ (Finset.single_le_sum h0 hw)
    rw [indicator_of_mem (show z ∈ chordDisc w r from h), interpolant_eq hr hs hw h, norm_mul,
      Complex.norm_real, mul_pow, Real.norm_eq_abs]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (norm_peak_sq_le n w (v w) z)
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_cutoff_le_one _))
  · push Not at h
    have : interpolant n r Λ v z = 0 := Finset.sum_eq_zero fun w hw ↦ by
      rw [cutoff_chord_of_le hr (h w hw), Complex.ofReal_zero, zero_mul]
    rw [this, norm_zero, zero_pow two_ne_zero, zero_div]
    exact Finset.sum_nonneg h0

private lemma dbar_interpolant (z : ℂ) : dbar (interpolant n r Λ v) z =
    ∑ w ∈ Λ, ((deriv cutoff (chord z w ^ 2 / r ^ 2) : ℝ) : ℂ) / (r ^ 2 : ℝ) *
      ((z - w) * (1 + z * conj w) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖w‖ ^ 2) : ℝ) : ℂ)) *
        peak n w (v w) z := by
  have hχ : ∀ w, DifferentiableAt ℝ (fun x ↦ (cutoff (chord x w ^ 2 / r ^ 2) : ℂ)) z := fun w ↦
    (contDiff_cutoff_chord w).contDiffAt.differentiableAt (by simp)
  have hp : ∀ w, DifferentiableAt ℝ (peak n w (v w)) z := fun w ↦
    (differentiable_peak n w (v w) z).restrictScalars ℝ
  have hsum : dbar (interpolant n r Λ v) z =
      ∑ w ∈ Λ, dbar (fun x ↦ (cutoff (chord x w ^ 2 / r ^ 2) : ℂ) * peak n w (v w) x) z := by
    unfold interpolant dbar
    rw [fderiv_fun_sum fun w _ ↦ by exact (hχ w).mul (hp w)]
    simp only [_root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hd : HasDerivAt (fun t ↦ cutoff (t / r ^ 2))
      (deriv cutoff (chord z w ^ 2 / r ^ 2) * (r ^ 2)⁻¹) (chord z w ^ 2) := by
    have h1 : HasDerivAt cutoff (deriv cutoff (chord z w ^ 2 / r ^ 2))
        (chord z w ^ 2 / r ^ 2) :=
      (contDiff_cutoff.differentiable (by simp) _).hasDerivAt
    have h2 := (hasDerivAt_id' (chord z w ^ 2)).div_const (r ^ 2)
    rw [one_div] at h2
    exact HasDerivAt.comp (h₂ := cutoff) (h := fun t ↦ t / r ^ 2) (chord z w ^ 2) h1 h2
  rw [dbar_mul (hχ w) (hp w), dbar_eq_zero_of_differentiableAt (differentiable_peak n w (v w) z),
    mul_zero, add_zero,
    dbar_comp_chord_sq (φ := fun t ↦ cutoff (t / r ^ 2)) hd.differentiableAt, hd.deriv]
  push_cast
  ring

/-- Where `∂̄` does not vanish, `z` is in the ring `r / 2 ≤ d(z, w) < r` of some point. -/
private lemma exists_ring_of_dbar_ne_zero (hr : 0 < r) {z : ℂ}
    (h : dbar (interpolant n r Λ v) z ≠ 0) :
    ∃ w ∈ Λ, r / 2 ≤ chord z w ∧ chord z w < r := by
  rw [dbar_interpolant] at h
  obtain ⟨w, hw, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : deriv cutoff (chord z w ^ 2 / r ^ 2) ≠ 0 := fun h1 ↦ h0 (by simp [h1])
  have h2 : 1 / 4 ≤ chord z w ^ 2 / r ^ 2 := le_of_not_gt (mt deriv_cutoff_of_lt h1)
  have h3 : chord z w ^ 2 / r ^ 2 < 1 := lt_of_not_ge (mt deriv_cutoff_of_ge h1)
  rw [le_div_iff₀ (pow_pos hr 2)] at h2
  rw [div_lt_one (pow_pos hr 2)] at h3
  refine ⟨w, hw, ?_, (pow_lt_pow_iff_left₀ (chord_nonneg _ _) hr.le two_ne_zero).1 h3⟩
  exact (pow_le_pow_iff_left₀ (by positivity) (chord_nonneg _ _) two_ne_zero).1 (by linarith)

private lemma norm_dbar_interpolant_sq_le (hr : 0 < r)
    (hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w) {K : ℝ}
    (hK : ∀ x, |deriv cutoff x| ≤ K) (z : ℂ) :
    (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar (interpolant n r Λ v) z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤
      ∑ w ∈ Λ, (chordDisc w r).indicator
        (fun _ ↦ K ^ 2 / r ^ 2 * (‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n)) z := by
  have h0 : ∀ w ∈ Λ, 0 ≤ (chordDisc w r).indicator
      (fun _ ↦ K ^ 2 / r ^ 2 * (‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n)) z :=
    fun w _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  by_cases h : dbar (interpolant n r Λ v) z = 0
  · rw [h, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div]
    exact Finset.sum_nonneg h0
  obtain ⟨w, hw, -, h1⟩ := exists_ring_of_dbar_ne_zero hr h
  refine le_trans ?_ (Finset.single_le_sum h0 hw)
  rw [indicator_of_mem (show z ∈ chordDisc w r from h1)]
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hsingle : dbar (interpolant n r Λ v) z =
      ((deriv cutoff (chord z w ^ 2 / r ^ 2) : ℝ) : ℂ) / (r ^ 2 : ℝ) *
      ((z - w) * (1 + z * conj w) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖w‖ ^ 2) : ℝ) : ℂ)) *
        peak n w (v w) z := by
    rw [dbar_interpolant]
    refine Finset.sum_eq_single_of_mem w hw fun u hu hne ↦ ?_
    have : r ≤ chord z u := le_of_not_gt fun h' ↦ hne (eq_of_chord_lt hs hu hw h' h1)
    have h2 : 1 ≤ chord z u ^ 2 / r ^ 2 := by
      rw [one_le_div (pow_pos hr 2)]
      exact pow_le_pow_left₀ hr.le this 2
    rw [deriv_cutoff_of_ge h2, Complex.ofReal_zero, zero_div, zero_mul, zero_mul]
  have hb : (1 + ‖z‖ ^ 2) * ‖dbar (interpolant n r Λ v) z‖ ≤ K / r * ‖peak n w (v w) z‖ := by
    rw [hsingle, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg r), Real.norm_eq_abs]
    calc (1 + ‖z‖ ^ 2) * (|deriv cutoff (chord z w ^ 2 / r ^ 2)| / r ^ 2 *
          ‖(z - w) * (1 + z * conj w) / (((1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖w‖ ^ 2) : ℝ) : ℂ)‖ *
          ‖peak n w (v w) z‖)
        ≤ (1 + ‖z‖ ^ 2) * (K / r ^ 2 * (r / (1 + ‖z‖ ^ 2)) * ‖peak n w (v w) z‖) := by
          gcongr
          · exact hK _
          · exact (norm_dbar_chord_le z w).trans (div_le_div_of_nonneg_right h1.le hz.le)
      _ = K / r * ‖peak n w (v w) z‖ := by field_simp
  have hb2 := pow_le_pow_left₀ (mul_nonneg hz.le (norm_nonneg _)) hb 2
  rw [mul_pow, mul_pow, div_pow] at hb2
  calc _ ≤ K ^ 2 / r ^ 2 * ‖peak n w (v w) z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n :=
        div_le_div_of_nonneg_right hb2 (by positivity)
    _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (norm_peak_sq_le n w (v w) z) (by positivity)

end Interpolant

/-- A nonnegative continuous function below a sum of constants on discs of radius `r`. -/
private lemma integral_le_of_le_sum_indicator {r : ℝ} (hr : 0 ≤ r) {Λ : Finset ℂ} {g : ℂ → ℝ}
    {c : ℂ → ℝ} (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z) (hc : ∀ w, 0 ≤ c w)
    (h : ∀ z, g z ≤ ∑ w ∈ Λ, (chordDisc w r).indicator (fun _ ↦ c w) z) :
    Integrable g sphereMeasure ∧ ∫ z, g z ∂sphereMeasure ≤ r ^ 2 * ∑ w ∈ Λ, c w := by
  have hi : ∀ w ∈ Λ, Integrable ((chordDisc w r).indicator fun _ ↦ c w) sphereMeasure :=
    fun w _ ↦ (integrable_const _).indicator (measurableSet_chordDisc w r)
  have hsum := integrable_finsetSum Λ hi
  have hgi : Integrable g sphereMeasure :=
    hsum.mono' hg.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (h0 z)]
      exact h z)
  refine ⟨hgi, (integral_mono hgi hsum h).trans ?_⟩
  rw [integral_finsetSum Λ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_chordDisc w r), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sphereMeasure_real_chordDisc_le w hr) (hc w)

/-- A smooth function with given values at separated points, holomorphic near them, with the natural
estimates. -/
theorem exists_smooth_interpolant {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset ℂ,
      (∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε / √n ≤ chord z w) → ∀ v : ℂ → ℂ, ∃ f : ℂ → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ w ∈ Λ, f w = v w) ∧
        (∀ w ∈ Λ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ f z) ∧
        (∃ M : ℝ, ∀ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤ M) ∧
        (∀ z, dbar f z ≠ 0 → ∀ w ∈ Λ, ε / (4 * √n) ≤ chord z w) ∧
        ∫ z, ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
          C / n * ∑ w ∈ Λ, ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n ∧
        Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
          sphereMeasure ∧
        ∫ z, (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure ≤
          C * ∑ w ∈ Λ, ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_cutoff_le
  refine ⟨ε ^ 2 / 4 + K ^ 2 + 1, by positivity, fun n hn Λ hsep v ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set r := ε / (2 * √n) with hrdef
  have hr : 0 < r := by positivity
  have hs : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → 2 * r ≤ chord z w := fun z hz w hw hne ↦ by
    refine le_trans (le_of_eq ?_) (hsep z hz w hw hne)
    rw [hrdef]
    field_simp
  set A : ℂ → ℝ := fun w ↦ ‖v w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n
  have hA0 : ∀ w, 0 ≤ A w := fun w ↦ by positivity
  have hsA : 0 ≤ ∑ w ∈ Λ, A w := Finset.sum_nonneg fun w _ ↦ hA0 w
  set f := interpolant n r Λ v with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_interpolant
  have hD : Continuous fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ n := by fun_prop
  have hD0 : ∀ z : ℂ, (1 + ‖z‖ ^ 2) ^ n ≠ 0 := fun z ↦ pow_ne_zero _ (by positivity)
  have h0 := integral_le_of_le_sum_indicator (Λ := Λ) (c := A)
    (g := fun z ↦ ‖f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) hr.le
    ((hfs.continuous.norm.pow 2).div hD hD0) (fun z ↦ by positivity) hA0
    (norm_interpolant_sq_le hr hs)
  have hdc : Continuous (dbar f) :=
    AnalysisToolkit.continuous_dbar (hfs.of_le (WithTop.coe_le_coe.2 le_top))
  have hD2 : Continuous fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ 2 := by fun_prop
  have h1 := integral_le_of_le_sum_indicator (Λ := Λ) (c := fun w ↦ K ^ 2 / r ^ 2 * A w)
    (g := fun z ↦ (1 + ‖z‖ ^ 2) ^ 2 * ‖dbar f z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n) hr.le
    ((hD2.mul (hdc.norm.pow 2)).div hD hD0)
    (fun z ↦ by positivity) (fun w ↦ mul_nonneg (by positivity) (hA0 w))
    (norm_dbar_interpolant_sq_le hr hs hK)
  refine ⟨f, hfs, fun w hw ↦ ?_, fun w hw ↦ ?_, ⟨∑ w ∈ Λ, A w, fun z ↦ ?_⟩, fun z hz w hw ↦ ?_,
    h0.2.trans ?_, h1.1, h1.2.trans ?_⟩
  · rw [hf, (interpolant_eventuallyEq hr hs hw).self_of_nhds, peak_self]
  · filter_upwards [(interpolant_eventuallyEq (n := n) (v := v) hr hs hw).eventuallyEq_nhds]
      with z hz
    exact (differentiable_peak n w (v w) z).congr_of_eventuallyEq hz
  · refine (norm_interpolant_sq_le hr hs z).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    exact indicator_le_self' (fun _ _ ↦ hA0 w) z
  · have hq : ε / (4 * √n) = r / 2 := by
      rw [hrdef]
      field_simp
      ring
    rw [hq]
    obtain ⟨u, hu, h2, h3⟩ := exists_ring_of_dbar_ne_zero hr hz
    rcases eq_or_ne u w with rfl | hne
    · exact h2
    have h4 := chord_triangle u z w
    rw [chord_comm u z] at h4
    linarith [hs u hu w hw hne]
  · have he : r ^ 2 = ε ^ 2 / 4 / n := by
      rw [hrdef, div_pow, mul_pow, Real.sq_sqrt hn0.le]
      ring
    rw [he]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn0.le) hsA
    linarith [sq_nonneg K]
  · rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    refine mul_le_mul_of_nonneg_right ?_ hsA
    linarith [sq_nonneg ε]

end SamplingPolynomials
