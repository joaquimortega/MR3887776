/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Chordal
import SamplingPolynomials.Sphere
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The Kantorovich–Wasserstein distance (p. 377)

The equality `W = W̃` of (2.2), the duality of Kantorovich and Rubinstein, transport plans of the
form `∑ δ_a × w_a dV`, and weak inequalities tested on Lipschitz functions, for compact metric
spaces and for the plane with the chordal distance. See `blueprint/C_transport.md`.

## Implementation notes

* The chordal versions of the duality and of (2.2) are transferred to the sphere with
  `invStereo`. The chordal versions of the weak inequalities are the metric ones for the metric
  space given by `exists_metricSpace_chord`, whose distance is `chord` and whose topology is the
  usual one of `ℂ`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

section Plans

variable {X : Type*} [MeasurableSpace X]

/-- The measure `m⁻¹ ∑ δ_z` over `m > 0` points is a probability measure. -/
theorem isProbabilityMeasure_pointMeasure {Λ : Finset X} (hΛ : Λ.Nonempty) :
    IsProbabilityMeasure (pointMeasure Λ.card Λ) := ⟨by
  have hm0 : (Λ.card : ℝ≥0∞) ≠ 0 := by simpa using hΛ.ne_empty
  simp [pointMeasure, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)]⟩

/-- The Kantorovich–Wasserstein distance for a symmetric cost is symmetric. -/
theorem wasserstein_comm {d : X → X → ℝ} (hd : Measurable fun p : X × X ↦ d p.1 p.2)
    (hsymm : ∀ x y, d x y = d y x) (μ ν : Measure X) : wasserstein d μ ν = wasserstein d ν μ := by
  have key : ∀ μ ν : Measure X, wasserstein d μ ν ≤ wasserstein d ν μ := fun μ ν ↦ by
    refine le_iInf fun ρ ↦ le_iInf₂ fun h1 h2 ↦ ?_
    refine iInf_le_of_le (ρ.map Prod.swap) (iInf₂_le_of_le ?_ ?_ (le_of_eq ?_))
    · rw [Measure.map_map measurable_fst measurable_swap]
      exact h2
    · rw [Measure.map_map measurable_snd measurable_swap]
      exact h1
    · rw [lintegral_map hd.ennreal_ofReal measurable_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, hsymm]
  exact le_antisymm (key μ ν) (key ν μ)

-- The first part of `complexWasserstein_eq_wasserstein` of
-- `MR3831027/BetaEnsembles/Transport.lean`.
/-- A transport plan is a complex one, so `W̃ ≤ W`. -/
private lemma complexWasserstein_le_wasserstein (d : X → X → ℝ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] : complexWasserstein d μ ν ≤ wasserstein d μ ν := by
  refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
  have : IsProbabilityMeasure ρ := by
    have : IsProbabilityMeasure (ρ.map Prod.fst) := h1 ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  set c : ComplexMeasure (X × X) := ρ.toSignedMeasure.toComplexMeasure 0 with hc
  have hcE : ∀ E, MeasurableSet E → c E = (ρ.real E : ℂ) := fun E hE ↦ by
    rw [hc, SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable hE]
    rfl
  refine iInf_le_of_le c (iInf_le_of_le (fun A hA ↦ ?_) (iInf_le_of_le (fun A hA ↦ ?_)
    (lintegral_mono' (VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_) le_rfl)))
  · rw [hcE _ (hA.prod .univ), ← h1, map_measureReal_apply measurable_fst hA, prod_univ]
  · rw [hcE _ (MeasurableSet.univ.prod hA), ← h2, map_measureReal_apply measurable_snd hA,
      univ_prod]
  · rw [hcE E hE, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg, ofReal_measureReal]

-- Adapted from `wasserstein_le_of_complex_coupling` of
-- `MR3459956/FeketeManifolds/Abstract/Wasserstein.lean`, for a general cost.
/-- The bound of the difference of the integrals of a `d`-Lipschitz function by the cost of a
complex plan `∑ₐ δₐ × (w a) dV`. -/
private lemma integral_sub_le_of_plan {μ ν V : Measure X} {F : Finset X} {w : X → X → ℂ}
    {d : X → X → ℝ} {f : X → ℝ} (hw : ∀ a ∈ F, Integrable (w a) V)
    (hd : ∀ a, Measurable (d a)) (hdB : ∃ B, ∀ a y, |d a y| ≤ B) (hf : Measurable f)
    (hfB : ∃ B, ∀ x, |f x| ≤ B) (hfd : ∀ a y, |f a - f y| ≤ d a y)
    (hμ : ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ ∑ a ∈ F, ∫ y, d a y * ‖w a y‖ ∂V := by
  obtain ⟨M, hM⟩ := hfB
  obtain ⟨D, hD⟩ := hdB
  have hfw : ∀ a ∈ F, Integrable (fun y ↦ (f y : ℂ) * w a y) V := fun a ha ↦
    (hw a ha).bdd_mul (c := M)
      (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa using hM y)
  have hsum : ∫ y, (f y : ℂ) * ∑ a ∈ F, w a y ∂V = ∑ a ∈ F, ∫ y, (f y : ℂ) * w a y ∂V := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum F hfw
  rw [hμ, hν, hsum, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_))
  rw [← integral_const_mul, ← integral_sub ((hw a ha).const_mul _) (hfw a ha)]
  have hdw : Integrable (fun y ↦ d a y * ‖w a y‖) V :=
    (hw a ha).norm.bdd_mul (c := D) (hd a).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa using hD a y)
  refine norm_integral_le_of_norm_le hdw (ae_of_all _ fun y ↦ ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact hfd a y

end Plans

section Compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

-- Copied from `MR3459956/FeketeManifolds/Abstract/Wasserstein.lean` (there private).
omit [CompactSpace X] in
/-- The distance `wasserstein dist` is the `1`-Wasserstein distance of Tau Ceti. -/
private lemma wasserstein_eq_wassersteinEDist [SecondCountableTopology X] (μ ν : Measure X) :
    wasserstein dist μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  have hn : ∀ ρ : Measure (X × X),
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 ρ =
        ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂ρ := fun ρ ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [← edist_dist]
    rfl
  refine le_antisymm (TauCeti.le_wassersteinEDist fun ρ hρ ↦ ?_)
    (le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_)
  · rw [hn]
    exact iInf_le_of_le ρ (iInf_le_of_le hρ.fst_eq (iInf_le _ hρ.snd_eq))
  · exact (TauCeti.wassersteinEDist_le ⟨h1, h2⟩ 1).trans_eq (hn ρ)

-- Copied from `MR3831027/BetaEnsembles/Transport.lean`.
/-- The duality theorem of Kantorovich and Rubinstein (p. 381) on a compact space. -/
theorem wasserstein_eq_iSup : wasserstein dist μ ν =
    ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine le_antisymm (iSup₂_mono fun f _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
    (iSup₂_le fun f hf ↦ ?_)
  have key : ∀ g : X → ℝ, LipschitzWith 1 g → ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) :=
    fun g hg ↦ le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) ↦
      ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν)) g hg
  rcases abs_cases (∫ x, f x ∂μ - ∫ x, f x ∂ν) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact key f hf
  · refine le_of_eq_of_le ?_ (key (-f) hf.neg)
    simp only [Pi.neg_apply, integral_neg]
    ring_nf

-- The next two lemmas and theorem are copied from `MR3831027/BetaEnsembles/Transport.lean`.
/-- An upper bound for the differences of integrals of Lipschitz functions bounds `W`. -/
private lemma wasserstein_le_of_forall {B : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    wasserstein dist μ ν ≤ ENNReal.ofReal B := by
  rw [wasserstein_eq_wassersteinEDist, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (h f hf)

/-- The displayed inequality of p. 381: a signed measure with marginals `μ` and `ν` bounds the
distance through its total variation. -/
private lemma wasserstein_le_of_signed (r : SignedMeasure (X × X))
    (h1 : ∀ A, MeasurableSet A → r (A ×ˢ univ) = μ.real A)
    (h2 : ∀ A, MeasurableSet A → r (univ ×ˢ A) = ν.real A) :
    wasserstein dist μ ν ≤ ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂r.totalVariation := by
  set rp := r.toJordanDecomposition.posPart
  set rm := r.toJordanDecomposition.negPart
  have htv : r.totalVariation = rp + rm := rfl
  have hr : ∀ E, MeasurableSet E → r E = rp.real E - rm.real E := fun E hE ↦ by
    conv_lhs => rw [← r.toSignedMeasure_toJordanDecomposition]
    exact Measure.toSignedMeasure_sub_apply hE
  have hmarg : ∀ (q : X × X → X), Measurable q → ∀ (κ : Measure X) [IsFiniteMeasure κ],
      (∀ A, MeasurableSet A → r (q ⁻¹' A) = κ.real A) → ∀ f : X → ℝ, Continuous f →
      ∫ x, f x ∂κ = ∫ p, f (q p) ∂rp - ∫ p, f (q p) ∂rm := by
    intro q hq κ _ h f hf
    have hm : rp.map q = κ + rm.map q := by
      ext A hA
      rw [add_apply, Measure.map_apply hq hA, Measure.map_apply hq hA,
        ← ofReal_measureReal (μ := rp), ← ofReal_measureReal (μ := κ),
        ← ofReal_measureReal (μ := rm),
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
      congr 1
      have := (hr _ (hq hA)).symm.trans (h A hA)
      linarith
    have := congrArg (fun ρ : Measure X ↦ ∫ x, f x ∂ρ) hm
    simp only [integral_add_measure (μ := κ) hf.integrable_of_compactSpace
      hf.integrable_of_compactSpace] at this
    rw [integral_map hq.aemeasurable hf.aestronglyMeasurable,
      integral_map hq.aemeasurable hf.aestronglyMeasurable] at this
    linarith
  have hd : Continuous fun p : X × X ↦ dist p.1 p.2 := continuous_dist
  have hint : ∀ {g : X × X → ℝ}, Continuous g → ∀ (ρ : Measure (X × X)) [IsFiniteMeasure ρ],
      Integrable g ρ := fun hg _ _ ↦ hg.integrable_of_compactSpace
  have hfin : ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂r.totalVariation =
      ENNReal.ofReal (∫ p, dist p.1 p.2 ∂r.totalVariation) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint hd _) (ae_of_all _ fun _ ↦ dist_nonneg)]
  rw [hfin]
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have hf1 : Continuous fun p : X × X ↦ f p.1 := hf.continuous.comp continuous_fst
  have hf2 : Continuous fun p : X × X ↦ f p.2 := hf.continuous.comp continuous_snd
  rw [hmarg Prod.fst measurable_fst μ (fun A hA ↦ by rw [← prod_univ]; exact h1 A hA) f
      hf.continuous,
    hmarg Prod.snd measurable_snd ν (fun A hA ↦ by rw [← univ_prod]; exact h2 A hA) f
      hf.continuous, htv, integral_add_measure (hint hd _) (hint hd _)]
  have key : ∀ (ρ : Measure (X × X)) [IsFiniteMeasure ρ],
      |∫ p, f p.1 ∂ρ - ∫ p, f p.2 ∂ρ| ≤ ∫ p, dist p.1 p.2 ∂ρ := fun ρ _ ↦ by
    rw [← integral_sub (hint hf1 ρ) (hint hf2 ρ), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint hd ρ) (ae_of_all _ fun p ↦ ?_)
    simpa [Real.dist_eq] using hf.dist_le_mul p.1 p.2
  have hp := (abs_le.1 (key rp)).2
  have hm := (abs_le.1 (key rm)).1
  linarith

/-- The equality (2.2) on a compact space. -/
theorem wasserstein_eq_complexWasserstein :
    wasserstein dist μ ν = complexWasserstein dist μ ν := by
  refine le_antisymm ?_ (complexWasserstein_le_wasserstein dist μ ν)
  refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
  set r : SignedMeasure (X × X) := ComplexMeasure.re ρ
  refine (wasserstein_le_of_signed (μ := μ) (ν := ν) r (fun A hA ↦ ?_) (fun A hA ↦ ?_)).trans
    (lintegral_mono' ?_ le_rfl)
  · change (ρ (A ×ˢ univ)).re = _
    rw [h1 A hA, Complex.ofReal_re]
  · change (ρ (univ ×ˢ A)).re = _
    rw [h2 A hA, Complex.ofReal_re]
  · rw [SignedMeasure.totalVariation_eq_variation]
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦
      le_trans ?_ (VectorMeasure.eNorm_measure_le_variation ρ E)
    change ‖(ρ E).re‖ₑ ≤ ‖ρ E‖ₑ
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

/-- The distance `W` is bounded by the cost of the complex plan `∑ₐ δₐ × (w a) dV`. -/
theorem wasserstein_le_of_plan {V : Measure X} {F : Finset X} {w : X → X → ℂ}
    (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein dist μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, dist a y * ‖w a y‖ ∂V) := by
  refine wasserstein_le_of_forall fun f hf ↦ ?_
  have hfc := hf.continuous
  obtain ⟨M, hM⟩ := (isCompact_range hfc.norm).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_range (continuous_dist (α := X))).bddAbove
  refine integral_sub_le_of_plan hw (fun a ↦ (continuous_const.dist continuous_id).measurable)
    ⟨D, fun a y ↦ ?_⟩ hfc.measurable ⟨M, fun x ↦ hM ⟨x, rfl⟩⟩
    (fun a y ↦ by simpa [Real.dist_eq] using hf.dist_le_mul a y) (hμ f hfc) (hν f hfc)
  rw [abs_of_nonneg dist_nonneg]
  exact hD ⟨(a, y), rfl⟩

end Compact

section Sphere

variable (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Pushing to the sphere doubles `W`: the transport plans between the images are images. -/
private lemma wasserstein_map_invStereo :
    wasserstein dist (μ.map invStereo) (ν.map invStereo) = 2 * wasserstein chord μ ν := by
  have hj := measurableEmbedding_invStereo
  have hJ : MeasurableEmbedding (Prod.map invStereo invStereo) := hj.prodMap hj
  have hcost : ∀ ρ : Measure (ℂ × ℂ),
      ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂ρ.map (Prod.map invStereo invStereo) =
        2 * ∫⁻ p, ENNReal.ofReal (chord p.1 p.2) ∂ρ := fun ρ ↦ by
    rw [hJ.lintegral_map, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    simp only [Prod.map_fst, Prod.map_snd, dist_invStereo, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
  have hfst : ∀ ρ : Measure (ℂ × ℂ), (ρ.map (Prod.map invStereo invStereo)).map Prod.fst =
      (ρ.map Prod.fst).map invStereo := fun ρ ↦ by
    rw [Measure.map_map measurable_fst hJ.measurable, Measure.map_map hj.measurable measurable_fst,
      Prod.map_fst']
  have hsnd : ∀ ρ : Measure (ℂ × ℂ), (ρ.map (Prod.map invStereo invStereo)).map Prod.snd =
      (ρ.map Prod.snd).map invStereo := fun ρ ↦ by
    rw [Measure.map_map measurable_snd hJ.measurable, Measure.map_map hj.measurable measurable_snd,
      Prod.map_snd']
  have hinj : ∀ κ κ' : Measure ℂ, κ.map invStereo = κ'.map invStereo → κ = κ' := fun κ κ' h ↦ by
    rw [← hj.comap_map κ, h, hj.comap_map]
  apply le_antisymm
  · simp only [wasserstein.eq_def chord, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    rw [← hcost]
    exact iInf_le_of_le _ (iInf_le_of_le (by rw [hfst, h1]) (iInf_le _ (by rw [hsnd, h2])))
  · refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    have hae : ∀ (q : S2 × S2 → S2), Measurable q → ∀ κ : Measure ℂ,
        ρ.map q = κ.map invStereo → ∀ᵐ p ∂ρ, q p ∈ range invStereo := fun q hq κ h ↦ by
      refine ae_of_ae_map (p := (· ∈ range invStereo)) hq.aemeasurable ?_
      rw [h]
      exact hj.ae_map_iff.2 (ae_of_all _ fun z ↦ mem_range_self z)
    have hρ : (ρ.comap (Prod.map invStereo invStereo)).map (Prod.map invStereo invStereo) = ρ := by
      rw [hJ.map_comap, range_prodMap]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [hae _ measurable_fst μ h1, hae _ measurable_snd ν h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    set ρ' := ρ.comap (Prod.map invStereo invStereo)
    rw [← hρ, hcost]
    gcongr
    refine iInf_le_of_le ρ' (iInf_le_of_le (hinj _ _ ?_) (iInf_le _ (hinj _ _ ?_)))
    · rw [← hfst, hρ, h1]
    · rw [← hsnd, hρ, h2]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The variation of an image is at most the image of the variation, so pushing to the sphere at
most doubles `W̃`. -/
private lemma complexWasserstein_map_invStereo_le :
    complexWasserstein dist (μ.map invStereo) (ν.map invStereo) ≤
      2 * complexWasserstein chord μ ν := by
  have hj := measurableEmbedding_invStereo
  have hJ : MeasurableEmbedding (Prod.map invStereo invStereo) := hj.prodMap hj
  simp only [complexWasserstein.eq_def chord,
    ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
  refine iInf_le_of_le (ρ.map (Prod.map invStereo invStereo))
    (iInf_le_of_le (fun A hA ↦ ?_) (iInf_le_of_le (fun A hA ↦ ?_) ?_))
  · rw [VectorMeasure.map_apply _ hJ.measurable (hA.prod .univ), preimage_prod_map_prod,
      preimage_univ, h1 _ (hj.measurable hA), map_measureReal_apply hj.measurable hA]
  · rw [VectorMeasure.map_apply _ hJ.measurable (MeasurableSet.univ.prod hA),
      preimage_prod_map_prod, preimage_univ, h2 _ (hj.measurable hA),
      map_measureReal_apply hj.measurable hA]
  · refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
    rw [hJ.lintegral_map, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    simp only [Prod.map_fst, Prod.map_snd, dist_invStereo, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]

end Sphere

section Chordal

variable {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A function that is Lipschitz for the chordal distance is continuous. -/
private lemma continuous_of_abs_sub_le_chord {f : ℂ → ℝ} {L : ℝ}
    (h : ∀ z w, |f z - f w| ≤ L * chord z w) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun w ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun z ↦ L * chord z w :=
    continuous_const.mul (continuous_chord.comp (continuous_id.prodMk continuous_const))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ h z w) ?_
  simpa [(chord_eq_zero_iff (z := w)).2 rfl] using hc.tendsto w

/-- A function that is `1`-Lipschitz for the chordal distance is bounded. -/
private lemma exists_abs_le_of_abs_sub_le_chord {f : ℂ → ℝ}
    (h : ∀ z w, |f z - f w| ≤ chord z w) : ∃ B, ∀ x, |f x| ≤ B := by
  refine ⟨|f 0| + 1, fun x ↦ ?_⟩
  have h1 := (h x 0).trans (chord_le_one x 0)
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- The duality theorem of Kantorovich and Rubinstein for the chordal distance. -/
theorem wasserstein_chord_eq_iSup : wasserstein chord μ ν =
    ⨆ (f : ℂ → ℝ) (_ : ∀ z w, |f z - f w| ≤ chord z w),
      ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  apply le_antisymm
  · have hj := measurableEmbedding_invStereo
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hj.measurable.aemeasurable).2
      inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hj.measurable.aemeasurable).2
      inferInstance
    refine (ENNReal.mul_le_mul_iff_right (two_ne_zero' ℝ≥0∞) ENNReal.ofNat_ne_top).1 ?_
    rw [← wasserstein_map_invStereo, wasserstein_eq_iSup]
    refine iSup₂_le fun F hF ↦ ?_
    have hf : ∀ z w, |F (invStereo z) / 2 - F (invStereo w) / 2| ≤ chord z w := fun z w ↦ by
      have h := hF.dist_le_mul (invStereo z) (invStereo w)
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_invStereo] at h
      rw [← sub_div, abs_div, abs_two]
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_iSup₂_of_le _ hf le_rfl) 2)
    rw [hj.integral_map, hj.integral_map, integral_div, integral_div, ← sub_div, abs_div,
      abs_two, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  · refine iSup₂_le fun f hf ↦ le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    have : IsProbabilityMeasure ρ := by
      have : IsProbabilityMeasure (ρ.map Prod.fst) := h1 ▸ inferInstance
      exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    have hfc : Continuous f := continuous_of_abs_sub_le_chord (L := 1) (by simpa using hf)
    obtain ⟨B, hB⟩ := exists_abs_le_of_abs_sub_le_chord hf
    have hi : ∀ q : ℂ × ℂ → ℂ, Measurable q → Integrable (fun p ↦ f (q p)) ρ := fun q hq ↦
      .of_bound (hfc.measurable.comp hq).aestronglyMeasurable B (ae_of_all _ fun p ↦ hB _)
    have hd : Integrable (fun p : ℂ × ℂ ↦ chord p.1 p.2) ρ :=
      .of_bound continuous_chord.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (chord_nonneg _ _)]
        exact chord_le_one _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ fun p ↦ chord_nonneg _ _), ← h1,
      ← h2, integral_map measurable_fst.aemeasurable hfc.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hfc.aestronglyMeasurable,
      ← integral_sub (hi _ measurable_fst) (hi _ measurable_snd), ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal
      (norm_integral_le_of_norm_le hd (ae_of_all _ fun p ↦ hf p.1 p.2))

/-- The equality (2.2) for the chordal distance. -/
theorem wasserstein_chord_eq_complexWasserstein :
    wasserstein chord μ ν = complexWasserstein chord μ ν := by
  refine le_antisymm ?_ (complexWasserstein_le_wasserstein chord μ ν)
  have hj := measurableEmbedding_invStereo
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hj.measurable.aemeasurable).2
    inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hj.measurable.aemeasurable).2
    inferInstance
  refine (ENNReal.mul_le_mul_iff_right (two_ne_zero' ℝ≥0∞) ENNReal.ofNat_ne_top).1 ?_
  rw [← wasserstein_map_invStereo, wasserstein_eq_complexWasserstein]
  exact complexWasserstein_map_invStereo_le μ ν

/-- The distance `W` is bounded by the cost of the complex plan `∑ₐ δₐ × (w a) dV`, for the
chordal distance. -/
theorem wasserstein_chord_le_of_plan {V : Measure ℂ} {F : Finset ℂ} {w : ℂ → ℂ → ℂ}
    (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : ℂ → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
      ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : ℂ → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
      ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein chord μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, chord a y * ‖w a y‖ ∂V) := by
  rw [wasserstein_chord_eq_iSup]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ?_)
  have key : ∀ g : ℂ → ℝ, (∀ z w, |g z - g w| ≤ chord z w) →
      ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ ∑ a ∈ F, ∫ y, chord a y * ‖w a y‖ ∂V := fun g hg ↦ by
    have hgc : Continuous g := continuous_of_abs_sub_le_chord (L := 1) (by simpa using hg)
    have hgB := exists_abs_le_of_abs_sub_le_chord hg
    refine integral_sub_le_of_plan hw
      (fun a ↦ (continuous_chord.comp (continuous_const.prodMk continuous_id)).measurable)
      ⟨1, fun a y ↦ ?_⟩ hgc.measurable hgB hg (hμ g hgc hgB) (hν g hgc hgB)
    rw [abs_of_nonneg (chord_nonneg _ _)]
    exact chord_le_one _ _
  refine ⟨key f hf, ?_⟩
  have h := key (-f) fun z w ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hf z w
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

end Chordal

section Test

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

-- Copied from `MR3805019/RealSampling/Hilbert/Transport.lean`.
/-- The integrals of a Lipschitz function are close if the measures are close (p. 378). -/
theorem lintegral_le_add_wasserstein (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ≥0} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + L * wasserstein dist μ ν := by
  have hm : Measurable fun x ↦ (f x : ℝ≥0∞) := hf.continuous.measurable.coe_nnreal_ennreal
  rcases eq_or_ne L 0 with rfl | hL
  · obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
    have hc : ∀ x, f x = f x₀ := fun x ↦ by
      have h := hf.dist_le_mul x x₀
      rw [NNReal.coe_zero, zero_mul] at h
      exact dist_le_zero.1 h
    simp [hc]
  have hL' : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
  have key : ∀ ρ : Measure (X × X), ρ.map Prod.fst = μ → ρ.map Prod.snd = ν →
      ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + L * ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂ρ := by
    intro ρ h1 h2
    rw [← h1, ← h2, lintegral_map hm measurable_fst, lintegral_map hm measurable_snd,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left (f := fun p : X × X ↦ (f p.2 : ℝ≥0∞)) (hm.comp measurable_snd)]
    refine lintegral_mono fun p ↦ ?_
    have h : f p.1 ≤ f p.2 + L * nnDist p.1 p.2 := by
      have h3 := (abs_le.1 ((NNReal.dist_eq _ _).symm.trans_le (hf.dist_le_mul p.1 p.2))).2
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, coe_nnDist]
      linarith
    change (f p.1 : ℝ≥0∞) ≤ f p.2 + L * ENNReal.ofReal (dist p.1 p.2)
    rw [← edist_dist, eDist_nnDist]
    exact_mod_cast h
  simp only [wasserstein, ENNReal.mul_iInf_of_ne hL' ENNReal.coe_ne_top, ENNReal.add_iInf]
  exact le_iInf fun ρ ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ key ρ h1 h2

-- Copied from `MR3805019/RealSampling/Hilbert/Transport.lean` (inside its proof).
omit [MeasurableSpace X] [BorelSpace X] in
/-- The inf-convolutions of a continuous function `f` are `j`-Lipschitz, bounded by `j`, and
increase to `f`. -/
private lemma exists_lipschitz_iSup_eq [Nonempty X] {f : X → ℝ≥0} (hf : Continuous f) :
    ∃ F : ℕ → X → ℝ≥0, (∀ j : ℕ, LipschitzWith j (F j)) ∧ Monotone F ∧ (∀ j x, F j x ≤ f x) ∧
      (∀ (j : ℕ) x, F j x ≤ j) ∧ ∀ x, ⨆ j, (F j x : ℝ≥0∞) = f x := by
  let F : ℕ → X → ℝ≥0 := fun j x ↦ ⨅ y, (min (f y) j + j * nnDist x y)
  have hF_le' : ∀ j x, F j x ≤ min (f x) j := fun j x ↦
    (ciInf_le (OrderBot.bddBelow _) x).trans (by simp)
  have hF_lip : ∀ j : ℕ, LipschitzWith j (F j) := fun j ↦ by
    refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
    change F j x ≤ (F j x' : ℝ) + j * dist x x'
    have h : F j x ≤ F j x' + j * nnDist x x' := by
      rw [← tsub_le_iff_right]
      refine le_ciInf fun y ↦ tsub_le_iff_right.2 ?_
      refine (ciInf_le (OrderBot.bddBelow _) y).trans ?_
      rw [add_assoc, ← mul_add, add_comm (nnDist x' y)]
      gcongr
      exact nnDist_triangle x x' y
    exact_mod_cast h
  have hF_mono : Monotone F := fun i j hij x ↦ by
    refine ciInf_mono (OrderBot.bddBelow _) fun y ↦ ?_
    gcongr
  have hF_le : ∀ j x, F j x ≤ f x := fun j x ↦ (hF_le' j x).trans (min_le_left _ _)
  have hF_sup : ∀ x, ⨆ j, (F j x : ℝ≥0∞) = f x := fun x ↦ by
    refine le_antisymm (iSup_le fun j ↦ ENNReal.coe_le_coe.2 (hF_le j x)) ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
    obtain ⟨j, hj⟩ := exists_nat_ge (max (f x : ℝ) (f x / δ))
    simp only [max_le_iff] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hj1' : f x ≤ j := by exact_mod_cast hj1
    have hg_ge : f x - ε ≤ F j x := by
      refine le_ciInf fun y ↦ ?_
      rcases lt_or_ge (dist y x) δ with hy | hy
      · refine le_add_right (le_min ?_ (tsub_le_self.trans hj1'))
        have h := hball y hy
        rw [NNReal.dist_eq, abs_lt] at h
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add]
        linarith [h.1]
      · refine le_add_left (tsub_le_self.trans ?_)
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
        rw [div_le_iff₀ hδ] at hj2
        exact hj2.trans (by gcongr)
    have h : f x ≤ F j x + ε := tsub_le_iff_right.1 hg_ge
    calc (f x : ℝ≥0∞) ≤ F j x + ε := by exact_mod_cast h
      _ ≤ (⨆ j, (F j x : ℝ≥0∞)) + ε := by
        gcongr
        exact le_iSup (fun j ↦ (F j x : ℝ≥0∞)) j
  exact ⟨F, hF_lip, hF_mono, hF_le, fun j x ↦ (hF_le' j x).trans (min_le_right _ _), hF_sup⟩

-- Copied from `MR3805019/RealSampling/Hilbert/Transport.lean`.
/-- It is enough to test `LiminfGE` with nonnegative bounded Lipschitz functions. -/
theorem liminfGE_of_lipschitz {μs : ℕ → Measure X} {μ : Measure X}
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      ∫⁻ x, f x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f x ∂μs n) atTop) : LiminfGE μs μ := by
  intro f hf
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [lintegral_of_isEmpty]
  obtain ⟨F, hF_lip, hF_mono, hF_le, hF_j, hF_sup⟩ := exists_lipschitz_iSup_eq hf
  have hF_meas : ∀ j, Measurable fun x ↦ (F j x : ℝ≥0∞) := fun j ↦
    (hF_lip j).continuous.measurable.coe_nnreal_ennreal
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, ⨆ j, (F j x : ℝ≥0∞) ∂μ := by simp only [hF_sup]
    _ = ⨆ j, ∫⁻ x, F j x ∂μ :=
      lintegral_iSup hF_meas fun i j hij x ↦ ENNReal.coe_le_coe.2 (hF_mono hij x)
    _ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂μs k) atTop := by
      refine iSup_le fun j ↦ (h (F j) ⟨_, hF_lip j⟩
        ⟨j, hF_j j⟩).trans ?_
      exact liminf_le_liminf (Eventually.of_forall fun k ↦
        lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_le j x))

-- Copied from `MR3805019/RealSampling/Hilbert/Transport.lean` (inside its proof).
omit [MeasurableSpace X] [BorelSpace X] in
/-- The sup-convolutions of a bounded continuous function `f` are `j`-Lipschitz, bounded, and
decrease to `f`. -/
private lemma exists_lipschitz_tendsto [Nonempty X] {f : X → ℝ≥0} (hf : Continuous f) {B : ℝ≥0}
    (hB : ∀ x, f x ≤ B) :
    ∃ F : ℕ → X → ℝ≥0, (∀ j : ℕ, LipschitzWith j (F j)) ∧ Antitone F ∧ (∀ j x, f x ≤ F j x) ∧
      (∀ j x, F j x ≤ B) ∧ ∀ x, Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 (f x)) := by
  -- `F j` is the supremal convolution of `f`
  let F : ℕ → X → ℝ≥0 := fun j x ↦ ⨆ y, (f y - j * nnDist x y)
  have hbdd : ∀ (j : ℕ) x, BddAbove (range fun y ↦ f y - j * nnDist x y) := fun j x ↦
    ⟨B, forall_mem_range.2 fun y ↦ tsub_le_self.trans (hB y)⟩
  have hF_B : ∀ j x, F j x ≤ B := fun j x ↦ ciSup_le fun y ↦ tsub_le_self.trans (hB y)
  have hf_le : ∀ j x, f x ≤ F j x := fun j x ↦ le_ciSup_of_le (hbdd j x) x (by simp)
  have hF_lip : ∀ j : ℕ, LipschitzWith j (F j) := fun j ↦ by
    refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
    change F j x ≤ (F j x' : ℝ) + j * dist x x'
    have h : F j x ≤ F j x' + j * nnDist x x' := by
      refine ciSup_le fun y ↦ tsub_le_iff_right.2 ?_
      have h1 : f y ≤ F j x' + j * nnDist x' y :=
        tsub_le_iff_right.1 (le_ciSup (hbdd j x') y)
      refine h1.trans ?_
      rw [add_assoc, ← mul_add]
      gcongr
      rw [nnDist_comm x x']
      exact nnDist_triangle x' x y
    exact_mod_cast h
  have hF_anti : Antitone F := fun i j hij x ↦
    ciSup_mono (hbdd i x) fun y ↦ tsub_le_tsub_left (by gcongr) _
  have hF_lim : ∀ x, Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 (f x)) := fun x ↦ by
    have hanti : Antitone fun j ↦ (F j x : ℝ≥0∞) := fun i j hij ↦
      ENNReal.coe_le_coe.2 (hF_anti hij x)
    have h : ⨅ j, (F j x : ℝ≥0∞) = f x := by
      refine le_antisymm ?_ (le_iInf fun j ↦ ENNReal.coe_le_coe.2 (hf_le j x))
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
      obtain ⟨j, hj⟩ := exists_nat_ge ((B : ℝ) / δ)
      rw [div_le_iff₀ hδ] at hj
      refine iInf_le_of_le j ?_
      have h : F j x ≤ f x + ε := by
        refine ciSup_le fun y ↦ ?_
        rcases lt_or_ge (dist y x) δ with hy | hy
        · refine tsub_le_self.trans ?_
          have h := hball y hy
          rw [NNReal.dist_eq, abs_lt] at h
          rw [← NNReal.coe_le_coe, NNReal.coe_add]
          linarith [h.2]
        · refine (tsub_eq_zero_of_le ((hB y).trans ?_)).trans_le zero_le
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
          exact hj.trans (by gcongr)
      exact_mod_cast h
    rw [← h]
    exact tendsto_atTop_iInf hanti
  exact ⟨F, hF_lip, hF_anti, hf_le, hF_B, hF_lim⟩

-- Copied from `MR3805019/RealSampling/Hilbert/Transport.lean`.
/-- It is enough to test `LimsupLE` with nonnegative bounded Lipschitz functions. -/
theorem limsupLE_of_lipschitz {μs : ℕ → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      limsup (fun n ↦ ∫⁻ x, f x ∂μs n) atTop ≤ ∫⁻ x, f x ∂μ) : LimsupLE μs μ := by
  rintro f hf ⟨B, hB⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [lintegral_of_isEmpty]
  obtain ⟨F, hF_lip, hF_anti, hf_le, hF_B, hF_lim⟩ := exists_lipschitz_tendsto hf hB
  have hlim : Tendsto (fun j ↦ ∫⁻ x, F j x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun j ↦ (hF_lip j).continuous.measurable.coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun x i j hij ↦ ENNReal.coe_le_coe.2 (hF_anti hij x)) ?_
      (ae_of_all _ hF_lim)
    refine ((lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_B 0 x)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  refine ge_of_tendsto' hlim fun j ↦ ?_
  refine le_trans ?_ (h (F j) ⟨_, hF_lip j⟩ ⟨B, hF_B j⟩)
  exact limsup_le_limsup (Eventually.of_forall fun k ↦
    lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hf_le j x))

end Test

/-- Points that are close for the chordal distance are close. -/
private lemma exists_chord_lt_imp (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ y, chord x y < ε → ‖x - y‖ < δ := by
  set A : ℝ := 1 + ‖x‖
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  have hA0 : 0 < A := one_pos.trans_le hA1
  refine ⟨min (1 / (2 * A)) (δ / (2 * A ^ 2)), lt_min (by positivity) (by positivity),
    fun y hy ↦ ?_⟩
  have hN : ∀ z : ℂ, √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := fun z ↦
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩
  have hNy : √(1 + ‖y‖ ^ 2) ≤ A + ‖x - y‖ := by
    refine (hN y).trans ?_
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  have h1 : ‖x - y‖ = chord x y * (√(1 + ‖x‖ ^ 2) * √(1 + ‖y‖ ^ 2)) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  have h2 : ‖x - y‖ ≤ chord x y * (A * (A + ‖x - y‖)) := by
    refine h1.le.trans (mul_le_mul_of_nonneg_left ?_ (chord_nonneg _ _))
    exact mul_le_mul (hN x) hNy (Real.sqrt_nonneg _) hA0.le
  have h3 : chord x y * A ≤ 1 / 2 := by
    have := (hy.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h4 : chord x y * (2 * A ^ 2) < δ :=
    (lt_div_iff₀ (by positivity)).1 (hy.trans_le (min_le_right _ _))
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x - y))
  linarith

/-- The chordal distance is a metric that gives the usual topology of the plane. It is stated as an
existence result so that the kernel does not unfold the metric in the theorems below. -/
private lemma exists_metricSpace_chord : ∃ m : MetricSpace ℂ,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℂ) ∧
      @dist ℂ m.toDist = chord :=
  ⟨MetricSpace.ofDistTopology chord (fun z ↦ chord_eq_zero_iff.2 rfl) chord_comm
    (fun z u w ↦ chord_triangle z u w) (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro h x hx
        obtain ⟨δ, hδ, hball⟩ := h x hx
        obtain ⟨ε, hε, hε'⟩ := exists_chord_lt_imp x hδ
        exact ⟨ε, hε, fun y hy ↦ hball (by simpa [dist_eq_norm, norm_sub_rev] using hε' y hy)⟩
      · intro h x hx
        obtain ⟨ε, hε, hball⟩ := h x hx
        refine ⟨ε, hε, fun y hy ↦ hball y ((chord_le_norm x y).trans_lt ?_)⟩
        rwa [norm_sub_rev, ← dist_eq_norm])
    (fun _ _ h ↦ chord_eq_zero_iff.1 h), rfl, rfl⟩

/-- The integrals of a function that is Lipschitz for the chordal distance are close if the
measures are close (p. 378). -/
theorem lintegral_le_add_wasserstein_chord (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℂ → ℝ≥0} {L : ℝ≥0}
    (hf : ∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + L * wasserstein chord μ ν := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_chord
  have hB : @BorelSpace ℂ m.toUniformSpace.toTopologicalSpace _ := by rw [hm]; infer_instance
  have hf' : @LipschitzWith ℂ ℝ≥0 m.toPseudoEMetricSpace _ L f :=
    @LipschitzWith.of_dist_le_mul ℂ ℝ≥0 m.toPseudoMetricSpace _ L f fun z w ↦ by
      rw [NNReal.dist_eq, hd]
      exact hf z w
  rw [← hd]
  exact @lintegral_le_add_wasserstein ℂ m _ hB μ ν _ _ f L hf'

/-- It is enough to test `LiminfGE` with functions that are Lipschitz for the chordal distance. -/
theorem liminfGE_of_chord {μs : ℕ → Measure ℂ} {μ : Measure ℂ}
    (h : ∀ (f : ℂ → ℝ≥0) (L : ℝ≥0), (∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) →
      (∃ B, ∀ x, f x ≤ B) → ∫⁻ x, f x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f x ∂μs n) atTop) :
    LiminfGE μs μ := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_chord
  have hB : @BorelSpace ℂ m.toUniformSpace.toTopologicalSpace _ := by rw [hm]; infer_instance
  have key := @liminfGE_of_lipschitz ℂ m _ hB μs μ fun f ⟨L, hf⟩ hb ↦ h f L (fun z w ↦ by
    rw [← NNReal.dist_eq, ← hd]
    exact @LipschitzWith.dist_le_mul ℂ ℝ≥0 m.toPseudoMetricSpace _ L f hf z w) hb
  rwa [hm] at key

/-- It is enough to test `LimsupLE` with functions that are Lipschitz for the chordal distance. -/
theorem limsupLE_of_chord {μs : ℕ → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : ∀ (f : ℂ → ℝ≥0) (L : ℝ≥0), (∀ z w, |(f z : ℝ) - f w| ≤ L * chord z w) →
      (∃ B, ∀ x, f x ≤ B) → limsup (fun n ↦ ∫⁻ x, f x ∂μs n) atTop ≤ ∫⁻ x, f x ∂μ) :
    LimsupLE μs μ := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_chord
  have hB : @BorelSpace ℂ m.toUniformSpace.toTopologicalSpace _ := by rw [hm]; infer_instance
  have key := @limsupLE_of_lipschitz ℂ m _ hB μs μ _ fun f ⟨L, hf⟩ hb ↦ h f L (fun z w ↦ by
    rw [← NNReal.dist_eq, ← hd]
    exact @LipschitzWith.dist_le_mul ℂ ℝ≥0 m.toPseudoMetricSpace _ L f hf z w) hb
  rwa [hm] at key

end SamplingPolynomials
