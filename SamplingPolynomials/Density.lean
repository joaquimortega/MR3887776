/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Main

/-!
# The upper Beurling–Nyquist density (p. 380–382)

Proposition 2.4 with a strict inequality, and the converse construction of a transport plan from
the density condition. See `blueprint/H_density.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- A subset of an interpolating set is interpolating with the same constant. -/
private theorem isInterpolatingAt_mono {C : ℝ} {n : ℕ} {Λ Λ' : Finset ℂ}
    (h : IsInterpolatingAt C n Λ)
    (hs : Λ' ⊆ Λ) : IsInterpolatingAt C n Λ' := by
  classical
  refine isInterpolatingAt_iff.2 fun a ↦ ?_
  have h1 := isInterpolatingAt_iff.1 h fun w ↦ if w ∈ Λ' then a w else 0
  have e1 (z : ℂ) : ∑ w ∈ Λ, (if w ∈ Λ' then a w else 0) * coh z w ^ n =
      ∑ w ∈ Λ', a w * coh z w ^ n := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  have e2 : ∑ w ∈ Λ, ‖if w ∈ Λ' then a w else 0‖ ^ 2 = ∑ w ∈ Λ', ‖a w‖ ^ 2 := by
    have (w : ℂ) : ‖if w ∈ Λ' then a w else 0‖ ^ 2 = if w ∈ Λ' then ‖a w‖ ^ 2 else 0 := by
      split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  simpa only [e1, e2] using h1

/-- The estimate of the number of points in one disc (p. 381). -/
private theorem card_disc_le {n : ℕ} {Λ : Finset ℂ} (hΛ : Λ.Nonempty) {z : ℂ} {r η δ W : ℝ}
    (hr : 0 < r)
    (hη : 0 < η) (hδ : δ < 1) (hr1 : (1 + η) * r ≤ 1) (hW : 0 ≤ W) (hd : ∀ w ∈ Λ, chord w z < r)
    {β : Measure ℂ} [IsProbabilityMeasure β]
    (hβ : (Λ.card : ℝ≥0∞) • β ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure)
    (hw : wasserstein chord (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal W) :
    Λ.card * (1 - W / (η * r)) ≤ (1 - δ) * (n + 1) * ((1 + η) * r) ^ 2 := by
  have := isProbabilityMeasure_pointMeasure hΛ
  have hm0 : (Λ.card : ℝ≥0∞) ≠ 0 := by simpa using hΛ.ne_empty
  let g (x : ℂ) : ℝ≥0 := Real.toNNReal (min (η * r) ((1 + η) * r - chord x z))
  have hg (x y : ℂ) : |(g x : ℝ) - g y| ≤ (1 : ℝ≥0) * chord x y := by
    simp only [g, Real.coe_toNNReal']
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h1 := abs_min_sub_min_le_max (η * r) ((1 + η) * r - chord x z) (η * r)
      ((1 + η) * r - chord y z)
    refine h1.trans ?_
    rw [sub_self, abs_zero, NNReal.coe_one, one_mul]
    refine max_le (chord_nonneg _ _) ?_
    have h2 := chord_triangle x y z
    have h3 := chord_triangle y x z
    rw [chord_comm y x] at h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have key := lintegral_le_add_wasserstein_chord (pointMeasure Λ.card Λ) β hg
  have e1 : ∫⁻ x, g x ∂(pointMeasure Λ.card Λ) = ENNReal.ofReal (η * r) := by
    rw [pointMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
    have (w) (hw : w ∈ Λ) : ∫⁻ x, g x ∂(Measure.dirac w) = ENNReal.ofReal (η * r) := by
      rw [lintegral_dirac]
      simp only [g]
      rw [min_eq_left (by linarith [hd w hw])]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _), one_mul]
  set D := chordDisc z ((1 + η) * r) with hD
  have hDm : MeasurableSet D :=
    (isOpen_lt (continuous_chord.comp (.prodMk_left z)) continuous_const).measurableSet
  have e2 : ∫⁻ x, g x ∂β ≤ ENNReal.ofReal (η * r) * β D := by
    rw [← lintegral_indicator_const hDm]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · rw [indicator_of_notMem hx]
      have : (1 + η) * r - chord x z ≤ 0 := sub_nonpos.2 (not_lt.1 hx)
      simp only [g]
      rw [Real.toNNReal_of_nonpos ((min_le_right _ _).trans this)]; simp
  have h1 : ENNReal.ofReal (η * r) ≤ ENNReal.ofReal (η * r * β.real D + W) := by
    rw [ENNReal.ofReal_add (by positivity) hW,
      ENNReal.ofReal_mul (p := η * r) (q := β.real D) (by positivity),
      ofReal_measureReal]
    calc _ ≤ _ := e1.symm.le.trans key
      _ ≤ _ := by rw [ENNReal.coe_one, one_mul]; gcongr
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 := hβ D
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hD,
    sphereMeasure_chordDisc z (by positivity) hr1, ← hD, ← ENNReal.ofReal_mul
      (mul_nonneg (by linarith) (by positivity)), ← ENNReal.ofReal_natCast,
      ← ofReal_measureReal (μ := β), ← ENNReal.ofReal_mul (by positivity)] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by linarith) (by positivity))
    (by positivity))).1 h3
  refine le_trans ?_ h4
  gcongr
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

/-- **Proposition 2.4**, with a strict inequality. -/
theorem proposition2_4_strict {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      limsup (fun n : ℕ ↦ discrepancy n (Z n) (R / √n)) atTop ≤ ENNReal.ofReal (1 - δ) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨δ, hδ, hδ1, C', hC', n₀, hn₀, H⟩ := exists_transport_of_isInterpolatingAt hC
  refine ⟨δ / 4, by positivity, 64 * C' / δ ^ 2, by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (max n₀ ⌈((1 + δ / 8) * R) ^ 2⌉₊)] with n hn
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : 0 < √(n : ℝ) := by positivity
  have h2 : ((1 + δ / 8) * R) ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hr1 : (1 + δ / 8) * (R / √n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hsq]; exact Real.le_sqrt_of_sq_le h2
  have hr : 0 < R / √n := by positivity
  have hr1' : R / √n ≤ 1 := by nlinarith
  refine iSup_le fun z ↦ ?_
  set Λ := (Z n).filter fun w ↦ chord w z < R / √n with hΛ
  have e : (Z n : Set ℂ) ∩ chordDisc z (R / √n) = (Λ : Set ℂ) := by
    ext w; simp [hΛ, chordDisc]
  rw [e, Set.encard_coe_eq_coe_finsetCard, sphereMeasure_chordDisc z hr.le hr1']
  refine ENNReal.div_le_of_le_mul ?_
  have hreal : (Λ.card : ℝ) ≤ (1 - δ / 4) * ((n + 1) * (R / √n) ^ 2) := by
    rcases Λ.eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
    · obtain ⟨β, hβ, h3, h4⟩ := H n hnn₀ Λ h0
        (isInterpolatingAt_mono (h n (hn₀.trans hnn₀)) (Finset.filter_subset _ _))
      have h5 := card_disc_le h0 hr (by positivity : 0 < δ / 8) hδ1 hr1 (by positivity)
        (fun w hw ↦ (Finset.mem_filter.1 hw).2) h3 h4
      have h6 : C' / √n / (δ / 8 * (R / √n)) ≤ δ / 8 := by
        have : C' / √n / (δ / 8 * (R / √n)) = 8 * C' / (δ * R) := by field_simp
        rw [this, div_le_iff₀ (by positivity)]
        rw [ge_iff_le, div_le_iff₀ (by positivity)] at hR
        nlinarith
      set q := ((n : ℝ) + 1) * (R / √n) ^ 2 with hq
      have hq0 : 0 < q := by positivity
      have h7 : (Λ.card : ℝ) * (1 - δ / 8) ≤ (1 - δ / 2) * q := by
        calc _ ≤ (Λ.card : ℝ) * (1 - C' / √n / (δ / 8 * (R / √n))) := by gcongr
          _ ≤ _ := h5
          _ = (1 - δ) * (1 + δ / 8) ^ 2 * q := by rw [hq]; ring
          _ ≤ _ := by gcongr; nlinarith [mul_pos hδ hδ, mul_pos hδ (mul_pos hδ hδ)]
      have h8 : (1 - δ / 2) * q ≤ (1 - δ / 4) * q * (1 - δ / 8) := by nlinarith [mul_pos hδ hδ]
      exact le_of_mul_le_mul_right (h7.trans h8) (by linarith)
  calc ((Λ.card : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal Λ.card := by simp
    _ ≤ ENNReal.ofReal ((1 - δ / 4) * ((n + 1) * (R / √n) ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]

/-- **Proposition 2.4** as it is printed. -/
theorem proposition2_4 {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, limsup (fun n : ℕ ↦ discrepancy n (Z n) (R / √n)) atTop ≤ 1 := by
  obtain ⟨δ, hδ, R₀, -, H⟩ := proposition2_4_strict h
  refine ⟨R₀, fun R hR ↦ (H R hR).trans ?_⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The upper density of an interpolating family is less than one. -/
theorem IsInterpolating.upperDensity_lt_one {Z : ℕ → Finset ℂ} (h : IsInterpolating Z) :
    upperDensity Z < 1 := by
  obtain ⟨δ, hδ, R₀, -, H⟩ := proposition2_4_strict h
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
    ((eventually_ge_atTop R₀).mono H)) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)

/-- The transport plan of p. 381–382: if all the discs of radius `R / √n` have few points, then the
points can be transported to a measure with small density. -/
theorem exists_transport_of_discs {n : ℕ} (hn : 1 ≤ n) {Λ : Finset ℂ} (hΛ : Λ.Nonempty) {R ε : ℝ}
    (hR : 0 < R) (h : ∀ z : ℂ, (((Λ : Set ℂ) ∩ chordDisc z (R / √n)).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 - ε) * (n + 1)) * sphereMeasure (chordDisc z (R / √n))) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      (Λ.card : ℝ≥0∞) • μ ≤ ENNReal.ofReal ((1 - ε) * (n + 1)) • sphereMeasure ∧
        wasserstein chord (pointMeasure Λ.card Λ) μ ≤ ENNReal.ofReal (R / √n) := by
  classical
  have : (0 : ℝ) < n := by exact_mod_cast hn
  set r := R / √n
  have hr0 : 0 < r := by positivity
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ≥0∞, s ≠ 0 ∧ ∀ z, sphereMeasure (chordDisc z r) = s := by
    rcases le_or_gt r 1 with h1 | h1
    · exact ⟨_, (ENNReal.ofReal_pos.2 (by positivity)).ne', fun z ↦
        sphereMeasure_chordDisc z hr0.le h1⟩
    · refine ⟨1, one_ne_zero, fun z ↦ ?_⟩
      rw [show chordDisc z r = univ from eq_univ_of_forall fun w ↦ (chord_le_one w z).trans_lt h1,
        measure_univ]
  have hst : s ≠ ⊤ := by rw [← hs 0]; exact measure_ne_top _ _
  have hD (z : ℂ) : MeasurableSet (chordDisc z r) :=
    (isOpen_lt (continuous_chord.comp (.prodMk_left z)) continuous_const).measurableSet
  have hm0 : (Λ.card : ℝ≥0∞) ≠ 0 := by simpa using hΛ.ne_empty
  have hmt : (Λ.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set c : ℝ≥0∞ := (Λ.card : ℝ≥0∞)⁻¹ * s⁻¹ with hc
  set ν : Measure ℂ := ∑ z ∈ Λ, sphereMeasure.restrict (chordDisc z r) with hν
  have hν1 : ν univ = Λ.card * s := by simp [hν, hs]
  have hprob : IsProbabilityMeasure (c • ν) := ⟨by
    rw [smul_apply, hν1, smul_eq_mul, hc, mul_mul_mul_comm, ENNReal.inv_mul_cancel hm0 hmt,
      ENNReal.inv_mul_cancel hs0 hst, one_mul]⟩
  refine ⟨c • ν, hprob, ?_, ?_⟩
  · have hle : ν ≤ (ENNReal.ofReal ((1 - ε) * (n + 1)) * s) • sphereMeasure := by
      refine Measure.le_iff.2 fun A hA ↦ ?_
      have e1 : ν A = ∫⁻ y in A, ∑ z ∈ Λ, (chordDisc z r).indicator 1 y ∂sphereMeasure := by
        rw [lintegral_finsetSum _ fun z _ ↦ measurable_one.indicator (hD z), hν,
          sum_apply]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [lintegral_indicator_one (hD z), Measure.restrict_apply hA,
          Measure.restrict_apply (hD z), inter_comm]
      rw [e1, smul_apply, smul_eq_mul, ← setLIntegral_const]
      refine lintegral_mono fun y ↦ ?_
      have h1 := h y
      rw [hs] at h1
      refine le_trans (le_of_eq ?_) h1
      have e2 : (Λ : Set ℂ) ∩ chordDisc y r = (Λ.filter fun z ↦ chord z y < r : Finset ℂ) := by
        ext w; simp [chordDisc]
      rw [e2, Set.encard_coe_eq_coe_finsetCard]
      have e3 : ∑ z ∈ Λ, (chordDisc z r).indicator (1 : ℂ → ℝ≥0∞) y =
          ∑ z ∈ Λ, if chord z y < r then 1 else 0 := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : chord z y < r
        · rw [ite_eq_left hz, indicator_of_mem (show chord y z < r by rwa [chord_comm])]; rfl
        · rw [ite_eq_right hz, indicator_of_notMem (show ¬ chord y z < r by rwa [chord_comm])]
      rw [e3, Finset.sum_boole]; simp
    calc (Λ.card : ℝ≥0∞) • c • ν = s⁻¹ • ν := by
          rw [smul_smul, hc, ← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
      _ ≤ s⁻¹ • (ENNReal.ofReal ((1 - ε) * (n + 1)) * s) • sphereMeasure := by gcongr
      _ = _ := by
          rw [smul_smul, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hs0 hst, mul_one]
  · let κ (z : ℂ) : Measure (ℂ × ℂ) :=
      (sphereMeasure.restrict (chordDisc z r)).map fun y ↦ (z, y)
    have hpm (z : ℂ) : Measurable fun y : ℂ ↦ (z, y) := measurable_prodMk_left
    have f1 (z : ℂ) : (κ z).map Prod.fst = s • Measure.dirac z := by
      rw [Measure.map_map measurable_fst (hpm z)]
      change Measure.map (fun _ ↦ z) _ = _
      rw [Measure.map_const, Measure.restrict_apply_univ, hs]
    have f2 (z : ℂ) : (κ z).map Prod.snd = sphereMeasure.restrict (chordDisc z r) := by
      rw [Measure.map_map measurable_snd (hpm z)]
      exact Measure.map_id
    have ms (f : ℂ × ℂ → ℂ) (hf : Measurable f) :
        (c • ∑ z ∈ Λ, κ z).map f = c • ∑ z ∈ Λ, (κ z).map f := by
      ext A hA
      simp [Measure.map_apply hf hA]
    refine (iInf₂_le (c • ∑ z ∈ Λ, κ z) ?_).trans (iInf_le_of_le ?_ ?_)
    · rw [ms _ measurable_fst]
      simp only [f1, pointMeasure, ← Finset.smul_sum, smul_smul, hc]
      rw [mul_assoc, ENNReal.inv_mul_cancel hs0 hst, mul_one]
    · rw [ms _ measurable_snd]; simp only [f2, hν]
    · have hdm : Measurable fun p : ℂ × ℂ ↦ ENNReal.ofReal (chord p.1 p.2) :=
        (ENNReal.continuous_ofReal.comp continuous_chord).measurable
      rw [lintegral_smul_measure, lintegral_finsetSum_measure]
      have b (z : ℂ) : ∫⁻ p, ENNReal.ofReal (chord p.1 p.2) ∂(κ z) ≤ ENNReal.ofReal r * s := by
        rw [lintegral_map hdm (hpm z), ← hs z, ← setLIntegral_const]
        refine setLIntegral_mono measurable_const fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        rw [chord_comm]; exact (show chord y z < r from hy).le
      calc _ ≤ c * ∑ _ ∈ Λ, ENNReal.ofReal r * s := by
            rw [smul_eq_mul]; gcongr; exact b _
        _ = ((Λ.card : ℝ≥0∞)⁻¹ * Λ.card) * (s⁻¹ * s) * ENNReal.ofReal r := by
            rw [Finset.sum_const, nsmul_eq_mul, hc]; ring
        _ = _ := by
            rw [ENNReal.inv_mul_cancel hm0 hmt, ENNReal.inv_mul_cancel hs0 hst, one_mul, one_mul]

/-- The converse of Proposition 2.4 (p. 381–382): if the upper density is less than one, the
conclusion of Proposition 2.2 for interpolation holds. -/
theorem exists_transport_of_upperDensity_lt_one {Z : ℕ → Finset ℂ} (h : upperDensity Z < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, (Z n).Nonempty →
      ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
        ((Z n).card : ℝ≥0∞) • μ ≤ ENNReal.ofReal ((1 - δ) * (n + 1)) • sphereMeasure ∧
          wasserstein chord (pointMeasure (Z n).card (Z n)) μ ≤ ENNReal.ofReal (C / √n) := by
  obtain ⟨q, hq, hq1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hq1' : (q : ℝ) < 1 := by exact_mod_cast hq1
  obtain ⟨R, hR, hR0⟩ := ((eventually_lt_of_limsup_lt hq (by isBoundedDefault)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hR (by isBoundedDefault))
  refine ⟨1 - q, by linarith, R, max (max n₁ 1) ⌈R ^ 2⌉₊, by simp, fun n hn hne ↦ ?_⟩
  have h1 : 1 ≤ n := by have := le_max_right n₁ 1; omega
  have h2 : R ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hR' : R ≤ √n := Real.le_sqrt_of_sq_le h2
  have hs : 0 < √(n : ℝ) := hR0.trans_le hR'
  refine exists_transport_of_discs h1 hne hR0 fun z ↦ ?_
  have h3 := (le_iSup (fun z : ℂ ↦ ((((Z n : Set ℂ) ∩ chordDisc z (R / √n)).encard : ℕ∞) : ℝ≥0∞) /
    ((n + 1) * sphereMeasure (chordDisc z (R / √n)))) z).trans
      (hn₁ n (by have := le_max_left n₁ 1; omega)).le
  have hS : sphereMeasure (chordDisc z (R / √n)) = ENNReal.ofReal ((R / √n) ^ 2) :=
    sphereMeasure_chordDisc z (by positivity) ((div_le_one hs).2 hR')
  have hS0 : sphereMeasure (chordDisc z (R / √n)) ≠ 0 := by
    rw [hS]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [ENNReal.div_le_iff (mul_ne_zero (by simp) hS0)
    (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _))] at h3
  refine h3.trans (le_of_eq ?_)
  rw [← mul_assoc, sub_sub_cancel, ENNReal.ofReal_mul (p := (q : ℝ)) q.property,
    ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

end SamplingPolynomials
