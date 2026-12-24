/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Chordal
public import SamplingPolynomials.Frames
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# The spaces `Hₙ` with their reproducing kernels (Sections 1 and 2)

A polynomial `p` of degree at most `n` is represented by the function
`F(z) = p(z) / (1 + |z|²)^(n/2)`, so that `‖p‖ₙ` is the norm of `F` in `L²(dS)` and the kernel is
`(n + 1) coh z w ^ n`. See `blueprint/D_sections.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

private lemma sqrt_one_add_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

private lemma sqrt_pow_ne (n : ℕ) (z : ℂ) : ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (pow_ne_zero _ (sqrt_one_add_pos z).ne')

private lemma sqrt_pow_sq (n : ℕ) (z : ℂ) : (√(1 + ‖z‖ ^ 2) ^ n) ^ 2 = (1 + ‖z‖ ^ 2) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]

private lemma coh_pow_eq (n : ℕ) (z w : ℂ) :
    coh z w ^ n = (1 + z * conj w) ^ n /
      (((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ)) := by
  rw [coh, div_pow]
  push_cast
  rw [mul_pow]

/-- `F(z) = p(z) / (1 + |z|²)^(n/2)` for a polynomial `p ∈ Hₙ`. -/
@[expose] def IsSection (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, F z = p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

variable {n : ℕ} {F G : ℂ → ℂ}

/-- Sections are continuous. -/
theorem IsSection.continuous (hF : IsSection n F) : Continuous F := by
  obtain ⟨p, -, h⟩ := hF
  rw [funext h]
  exact p.continuous.div (by fun_prop) fun z ↦ sqrt_pow_ne n z

/-- Sections are bounded. -/
theorem IsSection.exists_bound (hF : IsSection n F) : ∃ M : ℝ, ∀ z, ‖F z‖ ≤ M := by
  obtain ⟨p, hp, h⟩ := hF
  refine ⟨∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖, fun z ↦ ?_⟩
  have h1 : 1 ≤ √(1 + ‖z‖ ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : 0 < √(1 + ‖z‖ ^ 2) ^ n := pow_pos (sqrt_one_add_pos z) n
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg h3.le, div_le_iff₀ h3,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h2 k).trans
    (pow_le_pow_right₀ h1 (Finset.mem_range_succ_iff.1 hk))) (norm_nonneg _)

/-- Linear combinations of sections are sections. -/
theorem isSection_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (a : ι → ℂ)
    (h : ∀ i ∈ s, IsSection n (F i)) : IsSection n fun z ↦ ∑ i ∈ s, a i * F i z := by
  choose! p hp hF using h
  refine ⟨∑ i ∈ s, Polynomial.C (a i) * p i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans (hp i hi),
    fun z ↦ ?_⟩
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hF i hi, eval_mul, eval_C, mul_div_assoc]

/-- The product of sections of levels `n` and `m` is a section of level `n + m`. -/
theorem IsSection.mul {m : ℕ} (hF : IsSection n F) (hG : IsSection m G) :
    IsSection (n + m) fun z ↦ F z * G z := by
  obtain ⟨p, hp, hF⟩ := hF
  obtain ⟨q, hq, hG⟩ := hG
  refine ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun z ↦ ?_⟩
  change F z * G z = _
  rw [hF, hG, eval_mul, pow_add, Complex.ofReal_mul, div_mul_div_comm]

/-- The kernels are sections. -/
theorem isSection_coh_pow (n : ℕ) (w : ℂ) : IsSection n fun z ↦ coh z w ^ n := by
  refine ⟨Polynomial.C (((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ))⁻¹ *
    (Polynomial.C (conj w) * X + Polynomial.C 1) ^ n, ?_, fun z ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    exact (Nat.mul_le_mul_left n natDegree_linear_le).trans_eq (mul_one n)
  · change coh z w ^ n = _
    rw [coh_pow_eq, eval_mul, eval_C, eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X,
      add_comm (conj w * z), mul_comm (conj w)]
    ring

/-- The vectors `Φₙ(z)` with `⟨Φₙ(z), Φₙ(w)⟩ = (n + 1) coh z w ^ n`: the coordinates are the
conjugates of the orthonormal monomials `√((n + 1) (n choose k)) z ^ k / (1 + |z|²)^(n/2)`. -/
@[expose] noncomputable def coherentVector (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦
    (√((n + 1) * n.choose k) : ℝ) * conj z ^ (k : ℕ) / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

/-- The scalar products of the vectors `Φₙ(z)` are the values of the kernel. -/
theorem inner_coherentVector (n : ℕ) (z w : ℂ) :
    inner ℂ (coherentVector n z) (coherentVector n w) = (n + 1) * coh z w ^ n := by
  have h : ∀ k : Fin (n + 1),
      inner ℂ (coherentVector n z k) (coherentVector n w k) =
        (n + 1) * ((z * conj w) ^ (k : ℕ) * n.choose k) /
          (((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ)) := fun k ↦ by
    have hs : ((√((n + 1) * n.choose k) : ℝ) : ℂ) ^ 2 = (n + 1) * n.choose k := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    simp only [coherentVector, RCLike.inner_apply, map_div₀, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_conj]
    rw [div_mul_div_comm, mul_comm (((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ))]
    congr 1
    rw [mul_pow]
    linear_combination z ^ (k : ℕ) * conj w ^ (k : ℕ) * hs
  rw [PiLp.inner_apply]
  simp only [h]
  rw [← Finset.sum_div, ← Finset.mul_sum, coh_pow_eq, mul_div_assoc, add_comm (1 : ℂ),
    add_pow, Fin.sum_univ_eq_sum_range (fun k ↦ (z * conj w) ^ k * (n.choose k : ℂ))]
  simp only [one_pow, mul_one]

private lemma continuous_monomial (n j k : ℕ) :
    Continuous fun z : ℂ ↦ z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n :=
  .div (by fun_prop) (by fun_prop) fun z ↦
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity))

/-- Orthogonality of the monomials: a rotation changes the sign of the integral. -/
private lemma integral_monomial_of_ne (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    ∫ z, z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n ∂sphereMeasure = 0 := by
  set α : ℝ := Real.pi / ((j : ℝ) - k) with hα
  set a : ℂ := Complex.exp ((α / 2 : ℝ) * Complex.I) with ha
  have ha1 : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hab : ‖a‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp [ha1]
  have hrot : ∀ z, mobius a 0 z = a ^ 2 * z := fun z ↦ by
    have h1 : conj a = a⁻¹ := (Complex.inv_eq_conj ha1).symm
    simp only [mobius, map_zero, neg_zero, zero_mul, zero_add, add_zero, h1, div_inv_eq_mul]
    ring
  have hω : (a ^ 2) ^ j * conj (a ^ 2) ^ k = -1 := by
    have h0 : ((j : ℂ) - k) ≠ 0 := sub_ne_zero.2 (mod_cast hjk)
    rw [ha, ← Complex.exp_natCast_mul, ← Complex.exp_conj, ← Complex.exp_natCast_mul,
      ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    rw [map_mul, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, hα]
    push_cast
    field_simp
    ring
  set f : ℂ → ℂ := fun z ↦ z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n with hf
  have hf' : ∀ z, f (mobius a 0 z) = -f z := fun z ↦ by
    have hn : ‖a ^ 2 * z‖ = ‖z‖ := by rw [norm_mul, norm_pow, ha1, one_pow, one_mul]
    simp only [hf, hrot, hn, mul_pow, map_mul]
    linear_combination (z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) * hω
  have hmp := measurePreserving_mobius hab
  have h := integral_map (μ := sphereMeasure) (f := f) hmp.measurable.aemeasurable
    (continuous_monomial n j k).aestronglyMeasurable
  rw [hmp.map_eq] at h
  simp only [hf', integral_neg] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- The norms of the monomials, by the distribution of `d(z, 0)²` and a beta integral. -/
private lemma integral_norm_pow_div {n k : ℕ} (hk : k ≤ n) :
    ∫ z, ‖z‖ ^ (2 * k) / (1 + ‖z‖ ^ 2) ^ n ∂sphereMeasure =
      1 / (((n : ℝ) + 1) * n.choose k) := by
  set φ : ℝ → ℝ := fun t ↦ t ^ k * (1 - t) ^ (n - k) with hφ
  have hφc : Continuous φ := by fun_prop
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t := fun t ht ↦
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by linarith [ht.2]) _)
  have hz : ∀ z : ℂ, ‖z‖ ^ (2 * k) / (1 + ‖z‖ ^ 2) ^ n = φ (chord z 0 ^ 2) := fun z ↦ by
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : chord z 0 ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      rw [chord, div_pow, mul_pow, Real.sq_sqrt h1.le]
      simp
    have h3 : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = 1 / (1 + ‖z‖ ^ 2) := by
      field_simp
      ring
    simp only [hφ, h2, h3]
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_cancel' hk, pow_mul]
  have hc : Continuous fun z : ℂ ↦ chord z 0 :=
    continuous_chord.comp (continuous_id.prodMk continuous_const)
  have hi : ∫ z, φ (chord z 0 ^ 2) ∂sphereMeasure = ∫ t in (0 : ℝ)..1, φ t := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z ↦ h0 _ ⟨sq_nonneg _, pow_le_one₀ (chord_nonneg _ _) (chord_le_one _ _)⟩)
        (hφc.comp (hc.pow 2)).aestronglyMeasurable,
      lintegral_comp_chord_sq (φ := fun t ↦ ENNReal.ofReal (φ t)) (by fun_prop) 0,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae _ hφc.aestronglyMeasurable]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h0 t (Ioo_subset_Icc_self ht)
  have hb : ∫ t in (0 : ℝ)..1, φ t =
      (k.factorial * (n - k).factorial : ℝ) / (n + 1).factorial := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp only [hφ]
    push_cast
    rw [Complex.integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hk]
  have hfac : ((n + 1).factorial : ℝ) =
      (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by
    rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk]
    push_cast
    ring
  simp only [hz]
  rw [hi, hb, hfac, div_mul_cancel_right₀ (by positivity), one_div]

/-- The coordinates of `Φₙ` are orthonormal in `L²(dS)`. -/
private lemma integral_coherentVector_mul_conj (n : ℕ) (j k : Fin (n + 1)) :
    ∫ z, coherentVector n z j * conj (coherentVector n z k) ∂sphereMeasure =
      if j = k then 1 else 0 := by
  set c : Fin (n + 1) → ℝ := fun i ↦ √((n + 1) * n.choose i) with hc
  have h : ∀ z, coherentVector n z j * conj (coherentVector n z k) =
      (c j * c k : ℂ) * (z ^ (k : ℕ) * conj z ^ (j : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) := by
    intro z
    have hs : ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) =
        ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, ← sq, sqrt_pow_sq, Complex.ofReal_pow]
    simp only [coherentVector, map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj,
      hc]
    rw [div_mul_div_comm, hs]
    ring
  simp only [h]
  rw [integral_const_mul]
  split_ifs with hjk
  · subst hjk
    have h1 : ∀ z : ℂ, z ^ (j : ℕ) * conj z ^ (j : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n =
        ((‖z‖ ^ (2 * (j : ℕ)) / (1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) := fun z ↦ by
      rw [← mul_pow, Complex.mul_conj']
      push_cast
      rw [pow_mul]
    have h2 : c j * c j = (n + 1) * n.choose j := Real.mul_self_sqrt (by positivity)
    have h3 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    simp only [h1]
    rw [integral_complex_ofReal, integral_norm_pow_div (Nat.le_of_lt_succ j.isLt),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, h2, mul_one_div_cancel (by positivity),
      Complex.ofReal_one]
  · rw [integral_monomial_of_ne n (fun e ↦ hjk (Fin.ext e.symm)), mul_zero]

private lemma norm_coherentVector_sq (n : ℕ) (z : ℂ) : ‖coherentVector n z‖ ^ 2 = n + 1 := by
  have h := inner_coherentVector n z z
  rw [inner_self_eq_norm_sq_to_K, coh_self, one_pow, mul_one] at h
  have h' : ((‖coherentVector n z‖ ^ 2 : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by simpa using h
  exact Complex.ofReal_injective h'

private lemma continuous_coherentVector (n : ℕ) : Continuous (coherentVector n) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    .div (by fun_prop) (by fun_prop) fun z ↦ sqrt_pow_ne n z

/-- The monomials are orthogonal in `Hₙ` and `Φₙ` is a coherent system. -/
theorem isCoherent_coherentVector (n : ℕ) :
    IsCoherent sphereMeasure (coherentVector n) (n + 1) := by
  have hΦ := continuous_coherentVector n
  refine ⟨by positivity, norm_coherentVector_sq n, fun u ↦ ?_, fun u v ↦ ?_⟩
  · refine MemLp.of_bound (hΦ.inner continuous_const).aestronglyMeasurable
      (√(n + 1) * ‖u‖) (ae_of_all _ fun z ↦ (norm_inner_le_norm _ _).trans_eq ?_)
    rw [← norm_coherentVector_sq n z, Real.sqrt_sq (norm_nonneg _)]
  · have hint : ∀ j k : Fin (n + 1), Integrable (fun z ↦
        conj (u j) * v k * (coherentVector n z j * conj (coherentVector n z k)))
        sphereMeasure := fun j k ↦ by
      have hc : ∀ i, Continuous fun z ↦ coherentVector n z i := fun i ↦
        (PiLp.continuous_apply 2 _ i).comp hΦ
      refine .of_bound (continuous_const.mul ((hc j).mul
        (Complex.continuous_conj.comp (hc k)))).aestronglyMeasurable
        (‖conj (u j) * v k‖ * (√(n + 1) * √(n + 1))) (ae_of_all _ fun z ↦ ?_)
      have hb : ∀ i, ‖coherentVector n z i‖ ≤ √(n + 1) := fun i ↦
        (PiLp.norm_apply_le _ i).trans_eq <| by
          rw [← norm_coherentVector_sq n z, Real.sqrt_sq (norm_nonneg _)]
      rw [norm_mul, norm_mul (coherentVector n z j), RCLike.norm_conj (coherentVector n z k)]
      gcongr
      exacts [hb j, hb k]
    have h : ∀ z, inner ℂ u (coherentVector n z) * inner ℂ (coherentVector n z) v =
        ∑ j, ∑ k, conj (u j) * v k *
          (coherentVector n z j * conj (coherentVector n z k)) := fun z ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [h]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint j k]
    simp only [integral_const_mul, integral_coherentVector_mul_conj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, RCLike.inner_apply]
    ring

/-- The sections of level `n` are the functions `z ↦ ⟨Φₙ(z), u⟩`. -/
theorem isSection_iff_exists_inner :
    IsSection n F ↔ ∃ u, ∀ z, F z = inner ℂ (coherentVector n z) u := by
  have hs : ∀ k : Fin (n + 1), ((√((n + 1) * n.choose k) : ℝ) : ℂ) ≠ 0 := fun k ↦ by
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ∀ (u : EuclideanSpace ℂ (Fin (n + 1))) z, inner ℂ (coherentVector n z) u =
      (∑ k : Fin (n + 1), u k * (√((n + 1) * n.choose k) : ℝ) * z ^ (k : ℕ)) /
        (√(1 + ‖z‖ ^ 2) ^ n : ℝ) := fun u z ↦ by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coherentVector, RCLike.inner_apply, map_div₀, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  constructor
  · rintro ⟨p, hp, hF⟩
    refine ⟨WithLp.toLp 2 fun k ↦ p.coeff k / (√((n + 1) * n.choose k) : ℝ), fun z ↦ ?_⟩
    rw [hF, h, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * z ^ k)]
    simp only [div_mul_cancel₀ _ (hs _)]
  · rintro ⟨u, hF⟩
    refine ⟨∑ k : Fin (n + 1),
      Polynomial.C (u k * (√((n + 1) * n.choose k) : ℝ)) * X ^ (k : ℕ),
      natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt), fun z ↦ ?_⟩
    rw [hF, h, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- The reproducing formula. -/
theorem IsSection.reproducing (hF : IsSection n F) (ζ : ℂ) :
    (n + 1) * ∫ z, coh ζ z ^ n * F z ∂sphereMeasure = F ζ := by
  obtain ⟨u, hu⟩ := isSection_iff_exists_inner.1 hF
  rw [← integral_const_mul, hu ζ,
    ← (isCoherent_coherentVector n).integral_eq (coherentVector n ζ) u]
  simp only [inner_coherentVector, hu, mul_assoc]

/-- `Kₙ` is the reproducing kernel of `Hₙ` (p. 376). -/
theorem scalarProduct_bergmanKernel {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    scalarProduct n (fun z ↦ p.eval z) (fun z ↦ bergmanKernel n z w) = p.eval w := by
  have hF : IsSection n fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ) := ⟨p, hp, fun _ ↦ rfl⟩
  have h : ∀ z, p.eval z * conj (bergmanKernel n z w) / ((1 + ‖z‖ ^ 2) ^ n : ℝ) =
      (√(1 + ‖w‖ ^ 2) ^ n : ℝ) *
        ((n + 1) * (coh w z ^ n * (p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)))) := fun z ↦ by
    have hz := sqrt_pow_ne n z
    have hw := sqrt_pow_ne n w
    rw [coh_pow_eq, ← sqrt_pow_sq, Complex.ofReal_pow, bergmanKernel]
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, Complex.conj_conj]
    rw [mul_comm (conj z) w]
    field_simp
  simp only [scalarProduct, h]
  rw [integral_const_mul, integral_const_mul, hF.reproducing w,
    mul_div_cancel₀ _ (sqrt_pow_ne n w)]

/-- The scalar products of the normalized kernels. -/
theorem scalarProduct_normalizedKernel (n : ℕ) (z w : ℂ) :
    scalarProduct n (normalizedKernel n z) (normalizedKernel n w) = coh w z ^ n := by
  have h : ∀ x, normalizedKernel n z x * conj (normalizedKernel n w x) /
      ((1 + ‖x‖ ^ 2) ^ n : ℝ) = (n + 1) * (coh w x ^ n * coh x z ^ n) := fun x ↦ by
    have hx := sqrt_pow_ne n x
    have hz := sqrt_pow_ne n z
    have hw := sqrt_pow_ne n w
    have hs : ((√(n + 1) : ℝ) : ℂ) ^ 2 = n + 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [coh_pow_eq, coh_pow_eq, ← sqrt_pow_sq, Complex.ofReal_pow, normalizedKernel,
      normalizedKernel]
    simp only [map_mul, map_pow, map_add, map_one, map_div₀, Complex.conj_conj,
      Complex.conj_ofReal]
    rw [mul_comm (conj x) w, ← hs]
    field_simp
  simp only [scalarProduct, h]
  rw [integral_const_mul, (isSection_coh_pow n z).reproducing w]

/-- Formula (2.1): the weighted modulus of the kernel is a function of the chordal distance. -/
theorem norm_bergmanKernel_div (n : ℕ) (z w : ℂ) :
    ‖bergmanKernel n z w‖ / (√(1 + ‖z‖ ^ 2) ^ n * √(1 + ‖w‖ ^ 2) ^ n) =
      (n + 1) * √(1 - chord z w ^ 2) ^ n := by
  have h : √(1 - chord z w ^ 2) = ‖coh z w‖ := by
    rw [← norm_coh_sq, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ‖(n : ℂ) + 1‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
  rw [h, ← norm_pow (coh z w), coh_pow_eq, bergmanKernel, norm_div, norm_mul, norm_mul, h1,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (sqrt_one_add_pos z).le n),
    Real.norm_of_nonneg (pow_nonneg (sqrt_one_add_pos w).le n), mul_div_assoc]

private lemma norm_sq_div_sqrt (n : ℕ) (x z : ℂ) :
    ‖x / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sqrt_one_add_pos z).le n),
    div_pow, sqrt_pow_sq]

/-- Definition 1.1 in terms of sections. -/
theorem isSamplingAt_iff {C : ℝ} {Λ : Finset ℂ} :
    IsSamplingAt C n Λ ↔ ∀ F, IsSection n F →
      C⁻¹ / n * ∑ z ∈ Λ, ‖F z‖ ^ 2 ≤ ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ∧
        ∫ z, ‖F z‖ ^ 2 ∂sphereMeasure ≤ C / n * ∑ z ∈ Λ, ‖F z‖ ^ 2 := by
  constructor
  · rintro h F ⟨p, hp, hF⟩
    simp only [hF, norm_sq_div_sqrt]
    simpa only [normSq] using h p hp
  · intro h p hp
    have := h (fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)) ⟨p, hp, fun _ ↦ rfl⟩
    simpa only [normSq, norm_sq_div_sqrt] using this

/-- Definition 1.2 in terms of sections. -/
theorem isInterpolatingAt_iff {C : ℝ} {Λ : Finset ℂ} :
    IsInterpolatingAt C n Λ ↔ ∀ a : ℂ → ℂ,
      C⁻¹ / n * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤ ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure ∧
        ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure ≤ C / n * ∑ w ∈ Λ, ‖a w‖ ^ 2 := by
  refine forall_congr' fun a ↦ ?_
  have h : ∀ z : ℂ, ‖∑ w ∈ Λ, a w * (1 + conj w * z) ^ n / (√(1 + ‖w‖ ^ 2) ^ n : ℝ)‖ ^ 2 /
      (1 + ‖z‖ ^ 2) ^ n = ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 := fun z ↦ by
    rw [← norm_sq_div_sqrt, Finset.sum_div]
    refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [coh_pow_eq, mul_comm (conj w)]
    ring
  simp only [h]

/-- The Gram matrix of the normalized kernels. -/
theorem integral_norm_sum_coh_sq (n : ℕ) (Λ : Finset ℂ) (a : ℂ → ℂ) :
    ((n + 1) * ∫ z, ‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 ∂sphereMeasure : ℝ) =
      ∑ v ∈ Λ, ∑ w ∈ Λ, conj (a v) * a w * coh v w ^ n := by
  have h : ∀ z : ℂ, ((‖∑ w ∈ Λ, a w * coh z w ^ n‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ Λ, ∑ w ∈ Λ, conj (a v) * a w * (coh v z ^ n * coh z w ^ n) := fun z ↦ by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, map_pow, conj_coh]
    ring
  have hint : ∀ v w : ℂ, Integrable
      (fun z ↦ conj (a v) * a w * (coh v z ^ n * coh z w ^ n)) sphereMeasure := fun v w ↦ by
    have h1 : Continuous fun z ↦ coh v z :=
      continuous_coh.comp (continuous_const.prodMk continuous_id)
    refine .of_bound (continuous_const.mul ((h1.pow n).mul
      (isSection_coh_pow n w).continuous)).aestronglyMeasurable ‖conj (a v) * a w‖
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (norm_coh_le_one _ _))
      (pow_le_one₀ (norm_nonneg _) (norm_coh_le_one _ _)) (by positivity) zero_le_one).trans_eq
      (mul_one 1)
  have hn : (((n : ℝ) + 1 : ℝ) : ℂ) = n + 1 := by
    push_cast
    ring
  rw [Complex.ofReal_mul, hn, ← integral_complex_ofReal]
  simp only [h]
  rw [integral_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun w _ ↦ hint v w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_finsetSum _ fun w _ ↦ hint v w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_const_mul, ← (isSection_coh_pow n w).reproducing v]
  ring

/-- A sampling set has at least `n + 1 = dim Hₙ` points (p. 375). -/
theorem IsSamplingAt.le_card {C : ℝ} {Λ : Finset ℂ} (h : IsSamplingAt C n Λ) :
    n + 1 ≤ Λ.card := by
  by_contra hc
  set p : ℂ[X] := ∏ z ∈ Λ, (X - Polynomial.C z) with hp
  have hdeg : p.natDegree ≤ n := by
    rw [hp, natDegree_finsetProd_X_sub_C_eq_card]
    omega
  have hzero : ∀ z ∈ Λ, p.eval z = 0 := fun z hz ↦ by
    rw [hp, eval_prod]
    exact Finset.prod_eq_zero hz (by simp)
  have h1 := (h p hdeg).2
  rw [Finset.sum_eq_zero fun z hz ↦ by simp [hzero z hz], mul_zero] at h1
  obtain ⟨u, hu⟩ := isSection_iff_exists_inner.1
    (show IsSection n fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ) from ⟨p, hdeg, fun _ ↦ rfl⟩)
  have h2 : normSq n p = ‖u‖ ^ 2 := by
    rw [← (isCoherent_coherentVector n).integral_norm_sq u, normSq]
    simp only [← hu, norm_sq_div_sqrt]
  have h3 : u = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h2 ▸ h1) (sq_nonneg _)))
  have h4 : p = 0 := Polynomial.funext fun z ↦ by
    have := hu z
    rw [h3, inner_zero_right, div_eq_zero_iff] at this
    rw [eval_zero]
    exact this.resolve_right (sqrt_pow_ne n z)
  exact (monic_prod_X_sub_C (fun z : ℂ ↦ z) Λ).ne_zero h4

/-- An interpolating set has at most `n + 1 = dim Hₙ` points (p. 375). -/
theorem IsInterpolatingAt.card_le {C : ℝ} {Λ : Finset ℂ} (h : IsInterpolatingAt C n Λ) :
    Λ.card ≤ n + 1 := by
  classical
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  rw [isInterpolatingAt_iff] at h
  have hpos : 0 < C⁻¹ / n := by
    have h1 := (h fun w ↦ if w = w₀ then 1 else 0).2
    have h2 : ∫ z, ‖coh z w₀ ^ n‖ ^ 2 ∂sphereMeasure = 1 / (n + 1) := by
      rw [← integral_norm_coh_pow n w₀]
      exact integral_congr_ae (.of_forall fun z ↦ by simp only [norm_pow]; ring)
    have h3 : ∑ w ∈ Λ, ‖if w = w₀ then (1 : ℂ) else 0‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single_of_mem w₀ hw₀ fun w _ hw ↦ by simp [hw]]
      simp
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hw₀, h2, h3,
      mul_one] at h1
    have h4 : 0 < C / n := lt_of_lt_of_le (by positivity) h1
    have h5 : C⁻¹ / n = (C / n)⁻¹ / n ^ 2 := by
      have : (n : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at h4
      field_simp
    have h6 : (0 : ℝ) < n := (Nat.cast_nonneg n).lt_of_ne fun h0 ↦ by simp [← h0] at h4
    rw [h5]
    exact div_pos (inv_pos.2 h4) (pow_pos h6 2)
  have hli : LinearIndependent ℂ fun w : Λ ↦ coherentVector n w := by
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    set a : ℂ → ℂ := fun w ↦ if hw : w ∈ Λ then g ⟨w, hw⟩ else 0 with ha
    have hag : ∀ w : Λ, a w = g w := fun w ↦ by simp [ha]
    have h0 : ∀ z : ℂ, ∑ w ∈ Λ, a w * coh z w ^ n = 0 := fun z ↦ by
      have h1 := congrArg (inner ℂ (coherentVector n z)) hg
      simp only [inner_sum, inner_smul_right, inner_coherentVector, inner_zero_right] at h1
      simp only [← hag] at h1
      rw [Finset.sum_coe_sort Λ fun w ↦ a w * ((n + 1) * coh z w ^ n)] at h1
      simp only [mul_left_comm (a _), ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_add_one_ne_zero n)
    have h1 := (h a).1
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero] at h1
    have h2 : ∑ w ∈ Λ, ‖a w‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hpos)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h2 i i.property
    rwa [pow_eq_zero_iff two_ne_zero, norm_eq_zero, hag] at h3
  simpa using hli.fintype_card_le_finrank

end SamplingPolynomials
