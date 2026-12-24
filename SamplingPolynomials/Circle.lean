/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Frames
public import SamplingPolynomials.Transport
public import SamplingPolynomials.Toeplitz

/-!
# Polynomials on the circle (Section 3)

The roots of unity are both sampling and interpolating, and the density inequalities of
Theorem 3.3 hold without strict inequality. The hypothesis of separation of the paper is not
needed. See `blueprint/I_circle.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate Topology

namespace SamplingPolynomials

/-- The normalized Lebesgue measure of the circle is a probability measure. -/
instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  refine ⟨?_⟩
  rw [circleMeasure, smul_apply, Measure.map_apply Circle.exp.continuous.measurable .univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Integrals over the circle in terms of the angle. -/
theorem integral_circleMeasure (f : Circle → ℝ) (hf : Continuous f) :
    ∫ θ in (0)..(2 * Real.pi), f (Circle.exp θ) = 2 * Real.pi * ∫ z, f z ∂circleMeasure := by
  rw [circleMeasure, integral_smul_measure, integral_map Circle.exp.continuous.aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, intervalIntegral.integral_of_le (by positivity)]

/-- The vectors `(z̄ ^ k)`, `0 ≤ k ≤ n`. Their scalar products `∑ (z w̄) ^ k` are the kernel of
`H_𝕋`. -/
@[expose] noncomputable def circleVector (n : ℕ) (z : Circle) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦ conj (z : ℂ) ^ (k : ℕ)

/-- The kernel is a geometric sum. -/
theorem inner_circleVector (n : ℕ) (z w : Circle) :
    inner ℂ (circleVector n z) (circleVector n w) =
      ∑ k ∈ Finset.range (n + 1), ((z : ℂ) * conj (w : ℂ)) ^ k := by
  rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ ((z : ℂ) * conj (w : ℂ)) ^ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [circleVector, mul_pow, mul_comm]

/-! ## Auxiliary facts -/

private theorem inner_circleVector_left (n : ℕ) (z : Circle)
    (u : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ (circleVector n z) u = ∑ k, u k * (z : ℂ) ^ (k : ℕ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [circleVector]

private theorem continuous_circleVector (n : ℕ) : Continuous (circleVector n) := by
  unfold circleVector
  fun_prop

private theorem integral_circle_pow_mul (j k : ℕ) :
    ∫ z : Circle, conj (z : ℂ) ^ j * (z : ℂ) ^ k ∂circleMeasure = if j = k then 1 else 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : ∫ θ in (0)..(2 * Real.pi), conj (Circle.exp θ : ℂ) ^ j * (Circle.exp θ : ℂ) ^ k =
      (2 * Real.pi) • ∫ z : Circle, conj (z : ℂ) ^ j * (z : ℂ) ^ k ∂circleMeasure := by
    have hc : Continuous fun z : Circle ↦ conj (z : ℂ) ^ j * (z : ℂ) ^ k := by fun_prop
    rw [circleMeasure, integral_smul_measure, integral_map Circle.exp.continuous.aemeasurable
      hc.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity), smul_smul,
      mul_inv_cancel₀ hpi, one_smul, intervalIntegral.integral_of_le (by positivity)]
  rw [← inv_smul_eq_iff₀ hpi] at h
  rw [← h]
  have h1 : ∀ θ : ℝ, conj (Circle.exp θ : ℂ) ^ j * (Circle.exp θ : ℂ) ^ k =
      Complex.exp ((((k : ℤ) - j : ℤ) : ℂ) * Complex.I * θ) := fun θ ↦ by
    rw [Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp only [h1]
  split_ifs with hjk
  · subst hjk
    simp
    field_simp
  · have hm : ((k : ℤ) - j : ℤ) ≠ 0 := by omega
    have hm' : (((k : ℤ) - j : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hm']
    have : (((k : ℤ) - j : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (((k : ℤ) - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- The monomials are orthonormal on the circle. -/
theorem isCoherent_circleVector (n : ℕ) :
    IsCoherent circleMeasure (circleVector n) (n + 1) := by
  have := isProbabilityMeasure_circleMeasure
  refine ⟨by positivity, fun z ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq]
    simp [circleVector]
  · have hc : Continuous fun z ↦ inner ℂ (circleVector n z) u :=
      (continuous_circleVector n).inner continuous_const
    refine MemLp.of_bound hc.aestronglyMeasurable (∑ k, ‖u k‖) (ae_of_all _ fun z ↦ ?_)
    rw [inner_circleVector_left]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp
  · have h : ∀ z, inner ℂ u (circleVector n z) * inner ℂ (circleVector n z) v =
        ∑ j, ∑ k, conj (u j) * v k * (conj (z : ℂ) ^ (j : ℕ) * (z : ℂ) ^ (k : ℕ)) := fun z ↦ by
      rw [← inner_conj_symm u, inner_circleVector_left, inner_circleVector_left, map_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow]
      ring
    have hi : ∀ j k : Fin (n + 1), Integrable (fun z : Circle ↦
        conj (u j) * v k * (conj (z : ℂ) ^ (j : ℕ) * (z : ℂ) ^ (k : ℕ))) circleMeasure :=
      fun j k ↦ Integrable.of_bound (C := ‖conj (u j) * v k‖)
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ by simp)
    simp only [h]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi j k, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hi j k]
    simp only [integral_const_mul, integral_circle_pow_mul, Fin.val_inj]
    simp [mul_comm]

/-- The `L²` norm of the function of `u`, in the angle. -/
private theorem intervalIntegral_norm_inner_sq (n : ℕ) (u : EuclideanSpace ℂ (Fin (n + 1))) :
    ∫ θ in (0)..(2 * Real.pi), ‖inner ℂ (circleVector n (Circle.exp θ)) u‖ ^ 2 =
      2 * Real.pi * ‖u‖ ^ 2 := by
  have hc : Continuous fun z ↦ ‖inner ℂ (circleVector n z) u‖ ^ 2 :=
    ((continuous_circleVector n).inner continuous_const).norm.pow 2
  rw [integral_circleMeasure _ hc, (isCoherent_circleVector n).integral_norm_sq]

/-- The coefficient vector of a polynomial of degree at most `n`. -/
private theorem exists_vector_eval (n : ℕ) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∀ z : Circle, inner ℂ (circleVector n z) u = p.eval (z : ℂ) := by
  refine ⟨WithLp.toLp 2 fun k ↦ p.coeff k, fun z ↦ ?_⟩
  rw [inner_circleVector_left, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * (z : ℂ) ^ k)]

/-- The polynomial with a given coefficient vector. -/
private theorem exists_polynomial_eval (n : ℕ) (u : EuclideanSpace ℂ (Fin (n + 1))) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z : Circle, p.eval (z : ℂ) = inner ℂ (circleVector n z) u := by
  refine ⟨∑ k : Fin (n + 1), C (u k) * X ^ (k : ℕ), ?_, fun z ↦ ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)
  · simp [inner_circleVector_left, eval_finsetSum]

/-- Definition 3.1 in terms of the vectors of the kernel. -/
theorem isCircleSamplingAt_iff {C : ℝ} {n : ℕ} {Λ : Finset Circle} :
    IsCircleSamplingAt C n Λ ↔ ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      C⁻¹ / n * ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ 2 * Real.pi * ‖u‖ ^ 2 ∧
        2 * Real.pi * ‖u‖ ^ 2 ≤ C / n * ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 := by
  constructor
  · intro h u
    obtain ⟨p, hp, hpu⟩ := exists_polynomial_eval n u
    have := h p hp
    simp only [hpu, intervalIntegral_norm_inner_sq] at this
    exact this
  · intro h p hp
    obtain ⟨u, hu⟩ := exists_vector_eval n hp
    simp only [← hu, intervalIntegral_norm_inner_sq]
    exact h u

/-- For `z ≠ w` the normalized kernel is the scalar product of the kernel vectors. -/
private theorem circleKernel_eq (n : ℕ) {w z : Circle} (h : z ≠ w) :
    circleKernel n w z =
      ((√(n + 1) : ℝ) : ℂ)⁻¹ * inner ℂ (circleVector n z) (circleVector n w) := by
  have h1 : conj (w : ℂ) * z ≠ 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, Ne, Circle.coe_eq_one, inv_mul_eq_one]
    exact h.symm
  rw [inner_circleVector, mul_comm (z : ℂ), geom_sum_eq h1, circleKernel,
    ← neg_div_neg_eq ((conj (w : ℂ) * z) ^ (n + 1) - 1), neg_sub, neg_sub, div_mul_eq_div_div,
    div_right_comm, inv_mul_eq_div]

/-- The norm in `L²` of a combination of normalized kernels. -/
private theorem intervalIntegral_norm_sum_circleKernel (n : ℕ) (Λ : Finset Circle)
    (a : Circle → ℂ) :
    ∫ θ in (0)..(2 * Real.pi), ‖∑ w ∈ Λ, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 =
      2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a w • circleVector n w‖ ^ 2 := by
  have hcount : (Circle.exp ⁻¹' (Λ : Set Circle)).Countable := by
    rw [← biUnion_preimage_singleton]
    refine Λ.countable_toSet.biUnion fun w _ ↦ ?_
    rcases (Circle.exp ⁻¹' {w}).eq_empty_or_nonempty with h | ⟨t, ht⟩
    · rw [h]
      exact countable_empty
    refine (countable_range fun m : ℤ ↦ t + m * (2 * Real.pi)).mono fun s hs ↦ ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hs.trans ht.symm)
    exact ⟨m, hm.symm⟩
  have hae : ∀ᵐ θ : ℝ, θ ∈ uIoc 0 (2 * Real.pi) →
      ‖∑ w ∈ Λ, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 =
        (n + 1 : ℝ)⁻¹ * ‖inner ℂ (circleVector n (Circle.exp θ))
          (∑ w ∈ Λ, a w • circleVector n w)‖ ^ 2 := by
    filter_upwards [hcount.ae_notMem volume] with θ hθ _
    have : ∑ w ∈ Λ, a w * circleKernel n w (Circle.exp θ) = ((√(n + 1) : ℝ) : ℂ)⁻¹ *
        inner ℂ (circleVector n (Circle.exp θ)) (∑ w ∈ Λ, a w • circleVector n w) := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [circleKernel_eq n (fun h : Circle.exp θ = w ↦ hθ (by simpa [h] using hw)),
        inner_smul_right, mul_left_comm]
    rw [this, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, Real.sq_sqrt (by positivity)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral_norm_inner_sq]
  ring

/-- Definition 3.2 in terms of the vectors of the kernel. -/
theorem isCircleInterpolatingAt_iff {C : ℝ} {n : ℕ} {Λ : Finset Circle} :
    IsCircleInterpolatingAt C n Λ ↔ ∀ a : Circle → ℂ,
      C⁻¹ * ∑ w ∈ Λ, ‖a w‖ ^ 2 ≤
          2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a w • circleVector n w‖ ^ 2 ∧
        2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a w • circleVector n w‖ ^ 2 ≤
          C * ∑ w ∈ Λ, ‖a w‖ ^ 2 := by
  simp only [IsCircleInterpolatingAt, intervalIntegral_norm_sum_circleKernel]

/-! ## The roots of unity (p. 383) -/

/-- There are `n + 1` roots of unity. -/
private theorem card_rootsFamily (n : ℕ) : (rootsFamily n).card = n + 1 := by
  classical
  rw [rootsFamily, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 : ((i : ℕ) : ℤ) - (j : ℕ) = m * (n + 1) := by
    have : ((i : ℕ) : ℝ) - (j : ℕ) = m * (n + 1) := by
      field_simp at hm
      linarith
    exact_mod_cast this
  have h2 : ((i : ℕ) : ℤ) - (j : ℕ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := (n + 1 : ℤ)) ⟨m, by rw [h1, mul_comm]⟩
      (abs_lt.2 (by omega))
  exact Fin.ext (by omega)

private theorem pow_eq_one_of_mem_rootsFamily {n : ℕ} {z : Circle} (hz : z ∈ rootsFamily n) :
    (z : ℂ) ^ (n + 1) = 1 := by
  classical
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
  rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
  refine Complex.exp_eq_one_iff.2 ⟨(j : ℕ), ?_⟩
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

open Classical in
/-- The kernel vectors at the roots of unity are orthogonal. -/
private theorem inner_circleVector_rootsFamily {n : ℕ} {z w : Circle} (hz : z ∈ rootsFamily n)
    (hw : w ∈ rootsFamily n) :
    inner ℂ (circleVector n z) (circleVector n w) = if z = w then (n + 1 : ℂ) else 0 := by
  have hc : conj (w : ℂ) = (w : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [inner_circleVector, hc]
  split_ifs with h
  · subst h
    simp
  · have h1 : (z : ℂ) * (w : ℂ)⁻¹ ≠ 1 := by
      rw [← Circle.coe_inv, ← Circle.coe_mul, Ne, Circle.coe_eq_one, mul_inv_eq_one]
      exact h
    rw [geom_sum_eq h1, mul_pow, inv_pow, pow_eq_one_of_mem_rootsFamily hz,
      pow_eq_one_of_mem_rootsFamily hw, inv_one, mul_one, sub_self, zero_div]

/-- The normalized kernel vectors at the roots of unity are an orthonormal basis. -/
private theorem exists_orthonormalBasis_rootsFamily (n : ℕ) :
    ∃ b : OrthonormalBasis (rootsFamily n) ℂ (EuclideanSpace ℂ (Fin (n + 1))),
      ∀ w, b w = ((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n w := by
  set v : rootsFamily n → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun w ↦ ((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n w
  have hs : ((√(n + 1) : ℝ) : ℂ) * ((√(n + 1) : ℝ) : ℂ) = (n + 1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hv : Orthonormal ℂ v := by
    classical
    refine orthonormal_iff_ite.2 fun z w ↦ ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      inner_circleVector_rootsFamily z.property w.property, Subtype.coe_inj]
    split_ifs
    · rw [← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ hn]
    · simp
  have hsp : ⊤ ≤ Submodule.span ℂ (range v) :=
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_coe, card_rootsFamily, finrank_euclideanSpace_fin])).ge
  exact ⟨OrthonormalBasis.mk hv hsp, fun w ↦ by rw [OrthonormalBasis.coe_mk]⟩

private theorem norm_sq_inv_sqrt (n : ℕ) : ‖((√(n + 1) : ℝ) : ℂ)⁻¹‖ ^ 2 = (n + 1 : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]

private theorem sum_norm_inner_rootsFamily (n : ℕ) (u : EuclideanSpace ℂ (Fin (n + 1))) :
    ∑ w ∈ rootsFamily n, ‖inner ℂ (circleVector n w) u‖ ^ 2 = (n + 1) * ‖u‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_rootsFamily n
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [← b.sum_sq_norm_inner_right u]
  simp only [hb, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, norm_sq_inv_sqrt]
  rw [← Finset.mul_sum, mul_inv_cancel_left₀ hn,
    Finset.sum_coe_sort (rootsFamily n) fun w ↦ ‖inner ℂ (circleVector n w) u‖ ^ 2]

private theorem norm_sum_smul_rootsFamily (n : ℕ) (a : Circle → ℂ) :
    ‖∑ w ∈ rootsFamily n, a w • circleVector n w‖ ^ 2 =
      (n + 1) * ∑ w ∈ rootsFamily n, ‖a w‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_rootsFamily n
  have hs : ((√(n + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have h : ∑ w ∈ rootsFamily n, a w • circleVector n w =
      ∑ w : rootsFamily n, (((√(n + 1) : ℝ) : ℂ) * a w) • b w := by
    rw [← Finset.sum_coe_sort (rootsFamily n)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hb, smul_smul, mul_right_comm, mul_inv_cancel₀ hs, one_mul]
  rw [h, ← b.sum_sq_norm_inner_right, ← Finset.sum_coe_sort (rootsFamily n) fun w ↦ ‖a w‖ ^ 2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [b.orthonormal.inner_right_fintype, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.sq_sqrt (by positivity)]

/-- The quadrature formula of the roots of unity. -/
theorem sum_rootsFamily (n : ℕ) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    2 * Real.pi / (n + 1) * ∑ z ∈ rootsFamily n, ‖p.eval (z : ℂ)‖ ^ 2 =
      ∫ θ in (0)..(2 * Real.pi), ‖p.eval (Circle.exp θ : ℂ)‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_vector_eval n hp
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [← hu, intervalIntegral_norm_inner_sq, sum_norm_inner_rootsFamily]
  field_simp

/-- The normalized kernels at the roots of unity are orthogonal. -/
theorem integral_rootsFamily (n : ℕ) (a : Circle → ℂ) :
    2 * Real.pi * ∑ w ∈ rootsFamily n, ‖a w‖ ^ 2 =
      ∫ θ in (0)..(2 * Real.pi),
        ‖∑ w ∈ rootsFamily n, a w * circleKernel n w (Circle.exp θ)‖ ^ 2 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral_norm_sum_circleKernel, norm_sum_smul_rootsFamily]
  field_simp

/-- The roots of unity are a sampling and an interpolating family for `H_𝕋`. -/
theorem rootsFamily_isSampling_and_isInterpolating :
    IsCircleSampling rootsFamily ∧ IsCircleInterpolating rootsFamily := by
  have hpi := Real.pi_gt_three
  have h2 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨⟨2 * Real.pi, by positivity, fun n hn p hp ↦ ?_⟩,
    ⟨2 * Real.pi, by positivity, fun n _ a ↦ ?_⟩⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hS : 0 ≤ ∑ z ∈ rootsFamily n, ‖p.eval (z : ℂ)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← sum_rootsFamily n hp]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hS
      rw [div_le_div_iff₀ hn0 (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n + 1)
      nlinarith
    · refine mul_le_mul_of_nonneg_right ?_ hS
      exact div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
  · have hS : 0 ≤ ∑ w ∈ rootsFamily n, ‖a w‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← integral_rootsFamily n a]
    exact ⟨mul_le_mul_of_nonneg_right (h2.trans (by linarith)) hS, le_rfl⟩

/-! ## Theorem 3.3 -/

/-- The space `H_𝕋` in `L²(ν)`, with the orthonormal basis of the monomials. -/
private theorem exists_monomialBasis (n : ℕ) :
    ∃ (H : Submodule ℂ (Lp ℂ 2 circleMeasure)) (_ : FiniteDimensional ℂ H)
      (b : OrthonormalBasis (Fin (n + 1)) ℂ H),
      ∀ k, (b k : Lp ℂ 2 circleMeasure) =ᵐ[circleMeasure] fun z ↦ (z : ℂ) ^ (k : ℕ) := by
  have := isProbabilityMeasure_circleMeasure
  let m : Fin (n + 1) → C(Circle, ℂ) := fun k ↦ ⟨fun z ↦ (z : ℂ) ^ (k : ℕ), by fun_prop⟩
  let v : Fin (n + 1) → Lp ℂ 2 circleMeasure :=
    fun k ↦ ContinuousMap.toLp 2 circleMeasure ℂ (m k)
  have hm : ∀ k, v k =ᵐ[circleMeasure] fun z ↦ (z : ℂ) ^ (k : ℕ) := fun k ↦
    ContinuousMap.coeFn_toLp circleMeasure (m k)
  have hv : Orthonormal ℂ v := by
    refine orthonormal_iff_ite.2 fun j k ↦ ?_
    have h : ∫ z, inner ℂ (v j z) (v k z) ∂circleMeasure =
        ∫ z : Circle, conj (z : ℂ) ^ (j : ℕ) * (z : ℂ) ^ (k : ℕ) ∂circleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hm j, hm k] with z hj hk
      rw [hj, hk, RCLike.inner_apply, map_pow, mul_comm]
    rw [L2.inner_def, h, integral_circle_pow_mul]
    simp only [Fin.val_inj]
  let b₀ := Module.Basis.span hv.linearIndependent
  have hb₀ : ∀ k, (b₀ k : Lp ℂ 2 circleMeasure) = v k := fun k ↦
    Module.Basis.coe_span_apply hv.linearIndependent k
  have hon : Orthonormal ℂ b₀ := by
    refine orthonormal_iff_ite.2 fun j k ↦ ?_
    rw [Submodule.coe_inner, hb₀, hb₀]
    exact orthonormal_iff_ite.1 hv j k
  refine ⟨Submodule.span ℂ (range v), FiniteDimensional.span_of_finite ℂ (finite_range v),
    b₀.toOrthonormalBasis hon, fun k ↦ ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, hb₀]
  exact hm k

/-- The matrix of a Toeplitz operator. -/
private theorem inner_toeplitz {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {H : Submodule ℂ (Lp ℂ 2 σ)} [FiniteDimensional ℂ H] {f : X → ℂ} (hf : MemLp f ∞ σ)
    (g h : H) : inner ℂ g (toeplitz H hf h) =
      ∫ x, conj ((g : Lp ℂ 2 σ) x) * (f x * (h : Lp ℂ 2 σ) x) ∂σ := by
  simp only [toeplitz, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply]
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hf.toLp f)
    (h : Lp ℂ 2 σ), hf.coeFn_toLp] with x h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1, RCLike.inner_apply, mul_comm]
  simp [h2]

/-- The trace of `2 T_1 - T_z T_z̄ - T_z̄ T_z` on `H_𝕋`, from the matrices of the operators. -/
private theorem trace_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℂ E) (T₁ S R : E →ₗ[ℂ] E)
    (h1 : ∀ k, inner ℂ (b k) (T₁ (b k)) = 1)
    (hS : ∀ j k : Fin (n + 1), inner ℂ (b j) (S (b k)) = if (j : ℕ) = k + 1 then 1 else 0)
    (hR : ∀ j k : Fin (n + 1), inner ℂ (b j) (R (b k)) = if (j : ℕ) + 1 = k then 1 else 0) :
    LinearMap.trace ℂ E ((2 : ℂ) • T₁ - S ∘ₗ R - R ∘ₗ S) = 2 := by
  have hcomp : ∀ (P Q : E →ₗ[ℂ] E) (k), inner ℂ (b k) (P (Q (b k))) =
      ∑ j, inner ℂ (b j) (Q (b k)) * inner ℂ (b k) (P (b j)) := fun P Q k ↦ by
    conv_lhs => rw [← b.sum_repr' (Q (b k))]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  have hSR : ∑ k, inner ℂ (b k) (S (R (b k))) = (n : ℂ) := by
    simp only [hcomp, hS, hR]
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by simp, zero_add]
    have : ∀ k : Fin n, (∑ j : Fin (n + 1), (if (j : ℕ) + 1 = (k.succ : ℕ) then (1 : ℂ) else 0) *
        if (k.succ : ℕ) = j + 1 then 1 else 0) = 1 := fun k ↦ by
      rw [Finset.sum_eq_single k.castSucc]
      · simp
      · intro j _ hj
        rw [ite_eq_right, zero_mul]
        exact fun h ↦ hj (Fin.ext (by simpa using h))
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  have hRS : ∑ k, inner ℂ (b k) (R (S (b k))) = (n : ℂ) := by
    simp only [hcomp, hS, hR]
    have h0 : (∑ j : Fin (n + 1), (if (j : ℕ) = (Fin.last n : ℕ) + 1 then (1 : ℂ) else 0) *
        if (Fin.last n : ℕ) + 1 = j then 1 else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have := j.isLt
      rw [ite_eq_right, zero_mul]
      simp only [Fin.val_last]
      omega
    rw [Fin.sum_univ_castSucc, h0, add_zero]
    have : ∀ k : Fin n, (∑ j : Fin (n + 1),
        (if (j : ℕ) = (k.castSucc : ℕ) + 1 then (1 : ℂ) else 0) *
          if (k.castSucc : ℕ) + 1 = j then 1 else 0) = 1 := fun k ↦ by
      rw [Finset.sum_eq_single k.succ]
      · simp
      · intro j _ hj
        rw [ite_eq_right, zero_mul]
        exact fun h ↦ hj (Fin.ext (by simpa using h))
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_sub_right,
    inner_smul_right, h1, Finset.sum_sub_distrib, hSR, hRS]
  simp
  ring

/-- The off-diagonal integral of the kernel, computed with Proposition 3.4 (p. 385). -/
theorem integral_offDiagonal_circle (n : ℕ) :
    ∫ x, ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
      ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure ∂circleMeasure = 2 := by
  have := isProbabilityMeasure_circleMeasure
  obtain ⟨H, _, b, hb⟩ := exists_monomialBasis n
  have hf : MemLp (fun z : Circle ↦ (z : ℂ)) ∞ circleMeasure :=
    MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ (by simp))
  have hf' : MemLp (fun z : Circle ↦ conj (z : ℂ)) ∞ circleMeasure :=
    MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ (by simp))
  have hf2 : MemLp (fun z : Circle ↦ ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)) ∞ circleMeasure :=
    MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ (by simp))
  have hmat : ∀ {f : Circle → ℂ} (hf : MemLp f ∞ circleMeasure) (j k : Fin (n + 1)),
      inner ℂ (b j) (toeplitz H hf (b k)) =
        ∫ z : Circle, conj (z : ℂ) ^ (j : ℕ) * (f z * (z : ℂ) ^ (k : ℕ)) ∂circleMeasure := by
    intro f hf j k
    rw [inner_toeplitz]
    refine integral_congr_ae ?_
    filter_upwards [hb j, hb k] with z hj hk
    rw [hj, hk, map_pow]
  have htr : LinearMap.trace ℂ H ((2 : ℂ) • toeplitz H hf2 - toeplitz H hf ∘ₗ toeplitz H hf' -
      toeplitz H hf' ∘ₗ toeplitz H hf) = 2 := by
    refine trace_shift b _ _ _ (fun k ↦ ?_) (fun j k ↦ ?_) (fun j k ↦ ?_)
    · rw [hmat]
      simp only [Circle.norm_coe, one_pow, Complex.ofReal_one, one_mul]
      rw [integral_circle_pow_mul, ite_eq_left rfl]
    · rw [hmat]
      simp only [← pow_succ']
      rw [integral_circle_pow_mul]
    · rw [hmat]
      simp only [← mul_assoc, ← pow_succ]
      rw [integral_circle_pow_mul]
  have h := (proposition3_4 b hf hf' hf2).trans htr
  have hK : ∀ x y : Circle, ∑ k : Fin (n + 1), (x : ℂ) ^ (k : ℕ) * conj ((y : ℂ) ^ (k : ℕ)) =
      inner ℂ (circleVector n x) (circleVector n y) := fun x y ↦ by
    rw [inner_circleVector,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ((x : ℂ) * conj (y : ℂ)) ^ k)]
    simp only [map_pow, mul_pow]
  have hbb : ∀ᵐ z ∂circleMeasure, ∀ k, (b k : Lp ℂ 2 circleMeasure) z = (z : ℂ) ^ (k : ℕ) :=
    ae_all_iff.2 hb
  have hI : ∫ x, ∫ y, ‖(x : ℂ) - y‖ ^ 2 * ‖∑ k, (b k : Lp ℂ 2 circleMeasure) x *
        conj ((b k : Lp ℂ 2 circleMeasure) y)‖ ^ 2 ∂circleMeasure ∂circleMeasure =
      ∫ x, ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hbb] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hbb] with y hy
    simp only [hx, hy, hK]
  rw [hI] at h
  exact_mod_cast h

/-- Bessel's inequality for polynomials with one degree more: `q = r + c z ^ (n + 1)`, and
`z ^ (n + 1)` has the same modulus as `z ^ n`. -/
private theorem sum_norm_inner_succ_le {n : ℕ} {Λ : Finset Circle} {B : ℝ}
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2)
    (v : EuclideanSpace ℂ (Fin (n + 2))) :
    ∑ z ∈ Λ, ‖inner ℂ (circleVector (n + 1) z) v‖ ^ 2 ≤ 2 * (B * (n + 1)) * ‖v‖ ^ 2 := by
  set r : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 fun k ↦ v k.castSucc with hr
  set t : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (v (Fin.last _))
    with ht
  have hv : ‖v‖ ^ 2 = ‖r‖ ^ 2 + ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [hr, ht]
  have hpt : ∀ z : Circle, ‖inner ℂ (circleVector (n + 1) z) v‖ ^ 2 ≤
      2 * ‖inner ℂ (circleVector n z) r‖ ^ 2 + 2 * ‖inner ℂ (circleVector n z) t‖ ^ 2 := by
    intro z
    have h1 : inner ℂ (circleVector (n + 1) z) v =
        inner ℂ (circleVector n z) r + z * inner ℂ (circleVector n z) t := by
      have h2 : inner ℂ (circleVector n z) t = (z : ℂ) ^ n * v (Fin.last _) := by
        simp [ht, EuclideanSpace.inner_single_right, circleVector, mul_comm]
      rw [inner_circleVector_left, inner_circleVector_left, h2, Fin.sum_univ_castSucc]
      simp [hr, pow_succ']
      ring
    have h3 := norm_add_le (inner ℂ (circleVector n z) r) (z * inner ℂ (circleVector n z) t)
    rw [← h1, norm_mul, Circle.norm_coe, one_mul] at h3
    nlinarith [sq_nonneg (‖inner ℂ (circleVector n z) r‖ - ‖inner ℂ (circleVector n z) t‖),
      norm_nonneg (inner ℂ (circleVector (n + 1) z) v)]
  refine (Finset.sum_le_sum fun z _ ↦ hpt z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv]
  linarith [h r, h t]

/-- The discretization (3.1): the sum over the points is bounded by the double integral. The Bessel
inequality takes the place of the separation. -/
theorem sum_integral_le_integral_offDiagonal {n : ℕ} {Λ : Finset Circle} {B : ℝ}
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2) :
    ∑ z ∈ Λ, ∫ x, ‖(z : ℂ) - x‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n z)‖ ^ 2 / (n + 1) ∂circleMeasure ≤
      2 * B * ∫ x, ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure ∂circleMeasure := by
  have := isProbabilityMeasure_circleMeasure
  have hn : (0 : ℝ) < n + 1 := by positivity
  -- for each `x` the function `(y - x) K(y, x)` is a polynomial of degree `n + 1`
  have hv : ∀ x : Circle, ∃ v : EuclideanSpace ℂ (Fin (n + 2)), ∀ y : Circle,
      inner ℂ (circleVector (n + 1) y) v =
        (y - x) * inner ℂ (circleVector n y) (circleVector n x) := by
    intro x
    obtain ⟨v, hv⟩ := exists_vector_eval (n + 1)
      (p := (X - C (x : ℂ)) * ∑ k ∈ Finset.range (n + 1), C (conj (x : ℂ) ^ k) * X ^ k) (by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_sub_C, add_comm]
        exact Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ fun k hk ↦
          (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range_succ_iff.1 hk)) 1)
    refine ⟨v, fun y ↦ (hv y).trans ?_⟩
    rw [inner_circleVector, eval_mul, eval_finsetSum]
    simp [mul_pow, mul_comm]
  have hc : Continuous fun p : Circle × Circle ↦ ‖(p.1 : ℂ) - p.2‖ ^ 2 *
      ‖inner ℂ (circleVector n p.1) (circleVector n p.2)‖ ^ 2 := by
    have := continuous_circleVector n
    fun_prop
  have hpt : ∀ x : Circle, ∑ z ∈ Λ, ‖(z : ℂ) - x‖ ^ 2 *
      ‖inner ℂ (circleVector n x) (circleVector n z)‖ ^ 2 / (n + 1) ≤
        2 * B * ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
          ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure := by
    intro x
    obtain ⟨v, hv⟩ := hv x
    have h1 := sum_norm_inner_succ_le h v
    rw [← (isCoherent_circleVector (n + 1)).integral_norm_sq v] at h1
    simp only [hv, norm_mul, mul_pow] at h1
    rw [← Finset.sum_div, div_le_iff₀ hn]
    have hs : ∀ y, ‖inner ℂ (circleVector n x) (circleVector n y)‖ =
        ‖inner ℂ (circleVector n y) (circleVector n x)‖ := fun y ↦ norm_inner_symm _ _
    simp only [norm_sub_rev (x : ℂ), hs]
    linarith
  have hint : ∀ z : Circle, Integrable (fun x : Circle ↦
      ‖(z : ℂ) - x‖ ^ 2 * ‖inner ℂ (circleVector n x) (circleVector n z)‖ ^ 2 / (n + 1))
      circleMeasure := fun z ↦ by
    have := continuous_circleVector n
    exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun z _ ↦ hint z, ← integral_const_mul]
  have hc' : Continuous fun x : Circle ↦ ∫ y, ‖(x : ℂ) - y‖ ^ 2 *
      ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2 ∂circleMeasure := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := circleMeasure) (f := fun x y : Circle ↦ ‖(x : ℂ) - y‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n y)‖ ^ 2) hc isCompact_univ
  exact integral_mono (integrable_finsetSum _ fun z _ ↦ hint z)
    ((hc'.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) hpt

/-- The estimate (3.1) with the value of the double integral, that is, with Proposition 3.4. -/
theorem sum_integral_offDiagonal_le {n : ℕ} {Λ : Finset Circle} {B : ℝ}
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2) :
    ∑ z ∈ Λ, ∫ x, ‖(z : ℂ) - x‖ ^ 2 *
        ‖inner ℂ (circleVector n x) (circleVector n z)‖ ^ 2 / (n + 1) ∂circleMeasure ≤ 4 * B :=
  (sum_integral_le_integral_offDiagonal h).trans_eq (by rw [integral_offDiagonal_circle]; ring)

/-- A Bessel family of kernels has at most `B (n + 1)` points (the trace). -/
private theorem card_le_of_bessel {n : ℕ} {Λ : Finset Circle} {B : ℝ}
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2) :
    (Λ.card : ℝ) ≤ B * (n + 1) := by
  refine (le_of_eq ?_).trans ((h (EuclideanSpace.single 0 1)).trans_eq (by simp))
  simp [EuclideanSpace.inner_single_right, circleVector]

/-- The cost of the plans built with vectors `g` of norm at most `A^{-1/2}`. -/
private theorem sum_cost_le {n : ℕ} {Λ : Finset Circle} {A B : ℝ}
    {g : Λ → EuclideanSpace ℂ (Fin (n + 1))} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹)
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2) :
    ∑ i : Λ, ∫ y, dist (i : Circle) y * ‖inner ℂ (g i) (circleVector n y) *
        inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)‖ ∂circleMeasure ≤
      √(Λ.card / A) * √(4 * B) := by
  have hdiam : ∀ x y : Circle, dist x y ≤ 2 := fun x y ↦ by
    change dist (x : ℂ) y ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_eq (by simp [one_add_one_eq_two])
  refine ((isCoherent_circleVector n).sum_integral_cost_le (x := fun i : Λ ↦ (i : Circle)) hg
    (d := dist) (fun x ↦ (continuous_const.dist continuous_id).measurable)
    (fun _ _ ↦ dist_nonneg) hdiam).trans ?_
  rw [Fintype.card_coe]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [Finset.sum_coe_sort Λ fun z ↦ ∫ y, dist z y ^ 2 *
    ‖inner ℂ (circleVector n y) (circleVector n z)‖ ^ 2 / (n + 1) ∂circleMeasure]
  have hd : ∀ x y : Circle, dist x y = ‖(x : ℂ) - y‖ := fun x y ↦ dist_eq_norm (x : ℂ) y
  simp only [hd]
  exact sum_integral_offDiagonal_le h

/-- The integrals of the terms of the plans. -/
private theorem integrable_plan (n : ℕ) (g v : EuclideanSpace ℂ (Fin (n + 1))) (c : ℂ) :
    Integrable (fun y ↦ c * (inner ℂ g (circleVector n y) * inner ℂ (circleVector n y) v))
      circleMeasure := by
  have := isProbabilityMeasure_circleMeasure
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  exact continuous_const.mul ((continuous_const.inner (continuous_circleVector n)).mul
    ((continuous_circleVector n).inner continuous_const))

private theorem integral_plan (n : ℕ) (g v : EuclideanSpace ℂ (Fin (n + 1))) (c : ℂ) :
    ∫ y, c * (inner ℂ g (circleVector n y) * inner ℂ (circleVector n y) v) ∂circleMeasure =
      c * inner ℂ g v := by
  rw [integral_const_mul, (isCoherent_circleVector n).integral_eq]

/-- The cost of a plan `w` which is `c` times the product of the two functions. -/
private theorem sum_cost_plan_le {n : ℕ} {Λ : Finset Circle} {A B : ℝ}
    {g : Λ → EuclideanSpace ℂ (Fin (n + 1))} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹)
    (h : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2)
    {w : Circle → Circle → ℂ} {c : ℂ}
    (hw : ∀ i : Λ, w i = fun y ↦ c * (inner ℂ (g i) (circleVector n y) *
      inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i))) :
    ∑ a ∈ Λ, ∫ y, dist a y * ‖w a y‖ ∂circleMeasure ≤ ‖c‖ * (√(Λ.card / A) * √(4 * B)) := by
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sum_cost_le hg h) (norm_nonneg c))
  rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [hw]
  rw [norm_mul, mul_left_comm]

/-- The Bessel and frame inequalities of the kernels of a sampling family. -/
private theorem bounds_of_sampling {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset Circle}
    (h : IsCircleSamplingAt C n Λ) :
    (∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ 2 * Real.pi * C * (n + 1) * ‖u‖ ^ 2) ∧
    ∀ u : EuclideanSpace ℂ (Fin (n + 1)), Real.pi / C * ‖u‖ ^ 2 ≤
      ∑ i : Λ, ‖inner ℂ (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i) u‖ ^ 2 := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [isCircleSamplingAt_iff] at h
  set A : ℝ := Real.pi / C with hAdef
  set B : ℝ := 2 * Real.pi * C with hBdef
  have hbes : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2 := by
    intro u
    have h1 := (h u).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0, inv_mul_le_iff₀ hC] at h1
    refine h1.trans ?_
    have : 0 ≤ B * ‖u‖ ^ 2 := by rw [hBdef]; positivity
    rw [hBdef] at this ⊢
    nlinarith
  have hfr : ∀ u : EuclideanSpace ℂ (Fin (n + 1)), A * ‖u‖ ^ 2 ≤
      ∑ i : Λ, ‖inner ℂ (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i) u‖ ^ 2 := by
    intro u
    simp only [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, norm_sq_inv_sqrt]
    rw [← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun z ↦ ‖inner ℂ (circleVector n z) u‖ ^ 2, le_inv_mul_iff₀ hN]
    have h3 := (h u).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0] at h3
    refine le_of_mul_le_mul_left (le_trans ?_ h3) hC
    have h1 : C * ((n + 1) * (A * ‖u‖ ^ 2)) = (n + 1) * Real.pi * ‖u‖ ^ 2 := by
      rw [hAdef]
      field_simp
    have h2 : (n + 1 : ℝ) * Real.pi ≤ 2 * Real.pi * n := by
      nlinarith [mul_le_mul_of_nonneg_left hn1 Real.pi_pos.le]
    rw [h1]
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)
  exact ⟨hbes, hfr⟩

/-- The Riesz and Bessel inequalities of the kernels of an interpolating family. -/
private theorem bounds_of_interpolating {C : ℝ} (hC : 0 < C) {n : ℕ} {Λ : Finset Circle}
    (h : IsCircleInterpolatingAt C n Λ) :
    (∀ a : Λ → ℂ, (2 * Real.pi * C)⁻¹ * ∑ i, ‖a i‖ ^ 2 ≤
      ‖∑ i : Λ, a i • (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)‖ ^ 2) ∧
    ∀ u : EuclideanSpace ℂ (Fin (n + 1)), ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤
      C / (2 * Real.pi) * (n + 1) * ‖u‖ ^ 2 := by
  classical
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [isCircleInterpolatingAt_iff] at h
  set A : ℝ := (2 * Real.pi * C)⁻¹ with hAdef
  set B : ℝ := C / (2 * Real.pi) with hBdef
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hriesz : ∀ a : Λ → ℂ,
      A * ∑ i, ‖a i‖ ^ 2 ≤
          ‖∑ i : Λ, a i • (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)‖ ^ 2 ∧
        ‖∑ i : Λ, a i • (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)‖ ^ 2 ≤
          B * ∑ i, ‖a i‖ ^ 2 := by
    intro a
    set a' : Circle → ℂ := fun z ↦ if h : z ∈ Λ then a ⟨z, h⟩ else 0 with ha'
    have haa : ∀ i : Λ, a' i = a i := fun i ↦ by simp [ha']
    have h1 : ∑ i, ‖a i‖ ^ 2 = ∑ w ∈ Λ, ‖a' w‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ fun w ↦ ‖a' w‖ ^ 2]
      simp only [haa]
    have h2 : ‖∑ i : Λ, a i • (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)‖ ^ 2 =
        (n + 1 : ℝ)⁻¹ * ‖∑ w ∈ Λ, a' w • circleVector n w‖ ^ 2 := by
      have : ∑ i : Λ, a i • (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i) =
          ((√(n + 1) : ℝ) : ℂ)⁻¹ • ∑ w ∈ Λ, a' w • circleVector n w := by
        rw [← Finset.sum_coe_sort Λ fun w ↦ a' w • circleVector n w, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [haa, smul_comm]
      rw [this, norm_smul, mul_pow, norm_sq_inv_sqrt]
    have h3 := h a'
    have h4 : 2 * Real.pi / (n + 1) * ‖∑ w ∈ Λ, a' w • circleVector n w‖ ^ 2 =
        2 * Real.pi * ((n + 1 : ℝ)⁻¹ * ‖∑ w ∈ Λ, a' w • circleVector n w‖ ^ 2) := by ring
    rw [h4, ← h1, ← h2] at h3
    constructor
    · rw [hAdef, mul_inv, mul_assoc, inv_mul_le_iff₀ (by positivity)]
      exact h3.1
    · rw [hBdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact h3.2
  have hbes : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      ∑ z ∈ Λ, ‖inner ℂ (circleVector n z) u‖ ^ 2 ≤ B * (n + 1) * ‖u‖ ^ 2 := by
    intro u
    have h1 := (sum_norm_inner_sq_le_iff (x := fun i : Λ ↦
      ((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i) hB).2 (fun a ↦ (hriesz a).2) u
    simp only [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, norm_sq_inv_sqrt] at h1
    rw [← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun z ↦ ‖inner ℂ (circleVector n z) u‖ ^ 2,
      inv_mul_le_iff₀ hN] at h1
    exact h1.trans_eq (by ring)
  exact ⟨fun a ↦ (hriesz a).1, hbes⟩

/-- The transport estimate for sampling (p. 383–385). -/
theorem exists_circle_transport_of_sampling {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Finset Circle, IsCircleSamplingAt C n Λ →
      ∃ c : Circle → ℝ, (∀ z ∈ Λ, 0 ≤ c z ∧ c z ≤ 1) ∧
        IsProbabilityMeasure (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) ∧
          wasserstein dist (∑ z ∈ Λ, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z)
            circleMeasure ≤ ENNReal.ofReal (C' / √n) := by
  classical
  have := isProbabilityMeasure_circleMeasure
  set A : ℝ := Real.pi / C
  set B : ℝ := 2 * Real.pi * C
  have hA : 0 < A := by positivity
  refine ⟨√(B / A) * √(4 * B), by positivity, fun n hn Λ hΛ ↦ ?_⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨hbes, hfr⟩ := bounds_of_sampling hC hn hΛ
  obtain ⟨g, c, hg, hgc, hc, hsum⟩ := (isCoherent_circleVector n).exists_plan_of_frame
    (x := fun i : Λ ↦ (i : Circle)) hA hfr
  set c' : Circle → ℝ := fun z ↦ if h : z ∈ Λ then c ⟨z, h⟩ else 0 with hc'
  have hcc : ∀ i : Λ, c' i = c i := fun i ↦ by simp [hc']
  have hc'0 : ∀ z ∈ Λ, 0 ≤ c' z ∧ c' z ≤ 1 := fun z hz ↦ by
    rw [hcc ⟨z, hz⟩]
    exact hc _
  set w : Circle → Circle → ℂ := fun a y ↦ if h : a ∈ Λ then (n + 1 : ℂ)⁻¹ *
      (inner ℂ (g ⟨a, h⟩) (circleVector n y) *
        inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n a)) else 0 with hw
  have hwi : ∀ i : Λ, w i = fun y ↦ (n + 1 : ℂ)⁻¹ * (inner ℂ (g i) (circleVector n y) *
      inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)) := fun i ↦ by
    funext y
    simp [hw]
  have hint : ∀ a ∈ Λ, Integrable (w a) circleMeasure := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩]
    exact integrable_plan _ _ _ _
  have hwint : ∀ a ∈ Λ, ∫ y, w a y ∂circleMeasure = ((c' a / (n + 1) : ℝ) : ℂ) := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩, integral_plan, hgc, hcc ⟨a, ha⟩]
    push_cast
    ring
  have hwsum : ∀ y, ∑ a ∈ Λ, w a y = 1 := fun y ↦ by
    have hN' : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [← Finset.sum_coe_sort]
    simp only [hwi]
    rw [← Finset.mul_sum, hsum y]
    push_cast
    exact inv_mul_cancel₀ hN'
  have htot : ∑ a ∈ Λ, c' a / (n + 1) = 1 := by
    have h : ∫ y, ∑ a ∈ Λ, w a y ∂circleMeasure = 1 := by simp [hwsum]
    rw [integral_finsetSum _ hint, Finset.sum_congr rfl hwint] at h
    exact_mod_cast h
  have h0 : ∀ a ∈ Λ, 0 ≤ c' a / (n + 1) := fun a ha ↦ div_nonneg (hc'0 a ha).1 hN.le
  have hprob : IsProbabilityMeasure
      (∑ z ∈ Λ, ENNReal.ofReal (c' z / (n + 1)) • Measure.dirac z) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg h0, htot, ENNReal.ofReal_one]
  refine ⟨c', hc'0, hprob, (wasserstein_le_of_plan (V := circleMeasure) (F := Λ) (w := w)
    hint (fun f hf ↦ ?_) (fun f _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [integral_finsetSum_measure fun z _ ↦ (hf.integrable_of_hasCompactSupport
        (.of_compactSpace f)).smul_measure ENNReal.ofReal_ne_top, Complex.re_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hwint a ha, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 a ha),
      smul_eq_mul, Complex.re_mul_ofReal, Complex.ofReal_re, mul_comm]
  · simp only [hwsum, mul_one]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  refine (sum_cost_plan_le hg hbes hwi).trans ?_
  have hc1 : ‖(n + 1 : ℂ)⁻¹‖ = (n + 1 : ℝ)⁻¹ := by
    rw [norm_inv]
    exact_mod_cast congrArg (·⁻¹) (Complex.norm_natCast (n + 1))
  rw [hc1]
  have hcard : √(Λ.card / A) ≤ √(B / A) * √(n + 1) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (card_le_of_bessel hbes) hA.le)
  have hsn : √(n : ℝ) ≤ √(n + 1) := Real.sqrt_le_sqrt (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
    (by positivity)).trans ?_
  have hs : (n + 1 : ℝ)⁻¹ * √(n + 1) = (√(n + 1))⁻¹ := by
    rw [inv_mul_eq_div, Real.sqrt_div_self]
  rw [mul_right_comm, mul_left_comm, hs, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsn

/-- The transport estimate for interpolation (p. 385). -/
theorem exists_circle_transport_of_interpolating {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n : ℕ) (Λ : Finset Circle), Λ.Nonempty →
      IsCircleInterpolatingAt C n Λ → ∃ β : Measure Circle, IsProbabilityMeasure β ∧
        (Λ.card : ℝ≥0∞) • β ≤ ((n + 1 : ℕ) : ℝ≥0∞) • circleMeasure ∧
          wasserstein dist (pointMeasure Λ.card Λ) β ≤ ENNReal.ofReal (C' / √Λ.card) := by
  classical
  have := isProbabilityMeasure_circleMeasure
  set A : ℝ := (2 * Real.pi * C)⁻¹
  set B : ℝ := C / (2 * Real.pi)
  have hA : 0 < A := by positivity
  refine ⟨√(4 * B / A), by positivity, fun n Λ hne hΛ ↦ ?_⟩
  have : (0 : ℝ) < n + 1 := by positivity
  have hm : (0 : ℝ) < Λ.card := by exact_mod_cast hne.card_pos
  obtain ⟨hriesz, hbes⟩ := bounds_of_interpolating hC hΛ
  obtain ⟨g, q, hg, hgk, hq, hsum⟩ := (isCoherent_circleVector n).exists_plan_of_riesz
    (x := fun i : Λ ↦ (i : Circle)) hA hriesz
  set w : Circle → Circle → ℂ := fun a y ↦ if h : a ∈ Λ then (Λ.card : ℂ)⁻¹ *
      (inner ℂ (g ⟨a, h⟩) (circleVector n y) *
        inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n a)) else 0 with hw
  have hwi : ∀ i : Λ, w i = fun y ↦ (Λ.card : ℂ)⁻¹ * (inner ℂ (g i) (circleVector n y) *
      inner ℂ (circleVector n y) (((√(n + 1) : ℝ) : ℂ)⁻¹ • circleVector n i)) := fun i ↦ by
    funext y
    simp [hw]
  have hint : ∀ a ∈ Λ, Integrable (w a) circleMeasure := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩]
    exact integrable_plan _ _ _ _
  have hwint : ∀ a ∈ Λ, ∫ y, w a y ∂circleMeasure = (((Λ.card : ℝ)⁻¹ : ℝ) : ℂ) := fun a ha ↦ by
    rw [hwi ⟨a, ha⟩, integral_plan, hgk]
    push_cast
    ring
  have hwsum : ∀ y, ∑ a ∈ Λ, w a y = ((q y / Λ.card : ℝ) : ℂ) := fun y ↦ by
    rw [← Finset.sum_coe_sort]
    simp only [hwi]
    rw [← Finset.mul_sum, hsum y]
    push_cast
    ring
  have hqc : Continuous fun y ↦ q y / Λ.card := by
    have : (fun y ↦ q y / Λ.card) = fun y ↦ (∑ a ∈ Λ, w a y).re :=
      funext fun y ↦ by rw [hwsum, Complex.ofReal_re]
    rw [this]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a ha ↦ ?_)
    rw [hwi ⟨a, ha⟩]
    exact continuous_const.mul ((continuous_const.inner (continuous_circleVector n)).mul
      ((continuous_circleVector n).inner continuous_const))
  have hq0 : ∀ y, 0 ≤ q y / Λ.card := fun y ↦ div_nonneg (hq y).1 hm.le
  have htot : ∫ y, q y / Λ.card ∂circleMeasure = 1 := by
    have h : ∫ y, ∑ a ∈ Λ, w a y ∂circleMeasure = 1 := by
      rw [integral_finsetSum _ hint, Finset.sum_congr rfl hwint, Finset.sum_const, nsmul_eq_mul]
      exact_mod_cast mul_inv_cancel₀ hm.ne'
    simp only [hwsum] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  set β := circleMeasure.withDensity fun y ↦ ENNReal.ofReal (q y / Λ.card) with hβ
  have hβp : IsProbabilityMeasure β := by
    refine ⟨?_⟩
    rw [hβ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hqc.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hq0),
      htot, ENNReal.ofReal_one]
  have hm' : (Λ.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hpm : IsProbabilityMeasure (pointMeasure Λ.card Λ) := by
    refine ⟨?_⟩
    simp only [pointMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm' (ENNReal.natCast_ne_top _)
  refine ⟨β, hβp, ?_, (wasserstein_le_of_plan (V := circleMeasure) (F := Λ) (w := w)
    hint (fun f hf ↦ ?_) (fun f _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [hβ, ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _), ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun y ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ hm.ne']
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (hq y).2)
  · rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure fun z _ ↦
        hf.integrable_of_hasCompactSupport (.of_compactSpace f), Complex.re_sum, Finset.smul_sum]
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
  refine (sum_cost_plan_le hg hbes hwi).trans_eq ?_
  rw [norm_inv, Complex.norm_natCast]
  have hs : (Λ.card : ℝ)⁻¹ * √Λ.card = (√Λ.card)⁻¹ := by
    rw [inv_mul_eq_div, Real.sqrt_div_self]
  rw [Real.sqrt_div' _ hA.le, Real.sqrt_div' _ hA.le, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc (Λ.card : ℝ)⁻¹, hs]
  ring

/-- The Kantorovich–Wasserstein distance is symmetric. -/
private theorem wasserstein_dist_le_comm (μ ν : Measure Circle) :
    wasserstein dist μ ν ≤ wasserstein dist ν μ := by
  refine le_iInf fun ρ ↦ le_iInf₂ fun h1 h2 ↦ ?_
  have hd : Measurable fun p : Circle × Circle ↦ ENNReal.ofReal (dist p.1 p.2) :=
    ENNReal.measurable_ofReal.comp continuous_dist.measurable
  refine (iInf_le_of_le (ρ.map Prod.swap) (iInf₂_le_of_le ?_ ?_ (le_of_eq ?_)))
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h1
  · rw [lintegral_map hd measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, dist_comm]

/-- The error term `L * ofReal (C' / √(n + k))` of the transport estimates tends to zero. -/
private theorem tendsto_error (L : ℝ≥0) (C' : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (L : ℝ≥0∞) * ENNReal.ofReal (C' / √((n + k : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ C' / √((n + k : ℕ) : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat k))).const_div_atTop _
  have := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) (ENNReal.tendsto_ofReal h)
    (Or.inr ENNReal.coe_ne_top)
  simpa using this

/-- **Theorem 3.3, sampling.** `liminf (n + 1)⁻¹ ∑ δ_z ≥ ν`. -/
theorem theorem3_3_sampling {Z : ℕ → Finset Circle} (h : IsCircleSampling Z) :
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ (Z n).card) ∧
      LiminfGE (fun n ↦ pointMeasure (n + 1) (Z n)) circleMeasure := by
  classical
  have := isProbabilityMeasure_circleMeasure
  obtain ⟨C, hC, hZ⟩ := h
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · -- a frame spans
    have hs := (isCircleSamplingAt_iff.1 (hZ n hn))
    have htop : Submodule.span ℂ
        (((Z n).image (circleVector n) : Finset _) : Set (EuclideanSpace ℂ (Fin (n + 1)))) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro u hu
      have h0 : ∀ z ∈ Z n, inner ℂ (circleVector n z) u = 0 := fun z hz ↦
        hu _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
      have h1 := (hs u).2
      rw [Finset.sum_eq_zero fun z hz ↦ by rw [h0 z hz, norm_zero, zero_pow two_ne_zero],
        mul_zero] at h1
      have h2 : ‖u‖ ^ 2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right h1 (by positivity)) (sq_nonneg _)
      simpa using h2
    have h1 := finrank_span_finset_le_card (R := ℂ) ((Z n).image (circleVector n))
    rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin] at h1
    exact h1.trans Finset.card_image_le
  obtain ⟨C', _, hT⟩ := exists_circle_transport_of_sampling hC
  refine liminfGE_of_lipschitz fun f ⟨L, hL⟩ _ ↦ ?_
  set I := ∫⁻ x, f x ∂circleMeasure
  have hle : ∀ n : ℕ, 1 ≤ n → I - L * ENNReal.ofReal (C' / √((n + 0 : ℕ) : ℝ)) ≤
      ∫⁻ x, f x ∂pointMeasure (n + 1) (Z n) := by
    intro n hn
    obtain ⟨c, hc, hp, hW⟩ := hT n hn (Z n) (hZ n hn)
    rw [tsub_le_iff_right, Nat.add_zero]
    refine (lintegral_le_add_wasserstein circleMeasure
      (∑ z ∈ Z n, ENNReal.ofReal (c z / (n + 1)) • Measure.dirac z) hL).trans (add_le_add
        (lintegral_mono' ?_ le_rfl)
        (mul_le_mul_right ((wasserstein_dist_le_comm _ _).trans hW) _))
    rw [pointMeasure, Finset.smul_sum]
    refine Finset.sum_le_sum fun z hz ↦ Measure.le_iff.2 fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    refine mul_le_mul_left ?_ _
    refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hc z hz).2
      (by positivity))).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast (n + 1)]
    push_cast
    rfl
  have hlim : Tendsto (fun n : ℕ ↦ I - L * ENNReal.ofReal (C' / √((n + 0 : ℕ) : ℝ)))
      atTop (𝓝 I) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := I)) (tendsto_error L C' 0)
      (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at this
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf ((eventually_ge_atTop 1).mono hle)

/-- **Theorem 3.3, interpolation.** `limsup (n + 1)⁻¹ ∑ δ_z ≤ ν`. -/
theorem theorem3_3_interpolation {Z : ℕ → Finset Circle} (h : IsCircleInterpolating Z) :
    (∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1) ∧
      LimsupLE (fun n ↦ pointMeasure (n + 1) (Z n)) circleMeasure := by
  classical
  have := isProbabilityMeasure_circleMeasure
  obtain ⟨C, hC, hZ⟩ := h
  have hcard : ∀ n : ℕ, 1 ≤ n → (Z n).card ≤ n + 1 := by
    -- independence
    intro n hn
    have hi := isCircleInterpolatingAt_iff.1 (hZ n hn)
    have hli : LinearIndependent ℂ fun w : Z n ↦ circleVector n w := by
      refine Fintype.linearIndependent_iff.2 fun a ha i ↦ ?_
      set a' : Circle → ℂ := fun z ↦ if h : z ∈ Z n then a ⟨z, h⟩ else 0 with ha'
      have haa : ∀ i : Z n, a' i = a i := fun i ↦ by simp [ha']
      have h0 : ∑ w ∈ Z n, a' w • circleVector n w = 0 := by
        rw [← Finset.sum_coe_sort (Z n) fun w ↦ a' w • circleVector n w]
        simpa only [haa] using ha
      have h1 := (hi a').1
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
      have h2 : ∑ w ∈ Z n, ‖a' w‖ ^ 2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right h1 (inv_pos.2 hC)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
      rw [← haa i]
      simpa using h2 i i.property
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at this
  refine ⟨hcard, ?_⟩
  obtain ⟨C', hC', hT⟩ := exists_circle_transport_of_interpolating hC
  refine limsupLE_of_lipschitz fun f ⟨L, hL⟩ _ ↦ ?_
  set I := ∫⁻ x, f x ∂circleMeasure
  have hle : ∀ n : ℕ, 1 ≤ n → ∫⁻ x, f x ∂pointMeasure (n + 1) (Z n) ≤
      I + L * ENNReal.ofReal (C' / √((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    rcases (Z n).eq_empty_or_nonempty with he | hne
    · simp [he, pointMeasure]
    obtain ⟨β, _, hβ, hW⟩ := hT n (Z n) hne (hZ n hn)
    set m := (Z n).card with hm
    set N : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) with hN
    have hN0 : N ≠ 0 := by simp [hN]
    have hNt : N ≠ ∞ := ENNReal.natCast_ne_top _
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hpm : IsProbabilityMeasure (pointMeasure m (Z n)) := by
      refine ⟨?_⟩
      simp only [pointMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul, ← hm]
      exact ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)
    have hscale : ∫⁻ x, f x ∂pointMeasure (n + 1) (Z n) =
        N⁻¹ * m * ∫⁻ x, f x ∂pointMeasure m (Z n) := by
      simp only [pointMeasure, lintegral_smul_measure, smul_eq_mul, ← hN]
      rw [mul_assoc, ← mul_assoc (m : ℝ≥0∞),
        ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _), one_mul]
    have h1 : (m : ℝ≥0∞) * ∫⁻ x, f x ∂β ≤ N * I := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← lintegral_smul_measure, ← lintegral_smul_measure]
      exact lintegral_mono' hβ le_rfl
    have h2 : N⁻¹ * m * ENNReal.ofReal (C' / √m) ≤
        ENNReal.ofReal (C' / √((n + 1 : ℕ) : ℝ)) := by
      have : (0 : ℝ) < m := by exact_mod_cast hne.card_pos
      have hNr : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [hN, ← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_inv_of_pos hNr, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs : (m : ℝ) * (C' / √m) = C' * √m := by
        rw [mul_div_left_comm, Real.div_sqrt]
      have hs' : C' / √((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (C' * √((n + 1 : ℕ) : ℝ)) := by
        rw [mul_left_comm, inv_mul_eq_div, Real.sqrt_div_self, ← div_eq_mul_inv]
      rw [mul_assoc, hs, hs']
      gcongr
      exact_mod_cast hcard n hn
    rw [hscale]
    refine (mul_le_mul_right (lintegral_le_add_wasserstein _ β hL) _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
    · refine (mul_le_mul_right (mul_le_mul_right hW _) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right h2 _
  have hlim : Tendsto (fun n : ℕ ↦ I + L * ENNReal.ofReal (C' / √((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 I) := by
    have := (tendsto_const_nhds (x := I)).add (tendsto_error L C' 1)
    rwa [add_zero] at this
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup ((eventually_ge_atTop 1).mono hle)

end SamplingPolynomials
