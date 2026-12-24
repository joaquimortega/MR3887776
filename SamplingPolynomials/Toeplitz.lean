/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Defs

/-!
# Toeplitz operators and the decay of the kernel (Proposition 3.4)

The identity between the off-diagonal integral of a reproducing kernel and the trace of Toeplitz
operators. The space is finite dimensional: the traces in the proof of the paper need it. See
`blueprint/I_circle.md`.

## Implementation notes

The traces are computed in the orthonormal basis, with the matrix `∫ h conj(bᵢ) bⱼ` of the
multiplication by the symbol `h`. All double integrals are finite sums of products of simple
integrals, so no Fubini theorem and no σ-finiteness are used.

In infinite dimension the separate traces in the proof of Proposition 3.4 can be infinite (see
`NOTEBOOK.md`).
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}

/-- The Toeplitz operator `T_f g = P (f g)` with bounded symbol `f` on the subspace `H` of
`L²(σ)`, where `P` is the orthogonal projection onto `H`; in terms of the reproducing kernel,
`T_f g (x) = ∫ K(x, y) f(y) g(y) dσ(y)`, p. 384. -/
@[expose] noncomputable def toeplitz (H : Submodule ℂ (Lp ℂ 2 σ)) [H.HasOrthogonalProjection]
    {f : X → ℂ} (hf : MemLp f ∞ σ) : H →ₗ[ℂ] H :=
  H.orthogonalProjectionOnto.toLinearMap ∘ₗ
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL σ ∞ 2 2 (hf.toLp f)).toLinearMap ∘ₗ H.subtype

variable {H : Submodule ℂ (Lp ℂ 2 σ)} [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]

/-- The matrix coefficients of the Toeplitz operator: `⟨v, T_f g⟩ = ∫ conj v f g`. -/
theorem inner_toeplitz {H : Submodule ℂ (Lp ℂ 2 σ)} [H.HasOrthogonalProjection]
    {f : X → ℂ} (hf : MemLp f ∞ σ) (v g : H) :
    inner ℂ v (toeplitz H hf g) =
      ∫ y, f y * (conj ((v : Lp ℂ 2 σ) y) * (g : Lp ℂ 2 σ) y) ∂σ := by
  change inner ℂ v (H.orthogonalProjectionOnto
    ((ContinuousLinearMap.lsmul ℂ ℂ).holderL σ ∞ 2 2 (hf.toLp f) g)) = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hf.toLp f)
    (g : Lp ℂ 2 σ), hf.coeFn_toLp] with y h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1, ContinuousLinearMap.lsmul_apply, h2,
    RCLike.inner_apply, smul_eq_mul]
  ring

/-- A bounded function times two functions of `L²` is integrable. -/
private theorem integrable_symbol {h : X → ℂ} (hh : MemLp h ∞ σ) (u v : Lp ℂ 2 σ) :
    Integrable (fun y ↦ h y * (conj (u y) * v y)) σ := by
  have h1 : MemLp (fun y ↦ h y * v y) 2 σ := hh.mul (Lp.memLp v)
  refine ((Lp.memLp u).star.integrable_mul h1).congr (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def]
  ring

/-- The kernel form of the Toeplitz operator. -/
theorem toeplitz_apply_ae (b : OrthonormalBasis ι ℂ H) {f : X → ℂ} (hf : MemLp f ∞ σ) (g : H) :
    (toeplitz H hf g : Lp ℂ 2 σ) =ᵐ[σ] fun x ↦
      ∫ y, (∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)) * f y *
        (g : Lp ℂ 2 σ) y ∂σ := by
  have h1 : (toeplitz H hf g : Lp ℂ 2 σ) =
      ∑ i, inner ℂ (b i) (toeplitz H hf g) • (b i : Lp ℂ 2 σ) := by
    conv_lhs => rw [← b.sum_repr' (toeplitz H hf g)]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  have h2 : ∀ᵐ x ∂σ, ∀ i, (inner ℂ (b i) (toeplitz H hf g) • (b i : Lp ℂ 2 σ)) x =
      inner ℂ (b i) (toeplitz H hf g) * (b i : Lp ℂ 2 σ) x :=
    ae_all_iff.2 fun i ↦ Lp.coeFn_smul _ _
  rw [h1]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i ↦ inner ℂ (b i) (toeplitz H hf g) • (b i : Lp ℂ 2 σ)), h2] with x hx hx'
  rw [hx, Finset.sum_apply]
  have h3 : ∀ y, (∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)) * f y *
      (g : Lp ℂ 2 σ) y = ∑ i, (b i : Lp ℂ 2 σ) x *
        (f y * (conj ((b i : Lp ℂ 2 σ) y) * (g : Lp ℂ 2 σ) y)) := fun y ↦ by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [h3]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_symbol hf _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx', inner_toeplitz, integral_const_mul, mul_comm]

/-- Integrability and linearity of the integral for the four terms of `|f(x) - f(y)|²`. -/
private theorem integrable_integral_four {p q r s : X → ℂ} (hp : Integrable p σ)
    (hq : Integrable q σ) (hr : Integrable r σ) (hs : Integrable s σ) :
    Integrable (fun y ↦ p y + q y - r y - s y) σ ∧
      ∫ y, (p y + q y - r y - s y) ∂σ =
        ∫ y, p y ∂σ + ∫ y, q y ∂σ - ∫ y, r y ∂σ - ∫ y, s y ∂σ := by
  have h1 : Integrable (fun y ↦ p y + q y) σ := hp.add hq
  have h2 : Integrable (fun y ↦ p y + q y - r y) σ := h1.sub hr
  exact ⟨h2.sub hs, by rw [integral_sub h2 hs, integral_sub h1 hr, integral_add hp hq]⟩

/-- The trace of `2 A - B - C`. -/
private theorem trace_two_smul_sub_sub {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B C : M →ₗ[ℂ] M) : LinearMap.trace ℂ M ((2 : ℂ) • A - B - C) =
      2 * LinearMap.trace ℂ M A - LinearMap.trace ℂ M B - LinearMap.trace ℂ M C := by
  rw [map_sub, map_sub, map_smul, smul_eq_mul]

/-- The matrix `∫ h conj(bᵢ) bⱼ` of the multiplication by `h`. -/
private noncomputable def symbolMatrix (b : OrthonormalBasis ι ℂ H) (h : X → ℂ) (i j : ι) : ℂ :=
  ∫ y, h y * (conj ((b i : Lp ℂ 2 σ) y) * (b j : Lp ℂ 2 σ) y) ∂σ

omit [FiniteDimensional ℂ H] in
/-- The matrix of the symbol `1` is the identity. -/
private theorem symbolMatrix_one [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    symbolMatrix b (fun _ ↦ 1) i j = if i = j then 1 else 0 := by
  rw [← b.inner_eq_ite, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [one_mul, RCLike.inner_apply, mul_comm]

omit [FiniteDimensional ℂ H] in
/-- The matrix of the conjugate symbol is the adjoint matrix. -/
private theorem symbolMatrix_conj (b : OrthonormalBasis ι ℂ H) (h : X → ℂ) (i j : ι) :
    symbolMatrix b (fun x ↦ conj (h x)) i j = conj (symbolMatrix b h j i) := by
  rw [symbolMatrix, symbolMatrix, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- The trace of `T_h`. -/
private theorem trace_toeplitz (b : OrthonormalBasis ι ℂ H) {h : X → ℂ} (hh : MemLp h ∞ σ) :
    LinearMap.trace ℂ H (toeplitz H hh) = ∑ i, symbolMatrix b h i i := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ inner_toeplitz hh _ _

/-- The trace of `T_g T_h`. -/
private theorem trace_toeplitz_comp (b : OrthonormalBasis ι ℂ H) {g h : X → ℂ}
    (hg : MemLp g ∞ σ) (hh : MemLp h ∞ σ) :
    LinearMap.trace ℂ H (toeplitz H hg ∘ₗ toeplitz H hh) =
      ∑ i, ∑ j, symbolMatrix b h j i * symbolMatrix b g i j := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr' (toeplitz H hh (b i))]
  simp only [map_sum, map_smul, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (inner_smul_right (𝕜 := ℂ) (E := H) _ _ _).trans ?_
  rw [inner_toeplitz, inner_toeplitz]
  rfl

omit [FiniteDimensional ℂ H] in
/-- The inner integral of `|f(x) - f(y)|² |K(x, y)|²`, expanded in the basis. -/
private theorem integral_sub_sq_mul_sq (b : OrthonormalBasis ι ℂ H) {f : X → ℂ}
    (hf : MemLp f ∞ σ) (hf' : MemLp (fun x ↦ conj (f x)) ∞ σ)
    (hf2 : MemLp (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) ∞ σ) (x : X) :
    ((∫ y, ‖f x - f y‖ ^ 2 *
        ‖∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)‖ ^ 2 ∂σ : ℝ) : ℂ) =
      ∑ i, ∑ j,
        (((‖f x‖ ^ 2 : ℝ) : ℂ) * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun _ ↦ 1) i j +
          1 * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) i j -
          f x * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun x ↦ conj (f x)) i j -
          conj (f x) * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b f i j) := by
  set e : ι → X → ℂ := fun i ↦ ((b i : Lp ℂ 2 σ) : X → ℂ)
  have h1 : MemLp (fun _ : X ↦ (1 : ℂ)) ∞ σ := memLp_top_const 1
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp : ∀ y, ((‖f x - f y‖ ^ 2 * ‖∑ i, e i x * conj (e i y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j,
        (((‖f x‖ ^ 2 : ℝ) : ℂ) * (conj (e j x) * e i x) * (1 * (conj (e i y) * e j y)) +
          1 * (conj (e j x) * e i x) *
            (((‖f y‖ ^ 2 : ℝ) : ℂ) * (conj (e i y) * e j y)) -
          f x * (conj (e j x) * e i x) * (conj (f y) * (conj (e i y) * e j y)) -
          conj (f x) * (conj (e j x) * e i x) * (f y * (conj (e i y) * e j y))) := fun y ↦ by
    rw [Complex.ofReal_mul, hsq, hsq (∑ i, _), map_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hsq, map_sub, map_mul, Complex.conj_conj]
    ring
  have hi : ∀ {h : X → ℂ}, MemLp h ∞ σ → ∀ (c : ℂ) i j,
      Integrable (fun y ↦ c * (h y * (conj (e i y) * e j y))) σ :=
    fun hh c i j ↦ (integrable_symbol hh _ _).const_mul c
  rw [← integral_complex_ofReal]
  simp only [e] at hexp hi
  simp only [hexp]
  have key := fun i j ↦ integrable_integral_four
    (hi h1 (((‖f x‖ ^ 2 : ℝ) : ℂ) * (conj (e j x) * e i x)) i j)
    (hi hf2 (1 * (conj (e j x) * e i x)) i j)
    (hi hf' (f x * (conj (e j x) * e i x)) i j)
    (hi hf (conj (f x) * (conj (e j x) * e i x)) i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (key i j).1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (key i j).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(key i j).2]
  simp only [symbolMatrix, integral_const_mul, e]

/-- **Proposition 3.4.**
`∬ |f(x) - f(y)|² |K(x, y)|² = Tr (2 T_{|f|²} - T_f T_{f̄} - T_{f̄} T_f)`. -/
theorem proposition3_4 (b : OrthonormalBasis ι ℂ H) {f : X → ℂ} (hf : MemLp f ∞ σ)
    (hf' : MemLp (fun x ↦ conj (f x)) ∞ σ) (hf2 : MemLp (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) ∞ σ) :
    ((∫ x, ∫ y, ‖f x - f y‖ ^ 2 *
        ‖∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)‖ ^ 2 ∂σ ∂σ : ℝ) : ℂ) =
      LinearMap.trace ℂ H ((2 : ℂ) • toeplitz H hf2 - toeplitz H hf ∘ₗ toeplitz H hf' -
        toeplitz H hf' ∘ₗ toeplitz H hf) := by
  classical
  have h1 : MemLp (fun _ : X ↦ (1 : ℂ)) ∞ σ := memLp_top_const 1
  have hi : ∀ {h : X → ℂ}, MemLp h ∞ σ → ∀ (c : ℂ) i j,
      Integrable (fun x ↦ h x * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) * c) σ :=
    fun hh c i j ↦ (integrable_symbol hh _ _).mul_const c
  have key := fun i j ↦ integrable_integral_four
    (hi hf2 (symbolMatrix b (fun _ ↦ 1) i j) i j)
    (hi h1 (symbolMatrix b (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) i j) i j)
    (hi hf (symbolMatrix b (fun x ↦ conj (f x)) i j) i j)
    (hi hf' (symbolMatrix b f i j) i j)
  have hint := fun i j ↦ (key i j).1
  have hval : ∀ i j, ∫ x,
      (((‖f x‖ ^ 2 : ℝ) : ℂ) * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun _ ↦ 1) i j +
          1 * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) i j -
          f x * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b (fun x ↦ conj (f x)) i j -
          conj (f x) * (conj ((b j : Lp ℂ 2 σ) x) * (b i : Lp ℂ 2 σ) x) *
            symbolMatrix b f i j) ∂σ =
      (if i = j then 2 * symbolMatrix b (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) i i else 0) -
        symbolMatrix b f j i * conj (symbolMatrix b f j i) -
        symbolMatrix b f i j * conj (symbolMatrix b f i j) := fun i j ↦ by
    rw [(key i j).2]
    simp only [integral_mul_const]
    simp only [← symbolMatrix.eq_def, symbolMatrix_conj, symbolMatrix_one]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      ring
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  rw [← integral_complex_ofReal]
  simp only [integral_sub_sq_mul_sq b hf hf' hf2]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have htr := trace_two_smul_sub_sub (toeplitz H hf2) (toeplitz H hf ∘ₗ toeplitz H hf')
    (toeplitz H hf' ∘ₗ toeplitz H hf)
  refine Eq.trans ?_ htr.symm
  rw [trace_toeplitz b, trace_toeplitz_comp b, trace_toeplitz_comp b]
  rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).trans
    (Finset.sum_congr rfl fun j _ ↦ hval i j)]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    symbolMatrix_conj, Finset.mul_sum]
  simp only [mul_comm (conj _)]
  rw [Finset.sum_comm (f := fun i j ↦ symbolMatrix b f j i * conj (symbolMatrix b f j i))]

end SamplingPolynomials
