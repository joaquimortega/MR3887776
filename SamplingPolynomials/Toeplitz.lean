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

/-- The kernel form of the Toeplitz operator. -/
theorem toeplitz_apply_ae (b : OrthonormalBasis ι ℂ H) {f : X → ℂ} (hf : MemLp f ∞ σ) (g : H) :
    (toeplitz H hf g : Lp ℂ 2 σ) =ᵐ[σ] fun x ↦
      ∫ y, (∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)) * f y *
        (g : Lp ℂ 2 σ) y ∂σ := by
  sorry

/-- **Proposition 3.4.**
`∬ |f(x) - f(y)|² |K(x, y)|² = Tr (2 T_{|f|²} - T_f T_{f̄} - T_{f̄} T_f)`. -/
theorem proposition3_4 (b : OrthonormalBasis ι ℂ H) {f : X → ℂ} (hf : MemLp f ∞ σ)
    (hf' : MemLp (fun x ↦ conj (f x)) ∞ σ) (hf2 : MemLp (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) ∞ σ) :
    ((∫ x, ∫ y, ‖f x - f y‖ ^ 2 *
        ‖∑ i, (b i : Lp ℂ 2 σ) x * conj ((b i : Lp ℂ 2 σ) y)‖ ^ 2 ∂σ ∂σ : ℝ) : ℂ) =
      LinearMap.trace ℂ H ((2 : ℂ) • toeplitz H hf2 - toeplitz H hf ∘ₗ toeplitz H hf' -
        toeplitz H hf' ∘ₗ toeplitz H hf) := by
  sorry

end SamplingPolynomials
