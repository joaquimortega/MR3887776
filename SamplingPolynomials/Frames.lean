/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SamplingPolynomials.Defs

/-!
# Frames, Riesz sequences and transport plans

Lemma 2.3 on the dual frame, the dual basis of a finite Riesz sequence, and the algebra of the
transport plans of Section 2 for an abstract system of vectors `Φ x` with
`∫ ⟨u, Φ x⟩ ⟨Φ x, v⟩ dV(x) = ⟨u, v⟩`. The complex setting (`Sections.lean`) and the circle
(`Circle.lean`) are examples. See `blueprint/B_frames.md`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

section Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-- The family `x` is a frame of `H` with bounds `A` and `B`. -/
structure IsFrame (x : ι → H) (A B : ℝ) : Prop where
  pos : 0 < A
  summable : ∀ v, Summable fun i ↦ ‖inner ℂ (x i) v‖ ^ 2
  le_tsum : ∀ v, A * ‖v‖ ^ 2 ≤ ∑' i, ‖inner ℂ (x i) v‖ ^ 2
  tsum_le : ∀ v, ∑' i, ‖inner ℂ (x i) v‖ ^ 2 ≤ B * ‖v‖ ^ 2

/-- `T` is the frame operator of `x`: `T v = ∑ ⟨v, xᵢ⟩ xᵢ`. -/
@[expose] def IsFrameOperator (x : ι → H) (T : H →L[ℂ] H) : Prop :=
  ∀ v, HasSum (fun i ↦ inner ℂ (x i) v • x i) (T v)

/-- The frame operator of a frame of a Hilbert space exists and is bijective. -/
theorem IsFrame.exists_isFrameOperator [CompleteSpace H] {x : ι → H} {A B : ℝ}
    (hx : IsFrame x A B) : ∃ T : H →L[ℂ] H, IsFrameOperator x T ∧ Function.Bijective T := by
  sorry

/-- **Lemma 2.3.** If `T` is the frame operator of `x` and `y` is the dual frame, `T yᵢ = xᵢ`, then
`⟨xᵢ, yᵢ⟩ ∈ [0, 1]`. (The frame inequalities are used only for the existence of `T` and `y`:
`IsFrame.exists_isFrameOperator`.) -/
theorem lemma2_3 {x y : ι → H} {T : H →L[ℂ] H} (hT : IsFrameOperator x T)
    (hy : ∀ i, T (y i) = x i) (i : ι) :
    ∃ r : ℝ, inner ℂ (x i) (y i) = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  sorry

/-- The vectors of the dual frame satisfy `‖yᵢ‖² ≤ 1 / A`. -/
theorem IsFrame.norm_sq_dual_le {x y : ι → H} {A B : ℝ} (hx : IsFrame x A B)
    {T : H →L[ℂ] H} (hT : IsFrameOperator x T) (hy : ∀ i, T (y i) = x i) (i : ι) :
    ‖y i‖ ^ 2 ≤ A⁻¹ := by
  sorry

/-- The reconstruction formula `⟨u, v⟩ = ∑ ⟨u, xᵢ⟩ ⟨yᵢ, v⟩`. -/
theorem IsFrame.hasSum_inner_mul_inner [CompleteSpace H] {x y : ι → H} {A B : ℝ}
    (hx : IsFrame x A B) {T : H →L[ℂ] H} (hT : IsFrameOperator x T) (hy : ∀ i, T (y i) = x i)
    (u v : H) : HasSum (fun i ↦ inner ℂ u (x i) * inner ℂ (y i) v) (inner ℂ u v) := by
  sorry

/-- The dual basis of a finite Riesz sequence, in its linear span. -/
theorem exists_dual_basis [Fintype ι] [DecidableEq ι] {x : ι → H} {A : ℝ} (hA : 0 < A)
    (h : ∀ a : ι → ℂ, A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i • x i‖ ^ 2) :
    ∃ y : ι → H, (∀ i, y i ∈ Submodule.span ℂ (range x)) ∧
      (∀ i j, inner ℂ (y i) (x j) = if i = j then 1 else 0) ∧
        ∀ a : ι → ℂ, ‖∑ i, a i • y i‖ ^ 2 ≤ A⁻¹ * ∑ i, ‖a i‖ ^ 2 := by
  sorry

/-- The upper inequality of a Riesz sequence is Bessel's inequality. -/
theorem sum_norm_inner_sq_le_iff [Fintype ι] {x : ι → H} {B : ℝ} (hB : 0 ≤ B) :
    (∀ v, ∑ i, ‖inner ℂ (x i) v‖ ^ 2 ≤ B * ‖v‖ ^ 2) ↔
      ∀ a : ι → ℂ, ‖∑ i, a i • x i‖ ^ 2 ≤ B * ∑ i, ‖a i‖ ^ 2 := by
  sorry

end Frame

section Coherent

variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The functions `x ↦ ⟨Φ x, u⟩`, `u ∈ E`, are a space isometric to `E` in `L²(V)`, with
reproducing kernel `⟨Φ x, Φ y⟩` of constant value `D` on the diagonal. -/
structure IsCoherent (V : Measure X) (Φ : X → E) (D : ℝ) : Prop where
  pos : 0 < D
  norm_sq : ∀ x, ‖Φ x‖ ^ 2 = D
  memLp : ∀ u, MemLp (fun x ↦ inner ℂ (Φ x) u) 2 V
  integral_eq : ∀ u v, ∫ x, inner ℂ u (Φ x) * inner ℂ (Φ x) v ∂V = inner ℂ u v

variable {V : Measure X} {Φ : X → E} {D : ℝ}

/-- The norm of a vector is the `L²` norm of its function. -/
theorem IsCoherent.integral_norm_sq (h : IsCoherent V Φ D) (u : E) :
    ∫ x, ‖inner ℂ (Φ x) u‖ ^ 2 ∂V = ‖u‖ ^ 2 := by
  sorry

/-- The normalized kernels `Φ x / √D` are unit vectors. -/
theorem IsCoherent.norm_smul (h : IsCoherent V Φ D) (x : X) :
    ‖((√D : ℝ) : ℂ)⁻¹ • Φ x‖ = 1 := by
  sorry

/-- The transport plan for a Riesz sequence `Φ xᵢ / √D` (p. 377–378), in terms of the dual basis
`g`: the first marginal is given by `⟨gᵢ, κᵢ⟩ = 1` and the second one by `q(y) = K_V(y, y)`. -/
theorem IsCoherent.exists_plan_of_riesz (h : IsCoherent V Φ D) {ι : Type*} [Fintype ι]
    {x : ι → X} {A : ℝ} (hA : 0 < A)
    (hx : ∀ a : ι → ℂ, A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i • (((√D : ℝ) : ℂ)⁻¹ • Φ (x i))‖ ^ 2) :
    ∃ (g : ι → E) (q : X → ℝ), (∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) ∧
      (∀ i, inner ℂ (g i) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ D) ∧
        ∀ y, ∑ i, inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = q y := by
  sorry

/-- The transport plan for a frame `Φ xᵢ / √D` (p. 379), in terms of the dual frame `g`: the first
marginal is given by `cᵢ = ⟨gᵢ, κᵢ⟩ ∈ [0, 1]` and the second one by `K(y, y) = D`. -/
theorem IsCoherent.exists_plan_of_frame (h : IsCoherent V Φ D) {ι : Type*}
    [Fintype ι] {x : ι → X} {A : ℝ} (hA : 0 < A)
    (hx : ∀ u, A * ‖u‖ ^ 2 ≤ ∑ i, ‖inner ℂ (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) u‖ ^ 2) :
    ∃ (g : ι → E) (c : ι → ℝ), (∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) ∧
      (∀ i, inner ℂ (g i) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = c i) ∧ (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
        ∀ y, ∑ i, inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = D := by
  sorry

/-- The Cauchy–Schwarz estimate of the cost of a transport plan (p. 378, p. 384). -/
theorem IsCoherent.sum_integral_cost_le (h : IsCoherent V Φ D) {ι : Type*} [Fintype ι]
    {x : ι → X} {A : ℝ} {g : ι → E} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) {d : X → X → ℝ}
    (hd : ∀ x, Measurable (d x)) (hd0 : ∀ x y, 0 ≤ d x y) {M : ℝ} (hdM : ∀ x y, d x y ≤ M) :
    ∑ i, ∫ y, d (x i) y *
        ‖inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i))‖ ∂V ≤
      √(Fintype.card ι / A) *
        √(∑ i, ∫ y, d (x i) y ^ 2 * ‖inner ℂ (Φ y) (Φ (x i))‖ ^ 2 / D ∂V) := by
  sorry

end Coherent

end SamplingPolynomials
