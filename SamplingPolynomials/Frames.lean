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

## Implementation notes

The frame operator is `U† U`, with `U` the analysis operator into `ℓ²`. Bijectivity is not taken
from Lax-Milgram: `T` is bounded below, so it is injective with closed range, and the orthogonal
complement of the range is zero.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace SamplingPolynomials

/-- The square of the factor `1 / √(n + 1)` which normalizes the kernel vectors. -/
theorem norm_sq_inv_sqrt (n : ℕ) : ‖((√(n + 1) : ℝ) : ℂ)⁻¹‖ ^ 2 = (n + 1 : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]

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

/-- `⟨v, T v⟩ = ∑ |⟨xᵢ, v⟩|²`. -/
theorem IsFrameOperator.hasSum_norm_sq {x : ι → H} {T : H →L[ℂ] H} (hT : IsFrameOperator x T)
    (v : H) : HasSum (fun i ↦ ((‖inner ℂ (x i) v‖ ^ 2 : ℝ) : ℂ)) (inner ℂ v (T v)) := by
  have h := (hT v).mapL (innerSL ℂ v)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  convert h using 2 with i
  rw [← inner_conj_symm v (x i), Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The frame operator is symmetric. -/
theorem IsFrameOperator.inner_map_left {x : ι → H} {T : H →L[ℂ] H} (hT : IsFrameOperator x T)
    (u v : H) : inner ℂ (T u) v = inner ℂ u (T v) := by
  have h1 := (hT u).mapL (innerSL ℂ v)
  have h2 := (hT v).mapL (innerSL ℂ u)
  simp only [innerSL_apply_apply, inner_smul_right] at h1 h2
  have h3 := h1.star
  simp only [star_mul', RCLike.star_def, inner_conj_symm] at h3
  exact h3.unique (by simpa only [mul_comm] using h2)

/-- The frame operator of a frame of a Hilbert space exists and is bijective. -/
theorem IsFrame.exists_isFrameOperator [CompleteSpace H] {x : ι → H} {A B : ℝ}
    (hx : IsFrame x A B) : ∃ T : H →L[ℂ] H, IsFrameOperator x T ∧ Function.Bijective T := by
  classical
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : ∀ v, Memℓp (fun i ↦ inner ℂ (x i) v) 2 := fun v ↦
    memℓp_gen (by simpa using hx.summable v)
  let L : H →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun v ↦ ⟨fun i ↦ inner ℂ (x i) v, hmem v⟩
      map_add' := fun u v ↦ by ext i; exact inner_add_right _ _ _
      map_smul' := fun c v ↦ by ext i; exact inner_smul_right _ _ _ }
  have hL : ∀ v, ‖L v‖ ^ 2 = ∑' i, ‖inner ℂ (x i) v‖ ^ 2 := fun v ↦ by
    have := lp.norm_rpow_eq_tsum h2 (L v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    exact this
  have hb : ∀ v, ‖L v‖ ≤ √(max B 0) * ‖v‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hL, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    exact (hx.tsum_le v).trans (by gcongr; exact le_max_left _ _)
  let U := L.mkContinuous _ hb
  let T : H →L[ℂ] H := U.adjoint ∘L U
  have hT : IsFrameOperator x T := fun v ↦ by
    have h1 : ∀ (i) (c : ℂ), U.adjoint (lp.single 2 i c) = c • x i := fun i c ↦ by
      refine ext_inner_right ℂ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, inner_smul_left,
        RCLike.inner_apply']
      rfl
    have := (lp.hasSum_single ENNReal.ofNat_ne_top (U v)).mapL U.adjoint
    simp only [h1] at this
    exact this
  have hlow : ∀ v, A * ‖v‖ ^ 2 ≤ ‖inner ℂ v (T v)‖ := fun v ↦ by
    have : inner ℂ v (T v) = ((‖U v‖ ^ 2 : ℝ) : ℂ) := by
      rw [show T v = U.adjoint (U v) from rfl, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show ‖U v‖ ^ 2 = _ from hL v]
    exact hx.le_tsum v
  have hbelow : ∀ v, ‖v‖ ≤ A⁻¹ * ‖T v‖ := fun v ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' hx.pos]
    rcases (norm_nonneg v).eq_or_lt' with h0 | h0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h0
      rw [mul_assoc, ← sq, mul_comm ‖T v‖]
      exact (hlow v).trans (norm_inner_le_norm _ _)
  have hanti : AntilipschitzWith A⁻¹.toNNReal T :=
    T.antilipschitz_of_bound fun v ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hx.pos.le)]
      exact hbelow v
  refine ⟨T, hT, hanti.injective, ?_⟩
  have hclosed : IsClosed (T.range : Set H) := hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have htop : T.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h0 := hlow w
    rw [Submodule.mem_orthogonal'] at hw
    rw [hw (T w) (LinearMap.mem_range_self _ w), norm_zero] at h0
    have : ‖w‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hx.pos) (sq_nonneg _)
    simpa using this
  exact LinearMap.range_eq_top.1 htop

/-- **Lemma 2.3.** If `T` is the frame operator of `x` and `y` is the dual frame, `T yᵢ = xᵢ`, then
`⟨xᵢ, yᵢ⟩ ∈ [0, 1]`. (The frame inequalities are used only for the existence of `T` and `y`:
`IsFrame.exists_isFrameOperator`.) -/
theorem lemma2_3 {x y : ι → H} {T : H →L[ℂ] H}
    (hT : IsFrameOperator x T) (hy : ∀ i, T (y i) = x i) (i : ι) :
    ∃ r : ℝ, inner ℂ (x i) (y i) = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have h := hT.hasSum_norm_sq (y i)
  rw [hy] at h
  have hs : Summable fun j ↦ ‖inner ℂ (x j) (y i)‖ ^ 2 := Complex.summable_ofReal.1 h.summable
  set r := ∑' j, ‖inner ℂ (x j) (y i)‖ ^ 2
  have h1 : inner ℂ (y i) (x i) = (r : ℂ) := h.unique (Complex.hasSum_ofReal.2 hs.hasSum)
  have h2 : inner ℂ (x i) (y i) = (r : ℂ) := by
    rw [← inner_conj_symm, h1, Complex.conj_ofReal]
  have h3 : r ^ 2 ≤ r := by
    have := hs.le_tsum i fun j _ ↦ sq_nonneg _
    rwa [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  exact ⟨r, h2, (sq_nonneg r).trans h3, by nlinarith⟩

/-- The vectors of the dual frame satisfy `‖yᵢ‖² ≤ 1 / A`. -/
theorem IsFrame.norm_sq_dual_le {x y : ι → H} {A B : ℝ} (hx : IsFrame x A B)
    {T : H →L[ℂ] H} (hT : IsFrameOperator x T) (hy : ∀ i, T (y i) = x i) (i : ι) :
    ‖y i‖ ^ 2 ≤ A⁻¹ := by
  obtain ⟨r, h2, -, h4⟩ := lemma2_3 hT hy i
  have h := hT.hasSum_norm_sq (y i)
  rw [hy, ← inner_conj_symm, h2, Complex.conj_ofReal, Complex.hasSum_ofReal] at h
  have h5 := hx.le_tsum (y i)
  rw [h.tsum_eq] at h5
  rw [inv_eq_one_div, le_div_iff₀' hx.pos]
  exact h5.trans h4

/-- The reconstruction formula `⟨u, v⟩ = ∑ ⟨u, xᵢ⟩ ⟨yᵢ, v⟩`. -/
theorem IsFrame.hasSum_inner_mul_inner [CompleteSpace H] {x y : ι → H} {A B : ℝ}
    (hx : IsFrame x A B) {T : H →L[ℂ] H} (hT : IsFrameOperator x T) (hy : ∀ i, T (y i) = x i)
    (u v : H) : HasSum (fun i ↦ inner ℂ u (x i) * inner ℂ (y i) v) (inner ℂ u v) := by
  obtain ⟨S, hS, hbij⟩ := hx.exists_isFrameOperator
  obtain rfl : S = T := ContinuousLinearMap.ext fun w ↦ (hS w).unique (hT w)
  obtain ⟨w, rfl⟩ := hbij.2 v
  have h := (hT w).mapL (innerSL ℂ u)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  refine h.congr_fun fun i ↦ ?_
  rw [← hT.inner_map_left, hy, mul_comm]

/-- The upper inequality of a Riesz sequence is Bessel's inequality. -/
theorem sum_norm_inner_sq_le_iff [Fintype ι] {x : ι → H} {B : ℝ} (hB : 0 ≤ B) :
    (∀ v, ∑ i, ‖inner ℂ (x i) v‖ ^ 2 ≤ B * ‖v‖ ^ 2) ↔
      ∀ a : ι → ℂ, ‖∑ i, a i • x i‖ ^ 2 ≤ B * ∑ i, ‖a i‖ ^ 2 := by
  have key : ∀ p q : ℝ, 0 ≤ q → p ^ 2 ≤ q * p → p ≤ q := fun p q hq h ↦ by
    by_contra! hlt
    nlinarith
  constructor
  · intro h a
    set s := ∑ i, a i • x i with hs
    have h1 : ‖s‖ ^ 2 ≤ √(∑ i, ‖a i‖ ^ 2) * √(∑ i, ‖inner ℂ (x i) s‖ ^ 2) := by
      calc ‖s‖ ^ 2 = ‖∑ i, a i * inner ℂ s (x i)‖ := by
            have h0 : inner ℂ s s = ∑ i, a i * inner ℂ s (x i) := by
              conv_lhs => rw [hs, inner_sum]
              simp only [inner_smul_right, ← hs]
            rw [← h0, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
        _ ≤ ∑ i, ‖a i‖ * ‖inner ℂ (x i) s‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [norm_mul, norm_inner_symm]
        _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : √(∑ i, ‖inner ℂ (x i) s‖ ^ 2) ≤ √B * ‖s‖ := by
      refine (Real.sqrt_le_sqrt (h s)).trans_eq ?_
      rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _)]
    have h3 : ‖s‖ ≤ √(∑ i, ‖a i‖ ^ 2) * √B :=
      key _ _ (by positivity) (h1.trans (by rw [mul_assoc]; gcongr))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
  · intro h v
    set S := ∑ i, ‖inner ℂ (x i) v‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (S : ℂ) = inner ℂ (∑ i, inner ℂ (x i) v • x i) v := by
      rw [sum_inner, hS, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : S ≤ ‖∑ i, inner ℂ (x i) v • x i‖ * ‖v‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (∑ i, inner ℂ (x i) v • x i) v
      rwa [← h1, Complex.norm_real, Real.norm_of_nonneg hS0] at this
    have h3 := h fun i ↦ inner ℂ (x i) v
    rw [← hS] at h3
    have h4 : S ^ 2 ≤ B * ‖v‖ ^ 2 * S :=
      calc S ^ 2 ≤ (‖∑ i, inner ℂ (x i) v • x i‖ * ‖v‖) ^ 2 := by gcongr
        _ ≤ B * S * ‖v‖ ^ 2 := by rw [mul_pow]; gcongr
        _ = _ := by ring
    exact key _ _ (by positivity) h4

/-- The dual basis of a finite Riesz sequence, in its linear span. -/
theorem exists_dual_basis [Fintype ι] [DecidableEq ι] {x : ι → H} {A : ℝ} (hA : 0 < A)
    (h : ∀ a : ι → ℂ, A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i • x i‖ ^ 2) :
    ∃ y : ι → H, (∀ i, y i ∈ Submodule.span ℂ (range x)) ∧
      (∀ i j, inner ℂ (y i) (x j) = if i = j then 1 else 0) ∧
        ∀ a : ι → ℂ, ‖∑ i, a i • y i‖ ^ 2 ≤ A⁻¹ * ∑ i, ‖a i‖ ^ 2 := by
  let L : (ι → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ x
  have hL : ∀ a, L a = ∑ i, a i • x i := fun a ↦ Fintype.linearCombination_apply ℂ x a
  let G : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i ↦ (innerₛₗ ℂ (x i)).comp L
  have hG : ∀ a i, G a i = inner ℂ (x i) (L a) := fun a i ↦ rfl
  have hin : ∀ a u, inner ℂ (L a) u = ∑ i, conj (a i) * inner ℂ (x i) u := fun a u ↦ by
    simp only [hL, sum_inner, inner_smul_left]
  have hzero : ∀ a, G a = 0 → a = 0 := fun a ha ↦ by
    have h1 : inner ℂ (L a) (L a) = (0 : ℂ) := by
      rw [hin]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← hG, ha, Pi.zero_apply, mul_zero]
    have h2 := h a
    rw [← hL, inner_self_eq_zero.1 h1, norm_zero, zero_pow two_ne_zero] at h2
    have h3 : ∑ i, ‖a i‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 hA) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h3
    funext i
    simpa using h3 i (Finset.mem_univ i)
  have hsurj : Function.Surjective G :=
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero G).2 hzero)
  choose c hc using fun i : ι ↦ hsurj (Pi.single i 1)
  have hxy : ∀ i j, inner ℂ (x j) (L (c i)) = if i = j then (1 : ℂ) else 0 := fun i j ↦ by
    rw [← hG, hc, Pi.single_apply]
    simp only [eq_comm]
  refine ⟨fun i ↦ L (c i), fun i ↦ ?_, fun i j ↦ ?_, fun a ↦ ?_⟩
  · change L (c i) ∈ _
    rw [hL]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · rw [← inner_conj_symm, hxy]
    split_ifs <;> simp
  · set b : ι → ℂ := ∑ i, a i • c i with hb
    have hs : ∑ i, a i • L (c i) = L b := by simp only [hb, map_sum, map_smul]
    rw [hs]
    have h1 : ∀ j, inner ℂ (x j) (L b) = a j := fun j ↦ by
      rw [← hs, inner_sum]
      simp only [inner_smul_right, hxy]
      simp
    set S := ∑ i, ‖a i‖ ^ 2
    set R := ∑ i, ‖b i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : ‖L b‖ ^ 2 ≤ √R * √S := by
      have h3 : ‖L b‖ ^ 2 = ‖∑ i, conj (b i) * a i‖ := by
        have h0 := hin b (L b)
        simp only [h1] at h0
        rw [← h0, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      rw [h3]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h4 : (‖L b‖ ^ 2) ^ 2 ≤ R * S := by
      calc _ ≤ (√R * √S) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hS]
    have h5 : A * R ≤ ‖L b‖ ^ 2 := by rw [hL]; exact h b
    rw [inv_mul_eq_div, le_div_iff₀' hA]
    by_contra! hlt
    have h6 : 0 < ‖L b‖ ^ 2 := pos_of_mul_pos_right (hS.trans_lt hlt) hA.le
    have h7 : A * (R * S) ≤ ‖L b‖ ^ 2 * S := by
      rw [← mul_assoc]
      gcongr
    nlinarith [mul_lt_mul_of_pos_left hlt h6]

/-- The span of a finite family has an orthogonal projection. -/
private instance {ι : Type*} [Finite ι] (x : ι → H) :
    (Submodule.span ℂ (range x)).HasOrthogonalProjection :=
  have := FiniteDimensional.span_of_finite ℂ (finite_range x)
  inferInstance

/-- The projection onto the span, in terms of the dual basis. -/
private theorem sum_inner_smul_eq_starProjection [Fintype ι] [DecidableEq ι] {x y : ι → H}
    (hy : ∀ i, y i ∈ Submodule.span ℂ (range x))
    (hxy : ∀ i j, inner ℂ (y i) (x j) = if i = j then (1 : ℂ) else 0) (u : H) :
    ∑ i, inner ℂ (y i) u • x i = (Submodule.span ℂ (range x)).starProjection u := by
  set V := Submodule.span ℂ (range x)
  have h1 : ∀ v ∈ V, ∑ i, inner ℂ (y i) v • x i = v := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; simp [hxy]
    | zero => simp
    | add v w _ _ hv hw => simp only [inner_add_right, add_smul, Finset.sum_add_distrib, hv, hw]
    | smul c v _ hv => simp only [inner_smul_right, mul_smul, ← Finset.smul_sum, hv]
  conv_rhs => rw [← h1 _ (V.starProjection_apply_mem u)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have h2 := V.sub_starProjection_mem_orthogonal u
  rw [Submodule.mem_orthogonal] at h2
  have h3 := h2 (y i) (hy i)
  rwa [inner_sub_right, sub_eq_zero] at h3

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
  have h1 := h.integral_eq u u
  have h2 : ∀ x, inner ℂ u (Φ x) * inner ℂ (Φ x) u = ((‖inner ℂ (Φ x) u‖ ^ 2 : ℝ) : ℂ) :=
    fun x ↦ by
      rw [← inner_conj_symm u, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (h1.trans (Complex.ofReal_pow _ _).symm)

/-- The terms of the transport plans, `x ↦ c ⟨g, Φ x⟩ ⟨Φ x, v⟩`, are integrable. -/
theorem IsCoherent.integrable_plan (h : IsCoherent V Φ D) (g v : E) (c : ℂ) :
    Integrable (fun x ↦ c * (inner ℂ g (Φ x) * inner ℂ (Φ x) v)) V := by
  refine (((h.memLp g).star.integrable_mul (h.memLp v)).congr (ae_of_all _ fun x ↦ ?_)).const_mul c
  rw [Pi.mul_apply, Pi.star_apply, RCLike.star_def, inner_conj_symm]

/-- The integral of a term of a transport plan is `c ⟨g, v⟩`. -/
theorem IsCoherent.integral_plan (h : IsCoherent V Φ D) (g v : E) (c : ℂ) :
    ∫ x, c * (inner ℂ g (Φ x) * inner ℂ (Φ x) v) ∂V = c * inner ℂ g v := by
  rw [integral_const_mul, h.integral_eq]

/-- The normalized kernels `Φ x / √D` are unit vectors. -/
theorem IsCoherent.norm_smul (h : IsCoherent V Φ D) (x : X) :
    ‖((√D : ℝ) : ℂ)⁻¹ • Φ x‖ = 1 := by
  have h1 : ‖Φ x‖ = √D := by rw [← h.norm_sq x, Real.sqrt_sq (norm_nonneg _)]
  rw [_root_.norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h1,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h.pos).ne']

/-- The Cauchy–Schwarz estimate of the cost of a transport plan (p. 378, p. 384). -/
theorem IsCoherent.sum_integral_cost_le (h : IsCoherent V Φ D) {ι : Type*} [Fintype ι]
    {x : ι → X} {A : ℝ} {g : ι → E} (hg : ∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) {d : X → X → ℝ}
    (hd : ∀ x, Measurable (d x)) (hd0 : ∀ x y, 0 ≤ d x y) {M : ℝ} (hdM : ∀ x y, d x y ≤ M) :
    ∑ i, ∫ y, d (x i) y *
        ‖inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i))‖ ∂V ≤
      √(Fintype.card ι / A) *
        √(∑ i, ∫ y, d (x i) y ^ 2 * ‖inner ℂ (Φ y) (Φ (x i))‖ ^ 2 / D ∂V) := by
  set κ : ι → E := fun i ↦ ((√D : ℝ) : ℂ)⁻¹ • Φ (x i) with hκ
  have hκn : ∀ i y, ‖inner ℂ (Φ y) (κ i)‖ ^ 2 = ‖inner ℂ (Φ y) (Φ (x i))‖ ^ 2 / D := fun i y ↦ by
    simp only [hκ, inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, inv_pow, sq_abs, Real.sq_sqrt h.pos.le]
    ring
  let p : ι → X → ℝ := fun i y ↦ ‖inner ℂ (Φ y) (g i)‖
  let q : ι → X → ℝ := fun i y ↦ d (x i) y * ‖inner ℂ (Φ y) (κ i)‖
  have hp : ∀ i, MemLp (p i) 2 V := fun i ↦ (h.memLp (g i)).norm
  have hq : ∀ i, MemLp (q i) 2 V := fun i ↦ by
    refine MemLp.of_le_mul (c := M) (h.memLp (κ i)).norm
      ((hd _).aestronglyMeasurable.mul (h.memLp (κ i)).norm.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    simp only [q, norm_mul, Real.norm_of_nonneg (hd0 _ _), norm_norm]
    gcongr
    exact hdM _ _
  have hp0 : ∀ i, ∫ y, p i y ^ 2 ∂V = ‖g i‖ ^ 2 := fun i ↦ h.integral_norm_sq (g i)
  have hq0 : ∀ i, 0 ≤ ∫ y, q i y ^ 2 ∂V := fun i ↦ integral_nonneg fun y ↦ sq_nonneg _
  have hb : ∀ i, ∫ y, p i y * q i y ∂V ≤ √(∫ y, p i y ^ 2 ∂V) * √(∫ y, q i y ^ 2 ∂V) := fun i ↦ by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all V fun y ↦ (norm_nonneg _ : 0 ≤ p i y))
      (ae_of_all V fun y ↦ (mul_nonneg (hd0 _ _) (norm_nonneg _) : 0 ≤ q i y))
      (h2 ▸ hp i) (h2 ▸ hq i)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using this
  calc _ = ∑ i, ∫ y, p i y * q i y ∂V := by
        refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [p, q, norm_mul, norm_inner_symm (g i)]
        ring
    _ ≤ ∑ i, √(∫ y, p i y ^ 2 ∂V) * √(∫ y, q i y ^ 2 ∂V) := Finset.sum_le_sum fun i _ ↦ hb i
    _ ≤ √(∑ i, √(∫ y, p i y ^ 2 ∂V) ^ 2) * √(∑ i, √(∫ y, q i y ^ 2 ∂V) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ i, ‖g i‖ ^ 2) * √(∑ i, ∫ y, q i y ^ 2 ∂V) := by
        simp only [hp0, Real.sq_sqrt, hq0, sq_nonneg]
    _ ≤ _ := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (le_of_eq ?_))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · refine (Finset.sum_le_sum fun i _ ↦ hg i).trans_eq ?_
          simp [div_eq_mul_inv]
        · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp only [q, mul_pow, hκn]
          ring

/-- The transport plan for a Riesz sequence `Φ xᵢ / √D` (p. 377–378), in terms of the dual basis
`g`: the first marginal is given by `⟨gᵢ, κᵢ⟩ = 1` and the second one by `q(y) = K_V(y, y)`. -/
theorem IsCoherent.exists_plan_of_riesz (h : IsCoherent V Φ D) {ι : Type*} [Fintype ι]
    {x : ι → X} {A : ℝ} (hA : 0 < A)
    (hx : ∀ a : ι → ℂ, A * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i • (((√D : ℝ) : ℂ)⁻¹ • Φ (x i))‖ ^ 2) :
    ∃ (g : ι → E) (q : X → ℝ), (∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) ∧
      (∀ i, inner ℂ (g i) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ D) ∧
        ∀ y, ∑ i, inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = q y := by
  classical
  set κ : ι → E := fun i ↦ ((√D : ℝ) : ℂ)⁻¹ • Φ (x i)
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_dual_basis hA hx
  set W := Submodule.span ℂ (range κ)
  refine ⟨g, fun y ↦ ‖W.starProjection (Φ y)‖ ^ 2, fun i ↦ ?_, fun i ↦ ?_,
    fun y ↦ ⟨sq_nonneg _, ?_⟩,
    fun y ↦ ?_⟩
  · simpa [Pi.single_apply, apply_ite, ite_smul, ite_pow] using hg3 (Pi.single i 1)
  · rw [hg2, ite_eq_left rfl]
  · rw [← h.norm_sq y]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact W.norm_starProjection_apply_le _
  · have h1 : ∑ i, inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (κ i) =
        inner ℂ (Φ y) (∑ i, inner ℂ (g i) (Φ y) • κ i) := by
      simp only [inner_sum, inner_smul_right]
    have h2 : inner ℂ (Φ y - W.starProjection (Φ y)) (W.starProjection (Φ y)) = 0 :=
      (Submodule.mem_orthogonal' _ _).1 (W.sub_starProjection_mem_orthogonal (Φ y)) _
        (W.starProjection_apply_mem _)
    rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h2
    rw [h1, sum_inner_smul_eq_starProjection hg1 hg2, h2]
    exact (Complex.ofReal_pow _ _).symm

/-- The transport plan for a frame `Φ xᵢ / √D` (p. 379), in terms of the dual frame `g`: the first
marginal is given by `cᵢ = ⟨gᵢ, κᵢ⟩ ∈ [0, 1]` and the second one by `K(y, y) = D`. -/
theorem IsCoherent.exists_plan_of_frame (h : IsCoherent V Φ D) {ι : Type*}
    [Fintype ι] {x : ι → X} {A : ℝ} (hA : 0 < A)
    (hx : ∀ u, A * ‖u‖ ^ 2 ≤ ∑ i, ‖inner ℂ (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) u‖ ^ 2) :
    ∃ (g : ι → E) (c : ι → ℝ), (∀ i, ‖g i‖ ^ 2 ≤ A⁻¹) ∧
      (∀ i, inner ℂ (g i) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = c i) ∧ (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
        ∀ y, ∑ i, inner ℂ (g i) (Φ y) * inner ℂ (Φ y) (((√D : ℝ) : ℂ)⁻¹ • Φ (x i)) = D := by
  set κ : ι → E := fun i ↦ ((√D : ℝ) : ℂ)⁻¹ • Φ (x i)
  have h0 : ∀ u, (∀ i, inner ℂ (κ i) u = 0) → u = 0 := fun u hu ↦ by
    have h1 := hx u
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [hu i, norm_zero, zero_pow two_ne_zero]] at h1
    have h2 : ‖u‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hA) (sq_nonneg _)
    simpa using h2
  let S : E →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i ↦ innerₛₗ ℂ (κ i)
  have : FiniteDimensional ℂ E := FiniteDimensional.of_injective S
    ((injective_iff_map_eq_zero S).2 fun u hu ↦ h0 u fun i ↦ congrFun hu i)
  let T : E →L[ℂ] E := ∑ i, (innerSL ℂ (κ i)).smulRight (κ i)
  have hT : ∀ v, T v = ∑ i, inner ℂ (κ i) v • κ i := fun v ↦ by simp [T]
  have hTf : IsFrameOperator κ T := fun v ↦ by
    rw [hT]
    exact hasSum_fintype _
  have hTn : ∀ v, inner ℂ v (T v) = ((∑ i, ‖inner ℂ (κ i) v‖ ^ 2 : ℝ) : ℂ) := fun v ↦ by
    rw [Complex.ofReal_sum]
    exact (hTf.hasSum_norm_sq v).unique (hasSum_fintype _)
  have hinj : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h0 v ?_
    have h1 := hTn v
    rw [show T v = 0 from hv, inner_zero_right, eq_comm, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h1
    exact fun i ↦ by simpa using h1 i (Finset.mem_univ i)
  have hsurj : ∀ v, ∃ w, T w = v := LinearMap.injective_iff_surjective.1 hinj
  choose g hg using fun i ↦ hsurj (κ i)
  have hF : IsFrame κ A (∑ i, ‖κ i‖ ^ 2) := by
    refine ⟨hA, fun v ↦ Summable.of_finite, fun v ↦ ?_, fun v ↦ ?_⟩ <;> rw [tsum_fintype]
    · exact hx v
    · rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]
      gcongr
      exact norm_inner_le_norm _ _
  choose c hc using fun i ↦ lemma2_3 hTf hg i
  refine ⟨g, c, fun i ↦ hF.norm_sq_dual_le hTf hg i, fun i ↦ ?_, fun i ↦ (hc i).2, fun y ↦ ?_⟩
  · rw [← inner_conj_symm, (hc i).1, Complex.conj_ofReal]
  · obtain ⟨w, hw⟩ := hsurj (Φ y)
    have h1 : ∀ i, inner ℂ (g i) (Φ y) = inner ℂ (κ i) w := fun i ↦ by
      rw [← hw, ← hTf.inner_map_left, hg]
    have h2 : inner ℂ (Φ y) (Φ y) = ∑ i, inner ℂ (κ i) w * inner ℂ (Φ y) (κ i) := by
      conv_lhs =>
        enter [3]
        rw [← hw, hT]
      simp only [inner_sum, inner_smul_right]
    simp only [h1]
    rw [← h2, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm.trans (congrArg _ (h.norm_sq y))

end Coherent

end SamplingPolynomials
