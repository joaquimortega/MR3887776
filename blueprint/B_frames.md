# B. Frames, Riesz sequences, plans — `Frames`
**Frame operator** (`IsFrame.exists_isFrameOperator`). The analysis operator `v ↦ (⟨xᵢ,v⟩)ᵢ` is bounded into `ℓ²(ι)` with `‖·‖² ≤ B‖v‖²`; `T` = adjoint ∘ analysis. `HasSum`: the synthesis series converges. `⟨v,Tv⟩ = ∑|⟨xᵢ,v⟩|² ≥ A‖v‖²`, `T` self-adjoint, so `T` is bounded below and bijective (Lax–Milgram, `IsCoercive`, or `LinearMap.IsSymmetric`). MR3336091 and MR3254523 (`Frames`) have versions of this: look there first.

**`lemma2_3`** is the proof of the paper. `v = T(yₖ)=xₖ`: `xₖ = ∑ₙ ⟨xₙ,yₖ⟩ xₙ`; scalar product with `yₖ`: `⟨yₖ,xₖ⟩ = ∑ₙ |⟨xₙ,yₖ⟩|² ≥ |⟨xₖ,yₖ⟩|²`. So it is real, `r ≥ r²`, hence `r ∈ [0,1]`.
**`norm_sq_dual_le`**: `A‖yₖ‖² ≤ ∑ₙ|⟨xₙ,yₖ⟩|² = ⟨yₖ,xₖ⟩ ≤ 1`.
**`hasSum_inner_mul_inner`**: (`T` is the operator of `exists_isFrameOperator`, by uniqueness of sums.) `v = T w`, `w = T⁻¹v`: `v = ∑⟨xᵢ,w⟩xᵢ`, and `⟨xᵢ,w⟩ = ⟨T yᵢ,w⟩ = ⟨yᵢ,T w⟩ = ⟨yᵢ,v⟩`. Take the product with `u`.
**`exists_dual_basis`**: the Gram map `G a = (⟨xᵢ, ∑ⱼ aⱼ xⱼ⟩)ᵢ` on `ℂ^ι` is injective (`⟨a,Ga⟩ = ‖∑aⱼxⱼ‖² ≥ A‖a‖²`), hence bijective; `yᵢ = ∑ⱼ cᵢⱼ xⱼ` with `⟨xₗ,yᵢ⟩ = δ`. For the norm: `y = ∑ aᵢyᵢ` lies in the span, `y = ∑ bⱼxⱼ`, and `‖y‖² = ⟨∑ bⱼxⱼ, ∑aᵢyᵢ⟩ = ∑ b̄ᵢaᵢ ≤ ‖b‖‖a‖ ≤ A^{-1/2}‖y‖‖a‖`. (Real version: `MR3805019/RealSampling/Hilbert/Kernel.lean`, `dual_basis_aux`.)
**`sum_norm_inner_sq_le_iff`**: a matrix and its adjoint have the same norm. (→) `‖s‖² = ⟨s,∑aᵢxᵢ⟩ = ∑aᵢ⟨s,xᵢ⟩ ≤ ‖a‖ √B ‖s‖`, `s = ∑aᵢxᵢ`. (←) `aᵢ = ⟨xᵢ,v⟩`: `∑|aᵢ|² = ⟨∑ aᵢxᵢ, v⟩ ≤ √B ‖a‖ ‖v‖`.

## Coherent systems
`E` stands for `Hₙ`, `Φ x` for the kernel at `x`, `u ↦ ⟨Φ x,u⟩` for the evaluation of the function `u`. `κᵢ = Φ(xᵢ)/√D`.
`integral_norm_sq`: `u=v` in `integral_eq`.
**`exists_plan_of_riesz`** (p. 377–378). `g` = dual basis: `⟨gᵢ,κᵢ⟩=1`, `‖gᵢ‖² ≤ A⁻¹` (`exists_dual_basis` with `a` a unit vector). `P u = ∑ᵢ ⟨gᵢ,u⟩ κᵢ` is the orthogonal projection onto `V = span κᵢ`: it is the identity on `V` (check on `κⱼ`) and `0` on `V^⊥` (`gᵢ ∈ V`). So `q(y) = ∑⟨gᵢ,Φy⟩⟨Φy,κᵢ⟩ = ⟨Φy, PΦy⟩ = ‖PΦy‖² ∈ [0, ‖Φy‖²] = [0,D]`. This is `K_V(y,y)`.
**`exists_plan_of_frame`** (p. 379). `g` = canonical dual frame of `(κᵢ)` (finite family: `IsFrame` with `B = ∑‖κᵢ‖²`); `lemma2_3`, `norm_sq_dual_le`; `hasSum_inner_mul_inner` with `u=v=Φy`, conjugated or with the roles changed.
**`sum_integral_cost_le`**: two Cauchy–Schwarz inequalities, in `L²(V)` and in the sum: `∑∫ d|⟨gᵢ,Φ⟩||⟨Φ,κᵢ⟩| ≤ (∑∫|⟨gᵢ,Φ⟩|²)^{1/2}(∑∫d²|⟨Φ,κᵢ⟩|²)^{1/2}`; the first is `∑‖gᵢ‖² ≤ #ι/A`, and `|⟨Φ,κᵢ⟩|² = |⟨Φ,Φ(xᵢ)⟩|²/D`. (Real version: `MR3805019/…/Transport.lean`, `abs_sum_integral_mul_le`.)
