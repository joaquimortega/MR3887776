# D. The spaces Hₙ — `Sections`
**Orthonormal basis.** `eₖ(z) = √((n+1)C(n,k)) zᵏ/N(z)ⁿ`. `∫ zʲ z̄ᵏ/(1+|z|²)ⁿ dS = 0` for `j≠k` (rotation `z ↦ e^{iα}z` preserves `dS`; copy `integral_planarArea_mul_conj` of MR3831027), and `∫|z|^{2k}/(1+|z|²)ⁿ dS = ∫₀¹ tᵏ(1-t)^{n-k}dt = 1/((n+1)C(n,k))` (`lintegral_comp_chord_sq` with `w=0`, `t=|z|²/(1+|z|²)`; beta integral: `Complex.integral_pow_mul_one_sub_pow` of Tau Ceti or `Polynomial`/`betaIntegral` of Mathlib).
`Φₙ(z)ₖ = conj eₖ(z)`, so `⟨Φₙ(z),u⟩ = ∑uₖeₖ(z)`: the sections of level `n` are exactly these functions (`isSection_iff_exists_inner`; coefficients of a polynomial of degree ≤ n).
`inner_coherentVector`: binomial theorem `∑C(n,k)(z w̄)ᵏ = (1+z w̄)ⁿ`.
`isCoherent_coherentVector`: `‖Φₙ(z)‖² = (n+1)c(z,z)ⁿ = n+1`; bounded continuous functions are in `L²`; `integral_eq` is the orthonormality.
`reproducing`: `F = ⟨Φ·,u⟩`, `∫⟨Φ(ζ),Φ(z)⟩⟨Φ(z),u⟩dS = ⟨Φ(ζ),u⟩`.
`IsSection.exists_bound`: Cauchy–Schwarz `|⟨Φ,u⟩| ≤ √(n+1)‖u‖`. `IsSection.mul`: product of polynomials, `N^n N^m = N^{n+m}`.
**Translation.** `|F(z)|² = |p(z)|²/(1+|z|²)ⁿ` (`N(z)² = 1+|z|²`), so `isSamplingAt_iff` is the definition; `c(z,w)ⁿ = (1+w̄z)ⁿ/(N(z)ⁿN(w)ⁿ)` gives `isInterpolatingAt_iff`. `scalarProduct_*`: `reproducing` with a factor `N(w)ⁿ`; with `κ_z = √(n+1)c(·,z)ⁿN(·)ⁿ`, `⟨κ_z,κ_w⟩ = (n+1)∫c(ζ,z)ⁿ conj c(ζ,w)ⁿ dS(ζ) = (n+1)∫c(w,ζ)ⁿc(ζ,z)ⁿ = c(w,z)ⁿ`. `norm_bergmanKernel_div`: `|c| = √(1-d²)`.
`integral_norm_sum_coh_sq`: expand the square; `(n+1)∫ c(z,w)ⁿ conj(c(z,v)ⁿ) = c(v,w)ⁿ`.
**Numbers of points** (p. 375). Sampling: if `#Λ ≤ n`, the polynomial `∏_{z∈Λ}(X-z)` has degree ≤ n, vanishes on `Λ` and has positive norm: contradiction with the right inequality (any `C`). Interpolating: the lower inequality makes the `#Λ` vectors `Φₙ(w)`, `w ∈ Λ`, of `ℂ^{n+1}` linearly independent; no condition on `C`, `n`: if `Λ ≠ ∅`, the upper inequality for one kernel gives `C > 0` and `n ≥ 1`.

## Implementation notes
* `IsSection.exists_bound` is proved from the coefficients (`|z|ᵏ ≤ N(z)ⁿ` for `k ≤ n`), with the bound `∑|aₖ|`, not by Cauchy–Schwarz: in the file it comes before `Φₙ`.
* The orthogonality of the monomials uses the rotation `mobius a 0` and `measurePreserving_mobius`.
* In `IsSamplingAt.le_card` the positivity of the norm is `‖p‖ₙ = ‖u‖` for `F = ⟨Φ·,u⟩` (coherence).
* The beta integral is `Complex.integral_pow_mul_one_sub_pow` of Tau Ceti.
