# E. Bessel sequences and separation — `Counting`
`B(n+1)`-normalization: `∑_{z∈Λ}|F(z)|² ≤ B(n+1)∫|F|²dS`.
**From the definitions.** Sampling: `∑|F|² ≤ C n∫|F|²`. Interpolation: `(n+1)∫|∑a_w c(·,w)ⁿ|² ≤ (C(n+1)/n)∑|a|² ≤ 2C∑|a|²`; with `x_w = Φₙ(w)/√(n+1)` this is the upper Riesz inequality, so Bessel by `sum_norm_inner_sq_le_iff`: `∑|F(w)|²/(n+1) ≤ 2C‖u‖²`.
**`sum_norm_sq_le` (lower levels, same constant).** `F` of level `m ≤ n`, `w ∈ ℂ`: `z ↦ F(z)c(z,w)^{n-m}` is of level `n`, so `∑_z|F(z)|²|c(z,w)|^{2(n-m)} ≤ B(n+1)∫|F(z)|²|c(z,w)|^{2(n-m)}dS(z)`. Integrate in `w`: on both sides `∫|c(z,w)|^{2(n-m)}dS(w) = 1/(n-m+1)` (Fubini, bounded continuous functions). Cancel.
**`sum_norm_coh_pow_le`**: `F = c(·,z)^l`: `∑|c(w,z)|^{2l} ≤ B(n+1)/(l+1)`.
**`sum_error_le`**, `n ≤ 2j`. Put `s = |c(w,z)|² = 1-d² ∈ [0,1]`, `l = ⌊n/8⌋`. `|c|ʲ ≤ s^{2l}` because `4l ≤ n/2 ≤ j`. `s^l(1-s) ≤ 1/(l+1)` (for `s∈[0,1]`: `(l+1)s^l(1-s) ≤ ∑_{i≤l}s^i(1-s) ≤ 1`). So `|c|ʲd² ≤ s^l/(l+1)`, and `∑ ≤ B(n+1)/(l+1)² ≤ 64B/(n+1)` as `n+1 ≤ 8(l+1)`. And `∑|c|ʲ ≤ ∑s^{l} ≤ B(n+1)/(l+1) ≤ 8B`. `B ≥ 0` if `Λ ≠ ∅` (from the hypothesis with a kernel); the empty sum is trivial but then the right side needs `B ≥ 0`: if `Λ=∅` and `B<0` the hypothesis `0 ≤ B(n+1)∫|F|²` is false for `F = c(·,0)ⁿ`; so `B ≥ 0` always.
**`integral_error_le`**: the same with `∫s^l dS = 1/(l+1)`.
**`of_le`** (`m ≥ n`). `F(ζ) = (m+1)∫c(ζ,z)^mF(z)dS`; Cauchy–Schwarz with the weight `|c|^m`: `|F(ζ)|² ≤ (m+1)²·∫|c(ζ,z)|^m dS(z)·∫|c(ζ,z)|^m|F(z)|²dS(z)`. `∫|c|^m ≤ 2/(m+1)` (`≤ ∫|c|^{2⌊m/2⌋}`), `∑_ζ|c(ζ,z)|^m ≤ ∑|c|^{2⌊n/2⌋} ≤ 2B`. Total `≤ 4B(m+1)∫|F|²`.

## Separation
`|⟨κ_z,κ_w⟩| = |c(z,w)|ⁿ = (1-d²)^{n/2}`.
**`isUniformlySeparated_iff`.** (→) `(1-d²)^{n/2} ≥ (1-d²)ⁿ ≥ 1-nd²`, so `nd² > δ`; `ε = √δ`. (If `1-δ ≤ 0` there are no two points in any `Z n`.) (←) `(1-d²)^{n/2} ≤ e^{-nd²/2} ≤ e^{-ε²/2} < 1-δ`, `δ = (1-e^{-ε²/2})/2`.
**`exists_isBesselAt_of_separated`.** Let `ε ≤ 1` (decrease it), `ρ = ε/(2√n)`: the discs `D(w,ρ)`, `w∈Λ`, are disjoint with `S = ρ²`. For `u ∈ D(w,ρ)`: `d(z,u)² ≤ 2d(z,w)²+2ρ²`, so `|c(w,z)|ⁿ ≤ e^{-nd(z,w)²/2} ≤ e^{ε²/4} e^{-nd(z,u)²/4}`. Average over the disc and sum: `∑_w|c(w,z)|ⁿ ≤ (4n/ε²)e^{ε²/4}∫e^{-nd(z,u)²/4}dS(u) ≤ (4n/ε²)e^{ε²/4}·4/n` (`∫₀¹e^{-nt/4}dt ≤ 4/n`). Then the Schur argument of `of_le` with `m=n`.
**`IsInterpolating.isUniformlySeparated`.** The lower inequality for two points: `a_z=1`, `a_w = -ω`, `|ω|=1` chosen with `ω c(z,w)ⁿ = |c(z,w)|ⁿ`: `2(n+1)/(Cn) ≤ 2-2|c|ⁿ`, so `|c|ⁿ ≤ 1-1/C`; `δ = 1/(2C)`.
**`isInterpolating_iff_solves`.** `x_w = Φₙ(w)/√(n+1)`; `⟨x_w,u⟩ = F(w)/√(n+1)`.
(→) dual basis `g_w`, `A = (n+1)/(Cn) ≥ 1/C`, and `v'_w = v(w)/N(w)ⁿ`. Take `u = (n+1)^{-1/2}∑v'_w g_w` and `F(z) = ⟨Φₙ(z),u⟩`: `F(w) = √(n+1)⟨x_w,u⟩ = v'_w` and `∫|F|² = ‖u‖² ≤ (C/(n+1))∑|v'|² ≤ (C/n)∑|v'|²`.
(←) *Lower inequality*: given `a`, solve with `F(w) = a_w`: `∑|a_w|² = ∑ā_wF(w) = √(n+1)⟨∑a_wx_w,u⟩ ≤ √(n+1)‖∑a_wx_w‖(C/n ∑|a|²)^{1/2}`, so `‖∑a_wx_w‖² ≥ (n/(C(n+1)))∑|a|² ≥ (1/(2C))∑|a|²`. *Separation* from the lower inequality as above; then Bessel (`exists_isBesselAt_of_separated`), i.e. the upper inequality. The constant of Definition 1.2 is the maximum of the two.
**`IsSampling.exists_separated`** (Seip, Lemma 5.1). Let `Λ=Z n`, `B` the Bessel constant. For `0<η≤1` let `Λ'⊆Λ` be a maximal subset with `d ≥ η/√n` between its points; `π:Λ→Λ'` with `d(z,π(z)) < η/√n`. With `ζ'=z`, `ζ=π(z)`:
`F(ζ')-F(ζ)c(ζ',ζ)ⁿ = (n+1)∫[c(ζ',u)ⁿ-(c(ζ',ζ)c(ζ,u))ⁿ]F(u)dS(u)`, `|aⁿ-bⁿ| ≤ n|a-b|max(|a|,|b|)^{n-1}` and `|a-b| = d(ζ',ζ)d(ζ,u)`. So `|F(ζ')| ≤ |F(ζ)| + (n+1)√n η∫d(ζ,u)(|c(ζ',u)|^{n-1}+|c(ζ,u)|^{n-1})|F(u)|dS(u)`; replace `d(ζ,u) ≤ d(ζ',u)+η/√n` in the first term.
Square, Cauchy–Schwarz with weights, sum over `z∈Λ`. The sums over `z` of the terms with `ζ'=z` are bounded with `sum_error_le`; for those with `ζ=π(z)` each point of `Λ'` is repeated at most `M` times, `M = #(Λ∩D(ζ,1/√n)) ≤ eB'` (`sum_norm_coh_pow_le` at `l=⌊n/2⌋`: each point of the disc contributes at least a constant). Result: `∑_{z∈Λ}|F(z)|² ≤ 2M∑_{Λ'}|F|² + C₁η²(n+1)∫|F|²`, `C₁` depending only on `B`. With `∫|F|² ≤ (C/n)∑_Λ|F|²` choose `η` with `C₁η²(n+1)C/n ≤ 1/2`. The left inequality is inherited by subsets. Generation `n = 1`: `sum_error_le` needs `n ≤ 2(n-1)`, so take `Z' 1 = Z 1` (a finite set is separated) and the argument for `n ≥ 2`. All the details and constants: `reviews/rv2_sections_strict_density.md`.
(Any other proof of this lemma with uniform constants is acceptable; the paper only quotes it.)

## Implementation notes
* Modules: helpers on `‖coh‖` in `Kernel`; `IsSampling.exists_separated` in `Separation` (the maximal separated subset is `AnalysisToolkit.exists_subset_separated_cover`); the rest in `Counting`.
* `exists_isBesselAt_of_separated`: disc radius `ρ = min(ε,1)/(2√n)`, constant `32e/min(ε,1)²`.
* `IsInterpolating.isUniformlySeparated`: `δ = 1/(2C)`, from the lower Riesz inequality for two points (the same lemma serves `isInterpolating_iff_solves`).
* `isInterpolating_iff_solves` (←): the constant is `max(4C, B)`; the upper inequality follows from the Bessel inequality through the Gram matrix (`sq_mul_integral_norm_sum_coh_le`).
