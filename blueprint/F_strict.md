# F. Changing the level — `Strict`
The paper quotes this from [11] (Beurling's method: weak limits and uniqueness sets in the Bargmann–Fock space). **Different proof here**, inside `Hₙ`, shorter and with explicit constants: localization with windows. Notation: `c_{xy} = c(x,y)`, `s = |c(x,w)|²`, `t = |c(y,w)|²`, `d = d(x,y)`. Moments (module A): `∫s^a dS(w) = 1/(a+1)`, `∫s^a d(x,w)² dS(w) = 1/((a+1)(a+2))`.

**L1 `integral_abs_window_sub_le`**: `(2m+1)∫|s^{2m}-t^{2m}|dS(w) ≤ 8m(A+1)d² + 8/A`. `m=0` trivial. For `m≥1`, `s,t∈[0,1]`: `|s^{2m}-t^{2m}| ≤ 2m|s-t|(s^m+t^m)` (`2m-1 ≥ m`). `|s-t| = |d(x,w)²-d(y,w)²| ≤ d(d(x,w)+d(y,w))`, which is `≤ d(2d(x,w)+d) ≤ (A+1)d² + d(x,w)²/A`, and the same with `y`. Use the first bound with `s^m` and the second with `t^m`:
`(2m+1)2m·2·[(A+1)d²/(m+1) + 1/(A(m+1)(m+2))] ≤ 8m(A+1)d²+8/A`.

**L2**: `|1-(c_{xy}c_{yw}c_{wx})^k| ≤ k|1-c_{xy}c_{yw}c_{wx}| ≤ 2k(d²+d(x,w)²)` (numbers of modulus ≤ 1; `norm_one_sub_triangle_le`).

## `exists_riesz_shift`
Hypothesis in terms of the Gram matrix (`integral_norm_sum_coh_sq`): `l∑|a_i|² ≤ ∑_{ij}ā_ia_jc_{ij}ⁿ` for all `a`; indices are points of `Λ`. Conclusion: `(l/4)∑|a_i|² ≤ ∑ā_ia_jc_{ij}^{n-k}`.
Fix `m` (below) with `k ≤ m` (if `k≥1`; the case `k=0` is trivial). For `w∈ℂ` put `b^w_j = a_j|c_{jw}|^{2m}c_{jw}^k`. Apply the hypothesis to `b^w` and integrate `(2m+1)∫dS(w)`:
* Left: `l∑|a_j|²(2m+1)/(2m+k+1) ≥ (l/2)∑|a_j|²`.
* Right: `conj(c_{iw})=c_{wi}`, so it is `∑ā_ia_jc_{ij}^{n-k}I_{ij}`, `I_{ij} = (2m+1)∫(c_{ij}c_{jw}c_{wi})^k|c_{iw}|^{2m}|c_{jw}|^{2m}dS(w)`.
With `s,t` for `i,j`: `1 = (2m+1)∫s^{2m}`, so `|I_{ij}-1| ≤ (2m+1)∫s^m|t^m-s^m| + (2m+1)∫s^m·2k(d²+d(i,w)²)`. `s^m|t^m-s^m| ≤ |t^{2m}-s^{2m}|`: L1. The second integral is `≤ 4kd² + 4k/(m+2)`. So `|I_{ij}-1| ≤ Pd_{ij}²+e`, `P = 8m(A+1)+4k`, `e = 8/A+4k/(m+2)`.
* Schur: `|∑ā_ia_jc_{ij}^{n-k}(I_{ij}-1)| ≤ ∑_{ij}½(|a_i|²+|a_j|²)|c_{ij}|^{n-k}(Pd²+e) ≤ ∑|a|²·B(64P/(n+1)+8e)` (`sum_error_le`, `j=n-k≥n/2`).
* Constants: `A = 1+1024B/l` (so `64B/A ≤ l/16`), `θ ≤ 1` with `512Bθ(A+1) ≤ l/16`, `m=⌊θn⌋`, `ε ≤ min(θ,1/2)` with `256Bε ≤ l/32` and `32Bε/θ ≤ l/32`. Then `k≤εn` gives `k≤m`, `k/(m+2) ≤ ε/θ` (`m+2 > θn`), and the error is `≤ (l/16+l/16+l/32+l/32)∑|a|² < (l/4)∑|a|²`. Valid for all `n`.

## `exists_frame_shift`
`N=n+k`, `F` of level `N`. For `w∈ℂ`: `G_w(z) = F(z)|c_{zw}|^{2m}c_{wz}^k` (continuous, bounded, not a section). `P_nG(ζ) = (n+1)∫c_{ζz}ⁿG(z)dS(z)` is a section of level `n` (`∑ₖ` of integrals; or `⟨Φₙ(ζ), ∫G Φₙ dS⟩`).
**Error.** `F(ζ) = (N+1)∫c_{ζz}^NF(z)dS(z)`. So `E_w(ζ) := P_nG_w(ζ)-G_w(ζ) = ∫F(z)c_{ζz}ⁿD_w(ζ,z)dS(z)`,
`D = (n+1)|c_{zw}|^{2m}c_{wz}^k-(N+1)|c_{ζw}|^{2m}(c_{wζ}c_{ζz})^k`. With `s=|c_{ζw}|²`, `t=|c_{zw}|²`, `d=d(ζ,z)`, and `|c_{wz}-c_{wζ}c_{ζz}| = d(w,ζ)d`:
`|D| ≤ (n+1)[|t^m-s^m|+s^mk d(w,ζ)d] + k s^m`. Since `(t^m-s^m)² ≤ |t^{2m}-s^{2m}|`,
`(2m+1)∫|D|²dS(w) ≤ 3(n+1)²(Pd²+e)`, `P = 8m(A+1)+k²/(2m+2)`, `e = 8/A+(k/(n+1))²`.
Cauchy–Schwarz with weight `|c_{ζz}|ⁿ`, `∫|c_{ζz}|ⁿdS(z) ≤ 2/(n+1)`:
`(2m+1)∫|E_w(ζ)|²dS(w) ≤ 6(n+1)∫|F(z)|²|c_{ζz}|ⁿ(Pd(ζ,z)²+e)dS(z)`.
Sum over `ζ∈Λ` (`sum_error_le`, `j=n`): `≤ 6B(n+1)η∫|F|²`; integral over `ζ` (`integral_error_le`): `≤ 6η∫|F|²`; `η = 64P/(n+1)+8e`.
**Conclusion.** `∫|G_w|² ≤ 2∫|P_nG_w|²+2∫|E_w|²`, `∫|P_nG_w|² ≤ (l(n+1))⁻¹∑_Λ|P_nG_w|² ≤ 2(l(n+1))⁻¹∑_Λ(|G_w|²+|E_w|²)`. Multiply by `2m+1` and integrate in `w`: `(2m+1)∫∫|G_w|² = (2m+1)/(2m+k+1)∫|F|² ≥ ½∫|F|²` (`k≤m`), `(2m+1)∫|G_w(ζ)|²dS(w) ≤ |F(ζ)|²`:
`½∫|F|² ≤ 4(l(n+1))⁻¹∑_Λ|F|² + (24B/l+12)η∫|F|²`. If `(24B/l+12)η ≤ ¼`: `(l/16)(n+1)∫|F|² ≤ ∑_Λ|F|²`.
Constants: `A` large, then `θ`, `m=⌊θn⌋`, then `ε≤min(θ,1/2)`: `k²/(2m+2)/(n+1) ≤ (ε²n²)/(2θn·n) = ε²/(2θ)` (`m+1>θn`), `k/(n+1)≤ε`.
All functions are continuous and bounded, `dS` is a probability: Fubini and integrability are automatic.

## Families
`IsInterpolating.exists_shift`: `C` the constant, `l=1/C`, `B=2C`, `ε₀` from `exists_riesz_shift`, `ε=ε₀`. For `n≥1`: `N=⌊(1+ε)n⌋ ≥ n ≥ 1`, `k=N-n ≤ εn ≤ ε₀N`; `Z N` satisfies the hypothesis at level `N`, so the lower Riesz inequality `l/4` at level `n=N-k`. Upper inequality: `sum_norm_sq_le` (`B(N+1) ≤ 3B(n+1)`) and `sum_norm_inner_sq_le_iff`. Change `n+1` to `n` with factors ≤ 2.
`IsSampling.exists_shift`: `N=⌈(1-ε)n⌉ ≥ 1`, `n=N+k`, `k ≤ εn ≤ (ε/(1-ε))N ≤ ε₀N` for `ε=ε₀/(1+ε₀)`. Lower frame inequality from `exists_frame_shift`; Bessel at level `n` from `of_le`.

## Implementation notes
* L1 and `exists_frame_shift` are in the module `StrictFrame`; `exists_riesz_shift` and the two families are in `Strict`.
* `IsSampling.exists_shift` uses `of_le` with the constant `4B`.
