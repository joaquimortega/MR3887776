# I. The circle — `Toeplitz`, `Circle`
**`toeplitz_apply_ae`**: `P u = ∑⟨bᵢ,u⟩bᵢ`, `⟨bᵢ,fg⟩ = ∫conj(bᵢ)fg`.
**`proposition3_4`** (proof of the paper, p. 384–385). `Tr T = ∑⟨bᵢ,Tbᵢ⟩` (`LinearMap.trace_eq_sum_inner`). `Tr T_{|f|²} = ∑ᵢ∫|f|²|bᵢ|² = ∬|K|²|f(x)|² = ∬|K|²|f(y)|²` as `∫|K(x,y)|²dy = ∑|bᵢ(x)|²` (orthonormality). `Tr T_fT_{f̄} = ∑ᵢⱼ⟨bᵢ,f bⱼ⟩⟨bⱼ,f̄bᵢ⟩ = ∬|K(x,y)|²f(x)conj f(y)`; expand `|f(x)-f(y)|²`. `K` has finite rank: every double integral is a finite sum of products of simple integrals, so no Fubini and no σ-finiteness. In infinite dimension the separate traces of the paper can be infinite: NOTEBOOK.

**Basics.** (`AnalysisToolkit.CirclePolynomials.Basic` has the relation between `∫₀^{2π}`, circle averages and the Haar measure.) `circleMeasure` is the image of `dθ/2π`. `∫zʲz̄ᵏdν = δ_{jk}` (`integral_exp`-type lemmas; `fourier` of Mathlib). `‖Φₙ(z)‖²=n+1`. `isCircleSamplingAt_iff`: `u` = coefficients of `p`. `isCircleInterpolatingAt_iff`: `circleKernel n w z = (n+1)^{-1/2}∑ₖ(w̄z)ᵏ` for `z≠w` (geometric sum), a.e. equal; `∑ₖ(w̄z)ᵏ = ⟨Φ(z),Φ(w)⟩`.
**Roots of unity** (p. 383). `∑_{ω^{n+1}=1}ω^{j-k} = (n+1)δ_{jk}` for `0≤j,k≤n`: the vectors `Φₙ(ω)/√(n+1)` are an orthonormal basis. Both identities; the families have constants from `n+1 ≤ 2n` and `2π`.
**`integral_offDiagonal_circle`** (p. 385). `H` = span of the classes of `1,z,…,zⁿ` in `L²(ν)`, `f(z)=z`, `|f|²=1`: `T_1=I`; `T_zzᵏ=z^{k+1}` (`k<n`), `T_zzⁿ=0`; `T_{z̄}zᵏ=z^{k-1}` (`k≥1`), `T_{z̄}1=0`. So `A=2I-T_zT_{z̄}-T_{z̄}T_z` is `0` on `zᵏ`, `1≤k≤n-1`, and `Tr A = 2` (for `n=0`, `A=2` on a space of dimension 1). `proposition3_4`.
**`sum_integral_le_integral_offDiagonal`** (3.1). For fixed `x`, `q(y) = (y-x)K(y,x)` is a polynomial of degree `n+1`. Bessel for these: `q = r + c y^{n+1}`, `|c y^{n+1}| = |c yⁿ|`, so `∑_λ|q(λ)|² ≤ 2B(n+1)(‖r‖²+|c|²) = 2B(n+1)∫|q|²`. Integrate in `x` and divide by `n+1`: the sum is `≤ 2B∬|y-x|²|K|²`.
**`sum_integral_offDiagonal_le`**: with `integral_offDiagonal_circle`, `≤ 4B`.
The paper uses the separation of the points here and forgets a constant; the Bessel inequality is part of the definitions, so no separation is needed.
**Transport.** Sampling: `∑|⟨κ_z,u⟩|² ≥ (2πn/(C(n+1)))‖u‖²`, `B = 2πC` (`∑|⟨Φ(z),u⟩|² ≤ 2πCn‖u‖²`), `m ≤ B(n+1)` (trace). `exists_plan_of_frame`, `wasserstein_le_of_plan`, `sum_integral_cost_le` with `d=dist`: `W ≤ (n+1)⁻¹√(m/A)√(4B) ≤ C'/√n`. Interpolation: `exists_plan_of_riesz`, `A = 1/(2πC)`, Bessel with `B = C/(2π)` from the right inequality (all `n`, also `0`); `W ≤ m⁻¹√(m/A)√(4B) = C'/√m`.
**Theorem 3.3**: as Theorem 2.1. Interpolation: `(m/(n+1))·L·C'/√m ≤ LC'/√(n+1)`. `#Z(n) ≥ n+1`: a frame spans; `≤`: independence.

## Implementation notes
* `integral_offDiagonal_circle`: the trace is computed from the matrices of `T_1`, `T_z`, `T_z̄` in
  the basis of the monomials, which covers `n = 0` without a separate case.
* `theorem3_3_sampling` needs the symmetry of `wasserstein dist` (a private lemma).
