# J. The strict density conditions are sufficient — `WeightProfile`, `Weight`, `EntireGrowth`, `SufficiencyInterpolation`, `SamplingCutoffs`, `SufficiencySampling`
Section 2.1, last paragraph: "it is possible to prove that the strict density condition is actually a sufficient condition for interpolation by solving the inhomogeneous Cauchy–Riemann equation with weighted `L²` estimates. The sampling can also be done in a similar way" (quoted from [16]). The proofs here are for all `n ≥ n₀`: the density says nothing on a finite number of generations.
`D⁻` is the lower density, `liminf_R liminf_n inf_z` (not defined in the paper).

Notation: `ddbar = ∂²/∂z∂z̄`, `N² = 1+|z|²`, `t = d(z,λ)²`, `dS = dm/(πN⁴)`, `S(D(z,ρ)) = ρ²`.
Model for all this: the same theorems for the plane, `MR1340337/BerndtssonOrtegaCerda/Plane/*.lean` (Berndtsson–Ortega-Cerdà [7]), and the tools of `AnalysisToolkit.Dbar.Hormander`, `AnalysisToolkit.Complex.WeakDbar`, `AnalysisToolkit.Complex.Wirtinger.*`.

## Weight
**Profile** (`exists_profile`). `0<a<σ≤1/2`. `k(t) = (2/(σ+a))·max 0 (min 1 ((σ-t)/(σ-a)))`: continuous, constant on `[0,a]`, zero for `t≥σ`, `∫₀^σ k = 1`. `w(t) = 1-∫₀ᵗk`, `C¹`, decreasing, `0≤w≤1`, zero for `t≥σ`, `w(t) ≥ 1-2t/(σ+a)`. `u(t) = ∫_t^σ w(x)/(x(1-x))dx`. Then `u ∈ C²(0,∞)`, `u≥0`, `u=0` for `t≥σ`, `t(1-t)u' = -w`, so `(t(1-t)u')' = k`. For `0<t≤σ`:
`u(t) ≤ ∫_t^σ dx/(x(1-x)) = log(σ/t)+log((1-t)/(1-σ)) ≤ log(2σ/t)`, and `u(t) ≥ ∫_t^σ (1-2x/(σ+a))/x dx ≥ log(σ/t)-2`.
**`ddbar_comp_chord_sq`**: `N⁴ ddbar(h(d(·,λ)²)) = (t(1-t)h')'(t)` at `z` with `0<t<1`, `h ∈ C²` near `t`. For `λ=0`: `t = s/(1+s)`, `s=|z|²`, `ddbar_comp_norm_sq`: `(sF'(s))'`, `F(s)=h(t)`, `sF'(s) = t(1-t)h'(t)`, `dt/ds = (1-t)² = N⁻⁴`. In general `d(z,λ) = d(Tz,0)` with `T = mobius` (`exists_mobius_eq_zero`), `ddbar_comp_of_analyticAt`, `|T'(z)|² = (1+|Tz|²)²/N⁴`. The pole of `T` is the point with `t=1`.
**`ddbar_log`**: `ddbar log(1+|z|²) = N⁻⁴`.
**`exists_potential`**: `V(z) = ∑_{λ∈Λ}u(d(z,λ)²)`; sums of the previous ones. At a point with `t=1` (or `t≥σ`) the function is `0` near it, and `k=0`.
**`card_disc_le`**: discs of radius `ε/(2√n)` around the points are disjoint (`chord_triangle`) and contained in `D(z,√(T/n)+ε/(2√n))`; areas: `K·ε²/4 ≤ (√T+ε/2)²` (also if the big radius is `>1`: total mass 1).
**Cut-off** (`cutoff`, in `WeightProfile`). `χ:ℝ→[0,1]` smooth, `χ=1` on `(-∞,1/4]`, `0` on `[1,∞)` (`Real.smoothTransition`). `|∂̄_z d(z,λ)²| = d(z,λ)|c(z,λ)|/N² ≤ d/N²`, because `∂̄_z d² = (z-λ)(1+zλ̄)/((1+|λ|²)N⁴)`.
**`exists_smooth_interpolant`**: `r = ε/(2√n)`; `f₀(z) = ∑_λ χ(d(z,λ)²/r²) v_λ (1+zλ̄)ⁿ/(1+|λ|²)ⁿ`. The discs `D(λ,r)` are disjoint, so at each point there is at most one term; `v'_λ = v_λ/(1+|λ|²)^{n/2}`:
* `f₀(λ)=v_λ`, holomorphic near each `λ`, `∂̄f₀ = 0` unless `r/2 ≤ d(z,λ) ≤ r` for some `λ`;
* `|f₀|²N^{-2n} ≤ |v'_λ|²` on `D(λ,r)`: `∫|f₀|²N^{-2n}dS ≤ r²∑|v'|² = (ε²/4n)∑|v'|²`;
* `|∂̄f₀| ≤ ‖χ'‖ r⁻²·r/N²·|v'_λ|Nⁿ`: `∫N⁴|∂̄f₀|²N^{-2n}dS ≤ ‖χ'‖²∑|v'|²`.

## Interpolation (`exists_solves_of_discrepancy_le`)
`discrepancy n Λ (R/√n) ≤ q < 1`, `Λ` separated with `ε`. `σ = R²/n ≤ 1/2`, `a = θσ`, `θ<1` with `2q/(1+θ) =: q' < 1`. `ψ = (n+2)log N² - V` on `Ω = ℂ∖Λ`, `C²`.
`N⁴ddbar ψ = n+2-∑_λ k(d²) ≥ n+2-(2/(σ+a))#(Λ∩D(z,√σ)) ≥ n+2-q'(n+1) ≥ (1-q')n`.
`g = ∂̄f₀`. `exists_isWeakDbarSol_setLIntegral_le` with the lower bound `L(z) = (1-q')n/N⁴` of `ddbar ψ`: `∂̄U=g` on `Ω`, `∫|U|²e^{V}N^{-2n-4} ≤ ((1-q')n)⁻¹∫|g|²N⁴e^{V}N^{-2n-4}`. On the support of `g`: `V ≤ K log(2σ/(r/2)²) = K log(32R²/ε²)`, `K = card_disc_le` with `T=R²` (if that logarithm is negative, `V=0`: use `max`; `potential_le_of_far`, in `Weight`). So the right side is `≤ (C/n)∑|v'|²`; and `V≥0`.
`f = f₀-U` is a weak solution of `∂̄f=0` on `Ω`: a.e. equal to a holomorphic function `H` (`IsWeakDbarSol.exists_differentiableOn_ae_eq`). Near `λ`, `v_λ`-term is holomorphic (`g=0`), so `U = f₀-H` is a.e. holomorphic in a punctured disc and `∫|U|²/d(z,λ)² < ∞` (`e^{V} ≥ c/d²`): the singularity is removable (`L²`) and the value is `0`. In Lean: the function `(f₀-H)/(z-λ)` is holomorphic and `L²` in the punctured disc, so its singularity is removable; see `MR1340337/BerndtssonOrtegaCerda/Plane/Interpolation.lean`. So `H` extends to an entire function with `H(λ)=v_λ`, and `∫|H|²N^{-2n-4}dm ≤ 2∫(|f₀|²+|U|²)… ≤ (C/n)∑|v'|²`: a polynomial of degree `≤n` (`exists_polynomial_of_integrableOn` with `t=n+1`, in `EntireGrowth`, taken from `MR2956927/WeightedFekete/Projection.lean`).
**`isInterpolatingAt_of_upperDensity_lt_one`**: some `R` with `discrepancy ≤ q < 1` for all `n≥n₀`. The family `Z'n = Z n` for `n≥n₀`, `∅` for `n<n₀`, satisfies the reformulation, so it is interpolating (`isInterpolating_iff_solves`).

## Sampling (`exists_isSamplingAt_of_le_lowerDiscrepancy`)
`q ≤ lowerDiscrepancy n Λ (R/√n)`, `q>1`. `a = R²/n`, `σ = τa`; `τ>1`, `0<s<1` with `2sq/(1+τ) =: q' > 1` (in Lean `τ = q`, `s = (3q+1)/(4q)`). The condition on `n` is `n ≥ 2τR²`: it gives `σ ≤ 1/2`, and `a ≤ 1`, which is needed for `S(D(z,√a)) = a`. `ψ = sV - n log N²` on `Ω=ℂ∖Λ`:
`N⁴ddbar ψ = s∑k(d²)-n ≥ s(2/(σ+a))#(Λ∩D(z,√a))-n ≥ q'(n+1)-n ≥ (q'-1)n`.
The two cut-offs and their errors are in `SamplingCutoffs`.
**Basic estimate** (`integral_ddbar_mul_norm_sq_mul_exp_le`): for `γ ∈ C²` with compact support in `Ω`: `(q'-1)n∫|γ|²N⁻⁴e^ψ dm ≤ ∫|∂̄γ|²e^ψdm`.
Let `p` have degree `≤n`, `f₀` the smooth interpolant of `v_λ=p(λ)`, `H=p-f₀`: smooth, `H(λ)=0`, `|H|²N^{-2n}` bounded, `∂̄H=-∂̄f₀`. `γ = X_L Y_ρ H`:
* `Y_ρ(z) = 1-∑_λχ(d(z,λ)²/ρ²)`, `ρ→0`. `∫|H|²|∂̄Y_ρ|²e^ψdm → 0`: near `λ`, `|H|² ≤ C d²`, `e^{sV} ≤ C d^{-2s}`, `|∂̄Y_ρ|² ≤ Cρ⁻²` on a set of measure `≤ Cρ²`; total `Cρ^{2-2s}`.
* `X_L(z) = χ(log(1+|z|²)/L)`, `L→∞` (at infinity the cut-off must be logarithmic: `|H|²e^ψ` is only bounded). `|∂̄X_L| ≤ C|z|/(L N²)`, `∫|∂̄X_L|²dm ≤ (C/L²)∫_{log(1+|z|²)≤L}|z|²N⁻⁴dm ≤ Cπ/L`.
Limits (Fatou or monotone convergence on the left; `|∂̄γ|² ≤ (1+κ)|∂̄H|²+C_κ|H|²|∂̄(XY)|²`, or simply factor 2): `(q'-1)n∫|H|²N^{-2n}e^{sV}dS ≤ 2∫N⁴|∂̄f₀|²N^{-2n}e^{sV}dS ≤ 2e^{sM}‖χ'‖²∑|v'|²`, where `M` is the bound of `V` on the support of `∂̄f₀`. It is not the constant of the interpolation: here `σ = τR²/n`, so `K` is `card_disc_le` with `T = τR²` and `M = K·max(0, log(32τR²/ε²))` (`potential_le_of_far` with radius `√τ R`). `V≥0`; so `∫|H|²N^{-2n}dS ≤ (C/n)∑|p'(λ)|²`, and the same for `f₀`: `‖p‖² ≤ (C/n)∑_λ|p(λ)|²N(λ)^{-2n}`.
The left inequality of Definition 1.1 is Bessel's (`exists_isBesselAt_of_separated`).
