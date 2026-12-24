# H. Density — `Density`
`ρ = R/√n`, `n ≥ R²`: `S(D(z,ρ)) = R²/n`.
**`proposition2_4_strict`** (p. 381; the argument of the paper, with the strict form of Proposition 2.2 and constants instead of a contradiction). `Λ'=Z n∩D(z,ρ)`, `m'=#Λ'`; a subset of an interpolating set is interpolating with the same constant (extend `a` by `0`), so `exists_transport_of_isInterpolatingAt` gives `δ,C'` for all `z` at once. If `m'≥1`: `ν=β`, the paper takes `f(x) = d(x,Λ')`. It is simpler to take `g(x) = min(ηρ, (1+η)ρ-d(x,z))⁺`, 1-Lipschitz for `chord`, equal to `ηρ` on `D(z,ρ) ⊇ Λ'` and to `0` outside `D̃ = D(z,(1+η)ρ)` (it uses `lintegral_le_add_wasserstein_chord` in the direction in which it is stated). Then `ηρ = ∫g dα ≤ ηρ·β(D̃)+C'/√n`, so `β(D̃) ≥ 1-C'/(ηR)` and `m'(1-C'/(ηR)) ≤ m'β(D̃) ≤ (1-δ)(n+1)(1+η)²ρ²`, for `(1+η)²R² ≤ n`. Divide: `discrepancy ≤ (1-δ)(1+η)²/(1-C'/(ηR))`. `η = δ/8`, `R₀ = 64C'/δ²` give `≤ 1-δ/4`. No rotation to `z=0` is needed.
`proposition2_4`, `upperDensity_lt_one`: consequences (`limsup` over `R→∞`).
**`exists_transport_of_discs`** (p. 381–382). Plan `ρ = m⁻¹∑δ_z×(1_{D(z,ρ)}(y)/S(D(z,ρ)))dS`; second marginal `dμ = m⁻¹#(Λ∩D(y,ρ))/ρ² dS(y)` (symmetry of `d`; if `R/√n > 1` the discs are the whole plane, `S = 1`, and the same plan works; the paper prints `∪` for `∩`); the density hypothesis at `y`. A positive plan: definition of `wasserstein`, cost `≤ ρ`.
**`exists_transport_of_upperDensity_lt_one`**: `limsup_R limsup_n < q < 1`: some `R>0` with `limsup_n < q`, so for `n ≥ n₀` (and `n ≥ R²`) `discrepancy n (Z n) ρ < q = 1-δ`.

## Implementation notes

* The proofs are those of the review `rv2`. The test function of `proposition2_4_strict` is
  `min(ηρ, (1 + η)ρ - d(·, z))⁺`, as above.
* `exists_transport_of_discs` assumes `1 ≤ n` and no bound `R ≤ √n`.
