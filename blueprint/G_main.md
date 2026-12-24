# G. Proposition 2.2 and Theorem 2.1 — `Main`
**`proposition2_2_interpolation_weak`** (p. 377–378). `D=n+1`, `κ_z = Φₙ(z)/√(n+1)`, `A=(n+1)/(Cn) ≥ 1/C` (`isInterpolatingAt_iff`, `∑a_wc(·,w)ⁿ` is the function of `∑a_wΦₙ(w)/(n+1)`). `exists_plan_of_riesz` with index type `Λ`: `g`, `q`. Plan `ρ = m⁻¹∑δ_z × w_z dS`, `w_z(y) = ⟨g_z,Φy⟩⟨Φy,κ_z⟩`, `m=#Λ`. `∫w_z = ⟨g_z,κ_z⟩ = 1` (`integral_eq`). Marginals: `m⁻¹∑δ_z` and `β = m⁻¹q dS`; `β` is a probability (`∫q = ∑1 = m`), `mβ = q dS ≤ (n+1)dS`. `wasserstein_chord_le_of_plan`, then `sum_integral_cost_le` with `d=chord`: each term `∫d²|⟨Φy,Φz⟩|²/(n+1) = (n+1)∫|c|^{2n}d² = 1/(n+2)` (formula (2.3)). So `W ≤ m⁻¹√(m/A)√(m/(n+2)) ≤ √(C/(n+2))`. (The paper forgets the factor `‖g_j‖² ≤ C`.)
**`proposition2_2_sampling_weak`** (p. 379). Lower frame bound of `(κ_z)`: `A = n/(C(n+1))`. Sum of the left inequality over an orthonormal basis: `C⁻¹/n·m(n+1) ≤ n+1`, so `m ≤ Cn`; also `C ≥ 1`. `exists_plan_of_frame`: `g,c`. Marginals `(n+1)⁻¹∑c_zδ_z` and `dS`. `W ≤ (n+1)⁻¹√(m/A)√(m/(n+2)) = (n+1)⁻¹m√(C(n+1)/n)/√(n+2) ≤ C^{3/2}/√(n+2) ≤ C²/√(n+2)`. Extend `c` by `0` outside `Λ`.
To avoid repeating the estimate, prove first both statements from the frame/Riesz inequalities alone, with free constants (level `N`, Riesz bound `A`): they are used again below at another level.
**Strict forms** (Section 2.1). Interpolation: `ε` from `exists_riesz_shift` with `l=1/C`, `B=2C`; `k=⌊εn⌋`, `N=n-k`. The points are a Riesz sequence in `H_N` with bound `1/(4C)`: the weak argument at level `N` gives `mβ ≤ (N+1)dS`, `W ≤ √(4C/(N+2)) ≤ √(8C/n)` (`N ≥ n/2`). `N+1 ≤ n-εn+2 ≤ (1-δ)(n+1)` with `δ=ε/2` for `n ≥ n₀ = ⌈4/ε⌉`. Sampling: `N=n+k`: `α = (N+1)⁻¹∑⟨g_z,κ_z⟩δ_z`, `c_z = (n+1)/(N+1)·⟨g_z,κ_z⟩ ≤ (n+1)/(n+εn) ≤ 1-δ` with `δ = ε/4`, `n₀ ≥ 2/ε` (`ε ≤ 1/2`).
**Theorem 2.1** (p. 378–379). `liminfGE_of_chord`, `limsupLE_of_chord`; `f` Lipschitz and bounded. Interpolation: generations with `Z n = ∅` give `0`. Otherwise `∫f dμₙ = (m/n)∫f dαₙ ≤ (m/n)(∫f dβₙ + L W) ≤ ((1-δ)(n+1)/n)∫f dS + ((n+1)/n)L C'/√n`. Sampling: `μₙ ≥ ((n+1)/n)(1-δ)⁻¹αₙ ≥ (1+δ)αₙ` and `∫f dS ≤ ∫f dαₙ + L W`.
**`not_isSampling_and_isInterpolating`**: from the strict forms, for `n` large: `m ≤ (1-δ)(n+1) < n+1 ≤ m` (total masses in `mβ ≤ (1-δ)(n+1)dS`; `Z n ≠ ∅` by sampling). The paper quotes it from [16].

## Implementation notes

* The estimates from the inequalities of the kernels alone are `transport_of_frame` and
  `transport_of_riesz`; both give the bound `(m / (N + 1)) √(A⁻¹ / (N + 2))` or
  `√(A⁻¹ / (N + 2))`. The frame one takes the inequality for sections, the Riesz one the
  inequality for combinations of `coh z w ^ N`, the forms of `exists_frame_shift` and
  `exists_riesz_shift`.
* For interpolation, `A = 1 / C` is used also at the first level (`(n + 1) / (C n) ≥ 1 / C`).
* In the sampling half of Theorem 2.1 the factor `(n + 1) / n` is not needed: `αₙ ≤ (1 - δ) μₙ`
  and the limit inferior is at least `(1 - δ)⁻¹ dS = (1 + δ / (1 - δ)) dS`. The symmetry of the
  chordal `wasserstein` is `wasserstein_comm`, in `Transport`.
