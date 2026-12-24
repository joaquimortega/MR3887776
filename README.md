# Formalization of Ortega-Cerdà, *Sampling and interpolating sequences in finite dimensional spaces* (2018)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Sampling and interpolating sequences in finite dimensional spaces*, European Congress of Mathematics (2018), 373–387. MR3887776.

Page numbers are those of the proceedings. The formalization was directed by the author.

`H_n` is the space of the polynomials of degree at most `n` with the norm `∫ |p(z)|² (1+|z|²)⁻ⁿ dS(z)`, where `dS` is the normalized area of the sphere in the stereographic coordinate. A family of finite sets `𝒵(n) ⊂ ℂ` is sampling if the norm of `p ∈ H_n` is comparable to the discrete norm on `𝒵(n)`, and interpolating if the normalized kernels at the points of `𝒵(n)` are a Riesz sequence, with constants that do not depend on `n`.
The paper proves necessary density conditions for these families with complex transport plans and the Kantorovich–Wasserstein distance `W`, and does the same for polynomials on the circle.

## What is proved

All the results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `SamplingPolynomials`.

| Paper | Lean | File |
|---|---|---|
| Theorem 2.1: `liminf μ_n ≥ (1+δ)dS` for sampling, `limsup μ_n ≤ (1-δ)dS` for interpolating families | `theorem2_1_sampling`, `theorem2_1_interpolation` | `Main.lean` |
| Proposition 2.2 with `δ = 0`, for all `n ≥ 1` | `proposition2_2_interpolation_weak`, `proposition2_2_sampling_weak` | `Main.lean` |
| Proposition 2.2 with `δ > 0`, for `n ≥ n₀` | `proposition2_2_interpolation`, `proposition2_2_sampling` | `Main.lean` |
| Lemma 2.3: `⟨xₙ, yₙ⟩ ∈ [0,1]` for a frame and its dual frame; existence of the frame operator | `lemma2_3`, `IsFrame.exists_isFrameOperator` | `Frames.lean` |
| Proposition 2.4, also with a strict inequality; `D⁺(𝒵) < 1` | `proposition2_4`, `proposition2_4_strict`, `IsInterpolating.upperDensity_lt_one` | `Density.lean` |
| The other direction, p. 381–382 | `exists_transport_of_discs`, `exists_transport_of_upperDensity_lt_one` | `Density.lean` |
| p. 383: the roots of unity are sampling and interpolating for `H_𝕋`; no family is both for `H_n` | `rootsFamily_isSampling_and_isInterpolating` (with `sum_rootsFamily`, `integral_rootsFamily`), `not_isSampling_and_isInterpolating` | `Circle.lean`, `Main.lean` |
| Theorem 3.3 | `theorem3_3_sampling`, `theorem3_3_interpolation` | `Circle.lean` |
| (3.1), from Bessel's inequality in place of the separation; its right side, computed with Proposition 3.4 (p. 385) | `sum_integral_le_integral_offDiagonal`, `integral_offDiagonal_circle` | `Circle.lean` |
| Proposition 3.4: `∬ \|f(x)-f(y)\|²\|K(x,y)\|² = Tr(2T_{\|f\|²} - T_fT_{f̄} - T_{f̄}T_f)`, `dim H < ∞` | `proposition3_4` | `Toeplitz.lean` |
| Section 1: number of points; reformulation of the interpolation property | `IsSamplingAt.le_card`, `IsInterpolatingAt.card_le`, `isInterpolating_iff_solves` | `Sections.lean`, `Counting.lean` |
| Section 2: the kernels, (2.1), the rotations | `scalarProduct_bergmanKernel`, `scalarProduct_normalizedKernel`, `norm_bergmanKernel_div`, `chord_mobius`, `measurePreserving_mobius`, `lintegral_comp_chord`, `sphereMeasure_chordDisc` | `Sections.lean`, `Chordal.lean` |
| (2.2) and the duality of Kantorovich and Rubinstein, for compact metric spaces and for `ℂ` with the chordal distance | `wasserstein_eq_complexWasserstein`, `wasserstein_eq_iSup`, `wasserstein_chord_eq_complexWasserstein`, `wasserstein_chord_eq_iSup` | `Transport.lean` |

The results that the paper quotes from other papers are proved too:

| Quoted result | Lean | File |
|---|---|---|
| p. 376: the two forms of separation; interpolating families are separated; a sampling family contains a separated one (Seip) | `isUniformlySeparated_iff`, `IsInterpolating.isUniformlySeparated`, `IsSampling.exists_separated` | `Counting.lean`, `Separation.lean` |
| Section 2.1: `𝒵((1+ε)n)` is interpolating and `𝒵((1-ε)n)` is sampling, with integer parts (Gröchenig, Ortega-Cerdà, Romero) | `IsInterpolating.exists_shift`, `IsSampling.exists_shift` | `Strict.lean` |
| Section 2.1: the strict density conditions are sufficient, for `n ≥ n₀` (Lev, Ortega-Cerdà) | `isInterpolatingAt_of_upperDensity_lt_one`, `isSamplingAt_of_one_lt_lowerDensity` | `SufficiencyInterpolation.lean`, `SufficiencySampling.lean` |

Not formalized: the history of the problem in the Introduction, and what the paper says about other spaces (line bundles on complex manifolds, algebraic varieties, the characterization of the families that are sampling and interpolating for `H_𝕋`). The paper does not define the lower density `D⁻`, and does not say that `D⁻(𝒵) > 1` is necessary for sampling; this is not formalized.

## Statements

- The definitions are in [`SamplingPolynomials/Defs.lean`](SamplingPolynomials/Defs.lean) and use only Mathlib.
- `𝒵` is a function `ℕ → Finset ℂ`; a generation may be empty. The definitions are for `n ≥ 1`, because of the factor `1/n`.
- The separation of the points is not a hypothesis in Theorems 2.1 and 3.3 and in Propositions 2.2 and 2.4: it is not needed. It is one in the sufficiency of the density conditions.
- `liminf μ_n ≥ μ` means `liminf ∫h dμ_n ≥ ∫h dμ` for every continuous `h ≥ 0`; for `limsup`, for every bounded continuous `h ≥ 0`.
- In `D⁺(𝒵)` the limit in `n` is taken first. The paper prints the opposite order, which does not give the density.

[`NOTEBOOK.md`](NOTEBOOK.md) lists the errors of the paper. The most important ones: Proposition 2.2 with `δ > 0` is true only for `n ≥ n₀`; the order of the limits in `D⁺`; the constants in the proof of Proposition 2.4.

**Differences in the proofs.** The strict inequalities (Section 2.1) are proved with a localization argument inside `H_n`, not with weak limits of the families. The rest follows the paper; see `NOTEBOOK.md`.

## Repository

| Path | Content |
|---|---|
| `SamplingPolynomials/` | the formalization |
| `SamplingPolynomialsChallenge.lean`, `SamplingPolynomialsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `VENDORED.md` | lemmas copied from other formalizations of the same author |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 43 main theorems. `SamplingPolynomialsChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems are `propext`, `Classical.choice` and `Quot.sound`.
- `SamplingPolynomials/` has 21 files and about 10100 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it). Because of this library the project can be built only with access to it; `SamplingPolynomialsChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build SamplingPolynomials
```
