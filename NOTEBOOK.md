# Notebook: mistakes, clarifications and simplifications (MR3887776)

J. Ortega-Cerdà, *Sampling and interpolating sequences in finite dimensional spaces*, European Congress of Mathematics (2018), 373–387. Pages and numbers of the proceedings.

## Errata
- **E-01, p. 375, Definitions 1.1, 1.2, 3.1.** The factor `1/n` has no meaning for `n = 0`, while the filtration starts at `n = 0`. Read them for `n ≥ 1` (or put `n + 1` in place of `n`). The same for `μ_n = (1/n)∑δ_z` in Theorem 2.1.
- **E-02, p. 377, Proposition 2.2.** The strict forms (`δ > 0`) are false for a finite number of generations; they hold for `n ≥ n₀`. Interpolation: `β_n` is a probability, so `m_nβ_n ≤ (1-δ)(n+1)dS` forces `m_n ≤ (1-δ)(n+1)`, but one generation can have `m_n = n+1` points (any `n+1` different points are interpolating for `H_n` with some constant, and this changes nothing in the other generations). Sampling: `c_z ≤ 1-δ` forces `#𝒵(n) ≥ (n+1)/(1-δ)`, and `n+1` points can be sampling for one `n`. With `δ = 0` the statement holds for all `n ≥ 1`. Theorem 2.1 is not affected.
- **E-03, p. 378.** In the estimate of `W²(α_n,β_n)` after "by Cauchy–Schwarz" the factor `∫|g_j|²(1+|y|²)^{-n}dS ≤ C` is missing, here and in the following displays up to (2.3), which should be `W² ≤ C/(n+2)`. (In the sampling case the paper has the `C`.)
- **E-04, p. 380.** In the definition of `D⁺(𝒵)` the two upper limits are in the wrong order. For fixed `n` and `R > √n` the disc `D(z,R/√n)` is the whole sphere, so the printed expression is `limsup #𝒵(n)/(n+1)`. It should be `limsup_{R→∞} limsup_{n→∞}`, as in Proposition 2.4.
- **E-05, p. 381, proof of Proposition 2.4.** The disc `D̃_n` of radius `(1+0.5ε)R/√n` is too large: `(1+0.5ε)² = 1+ε+0.25ε² > 1+ε`, so the lower bound of `ν(ℂ∖D̃_n)` does not follow. With `(1+0.25ε)R/√n` it does, for `ε ≤ 4`.
- **E-06, p. 381.** `ν` is a probability, so `ν(ℂ∖D̃_n) ≥ 0.5εR²` cannot hold for `R` large: the factor `1/#Λ_n` is missing, in this formula and in the next one. With E-05: `ν(ℂ∖D̃_n) ≥ 1-(1+0.25ε)²/(1+ε) ≥ ε/(4(1+ε))`, up to a factor `(n+1)/n` (E-07). In the next formula a factor of order `ε` is also missing: outside `D̃_n` the distance to `Λ_n` is only `≥ 0.25εR/√n` (`0.5ε` with the printed radius). The integral is at least `c_εR/√n`, with `c_ε` of order `ε²`, which is enough.
- **E-07, p. 381.** `S(D(z,ρ)) = ρ²`, so `(n+1)S(D̃_n)` is `((n+1)/n)(…)²R²`: the factor `(n+1)/n` is missing in the bound of `ν(D̃_n)`. Harmless for `n` large.
- **E-08, p. 382.** In the definition of `μ`: `#(𝒵(n) ∩ D(y,R/√n))`, not `∪`.
- **E-09, p. 382 and 383.** In Definition 3.2 and in the identity for the roots of unity `a_j` must be inside the sum: `|∑_j a_j(…)|²`; and the left side of the identity is `2π∑|a_j|²` (printed `a_n`).
- **E-10, p. 384, (3.1).** The inequality needs a constant that depends on the family: `≤ C/(n+1) ∬ …`.
- **E-11, p. 385.** In the third line of the computation of `Tr(T_f∘T_{f̄})` the first conjugate kernel is `K(x,y)`, not `K(y,w)`.
- **E-12, p. 385.** Notation: `T²_{|z|}` stands for `T_{|z|²}` (twice; on the circle both are the identity), and the traces in the last display are for `f = z`.
- **E-13, p. 383–384.** `K_n(x,y) = (1-(x̄y)^{n+1})/(1-x̄y)` is the kernel at `x` as a function of `y`; with this convention `g_λ` has to be conjugated in `ρ_n` and in `β_n`. (In `σ_n` it changes nothing: `⟨g_λ,κ_λ⟩` is real by Lemma 2.3.) (On p. 376 the kernel is holomorphic in the first variable.)
- **E-14, p. 384.** `T_φ(x) = ∫K(x,y)φ(y)f(y)` should be `T_φ(f)(x) = …`.
- **E-15, p. 375, 377.** In Section 1 the generation `𝒵(n)` has `m_n+1` points (`j = 0,…,m_n`; on p. 375 also `j = 1,…,m_n`), in Section 2 `m_n = #𝒵(n)`.
- **E-16, p. 377, 379.** `μ_n` is defined with `1/n` in Theorem 2.1 and with `1/(n+1)` on p. 379. The limits are the same.
- **E-17.** Misprints: p. 374 and 386 "Gröchening" (Gröchenig), "Steeger" (Steger), p. 374 "bandwith"; p. 376 "linear transformations" (linear fractional); p. 377 "where now the infimum is now taken"; p. 378 "Cauchy–Schwartz"; p. 382 "an strict inequality"; p. 383 a parenthesis that is not closed ("(the complex one in `H_n` and this one in `H_𝕋`"), and `λ ∈ S_n` for `λ ∈ 𝒵(n)`; p. 375 "set of uniqueness" (sets); p. 381 `dν = (1/#Λ_n)h_n(x)dS(z)` (`dS(x)`) and `|D(z,R/√n)|` for `S(D(z,R/√n))`; p. 382 "a la Hormander" (Hörmander); p. 385 "readibility"; p. 377 "interpolation.."; p. 384 `∫_T` for `∫_𝕋`.
- **E-18, p. 382, Definitions 3.1 and 3.2.** "there is a constant `C > 0` such that, for each `n`" is missing (as in Definitions 1.1 and 1.2).
- **E-19, p. 383.** In "`|z_i-z_j| ≥ δ/n` for all `z_i,z_j ∈ 𝒵(n)`", `z_i ≠ z_j` is missing.
- **E-20, p. 384.** In the bound of `I²` the measure `dν(x)` is missing.
- **E-21, p. 381, "In the other direction".** If the density is smaller than one, there is `R` such that the inequality holds for all `n ≥ n₀`, not for all `n` (the same as in E-02). And "if `Λ` is separated" should be "if `𝒵` is separated"; the separation is not needed here.
- **E-22, p. 378.** In "the Proposition implies the theorem" the last inequality needs `h ≥ 0`.

## Clarifications
- **C-01, p. 376.** The reduction to separated families is quoted from Seip. It is proved here: interpolating families are separated, and sampling families contain a separated sampling family. The formalized theorems do not need the hypothesis of separation: the Bessel inequality, which is part of both definitions, is enough.
- **C-02, p. 375.** The reformulation of the interpolation property has only one inequality. The other one (the upper inequality of Definition 1.2) follows because the property implies separation. Proved here.
- **C-03, Theorem 2.1.** `liminf μ_n ≥ (1+δ)dS` means `liminf ∫h dμ_n ≥ (1+δ)∫h dS` for every continuous `h ≥ 0`; for `limsup`, for every bounded continuous `h ≥ 0` on `ℂ` (no condition at infinity is needed).
- **C-04, Proposition 3.4.** The proof computes the traces one by one, and they are finite only if `∬|f(y)|²|K(x,y)|² < ∞`; for `f = 1` this says `dim H < ∞`. The formalized statement is for `H` of finite dimension, the case that is used. It is also understood that `H` is a subspace of `L²` with its norm.
- **C-05, Theorem 3.3.** The separation of the points is used in the paper only for (3.1). The Bessel inequality, which is part of both definitions, gives it; so the theorem holds without this hypothesis.
- **C-06, p. 385, interpolation on the circle.** With the argument of the paper the bound is `W ≤ C/√m_n`, which is enough for the theorem.
- **C-07, p. 379, sampling.** The estimate also uses `m_n ≤ Cn`, which follows from the left inequality of Definition 1.1.
- **C-08.** In the formalization `𝒵(n)` is a finite set: there are no repeated points, and it can be empty.
- **C-09, Proposition 2.4.** The family is said to be in `Ĉ`, but the definitions are for points of `ℂ`; the formalization has points of `ℂ`.
- **C-10, end of Section 2.1.** The density conditions are for `n → ∞`, so they can give interpolation or sampling only for the generations `n ≥ n₀`. Lower density, not defined in the paper: `D⁻(𝒵) = liminf_{R→∞} liminf_{n→∞} inf_z #(𝒵(n)∩D(z,R/√n))/((n+1)S(D(z,R/√n)))`. The sufficiency is quoted from [16]; the necessity of `D⁻(𝒵) > 1` for sampling is not in the paper and is not formalized; both proofs are written in `blueprint/J_sufficiency.md`.

- **C-11, p. 382.** In `𝒵((1±ε)n)` an integer part is understood: `𝒵(⌊(1+ε)n⌋)` and `𝒵(⌈(1-ε)n⌉)` in the formalization.
- **C-12, (2.2).** It is stated for every metric space. It is proved here for compact metric spaces and for `ℂ` with the chordal distance, the cases that are used.

## Changes in the proofs
- **P-01, Section 2.1.** That `𝒵((1±ε)n)` is still interpolating or sampling is quoted from [11], where it is proved with weak limits of the families (Beurling's method). The proof here is different and stays in the spaces `H_n`: localization with the windows `|c(z,w)|^{2m}c(z,w)^k`, `c(z,w) = (1+zw̄)/(√(1+|z|²)√(1+|w|²))`, `m = θn`, `k = εn`, an average over `w`, and Schur's test. It gives explicit constants and all `n` at once (`blueprint/F_strict.md`).
- **P-02, Proposition 2.4.** Proved directly, not by contradiction, from the strict form of Proposition 2.2. The result is `≤ 1-δ` for all large `R`. With the weak form one gets only `limsup_R limsup_n ≤ 1`, which is less than the statement of the paper (`≤ 1` for each large `R`).

## Simplifications
- **S-01, p. 384.** `|λ-x||K_n(λ,x)| = |1-(λ̄x)^{n+1}| ≤ 2`, so `∫|λ-x|²|K_n(λ,x)|²dν = 2` for each `λ` and `W² ≲ 1/n` follows at once, for sampling and for interpolation, without (3.1) and Proposition 3.4. The paper mentions the possibility and prefers the general argument; the formalized proof is the one of the paper.
