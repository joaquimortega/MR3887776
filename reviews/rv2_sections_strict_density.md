# Review rv2: Defs, Sections, Counting, Strict, Main, Density

Read: `literature/2018ECM.pdf` p. 374–383 (page images), `NOTEBOOK.md`, blueprint A–H, the six Lean modules.
Methods: every inequality of D–H redone by hand; numerics (`scratch/num.py`); Lean proofs in `scratch/`.
**No statement is false, there are no blockers.** The statements can be frozen as they are; the changes proposed below only weaken hypotheses or improve constants.

| Module | Verdict |
|---|---|
| `Defs` | accept (faithful; junk values harmless) |
| `Sections` | accept; optional findings 4, 5 |
| `Counting` | accept the statements; the document needs finding 1; optional 3 |
| `Strict` | accept; the new proof is correct, both shift theorems are proved in Lean from the earlier statements |
| `Main` | accept; optional finding 2; document 7 |
| `Density` | accept; optional finding 6; document 8 |
| `NOTEBOOK.md`, p. 375–382 | all the entries are right; findings 9–12 are missing |

## Findings
1. **major, document only — `IsSampling.exists_separated` (E).** The sketch uses `sum_error_le` with `j = n-1`, whose hypothesis `n ≤ 2j` fails for `n = 1`. The remark "`n=1` needs `|c|^0`: fine" does not solve it, since the lemma does not apply. Repair: `Z' 1 = Z 1` (a finite set is separated with some constant, and one generation does not matter), and the argument for `n ≥ 2`. The rest of the sketch can be completed; details below, and a complete Lean proof in `scratch/Separated.lean`. The statement is right.
2. **minor — `proposition2_2_interpolation`.** `hne` (all generations nonempty) is stronger than needed and excludes interpolating families with some empty generation. Proposal: delete `hne` and write `∀ n ≥ n₀, (Z n).Nonempty → ∃ β …`, as in `exists_transport_of_upperDensity_lt_one`. `exists_transport_of_isInterpolatingAt` gives this directly.
3. **minor — `IsBesselAt.of_le`.** The document proves `4 * B`; the statement has `16 * B`. Proposal: `IsBesselAt (4 * B) m Λ` (proved in `scratch/Bessel.lean`). With `16 * B` it is true too (`B ≥ 0` follows from the hypothesis).
4. **minor — `IsInterpolatingAt.card_le`.** `hC` and `hn` are not needed: if `Λ ≠ ∅`, the upper inequality for one kernel gives `1/(n+1) ≤ C/n`, so `C > 0` and `n ≥ 1` (`n = 0` gives `C/0 = 0`); if `Λ = ∅` it is trivial. They are natural hypotheses, so keeping them is acceptable. The same for `hn` in the two `isBesselAt`, and for `hC` in `IsSamplingAt.isBesselAt`. In `IsInterpolatingAt.isBesselAt`, `hC` is needed (`Λ = ∅`, `C < 0`).
5. **minor — `IsSamplingAt.le_card`.** No condition on `C`, `n`: correct. For `n = 0` the hypothesis is false (`p = 1`).
6. **minor — `exists_transport_of_discs`.** `hRn : R ≤ √n` can be replaced by `1 ≤ n`: if `R/√n > 1` the discs are the whole plane, `S = 1`, and the same plan works. `n ≥ 1` cannot be dropped: for `n = 0` the radius is `R/0 = 0`, the hypothesis is `0 ≤ 0` and the conclusion `W = 0` is false. Keeping `hRn` is acceptable (the paper has `R` fixed and `n` large).
7. **minor, document (G).** The strict sampling form says "`≤ 1-δ` for `n` large" without `δ`. Take `δ = ε/4`, `n₀ ≥ 2/ε`: `(n+1)/(N+1) ≤ (n+1)/(n(1+ε))`, and `n(1+ε)(1-ε/4) = n(1+3ε/4-ε²/4) ≥ n(1+ε/2) ≥ n+1` for `ε ≤ 1/2`. Also `A = l(n+1)/(16(N+1))`, `l = 1/(2C)`, `m ≤ Cn`, `(N+1)/(n+1) ≤ 3/2`, so `W ≤ m/(N+1)·A^{-1/2}(N+2)^{-1/2} ≤ C√(48C)/√n`.
8. **minor, document (H).** With `f = d(·,Λ')` one needs `∫f dβ ≤ ∫f dα + W(α,β)`, while `lintegral_le_add_wasserstein_chord` gives `∫f dα ≤ ∫f dβ + L·W(α,β)`, and there is no lemma of symmetry of `wasserstein`. Either use `1 - f` or the duality `wasserstein_chord_eq_iSup` (symmetric because of `|·|`). A simpler test function: `g(x) = min(ηρ, (1+η)ρ - d(x,z))⁺`, equal to `ηρ` on `D(z,ρ)`, zero outside `D̃`; then `ηρ ≤ ηρ·β(D̃) + C'/√n` directly. Explicit constants that work: `η = δ/8`, `R₀ = 64C'/δ²`, final density `1-δ/4`.
9. **minor, notebook — E-06.** The last display of the proof has one more mistake: outside `D̃_n` the distance to `Λ_n` is only `≥ 0.5εR/√n`, so even with the printed bound of `ν(ℂ∖D̃_n)` the result is `0.25ε²R³/√n`, not `0.5εR³/√n`. Add it.
10. **minor, notebook — E-01.** `μ_n = (1/n)∑δ_z` of Theorem 2.1 has the same problem at `n = 0` (irrelevant for the limits).
11. **minor, notebook — E-17.** Add: p. 381 `dν = (1/#Λ_n) h_n(x) dS(z)` (`dS(x)`), `|D(z,R/√n)|` for `S(D(z,R/√n))`; p. 375 "families that are set of uniqueness" (sets); p. 383 the parenthesis "(the complex one in H_n and this one in H_𝕋" is not closed.
12. **minor, notebook — clarifications.** (a) Proposition 2.4 says "family in `Ĉ`", while the definitions and all other statements have points of `ℂ`; the formalization has points of `ℂ`, and the supremum is over centres in `ℂ`. (b) The last paragraph of Section 2.1 (the strict density condition is sufficient) is quoted from [16] without proof and is not formalized: say it.

## Definitions
Compared one by one with p. 374–380: `sphereMeasure`, `normSq` (1.1), the kernels, `chord`, Definitions 1.1 and 1.2, the reformulation, separation, `W`, `W̃`, the density. All agree. Checked: `discrepancy` at radius `≤ 0` is `0/0 = 0`; at positive radius the denominator is positive and finite; generation `0` never enters. `LimsupLE` with bounded continuous functions on `ℂ` (not on `Ĉ`) is stronger than the paper and true. The hypothesis of separation is dropped everywhere, correctly (C-01). In `theorem2_1_*` nothing is said about `δ < 1`; harmless.

## F_strict.md, line by line
* **L1.** `|s^{2m}-t^{2m}| ≤ 2m|s-t|max^{2m-1} ≤ 2m|s-t|(s^m+t^m)` needs `2m-1 ≥ m`, i.e. `m ≥ 1`. `(2m+1)/(m+1) < 2` and `(2m+1)m/((m+1)(m+2)) < 2` give the constants `8m(A+1)`, `8/A`. Correct.
* **L2.** Correct (even with `3/2` in place of `2`).
* **Riesz.** `I-1 = (2m+1)∫[s^m(t^m-s^m)u^k + s^{2m}(u^k-1)]`, `u = c_{ij}c_{jw}c_{wi}`. The error is `512Bm(A+1)/(n+1) + 256Bk/(n+1) + 64B/A + 32Bk/(m+2) ≤ l/16+l/32+l/16+l/32 = 3l/16 < l/4`. The left factor `≥ 1/2` needs only `k ≤ 2m+1`. `n = 0` forces `k = 0`: trivial. Correct.
* **Frame.** `|D|² ≤ 3(…)`, `(2m+1)∫s^{2m}d(w,ζ)² = 1/(2m+2)`, `2/(n+1)·3(n+1)² = 6(n+1)`; sums `6B(n+1)η`, `6η`; final `4/(l(n+1))·6B(n+1)η + 2·6η = (24B/l+12)η`. Correct. Constants that work: `H = 24B/l+12`, `A = 1024H`, `θ = 1/(8192H(A+1))`, `ε = min(θ/(512H), 1/2)`.
* **Families.** Correct; final constants `8C` (interpolation) and `64C` (sampling). `ε = ε₀/(1+ε₀)` gives `k ≤ ε₀N` from `n ≤ (1+ε₀)N`.

## Details for `IsSampling.exists_separated`
`B` the Bessel constant (`= C`), `n ≥ 2`, `0 < η ≤ 1`, `Λ'` maximal `η/√n`-separated in `Λ` (induction on the finite set), `π : Λ → Λ'`, `d(z,πz) < η/√n`.
1. *Pointwise.* `ζ = πz`, `X(u) = |c(z,u)|^{n-1}+|c(ζ,u)|^{n-1}`: `|F(z)| ≤ |F(ζ)| + (n+1)√n η ∫ d(ζ,u)X(u)|F(u)|dS(u)`. (`|aⁿ-bⁿ| ≤ n|a-b|(|a|^{n-1}+|b|^{n-1})`, `|a-b| = d(z,ζ)d(ζ,u)`, `|b| ≤ |c(ζ,u)|`.)
2. *Cauchy–Schwarz* with the weight `X`: `∫X ≤ 16/(n+1)` (`integral_error_le`, `P=0`, `e=1`, `j=n-1`). With `d(ζ,u)² ≤ 2d(z,u)²+2/n` and
   `T(p) = ∫|c(p,u)|^{n-1}(2d(p,u)²+2/n)|F(u)|²dS(u)`: `|F(z)|² ≤ 2|F(ζ)|² + 32(n+1)nη²(T(z)+T(ζ))`.
3. *Sum of T.* `sum_error_le` with `P=2`, `e=2/n`, `j=n-1` (here `n ≥ 2`): `∑_{p∈Λ}T(p) ≤ B(128/(n+1)+16/n)∫|F|² ≤ (160B/(n+1))∫|F|²`.
4. *Multiplicity.* If `d(z,ζ)² ≤ 1/n`, then `|c(z,ζ)|^{2⌊n/2⌋} ≥ (1-1/n)^{⌊n/2⌋} ≥ 1-⌊n/2⌋/n ≥ 1/2` (Bernoulli). `sum_norm_coh_pow_le` with `l=⌊n/2⌋` gives `≤ 2B`, so at most `4B` points of `Λ` go to one `ζ` (this replaces `eB'`).
5. *Total.* `∑_Λ|F|² ≤ 8B∑_{Λ'}|F|² + Kη²n∫|F|²`, `K = 5120B(1+4B)`. With `∫|F|² ≤ (C/n)∑_Λ|F|²` and `η = 1/(1+2KC)`: `KCη² ≤ 1/2`, so `∑_Λ ≤ 16C∑_{Λ'}` and `∫|F|² ≤ (16C²/n)∑_{Λ'}|F|²`. New constant `max(C,16C²)`.
6. *Generations `n ≤ 1`*: `Z' n = Z n`. Separation constant `min(ε₁,η)`, `ε₁` the least distance in `Z 1` (or `1`).

## Numerics (`scratch/num.py`)
Quadrature exact for the moments (error `1e-14`). Largest quotient (left side)/(bound) on random points: L1 `0.10` (`m ≤ 30`, `A` from `0.01` to `100`); `norm_one_sub_triangle_le` `0.73`; `|I-1|/(Pd²+e)` `0.18`; `sum_norm_coh_pow_le` `1.00` and the same constant at lower levels `1.00` (both sharp); `sum_error_le` `0.31`; `of_le` with `4B` `0.25`; the pointwise, summed and integrated bounds of `E_w` `< 0.003` (`n ≤ 16`). No violation. The final shift theorems were not tested numerically: their `ε` is so small that `k ≥ 1` needs very large `n`.

## Scratch proofs
In `/data/lean/papers-lean/wt-MR3887776/rv2/scratch/` (gitignored), namespace `SamplingPolynomials.Rv2`. No file contains `sorry`, but all import the scaffold, so the proofs are relative to the statements named in the third column, which are still `sorry` there. Small helpers are repeated between files.

| File | Proves | Uses the unproved statements of |
|---|---|---|
| `Errors.lean` | `sum_error_le`, `integral_error_le`, `integral_abs_window_sub_le` (L1) | `Chordal`, `sum_norm_coh_pow_le` |
| `Bessel.lean` | `IsSamplingAt.isBesselAt`, `sum_norm_sq_le`, `sum_norm_coh_pow_le`, `of_le` with `4B`, `isUniformlySeparated_iff`, a Schur test | `Chordal`, `Sections` |
| `Separated.lean` | `IsSampling.exists_separated` | `Sections`, first part of `Counting` |
| `Riesz.lean` | `exists_riesz_shift` | L1, `sum_error_le`, `Sections` |
| `Frame.lean` | `exists_frame_shift`; the projection of a bounded function is a section | L1, `sum_error_le`, `integral_error_le`, `Sections` |
| `Families.lean` | `IsInterpolating.exists_shift`, `IsSampling.exists_shift` | the two shifts, `Counting` |
| `Consequences.lean` | `proposition2_2_interpolation`, `proposition2_2_sampling`, `not_isSampling_and_isInterpolating`, `proposition2_4`, `IsInterpolating.upperDensity_lt_one`, `exists_transport_of_upperDensity_lt_one` | the strict forms, `proposition2_4_strict`, `exists_transport_of_discs` |
| `Discs.lean` | **see below** | `Transport`, `exists_transport_of_isInterpolatingAt` |

Status on 24 December 2026, run again after the interruption: the first seven files compile (exit 0, no errors, no warnings).
`Discs.lean` contains `isInterpolatingAt_mono` (subsets), `pos_of_isInterpolatingAt` (finding 4), `exists_transport_of_discs` with `1 ≤ n` (finding 6), `card_disc_le` and `proposition2_4_strict`. **It does not compile at present**: one rewriting step fails in `exists_transport_of_discs` (after a replacement of deprecated names; the previous version of that proof compiled) and one in `card_disc_le` (`ofReal_measureReal`). It is to be used as a draft.

Checked only by hand, not in Lean: all of `Sections`; `IsInterpolatingAt.isBesselAt`, `exists_isBesselAt_of_separated`, `IsInterpolating.isUniformlySeparated`, `isInterpolating_iff_solves`; the weak and strict transport statements and Theorem 2.1 in `Main`.
