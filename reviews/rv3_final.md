# Review rv3: sufficiency of the density conditions, and last reading

Read: all the page images of `literature/2018ECM.pdf`; `Defs`, `WeightProfile`, `Weight`, `SufficiencyInterpolation`, `SufficiencySampling` (statements); `J_sufficiency.md`; the 42 statements of `comparator/challenge.json`; `README.md`; `NOTEBOOK.md`. State reviewed: `cf1464f`.
**No statement is false or vacuous. No blockers, no majors.**

| Part | Verdict |
|---|---|
| `lowerDiscrepancy`, `lowerDensity` | accept |
| `WeightProfile`, `Weight` | accept |
| `SufficiencyInterpolation` | accept (statements; I also read the two final proofs) |
| `SufficiencySampling` | accept the two statements; their proofs are `sorry` in this commit and were not reviewed |
| `J_sufficiency.md` | correct; findings 1, 2 |
| Main statements against the paper and the README | accept; findings 3–6 (wording) |
| `NOTEBOOK.md` | every accusation is right (one is only notation: finding 7); missing entries in finding 8 |

## Findings
1. **minor — `J_sufficiency.md`, Sampling, "`M` = bound of `V` … as before".** It is not the same bound: here `σ = τR²/n`, so `K` is `card_disc_le` with `T = τR²` and `M = K·max(0, log(32τR²/ε²))`. Also write the condition on `n`: `n ≥ 2τR²` (this gives `σ ≤ 1/2`, and `a ≤ 1`, which is needed for `S(D(z,√a)) = a`).
2. **minor — `J_sufficiency.md` and `blueprint/README.md`, names.** `WeightProfile` and `EntireGrowth` are missing in the table and in the diagram; `exists_polynomial_of_integrableOn` is now in `EntireGrowth`. In "with `Λ(z) = (1-q')n/N⁴`" the letter `Λ` is already the set of points.
3. **minor — README, row (2.2) and duality.** The paper states (2.2) for a metric space `(X,d)`. Lean has it for a compact metric space (`wasserstein_eq_…`) and for the chordal distance on `ℂ` (`wasserstein_chord_eq_…`). Say it in the row, and in `NOTEBOOK.md` as a clarification.
4. **minor — README, row (3.1).** `sum_integral_le_integral_offDiagonal` has Bessel's inequality as its hypothesis, not separation. C-05 says it, but the README list of the results without separation names only Theorems 2.1, 3.3 and Propositions 2.2, 2.4. Add: "in (3.1) Bessel's inequality takes the place of the separation".
5. **minor — `lemma2_3` in the comparator list.** The statement does not mention frames: it takes an operator `T` with `T v = ∑⟨v,xᵢ⟩xᵢ` and `T yᵢ = xᵢ`. It is more general than the paper, but the reader needs `IsFrame.exists_isFrameOperator` to see that every frame has such a `T`, and it is bijective. Add this theorem to `challenge.json` and to the README row.
6. **minor — README, other points.**
   - `D⁻` is not defined in the paper; say it in "Statements" (now only in C-10). Say also that the necessity of `D⁻ > 1` for sampling is neither stated in the paper nor formalized; otherwise the two rows on the density suggest an equivalence for sampling too.
   - Section 2.1: the paper writes `𝒵((1±ε)n)` without integer parts; Lean has `⌊(1+ε)n⌋` and `⌈(1-ε)n⌉`. Say it.
   - To finish: the placeholders `@NTH@`, `@NF@`, `@NL@`; `SamplingPolynomialsChallenge.lean`, `VENDORED.md`, `comparator/README.md`, `comparator/last_run.log`, `blueprint/QUALITY_PASS.md` do not exist in this commit. "No `sorry`" is true only after `SufficiencySampling` is merged.
   - The build needs a private library, so an outside reader cannot run "Building". Say it there.
7. **minor — `NOTEBOOK.md`, E-12.** On the circle `|z| = 1`, so `T_{|z|}² = T_{|z|²} = I` and the printed formulas are true. It is a misprint of notation (`A_n` should match `2T_{|f|²}`), not an error. Add "the same operator on `𝕋`".
8. **minor — `NOTEBOOK.md`, missing entries.**
   - p. 381, "In the other direction": "there is an `R > 0` such that `#(𝒵(n)∩D(z,R/√n)) < (1-ε)(n+1)S(D)` for all `z`" holds only for `n ≥ n₀`, because `D⁺` is an upper limit in `n`. So the conclusion on p. 382 is also for `n ≥ n₀`. The Lean statement has `n₀`. This is the same kind of error as E-02.
   - p. 381, same sentence: "if `Λ` is separated" should be `𝒵`.
   - p. 378–379: in "`∫h dμ_n ≤ ∫h dS + o(1)`" the condition `h ≥ 0` is missing (the text says "any Lipschitz continuous function `h`").
   - p. 382, `𝒵((1±ε)n)`: integer parts (see 6).
   - Misprints: p. 377 "interpolation.." ; p. 384, (3.1), `∫_T` for `∫_𝕋`.

## What was checked
**Definitions.** At `ρ > 0` the denominator is positive and finite. At `ρ ≤ 0` the quotient is `0/0 = 0`; this happens only for `n = 0` or `R ≤ 0`, which the limits do not see. If `R/√n > 1` the disc is the plane and `S = 1`. The order of the limits is that of `D⁺` corrected (E-04). The infimum over centres in `ℂ` (without `∞`) is a weaker hypothesis than over `Ĉ`, so the theorem is stronger.

**Faithfulness to the last paragraph of Section 2.1.** "Strict density condition" is read as `D⁺ < 1` (`D⁻ > 1`) with separation, as in the rest of the section. The hypothesis of separation is necessary for interpolation and natural for sampling. `n ≥ n₀` cannot be removed: change `𝒵(1)` to three points, or to the empty set. The constant and `n₀` in the one-generation theorems depend only on `ε, R, q`. `q` may be negative in `exists_solves_of_discrepancy_le`: then `Λ = ∅`, and it is true.

**`J_sufficiency.md`, by hand.**
* Profile: `∫k = 1`, `w ≥ 1-2t/(σ+a)`, both bounds of `u` (`1/(1-σ) ≤ 2` uses `σ ≤ 1/2`). Numerically the slack is `≥ 0.69` for four pairs `(a,σ)`.
* `N⁴ddbar(h(d²)) = (t(1-t)h')'`, `ddbar log N² = N⁻⁴`, `∂̄d² = (z-λ)(1+zλ̄)/((1+|λ|²)N⁴)`: by hand and by finite differences at 200 random pairs.
* `card_disc_le`: `(2√T/ε+1)²`, also for one point and for radii `> 1`.
* Interpolant: `r²∑|v'|²`, `‖χ'‖²∑|v'|²`, distance `≥ ε/(4√n)` to all the points on the support of `∂̄f₀`.
* Interpolation: `∑k ≤ q'(n+1)`, `n+2-q'(n+1) ≥ (1-q')n`, weight `e^V N^{-2n-4}`, `M` with `log(32R²/ε²)`, removable singularities, degree `≤ n` from the exponent `n+2`.
* Sampling: `ddbar` lower bound `(q'-1)n`; the sign of the a priori estimate (weight `e^{+ψ}`) from the commutator identity, and its hypotheses agree with `integral_ddbar_mul_norm_sq_mul_exp_le`; errors `Cρ^{2-2s}` (needs `s < 1`) and `Cπ/L`; the left inequality from Bessel.

**Main statements.** The 42 names exist. No hidden hypothesis: `Nonempty` is there only where `α_n` needs it, and `C : ℝ` without sign in `proposition2_2_*` is harmless. `δ ≥ 1` in the interpolation statements is possible only for families with few or no points, where the statement is still true. In the circle definitions `n ≥ 1` is used also for Definition 3.2, which has no factor `1/n`; so `#𝒵(0) ≤ 1` is not claimed (irrelevant).

**`NOTEBOOK.md`.** E-01 to E-20, C-01 to C-10, P-02, S-01 compared with the page images (p. 381 and 385 enlarged). E-05: `(1+0.25ε)² ≤ 1+ε` holds for `ε ≤ 8`, and the lower bound of E-06 for `ε ≤ 4`, as written. P-01 describes [11] from outside the paper: not checked.

Not done: no Lean file was compiled and the axioms were not printed again. `grep` finds no `axiom`, `native_decide` or `unsafe`, and `sorry` only in `SufficiencySampling`.
