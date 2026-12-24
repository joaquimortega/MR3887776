# Review rv1: geometry, frames, transport, circle

Scope: `Defs`, `Chordal`, `Frames`, `Transport`, `Toeplitz`, `Circle`; `A_geometry.md`, `B_frames.md`, `C_transport.md`, `I_circle.md`; `NOTEBOOK.md` for pages 373–377 and 382–385. Read against the page images of `literature/2018ECM.pdf`.

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` | accept |
| `Chordal` | accept; every statement is proved in `scratch/ChordalAll.lean` |
| `Frames` | accept after finding 1 (unused hypotheses); no false statement |
| `Transport` | accept; findings 2, 3 (unneeded instances) |
| `Toeplitz` | accept |
| `Circle` | accept; finding 4 (unneeded `1 ≤ n`) |
| Documents A, B, C, I | the proofs are complete and correct; small additions in findings 1, 6, 7 |
| `NOTEBOOK.md` (373–377, 382–385) | all entries are right except a detail of E-13 (finding 8); some missing (finding 9) |

No blocker. One major.

## Findings

1. **`lemma2_3` — major (unused hypotheses).** The proof (the one of the paper, and the one in `B_frames.md`) uses only `hT` and `hy`: `⟨yₖ,xₖ⟩ = ∑|⟨xₙ,yₖ⟩|²` is the `HasSum` of `hT` composed with a continuous functional. `hx : IsFrame x A B` and `[CompleteSpace H]` are never used (compiled proof without them in `scratch/FramesPart.lean`). `hx` is an explicit argument, so `linter.unusedVariables` gives a warning (I checked this), and `GUIDE_impl.md` tells the implementer to stop there. In the paper the frame property is what gives `T` bounded and invertible; here that is `IsFrame.exists_isFrameOperator`. Fix:
   ```lean
   /-- **Lemma 2.3.** If `T` is the frame operator of `x` and `y` is the dual frame, `T yᵢ = xᵢ`, then
   `⟨xᵢ, yᵢ⟩ ∈ [0, 1]`. (The frame inequalities are used only for the existence of `T` and `y`:
   `IsFrame.exists_isFrameOperator`.) -/
   theorem lemma2_3 {x y : ι → H} {T : H →L[ℂ] H} (hT : IsFrameOperator x T)
       (hy : ∀ i, T (y i) = x i) (i : ι) : ∃ r : ℝ, inner ℂ (x i) (y i) = r ∧ 0 ≤ r ∧ r ≤ 1
   ```
   In the same way:
   - `IsFrame.norm_sq_dual_le`: `[CompleteSpace H]` is not used (minor; remove it; compiled).
   - `IsCoherent.exists_plan_of_frame`: `[FiniteDimensional ℂ E]` follows from `hx`, because `u ↦ (⟨κᵢ,u⟩)ᵢ` is injective into `ℂ^ι` (minor; remove it; compiled).
   - `IsFrame.hasSum_inner_mul_inner`: `[CompleteSpace H]` and `hx` are used (surjectivity of `T`). Keep. The document should say that the given `T` is the operator of `exists_isFrameOperator`, by uniqueness of sums.

2. **`lintegral_le_add_wasserstein` — minor.** `[SecondCountableTopology X]` is not needed: `lintegral_add_left` needs only the measurability of `f ∘ snd`, and `lintegral_const_mul'` none. Remove the instance; compiled in `scratch/Weak.lean`. The docstring says "bounded Lipschitz function", but boundedness is not a hypothesis (and is not needed): delete "bounded". The hypotheses that the measures are probabilities are used when `L = 0`.

3. **`liminfGE_of_lipschitz`, `liminfGE_of_chord` — minor.** `[IsFiniteMeasure μ]` is not used: monotone convergence. Remove it in both; compiled for the metric version. For the two `limsupLE_…` it **is** necessary. Example on `ℝ`: `dμ = (1/8) 1_{|x|≤1} dx/|x|`, `μₙ = √n δ_{1/n}`. For `F ≥ 0` bounded and Lipschitz, either `F(0) > 0` and `∫F dμ = ∞`, or `F(0) = 0` and `∫F dμₙ ≤ √n·L/n → 0`; so the hypothesis holds. But `f(x) = min(√|x|, 1)` has `∫f dμₙ = 1` and `∫f dμ = 1/2`.

4. **`exists_circle_transport_of_interpolating` — minor.** `1 ≤ n` is not needed: `IsCircleInterpolatingAt` has no factor `1/n`, and the constants `A = 1/(2πC)`, `B = C/(2π)` hold for `n = 0` too. Remove `1 ≤ n →` (numerically checked with `n = 0`). In the sampling statement `1 ≤ n` is needed.
   `hC : 0 < C` could be derived in both statements, but it is natural. Keep.

5. **`proposition3_4` — remark, no change required.** `hf'` and `hf2` follow from `hf`; they are only proof terms in the statement. True for every `σ` (no σ-finiteness), as the document says.

6. **`I_circle.md`, sampling and interpolation — minor (constants).** The word "Bessel" hides two different constants. Write them: sampling, `B = 2πC` and `A = 2πn/(C(n+1)) ≥ π/C`, so `W ≤ 2B/√(A(n+1)) ≤ 4√π·C^{3/2}/√n`; interpolation, `A = 1/(2πC)`, `B = C/(2π)`, so `√(4B/A) = 2C` and `W ≤ 2C/√m`. The direct computation gives `2B` in place of `4B` in `sum_integral_offDiagonal_le`; the printed argument gives `4B`, which is enough.

7. **`I_circle.md`, reuse — minor.** The document should point to `AnalysisToolkit.CirclePolynomials.Basic` (v0.3.0), which has the relation between `∫₀^{2π}`, circle averages and the Haar measure of `Circle`. The basic facts for `circleMeasure` are short anyway: see `scratch/CircleAll.lean`.

8. **`NOTEBOOK.md`, E-13 — minor.** The first marginal `σ_n` needs no correction: `g_λ(λ)/√K_n(λ,λ) = ⟨g_λ, κ_λ⟩` is real by Lemma 2.3, so the conjugate changes nothing. Replace "in `ρ_n` and in its two marginals" by "in `ρ_n` and in `β_n`".

9. **`NOTEBOOK.md`, missing entries — minor.**
   - p. 382, Definitions 3.1 and 3.2: "there is a constant `C > 0` such that, for each `n`" is missing (compare 1.1 and 1.2). Without it `C` has no quantifier. The Lean definitions are the right reading.
   - p. 383: "`|z_i - z_j| ≥ δ/n` for all `z_i, z_j`" needs `z_i ≠ z_j`.
   - p. 383, last lines: `{g_λ}_{λ∈S_n}`; `S_n` is not defined, it should be `𝒵(n)`.
   - p. 384: in the bound of `I²` the measure `dν(x)` is missing.
   - p. 384, Proposition 3.4: `H` must be a subspace of `L²` with its norm (it is not said). Add to C-04.
   - Misprints for E-17: p. 382 "a la Hormander" (Hörmander), p. 383 the parenthesis "(the complex one in `H_n` …" is not closed, p. 385 "readibility".
   - Convention: `Z n` is a `Finset`, so repeated points `z_{n,j}` are excluded and an empty generation is allowed. One line in the clarifications.

## What was checked

**`Defs`.** All formulas agree with pages 374–377, 380, 382–383. `κ_w(z)` is `normalizedKernel n w z`; the scalar product is linear in the first variable; the norm in `IsUniformlySeparated` does not depend on this. Junk values: `n = 0` is excluded in the families; `circleKernel` at `z = w` and `mobius` at the pole are null sets; `discrepancy` with `ρ ≤ 0` is `0/0 = 0`, which matters only for `n = 0` or `R ≤ 0`; `chordDisc` with `ρ > 1` is the plane, of measure `1`. `wasserstein` does not ask that `ρ` is a probability: it follows from the marginals. The order of the limits in `upperDensity` is right (E-04).

**`Chordal`.** Algebraic identities with 2·10⁵ random triples of very different sizes (error 10⁻¹⁵). The best constant in `norm_one_sub_triangle_le` is `3/2` (numerically 1.493), so `2` is true. Moments of `dS` by quadrature. `0 ≤ ρ` and `ρ ≤ 1` are needed in `sphereMeasure_chordDisc`; the pole hypotheses are needed in `chord_mobius`. (2.3): `(n+1)·1/((n+1)(n+2)) = 1/(n+2)`.

**`Frames`.** `0 ≤ B` is needed in `sum_norm_inner_sq_le_iff` (`H = 0`, `ι` nonempty, `B < 0`). In `sum_integral_cost_le` no sign of `A` is needed (`hg` gives it if `ι` is nonempty) and the bound `M` is needed (otherwise the integrals on the right can have the junk value `0`). Dual basis, dual frame, `q ∈ [0,D]`, and the two costs checked numerically.

**`Transport`.** The two proofs by duality are right. The reduction to the sphere is right: factor `2` on both sides, and only `W̃(j_*) ≤ 2W̃` is needed for complex plans (`VectorMeasure.variation_map_le` exists in Mathlib). The names cited from MR3831027, MR3459956 and MR3805019 exist, and the hypotheses of the copied statements agree with the ones here.

**`Toeplitz`.** The identity was checked numerically for a random 4-dimensional subspace of `L²` of 9 atoms with random weights and a random complex symbol (error 10⁻¹⁵).

**`Circle`.** Both identities for the roots of unity, `isCircleInterpolatingAt_iff`, the value `2` of the off-diagonal integral (`n = 0, 1, 2, 5`), `sum_integral_offDiagonal_le` (the sum is `2m/(n+1)`), and the complete chain of constants for 200 random sets in each case. `Tr A = 2`: for `n ≥ 1` the diagonal is `1, 0, …, 0, 1`; for `n = 0` it is `2`. Dropping the separation in Theorem 3.3 is correct.

**`NOTEBOOK.md`.** E-01, E-09 to E-12, E-14 to E-17, C-03 to C-06 and S-01 are confirmed. (3.1) without a constant is false for `m > n+1`: the left side is `2m/(n+1)²` and the right side `2/(n+1)`. S-01 is proved as `norm_sub_sq_mul_inner_sq` in the scratch file.

## Finished scratch proofs

All compile with `scripts/lbuild --file` without `sorry` and without warnings, in the worktree `/data/lean/papers-lean/wt-MR3887776/rv1` (not tracked). Before copying: add the docstrings, wrap the few lines longer than 100 characters, and drop the copied definitions.

- `scratch/ChordalAll.lean`: the whole module `Chordal` (imports `TauCeti.Analysis.Complex.RealDeriv` and `TauCeti.MeasureTheory.Constructions.HaarToSphere`).
- `scratch/FramesPart.lean`: everything in `Frames` except `IsFrame.exists_isFrameOperator` and `IsFrame.hasSum_inner_mul_inner`; with the weaker hypotheses of finding 1.
- `scratch/Weak.lean`: `lintegral_le_add_wasserstein`, `liminfGE_of_lipschitz`, `limsupLE_of_lipschitz`, with the hypotheses of findings 2 and 3 (adapted from `MR3805019/RealSampling/Hilbert/Transport.lean`; add the provenance line).
- `scratch/CircleAll.lean`: `isProbabilityMeasure_circleMeasure` (as a theorem), `integral_circleMeasure` (also with values in `E`), `inner_circleVector`, `isCoherent_circleVector`, and `|x-y|²|K|² = |1-(xȳ)^{n+1}|²`.
