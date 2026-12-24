# Quality pass (Tau Ceti filters)

Scope: all modules of `SamplingPolynomials/` except `Defs.lean`. No statement of a public theorem changed. The only public declaration that moved is `isProbabilityMeasure_pointMeasure` (`Main` → `Transport`, same name and statement). `scripts/check_statements.py scaffold-reviewed .` reports only helper lemmas: private ones deleted, merged, renamed or made public. `#lint in SamplingPolynomials` passes.

## Q1. Copies of library lemmas
* The three bounds for differences of powers (`Strict`, `StrictFrame`, `Separation`) are now `TauCeti.norm_pow_sub_pow_le` (the one in `Separation` stays as a short corollary).
* The maximal net and the minimal distance of a finite set in `Separation` are now `AnalysisToolkit.exists_subset_separated_cover` and `Set.Finite.isSeparatedFor`.
* `IsFiniteMeasure sphereMeasure` was proved again in `SufficiencySampling`; the instance is used.
* Left: `sq_integral_mul_le` (weighted Cauchy–Schwarz; `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` has no weight and needs `√w f ∈ L²`); `integrable_of_continuous_of_norm_le` (one line); `S2`, `invStereo` (copied from MR3831027, not in the toolkit); `EntireGrowth` (from MR2956927, not in the toolkit); `ddbar_finset_sum` (the toolkit has only `ddbar_add`).

## Q2. Lemmas proved twice
Merged, one public copy each: continuity of `coherentVector`; `‖(√(n+1))⁻¹‖²`; the norm of a combination of the `Φₙ(w)`; symmetry of `wasserstein` (`wasserstein_comm`, for any symmetric cost); the point measure is a probability; the matrix of a Toeplitz operator; `chord ≤ |z - w|`, `chord²`, measurability of `chordDisc`; `∫φ(d²) dS`; integrals of the terms of the transport plans (now on `IsCoherent`); the square of the modulus of a section.
Sufficiency modules: the cut-off (now `cutoff` in `WeightProfile`), the derivative of `d(·,w)²` (`hasFDerivAt_chord_sq`), the bound of the potential away from the points (`potential_le_of_far`), the measure of a disc and its points, the passage from `dS` to `dm`.
`SufficiencySampling` (1460 lines) is split: `SamplingCutoffs` has the two cut-offs and their errors.
Left: `transport_of_frame`/`transport_of_riesz` (`Main`) and `exists_circle_transport_of_*` (`Circle`) have the same frame (extension of the coefficients, the measures, the marginals), but differ in the distance, the normalization and the constants; a common lemma would have as many hypotheses as the proofs have lines.

## Q3. Hypotheses and imports
Removed: an unused `0 ≤ η` and an unused differentiability hypothesis of two private lemmas, two unneeded `SecondCountableTopology` instances, and four redundant imports (found by elaborating each module without each of its imports). `WeightProfile` and `EntireGrowth` import all of `Mathlib`; left.

## Q4. Long proofs
No declaration has more than 100 lines; the longest are `exists_data` (`SufficiencySampling`), `transport_of_riesz` (`Main`) and `Data.estimate`. They are sequences of named steps of one argument; not split.

## Q5. Names and docstrings
All declarations, private ones included, have docstrings. Renamed: two private `card_disc_le` that clashed with the public one of `Weight` (now `card_le_of_chord_sq_le`, `card_mul_le_of_transport`); `Admissible` → `IsCutoffRadius`; `lt_distSq` → `lt_chord_sq`; `exists_lipschitz_at` → `exists_norm_le_mul_norm_sub`; `step`, `distSq` removed. Frozen names such as `lemma2_3`, `theorem2_1_sampling` are kept.

## Q6. Blueprint
Updated: table and diagram of `README.md`; `J_sufficiency.md` (findings 1 and 2 of `reviews/rv3_final.md`: the constant `M` of the sampling part, the condition `n ≥ 2τR²`, the modules, the two uses of `Λ`); `C`, `E`, `G`, `I` where the final proofs differ.

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `wasserstein_comm` (for `wasserstein` of `Defs`) | `Transport` | the transport cost for a symmetric measurable cost is symmetric |
| `sq_integral_mul_le` | `Kernel` | weighted Cauchy–Schwarz: `(∫wf)² ≤ (∫w)(∫wf²)` for `w ≥ 0`, without measurability of `f` alone |
| `ddbar_finset_sum` | `Weight` | `∂∂̄` of a finite sum of `C²` functions |
| `ddbar_comp_chord_sq` | `Weight` | the spherical Laplacian of a radial function of the chordal distance |
| `exists_polynomial_of_integrableOn` | `EntireGrowth` | an entire function with `∫|f|²(1+|z|²)^{-t-1} < ∞` is a polynomial of degree `< t` |
| `lemma2_3`, `exists_dual_basis`, `sum_norm_inner_sq_le_iff` | `Frames` | dual frames and Riesz sequences: `|⟨xₖ,yₖ⟩| ≤ 1`; the dual basis and its bound; Bessel and upper Riesz bounds agree |
| `dist_invStereo`, `measurableEmbedding_invStereo` | `Sphere` | the chordal distance of the plane as the distance of the sphere |
| `integral_comp_chord_sq`, `measurePreserving_mobius` | `Chordal` | `d²` is uniformly distributed for the spherical measure; the rotations preserve it |
| `exists_abs_deriv_cutoff_le` and the `cutoff` lemmas | `WeightProfile` | a smooth step with a bounded derivative supported in `[1/4, 1]` |
