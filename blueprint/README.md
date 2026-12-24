# Blueprint: Sampling and interpolating sequences in finite dimensional spaces (MR3887776)

Source: `literature/2018ECM.pdf` (authoritative, pages 373–387). The TeX of the author has the same mathematics (compared formula by formula); it differs in the bibliography, the acknowledgements and small wording.

| Document | Lean modules (`SamplingPolynomials/`) | Part of the paper |
|---|---|---|
| `A_geometry.md` | `Defs`, `Chordal` | p. 374–376: `dS`, the chordal distance, the rotations, (2.3) |
| `B_frames.md` | `Frames` | Lemma 2.3, dual bases, transport plans (abstract part), p. 377–380 |
| `C_transport.md` | `Sphere`, `Transport` | p. 377, (2.2), duality of Kantorovich–Rubinstein, weak inequalities |
| `D_sections.md` | `Sections` | p. 374–376: the spaces `Hₙ`, kernels, (2.1), numbers of points |
| `E_counting.md` | `Kernel`, `Counting`, `Separation` | p. 375–376: equivalent definitions, separation, reduction to separated families (quoted from Seip) |
| `F_strict.md` | `StrictFrame`, `Strict` | Section 2.1: change of the level (quoted from Gröchenig–Ortega-Cerdà–Romero) |
| `G_main.md` | `Main` | Proposition 2.2, Theorem 2.1, no family is sampling and interpolating (p. 383) |
| `H_density.md` | `Density` | Proposition 2.4 and its converse, p. 380–382 |
| `I_circle.md` | `Toeplitz`, `Circle` | Section 3 |
| `J_sufficiency.md` | `WeightProfile`, `Weight`, `EntireGrowth`, `SufficiencyInterpolation`, `SamplingCutoffs`, `SufficiencySampling` | last paragraph of Section 2.1 (quoted from Lev–Ortega-Cerdà) |

```
Defs ─┬─ Sphere ──┐
      ├─ Chordal ─┴─ Transport
      ├─ Frames ─┐
      └─ Toeplitz│
Chordal, Frames ─┴─ Sections ─ Kernel ─ Counting ─┬─ Separation
                                                  └─ StrictFrame ─ Strict
Strict, Transport ─ Main ─ Density
Frames, Transport, Toeplitz ─ Circle
Sections, WeightProfile ─ Weight ─ SamplingCutoffs
Counting, Weight, EntireGrowth ─ SufficiencyInterpolation
Counting, Weight, SamplingCutoffs ─ SufficiencySampling
```

No result from the literature is a hypothesis.
Guides: `GUIDE_impl.md`, `GUIDE_review.md`.

## Conventions
* `Z : ℕ → Finset ℂ`, all definitions for `n ≥ 1` (the factor `1/n`).
* `F(z) = p(z) (1+|z|²)^{-n/2}` ("section of level `n`") represents `p ∈ Hₙ`; `coh z w = (1 + z w̄)/(√(1+|z|²)√(1+|w|²))`, `d = chord`, `|coh|² = 1 - d²`; the normalized Gram matrix is `coh z w ^ n`.
* `inner ℂ x y` is conjugate linear in `x`.
