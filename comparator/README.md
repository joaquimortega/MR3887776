# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `SamplingPolynomialsSolution` exactly as in `SamplingPolynomialsChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and
`Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../SamplingPolynomialsChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from the project) and the 43 statements with `sorry`. Generated. |
| `../SamplingPolynomialsSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build SamplingPolynomialsChallenge SamplingPolynomialsSolution
scripts/check_constants.sh
scripts/run_comparator.sh
```

The third command is a quick comparison of the constants of the two files. The last one runs all the theorems together (about 4 minutes; memory cap 12 GB, peak 2.3 GB in the last run). `scripts/KernelProfile.lean` finds the proofs that are expensive for the kernel.
`lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has symbolic links to directories outside the project.

**What is not in the list.** The lemmas on which the main theorems rest: the general theory of `Frames.lean` except Lemma 2.3, the changes of level for one generation (`exists_riesz_shift`, `exists_frame_shift`), the transport estimates with uniform constants, and the potentials of `Weight.lean`. They are checked by Lean with the rest of the project.
