# Verification guide

## Quick reproduction

Run the commands from the directory containing `paper.tex`. Python 3.10 or later suffices for the arithmetic checks. They use only the standard library. Leave assertions enabled.

```sh
python verify.py
python make_certificate.py --check
```

[The recorded output](test-results.txt) includes the ranks, the width profiles for four blocks, the worked example and the number of synthetic evaluation flows. Running `make_certificate.py` without `--check` rewrites `Minors.lean` and `BiasMinors.lean` from exact finite-field arithmetic. The Lean kernel checks the inverse matrices and does not rely on the correctness of this generator.

## Lean 4

The project uses Lean `v4.37.0` and Mathlib revision [b19a33db3379b26e9dd8e640ee93c4f0548fca0a](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The files [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml) specify both. With Elan, Git and the matching Lean toolchain available, run the following in a fresh checkout with access to the Mathlib sources and cache.

```sh
lake update
lake exe cache get
lake env python check.py
```

The checker also accepts an existing `LEAN_PATH` for that revision and the matching Lean executables on `PATH`. That was the setup used to generate the [recorded log](kernel.txt). The checker copies the project modules into a temporary directory, puts that directory first on the search path, compiles in dependency order with warnings treated as errors and invokes `leanchecker --fresh --verbose` separately for each selected module. A full replay of Mathlib dependencies may take substantially longer than compilation.

```sh
lake env python check.py --compile-only
lake env python check.py --replay Separation Slices Shared Growth
```

Both commands compile every module. The first omits replay. The second limits replay to the four named modules. The recorded log contains two development runs. The first replayed the original nineteen modules. The second compiled all twenty after the growth bounds were added and replayed the added module. The earlier nineteen Lean sources were unchanged. The default command checks all twenty in one invocation.

## Claim map

| Paper result | Lean entry points | What is checked |
| --- | --- | --- |
| Theorem 1 | [Stages](Stages.lean) · `optimum`, `coordinates`, `omit_boundary` | Least simultaneous profile, affine charts, existence of payloads and monotonicity under fusion. The formalization uses a common ambient space, which can accommodate padded states. |
| Quadratic interpolation | [Sampler](Sampler.lean) · `image_hull` | Equality of affine hulls from the zero, signed basis and pair-sum samples. |
| Lemma 1 | [QuadraticImage](QuadraticImage.lean) · `sameHull` | Full linear image and homogeneous quadratic perturbation give the full affine output hull for a quadratic map. |
| Lemma 2 | [Forced](Forced.lean) · `apply_switch`, `include_step`, `last` | Correct evaluation at the true key, propagation through surjective pads, final affine lower bound. |
| Theorem 2 | [Defect](Defect.lean) · `kernel`, `exceptional`, `ordinary` | Kernel of the middle matrix map divided by two for any field of characteristic different from two, with an inverse supplied. |
| Lemma 4 and Corollary 1 | [Products](Products.lean) · [Blocks](Blocks.lean) · `tensorRank`, `exactTree` | Product ranks, normalization and the exact width for arbitrary binary trees of independent, normalized blocks. |
| Five-element field example | [Tables](Tables.lean) · [Minors](Minors.lean) · [Separation](Separation.lean) | Polynomial expansions, 13 by 13 and 14 by 14 minor identities, `single_gap` and `power_gap`. |
| Section 5 | [Bridge](Bridge.lean) · [Periods](Periods.lean) | Width four versus three for the fixed-offset example, image and degree of the new decoder, the quadratic permutation, and the general period-space factorization. |
| Lemma 5 in dimension three over the five-element field | [Bias](Bias.lean) · [BiasMinors](BiasMinors.lean) · [Slices](Slices.lean) | Common linear chart, all five bias values, exact joint leaf shape and affine width `12*m + 1`. |
| Theorem 4 | [Shared](Shared.lean) · `joint_shape`, `joint` | Full normalized affine slice and exact count for a joint product step in the selected monomial coordinates. |
| Corollary 2 | [Growth](Growth.lean) · `envelope`, `fused_bounds`, `distinct` | Finite growth bounds given the recurrence and the fused sum, strict separation of their bases, numeric four-block example. |
| Theorem 5 | [Filtration](Filtration.lean) · `exact_kernel`, `rank_formula` | Kernel and dimension argument under specified scalar actions on successive quotients. |
| Section 8 | [Extraction](Extraction.lean) · [Privacy](Privacy.lean) | Universal linear coefficients, squared statistical distance bound, translation of uniform masks, one hybrid step for an arbitrary old transcript and the final adaptive two-world comparison. |

The kernel checks the stated declarations relative to Lean and Mathlib. Axiom reports accompany key declarations. The sources contain no admitted proofs or project-specific axioms.

The manuscript supplies the general polynomial coefficient arguments, the analysis of the higher derivatives, the change of basis at successive shared products, the interpretation of the fused sum, the real limit argument and the computational reduction. These portions have not been entirely formalized. The decision assumption is a hypothesis.

## Arithmetic checks

- Full evaluation matrices over the field with five elements have dimensions 125 by 125 for each fixed offset and 625 by 125 for the affine family. The code checks ranks and affine dimensions separately.
- An independent sparse expansion of the two bivariate polynomial families gives coefficient ranks for 27 choices of prime, dimension, quadratic form and exponent. This code does not call the minor generator.
- A joint two-leaf calculation checks rank 195 in the original 196 product coordinates. Three additional tests check joint monomial ranks by direct evaluation on the interpolation stencil.
- Each of 66 deterministic examples creates all tables before selecting a message. Public evaluation produces explicit quadratic polynomials. Decryption and local identities at additional keys are checked at every affine level. The test distribution uses a fresh independent linear vector plus a quadratic in two further variables.
- A separate check reproduces every displayed vector in Appendix A. The five-coordinate permutation test covers all 16,807 inputs over the field with seven elements for parameter three.
- A scalar two-table experiment enumerates a small adaptive transcript distribution. Its scope is limited to that example.

## Rebuild the manuscript

Install the [Springer LNCS class](https://www.springer.com/gp/computer-science/lncs/conference-proceedings-guidelines) and a TeX distribution with `amsmath`, `amssymb`, `booktabs` and `hyperref`. The supplied PDF used LLNCS 2.26. The bibliography is embedded in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

PDF build timestamps, fonts and local TeX configurations can change the resulting bytes. [SHA256SUMS](SHA256SUMS) covers the distributed files except itself. Verify the original bytes before rebuilding. A checkout that rewrites line endings can change text hashes.
