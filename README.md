# Exact Table Sizes for Homomorphic Evaluation with Multivariate Quadratic Masks

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Proof and experiment guide](VERIFICATION.md) · [Related work](RELATED-WORK.md)

> We developed this work with the assistance of AI. We plan to make the results easier to understand and write them up as a research paper.

This repository contains a working draft, Lean 4 proofs and reproducible finite-field calculations. The draft has not been peer reviewed.

## What does a key change cost?

A dealer prepares encrypted field elements before the sender chooses a message. An evaluator later uses public affine combinations of those elements to produce an encrypted result. We ask for the shortest table that works for every public input and every possible old key at a prescribed boundary.

Consider the quadratic form $Q(x)=x_1^2+x_2^2+x_3^2$ over the field with five elements. A translated form $Q(y-z)$ has three linear coefficients $u$ and a constant $c$. They satisfy $4c=u^\top u$. An affine decoder that covers the translated forms must also cover coefficients that do not satisfy this relation. Squaring makes the extra freedom visible.

For the product of $m$ squared forms on disjoint blocks, the smallest final affine table contains $13^m-1$ encrypted scalars when the relation survives until squaring. A mandatory affine switch of the forms before squaring raises that count to $14^m-1$. The first switch can preserve the relation by encoding the input masks in three entries per block and using a quadratic decoder.

## Same function, three schedules

For one private scalar $t$ shared across all blocks, the target is

$$F_t(x_1,\ldots,x_m)=\prod_{i=1}^m (Q(x_i)+t)^2.$$

The columns show **terminal encrypted scalar counts**. Every column has the same input and output function.

| Blocks | Fuse the squares and products | Switch after each balanced level | Switch the forms affinely before squaring |
| ---: | ---: | ---: | ---: |
| 1 | 13 | 13 | 13 |
| 2 | 194 | 194 | 195 |
| 4 | 37,348 | 38,021 | 38,415 |
| 8 | 1,317,613,732 | 1,445,672,468 | 1,475,789,055 |

The second column permits higher-degree preprocessing. The third column keeps the common coordinates together at every level. Section 6 gives the exact recurrence and proves that the three schedules have different exponential growth rates along powers of two.

## Reading guide

- **Appendix A** works through one twelve-entry table, including the actual output polynomial and decryption.
- **Sections 2 and 3** define the model, the minimum width profile and the conditions on public masks.
- **Sections 4 to 6** explain independent products, the quadratic decoder and shared private inputs.
- **Section 7** derives the ranks for higher powers. The numerical dimension formula has a precedent in [Arslan and Sin](https://arxiv.org/abs/0908.3035).
- **Sections 8 and 9** specify privacy, costs and the scope of formal verification.

## Reproduce the checks

The arithmetic checks require only Python 3.10 or later.

```sh
python verify.py
python make_certificate.py --check
```

The [verification guide](VERIFICATION.md) gives the pinned Lean and Mathlib versions, proof map, replay commands and PDF build instructions. The [finite calculations](test-results.txt) and [kernel replays](kernel.txt) are included.

## Scope

This is a theoretical construction for a fixed arithmetic program and a single private-key batch. The lower bounds depend on the decoder class and local correctness requirement. Table width excludes the public decoder, mask descriptions and key storage. The widths can be exponential.

The paper gives statistical privacy for long independent masks. The computational alternative assumes a specified decision distribution at each stage. Generic MQ search hardness is not used to justify that assumption. The artifact supplies no deployment parameters, security estimates, or general fully homomorphic encryption scheme. The deterministic examples are for checking the mathematics only.
