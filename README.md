# Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026; 20 pages, 3 figures)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25148247](https://doi.org/10.5281/zenodo.25148247) | [Hexagon 2612.01629](https://hexagonmath.org/2612.01629)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_kusner-7d-manhattan-14/tree/v2/lean

## Abstract

In 1983, Robert Kusner asked whether the maximum number of pairwise equidistant points in $d$-dimensional Manhattan space $\ell_1^d$ equals $2d$, attained by the signed standard basis vectors. Exact answers were established for $d \le 4$ by 2000 and extended to $d = 5$ and $d = 6$ in 2026, while recent work has announced superlinear counterexamples in high dimensions, highlighting the question of where the exact low-dimensional threshold lies. We give a computer-assisted proof that the maximum cardinality of an equilateral set in seven-dimensional Manhattan space is $14$. Building on coordinate clipping and weighted cut energies, our analytical framework minimizes a gap-weighted finite payment sum over binary direction words to control cross-axis cancellation without a fixed point or pointwise inequalities, and certifies all fifteen-point configurations---grouped by how many points lose length under clipping ($0$ through $14$)---via exact volume partitions and strict upper bounds below $14$. The lower bound and several analytical steps of the upper-bound argument are verified in Lean.

## Portable Verification Package (Tier 1)

Attached to the [`v1.03` GitHub Release](https://github.com/david44hello/paper_kusner-7d-manhattan-14/releases/tag/v1.03) (and accompanying the Zenodo deposit):

- `kusner_7d_tier1_public.tar.zst` (`88.7 MB`, `88,694,114` bytes, `428` files — `427` listed in `SHA256SUMS`, plus `SHA256SUMS` itself)
- SHA-256: `a188b93afa5b598e300275473d8c7f75d78cb6d94bf43a49c3b65bbc4fdbae3c`
- Contains the complete proof documentation, lower-owner ($m \le 11$) certificates and replay scripts, the 12-owner 218-transition ledger and 1,560 case histories, the 13- and 14-owner exact root partitions, all terminal numerical inputs, independent geometry/inventory readers, standalone C++20 verification sources, and full verification instructions (see Appendix C of the paper).

## What is in this repository (`v2`)

- `paper/goel_kusner_7d_v2.pdf` — Frozen manuscript PDF (`v2`, 20 pages, 3 figures; MD5 `04cae0b600add8af53e960922c93a89a`).
- `tex/goel_kusner_7d_v2.tex` — Public LaTeX source (`v2`; MD5 `f99c0983d67b1c50ae86d5759bbf5ca7`) and vector figure PDFs (`fig1_before_after.pdf`, `fig2_clipping_envelope.pdf`, `fig3_closure_exhaustion.pdf`).
- `lean/` — Verified Lean 4 formalization companion (`Kusner7D`; 20 statements, zero custom axioms, checked with `lake comparator` using `nanoda 0.4.32`). Start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).
- `SHA256SUMS` — SHA-256 manifest of all repository files.

The initial `v1.03` release remains preserved at tag [`v1.03`](https://github.com/david44hello/paper_kusner-7d-manhattan-14/tree/v1.03).

## Rights

- **Manuscript, LaTeX source, and figures (`paper/` and `tex/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
