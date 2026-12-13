# Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14

Author: Dave Goel

## Paper (v1.03)

- **Standalone focused paper (v1.03, 19 pages, 3 figures, dated December 12, 2026):**
  - Zenodo (v1.03): https://doi.org/10.5281/zenodo.25148248 (Concept DOI: https://doi.org/10.5281/zenodo.25148247)
  - Hexagon: https://hexagonmath.org/2612.01629
  - Gives a computer-assisted proof that the maximum cardinality of an equilateral set in seven-dimensional Manhattan space $\ell_1^7$ is $14$ ($e(\ell_1^7) = 14$).

## Portable Verification Package (Tier 1)

Attached to the [`v1.03` GitHub Release](https://github.com/david44hello/paper_kusner-7d-manhattan-14/releases/tag/v1.03) (and accompanying the Zenodo deposit):

- `kusner_7d_tier1_public.tar.zst` (`88.7 MB`, `88,694,114` bytes, `427` files)
- SHA-256: `a188b93afa5b598e300275473d8c7f75d78cb6d94bf43a49c3b65bbc4fdbae3c`
- Contains the complete proof documentation, lower-owner ($m \le 11$) certificates and replay scripts, the 12-owner 218-transition ledger and 1,560 case histories, the 13- and 14-owner exact root partitions, all terminal numerical inputs, independent geometry/inventory readers, standalone C++20 verification sources, and full verification instructions (see Appendix C of the paper).

## What is in this repository

- `paper/` — frozen PDF of the paper (`goel_kusner_7d_v1.03.pdf`).
- `tex/` — public LaTeX source (`goel_kusner_7d_v1.03.tex`) and vector figure PDFs (`fig1_before_after.pdf`, `fig2_clipping_envelope.pdf`, `fig3_closure_exhaustion.pdf`).

## Rights

- `paper/` and `tex/`: All rights reserved. (Version 1 contains no Lean formalization yet; Lean 4 formalization enters with version 2.)
