<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Dimension-free payment inequality and sharp nested-rounding polytope

The [single compared theorem](RegistryChallenge.lean) formalizes all three parts of [Theorem 3.3](https://doi.org/10.5281/zenodo.25148247) of *Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14* (public `v2` TeX lines 220–224 and 282–300; lines 226–247 context only) in Lean `v4.35.0` (Mathlib `56a005855e`). On any finite family of vertex-disjoint paths in a real inner product space `H` with nonnegative vertex weights, nonnegative edge commitments, self-adjoint idempotent projections, and orthogonal ranges where adjacent interior edges are flagged separate, Lean proves that (a) any minimizing direction word `w₀` works simultaneously for every admissible vertex field `Z`, yielding `totalPayment w₀ ≤ ∑_r ∑_v δ r v * ‖Z r v‖ ^ 2`; (b) for `a ≥ b > 0` and nonnegative `(A, B, C)`, the nested expected-payment inequality holds for all `u, v ∈ [0, 1]` iff the four polytope inequalities hold, with `(a / 2, b / 4, (a + b) / 4)` saturating the first and fourth constraints and admitting no strict single-entry increase when `a > b > 0`; and (c) on a single unit edge in `ℝ` with unit weights, identity projection, and values `-1 / 2` and `1 / 2`, pointwise dominance fails for every orientation while the summed bound holds with exact equality.

The [statement](RegistryChallenge.lean) imports only `Mathlib.Analysis.InnerProductSpace.Basic`, introduces zero top-level custom definitions (six outer helper definitions with nested local bindings) and zero custom interface structures, and contains one intentional comparison placeholder. The [proof](RegistrySolution.lean) imports the same single Mathlib module publicly and privately imports `Kusner7D.Paper.Statements`, with zero open proofs, zero warnings, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [guide](WHAT_TO_READ.md) explains the payment rule, nested-rounding proof structure, scope boundary, and verification status, and links the [2 mapped declarations](CLAIM_MAP.tsv). Theorem 3.2 is context only; the seven-dimensional lower bound, the conditional upper-bound reduction (Theorem 1.1 and `ExhaustiveRegimeClosure`), the chamber and discrete-bin lemmas, and all other results of the paper remain outside this comparison, and no claim of the exact seven-dimensional maximum `e(ℓ₁⁷) = 14` is made here.

## How to verify

Install Lean through elan, Git, Bash, Python 3, ripgrep, and GNU coreutils. From this directory run

```bash
bash scripts/check.sh
```

The first run downloads pinned Mathlib artifacts if not already cached. The independent statement module (`RegistryChallenge.lean`) has one intentional comparison placeholder warning; `RegistrySolution` compiles with zero warnings and zero open proofs. The command checks frozen hashes, scans all Lean files, builds `Kusner7D`, `RegistrySolution`, and `RegistryChallenge`, and verifies axiom dependencies for both mapped declarations, ending with

```text
Verified 2 named axiom reports, including all 1 compared declaration(s).
```

Use `lake comparator` (and `lake comparator --paranoid`) in this directory to compare `RegistrySolution` against `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
