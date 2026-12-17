<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Kusner7D — Lean 4 Formalization

Lean 4 (`v4.35.0`, Mathlib `56a005855e`) formalization of the analytical framework, discrete-geometry reductions, and exact integer-arithmetic soundness underlying *Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14*.

See `WHAT_TO_READ.md` for a guided tour and exact scope notes.

## Declaration Summary (20 Declarations, Zero Custom Axioms)

| ID | Declaration | Paper Reference | Status |
|---|---|---|---|
| `C01` | `Kusner7D.thm_lower_bound_14` | Theorem 1.1 (lower bound `e(ℓ₁⁷) ≥ 14`) | Proved (unconditional) |
| `C02` | `Kusner7D.clipping_construction` | Section 2.1, eq. (1) | Proved (unconditional) |
| `C03` | `Kusner7D.lem_radii` | Lemma 2.1, eq. (2) | Proved (unconditional) |
| `C04` | `Kusner7D.cut_energy_identity` | Section 2.2, eq. (3) | Proved (unconditional) |
| `C05` | `Kusner7D.owner_profiles_and_m12_transfer` | Section 2.3 (combinatorial core) | Proved (unconditional) |
| `C06` | `Kusner7D.prop_isometry` | Proposition 3.1, eqs. (4)–(5) & jump | Proved (unconditional) |
| `C07` | `Kusner7D.thm_finite_min` | Theorem 3.2, eqs. (6)–(8) | Proved (unconditional) |
| `C08` | `Kusner7D.thm_dim_free` | Theorem 3.3(a)–(c), eq. (9) | Proved (unconditional) |
| `C09` | `Kusner7D.lem_list_vertex_characterization` | Lemma 4.1 (both directions) | Proved (unconditional) |
| `C10` | `Kusner7D.prop_normalized_convexity` | Proposition 4.2 (interpolation core) | Proved (unconditional) |
| `C11` | `Kusner7D.block_split_matching_separation` | Section 4.3 (Class A/B core) | Proved (unconditional) |
| `C12` | `Kusner7D.lem_boundary_coverage` | Lemma B.1 (sorted-bin coverage) | Proved (unconditional) |
| `C13` | `Kusner7D.lem_zero_vertex_width_exclusion` | Lemma B.2 (scale-64 exclusion) | Proved (unconditional) |
| `C14` | `Kusner7D.thm_lower_two_exhibit_reduction` | Theorem 5.1 & Appendix B.1 (reduction) | Proved (unconditional) |
| `C15` | `Kusner7D.app_b2_span_inequalities` | Appendix B.2 (global & same-partner) | Proved (unconditional) |
| `C16` | `Kusner7D.lem_hybrid_envelope` | Lemma A.1 (envelope, span, endpoint, monotonicity) | Proved (unconditional) |
| `C17` | `Kusner7D.app_a2_a3_affine_and_floors` | Appendices A.2 & A.3, eq. (10) | Proved (unconditional) |
| `C18` | `Kusner7D.app_a4_integer_arithmetic_soundness` | Appendix A.4 & Table 3 | Proved (unconditional) |
| `C19` | `Kusner7D.thm_main_kusner_7d` | Theorem 1.1 (`e(ℓ₁⁷) = 14`) | Lower bound proved; upper bound conditional reduction on `ExhaustiveRegimeClosure` (open in Lean) |
| `C20` | `Kusner7D.interfaces_nonvacuous` | Positive interface non-vacuity witnesses | Proved (unconditional) |

## How to Verify

Run from the `lean/` directory:

```bash
bash scripts/check.sh
```

Expected last line:

```text
Verified 20 named axiom reports, including all 20 compared declarations.
```

What the verification scripts check:

- `scripts/check.sh`: verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans `Kusner7D.lean`, `Kusner7D/`, and `Solution.lean` for banned tokens, verifies the 20 deliberate challenge placeholders in `Challenge.lean`, builds `Kusner7D`, `Challenge`, and `Solution`, and checks `#print axioms` on all 20 declarations against `{propext, Classical.choice, Quot.sound}`.
- `scripts/kernel_replay.sh`: native `leanchecker` replay on all declaration-bearing modules plus single-export checking across six export checker runs (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`).
- `lake comparator` / `lake comparator --paranoid`: confirms every declaration in `Solution` matches `Challenge` with only permitted standard axioms.
