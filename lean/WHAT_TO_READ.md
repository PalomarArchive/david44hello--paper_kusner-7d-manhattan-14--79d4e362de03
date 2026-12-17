<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# What to Read

This directory contains the Lean 4 (`v4.35.0`, Mathlib `56a005855e`) formalization accompanying *Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14*.

## Quick Verdict

- **19 of 20 declarations (`C01`–`C18`, `C20`) are proved unconditionally** in pure Mathlib using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s in `Kusner7D/` or `Solution.lean`.
- **Theorem 1.1 (`e(ℓ₁⁷) = 14`):**
  - The **lower bound** `e(ℓ₁⁷) ≥ 14` (at every positive pairwise `ℓ₁`-distance) is **proved unconditionally** (`Kusner7D.thm_lower_bound_14`, `C01`).
  - The **upper bound** `∀ N ≥ 15, ¬ HasEquilateralSet 7 N` is **not proved unconditionally yet in Lean**: `Kusner7D.thm_main_kusner_7d` (`C19`) is a **conditional reduction** combining our unconditional clipping construction (`C02`), cut-energy identity (`C04`), and `m ≤ 10` two-exhibit split (`C14`) with the explicit named hypothesis `ExhaustiveRegimeClosure` (never a custom Lean axiom). Discharging the six real strict cut-energy bounds in `ExhaustiveRegimeClosure` from the external Tier-1/Tier-2 finite verification packages and remaining case-specific analytic bridges is outside this Lean formalization.

## Where to Look First

1. **Definitions (trust surface):** `Kusner7D/Defs/Basic.lean` — Manhattan distance `l1Dist`, `IsEquilateral`, `HasEquilateralSet`, `ClippedConfig` (including the injective signed-end assignment `howner_ends`), `AxisOrdering`, cut-energy definitions, `pairPayment` / `cutPayment` / `totalPayment`, `PathSystem`, `chamberSet` / `IsChamberVertex`, `orderedIntBox` / `orderedBinStrings`, `Exhibit16Hyp` / `Exhibit17Hyp`, and the explicit conditional hypothesis `ExhaustiveRegimeClosure`.
2. **All 20 paper statements:** `Kusner7D/Paper/Statements.lean` (theorem types compared against `Challenge.lean`, `Solution.lean` imports `Kusner7D.Paper.Statements`, and `comparator.json` lists all 20 compared theorem names).
3. **Proof modules:**
   - `Kusner7D/Proofs/Clipping.lean` — `C01`–`C05` (Section 1 lower bound, Section 2 clipping, Lemma 2.1, cut-energy identity, owner profiles & `m = 12` wide-axis owner occurrence & `m = 13` dichotomy).
   - `Kusner7D/Proofs/FiniteMin.lean` — `C06`–`C08` (Proposition 3.1 both equations and normalized jumps, Theorem 3.2 finite-minimum cross-axis cancellation, Theorem 3.3(a)–(c) dimension-free Hilbert/inner-product scope, sharp payment polytope, and single-edge counterexample).
   - `Kusner7D/Proofs/Chambers.lean` — `C09`–`C11` (Lemma 4.1 List Lemma and active-equality connected-component vertex characterization, Proposition 4.2 convex-combination interpolation core, Section 4.3 Class A / Class B block-split matching separation).
   - `Kusner7D/Proofs/PartitionLower.lean` — `C12`–`C15` (Lemma B.1 sorted discrete-bin boundary coverage, Lemma B.2 exact scale-64 zero-vertex width exclusion, Theorem 5.1 / Appendix B.1 analytical two-exhibit dichotomy and width bounds, Appendix B.2 global span inequalities and shared-partner bound).
   - `Kusner7D/Proofs/AppendixA.lean` — `C16`–`C18` (Lemma A.1 hybrid continuous envelope, span/endpoint bounds, and total-mass monotonicity proved via a direct derivative bound in `T`; Appendices A.2–A.3 paid affine inequality, local Dirichlet drop savings & adjacent cross-saving, direct home-end floor ceiling `c ≤ f` and lower guarantee, and earlier uniform-weight bound; Appendix A.4 & Table 3 exact integer arithmetic rounding guards, upward integer square-root characterization, and 128-bit overflow bound `< 2¹²⁴`).
   - `Kusner7D/Proofs/MainTheorem.lean` — `C19` (Theorem 1.1 conditional reduction) and `C20` (non-vacuity witnesses for positive domain interfaces, including physically in-range scale-64 ranks `512` on `0..12` and `128` on `13..14`).

## Honest Scope Notes on Partial Lemmas

- **`C05`, `C11`:** Formalize the combinatorial identities, `m = 12` wide-axis owner occurrence, `m = 13` dichotomy, and Class A/B separation/distinct-axis/non-repetition properties without encoding full recursive matching enumeration or DP recurrences.
- **`C10` (Proposition 4.2):** Formalizes normalized convex-combination interpolation, Cauchy–Schwarz Dirichlet convexity, chamber-fixed span convexity, and strict `< 14` preservation for a supplied finite combination; Minkowski–Weyl vertex generation and affine/end-floor constraint interpolation are separate.
- **`C12` (Lemma B.1):** Proves boundary coverage from equality of sorted discrete bin-string counts (sufficient condition); linking the labeled-string integer volume numerator `n! ∏ w_r^{k_r} / k_r!` to sorted bin-string counts is separate.
- **`C14` (Theorem 5.1 / Appendix B.1):** Proves the odd-rank end floors, `Exhibit16Hyp ∨ Exhibit17Hyp` dichotomy, and three-axis / empty-plus-occupied width inequalities given an intersecting-quartet bound `H`; full exhibit replay (`Exhibits 16–17`) is external.
- **`C15` (Appendix B.2):** Proves the two global span inequalities (`4 W₀ + 11 L_j` and `3 W₀ + 12 L_j`) and the distinct-axis shared-partner bound `L_a + L_b ≤ 3 r_i`; the distinct-partner projected bound, 6-label estimate, `m = 11` pooled bisection, and `m = 12` 5-label path bound are outside this Lean formalization.
- **`C18` (Appendix A.4):** Proves the exact integer rounding inequalities, span-fee monotonicity, upward integer square-root characterization, and saving-numerator `< 2¹²⁴` overflow bound without formalizing the external C++/Python executable code.
- **`C19` (Theorem 1.1):** Conditional reduction only; discharging `ExhaustiveRegimeClosure` from the external Tier-1/Tier-2 numerical evidence and remaining analytic bridges remains open in Lean.

## Reproducing Verification

```bash
bash scripts/check.sh
bash scripts/kernel_replay.sh
lake comparator
lake comparator --paranoid
```
