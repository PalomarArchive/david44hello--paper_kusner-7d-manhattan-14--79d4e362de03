-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Dimension-free payment inequality and sharp nested-rounding polytope

Zero-top-level-definition, Mathlib-only standalone statement of **Theorem 3.3**
(all three parts together as a single result) of *Kusner's (1983) Conjecture
Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14*.

This statement module imports only `Mathlib.Analysis.InnerProductSpace.Basic`,
introduces zero top-level custom definitions or interface structures (using six
outer helper definitions with nested local bindings), and contains one
intentional comparison placeholder for Comparator verification. The companion
proof module (`RegistrySolution`) and proof library (`Kusner7D`) discharge the
theorem with zero open proofs and only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Fix a real inner product space `H : Type` (`NormedAddCommGroup H`,
`InnerProductSpace ℝ H`) and a finite collection of `numPaths : ℕ`
vertex-disjoint paths (allowing `numPaths = 0` and zero-edge isolated-vertex
paths `pathEdges r = 0`). Path `r : Fin numPaths` has `pathEdges r` edges and
`pathEdges r + 1` vertices `0, …, pathEdges r`, with edge `e : Fin (pathEdges r)`
joining vertices `e` (`e.castSucc`) and `e + 1` (`e.succ`). Each vertex carries
a nonnegative weight `δ r v ≥ 0`, and each edge carries a nonnegative
commitment `commit r e ≥ 0` together with a bounded linear operator
`proj r e : H →L[ℝ] H` satisfying `IsOrthogonalProj` (self-adjoint and
idempotent). A boolean flag `sep r v` may mark an interior vertex
(`0 < v.val < pathEdges r`) as separate only when the two incident edge
projections have mutually orthogonal ranges (`OrthRanges`).

A direction word `w : (r : Fin numPaths) → Fin (pathEdges r) → Bool` directs
edge `e` to vertex `e` when `w r e = false` and to vertex `e + 1` when
`w r e = true`; thus at vertex `v`, the left incident edge `v - 1` points
inward iff `w r ⟨v - 1, _⟩ = true`, and the right incident edge `v` points
inward iff `!(w r ⟨v, _⟩) = true`. Given incident commitments `a, b ≥ 0`
(with only a missing incident edge at a path endpoint set to `0`, preserving
the present incident edge) and inward indicators `inA, inB`, `pairPayment`
charges:
- `((if inA then a else 0) + (if inB then b else 0)) / 2` whenever
  `distinct = true`, `a = 0`, or `b = 0`;
- for possibly shared positive commitments `a > b > 0`: `a / 2` (heavier only),
  `b / 4` (lighter only), `(a + b) / 4` (both), and `0` (neither), with roles
  interchanged when `b > a > 0`;
- for equal possibly shared positive commitments `a = b > 0`: `a / 2` whenever
  at least one incident edge points in, and `0` when neither points in.

The sole compared theorem `DimensionFreePayment.dimension_free_path_payment`
joins all three parts of Theorem 3.3:

1. **Part (a) — Dimension-free payment inequality:** Any direction word `w₀`
   minimizing `totalPayment` over all direction words works simultaneously for
   every admissible vertex field `Z` (chosen after `w₀`) satisfying
   `commit r e ≤ ‖proj r e (Z r e.castSucc - Z r e.succ)‖ ^ 2` on every edge,
   yielding `totalPayment w₀ ≤ ∑ r, ∑ v, δ r v * ‖Z r v‖ ^ 2`.
2. **Part (b) — Sharp payment polytope and individual non-improvability:** For
   possibly shared commitments `a ≥ b > 0` and general nonnegative table entries
   `A, B, C ≥ 0`, the nested expected-payment bound
   `nestedExpPayment A B C u v ≤ (1 / 2) * max (a * u) (b * v)` holds for all
   inward probabilities `u, v ∈ [0, 1]` if and only if `A ≤ a / 2`,
   `B ≤ b / 2`, `C ≤ a / 2`, and `(a - b) * B + b * C ≤ a * b / 2`. For
   `a > b > 0`, the table `(A, B, C) = (a / 2, b / 4, (a + b) / 4)` satisfies
   all four inequalities, saturates the first and fourth constraints, and admits
   no strict single-entry increase preserving the nested comparison.
3. **Part (c) — Pointwise failure with exact summed equality:** On a single
   unit-commitment edge in `H = ℝ` with unit vertex weights, identity
   projection, and endpoint values `-1 / 2` and `1 / 2`, the projection and
   admissibility conditions hold, while for every separation flag and every edge
   orientation some vertex receives payment `1 / 2 > 1 / 4 = ‖Z‖ ^ 2`, whereas
   the summed inequality holds with equality (`1 / 2 = 1 / 4 + 1 / 4`).

This comparison covers only Theorem 3.3 (all three parts together). Theorem 3.2
(the seven-dimensional finite-minimum cross-axis cancellation specialization)
serves as context only and is not compared here. The seven-dimensional lower
bound, the conditional upper-bound reduction (Theorem 1.1 and
`ExhaustiveRegimeClosure`), the chamber and discrete-bin lemmas, and all other
results of the paper remain outside this comparison; no claim of the exact
seven-dimensional maximum `e(ℓ₁⁷) = 14` is made here.
-/

@[expose] public section
noncomputable section

namespace DimensionFreePayment

open scoped BigOperators Classical

/-- Dimension-free path payment inequality, sharp nested-rounding polytope, and
pointwise-vs-summed saturation example (Theorem 3.3, all three parts):
1. Any direction word `w₀` minimizing the weighted payment sum on a finite
   family of vertex-disjoint paths in a real inner product space satisfies
   `totalPayment w₀ ≤ ∑_r ∑_v δ r v * ‖Z r v‖ ^ 2` simultaneously for every
   admissible vertex field `Z`.
2. For `a ≥ b > 0` and nonnegative `(A, B, C)`, the nested expected-payment
   bound `nestedExpPayment A B C u v ≤ (1 / 2) * max (a * u) (b * v)` holds for
   all `u, v ∈ [0, 1]` iff `A ≤ a / 2`, `B ≤ b / 2`, `C ≤ a / 2`, and
   `(a - b) * B + b * C ≤ a * b / 2`; for `a > b > 0`, the table
   `(a / 2, b / 4, (a + b) / 4)` saturates the first and fourth constraints and
   no single entry can be strictly increased without violating the nested
   comparison.
3. On a single unit-commitment edge in `ℝ` with unit vertex weights, identity
   projection, and endpoint values `-1 / 2` and `1 / 2`, every orientation
   charges `1 / 2 > 1 / 4 = ‖Z‖ ^ 2` at an endpoint while achieving exact
   equality in the weighted sum. -/
theorem dimension_free_path_payment :
    let pairPayment (distinct : Bool) (a b : ℝ) (inA inB : Bool) : ℝ :=
      if distinct = true ∨ a = 0 ∨ b = 0 then
        ((if inA then a else 0) + (if inB then b else 0)) / 2
      else if a > b then
        match inA, inB with
        | true, false => a / 2
        | false, true => b / 4
        | true, true => (a + b) / 4
        | false, false => 0
      else if b > a then
        match inA, inB with
        | false, true => b / 2
        | true, false => a / 4
        | true, true => (a + b) / 4
        | false, false => 0
      else
        match inA, inB with
        | false, false => 0
        | _, _ => a / 2
    let IsOrthogonalProj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (R : H →L[ℝ] H) : Prop :=
      (∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y)) ∧ (∀ x : H, R (R x) = R x)
    let OrthRanges {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (R₁ R₂ : H →L[ℝ] H) : Prop :=
      ∀ x y : H, inner ℝ (R₁ x) (R₂ y) = 0
    let vertexPayment (numPaths : ℕ) (pathEdges : Fin numPaths → ℕ)
        (commit : (r : Fin numPaths) → Fin (pathEdges r) → ℝ)
        (sep : (r : Fin numPaths) → Fin (pathEdges r + 1) → Bool)
        (w : (r : Fin numPaths) → Fin (pathEdges r) → Bool)
        (r : Fin numPaths) (v : Fin (pathEdges r + 1)) : ℝ :=
      let a := if h : 0 < v.val then
        commit r ⟨v.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one) (Nat.le_of_lt_succ v.isLt)⟩
      else 0
      let inA := if h : 0 < v.val then
        w r ⟨v.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one) (Nat.le_of_lt_succ v.isLt)⟩
      else false
      let b := if h : v.val < pathEdges r then commit r ⟨v.val, h⟩ else 0
      let inB := if h : v.val < pathEdges r then !(w r ⟨v.val, h⟩) else false
      pairPayment (sep r v) a b inA inB
    let totalPayment (numPaths : ℕ) (pathEdges : Fin numPaths → ℕ)
        (δ : (r : Fin numPaths) → Fin (pathEdges r + 1) → ℝ)
        (commit : (r : Fin numPaths) → Fin (pathEdges r) → ℝ)
        (sep : (r : Fin numPaths) → Fin (pathEdges r + 1) → Bool)
        (w : (r : Fin numPaths) → Fin (pathEdges r) → Bool) : ℝ :=
      ∑ r : Fin numPaths, ∑ v : Fin (pathEdges r + 1),
        δ r v * vertexPayment numPaths pathEdges commit sep w r v
    let nestedExpPayment (A B C u v : ℝ) : ℝ :=
      if v ≤ u then A * (u - v) + C * v else B * (v - u) + C * u
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (numPaths : ℕ) (pathEdges : Fin numPaths → ℕ)
      (δ : (r : Fin numPaths) → Fin (pathEdges r + 1) → ℝ),
      (∀ r v, 0 ≤ δ r v) →
      ∀ (commit : (r : Fin numPaths) → Fin (pathEdges r) → ℝ),
      (∀ r e, 0 ≤ commit r e) →
      ∀ (proj : (r : Fin numPaths) → Fin (pathEdges r) → (H →L[ℝ] H)),
      (∀ r e, IsOrthogonalProj (proj r e)) →
      ∀ (sep : (r : Fin numPaths) → Fin (pathEdges r + 1) → Bool),
      (∀ r (v : Fin (pathEdges r + 1)) (h₁ : 0 < v.val) (h₂ : v.val < pathEdges r),
        sep r v = true →
          OrthRanges (proj r ⟨v.val - 1, Nat.lt_trans (Nat.sub_lt h₁ Nat.zero_lt_one) h₂⟩)
            (proj r ⟨v.val, h₂⟩)) →
      ∀ (w₀ : (r : Fin numPaths) → Fin (pathEdges r) → Bool),
      (∀ w : (r : Fin numPaths) → Fin (pathEdges r) → Bool,
        totalPayment numPaths pathEdges δ commit sep w₀ ≤
          totalPayment numPaths pathEdges δ commit sep w) →
      ∀ Z : (r : Fin numPaths) → Fin (pathEdges r + 1) → H,
      (∀ r (e : Fin (pathEdges r)),
        commit r e ≤ ‖proj r e (Z r e.castSucc - Z r e.succ)‖ ^ 2) →
      totalPayment numPaths pathEdges δ commit sep w₀ ≤
        ∑ r : Fin numPaths, ∑ v : Fin (pathEdges r + 1), δ r v * ‖Z r v‖ ^ 2) ∧
    (∀ a b A B C : ℝ, 0 < b → b ≤ a → 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ((∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        nestedExpPayment A B C u v ≤ (1 / 2) * max (a * u) (b * v)) ↔
      (A ≤ a / 2 ∧ B ≤ b / 2 ∧ C ≤ a / 2 ∧ (a - b) * B + b * C ≤ a * b / 2))) ∧
    (∀ a b : ℝ, 0 < b → b < a →
      let A := a / 2
      let B := b / 4
      let C := (a + b) / 4
      A = a / 2 ∧ (a - b) * B + b * C = a * b / 2 ∧
      B ≤ b / 2 ∧ C ≤ a / 2 ∧
      (∀ A' > A, ¬ (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        nestedExpPayment A' B C u v ≤ (1 / 2) * max (a * u) (b * v))) ∧
      (∀ B' > B, ¬ (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        nestedExpPayment A B' C u v ≤ (1 / 2) * max (a * u) (b * v))) ∧
      (∀ C' > C, ¬ (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        nestedExpPayment A B C' u v ≤ (1 / 2) * max (a * u) (b * v)))) ∧
    (let numPaths : ℕ := 1
      let pathEdges : Fin 1 → ℕ := fun _ => 1
      let δ : (r : Fin 1) → Fin (pathEdges r + 1) → ℝ := fun _ _ => 1
      let commit : (r : Fin 1) → Fin (pathEdges r) → ℝ := fun _ _ => 1
      let proj : (r : Fin 1) → Fin (pathEdges r) → (ℝ →L[ℝ] ℝ) :=
        fun _ _ => ContinuousLinearMap.id ℝ ℝ
      let Z : (r : Fin 1) → Fin (pathEdges r + 1) → ℝ :=
        fun _ v => if v.val = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
      (∀ r e, IsOrthogonalProj (proj r e)) ∧
      (∀ r e, ‖proj r e (Z r e.castSucc - Z r e.succ)‖ ^ 2 = commit r e) ∧
      (∀ (sep : (r : Fin 1) → Fin (pathEdges r + 1) → Bool)
         (w : (r : Fin 1) → Fin (pathEdges r) → Bool),
        (∃ r v,
          vertexPayment numPaths pathEdges commit sep w r v = 1 / 2 ∧
          ‖Z r v‖ ^ 2 = 1 / 4 ∧
          δ r v * vertexPayment numPaths pathEdges commit sep w r v > δ r v * ‖Z r v‖ ^ 2) ∧
        totalPayment numPaths pathEdges δ commit sep w =
          ∑ r : Fin 1, ∑ v : Fin (pathEdges r + 1), δ r v * ‖Z r v‖ ^ 2)) := by
  sorry

end DimensionFreePayment
end
