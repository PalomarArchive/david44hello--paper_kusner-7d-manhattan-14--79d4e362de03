-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Kusner7D.Paper.Statements

/-!
# Proof of the Standalone `DimensionFreePayment` Comparison Theorem

Proves `DimensionFreePayment.dimension_free_path_payment` with zero top-level
custom definitions, zero open proofs, and only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) by privately importing
`Kusner7D.Paper.Statements`.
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
  intro pairPayment IsOrthogonalProj OrthRanges vertexPayment totalPayment nestedExpPayment
  have hmain := Kusner7D.thm_dim_free
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ numPaths pathEdges δ hδ commit hcommit proj hproj sep hsep w₀ hw₀ Z hadm
    let G : Kusner7D.PathSystem H :=
      { numPaths := numPaths
        pathEdges := pathEdges
        δ := δ
        hδ_nonneg := hδ
        commit := commit
        hcommit_nonneg := hcommit
        proj := proj
        hproj := hproj
        sep := sep
        hsep := fun r v h₁ h₂ hs => hsep r v h₁ h₂ hs }
    exact hmain.1 H G w₀ hw₀ Z hadm
  · exact hmain.2.1
  · intro a b hb hba
    have hsat := hmain.2.2.1 a b hb hba
    dsimp only at hsat ⊢
    refine ⟨hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2.1, ?_, ?_, ?_⟩
    · intro A' hA' hbound
      have hpoly := (hmain.2.1 a b A' (b / 4) ((a + b) / 4) hb (le_of_lt hba)
        (by linarith) (by linarith) (by linarith)).mp hbound
      exact hsat.2.2.2.2.1 A' hA' hpoly.1
    · intro B' hB' hbound
      have hpoly := (hmain.2.1 a b (a / 2) B' ((a + b) / 4) hb (le_of_lt hba)
        (by linarith) (by linarith) (by linarith)).mp hbound
      exact hsat.2.2.2.2.2.1 B' hB' hpoly.2.2.2
    · intro C' hC' hbound
      have hpoly := (hmain.2.1 a b (a / 2) (b / 4) C' hb (le_of_lt hba)
        (by linarith) (by linarith) (by linarith)).mp hbound
      exact hsat.2.2.2.2.2.2 C' hC' hpoly.2.2.2
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro r e
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    · intro r e
      have hre : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      have hee : e = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hre; subst hee
      simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs]
      norm_num
    · intro sep w
      have h0 : vertexPayment 1 (fun _ => 1) (fun _ _ => 1) sep w 0 0 =
          if !(w 0 0) then 1 / 2 else 0 := by
        dsimp only [vertexPayment, pairPayment]
        have hv0 : ((0 : Fin (1 + 1)) : ℕ) = 0 := rfl
        simp only [hv0, lt_self_iff_false, Nat.zero_lt_one, ↓reduceDIte, true_or, or_true, ↓reduceIte]
        change ((if false = true then (0 : ℝ) else 0) +
            (if (!(w 0 0)) = true then (1 : ℝ) else 0)) / 2 =
          if (!(w 0 0)) = true then 1 / 2 else 0
        cases w 0 0 <;> norm_num
      have h1 : vertexPayment 1 (fun _ => 1) (fun _ _ => 1) sep w 0 1 =
          if w 0 0 then 1 / 2 else 0 := by
        dsimp only [vertexPayment, pairPayment]
        have hv1 : ((1 : Fin (1 + 1)) : ℕ) = 1 := rfl
        simp only [hv1, Nat.zero_lt_one, lt_self_iff_false, ↓reduceDIte, or_true, ↓reduceIte]
        change ((if w 0 0 = true then (1 : ℝ) else 0) +
            (if false = true then (0 : ℝ) else 0)) / 2 =
          if w 0 0 = true then 1 / 2 else 0
        cases w 0 0 <;> norm_num
      constructor
      · cases hw : w 0 0
        · refine ⟨0, 0, ?_, ?_, ?_⟩
          · simp [h0, hw]
          · norm_num
          · simp [h0, hw]; norm_num
        · refine ⟨0, 1, ?_, ?_, ?_⟩
          · simp [h1, hw]
          · norm_num
          · simp [h1, hw]; norm_num
      · simp only [totalPayment, Fin.sum_univ_one, one_mul]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
        cases w 0 0 <;> norm_num

end DimensionFreePayment
end
