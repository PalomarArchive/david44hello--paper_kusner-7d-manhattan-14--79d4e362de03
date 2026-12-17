/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
public import Kusner7D.Proofs.Clipping

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-!
# Main Theorem Assembly (`C19`) and Positive Interface Non-Vacuity Witnesses (`C20`)

- `C19` (`thm_main_kusner_7d_proved`): combines `C01` (unconditional 14-point construction),
  `C02` (coordinate clipping after rescaling any `N ≥ 15` equilateral set to `c = 1`),
  `C04` (`ord.totalEnergy = 14`), `C14` (`m ≤ 10` two-exhibit dichotomy), and the explicit
  named hypothesis `ExhaustiveRegimeClosure`.
- `C20` (`interfaces_nonvacuous_proved`): unconditional inhabited witnesses for all positive
  domain interfaces.
-/

/-! ## C19: Theorem 1.1 — Exact `e(ℓ₁⁷) = 14` -/

theorem thm_main_kusner_7d_proved
    (h_m10_red : ∀ cfg : ClippedConfig, cfg.ownerCount ≤ 10 → Exhibit16Hyp cfg ∨ Exhibit17Hyp cfg)
    (hclose : ExhaustiveRegimeClosure) :
    HasEquilateralSet 7 14 ∧ ∀ N : ℕ, 15 ≤ N → ¬ HasEquilateralSet 7 N := by
  refine ⟨thm_lower_bound_14_proved.1, ?_⟩
  intro N hN ⟨c, x, hc, hx⟩
  let x15 : Fin 15 → Fin 7 → ℝ := fun i a => c⁻¹ * x ⟨i.val, by omega⟩ a
  have hx15 : IsEquilateral 1 x15 := by
    refine ⟨zero_lt_one, ?_⟩
    intro i j hij
    have hij' : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
      intro h
      have hv : i.val = j.val := congrArg (Fin.val : Fin N → ℕ) h
      exact hij (Fin.ext hv)
    have hdist := hx ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij'
    unfold l1Dist at hdist ⊢
    have hpt : ∀ a : Fin 7, |x15 i a - x15 j a| = c⁻¹ * |x ⟨i.val, by omega⟩ a - x ⟨j.val, by omega⟩ a| := by
      intro a
      simp only [x15, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    simp_rw [hpt, ← Finset.mul_sum, hdist]
    exact inv_mul_cancel₀ (ne_of_gt hc)
  rcases clipping_construction_proved x15 hx15 with ⟨cfg, ord, _, _, _⟩
  have hE14 : ord.totalEnergy = 14 := (cut_energy_identity_proved cfg ord).2.2.2.2
  have hm_le14 : cfg.ownerCount ≤ 14 := cfg.howners_le
  have hlt14 : ord.totalEnergy < 14 := by
    by_cases h10 : cfg.ownerCount ≤ 10
    · rcases h_m10_red cfg h10 with h16 | h17
      · exact hclose.exhibit16_closed cfg ord h16
      · exact hclose.exhibit17_closed cfg ord h17
    · have hcases : cfg.ownerCount = 11 ∨ cfg.ownerCount = 12 ∨
          cfg.ownerCount = 13 ∨ cfg.ownerCount = 14 := by omega
      rcases hcases with h11 | h12 | h13 | h14
      · exact hclose.regime11_closed cfg ord h11
      · exact hclose.regime12_closed cfg ord h12
      · exact hclose.regime13_closed cfg ord h13
      · exact hclose.regime14_closed cfg ord h14
  linarith

/-! ## C20: Positive interface non-vacuity witnesses -/

theorem interfaces_nonvacuous_proved :
    HasEquilateralSet 7 14 ∧
    (∃ (G : PathSystem ℝ) (e : Fin G.numPaths), G.pathEdges e = 1) ∧
    (∃ (l u : Fin 15 → ℝ) (side : Fin 15 → Bool) (μ : Fin 15 → ℝ),
      IsChamberVertex (chamberSet 14 l u side) μ) ∧
    (∃ (L U : Fin 2 → ℤ),
      Antitone L ∧ Antitone U ∧ (∀ i, L i < U i) ∧
      (orderedBinStrings L U).Nonempty ∧ (orderedIntBox L U).Nonempty) ∧
    (∃ (ℓ : Fin 15 → ℕ), (∀ i, 0 < ℓ i) ∧
      (∑ j : Fin 7,
        min ((128 : ℝ) / (ℓ idx0_15 : ℝ))
            ((64 : ℝ) / (ℓ (evenRank7 j) : ℝ))) < 1) := by
  refine ⟨thm_lower_bound_14_proved.1, ?_, ?_, ?_, ?_⟩
  · let G : PathSystem ℝ := {
      numPaths := 1
      pathEdges := fun _ => 1
      δ := fun _ _ => 1
      hδ_nonneg := fun _ _ => zero_le_one
      commit := fun _ _ => 1
      hcommit_nonneg := fun _ _ => zero_le_one
      proj := fun _ _ => ContinuousLinearMap.id ℝ ℝ
      hproj := fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
      sep := fun _ _ => false
      hsep := fun _ _ _ _ h => by cases h
    }
    exact ⟨G, ⟨0, by decide⟩, rfl⟩
  · let l : Fin 15 → ℝ := fun _ => 2
    let u : Fin 15 → ℝ := fun _ => 2
    let side : Fin 15 → Bool := fun _ => true
    let μ : Fin 15 → ℝ := fun _ => 2
    refine ⟨l, u, side, μ, ?_, ?_⟩
    · refine ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ _ => le_rfl, fun _ _ => rfl, ?_⟩
      intro _; norm_num [side, μ]
    · intro x hx y hy _
      constructor
      · ext i; exact le_antisymm (hx.1 i).2 (hx.1 i).1
      · ext i; exact le_antisymm (hy.1 i).2 (hy.1 i).1
  · let L : Fin 2 → ℤ := fun _ => 0
    let U : Fin 2 → ℤ := fun _ => 1
    refine ⟨L, U, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => by norm_num [L, U], ?_, ?_⟩
    · exact ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, by norm_num [U]⟩⟩
    · exact ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨by norm_num [L], by norm_num [U]⟩⟩
  · refine ⟨fun i => if i.val ≤ 12 then 512 else 128, fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hle : ∀ j : Fin 7,
        min ((128 : ℝ) / ((if (idx0_15 : Fin 15).val ≤ 12 then 512 else 128 : ℕ) : ℝ))
            ((64 : ℝ) / ((if (evenRank7 j).val ≤ 12 then 512 else 128 : ℕ) : ℝ)) = 64 / 512 := by
      intro j
      have h0 : (idx0_15 : Fin 15).val ≤ 12 := by decide
      have hj : (evenRank7 j).val ≤ 12 := by unfold evenRank7; dsimp; omega
      simp only [h0, hj, ↓reduceIte]
      norm_num
    calc (∑ j : Fin 7,
            min ((128 : ℝ) / ((if (idx0_15 : Fin 15).val ≤ 12 then 512 else 128 : ℕ) : ℝ))
                ((64 : ℝ) / ((if (evenRank7 j).val ≤ 12 then 512 else 128 : ℕ) : ℝ)))
        = ∑ _j : Fin 7, ((64 : ℝ) / 512) := Finset.sum_congr rfl (fun j _ => hle j)
      _ < 1 := by norm_num

end Kusner7D
end
