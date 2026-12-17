/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
public import Kusner7D.Proofs.Clipping
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-!
# Section 3 Proofs: Quadratic Isometry, Finite-Minimum Cancellation, and Dimension-Free Scope

Unconditional pure-Mathlib proofs of `C06`, `C07`, and `C08`.
-/

/-! ## C06: Proposition 3.1 — Exact quadratic isometry and axis-leakage identity -/

private lemma stepSet_mem_iff {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (j : Fin 13) (i : Fin 15) :
    i ∈ ord.stepSet a j ↔ ord.stepOf a i = j := by
  unfold AxisOrdering.stepSet AxisOrdering.stepOf idx0_15 idx1_15 idx13_15 idx14_15 idx0_13 idx12_13
  set p := (ord.perm a).symm i
  have hp : ord.perm a p = i := (ord.perm a).apply_symm_apply i
  have hinj : ∀ q : Fin 15, i = ord.perm a q ↔ p = q := fun q => by
    constructor
    · intro h; rw [← hp] at h; exact (ord.perm a).injective h
    · intro h; rw [← hp, h]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, hinj]
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq]
    constructor
    · rintro (h | h)
      · have hp0 : ((ord.perm a).symm i).val = 0 := congrArg Fin.val h
        simp [hp0]
      · have hp1 : ((ord.perm a).symm i).val = 1 := congrArg Fin.val h
        simp [hp1]
    · intro h
      split_ifs at h with h1 h2
      · have : p.val = 0 ∨ p.val = 1 := by omega
        rcases this with h0 | h1'
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1'
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this
  · by_cases hj11 : j.val ≤ 11
    · simp only [hj0, hj11, ↓reduceIte, ↓reduceDIte, Finset.mem_singleton, hinj]
      constructor
      · intro h
        have hpv : ((ord.perm a).symm i).val = j.val + 1 := congrArg Fin.val h
        have h1 : ¬ (((ord.perm a).symm i).val ≤ 1) := by omega
        have h2 : ((ord.perm a).symm i).val ≤ 12 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        ext; simp [hpv]
      · intro h
        split_ifs at h with h1 h2
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this; ext; simp; omega
        · have := congrArg Fin.val h; simp at this; omega
    · simp only [hj0, hj11, ↓reduceIte, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton, hinj]
      have hj12 : j = ⟨12, by omega⟩ := Fin.ext (by show j.val = 12; have := j.isLt; omega)
      rw [hj12]
      constructor
      · rintro (h | h)
        · have hp13 : ((ord.perm a).symm i).val = 13 := congrArg Fin.val h
          simp [hp13]
        · have hp14 : ((ord.perm a).symm i).val = 14 := congrArg Fin.val h
          simp [hp14]
      · intro h
        split_ifs at h with h1 h2
        · have := congrArg Fin.val h; simp at this
        · have := congrArg Fin.val h; simp at this; omega
        · have : p.val = 13 ∨ p.val = 14 := by have := p.isLt; omega
          rcases this with h13 | h14
          · left; exact Fin.ext h13
          · right; exact Fin.ext h14

private lemma stepMass_pos {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (j : Fin 13) : 0 < ord.stepMass a j := by
  have hmu := (lem_radii_proved cfg).2.2.2.2
  have hne : (ord.stepSet a j).Nonempty := by
    unfold AxisOrdering.stepSet
    split_ifs <;> simp
  rcases hne with ⟨i₀, hi₀⟩
  have hge : cfg.mu i₀ ≤ ord.stepMass a j :=
    Finset.single_le_sum (fun i _ => by linarith [(hmu i).1]) hi₀
  linarith [(hmu i₀).1]

private lemma sum_stepSet_eq {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (g : Fin 15 → ℝ) :
    (∑ i : Fin 15, g i) = ∑ j : Fin 13, ∑ i ∈ ord.stepSet a j, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := ord.stepOf a) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro j _
  congr 1; ext i
  simp [stepSet_mem_iff]

private lemma sum_prefix_eq_steps {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (k : Fin 12) (g : Fin 15 → ℝ) :
    (∑ i ∈ ord.prefixSet a k, g i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 13 => j.val ≤ k.val), ∑ i ∈ ord.stepSet a j, g i := by
  have hmaps : ∀ i ∈ ord.prefixSet a k,
      ord.stepOf a i ∈ Finset.univ.filter (fun j : Fin 13 => j.val ≤ k.val) := by
    intro i hi
    simp only [AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AxisOrdering.stepOf, idx0_13, idx12_13]
    split_ifs <;> simp <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  congr 1; ext i
  simp only [Finset.mem_filter, stepSet_mem_iff, AxisOrdering.prefixSet, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← h] at hj
    simp only [AxisOrdering.stepOf, idx0_13, idx12_13] at hj
    split_ifs at hj <;> simp at hj <;> omega

private lemma sum_extHeight_diff_prefix (φ : Fin 12 → ℝ) (k : Fin 12) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin 13 => j.val ≤ k.val),
      (extHeight φ j.val - extHeight φ (j.val - 1))) = φ k := by
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin 13 => j.val ≤ k.val),
      (extHeight φ j.val - extHeight φ (j.val - 1))) =
      ∑ m ∈ Finset.range (k.val + 1), (extHeight φ (m : ℤ) - extHeight φ ((m : ℤ) - 1)) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
    · intro j _; rfl
  rw [hbij]
  have htel : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
      (extHeight φ (m : ℤ) - extHeight φ ((m : ℤ) - 1))) = extHeight φ (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [extHeight]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
      rw [this]; ring
  rw [htel k.val]
  have hk_lt : (k.val : ℤ) < 12 := Int.ofNat_lt.mpr k.isLt
  simp [extHeight, hk_lt]

private lemma sum_extHeight_diff_all (φ : Fin 12 → ℝ) :
    (∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1))) = 0 := by
  have htel : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
      (extHeight φ (m : ℤ) - extHeight φ ((m : ℤ) - 1))) = extHeight φ (n : ℤ) := by
    intro n
    induction n with
    | zero => simp [extHeight]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
      rw [this]; ring
  have hbij : (∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1))) =
      ∑ m ∈ Finset.range 13, (extHeight φ (m : ℤ) - extHeight φ ((m : ℤ) - 1)) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.isLt
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl
  rw [hbij, htel 12]
  simp [extHeight]

theorem prop_isometry_proved (cfg : ClippedConfig) (ord : AxisOrdering cfg) :
    (∀ f : Fin 15 → ℝ, (∑ i : Fin 15, cfg.mu i * f i) = 0 →
      (∑ a : Fin 7, ∑ k : Fin 12, ord.gap a k * (∑ i ∈ ord.prefixSet a k, cfg.mu i * f i) ^ 2) =
      ∑ i : Fin 15, cfg.mu i * (f i) ^ 2) ∧
    (∀ (a : Fin 7) (φ : Fin 12 → ℝ),
      (∑ i : Fin 15, cfg.mu i * ord.axisTestVec a φ i) = 0 ∧
      (∑ k : Fin 12, ord.gap a k * (φ k) ^ 2) +
        (∑ b ∈ Finset.univ.erase a, ∑ k : Fin 12,
          ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec a φ i) ^ 2) =
      ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j) ∧
    (∀ (b c : Fin 7) (φ : Fin 12 → ℝ) (p : Fin 11),
      let i := ord.perm b (interiorPos p)
      let Pminus := ord.prefixSet b (prefixBefore p)
      let Pplus := ord.prefixSet b (prefixAfter p)
      (∀ j : Fin 15, j ≠ i → ord.stepOf c i = idx0_13 → ord.stepOf c j = idx0_13 →
        |ord.normLeakage c φ Pplus - ord.normLeakage c φ Pminus| =
          (cfg.mu i / (cfg.mu i + cfg.mu j)) * |φ idx0_12 / Real.sqrt cfg.totalMass|) ∧
      (∀ j : Fin 15, j ≠ i → ord.stepOf c i = idx12_13 → ord.stepOf c j = idx12_13 →
        |ord.normLeakage c φ Pplus - ord.normLeakage c φ Pminus| =
          (cfg.mu i / (cfg.mu i + cfg.mu j)) * |φ idx11_12 / Real.sqrt cfg.totalMass|)) := by
  have hrad := lem_radii_proved cfg
  have hpart1 : ∀ f : Fin 15 → ℝ, (∑ i : Fin 15, cfg.mu i * f i) = 0 →
      (∑ a : Fin 7, ∑ k : Fin 12, ord.gap a k * (∑ i ∈ ord.prefixSet a k, cfg.mu i * f i) ^ 2) =
      ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
    intro f hf0
    have hcut := weighted_dist_eq_cut_sum cfg ord
      (fun i j => -(cfg.mu i * cfg.mu j * f i * f j)) (fun i j => by ring)
    have hrhs : (∑ a : Fin 7, ∑ k : Fin 12, ord.gap a k *
        (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k,
          -(cfg.mu i * cfg.mu j * f i * f j))) =
        ∑ a : Fin 7, ∑ k : Fin 12, ord.gap a k * (∑ i ∈ ord.prefixSet a k, cfg.mu i * f i) ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro k _
      congr 1
      have hcomp : (∑ j ∈ Finset.univ \ ord.prefixSet a k, cfg.mu j * f j) =
          -(∑ i ∈ ord.prefixSet a k, cfg.mu i * f i) := by
        have := Finset.sum_sdiff (s₁ := ord.prefixSet a k) (s₂ := Finset.univ)
          (Finset.subset_univ _) (f := fun i => cfg.mu i * f i)
        linarith
      calc (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k,
              -(cfg.mu i * cfg.mu j * f i * f j))
          = ∑ i ∈ ord.prefixSet a k,
              -(cfg.mu i * f i) * (∑ j ∈ Finset.univ \ ord.prefixSet a k, cfg.mu j * f j) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = (∑ i ∈ ord.prefixSet a k, -(cfg.mu i * f i)) *
              (-(∑ i ∈ ord.prefixSet a k, cfg.mu i * f i)) := by
            rw [← Finset.sum_mul, hcomp]
        _ = (∑ i ∈ ord.prefixSet a k, cfg.mu i * f i) ^ 2 := by
            rw [Finset.sum_neg_distrib]; ring
    have hlhs : (∑ i : Fin 15, ∑ j : Fin 15,
        if i < j then -(cfg.mu i * cfg.mu j * f i * f j) * l1Dist (cfg.y i) (cfg.y j) else 0) =
        ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
      have hpair : ∀ i j : Fin 15, i ≠ j →
          -(cfg.mu i * cfg.mu j * f i * f j) * l1Dist (cfg.y i) (cfg.y j) =
            -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) := by
        intro i j hij
        have hst := cfg.hstar i j hij
        change l1Dist (cfg.y i) (cfg.y j) = cfg.r i + cfg.r j at hst
        rw [hst]
        have hri : cfg.r i ≠ 0 := by linarith [(hrad.2.1 i).1]
        have hrj : cfg.r j ≠ 0 := by linarith [(hrad.2.1 j).1]
        simp only [ClippedConfig.mu]
        field_simp [hri, hrj]
      have hhalf : (∑ i : Fin 15, ∑ j : Fin 15,
          if i < j then -(cfg.mu i * cfg.mu j * f i * f j) * l1Dist (cfg.y i) (cfg.y j) else 0) =
          (1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15,
            if i ≠ j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0 := by
        have hrew : (∑ i : Fin 15, ∑ j : Fin 15,
            if i < j then -(cfg.mu i * cfg.mu j * f i * f j) * l1Dist (cfg.y i) (cfg.y j) else 0) =
            ∑ i : Fin 15, ∑ j : Fin 15,
              if i < j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          split_ifs with h
          · exact hpair i j (ne_of_lt h)
          · rfl
        rw [hrew]
        have hsplit : (∑ i : Fin 15, ∑ j : Fin 15,
            if i ≠ j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) =
            (∑ i : Fin 15, ∑ j : Fin 15,
              if i < j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) +
            (∑ i : Fin 15, ∑ j : Fin 15,
              if j < i then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij, ne_of_lt hij, not_lt.mpr (le_of_lt hij)]
          · simp
          · simp [hji, ne_of_gt hji, not_lt.mpr (le_of_lt hji)]
        have hswap : (∑ i : Fin 15, ∑ j : Fin 15,
            if j < i then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) =
            ∑ i : Fin 15, ∑ j : Fin 15,
              if i < j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        rw [hsplit, hswap]; ring
      rw [hhalf]
      have hfull : (∑ i : Fin 15, ∑ j : Fin 15,
          if i ≠ j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) =
          2 * ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
        have hsep : ∀ i j : Fin 15,
            (if i ≠ j then -(cfg.mu j * f i * f j + cfg.mu i * f i * f j) else 0) =
            -(cfg.mu j * f i * f j) - (cfg.mu i * f i * f j) +
              if i = j then 2 * cfg.mu i * (f i) ^ 2 else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin 15, ∑ j : Fin 15, -(cfg.mu j * f i * f j)) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have : (∑ j : Fin 15, -(cfg.mu j * f i * f j)) = -f i * (∑ j : Fin 15, cfg.mu j * f j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          rw [this, hf0, mul_zero]
        have h2 : (∑ i : Fin 15, ∑ j : Fin 15, cfg.mu i * f i * f j) = 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero; intro j _
          have : (∑ i : Fin 15, cfg.mu i * f i * f j) = f j * (∑ i : Fin 15, cfg.mu i * f i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this, hf0, mul_zero]
        have h3 : (∑ i : Fin 15, ∑ j : Fin 15, if i = j then 2 * cfg.mu i * (f i) ^ 2 else 0) =
            2 * ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_ite_eq]; simp; ring
        rw [h1, h2, h3]; ring
      rw [hfull]; ring
    rw [← hrhs, ← hcut, hlhs]
  refine ⟨hpart1, ?_, ?_⟩
  · intro a φ
    have hstep_sum : ∀ j : Fin 13,
        (∑ i ∈ ord.stepSet a j, cfg.mu i * ord.axisTestVec a φ i) =
          extHeight φ j.val - extHeight φ (j.val - 1) := by
      intro j
      have hconst : ∀ i ∈ ord.stepSet a j,
          cfg.mu i * ord.axisTestVec a φ i =
            cfg.mu i * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) := by
        intro i hi
        rw [stepSet_mem_iff] at hi
        simp only [AxisOrdering.axisTestVec, hi]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      change ord.stepMass a j * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) = _
      exact mul_div_cancel₀ _ (ne_of_gt (stepMass_pos ord a j))
    have hmean0 : (∑ i : Fin 15, cfg.mu i * ord.axisTestVec a φ i) = 0 := by
      rw [sum_stepSet_eq ord a]
      simp_rw [hstep_sum]
      exact sum_extHeight_diff_all φ
    refine ⟨hmean0, ?_⟩
    have hiso := hpart1 (ord.axisTestVec a φ) hmean0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hiso
    have ha_term : (∑ k : Fin 12,
        ord.gap a k * (∑ i ∈ ord.prefixSet a k, cfg.mu i * ord.axisTestVec a φ i) ^ 2) =
        ∑ k : Fin 12, ord.gap a k * (φ k) ^ 2 := by
      apply Finset.sum_congr rfl; intro k _
      congr 2
      rw [sum_prefix_eq_steps ord a k]
      simp_rw [hstep_sum]
      exact sum_extHeight_diff_prefix φ k
    have hrhs_term : (∑ i : Fin 15, cfg.mu i * (ord.axisTestVec a φ i) ^ 2) =
        ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j := by
      rw [sum_stepSet_eq ord a]
      apply Finset.sum_congr rfl; intro j _
      have hconst : ∀ i ∈ ord.stepSet a j,
          cfg.mu i * (ord.axisTestVec a φ i) ^ 2 =
            cfg.mu i * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) ^ 2 := by
        intro i hi
        rw [stepSet_mem_iff] at hi
        simp only [AxisOrdering.axisTestVec, hi]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      have hmne : ord.stepMass a j ≠ 0 := ne_of_gt (stepMass_pos ord a j)
      change ord.stepMass a j * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) ^ 2 = _
      field_simp [hmne]
    rw [ha_term, hrhs_term] at hiso
    exact hiso
  · intro b c φ p
    dsimp only [interiorPos, prefixBefore, prefixAfter, idx0_13, idx12_13, idx0_12, idx11_12]
    set i := ord.perm b ⟨p.val + 2, by omega⟩
    set Pminus := ord.prefixSet b p.castSucc
    set Pplus := ord.prefixSet b p.succ
    have hPdiff : Pplus = insert i Pminus ∧ i ∉ Pminus := by
      constructor
      · ext u
        simp only [Pplus, Pminus, AxisOrdering.prefixSet, Finset.mem_insert,
                   Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
        have hu : u = i ↔ ((ord.perm b).symm u).val = p.val + 2 := by
          constructor
          · intro h; rw [h]; simp [i]
          · intro h
            have h1 : (ord.perm b).symm u = ⟨p.val + 2, by omega⟩ := Fin.ext h
            calc u = ord.perm b ((ord.perm b).symm u) := ((ord.perm b).apply_symm_apply u).symm
              _ = i := by rw [h1]
        rw [hu]; omega
      · simp only [Pminus, AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, i,
                   Equiv.symm_apply_apply, Fin.val_mk, Fin.val_castSucc]
        omega
    have hjump_eq : ord.normLeakage c φ Pplus - ord.normLeakage c φ Pminus =
        (Real.sqrt cfg.totalMass)⁻¹ * (cfg.mu i * ord.axisTestVec c φ i) := by
      unfold AxisOrdering.normLeakage
      rw [hPdiff.1, Finset.sum_insert hPdiff.2]
      ring
    have hmu_pos : ∀ u : Fin 15, 0 < cfg.mu u := fun u => by linarith [(hrad.2.2.2.2 u).1]
    constructor
    · intro j hji hsi hsj
      have hset0 : ord.stepSet c ⟨0, by decide⟩ = {i, j} := by
        have hsub : ({i, j} : Finset (Fin 15)) ⊆ ord.stepSet c ⟨0, by decide⟩ := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [stepSet_mem_iff]
          rcases hu with rfl | rfl <;> assumption
        have hc2 : ({i, j} : Finset (Fin 15)).card = 2 := Finset.card_pair hji.symm
        have hc_step : (ord.stepSet c ⟨0, by decide⟩).card = 2 := by
          unfold AxisOrdering.stepSet idx0_15 idx1_15
          simp only [↓reduceIte]
          apply Finset.card_pair
          intro h; have := (ord.perm c).injective h; simp at this
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hsm : ord.stepMass c ⟨0, by decide⟩ = cfg.mu i + cfg.mu j := by
        unfold AxisOrdering.stepMass
        rw [hset0, Finset.sum_pair hji.symm]
      have htv : ord.axisTestVec c φ i = φ ⟨0, by decide⟩ / (cfg.mu i + cfg.mu j) := by
        simp only [AxisOrdering.axisTestVec, hsi, hsm, extHeight]
        norm_num
      rw [hjump_eq, htv]
      have hrew : (Real.sqrt cfg.totalMass)⁻¹ * (cfg.mu i * (φ ⟨0, by decide⟩ / (cfg.mu i + cfg.mu j))) =
          (cfg.mu i / (cfg.mu i + cfg.mu j)) * (φ ⟨0, by decide⟩ / Real.sqrt cfg.totalMass) := by ring
      rw [hrew, abs_mul, abs_of_pos (div_pos (hmu_pos i) (add_pos (hmu_pos i) (hmu_pos j)))]
    · intro j hji hsi hsj
      have hset12 : ord.stepSet c ⟨12, by decide⟩ = {i, j} := by
        have hsub : ({i, j} : Finset (Fin 15)) ⊆ ord.stepSet c ⟨12, by decide⟩ := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [stepSet_mem_iff]
          rcases hu with rfl | rfl <;> assumption
        have hc2 : ({i, j} : Finset (Fin 15)).card = 2 := Finset.card_pair hji.symm
        have hc_step : (ord.stepSet c ⟨12, by decide⟩).card = 2 := by
          have hdef : ord.stepSet c ⟨12, by decide⟩ =
              {ord.perm c idx13_15, ord.perm c idx14_15} := by
            unfold AxisOrdering.stepSet; norm_num
          rw [hdef]
          apply Finset.card_pair
          intro h; have := (ord.perm c).injective h; simp [idx13_15, idx14_15] at this
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hsm : ord.stepMass c ⟨12, by decide⟩ = cfg.mu i + cfg.mu j := by
        unfold AxisOrdering.stepMass
        rw [hset12, Finset.sum_pair hji.symm]
      have htv : ord.axisTestVec c φ i = -(φ ⟨11, by decide⟩) / (cfg.mu i + cfg.mu j) := by
        simp only [AxisOrdering.axisTestVec, hsi, hsm, extHeight]
        norm_num
      rw [hjump_eq, htv]
      have hrew : (Real.sqrt cfg.totalMass)⁻¹ * (cfg.mu i * (-(φ ⟨11, by decide⟩) / (cfg.mu i + cfg.mu j))) =
          -((cfg.mu i / (cfg.mu i + cfg.mu j)) * (φ ⟨11, by decide⟩ / Real.sqrt cfg.totalMass)) := by ring
      rw [hrew, abs_neg, abs_mul, abs_of_pos (div_pos (hmu_pos i) (add_pos (hmu_pos i) (hmu_pos j)))]

/-! ## Finite-interval nested expectation engine (used by both Theorem 3.3(a) and Theorem 3.2) -/

/-- Weighted Riemann sum of `g` at subinterval midpoints along a partition list `pts`. -/
private def segSum (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: tl => (y - x) * g ((x + y) / 2) + segSum g (y :: tl)

private lemma segSum_const (c : ℝ) :
    ∀ (x : ℝ) (tl : List ℝ),
      segSum (fun _ => c) (x :: tl) = ((x :: tl).getLast (List.cons_ne_nil _ _) - x) * c
  | x, [] => by simp [segSum]
  | x, y :: tl => by
    simp only [segSum, List.getLast_cons (List.cons_ne_nil y tl)]
    rw [segSum_const c y tl]
    ring

private lemma segSum_add (g₁ g₂ : ℝ → ℝ) :
    ∀ l : List ℝ, segSum (fun t => g₁ t + g₂ t) l = segSum g₁ l + segSum g₂ l
  | [] => by simp [segSum]
  | [_] => by simp [segSum]
  | x :: y :: tl => by simp only [segSum, segSum_add g₁ g₂ (y :: tl)]; ring

private lemma segSum_mul_left (c : ℝ) (g : ℝ → ℝ) :
    ∀ l : List ℝ, segSum (fun t => c * g t) l = c * segSum g l
  | [] => by simp [segSum]
  | [_] => by simp [segSum]
  | x :: y :: tl => by simp only [segSum, segSum_mul_left c g (y :: tl)]; ring

private lemma segSum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (l : List ℝ) :
    segSum (fun t => ∑ i ∈ s, g i t) l = ∑ i ∈ s, segSum (g i) l := by
  induction s using Finset.induction_on with
  | empty =>
    cases l with
    | nil => simp [segSum]
    | cons x tl => simp [segSum_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [segSum_add, ih]

private lemma segSum_mono {g₁ g₂ : ℝ → ℝ} (h : ∀ t, g₁ t ≤ g₂ t) :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → segSum g₁ l ≤ segSum g₂ l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | x :: y :: tl, hp => by
    simp only [segSum]
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
    have htl : (y :: tl).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hxy)) (segSum_mono h htl)

/-- A threshold `τ` is not strictly straddled by any adjacent pair in `l`. -/
private def NoStraddle (τ : ℝ) : List ℝ → Prop
  | [] => True
  | [_] => True
  | x :: y :: tl => ¬ (x < τ ∧ τ < y) ∧ NoStraddle τ (y :: tl)

private lemma noStraddle_of_mem {τ : ℝ} :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → τ ∈ l → NoStraddle τ l
  | [], _, h => by simp at h
  | [_], _, _ => trivial
  | x :: y :: tl, hp, hmem => by
    have hcons := List.pairwise_cons.mp hp
    have htl : (y :: tl).Pairwise (· ≤ ·) := hcons.2
    simp only [List.mem_cons] at hmem
    constructor
    · rintro ⟨h1, h2⟩
      rcases hmem with rfl | hmem'
      · exact lt_irrefl _ h1
      · rcases hmem' with rfl | hmem''
        · exact lt_irrefl _ h2
        · have hyτ : y ≤ τ := (List.pairwise_cons.mp htl).1 τ hmem''
          linarith
    · rcases hmem with rfl | hmem'
      · have hle_all : ∀ z ∈ y :: tl, τ ≤ z := hcons.1
        suffices ∀ (m : List ℝ), (∀ z ∈ m, τ ≤ z) → NoStraddle τ m from this (y :: tl) hle_all
        intro m
        induction m with
        | nil => intro _; trivial
        | cons a rest ih =>
          cases rest with
          | nil => intro _; trivial
          | cons b rest' =>
            intro hall
            refine ⟨fun ⟨h1, _⟩ => by linarith [hall a (List.mem_cons_self ..)], ?_⟩
            exact ih (fun z hz => hall z (List.mem_cons_of_mem a hz))
      · exact noStraddle_of_mem htl (List.mem_cons.mpr hmem')

private lemma segSum_congr_avoid {g₁ g₂ : ℝ → ℝ} (S : List ℝ) :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → (∀ τ ∈ S, NoStraddle τ l) →
      (∀ t, (∀ τ ∈ S, t ≠ τ) → g₁ t = g₂ t) → segSum g₁ l = segSum g₂ l
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | x :: y :: tl, hp, hns, hfg => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
    have htl : (y :: tl).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have ih := segSum_congr_avoid S htl (fun τ hτ => (hns τ hτ).2) hfg
    simp only [segSum, ih]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · congr 2
      apply hfg
      intro τ hτ heq
      exact (hns τ hτ).1 ⟨by linarith, by linarith⟩

private lemma segSum_lt_indicator (τ : ℝ) :
    ∀ (x : ℝ) (tl : List ℝ),
      (x :: tl).Pairwise (· ≤ ·) → NoStraddle τ (x :: tl) →
      segSum (fun t => if t < τ then (1 : ℝ) else 0) (x :: tl) =
        min ((x :: tl).getLast (List.cons_ne_nil _ _)) τ - min x τ
  | x, [], _, _ => by simp [segSum]
  | x, y :: tl, hp, hns => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
    have htl : (y :: tl).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    simp only [segSum, List.getLast_cons (List.cons_ne_nil y tl)]
    rw [segSum_lt_indicator τ y tl htl hns.2]
    have hstep : (y - x) * (if (x + y) / 2 < τ then (1 : ℝ) else 0) = min y τ - min x τ := by
      by_cases hyτ : y ≤ τ
      · rw [min_eq_left hyτ, min_eq_left (hxy.trans hyτ)]
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · rw [if_pos (by linarith)]; ring
      · push Not at hyτ
        have hτx : τ ≤ x := by
          by_contra hlt; push Not at hlt; exact hns.1 ⟨hlt, hyτ⟩
        rw [min_eq_right (le_of_lt hyτ), min_eq_right hτx, if_neg (by linarith)]; ring
    rw [hstep]; ring

private lemma segSum_gt_indicator (τ : ℝ) :
    ∀ (x : ℝ) (tl : List ℝ),
      (x :: tl).Pairwise (· ≤ ·) → NoStraddle τ (x :: tl) →
      segSum (fun t => if τ < t then (1 : ℝ) else 0) (x :: tl) =
        max ((x :: tl).getLast (List.cons_ne_nil _ _)) τ - max x τ
  | x, [], _, _ => by simp [segSum]
  | x, y :: tl, hp, hns => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
    have htl : (y :: tl).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    simp only [segSum, List.getLast_cons (List.cons_ne_nil y tl)]
    rw [segSum_gt_indicator τ y tl htl hns.2]
    have hstep : (y - x) * (if τ < (x + y) / 2 then (1 : ℝ) else 0) = max y τ - max x τ := by
      by_cases hτx : τ ≤ x
      · rw [max_eq_left hτx, max_eq_left (hτx.trans hxy)]
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · rw [if_pos (by linarith)]; ring
      · push Not at hτx
        have hyτ : y ≤ τ := by
          by_contra hlt; push Not at hlt; exact hns.1 ⟨hτx, hlt⟩
        rw [max_eq_right hyτ, max_eq_right (le_of_lt hτx), if_neg (by linarith)]; ring
    rw [hstep]; ring

private lemma segSum_pairPayment_nested (distinct : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : List ℝ)
    (inA inB : ℝ → Bool) (u v : ℝ) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hA : segSum (fun t => if inA t then (1 : ℝ) else 0) l = u)
    (hB : segSum (fun t => if inB t then (1 : ℝ) else 0) l = v)
    (hAB : segSum (fun t => if inA t && inB t then (1 : ℝ) else 0) l = min u v) :
    segSum (fun t => pairPayment distinct a b (inA t) (inB t)) l ≤
      if distinct = true ∨ a = 0 ∨ b = 0 then (a * u + b * v) / 2
      else (1 / 2) * max (a * u) (b * v) := by
  have hdecomp : ∀ (c10 c01 c11 : ℝ),
      (∀ inA' inB' : Bool,
        pairPayment distinct a b inA' inB' =
          c10 * (if inA' && !inB' then 1 else 0) +
          c01 * (if !inA' && inB' then 1 else 0) +
          c11 * (if inA' && inB' then 1 else 0)) →
      segSum (fun t => pairPayment distinct a b (inA t) (inB t)) l =
        c10 * (u - min u v) + c01 * (v - min u v) + c11 * min u v := by
    intro c10 c01 c11 hform
    have h10 : ∀ t : ℝ, (if inA t && !inB t then (1 : ℝ) else 0) =
        (if inA t then 1 else 0) - (if inA t && inB t then 1 else 0) := by
      intro t; cases inA t <;> cases inB t <;> simp
    have h01 : ∀ t : ℝ, (if !inA t && inB t then (1 : ℝ) else 0) =
        (if inB t then 1 else 0) - (if inA t && inB t then 1 else 0) := by
      intro t; cases inA t <;> cases inB t <;> simp
    have hpt : ∀ t : ℝ, pairPayment distinct a b (inA t) (inB t) =
        c10 * (if inA t then (1 : ℝ) else 0) +
        c01 * (if inB t then (1 : ℝ) else 0) +
        (c11 - c10 - c01) * (if inA t && inB t then (1 : ℝ) else 0) := by
      intro t; rw [hform (inA t) (inB t), h10 t, h01 t]; ring
    have heq : segSum (fun t => pairPayment distinct a b (inA t) (inB t)) l =
        segSum (fun t =>
          (c10 * (if inA t then (1 : ℝ) else 0) + c01 * (if inB t then (1 : ℝ) else 0)) +
          (c11 - c10 - c01) * (if inA t && inB t then (1 : ℝ) else 0)) l := by
      congr 1; ext t; exact hpt t
    rw [heq, segSum_add, segSum_add, segSum_mul_left, segSum_mul_left, segSum_mul_left, hA, hB, hAB]
    ring
  by_cases hcase : distinct = true ∨ a = 0 ∨ b = 0
  · rw [if_pos hcase]
    have hval := hdecomp (a / 2) (b / 2) ((a + b) / 2) (fun x y => by
      unfold pairPayment; rw [if_pos hcase]; cases x <;> cases y <;> simp <;> ring)
    rw [hval]; linarith
  · rw [if_neg hcase]
    push Not at hcase
    rcases hcase with ⟨_, ha0, hb0⟩
    have hcond : ¬ (distinct = true ∨ a = 0 ∨ b = 0) := by
      rintro (h | h | h) <;> contradiction
    by_cases hab : a > b
    · have hval := hdecomp (a / 2) (b / 4) ((a + b) / 4) (fun x y => by
        unfold pairPayment; rw [if_neg hcond, if_pos hab]; cases x <;> cases y <;> simp <;> ring)
      rw [hval]
      rcases le_total v u with hvu | huv
      · rw [min_eq_right hvu]
        have h1 : a / 2 * (u - v) + b / 4 * (v - v) + (a + b) / 4 * v ≤ a * u / 2 := by nlinarith
        linarith [le_max_left (a * u) (b * v)]
      · rw [min_eq_left huv]
        have h1 : a / 2 * (u - u) + b / 4 * (v - u) + (a + b) / 4 * u = (a * u + b * v) / 4 := by ring
        rw [h1]
        linarith [le_max_left (a * u) (b * v), le_max_right (a * u) (b * v)]
    · by_cases hba : b > a
      · have hval := hdecomp (a / 4) (b / 2) ((a + b) / 4) (fun x y => by
          unfold pairPayment; rw [if_neg hcond, if_neg hab, if_pos hba]; cases x <;> cases y <;> simp <;> ring)
        rw [hval]
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv]
          have h1 : a / 4 * (u - u) + b / 2 * (v - u) + (a + b) / 4 * u ≤ b * v / 2 := by nlinarith
          linarith [le_max_right (a * u) (b * v)]
        · rw [min_eq_right hvu]
          have h1 : a / 4 * (u - v) + b / 2 * (v - v) + (a + b) / 4 * v = (a * u + b * v) / 4 := by ring
          rw [h1]
          linarith [le_max_left (a * u) (b * v), le_max_right (a * u) (b * v)]
      · have heq_ab : a = b := le_antisymm (not_lt.mp hab) (not_lt.mp hba)
        have hval := hdecomp (a / 2) (a / 2) (a / 2) (fun x y => by
          unfold pairPayment; rw [if_neg hcond, if_neg hab, if_neg hba]; cases x <;> cases y <;> simp <;> ring)
        rw [hval, ← heq_ab]
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv]
          have : a / 2 * (u - u) + a / 2 * (v - u) + a / 2 * u = a * v / 2 := by ring
          rw [this]; linarith [le_max_right (a * u) (a * v)]
        · rw [min_eq_right hvu]
          have : a / 2 * (u - v) + a / 2 * (v - v) + a / 2 * v = a * u / 2 := by ring
          rw [this]; linarith [le_max_left (a * u) (a * v)]

/-! ## Orthogonal projection helper lemmas for Theorem 3.3(a) -/

private lemma orthProj_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : H →L[ℝ] H} (hR : IsOrthogonalProj R) (x : H) :
    ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hpyth : ‖x‖ ^ 2 = ‖R x‖ ^ 2 + ‖x - R x‖ ^ 2 := by
    have hsplit : x = R x + (x - R x) := by abel
    have horth : inner ℝ (R x) (x - R x) = 0 := by
      rw [inner_sub_right, hR.1 x (R x), hR.2 x, real_inner_comm, sub_self]
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]; ring
  linarith [sq_nonneg ‖x - R x‖]

private lemma orthProj_pair_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R₁ R₂ : H →L[ℝ] H} (hR₁ : IsOrthogonalProj R₁) (hR₂ : IsOrthogonalProj R₂)
    (horth : OrthRanges R₁ R₂) (x : H) :
    ‖R₁ x‖ ^ 2 + ‖R₂ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsum : IsOrthogonalProj (R₁ + R₂) := by
    constructor
    · intro u v
      simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hR₁.1, hR₂.1]
    · intro u
      simp only [ContinuousLinearMap.add_apply, map_add, hR₁.2, hR₂.2]
      have h12 : R₁ (R₂ u) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        have : ‖R₁ (R₂ u)‖ ^ 2 = inner ℝ (R₁ (R₁ (R₂ u))) (R₂ u) := by
          rw [← real_inner_self_eq_norm_sq, hR₁.1 (R₁ (R₂ u)) (R₂ u)]
        rw [this, horth]
      have h21 : R₂ (R₁ u) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        have : ‖R₂ (R₁ u)‖ ^ 2 = inner ℝ (R₁ u) (R₂ (R₂ (R₁ u))) := by
          rw [← real_inner_self_eq_norm_sq, ← hR₂.1 (R₂ (R₁ u)) (R₁ u), real_inner_comm]
        rw [this, horth]
      rw [h12, h21, add_zero, zero_add]
  have hle := orthProj_norm_sq_le hsum x
  simp only [ContinuousLinearMap.add_apply] at hle
  rw [norm_add_sq_real, horth x x] at hle
  linarith

private lemma norm_sub_sq_le_two_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 := norm_add_sq_real x y
  have h2 := norm_sub_sq_real x y
  linarith [sq_nonneg ‖x + y‖]

/-! ## C08: Theorem 3.3 — Dimension-free scope, sharp payment polytope, and pointwise failure -/

lemma thm_dim_free_a
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : PathSystem H) (w₀ : PathDirWord G)
    (hw₀ : ∀ w : PathDirWord G, G.totalPayment w₀ ≤ G.totalPayment w)
    (Z : (r : Fin G.numPaths) → Fin (G.pathEdges r + 1) → H)
    (hadm : ∀ r (e : Fin (G.pathEdges r)),
      G.commit r e ≤
        ‖G.proj r e (Z r ⟨e.val, by omega⟩ - Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) :
    G.totalPayment w₀ ≤
      ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1), G.δ r v * ‖Z r v‖ ^ 2 := by
  let π : (r : Fin G.numPaths) → Fin (G.pathEdges r) → ℝ := fun r e =>
    let X := G.proj r e (Z r ⟨e.val, by omega⟩)
    let Y := G.proj r e (Z r ⟨e.val + 1, by omega⟩)
    let den := ‖X‖ ^ 2 + ‖Y‖ ^ 2
    if den = 0 then 0 else ‖X‖ ^ 2 / den
  have hπ_bounds : ∀ r e, 0 ≤ π r e ∧ π r e ≤ 1 := by
    intro r e
    simp only [π]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hden_pos : 0 < ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
          ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
      exact ⟨div_nonneg (sq_nonneg _) (le_of_lt hden_pos),
             (div_le_one hden_pos).mpr (by linarith [sq_nonneg ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖])⟩
  have hπ_dom : ∀ r (e : Fin (G.pathEdges r)),
      G.commit r e * π r e / 2 ≤ ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 ∧
      G.commit r e * (1 - π r e) / 2 ≤ ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 := by
    intro r e
    have h2 : G.commit r e ≤ 2 * (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
        ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) := by
      have ha := hadm r e
      rw [map_sub] at ha
      exact ha.trans (norm_sub_sq_le_two_sum _ _)
    simp only [π]
    split_ifs with h0
    · have ha0 : G.commit r e = 0 := le_antisymm (by linarith) (G.hcommit_nonneg r e)
      rw [ha0]; constructor <;> simp [sq_nonneg]
    · have hden_pos : 0 < ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
          ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
      have h1sub : 1 - ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 /
          (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 + ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) =
          ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 /
          (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 + ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [h1sub]
      constructor
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : G.commit r e * (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 /
            (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 + ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2)) =
            (G.commit r e / (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
              ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2)) *
            ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 := by ring
        rw [this]
        have hratio : G.commit r e / (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
            ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) ≤ 2 :=
          (div_le_iff₀ hden_pos).mpr (by linarith)
        nlinarith [sq_nonneg ‖G.proj r e (Z r ⟨e.val, by omega⟩)‖]
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : G.commit r e * (‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 /
            (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 + ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2)) =
            (G.commit r e / (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
              ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2)) *
            ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2 := by ring
        rw [this]
        have hratio : G.commit r e / (‖G.proj r e (Z r ⟨e.val, by omega⟩)‖ ^ 2 +
            ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖ ^ 2) ≤ 2 :=
          (div_le_iff₀ hden_pos).mpr (by linarith)
        nlinarith [sq_nonneg ‖G.proj r e (Z r ⟨e.val + 1, by omega⟩)‖]
  let edgeThresholds : List ℝ :=
    (List.finRange G.numPaths).flatMap fun r =>
      (List.finRange (G.pathEdges r)).flatMap fun e => [π r e, 1 - π r e]
  let raw : List ℝ := 0 :: 1 :: edgeThresholds
  let pts : List ℝ := raw.mergeSort (· ≤ ·)
  have hraw_bounds : ∀ x ∈ raw, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [raw, edgeThresholds, List.mem_cons, List.mem_flatMap, List.mem_finRange,
               List.not_mem_nil, or_false, true_and] at hx
    rcases hx with rfl | rfl | ⟨r, e, rfl | rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hπ_bounds r e
    · have := hπ_bounds r e; constructor <;> linarith
  have hpts_perm : pts.Perm raw := List.mergeSort_perm raw (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort (le := fun x y : ℝ => decide (x ≤ y))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by rcases le_total a b with h | h <;> simp [h]) raw |>.imp (fun h => of_decide_eq_true h)
  have hpts_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 1 := fun x hx => hraw_bounds x (hpts_perm.subset hx)
  have h0_mem : (0 : ℝ) ∈ pts := hpts_perm.symm.subset (by simp [raw])
  have h1_mem : (1 : ℝ) ∈ pts := hpts_perm.symm.subset (by simp [raw])
  have hpts_ne : pts ≠ [] := List.ne_nil_of_mem h0_mem
  have hpts_head_eq : pts.head hpts_ne = 0 := by
    have hrec : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· ≤ ·) → (0 : ℝ) ∈ l →
        (∀ x ∈ l, 0 ≤ x) → l.head hne = 0 := by
      intro l hne hp h0 hnn
      cases l with
      | nil => exact absurd rfl hne
      | cons a tl =>
        simp only [List.head_cons]
        have ha_nn : 0 ≤ a := hnn a (List.mem_cons_self ..)
        have ha_le : a ≤ 0 := by
          rcases List.mem_cons.mp h0 with rfl | hm
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp).1 0 hm
        linarith
    exact hrec pts hpts_ne hpts_sorted h0_mem (fun x hx => (hpts_bounds x hx).1)
  have hpts_last_eq : pts.getLast hpts_ne = 1 := by
    have h1 : pts.getLast hpts_ne ≤ 1 := (hpts_bounds _ (List.getLast_mem hpts_ne)).2
    have h2 : 1 ≤ pts.getLast hpts_ne := by
      have hrec : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· ≤ ·) → ∀ z ∈ l, z ≤ l.getLast hne := by
        intro l hne hp z hz
        induction l with
        | nil => exact absurd rfl hne
        | cons a tl ih =>
          cases tl with
          | nil =>
            simp only [List.mem_singleton] at hz; subst hz; simp
          | cons b rest =>
            simp only [List.getLast_cons (List.cons_ne_nil b rest)]
            rcases List.mem_cons.mp hz with rfl | hm
            · exact (List.pairwise_cons.mp hp).1 _ (List.getLast_mem (List.cons_ne_nil b rest))
            · exact ih (List.cons_ne_nil b rest) (List.pairwise_cons.mp hp).2 hm
      exact hrec pts hpts_ne hpts_sorted 1 h1_mem
    linarith
  have hseg_lt : ∀ τ, τ ∈ pts → segSum (fun t => if t < τ then (1 : ℝ) else 0) pts = τ := by
    intro τ hτ
    cases h : pts with
    | nil => exact absurd h hpts_ne
    | cons x tl =>
      have hx0 : x = 0 := by simpa [h] using hpts_head_eq
      have hlast1 : (x :: tl).getLast (List.cons_ne_nil _ _) = 1 := by
        simpa [h] using hpts_last_eq
      rw [segSum_lt_indicator τ x tl (h ▸ hpts_sorted) (noStraddle_of_mem (h ▸ hpts_sorted) (h ▸ hτ)),
          hlast1, hx0]
      have hb := hpts_bounds τ hτ
      rw [min_eq_right hb.2, min_eq_left hb.1, sub_zero]
  have hseg_gt : ∀ τ, τ ∈ pts → segSum (fun t => if τ < t then (1 : ℝ) else 0) pts = 1 - τ := by
    intro τ hτ
    cases h : pts with
    | nil => exact absurd h hpts_ne
    | cons x tl =>
      have hx0 : x = 0 := by simpa [h] using hpts_head_eq
      have hlast1 : (x :: tl).getLast (List.cons_ne_nil _ _) = 1 := by
        simpa [h] using hpts_last_eq
      rw [segSum_gt_indicator τ x tl (h ▸ hpts_sorted) (noStraddle_of_mem (h ▸ hpts_sorted) (h ▸ hτ)),
          hlast1, hx0]
      have hb := hpts_bounds τ hτ
      rw [max_eq_left hb.2, max_eq_right hb.1]
  have hseg_const1 : ∀ c : ℝ, segSum (fun _ => c) pts = c := by
    intro c
    cases h : pts with
    | nil => exact absurd h hpts_ne
    | cons x tl =>
      rw [segSum_const]
      have hx0 : x = 0 := by simpa [h] using hpts_head_eq
      have hlast1 : (x :: tl).getLast (List.cons_ne_nil _ _) = 1 := by
        simpa [h] using hpts_last_eq
      rw [hlast1, hx0]; ring
  have hπ_mem : ∀ r e, π r e ∈ pts ∧ 1 - π r e ∈ pts := by
    intro r e
    constructor <;> apply hpts_perm.symm.subset <;> simp only [raw, edgeThresholds, List.mem_cons,
      List.mem_flatMap, List.mem_finRange, List.not_mem_nil, or_false, true_and]
    · right; right; exact ⟨r, e, Or.inl rfl⟩
    · right; right; exact ⟨r, e, Or.inr rfl⟩
  let wordAt : ℝ → PathDirWord G := fun t r e =>
    if e.val % 2 = 0 then decide (¬ (t < π r e)) else decide (¬ (1 - π r e < t))
  -- Exact marginal weights of `wordAt t r e` (= 1 - π r e) and `!(wordAt t r e)` (= π r e)
  have hmarg_true : ∀ r e, segSum (fun t => if wordAt t r e then (1 : ℝ) else 0) pts = 1 - π r e := by
    intro r e
    by_cases hp : e.val % 2 = 0
    · have hceq : segSum (fun t => if wordAt t r e then (1 : ℝ) else 0) pts =
          segSum (fun t => if π r e < t then (1 : ℝ) else 0) pts :=
        segSum_congr_avoid [π r e] hpts_sorted
          (fun τ hτ => noStraddle_of_mem hpts_sorted (by simp at hτ; rw [hτ]; exact (hπ_mem r e).1))
          (fun t ht => by
            have hne : t ≠ π r e := ht (π r e) (by simp)
            simp only [wordAt, hp, ↓reduceIte, decide_eq_true_eq]
            have hiff : ¬ (t < π r e) ↔ π r e < t :=
              ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm, fun h => not_lt.mpr (le_of_lt h)⟩
            simp [hiff])
      rw [hceq]; exact hseg_gt (π r e) (hπ_mem r e).1
    · have hceq : segSum (fun t => if wordAt t r e then (1 : ℝ) else 0) pts =
          segSum (fun t => if t < 1 - π r e then (1 : ℝ) else 0) pts :=
        segSum_congr_avoid [1 - π r e] hpts_sorted
          (fun τ hτ => noStraddle_of_mem hpts_sorted (by simp at hτ; rw [hτ]; exact (hπ_mem r e).2))
          (fun t ht => by
            have hne : t ≠ 1 - π r e := ht (1 - π r e) (by simp)
            simp only [wordAt, hp, ↓reduceIte, decide_eq_true_eq]
            have hiff : ¬ (1 - π r e < t) ↔ t < 1 - π r e :=
              ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hne, fun h => not_lt.mpr (le_of_lt h)⟩
            simp [hiff])
      rw [hceq]; exact hseg_lt (1 - π r e) (hπ_mem r e).2
  have hmarg_false : ∀ r e, segSum (fun t => if !(wordAt t r e) then (1 : ℝ) else 0) pts = π r e := by
    intro r e
    by_cases hp : e.val % 2 = 0
    · have hceq : segSum (fun t => if !(wordAt t r e) then (1 : ℝ) else 0) pts =
          segSum (fun t => if t < π r e then (1 : ℝ) else 0) pts :=
        segSum_congr_avoid [] hpts_sorted (fun _ h => by simp at h)
          (fun t _ => by simp only [wordAt, hp, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not])
      rw [hceq]; exact hseg_lt (π r e) (hπ_mem r e).1
    · have hceq : segSum (fun t => if !(wordAt t r e) then (1 : ℝ) else 0) pts =
          segSum (fun t => if 1 - π r e < t then (1 : ℝ) else 0) pts :=
        segSum_congr_avoid [] hpts_sorted (fun _ h => by simp at h)
          (fun t _ => by simp only [wordAt, hp, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not])
      rw [hceq, hseg_gt (1 - π r e) (hπ_mem r e).2]; ring
  have hstep1 : G.totalPayment w₀ ≤ segSum (fun t => G.totalPayment (wordAt t)) pts := by
    rw [← hseg_const1 (G.totalPayment w₀)]
    exact segSum_mono (fun t => hw₀ (wordAt t)) hpts_sorted
  have hstep2 : segSum (fun t => G.totalPayment (wordAt t)) pts =
      ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1),
        G.δ r v * segSum (fun t => G.vertexPayment (wordAt t) r v) pts := by
    unfold PathSystem.totalPayment
    rw [segSum_finset_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [segSum_finset_sum]
    apply Finset.sum_congr rfl; intro v _
    exact segSum_mul_left _ _ _
  have hstep3 : ∀ r (v : Fin (G.pathEdges r + 1)),
      segSum (fun t => G.vertexPayment (wordAt t) r v) pts ≤ ‖Z r v‖ ^ 2 := by
    intro r v
    unfold PathSystem.vertexPayment
    by_cases hv0 : 0 < v.val
    · by_cases hvE : v.val < G.pathEdges r
      · let e₁ : Fin (G.pathEdges r) := ⟨v.val - 1, by omega⟩
        let e₂ : Fin (G.pathEdges r) := ⟨v.val, hvE⟩
        have hrew : (fun t =>
            pairPayment (G.sep r v)
              (if h : 0 < v.val then G.commit r ⟨v.val - 1, by omega⟩ else 0)
              (if h : v.val < G.pathEdges r then G.commit r ⟨v.val, h⟩ else 0)
              (if h : 0 < v.val then wordAt t r ⟨v.val - 1, by omega⟩ else false)
              (if h : v.val < G.pathEdges r then !(wordAt t r ⟨v.val, h⟩) else false)) =
            (fun t => pairPayment (G.sep r v) (G.commit r e₁) (G.commit r e₂)
              (wordAt t r e₁) (!(wordAt t r e₂))) := by
          ext t; simp [hv0, hvE, e₁, e₂]
        rw [hrew]
        have hAB : segSum (fun t => if wordAt t r e₁ && !(wordAt t r e₂) then (1 : ℝ) else 0) pts =
            min (1 - π r e₁) (π r e₂) := by
          by_cases hp1 : e₁.val % 2 = 0
          · have hp2 : e₂.val % 2 ≠ 0 := by
              change v.val % 2 ≠ 0; change (v.val - 1) % 2 = 0 at hp1; omega
            have hmem_max : max (π r e₁) (1 - π r e₂) ∈ pts := by
              rcases le_total (π r e₁) (1 - π r e₂) with h | h
              · rw [max_eq_right h]; exact (hπ_mem r e₂).2
              · rw [max_eq_left h]; exact (hπ_mem r e₁).1
            have hceq : segSum (fun t => if wordAt t r e₁ && !(wordAt t r e₂) then (1 : ℝ) else 0) pts =
                segSum (fun t => if max (π r e₁) (1 - π r e₂) < t then (1 : ℝ) else 0) pts :=
              segSum_congr_avoid [π r e₁, 1 - π r e₂] hpts_sorted
                (fun τ hτ => noStraddle_of_mem hpts_sorted (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
                  rcases hτ with rfl | rfl
                  · exact (hπ_mem r e₁).1
                  · exact (hπ_mem r e₂).2))
                (fun t ht => by
                  have hne1 : t ≠ π r e₁ := ht (π r e₁) (by simp)
                  simp only [wordAt, hp1, hp2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                             decide_eq_true_eq, decide_eq_false_iff_not, Classical.not_not]
                  have hiff : (¬ (t < π r e₁) ∧ 1 - π r e₂ < t) ↔ max (π r e₁) (1 - π r e₂) < t := by
                    rw [max_lt_iff]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne (not_lt.mp h1) hne1.symm, h2⟩,
                           fun ⟨h1, h2⟩ => ⟨not_lt.mpr (le_of_lt h1), h2⟩⟩
                  simp only [hiff])
            rw [hceq, hseg_gt _ hmem_max]
            rcases le_total (π r e₁) (1 - π r e₂) with h | h
            · rw [max_eq_right h, min_eq_right (by linarith)]; ring
            · rw [max_eq_left h, min_eq_left (by linarith)]
          · have hp2 : e₂.val % 2 = 0 := by
              change v.val % 2 = 0; change (v.val - 1) % 2 ≠ 0 at hp1; omega
            have hmem_min : min (1 - π r e₁) (π r e₂) ∈ pts := by
              rcases le_total (1 - π r e₁) (π r e₂) with h | h
              · rw [min_eq_left h]; exact (hπ_mem r e₁).2
              · rw [min_eq_right h]; exact (hπ_mem r e₂).1
            have hceq : segSum (fun t => if wordAt t r e₁ && !(wordAt t r e₂) then (1 : ℝ) else 0) pts =
                segSum (fun t => if t < min (1 - π r e₁) (π r e₂) then (1 : ℝ) else 0) pts :=
              segSum_congr_avoid [1 - π r e₁, π r e₂] hpts_sorted
                (fun τ hτ => noStraddle_of_mem hpts_sorted (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
                  rcases hτ with rfl | rfl
                  · exact (hπ_mem r e₁).2
                  · exact (hπ_mem r e₂).1))
                (fun t ht => by
                  have hne1 : t ≠ 1 - π r e₁ := ht (1 - π r e₁) (by simp)
                  simp only [wordAt, hp1, hp2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                             decide_eq_true_eq, decide_eq_false_iff_not, Classical.not_not]
                  have hiff : (¬ (1 - π r e₁ < t) ∧ t < π r e₂) ↔ t < min (1 - π r e₁) (π r e₂) := by
                    rw [lt_min_iff]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne (not_lt.mp h1) hne1, h2⟩,
                           fun ⟨h1, h2⟩ => ⟨not_lt.mpr (le_of_lt h1), h2⟩⟩
                  simp only [hiff])
            rw [hceq]; exact hseg_lt _ hmem_min
        have hnest := segSum_pairPayment_nested (G.sep r v) (G.commit r e₁) (G.commit r e₂)
          (G.hcommit_nonneg r e₁) (G.hcommit_nonneg r e₂) pts
          (fun t => wordAt t r e₁) (fun t => !(wordAt t r e₂))
          (1 - π r e₁) (π r e₂)
          (by linarith [(hπ_bounds r e₁).2]) (hπ_bounds r e₂).1
          (hmarg_true r e₁) (hmarg_false r e₂) hAB
        have hdom1 : G.commit r e₁ * (1 - π r e₁) / 2 ≤ ‖G.proj r e₁ (Z r v)‖ ^ 2 := by
          have := (hπ_dom r e₁).2
          have hv_eq : (⟨e₁.val + 1, by omega⟩ : Fin (G.pathEdges r + 1)) = v := Fin.ext (by simp [e₁]; omega)
          rwa [hv_eq] at this
        have hdom2 : G.commit r e₂ * π r e₂ / 2 ≤ ‖G.proj r e₂ (Z r v)‖ ^ 2 := by
          have := (hπ_dom r e₂).1
          have hv_eq : (⟨e₂.val, by omega⟩ : Fin (G.pathEdges r + 1)) = v := Fin.ext (by simp [e₂])
          rwa [hv_eq] at this
        have hp1_le : ‖G.proj r e₁ (Z r v)‖ ^ 2 ≤ ‖Z r v‖ ^ 2 := orthProj_norm_sq_le (G.hproj r e₁) _
        have hp2_le : ‖G.proj r e₂ (Z r v)‖ ^ 2 ≤ ‖Z r v‖ ^ 2 := orthProj_norm_sq_le (G.hproj r e₂) _
        refine hnest.trans ?_
        split_ifs with hcase
        · rcases hcase with hsep_true | ha0 | hb0
          · have horth := G.hsep r v hv0 hvE hsep_true
            have hsum_le := orthProj_pair_norm_sq_le (G.hproj r e₁) (G.hproj r e₂) horth (Z r v)
            linarith
          · rw [ha0, zero_mul, zero_add]; linarith
          · rw [hb0, zero_mul, add_zero]; linarith
        · have hmax : (1 / 2) * max (G.commit r e₁ * (1 - π r e₁)) (G.commit r e₂ * π r e₂) ≤
              max (‖G.proj r e₁ (Z r v)‖ ^ 2) (‖G.proj r e₂ (Z r v)‖ ^ 2) := by
            rcases le_total (G.commit r e₁ * (1 - π r e₁)) (G.commit r e₂ * π r e₂) with h | h
            · rw [max_eq_right h]; linarith [le_max_right (‖G.proj r e₁ (Z r v)‖ ^ 2) (‖G.proj r e₂ (Z r v)‖ ^ 2)]
            · rw [max_eq_left h]; linarith [le_max_left (‖G.proj r e₁ (Z r v)‖ ^ 2) (‖G.proj r e₂ (Z r v)‖ ^ 2)]
          exact hmax.trans (max_le hp1_le hp2_le)
      · -- Right endpoint v = pathEdges r: only left edge e₁ = v - 1
        let e₁ : Fin (G.pathEdges r) := ⟨v.val - 1, by omega⟩
        have hrew : (fun t =>
            pairPayment (G.sep r v)
              (if h : 0 < v.val then G.commit r ⟨v.val - 1, by omega⟩ else 0)
              (if h : v.val < G.pathEdges r then G.commit r ⟨v.val, h⟩ else 0)
              (if h : 0 < v.val then wordAt t r ⟨v.val - 1, by omega⟩ else false)
              (if h : v.val < G.pathEdges r then !(wordAt t r ⟨v.val, h⟩) else false)) =
            (fun t => (G.commit r e₁ / 2) * (if wordAt t r e₁ then (1 : ℝ) else 0)) := by
          ext t; simp only [hv0, hvE, ↓reduceDIte, pairPayment, or_true, ↓reduceIte, e₁]
          cases wordAt t r e₁ <;> simp <;> ring
        rw [hrew, segSum_mul_left, hmarg_true r e₁]
        have hdom1 : G.commit r e₁ * (1 - π r e₁) / 2 ≤ ‖G.proj r e₁ (Z r v)‖ ^ 2 := by
          have := (hπ_dom r e₁).2
          have hv_eq : (⟨e₁.val + 1, by omega⟩ : Fin (G.pathEdges r + 1)) = v := Fin.ext (by simp [e₁]; omega)
          rwa [hv_eq] at this
        have hp1_le : ‖G.proj r e₁ (Z r v)‖ ^ 2 ≤ ‖Z r v‖ ^ 2 := orthProj_norm_sq_le (G.hproj r e₁) _
        linarith
    · by_cases hvE : v.val < G.pathEdges r
      · -- Left endpoint v = 0: only right edge e₂ = 0
        let e₂ : Fin (G.pathEdges r) := ⟨v.val, hvE⟩
        have hrew : (fun t =>
            pairPayment (G.sep r v)
              (if h : 0 < v.val then G.commit r ⟨v.val - 1, by omega⟩ else 0)
              (if h : v.val < G.pathEdges r then G.commit r ⟨v.val, h⟩ else 0)
              (if h : 0 < v.val then wordAt t r ⟨v.val - 1, by omega⟩ else false)
              (if h : v.val < G.pathEdges r then !(wordAt t r ⟨v.val, h⟩) else false)) =
            (fun t => (G.commit r e₂ / 2) * (if !(wordAt t r e₂) then (1 : ℝ) else 0)) := by
          ext t; simp only [hv0, hvE, ↓reduceDIte, pairPayment, true_or, or_true, ↓reduceIte, e₂]
          cases !(wordAt t r e₂) <;> simp <;> ring
        rw [hrew, segSum_mul_left, hmarg_false r e₂]
        have hdom2 : G.commit r e₂ * π r e₂ / 2 ≤ ‖G.proj r e₂ (Z r v)‖ ^ 2 := by
          have := (hπ_dom r e₂).1
          have hv_eq : (⟨e₂.val, by omega⟩ : Fin (G.pathEdges r + 1)) = v := Fin.ext (by simp [e₂])
          rwa [hv_eq] at this
        have hp2_le : ‖G.proj r e₂ (Z r v)‖ ^ 2 ≤ ‖Z r v‖ ^ 2 := orthProj_norm_sq_le (G.hproj r e₂) _
        linarith
      · -- Isolated vertex (0 edges): payment is 0 ≤ ‖Z r v‖^2
        have hrew : (fun t =>
            pairPayment (G.sep r v)
              (if h : 0 < v.val then G.commit r ⟨v.val - 1, by omega⟩ else 0)
              (if h : v.val < G.pathEdges r then G.commit r ⟨v.val, h⟩ else 0)
              (if h : 0 < v.val then wordAt t r ⟨v.val - 1, by omega⟩ else false)
              (if h : v.val < G.pathEdges r then !(wordAt t r ⟨v.val, h⟩) else false)) =
            (fun _ => (0 : ℝ)) := by
          ext t; simp [hv0, hvE, pairPayment]
        rw [hrew, hseg_const1]
        exact sq_nonneg _
  calc G.totalPayment w₀
      ≤ segSum (fun t => G.totalPayment (wordAt t)) pts := hstep1
    _ = ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1),
          G.δ r v * segSum (fun t => G.vertexPayment (wordAt t) r v) pts := hstep2
    _ ≤ ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1), G.δ r v * ‖Z r v‖ ^ 2 := by
        apply Finset.sum_le_sum; intro r _
        apply Finset.sum_le_sum; intro v _
        exact mul_le_mul_of_nonneg_left (hstep3 r v) (G.hδ_nonneg r v)

theorem thm_dim_free_proved :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (G : PathSystem H) (w₀ : PathDirWord G),
      (∀ w : PathDirWord G, G.totalPayment w₀ ≤ G.totalPayment w) →
      ∀ Z : (r : Fin G.numPaths) → Fin (G.pathEdges r + 1) → H,
      (∀ r (e : Fin (G.pathEdges r)),
        G.commit r e ≤
          ‖G.proj r e (Z r e.castSucc - Z r e.succ)‖ ^ 2) →
      G.totalPayment w₀ ≤
        ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1), G.δ r v * ‖Z r v‖ ^ 2) ∧
    (∀ a b A B C : ℝ, 0 < b → b ≤ a → 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ((∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        nestedExpPayment A B C u v ≤ (1 / 2) * max (a * u) (b * v)) ↔
      (A ≤ a / 2 ∧ B ≤ b / 2 ∧ C ≤ a / 2 ∧ (a - b) * B + b * C ≤ a * b / 2))) ∧
    (∀ a b : ℝ, 0 < b → b < a →
      let A := a / 2; let B := b / 4; let C := (a + b) / 4
      A = a / 2 ∧ (a - b) * B + b * C = a * b / 2 ∧
      B ≤ b / 2 ∧ C ≤ a / 2 ∧
      (∀ A' > A, ¬ (A' ≤ a / 2)) ∧
      (∀ B' > B, ¬ ((a - b) * B' + b * C ≤ a * b / 2)) ∧
      (∀ C' > C, ¬ ((a - b) * B + b * C' ≤ a * b / 2))) ∧
    (let Z_u : ℝ := -(1 / 2); let Z_v : ℝ := 1 / 2
      (Z_u - Z_v) ^ 2 = 1 ∧
      (∀ w : Bool,
        let p_u := pairPayment true 0 1 false (!w)
        let p_v := pairPayment true 1 0 w false
        (p_u > Z_u ^ 2 ∨ p_v > Z_v ^ 2) ∧ p_u + p_v = Z_u ^ 2 + Z_v ^ 2)) := by
  refine ⟨fun H _ _ G w₀ hw₀ Z hadm => thm_dim_free_a H G w₀ hw₀ Z hadm, ?_, ?_, ?_⟩
  · intro a b A B C hb hba hA hB hC
    have ha : 0 < a := lt_of_lt_of_le hb hba
    constructor
    · intro hall
      have h10 := hall 1 0 zero_le_one le_rfl le_rfl zero_le_one
      have h01 := hall 0 1 le_rfl zero_le_one zero_le_one le_rfl
      have h11 := hall 1 1 zero_le_one le_rfl zero_le_one le_rfl
      have hba1 := hall (b / a) 1 (div_nonneg (le_of_lt hb) (le_of_lt ha))
        ((div_le_one ha).mpr hba) zero_le_one le_rfl
      simp only [nestedExpPayment] at h10 h01 h11 hba1
      have hA_le : A ≤ a / 2 := by
        rw [if_pos zero_le_one] at h10
        rw [max_eq_left (by nlinarith)] at h10; linarith
      have hB_le : B ≤ b / 2 := by
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))] at h01
        rw [max_eq_right (by nlinarith)] at h01; linarith
      have hC_le : C ≤ a / 2 := by
        rw [if_pos le_rfl] at h11
        rw [max_eq_left (by nlinarith)] at h11; linarith
      have h4 : (a - b) * B + b * C ≤ a * b / 2 := by
        by_cases heq : b = a
        · subst heq; nlinarith
        · have hlt : b / a < 1 := (div_lt_one ha).mpr (lt_of_le_of_ne hba heq)
          rw [if_neg (not_le.mpr hlt)] at hba1
          have hmul : a * (b / a) = b := mul_div_cancel₀ b (ne_of_gt ha)
          rw [hmul, mul_one, max_self] at hba1
          have hscale : a * (B * (1 - b / a) + C * (b / a)) ≤ a * (1 / 2 * b) :=
            mul_le_mul_of_nonneg_left hba1 (le_of_lt ha)
          have hlhs : a * (B * (1 - b / a) + C * (b / a)) = (a - b) * B + b * C := by
            field_simp [ne_of_gt ha]
          linarith
      exact ⟨hA_le, hB_le, hC_le, h4⟩
    · rintro ⟨hA_le, hB_le, hC_le, h4⟩ u v hu0 hu1 hv0 hv1
      unfold nestedExpPayment
      by_cases hvu : v ≤ u
      · rw [if_pos hvu]
        have h1 : A * (u - v) + C * v ≤ (a / 2) * (u - v) + (a / 2) * v := by nlinarith
        have h2 : (a / 2) * (u - v) + (a / 2) * v = (1 / 2) * (a * u) := by ring
        linarith [le_max_left (a * u) (b * v)]
      · rw [if_neg hvu]
        push Not at hvu
        by_cases huv_ratio : a * u ≤ b * v
        · rw [max_eq_right huv_ratio]
          have h1 : a * (B * (v - u) + C * u) =
              a * B * v - (a * B - a * C) * u := by ring
          have hkey : (a - b) * B + b * C ≤ a * b / 2 := h4
          have hcalc : b * (B * (v - u) + C * u) =
              B * (b * v - a * u) + ((a - b) * B + b * C) * u := by ring
          have hbound : b * (B * (v - u) + C * u) ≤
              (b / 2) * (b * v - a * u) + (a * b / 2) * u := by
            nlinarith [sub_nonneg.mpr huv_ratio]
          have hrhs : (b / 2) * (b * v - a * u) + (a * b / 2) * u = b * ((1 / 2) * (b * v)) := by ring
          nlinarith
        · push Not at huv_ratio
          rw [max_eq_left (le_of_lt huv_ratio)]
          have hcalc : (a - b) * (B * (v - u) + C * u) =
              ((a - b) * B + b * C) * (v - u) + C * (a * u - b * v) := by ring
          by_cases hab_eq : a = b
          · subst hab_eq; nlinarith
          · have hdiff : 0 < a - b := sub_pos.mpr (lt_of_le_of_ne hba (Ne.symm hab_eq))
            have hbound : (a - b) * (B * (v - u) + C * u) ≤
                (a * b / 2) * (v - u) + (a / 2) * (a * u - b * v) := by
              nlinarith
            have hrhs : (a * b / 2) * (v - u) + (a / 2) * (a * u - b * v) =
                (a - b) * ((1 / 2) * (a * u)) := by ring
            nlinarith
  · intro a b hb hba
    refine ⟨rfl, by ring, by linarith, by linarith, ?_, ?_, ?_⟩
    · intro A' hA'; linarith
    · intro B' hB' hle; nlinarith
    · intro C' hC' hle; nlinarith
  · refine ⟨by norm_num, ?_⟩
    intro w
    cases w <;> simp [pairPayment] <;> norm_num

/-! ## C07: Theorem 3.2 — Finite-minimum cross-axis cancellation -/

/-- Orthogonal coordinate projection onto coordinate `c : Fin 7` in `EuclideanSpace ℝ (Fin 7)`. -/
private def coordProj (c : Fin 7) :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun a => if a = c then x.ofLp a else 0)
      map_add' := fun x y => by ext a; simp only [PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> simp
      map_smul' := fun r x => by ext a; simp only [PiLp.smul_apply, RingHom.id_apply, WithLp.ofLp_toLp]; split_ifs <;> simp }

private lemma coordProj_isOrth (c : Fin 7) : IsOrthogonalProj (coordProj c) := by
  constructor
  · intro x y
    simp only [coordProj, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
               LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a = c <;> simp [ha]
  · intro x
    ext a
    simp only [coordProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    by_cases ha : a = c <;> simp [ha]

private lemma coordProj_orthRanges {c₁ c₂ : Fin 7} (hne : c₁ ≠ c₂) :
    OrthRanges (coordProj c₁) (coordProj c₂) := by
  intro x y
  simp only [coordProj, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
             LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  apply Finset.sum_eq_zero; intro a _
  by_cases h1 : a = c₁
  · subst h1
    simp only [hne, ↓reduceIte, zero_mul, mul_zero]
  · simp only [h1, ↓reduceIte, zero_mul, mul_zero]

private lemma zeroProj_isOrth : IsOrthogonalProj (0 : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)) := by
  exact ⟨fun _ _ => by simp, fun _ => by simp⟩

theorem thm_finite_min_proved
    (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (home : Fin 15 → Fin 7)
    (wt : Fin 7 → Fin 11 → ℝ)
    (hwt_nonneg : ∀ b p, 0 ≤ wt b p)
    (hwt_home : ∀ b p, home (ord.perm b (interiorPos p)) = b → wt b p = 0)
    (sep : Fin 7 → Fin 12 → Bool)
    (hsep : ∀ (b : Fin 7) (k : Fin 12), 0 < k.val → k.val < 11 →
      sep b k = true →
        home (ord.perm b (cutLeftPos k)) ≠ home (ord.perm b (cutRightPos k)))
    (w₀ : DirWord)
    (hw₀ : ∀ w : DirWord, totalPayment ord.gap wt sep w₀ ≤ totalPayment ord.gap wt sep w)
    (h : Fin 7 → Fin 12 → ℝ)
    (g : Fin 7 → ℝ)
    (_hg : ∀ b, 0 ≤ g b ∧ g b < 1 / 4)
    (h_i : ∀ (b : Fin 7) (p : Fin 11),
      let i := ord.perm b (interiorPos p)
      let c := home i
      c ≠ b →
        wt b p ≤ (ord.normLeakage c (fun k => Real.sqrt cfg.totalMass * h c k)
            (ord.prefixSet b (prefixAfter p)) -
          ord.normLeakage c (fun k => Real.sqrt cfg.totalMass * h c k)
            (ord.prefixSet b (prefixBefore p))) ^ 2)
    (h_ii : ∀ (b : Fin 7) (k : Fin 12),
      let s := (∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass
      s * (1 - s) ≤ (h b k) ^ 2 + cutPayment wt sep w₀ b k + g b) :
    totalPayment ord.gap wt sep w₀ ≤
      ∑ b : Fin 7, ∑ k : Fin 12,
        ord.gap b k * ∑ c ∈ Finset.univ.erase b,
          (ord.normLeakage c (fun j => Real.sqrt cfg.totalMass * h c j) (ord.prefixSet b k)) ^ 2 ∧
    14 ≤ ∑ b : Fin 7,
      ((∑ j : Fin 13,
          (extHeight (h b) j.val - extHeight (h b) (j.val - 1)) ^ 2 /
            (ord.stepMass b j / cfg.totalMass)) +
        g b * cfg.totalMass * cfg.L b) := by
  have hce := cut_energy_identity_proved cfg ord
  have hT_pos : 0 < cfg.totalMass := hce.1
  have hT_ne : cfg.totalMass ≠ 0 := ne_of_gt hT_pos
  -- Build PathSystem on EuclideanSpace ℝ (Fin 7) matching the 7 axes × 11 interior singletons
  let G : PathSystem (EuclideanSpace ℝ (Fin 7)) := {
    numPaths := 7
    pathEdges := fun _ => 11
    δ := fun b k => ord.gap b k
    hδ_nonneg := fun b k => (hce.2.1 b).1 k
    commit := fun b p => wt b p
    hcommit_nonneg := hwt_nonneg
    proj := fun b p =>
      let c := home (ord.perm b ⟨p.val + 2, by omega⟩)
      if c = b then 0 else coordProj c
    hproj := fun b p => by
      dsimp only
      split_ifs
      · exact zeroProj_isOrth
      · exact coordProj_isOrth _
    sep := sep
    hsep := fun b k h1 h2 hsep_t => by
      dsimp only
      have hne := hsep b k h1 h2 hsep_t
      have hidx : (⟨k.val - 1 + 2, by omega⟩ : Fin 15) = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by show k.val - 1 + 2 = k.val + 1; omega)
      rw [hidx]
      split_ifs with h_a h_b h_b'
      · intro x y; simp
      · intro x y; simp
      · intro x y; simp
      · exact coordProj_orthRanges hne
  }
  let φ : Fin 7 → Fin 12 → ℝ := fun c k => Real.sqrt cfg.totalMass * h c k
  let Z : (b : Fin 7) → Fin 12 → EuclideanSpace ℝ (Fin 7) := fun b k =>
    WithLp.toLp 2 fun c =>
      if c = b then 0 else ord.normLeakage c (φ c) (ord.prefixSet b k)
  have hZ_norm_sq : ∀ b k, ‖Z b k‖ ^ 2 =
      ∑ c ∈ Finset.univ.erase b, (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2 := by
    intro b k
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ c : Fin 7, ‖(Z b k).ofLp c‖ ^ 2) =
        ∑ c : Fin 7, if c = b then 0 else (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2 := by
      apply Finset.sum_congr rfl; intro c _
      simp only [Z, WithLp.ofLp_toLp]
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [↓reduceIte, zero_add]
    apply Finset.sum_congr rfl; intro c hc
    rw [if_neg (Finset.ne_of_mem_erase hc)]
  have hadm : ∀ b (p : Fin 11),
      G.commit b p ≤ ‖G.proj b p (Z b ⟨p.val, by omega⟩ - Z b ⟨p.val + 1, by omega⟩)‖ ^ 2 := by
    intro b p
    dsimp only [G]
    set c := home (ord.perm b ⟨p.val + 2, by omega⟩)
    by_cases hcb : c = b
    · rw [if_pos hcb, hwt_home b p hcb]; simp
    · rw [if_neg hcb]
      have hnorm : ‖coordProj c (Z b ⟨p.val, by omega⟩ - Z b ⟨p.val + 1, by omega⟩)‖ ^ 2 =
          (ord.normLeakage c (φ c) (ord.prefixSet b ⟨p.val + 1, by omega⟩) -
           ord.normLeakage c (φ c) (ord.prefixSet b ⟨p.val, by omega⟩)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single c]
        · simp only [coordProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
                     AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte, PiLp.sub_apply,
                     Z, hcb, Real.norm_eq_abs, sq_abs]
          ring
        · intro a _ hac
          simp only [coordProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
                     AddHom.coe_mk, WithLp.ofLp_toLp, hac, ↓reduceIte, norm_zero]
          norm_num
        · intro hmem; exact absurd (Finset.mem_univ c) hmem
      rw [hnorm]
      exact h_i b p hcb
  have heq7 : totalPayment ord.gap wt sep w₀ ≤
      ∑ b : Fin 7, ∑ k : Fin 12,
        ord.gap b k * ∑ c ∈ Finset.univ.erase b,
          (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2 := by
    have hmain := thm_dim_free_a (EuclideanSpace ℝ (Fin 7)) G w₀ hw₀ Z hadm
    simp_rw [hZ_norm_sq] at hmain
    exact hmain
  refine ⟨heq7, ?_⟩
  -- Derive eq. (8) from eq. (7), C04 (cut_energy_identity), and C06 (prop_isometry eq. (5))
  have hiso := (prop_isometry_proved cfg ord).2.1
  have h14 : (14 : ℝ) = ord.totalEnergy := hce.2.2.2.2.symm
  rw [h14]
  have hstep_ii : ord.totalEnergy ≤
      (∑ b : Fin 7, ∑ k : Fin 12, ord.gap b k * (φ b k) ^ 2) +
      cfg.totalMass * totalPayment ord.gap wt sep w₀ +
      ∑ b : Fin 7, g b * cfg.totalMass * cfg.L b := by
    have hE_le : ∀ b : Fin 7, ord.axisEnergy b ≤
        (∑ k : Fin 12, ord.gap b k * (φ b k) ^ 2) +
        cfg.totalMass * (∑ k : Fin 12, ord.gap b k * cutPayment wt sep w₀ b k) +
        g b * cfg.totalMass * cfg.L b := by
      intro b
      unfold AxisOrdering.axisEnergy cutWeight
      have hL := (hce.2.1 b).2
      have hterm : ∀ k : Fin 12,
          ord.gap b k * ((∑ i ∈ ord.prefixSet b k, cfg.mu i) *
            (cfg.totalMass - ∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass) ≤
          ord.gap b k * (φ b k) ^ 2 +
          cfg.totalMass * (ord.gap b k * cutPayment wt sep w₀ b k) +
          g b * cfg.totalMass * ord.gap b k := by
        intro k
        have hgap_nn := (hce.2.1 b).1 k
        have hk := h_ii b k
        dsimp only at hk
        have hs_eq : (∑ i ∈ ord.prefixSet b k, cfg.mu i) *
            (cfg.totalMass - ∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass =
            cfg.totalMass * (((∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass) *
              (1 - (∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass)) := by
          field_simp [hT_ne]
        have hφsq : (φ b k) ^ 2 = cfg.totalMass * (h b k) ^ 2 := by
          simp only [φ, mul_pow, Real.sq_sqrt (le_of_lt hT_pos)]
        rw [hs_eq, hφsq]
        have hmul := mul_le_mul_of_nonneg_left hk (mul_nonneg hgap_nn (le_of_lt hT_pos))
        linarith
      calc (∑ k : Fin 12, ord.gap b k * ((∑ i ∈ ord.prefixSet b k, cfg.mu i) *
              (cfg.totalMass - ∑ i ∈ ord.prefixSet b k, cfg.mu i) / cfg.totalMass))
          ≤ ∑ k : Fin 12, (ord.gap b k * (φ b k) ^ 2 +
              cfg.totalMass * (ord.gap b k * cutPayment wt sep w₀ b k) +
              g b * cfg.totalMass * ord.gap b k) := Finset.sum_le_sum (fun k _ => hterm k)
        _ = (∑ k : Fin 12, ord.gap b k * (φ b k) ^ 2) +
            cfg.totalMass * (∑ k : Fin 12, ord.gap b k * cutPayment wt sep w₀ b k) +
            g b * cfg.totalMass * cfg.L b := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hL]
    calc ord.totalEnergy
        = ∑ b : Fin 7, ord.axisEnergy b := rfl
      _ ≤ ∑ b : Fin 7, ((∑ k : Fin 12, ord.gap b k * (φ b k) ^ 2) +
            cfg.totalMass * (∑ k : Fin 12, ord.gap b k * cutPayment wt sep w₀ b k) +
            g b * cfg.totalMass * cfg.L b) := Finset.sum_le_sum (fun b _ => hE_le b)
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hleak_sum : cfg.totalMass *
      (∑ b : Fin 7, ∑ k : Fin 12,
        ord.gap b k * ∑ c ∈ Finset.univ.erase b, (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2) =
      ∑ c : Fin 7, ∑ b ∈ Finset.univ.erase c, ∑ k : Fin 12,
        ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2 := by
    have hnorm_sq : ∀ c b k, cfg.totalMass * (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2 =
        (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2 := by
      intro c b k
      unfold AxisOrdering.normLeakage
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hT_pos)]
      field_simp [hT_ne]
    calc cfg.totalMass * (∑ b : Fin 7, ∑ k : Fin 12,
            ord.gap b k * ∑ c ∈ Finset.univ.erase b, (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2)
        = ∑ b : Fin 7, ∑ c ∈ Finset.univ.erase b, ∑ k : Fin 12,
            ord.gap b k * (cfg.totalMass * (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          have h1 : (∑ k : Fin 12, cfg.totalMass * (ord.gap b k *
              ∑ c ∈ Finset.univ.erase b, (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2)) =
              ∑ k : Fin 12, ∑ c ∈ Finset.univ.erase b,
                ord.gap b k * (cfg.totalMass * (ord.normLeakage c (φ c) (ord.prefixSet b k)) ^ 2) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro c _; ring
          rw [h1, Finset.sum_comm]
      _ = ∑ b : Fin 7, ∑ c : Fin 7,
            if c ≠ b then ∑ k : Fin 12,
              ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2 else 0 := by
          apply Finset.sum_congr rfl; intro b _
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun c : Fin 7 => c ≠ b) = Finset.univ.erase b := by
            ext c; simp
          rw [hf]
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro k _
          rw [hnorm_sq]
      _ = ∑ c : Fin 7, ∑ b : Fin 7,
            if b ≠ c then ∑ k : Fin 12,
              ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro b _
          by_cases hbc : b = c
          · subst hbc; simp
          · have hcb : c ≠ b := Ne.symm hbc
            simp [hbc, hcb]
      _ = ∑ c : Fin 7, ∑ b ∈ Finset.univ.erase c, ∑ k : Fin 12,
            ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2 := by
          apply Finset.sum_congr rfl; intro c _
          rw [← Finset.sum_filter]
          congr 1; ext b; simp
  have hsum_iso : (∑ b : Fin 7, ∑ k : Fin 12, ord.gap b k * (φ b k) ^ 2) +
      (∑ c : Fin 7, ∑ b ∈ Finset.univ.erase c, ∑ k : Fin 12,
        ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec c (φ c) i) ^ 2) =
      ∑ b : Fin 7, ∑ j : Fin 13,
        (extHeight (h b) j.val - extHeight (h b) (j.val - 1)) ^ 2 /
          (ord.stepMass b j / cfg.totalMass) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [(hiso b (φ b)).2]
    apply Finset.sum_congr rfl; intro j _
    have hsm_ne : ord.stepMass b j ≠ 0 := ne_of_gt (stepMass_pos ord b j)
    have hex : extHeight (φ b) j.val - extHeight (φ b) (j.val - 1) =
        Real.sqrt cfg.totalMass * (extHeight (h b) j.val - extHeight (h b) (j.val - 1)) := by
      unfold extHeight φ
      split_ifs <;> ring
    rw [hex, mul_pow, Real.sq_sqrt (le_of_lt hT_pos)]
    field_simp [hsm_ne, hT_ne]
  have hmul7 := mul_le_mul_of_nonneg_left heq7 (le_of_lt hT_pos)
  rw [hleak_sum] at hmul7
  have hcomb : ord.totalEnergy ≤
      (∑ b : Fin 7, ∑ j : Fin 13,
        (extHeight (h b) j.val - extHeight (h b) (j.val - 1)) ^ 2 /
          (ord.stepMass b j / cfg.totalMass)) +
      ∑ b : Fin 7, g b * cfg.totalMass * cfg.L b := by linarith
  rwa [← Finset.sum_add_distrib] at hcomb

end Kusner7D
end
