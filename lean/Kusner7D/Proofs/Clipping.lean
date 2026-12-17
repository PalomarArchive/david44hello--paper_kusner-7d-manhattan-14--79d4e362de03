/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-!
# Section 1–2 Proofs: Lower Bound, Clipping, Lemma 2.1, Cut-Energy Identity, and Owner Profiles

Unconditional pure-Mathlib proofs of `C01`–`C05`.
-/

/-! ## C01: Lower bound `e(ℓ₁⁷) ≥ 14` -/

/-- The 14 signed scaled standard basis vectors `±(c/2) e_k` in `ℝ^7`. -/
private def signedBasis14 (c : ℝ) (i : Fin 14) (a : Fin 7) : ℝ :=
  if i.val / 2 = a.val then (if i.val % 2 = 0 then c / 2 else -(c / 2)) else 0

theorem thm_lower_bound_14_proved :
    HasEquilateralSet 7 14 ∧
    ∀ c : ℝ, 0 < c → ∃ x : Fin 14 → Fin 7 → ℝ, IsEquilateral c x := by
  have hmain : ∀ c : ℝ, 0 < c → ∃ x : Fin 14 → Fin 7 → ℝ, IsEquilateral c x := by
    intro c hc
    refine ⟨signedBasis14 c, hc, ?_⟩
    intro i j hij
    unfold l1Dist signedBasis14
    by_cases hdiv : i.val / 2 = j.val / 2
    · have hmod : i.val % 2 ≠ j.val % 2 := by
        intro hm
        apply hij
        ext
        omega
      let a₀ : Fin 7 := ⟨i.val / 2, by omega⟩
      rw [Finset.sum_eq_single a₀]
      · simp only [a₀, hdiv, ↓reduceIte]
        have h1 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
        have h2 : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
        rcases h1 with hi | hi <;> rcases h2 with hj | hj
        · exact absurd (hi.trans hj.symm) hmod
        · simp only [hi, hj, ↓reduceIte, one_ne_zero]
          have : c / 2 - -(c / 2) = c := by ring
          rw [this, abs_of_pos hc]
        · simp only [hi, hj, ↓reduceIte, one_ne_zero]
          have : -(c / 2) - c / 2 = -c := by ring
          rw [this, abs_neg, abs_of_pos hc]
        · exact absurd (hi.trans hj.symm) hmod
      · intro b _ hb
        have hbi : i.val / 2 ≠ b.val := by
          intro h; apply hb; ext; exact h.symm
        have hbj : j.val / 2 ≠ b.val := by
          rw [← hdiv]; exact hbi
        simp [hbi, hbj]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · let a₁ : Fin 7 := ⟨i.val / 2, by omega⟩
      let a₂ : Fin 7 := ⟨j.val / 2, by omega⟩
      have ha12 : a₁ ≠ a₂ := by
        intro h; apply hdiv; exact congrArg Fin.val h
      have hsum : (∑ a : Fin 7,
          |(if i.val / 2 = a.val then (if i.val % 2 = 0 then c / 2 else -(c / 2)) else 0) -
           (if j.val / 2 = a.val then (if j.val % 2 = 0 then c / 2 else -(c / 2)) else 0)|) =
          |(if i.val % 2 = 0 then c / 2 else -(c / 2)) - 0| +
          |0 - (if j.val % 2 = 0 then c / 2 else -(c / 2))| := by
        rw [← Finset.sum_subset (s₁ := {a₁, a₂}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair ha12]
          have h1 : j.val / 2 ≠ a₁.val := fun h => hdiv h.symm
          have h2 : i.val / 2 ≠ a₂.val := fun h => hdiv h
          simp [a₁, a₂, h1, h2]
        · intro b _ hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          have h1 : i.val / 2 ≠ b.val := fun h => hb.1 (by ext; exact h.symm)
          have h2 : j.val / 2 ≠ b.val := fun h => hb.2 (by ext; exact h.symm)
          simp [h1, h2]
      rw [hsum]
      have hpos : 0 < c / 2 := by linarith
      split_ifs <;> simp [abs_of_pos hpos]
  exact ⟨⟨1, hmain 1 zero_lt_one⟩, hmain⟩

/-! ## C02: Coordinate clipping construction and star-metric identity -/

private lemma clip_axis_abs_identity (lo hi xi xj : ℝ) (hlh : lo ≤ hi)
    (hnot_both_low : ¬ (xi < lo ∧ xj < lo))
    (hnot_both_high : ¬ (hi < xi ∧ hi < xj)) :
    |max 0 (min (xi - lo) (hi - lo)) - max 0 (min (xj - lo) (hi - lo))| =
      |xi - xj| - (max 0 (lo - xi) + max 0 (xi - hi)) - (max 0 (lo - xj) + max 0 (xj - hi)) := by
  by_cases hxi_l : xi < lo
  · have hxj_l : lo ≤ xj := not_lt.mp (fun h => hnot_both_low ⟨hxi_l, h⟩)
    by_cases hxj_h : hi < xj
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [max_eq_right (by linarith : 0 ≤ lo - xi), max_eq_left (by linarith : xi - hi ≤ 0)]
      rw [max_eq_left (by linarith : lo - xj ≤ 0), max_eq_right (by linarith : 0 ≤ xj - hi)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · push Not at hxj_h
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [max_eq_right (by linarith : 0 ≤ lo - xi), max_eq_left (by linarith : xi - hi ≤ 0)]
      rw [max_eq_left (by linarith : lo - xj ≤ 0), max_eq_left (by linarith : xj - hi ≤ 0)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  · push Not at hxi_l
    by_cases hxi_h : hi < xi
    · have hxj_h : xj ≤ hi := not_lt.mp (fun h => hnot_both_high ⟨hxi_h, h⟩)
      by_cases hxj_l : xj < lo
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        rw [max_eq_left (by linarith : lo - xi ≤ 0), max_eq_right (by linarith : 0 ≤ xi - hi)]
        rw [max_eq_right (by linarith : 0 ≤ lo - xj), max_eq_left (by linarith : xj - hi ≤ 0)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · push Not at hxj_l
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [max_eq_left (by linarith : lo - xi ≤ 0), max_eq_right (by linarith : 0 ≤ xi - hi)]
        rw [max_eq_left (by linarith : lo - xj ≤ 0), max_eq_left (by linarith : xj - hi ≤ 0)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
    · push Not at hxi_h
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [max_eq_left (by linarith : lo - xi ≤ 0), max_eq_left (by linarith : xi - hi ≤ 0)]
      by_cases hxj_l : xj < lo
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        rw [max_eq_right (by linarith : 0 ≤ lo - xj), max_eq_left (by linarith : xj - hi ≤ 0)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · push Not at hxj_l
        by_cases hxj_h : hi < xj
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [max_eq_left (by linarith : lo - xj ≤ 0), max_eq_right (by linarith : 0 ≤ xj - hi)]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
        · push Not at hxj_h
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [max_eq_left (by linarith : lo - xj ≤ 0), max_eq_left (by linarith : xj - hi ≤ 0)]
          have : xi - lo - (xj - lo) = xi - xj := by ring
          rw [this]; ring

theorem clipping_construction_proved
    (x : Fin 15 → Fin 7 → ℝ) (hx : IsEquilateral 1 x) :
    ∃ (cfg : ClippedConfig) (_ : AxisOrdering cfg) (c : Fin 15),
      cfg.C c = 0 ∧ cfg.r c = 1 / 2 := by
  let σ : Fin 7 → Equiv.Perm (Fin 15) := fun a => Tuple.sort (fun i : Fin 15 => x i a)
  have hσ_mono : ∀ a, Monotone (fun p : Fin 15 => x (σ a p) a) :=
    fun a => Tuple.monotone_sort (fun i : Fin 15 => x i a)
  let lo : Fin 7 → ℝ := fun a => x (σ a ⟨1, by omega⟩) a
  let hi : Fin 7 → ℝ := fun a => x (σ a ⟨13, by omega⟩) a
  let L : Fin 7 → ℝ := fun a => hi a - lo a
  have hlo_hi : ∀ a, lo a ≤ hi a := fun a => hσ_mono a (by decide : (⟨1, by omega⟩ : Fin 15) ≤ ⟨13, by omega⟩)
  have hL_nonneg : ∀ a, 0 ≤ L a := fun a => sub_nonneg.mpr (hlo_hi a)
  let y : Fin 15 → Fin 7 → ℝ := fun i a => max 0 (min (x i a - lo a) (L a))
  let tipL : Fin 15 → Fin 7 → ℝ := fun i a => max 0 (lo a - x i a)
  let tipH : Fin 15 → Fin 7 → ℝ := fun i a => max 0 (x i a - hi a)
  let C : Fin 15 → ℝ := fun i => ∑ a : Fin 7, (tipL i a + tipH i a)
  have huniq_low : ∀ a i, x i a < lo a → i = σ a ⟨0, by omega⟩ := by
    intro a i hi_lt
    let p := (σ a).symm i
    have hp_lt : p.val < 1 := by
      by_contra hge
      push Not at hge
      have hle : lo a ≤ x (σ a p) a := hσ_mono a (Fin.mk_le_mk.mpr hge)
      have hsp : σ a p = i := (σ a).apply_symm_apply i
      rw [hsp] at hle
      linarith
    have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by show p.val = 0; omega)
    calc i = σ a p := ((σ a).apply_symm_apply i).symm
      _ = σ a ⟨0, by omega⟩ := by rw [hp0]
  have huniq_high : ∀ a i, hi a < x i a → i = σ a ⟨14, by omega⟩ := by
    intro a i hi_gt
    let p := (σ a).symm i
    have hp_gt : 13 < p.val := by
      by_contra hle
      push Not at hle
      have hge : x (σ a p) a ≤ hi a := hσ_mono a (Fin.mk_le_mk.mpr hle)
      have hsp : σ a p = i := (σ a).apply_symm_apply i
      rw [hsp] at hge
      linarith
    have hp14 : p = ⟨14, by omega⟩ := Fin.ext (by show p.val = 14; have := p.isLt; omega)
    calc i = σ a p := ((σ a).apply_symm_apply i).symm
      _ = σ a ⟨14, by omega⟩ := by rw [hp14]
  have hC_nonneg : ∀ i, 0 ≤ C i := fun i =>
    Finset.sum_nonneg (fun a _ => add_nonneg (le_max_left _ _) (le_max_left _ _))
  have hy_mem : ∀ i a, 0 ≤ y i a ∧ y i a ≤ L a := fun i a =>
    ⟨le_max_left _ _, max_le (hL_nonneg a) (min_le_right _ _)⟩
  have hstar : ∀ i j, i ≠ j → l1Dist (y i) (y j) = (1 / 2 - C i) + (1 / 2 - C j) := by
    intro i j hij
    have hd := hx.2 i j hij
    unfold l1Dist at hd ⊢
    have hpt : ∀ a : Fin 7,
        |y i a - y j a| = |x i a - x j a| - (tipL i a + tipH i a) - (tipL j a + tipH j a) := by
      intro a
      apply clip_axis_abs_identity (lo a) (hi a) (x i a) (x j a) (hlo_hi a)
      · rintro ⟨h1, h2⟩
        exact hij ((huniq_low a i h1).trans (huniq_low a j h2).symm)
      · rintro ⟨h1, h2⟩
        exact hij ((huniq_high a i h1).trans (huniq_high a j h2).symm)
    calc (∑ a : Fin 7, |y i a - y j a|)
        = ∑ a : Fin 7, (|x i a - x j a| - (tipL i a + tipH i a) - (tipL j a + tipH j a)) :=
          Finset.sum_congr rfl (fun a _ => hpt a)
      _ = (∑ a : Fin 7, |x i a - x j a|) - C i - C j := by
          simp only [C, Finset.sum_sub_distrib]
      _ = 1 - C i - C j := by rw [hd]
      _ = (1 / 2 - C i) + (1 / 2 - C j) := by ring
  have hy_low0 : ∀ a, y (σ a ⟨0, by omega⟩) a = 0 := by
    intro a
    have hle : x (σ a ⟨0, by omega⟩) a ≤ lo a :=
      hσ_mono a (by decide : (⟨0, by omega⟩ : Fin 15) ≤ ⟨1, by omega⟩)
    simp only [y, L]
    rw [min_eq_left (by linarith [hlo_hi a]), max_eq_left (by linarith)]
  have hy_low1 : ∀ a, y (σ a ⟨1, by omega⟩) a = 0 := by
    intro a
    simp only [y, L, lo, sub_self, min_eq_left (hL_nonneg a), max_self]
  have hy_high13 : ∀ a, y (σ a ⟨13, by omega⟩) a = L a := by
    intro a
    simp only [y, L, hi, min_self, max_eq_right (hL_nonneg a)]
  have hy_high14 : ∀ a, y (σ a ⟨14, by omega⟩) a = L a := by
    intro a
    have hge : hi a ≤ x (σ a ⟨14, by omega⟩) a :=
      hσ_mono a (by decide : (⟨13, by omega⟩ : Fin 15) ≤ ⟨14, by omega⟩)
    simp only [y, L]
    rw [min_eq_right (by linarith), max_eq_right (hL_nonneg a)]
  have hlow_two : ∀ a, ∃ i j : Fin 15, i ≠ j ∧ y i a = 0 ∧ y j a = 0 := fun a =>
    ⟨σ a ⟨0, by omega⟩, σ a ⟨1, by omega⟩,
      fun h => by have := (σ a).injective h; simp at this, hy_low0 a, hy_low1 a⟩
  have hhigh_two : ∀ a, ∃ i j : Fin 15, i ≠ j ∧ y i a = L a ∧ y j a = L a := fun a =>
    ⟨σ a ⟨13, by omega⟩, σ a ⟨14, by omega⟩,
      fun h => by have := (σ a).injective h; simp at this, hy_high13 a, hy_high14 a⟩
  have howner_exists : ∀ i, 0 < C i → ∃ p : Fin 7 × Bool,
      (if p.2 then hi p.1 < x i p.1 else x i p.1 < lo p.1) := by
    intro i hCi
    by_contra hno
    push Not at hno
    have hzero : C i = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have h1 : lo a ≤ x i a := by
        have h := hno (a, false)
        simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at h
        exact h
      have h2 : x i a ≤ hi a := by
        have h := hno (a, true)
        simp only [↓reduceIte, not_lt] at h
        exact h
      simp [tipL, tipH, max_eq_left (by linarith : lo a - x i a ≤ 0),
            max_eq_left (by linarith : x i a - hi a ≤ 0)]
    linarith
  let endOf : Fin 15 → Fin 7 × Bool := fun i =>
    if h : 0 < C i then Classical.choose (howner_exists i h) else (⟨0, by omega⟩, false)
  have hend_spec : ∀ i (h : 0 < C i),
      (if (endOf i).2 then hi (endOf i).1 < x i (endOf i).1 else x i (endOf i).1 < lo (endOf i).1) := by
    intro i h
    simp only [endOf, dite_eq_left h]
    exact Classical.choose_spec (howner_exists i h)
  have howner_ends : ∃ (e : Fin 15 → Fin 7 × Bool),
      (∀ i, 0 < C i → y i (e i).1 = if (e i).2 then L (e i).1 else 0) ∧
      (∀ i j, 0 < C i → 0 < C j → e i = e j → i = j) := by
    refine ⟨endOf, ?_, ?_⟩
    · intro i hCi
      have hs := hend_spec i hCi
      generalize hpair : endOf i = p at hs ⊢
      rcases p with ⟨a, s⟩
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hi0 : i = σ a ⟨0, by omega⟩ := huniq_low a i hs
        rw [hi0]; exact hy_low0 a
      · simp only [↓reduceIte] at hs ⊢
        have hi14 : i = σ a ⟨14, by omega⟩ := huniq_high a i hs
        rw [hi14]; exact hy_high14 a
    · intro i j hCi hCj heq
      have hsi := hend_spec i hCi
      have hsj := hend_spec j hCj
      rw [heq] at hsi
      generalize hpair : endOf j = p at hsi hsj
      rcases p with ⟨a, s⟩
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsi hsj
        exact (huniq_low a i hsi).trans (huniq_low a j hsj).symm
      · simp only [↓reduceIte] at hsi hsj
        exact (huniq_high a i hsi).trans (huniq_high a j hsj).symm
  have howners_le : (Finset.univ.filter (fun i : Fin 15 => 0 < C i)).card ≤ 14 := by
    rcases howner_ends with ⟨e, _, he_inj⟩
    have hcard := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter (fun i : Fin 15 => 0 < C i))
      (t := (Finset.univ : Finset (Fin 7 × Bool))) e
      (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact he_inj i j hi hj heq)
    have h14 : (Finset.univ : Finset (Fin 7 × Bool)).card = 14 := by decide
    omega
  let cfg : ClippedConfig := {
    y := y, L := L, C := C,
    hL_nonneg := hL_nonneg, hC_nonneg := hC_nonneg, hy_mem := hy_mem,
    hstar := hstar, hlow_two := hlow_two, hhigh_two := hhigh_two,
    howner_ends := howner_ends, howners_le := howners_le
  }
  let ord : AxisOrdering cfg := {
    perm := σ,
    hmono := fun a p q hpq => by
      have hle := hσ_mono a hpq
      simp only [cfg, y]
      exact max_le_max_left 0 (min_le_min_right (L a) (sub_le_sub_right hle (lo a)))
    hlow0 := hy_low0, hlow1 := hy_low1, hhigh13 := hy_high13, hhigh14 := hy_high14
  }
  have hex_non : ∃ c : Fin 15, c ∉ cfg.ownerSet := by
    by_contra hall
    push Not at hall
    have heq : cfg.ownerSet = Finset.univ := by
      ext i; simp [hall i]
    have hc15 : cfg.ownerSet.card = 15 := by rw [heq]; decide
    have := cfg.howners_le
    change cfg.ownerSet.card ≤ 14 at this
    omega
  rcases hex_non with ⟨c, hc⟩
  simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
  have hCc : cfg.C c = 0 := le_antisymm hc (cfg.hC_nonneg c)
  refine ⟨cfg, ord, c, hCc, ?_⟩
  simp [ClippedConfig.r, hCc]

/-! ## C03: Lemma 2.1 — Radius bounds, pair-box identity, and axis width bounds -/

private lemma coordBoxDist_1d (a b c : ℝ) :
    max 0 (min b c - a) + max 0 (a - max b c) = (|a - b| + |a - c| - |b - c|) / 2 := by
  rcases le_total b c with hbc | hcb
  · rw [min_eq_left hbc, max_eq_right hbc, abs_of_nonpos (by linarith : b - c ≤ 0)]
    by_cases hab : a ≤ b
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · push Not at hab
      by_cases hac : a ≤ c
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · push Not at hac
        rw [max_eq_left (by linarith), max_eq_right (by linarith),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
  · rw [min_eq_right hcb, max_eq_left hcb, abs_of_nonneg (by linarith : 0 ≤ b - c)]
    by_cases hac : a ≤ c
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · push Not at hac
      by_cases hab : a ≤ b
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
      · push Not at hab
        rw [max_eq_left (by linarith), max_eq_right (by linarith),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring

lemma coordBoxDist_eq_r (cfg : ClippedConfig) (k u v : Fin 15)
    (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v) :
    coordBoxDist cfg.y k u v = cfg.r k := by
  unfold coordBoxDist
  have h1 : ∀ a : Fin 7,
      max 0 (min (cfg.y u a) (cfg.y v a) - cfg.y k a) +
      max 0 (cfg.y k a - max (cfg.y u a) (cfg.y v a)) =
      (|cfg.y k a - cfg.y u a| + |cfg.y k a - cfg.y v a| - |cfg.y u a - cfg.y v a|) / 2 :=
    fun a => coordBoxDist_1d (cfg.y k a) (cfg.y u a) (cfg.y v a)
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (l1Dist (cfg.y k) (cfg.y u) + l1Dist (cfg.y k) (cfg.y v) - l1Dist (cfg.y u) (cfg.y v)) / 2 = cfg.r k
  rw [cfg.hstar k u hku, cfg.hstar k v hkv, cfg.hstar u v huv]
  simp only [ClippedConfig.r]
  ring

lemma r_nonneg (cfg : ClippedConfig) (k : Fin 15) : 0 ≤ cfg.r k := by
  have hex : ∃ u v : Fin 15, k ≠ u ∧ k ≠ v ∧ u ≠ v := by
    let u : Fin 15 := ⟨(k.val + 1) % 15, by omega⟩
    let v : Fin 15 := ⟨(k.val + 2) % 15, by omega⟩
    refine ⟨u, v, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> simp [u, v] at hv <;> omega
  rcases hex with ⟨u, v, hku, hkv, huv⟩
  rw [← coordBoxDist_eq_r cfg k u v hku hkv huv]
  exact Finset.sum_nonneg (fun a _ => add_nonneg (le_max_left _ _) (le_max_left _ _))

lemma coord_le_r (cfg : ClippedConfig) (k : Fin 15) (a : Fin 7) :
    cfg.y k a ≤ cfg.r k ∧ cfg.L a - cfg.y k a ≤ cfg.r k := by
  constructor
  · rcases cfg.hlow_two a with ⟨u, v, huv, hu0, hv0⟩
    by_cases hku : k = u
    · rw [hku, hu0]; exact r_nonneg cfg u
    · by_cases hkv : k = v
      · rw [hkv, hv0]; exact r_nonneg cfg v
      · rw [← coordBoxDist_eq_r cfg k u v hku hkv huv]
        unfold coordBoxDist
        have hterm : cfg.y k a ≤
            max 0 (min (cfg.y u a) (cfg.y v a) - cfg.y k a) +
            max 0 (cfg.y k a - max (cfg.y u a) (cfg.y v a)) := by
          rw [hu0, hv0, min_self, max_self, sub_zero]
          have h0 : 0 ≤ cfg.y k a := (cfg.hy_mem k a).1
          linarith [le_max_left (0 : ℝ) (0 - cfg.y k a), le_max_right (0 : ℝ) (cfg.y k a)]
        exact hterm.trans (Finset.single_le_sum
          (f := fun b : Fin 7 =>
            max 0 (min (cfg.y u b) (cfg.y v b) - cfg.y k b) +
            max 0 (cfg.y k b - max (cfg.y u b) (cfg.y v b)))
          (fun b _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ a))
  · rcases cfg.hhigh_two a with ⟨u, v, huv, huL, hvL⟩
    by_cases hku : k = u
    · rw [hku, huL, sub_self]; exact r_nonneg cfg u
    · by_cases hkv : k = v
      · rw [hkv, hvL, sub_self]; exact r_nonneg cfg v
      · rw [← coordBoxDist_eq_r cfg k u v hku hkv huv]
        unfold coordBoxDist
        have hterm : cfg.L a - cfg.y k a ≤
            max 0 (min (cfg.y u a) (cfg.y v a) - cfg.y k a) +
            max 0 (cfg.y k a - max (cfg.y u a) (cfg.y v a)) := by
          rw [huL, hvL, min_self, max_self]
          linarith [le_max_right (0 : ℝ) (cfg.L a - cfg.y k a),
                    le_max_left (0 : ℝ) (cfg.y k a - cfg.L a)]
        exact hterm.trans (Finset.single_le_sum
          (f := fun b : Fin 7 =>
            max 0 (min (cfg.y u b) (cfg.y v b) - cfg.y k b) +
            max 0 (cfg.y k b - max (cfg.y u b) (cfg.y v b)))
          (fun b _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ a))

theorem lem_radii_proved (cfg : ClippedConfig) :
    (∀ k u v : Fin 15, k ≠ u → k ≠ v → u ≠ v → coordBoxDist cfg.y k u v = cfg.r k) ∧
    (∀ i : Fin 15, (1 : ℝ) / 12 ≤ cfg.r i ∧ cfg.r i ≤ 1 / 2) ∧
    (∀ a : Fin 7, ∀ e : Fin 15, (cfg.y e a = 0 ∨ cfg.y e a = cfg.L a) → cfg.L a ≤ cfg.r e) ∧
    (∀ a : Fin 7, ∀ i : Fin 15, cfg.L a ≤ 2 * cfg.r i) ∧
    (∀ i : Fin 15, 2 ≤ cfg.mu i ∧ cfg.mu i ≤ 12 ∧ (cfg.C i = 0 → cfg.mu i = 2)) := by
  have hnon : ∃ c : Fin 15, cfg.C c = 0 := by
    by_contra hall
    push Not at hall
    have heq : cfg.ownerSet = Finset.univ := by
      ext i
      simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_le_of_ne (cfg.hC_nonneg i) (Ne.symm (hall i))
    have hc15 : cfg.ownerSet.card = 15 := by rw [heq]; decide
    have := cfg.howners_le
    change cfg.ownerSet.card ≤ 14 at this
    omega
  rcases hnon with ⟨c, hCc⟩
  have hrc : cfg.r c = 1 / 2 := by simp [ClippedConfig.r, hCc]
  have hr_bounds : ∀ i : Fin 15, (1 : ℝ) / 12 ≤ cfg.r i ∧ cfg.r i ≤ 1 / 2 := by
    intro i
    refine ⟨?_, by simp only [ClippedConfig.r]; linarith [cfg.hC_nonneg i]⟩
    by_cases hic : i = c
    · rw [hic, hrc]; norm_num
    · have hsum : l1Dist (cfg.y i) (cfg.y c) ≤ 7 * cfg.r i := by
        unfold l1Dist
        calc (∑ a : Fin 7, |cfg.y i a - cfg.y c a|)
            ≤ ∑ _a : Fin 7, cfg.r i := by
              apply Finset.sum_le_sum
              intro a _
              have h1 := cfg.hy_mem i a
              have h2 := cfg.hy_mem c a
              have h3 := coord_le_r cfg i a
              rw [abs_le]
              constructor <;> linarith
          _ = 7 * cfg.r i := by simp
      have hstar := cfg.hstar i c hic
      change l1Dist (cfg.y i) (cfg.y c) = cfg.r i + cfg.r c at hstar
      rw [hstar, hrc] at hsum
      linarith
  refine ⟨coordBoxDist_eq_r cfg, hr_bounds, ?_, ?_, ?_⟩
  · intro a e he
    have h := coord_le_r cfg e a
    rcases he with h0 | hL
    · linarith
    · linarith
  · intro a i
    have h := coord_le_r cfg i a
    linarith
  · intro i
    rcases hr_bounds i with ⟨hlo, hhi⟩
    have hrpos : 0 < cfg.r i := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [ClippedConfig.mu]
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hrpos]
      linarith
    · simp only [ClippedConfig.mu]
      rw [inv_le_comm₀ hrpos (by norm_num : (0 : ℝ) < 12)]
      linarith
    · intro hCi
      simp [ClippedConfig.mu, ClippedConfig.r, hCi]

/-! ## C04: Cut-energy identity and reusable 1-axis cut expansion -/

lemma axis_gap_nonneg_and_sum (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) :
    (∀ k : Fin 12, 0 ≤ ord.gap a k) ∧ (∑ k : Fin 12, ord.gap a k) = cfg.L a := by
  constructor
  · intro k
    unfold AxisOrdering.gap
    exact sub_nonneg.mpr (ord.hmono a (Fin.mk_le_mk.mpr (by omega)))
  · unfold AxisOrdering.gap cutRightPos cutLeftPos
    have hsum : (∑ k : Fin 12,
        (cfg.y (ord.perm a ⟨k.val + 2, by omega⟩) a -
         cfg.y (ord.perm a ⟨k.val + 1, by omega⟩) a)) =
        cfg.y (ord.perm a idx13_15) a - cfg.y (ord.perm a idx1_15) a := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
                 idx13_15, idx1_15]
      ring
    rw [hsum, ord.hhigh13 a, ord.hlow1 a, sub_zero]

private lemma sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (f (m + 1) - f m)) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      ring

/-- Exact 1-axis distance decomposition into separated cuts `k ∈ {0, ..., 11}`. -/
lemma axis_dist_eq_sum_sep_gaps (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (a : Fin 7) (i j : Fin 15) :
    |cfg.y i a - cfg.y j a| =
      ∑ k : Fin 12,
        if (i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
           (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)
        then ord.gap a k else 0 := by
  let p := (ord.perm a).symm i
  let q := (ord.perm a).symm j
  have hi : cfg.y i a = cfg.y (ord.perm a p) a := by simp [p]
  have hj : cfg.y j a = cfg.y (ord.perm a q) a := by simp [q]
  have hmem : ∀ (u : Fin 15) (k : Fin 12), u ∈ ord.prefixSet a k ↔ ((ord.perm a).symm u).val < k.val + 2 := by
    intro u k; simp [AxisOrdering.prefixSet]
  have haux : ∀ (u v : Fin 15), u.val ≤ v.val →
      cfg.y (ord.perm a v) a - cfg.y (ord.perm a u) a =
        ∑ k : Fin 12, if u.val < k.val + 2 ∧ k.val + 2 ≤ v.val then ord.gap a k else 0 := by
    intro u v huv
    have h01 : cfg.y (ord.perm a idx0_15) a = cfg.y (ord.perm a idx1_15) a := by
      rw [ord.hlow0, ord.hlow1]
    have h1314 : cfg.y (ord.perm a idx13_15) a = cfg.y (ord.perm a idx14_15) a := by
      rw [ord.hhigh13, ord.hhigh14]
    let f : ℕ → ℝ := fun n =>
      if h : n < 15 then cfg.y (ord.perm a ⟨n, h⟩) a else cfg.L a
    have hfeq : ∀ (r : Fin 15), cfg.y (ord.perm a r) a = f r.val := fun r => by simp [f, r.isLt]
    rw [hfeq v, hfeq u]
    have hf01 : f 0 = f 1 := by
      change cfg.y (ord.perm a idx0_15) a = cfg.y (ord.perm a idx1_15) a
      exact h01
    have hf1314 : f 13 = f 14 := by
      change cfg.y (ord.perm a idx13_15) a = cfg.y (ord.perm a idx14_15) a
      exact h1314
    have hgap : ∀ k : Fin 12, ord.gap a k = f (k.val + 2) - f (k.val + 1) := by
      intro k; simp [AxisOrdering.gap, cutRightPos, cutLeftPos, f,
        show k.val + 2 < 15 by omega, show k.val + 1 < 15 by omega]
    simp_rw [hgap]
    have hclamp : ∀ n : ℕ, n < 15 → f n = f (min 13 (max 1 n)) := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | h0
      · simp [hf01]
      · rcases eq_or_ne n 14 with rfl | h14
        · simp [hf1314]
        · have : min 13 (max 1 n) = n := by omega
          rw [this]
    rw [hclamp v.val v.isLt, hclamp u.val u.isLt]
    let u' := min 13 (max 1 u.val)
    let v' := min 13 (max 1 v.val)
    have hu'v' : u' ≤ v' := by omega
    have hu'1 : 1 ≤ u' := by omega
    have hv'13 : v' ≤ 13 := by omega
    have hcond : ∀ k : Fin 12,
        (u.val < k.val + 2 ∧ k.val + 2 ≤ v.val) ↔ (u' ≤ k.val + 1 ∧ k.val + 1 < v') := by
      intro k; omega
    simp_rw [hcond]
    have hfin : (∑ k : Fin 12, if u' ≤ k.val + 1 ∧ k.val + 1 < v' then f (k.val + 2) - f (k.val + 1) else 0) =
        ∑ m ∈ Finset.Ico u' v', (f (m + 1) - f m) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k.val + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr hk
      · intro k₁ _ k₂ _ heq
        ext; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨⟨m - 1, by omega⟩, ?_, by simp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show u' ≤ (m - 1) + 1 ∧ (m - 1) + 1 < v'
        omega
      · intro k _; rfl
    rw [hfin, sum_Ico_telescope f u' v' hu'v']
  rcases le_total p.val q.val with hpq | hqp
  · rw [hi, hj, abs_of_nonpos (sub_nonpos.mpr (ord.hmono a (Fin.mk_le_mk.mpr hpq))), neg_sub]
    rw [haux p q hpq]
    apply Finset.sum_congr rfl
    intro k _
    have hiff : (p.val < k.val + 2 ∧ k.val + 2 ≤ q.val) ↔
        ((i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
         (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)) := by
      rw [hmem i k, hmem j k]; omega
    simp [hiff]
  · rw [hi, hj, abs_of_nonneg (sub_nonneg.mpr (ord.hmono a (Fin.mk_le_mk.mpr hqp)))]
    rw [haux q p hqp]
    apply Finset.sum_congr rfl
    intro k _
    have hiff : (q.val < k.val + 2 ∧ k.val + 2 ≤ p.val) ↔
        ((i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
         (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)) := by
      rw [hmem i k, hmem j k]; omega
    simp [hiff]

/-- Reusable cut-expansion identity: for any symmetric weight `w i j = w j i`,
`∑_{i < j} w i j * d(i, j) = ∑_a ∑_k δ_{a,k} * ∑_{i ∈ P_{a,k}} ∑_{j ∉ P_{a,k}} w i j`. -/
lemma weighted_dist_eq_cut_sum (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (w : Fin 15 → Fin 15 → ℝ) (hw_symm : ∀ i j, w i j = w j i) :
    (∑ i : Fin 15, ∑ j : Fin 15, if i < j then w i j * l1Dist (cfg.y i) (cfg.y j) else 0) =
      ∑ a : Fin 7, ∑ k : Fin 12,
        ord.gap a k * (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k, w i j) := by
  have h1 : (∑ i : Fin 15, ∑ j : Fin 15, if i < j then w i j * l1Dist (cfg.y i) (cfg.y j) else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15, w i j * l1Dist (cfg.y i) (cfg.y j) := by
    have hsym : ∀ i j : Fin 15, w i j * l1Dist (cfg.y i) (cfg.y j) =
        w j i * l1Dist (cfg.y j) (cfg.y i) := by
      intro i j
      rw [hw_symm i j]
      congr 1
      unfold l1Dist
      apply Finset.sum_congr rfl; intro a _; exact abs_sub_comm _ _
    have hdiag : ∀ i : Fin 15, w i i * l1Dist (cfg.y i) (cfg.y i) = 0 := by
      intro i; simp [l1Dist]
    have hsplit : (∑ i : Fin 15, ∑ j : Fin 15, w i j * l1Dist (cfg.y i) (cfg.y j)) =
        (∑ i : Fin 15, ∑ j : Fin 15, if i < j then w i j * l1Dist (cfg.y i) (cfg.y j) else 0) +
        (∑ i : Fin 15, ∑ j : Fin 15, if j < i then w i j * l1Dist (cfg.y i) (cfg.y j) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt.mpr (le_of_lt hij)]
      · simp [hdiag i]
      · simp [hji, not_lt.mpr (le_of_lt hji)]
    have hswap : (∑ i : Fin 15, ∑ j : Fin 15, if j < i then w i j * l1Dist (cfg.y i) (cfg.y j) else 0) =
        ∑ i : Fin 15, ∑ j : Fin 15, if i < j then w i j * l1Dist (cfg.y i) (cfg.y j) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hsym j i]
    rw [hsplit, hswap]; ring
  rw [h1]
  have h2 : (∑ i : Fin 15, ∑ j : Fin 15, w i j * l1Dist (cfg.y i) (cfg.y j)) =
      ∑ a : Fin 7, ∑ k : Fin 12, ord.gap a k *
        (∑ i : Fin 15, ∑ j : Fin 15,
          if (i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
             (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)
          then w i j else 0) := by
    let F : Fin 15 → Fin 15 → Fin 7 → Fin 12 → ℝ := fun i j a k =>
      w i j * (if (i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
                  (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)
               then ord.gap a k else 0)
    have hstep1 : (∑ i : Fin 15, ∑ j : Fin 15, w i j * l1Dist (cfg.y i) (cfg.y j)) =
        ∑ i : Fin 15, ∑ j : Fin 15, ∑ a : Fin 7, ∑ k : Fin 12, F i j a k := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp only [l1Dist, axis_dist_eq_sum_sep_gaps cfg ord, Finset.mul_sum, F]
    have hstep2 : (∑ i : Fin 15, ∑ j : Fin 15, ∑ a : Fin 7, ∑ k : Fin 12, F i j a k) =
        ∑ a : Fin 7, ∑ k : Fin 12, ∑ i : Fin 15, ∑ j : Fin 15, F i j a k := by
      calc (∑ i : Fin 15, ∑ j : Fin 15, ∑ a : Fin 7, ∑ k : Fin 12, F i j a k)
          = ∑ i : Fin 15, ∑ a : Fin 7, ∑ j : Fin 15, ∑ k : Fin 12, F i j a k := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ a : Fin 7, ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 12, F i j a k := Finset.sum_comm
        _ = ∑ a : Fin 7, ∑ i : Fin 15, ∑ k : Fin 12, ∑ j : Fin 15, F i j a k := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ a : Fin 7, ∑ k : Fin 12, ∑ i : Fin 15, ∑ j : Fin 15, F i j a k := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    rw [hstep1, hstep2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [F]
    split_ifs <;> ring
  rw [h2, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have hinner : (∑ i : Fin 15, ∑ j : Fin 15,
      if (i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
         (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)
      then w i j else 0) =
      2 * (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k, w i j) := by
    have hdisj : ∀ i j : Fin 15,
        (if (i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k) ∨
            (j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k)
         then w i j else 0) =
        (if i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k then w i j else 0) +
        (if j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k then w i j else 0) := by
      intro i j
      by_cases hi : i ∈ ord.prefixSet a k <;> by_cases hj : j ∈ ord.prefixSet a k <;> simp [hi, hj]
    simp_rw [hdisj, Finset.sum_add_distrib]
    have hpart1 : (∑ i : Fin 15, ∑ j : Fin 15,
        if i ∈ ord.prefixSet a k ∧ j ∉ ord.prefixSet a k then w i j else 0) =
        ∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k, w i j := by
      have hfilt : (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k, w i j) =
          ∑ i : Fin 15, if i ∈ ord.prefixSet a k then
            (∑ j : Fin 15, if j ∉ ord.prefixSet a k then w i j else 0) else 0 := by
        rw [← Finset.sum_filter]
        have h1 : Finset.univ.filter (fun i => i ∈ ord.prefixSet a k) = ord.prefixSet a k := by
          ext i; simp
        rw [h1]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]
        congr 1; ext j; simp
      rw [hfilt]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ ord.prefixSet a k <;> simp [hi]
    have hpart2 : (∑ i : Fin 15, ∑ j : Fin 15,
        if j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k then w i j else 0) =
        ∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k, w i j := by
      rw [Finset.sum_comm]
      have : (∑ j : Fin 15, ∑ i : Fin 15,
          if j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k then w i j else 0) =
          ∑ j : Fin 15, ∑ i : Fin 15,
          if j ∈ ord.prefixSet a k ∧ i ∉ ord.prefixSet a k then w j i else 0 := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        rw [hw_symm i j]
      rw [this]; exact hpart1
    rw [hpart1, hpart2]; ring
  rw [hinner]; ring

theorem cut_energy_identity_proved (cfg : ClippedConfig) (ord : AxisOrdering cfg) :
    0 < cfg.totalMass ∧
    (∀ a : Fin 7, (∀ k : Fin 12, 0 ≤ ord.gap a k) ∧ (∑ k : Fin 12, ord.gap a k) = cfg.L a) ∧
    (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i + cfg.mu j) / cfg.totalMass else 0) = 14 ∧
    (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i * cfg.mu j / cfg.totalMass) * l1Dist (cfg.y i) (cfg.y j) else 0) = 14 ∧
    ord.totalEnergy = 14 := by
  have hrad := lem_radii_proved cfg
  have hmu_ge2 : ∀ i : Fin 15, 2 ≤ cfg.mu i := fun i => (hrad.2.2.2.2 i).1
  have hT_pos : 0 < cfg.totalMass := by
    unfold ClippedConfig.totalMass
    have h30 : (30 : ℝ) ≤ ∑ i : Fin 15, cfg.mu i := by
      calc (30 : ℝ) = ∑ _i : Fin 15, (2 : ℝ) := by norm_num
        _ ≤ ∑ i : Fin 15, cfg.mu i := Finset.sum_le_sum (fun i _ => hmu_ge2 i)
    linarith
  have hT_ne : cfg.totalMass ≠ 0 := ne_of_gt hT_pos
  have hsum_pairs : (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i + cfg.mu j) / cfg.totalMass else 0) = 14 := by
    have h2 : (∑ i : Fin 15, ∑ j : Fin 15, if i ≠ j then cfg.mu i + cfg.mu j else 0) =
        2 * (∑ i : Fin 15, ∑ j : Fin 15, if i < j then cfg.mu i + cfg.mu j else 0) := by
      have hsplit : (∑ i : Fin 15, ∑ j : Fin 15, if i ≠ j then cfg.mu i + cfg.mu j else 0) =
          (∑ i : Fin 15, ∑ j : Fin 15, if i < j then cfg.mu i + cfg.mu j else 0) +
          (∑ i : Fin 15, ∑ j : Fin 15, if j < i then cfg.mu i + cfg.mu j else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, ne_of_lt hij, not_lt.mpr (le_of_lt hij)]
        · simp
        · simp [hji, ne_of_gt hji, not_lt.mpr (le_of_lt hji)]
      have hswap : (∑ i : Fin 15, ∑ j : Fin 15, if j < i then cfg.mu i + cfg.mu j else 0) =
          ∑ i : Fin 15, ∑ j : Fin 15, if i < j then cfg.mu i + cfg.mu j else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [add_comm]
      rw [hsplit, hswap]; ring
    have hne_val : (∑ i : Fin 15, ∑ j : Fin 15, if i ≠ j then cfg.mu i + cfg.mu j else 0) =
        28 * cfg.totalMass := by
      have hsub : ∀ i : Fin 15,
          (∑ j : Fin 15, if i ≠ j then cfg.mu i + cfg.mu j else 0) =
            14 * cfg.mu i + (cfg.totalMass - cfg.mu i) := by
        intro i
        have hfilt : (∑ j : Fin 15, if i ≠ j then cfg.mu i + cfg.mu j else 0) =
            ∑ j ∈ Finset.univ.erase i, (cfg.mu i + cfg.mu j) := by
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [ne_comm]
        rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        have h14 : (Finset.univ : Finset (Fin 15)).card - 1 = 14 := by decide
        rw [h14, nsmul_eq_mul]
        have hrem := Finset.add_sum_erase Finset.univ cfg.mu (Finset.mem_univ i)
        change cfg.mu i + ∑ j ∈ Finset.univ.erase i, cfg.mu j = cfg.totalMass at hrem
        push_cast
        linarith
      simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
               Finset.sum_const]
      have h15 : (Finset.univ : Finset (Fin 15)).card = 15 := by decide
      rw [h15, nsmul_eq_mul]
      push_cast
      change 14 * cfg.totalMass + (15 * cfg.totalMass - cfg.totalMass) = 28 * cfg.totalMass
      ring
    have hsum_num : (∑ i : Fin 15, ∑ j : Fin 15, if i < j then cfg.mu i + cfg.mu j else 0) =
        14 * cfg.totalMass := by linarith
    have hdiv : (∑ i : Fin 15, ∑ j : Fin 15,
        if i < j then (cfg.mu i + cfg.mu j) / cfg.totalMass else 0) =
        (∑ i : Fin 15, ∑ j : Fin 15, if i < j then cfg.mu i + cfg.mu j else 0) / cfg.totalMass := by
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp
    rw [hdiv, hsum_num, mul_div_cancel_right₀ _ hT_ne]
  have hpair_dist : (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i * cfg.mu j / cfg.totalMass) * l1Dist (cfg.y i) (cfg.y j) else 0) = 14 := by
    rw [← hsum_pairs]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with hij
    · have hne : i ≠ j := ne_of_lt hij
      have hstar := cfg.hstar i j hne
      change l1Dist (cfg.y i) (cfg.y j) = cfg.r i + cfg.r j at hstar
      rw [hstar]
      have hri : cfg.r i ≠ 0 := by linarith [(hrad.2.1 i).1]
      have hrj : cfg.r j ≠ 0 := by linarith [(hrad.2.1 j).1]
      simp only [ClippedConfig.mu]
      field_simp [hri, hrj, hT_ne]
      ring
    · rfl
  have hcut : ord.totalEnergy = 14 := by
    rw [← hpair_dist]
    have hwc := weighted_dist_eq_cut_sum cfg ord
      (fun i j => cfg.mu i * cfg.mu j / cfg.totalMass)
      (fun i j => by ring)
    rw [hwc]
    unfold AxisOrdering.totalEnergy AxisOrdering.axisEnergy cutWeight
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro k _
    congr 1
    have hcomp : (∑ j ∈ Finset.univ \ ord.prefixSet a k, cfg.mu j) =
        cfg.totalMass - ∑ i ∈ ord.prefixSet a k, cfg.mu i := by
      have := Finset.sum_sdiff (s₁ := ord.prefixSet a k) (s₂ := Finset.univ)
        (Finset.subset_univ _) (f := cfg.mu)
      change (∑ x ∈ Finset.univ \ ord.prefixSet a k, cfg.mu x) +
        (∑ x ∈ ord.prefixSet a k, cfg.mu x) = cfg.totalMass at this
      linarith
    symm
    calc (∑ i ∈ ord.prefixSet a k, ∑ j ∈ Finset.univ \ ord.prefixSet a k,
            cfg.mu i * cfg.mu j / cfg.totalMass)
        = ∑ i ∈ ord.prefixSet a k,
            (cfg.mu i * (∑ j ∈ Finset.univ \ ord.prefixSet a k, cfg.mu j)) / cfg.totalMass := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = (∑ i ∈ ord.prefixSet a k, cfg.mu i) *
            (cfg.totalMass - ∑ i ∈ ord.prefixSet a k, cfg.mu i) / cfg.totalMass := by
          rw [← Finset.sum_div, ← Finset.sum_mul, hcomp]
  exact ⟨hT_pos, axis_gap_nonneg_and_sum cfg ord, hsum_pairs, hpair_dist, hcut⟩

/-! ## C05: Owner profiles, `m = 12` transfer `(1,0,6) → (0,2,5)`, and `m = 13` dichotomy -/

theorem owner_profiles_and_m12_transfer_proved :
    (∀ S : Finset (Fin 7 × Bool),
      let deg (a : Fin 7) : ℕ := (S.filter (fun p => p.1 = a)).card
      let n0 := (Finset.univ.filter (fun a : Fin 7 => deg a = 0)).card
      let n1 := (Finset.univ.filter (fun a : Fin 7 => deg a = 1)).card
      let n2 := (Finset.univ.filter (fun a : Fin 7 => deg a = 2)).card
      n0 + n1 + n2 = 7 ∧ n1 + 2 * n2 = S.card) ∧
    (∀ (cfg : ClippedConfig) (a : Fin 7),
      cfg.ownerCount = 12 → 0 < cfg.L a →
      ∃ i : Fin 15, 0 < cfg.C i ∧ (cfg.y i a = 0 ∨ cfg.y i a = cfg.L a)) ∧
    (Nat.choose 12 2 * (9 * 7 * 5 * 3 * 1) = 62370) ∧
    (∀ f : Fin 7 × Bool → Option (Fin 13),
      (∀ o : Fin 13, ∃ p : Fin 7 × Bool, f p = some o) →
      (∀ a : Fin 7, ∀ o : Fin 13, ¬ (f (a, false) = some o ∧ f (a, true) = some o)) →
      ((Finset.univ.filter (fun p => f p = none)).card = 1 ∧
        ∀ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card = 1) ∨
      ((Finset.univ.filter (fun p => f p = none)).card = 0 ∧
        ∃ o : Fin 13, ∃ a₁ a₂ : Fin 7, a₁ ≠ a₂ ∧
          (∃ s₁ : Bool, f (a₁, s₁) = some o) ∧ (∃ s₂ : Bool, f (a₂, s₂) = some o))) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro S
    let deg (a : Fin 7) : ℕ := (S.filter (fun p => p.1 = a)).card
    have hdeg_le : ∀ a : Fin 7, deg a ≤ 2 := by
      intro a
      have hsub : S.filter (fun p => p.1 = a) ⊆ {(a, false), (a, true)} := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rcases p with ⟨a', b⟩
        rcases hp with ⟨_, rfl⟩
        cases b <;> simp
      have hle : deg a ≤ ({(a, false), (a, true)} : Finset (Fin 7 × Bool)).card :=
        Finset.card_le_card hsub
      have h2 : ({(a, false), (a, true)} : Finset (Fin 7 × Bool)).card ≤ 2 := Finset.card_le_two
      omega
    have hsum_deg : (∑ a : Fin 7, deg a) = S.card := by
      have := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin 7)))
        (f := Prod.fst) (fun p _ => Finset.mem_univ p.1)
      exact this.symm
    have hpart : (Finset.univ.filter (fun a : Fin 7 => deg a = 0)).card +
        (Finset.univ.filter (fun a : Fin 7 => deg a = 1)).card +
        (Finset.univ.filter (fun a : Fin 7 => deg a = 2)).card = 7 := by
      have hu : (Finset.univ.filter (fun a : Fin 7 => deg a = 0)) ∪
          (Finset.univ.filter (fun a : Fin 7 => deg a = 1)) ∪
          (Finset.univ.filter (fun a : Fin 7 => deg a = 2)) = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hdeg_le a; omega
      have hcard_u : ((Finset.univ.filter (fun a : Fin 7 => deg a = 0)) ∪
          (Finset.univ.filter (fun a : Fin 7 => deg a = 1)) ∪
          (Finset.univ.filter (fun a : Fin 7 => deg a = 2))).card = 7 := by
        rw [hu]; decide
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at hcard_u
      · exact hcard_u
      · rw [Finset.disjoint_left]; intro a ha hb
        simp only [Finset.mem_filter] at ha hb; omega
      · rw [Finset.disjoint_left]; intro a ha hb
        simp only [Finset.mem_union, Finset.mem_filter] at ha hb; omega
    have hcnt : (Finset.univ.filter (fun a : Fin 7 => deg a = 1)).card +
        2 * (Finset.univ.filter (fun a : Fin 7 => deg a = 2)).card = S.card := by
      rw [← hsum_deg]
      have hval : ∀ a : Fin 7, deg a =
          (if deg a = 1 then 1 else 0) + 2 * (if deg a = 2 then 1 else 0) := by
        intro a; have := hdeg_le a; split_ifs <;> omega
      calc (Finset.univ.filter (fun a : Fin 7 => deg a = 1)).card +
            2 * (Finset.univ.filter (fun a : Fin 7 => deg a = 2)).card
          = (∑ a : Fin 7, if deg a = 1 then 1 else 0) +
            2 * (∑ a : Fin 7, if deg a = 2 then 1 else 0) := by
            simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ a : Fin 7, ((if deg a = 1 then 1 else 0) + 2 * (if deg a = 2 then 1 else 0)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ a : Fin 7, deg a := Finset.sum_congr rfl (fun a _ => (hval a).symm)
    exact ⟨hpart, hcnt⟩
  · intro cfg a h12 hLa
    rcases cfg.hlow_two a with ⟨u₁, u₂, hu12, hu1, hu2⟩
    rcases cfg.hhigh_two a with ⟨v₁, v₂, hv12, hv1, hv2⟩
    have hdisj : ∀ u v : Fin 15, cfg.y u a = 0 → cfg.y v a = cfg.L a → u ≠ v := by
      intro u v h0 hL heq; subst heq; linarith
    let Q : Finset (Fin 15) := {u₁, u₂, v₁, v₂}
    have hQcard : Q.card = 4 := by
      have hu1v1 : u₁ ≠ v₁ := hdisj u₁ v₁ hu1 hv1
      have hu1v2 : u₁ ≠ v₂ := hdisj u₁ v₂ hu1 hv2
      have hu2v1 : u₂ ≠ v₁ := hdisj u₂ v₁ hu2 hv1
      have hu2v2 : u₂ ≠ v₂ := hdisj u₂ v₂ hu2 hv2
      simp [Q, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2]
    by_contra hno
    push Not at hno
    have hQsub : Q ⊆ Finset.univ \ cfg.ownerSet := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ClippedConfig.ownerSet,
                 Finset.mem_filter, not_lt]
      have hend : cfg.y i a = 0 ∨ cfg.y i a = cfg.L a := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp [hu1, hu2, hv1, hv2]
      by_contra hpos
      push Not at hpos
      rcases hend with h0 | hL
      · exact (hno i hpos).1 h0
      · exact (hno i hpos).2 hL
    have hle := Finset.card_le_card hQsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hle
    have h15 : (Finset.univ : Finset (Fin 15)).card = 15 := by decide
    change cfg.ownerSet.card = 12 at h12
    omega
  · intro f hsurj hno_same
    have h14 : (Finset.univ : Finset (Fin 7 × Bool)).card = 14 := by decide
    have hsum_fib : (Finset.univ.filter (fun p => f p = none)).card +
        ∑ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card = 14 := by
      rw [← h14]
      have htot := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin 7 × Bool)))
        (t := (Finset.univ : Finset (Option (Fin 13))))
        (f := f) (fun _ _ => Finset.mem_univ _)
      rw [htot, Fintype.sum_option]
    have hge1 : ∀ o : Fin 13, 1 ≤ (Finset.univ.filter (fun p => f p = some o)).card := by
      intro o
      rcases hsurj o with ⟨p, hp⟩
      exact Finset.card_pos.mpr ⟨p, by simp [hp]⟩
    have hsum_ge13 : 13 ≤ ∑ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card := by
      calc 13 = ∑ _o : Fin 13, 1 := by decide
        _ ≤ _ := Finset.sum_le_sum (fun o _ => hge1 o)
    have hnone_le : (Finset.univ.filter (fun p => f p = none)).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnone_le with h0 | h1
    · right
      refine ⟨h0, ?_⟩
      have hsum14 : ∑ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card = 14 := by omega
      have hex2 : ∃ o : Fin 13, 2 ≤ (Finset.univ.filter (fun p => f p = some o)).card := by
        by_contra hall
        push Not at hall
        have hle13 : ∑ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card ≤ 13 := by
          calc _ ≤ ∑ _o : Fin 13, 1 := Finset.sum_le_sum (fun o _ => Nat.lt_succ_iff.mp (hall o))
            _ = 13 := by decide
        omega
      rcases hex2 with ⟨o, ho2⟩
      obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) ho2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      refine ⟨o, p₁.1, p₂.1, ?_, ⟨p₁.2, hp₁⟩, ⟨p₂.2, hp₂⟩⟩
      intro heq
      rcases p₁ with ⟨a₁, s₁⟩; rcases p₂ with ⟨a₂, s₂⟩
      simp only at heq hp₁ hp₂
      subst heq
      cases s₁ <;> cases s₂
      · exact hp12 rfl
      · exact hno_same a₁ o ⟨hp₁, hp₂⟩
      · exact hno_same a₁ o ⟨hp₂, hp₁⟩
      · exact hp12 rfl
    · left
      refine ⟨h1, ?_⟩
      have hsum13 : ∑ o : Fin 13, (Finset.univ.filter (fun p => f p = some o)).card = 13 := by omega
      intro o
      by_contra hne
      have hge2 : 2 ≤ (Finset.univ.filter (fun p => f p = some o)).card := by
        have := hge1 o; omega
      have hbig : 14 ≤ ∑ o' : Fin 13, (Finset.univ.filter (fun p => f p = some o')).card := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun o' : Fin 13 => (Finset.univ.filter (fun p => f p = some o')).card) (Finset.mem_univ o)
        have hrest : 12 ≤ ∑ o' ∈ Finset.univ.erase o,
            (Finset.univ.filter (fun p => f p = some o')).card := by
          calc 12 = (Finset.univ.erase o).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ o)]; decide
            _ = ∑ _o' ∈ Finset.univ.erase o, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum (fun o' _ => hge1 o')
        omega
      omega

end Kusner7D
end
