/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-! ## C09: Lemma 4.1 — List Lemma and Vertex Characterization -/

private lemma activeEqAdj_symm (μ : Fin 15 → ℝ) {i j : Fin 15} (h : activeEqAdj μ i j) :
    activeEqAdj μ j i := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨rfl, h⟩)
  · exact Or.inr (Or.inl ⟨rfl, h⟩)

private lemma activeEq_rtg_symm (μ : Fin 15 → ℝ) {i j : Fin 15}
    (h : Relation.ReflTransGen (activeEqAdj μ) i j) :
    Relation.ReflTransGen (activeEqAdj μ) j i := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .trans (.single (activeEqAdj_symm μ hbc)) ih

private lemma activeEq_rtg_values (μ : Fin 15 → ℝ) {a b : Fin 15}
    (h : Relation.ReflTransGen (activeEqAdj μ) a b) :
    μ a = μ b ∨
      ((μ a = μ idx0_15 ∨ 2 * μ a = μ idx0_15) ∧
       (μ b = μ idx0_15 ∨ 2 * μ b = μ idx0_15)) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    rcases hbc with hbc | ⟨hb0, hbc⟩ | ⟨hc0, hbc⟩
    · rcases ih with hab | ⟨ha, hb⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr ⟨ha, by rwa [← hbc]⟩
    · have hb_val : μ b = μ idx0_15 := by rw [hb0]
      have hc_val : μ c = μ idx0_15 ∨ 2 * μ c = μ idx0_15 := Or.inr hbc
      rcases ih with hab | ⟨ha, _⟩
      · exact Or.inr ⟨Or.inl (hab.trans hb_val), hc_val⟩
      · exact Or.inr ⟨ha, hc_val⟩
    · have hc_val : μ c = μ idx0_15 ∨ 2 * μ c = μ idx0_15 := Or.inl (by rw [hc0])
      rcases ih with hab | ⟨ha, _⟩
      · exact Or.inr ⟨Or.inr (by rw [hab]; exact hbc), hc_val⟩
      · exact Or.inr ⟨ha, hc_val⟩

private lemma anchored_mem_boxEndpoints (m : ℕ) (l u : Fin 15 → ℝ) (side : Fin 15 → Bool)
    (μ : Fin 15 → ℝ) (hμ : μ ∈ chamberSet m l u side) (j : Fin 15)
    (hanch : isAnchored m l u μ j) :
    μ j ∈ boxEndpoints l u := by
  unfold boxEndpoints
  rcases hanch with hm | hl | hu
  · rw [hμ.2.2.1 j hm]
    exact Finset.mem_insert_self 2 _
  · rw [hl]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ j)))
  · rw [hu]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ j)))

private lemma activeEq_midpoint_eq {m : ℕ} {l u : Fin 15 → ℝ} {side : Fin 15 → Bool}
    {μ x y : Fin 15 → ℝ}
    (hx : x ∈ chamberSet m l u side) (hy : y ∈ chamberSet m l u side)
    (hmid : ∀ i, (x i + y i) / 2 = μ i) {a b : Fin 15}
    (hadj : activeEqAdj μ a b) :
    (x a = μ a ∧ y a = μ a) ↔ (x b = μ b ∧ y b = μ b) := by
  have hmid_a := hmid a
  have hmid_b := hmid b
  rcases hadj with heq | ⟨rfl, hhalf⟩ | ⟨rfl, hhalf⟩
  · have hxy : x a = x b ∧ y a = y b := by
      rcases le_total a b with hab | hba
      · have hxa : x b ≤ x a := hx.2.1 hab
        have hya : y b ≤ y a := hy.2.1 hab
        constructor <;> linarith
      · have hxa : x a ≤ x b := hx.2.1 hba
        have hya : y a ≤ y b := hy.2.1 hba
        constructor <;> linarith
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hxy : 2 * x b = x idx0_15 ∧ 2 * y b = y idx0_15 := by
      have hxs := hx.2.2.2 b
      have hys := hy.2.2.2 b
      cases hs : side b <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hxs hys
      · constructor <;> linarith
      · constructor <;> linarith
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hxy : 2 * x a = x idx0_15 ∧ 2 * y a = y idx0_15 := by
      have hxs := hx.2.2.2 a
      have hys := hy.2.2.2 a
      cases hs : side a <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hxs hys
      · constructor <;> linarith
      · constructor <;> linarith
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lem_list_vertex_characterization_proved
    (m : ℕ) (_hm : m ≤ 14) (l u : Fin 15 → ℝ)
    (hlu : ∀ i : Fin 15, 2 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 12)
    (_hnon : ∀ i : Fin 15, m ≤ i.val → l i = 2 ∧ u i = 2)
    (side : Fin 15 → Bool) (μ : Fin 15 → ℝ) (hμ : μ ∈ chamberSet m l u side) :
    (IsChamberVertex (chamberSet m l u side) μ ↔
      ∀ i : Fin 15, ∃ j : Fin 15,
        Relation.ReflTransGen (activeEqAdj μ) i j ∧ isAnchored m l u μ j) ∧
    (IsChamberVertex (chamberSet m l u side) μ →
      (μ idx0_15 ∈ boxEndpoints l u ∨
        ∃ d ∈ boxEndpoints l u, μ idx0_15 = 2 * d) ∧
      ∀ i : Fin 15,
        (μ i ∈ boxEndpoints l u ∨ μ i = μ idx0_15 ∨ μ i = μ idx0_15 / 2) ∧
        l i ≤ μ i ∧ μ i ≤ u i) := by
  have hμ_ge2 : ∀ i : Fin 15, 2 ≤ μ i := fun i => le_trans (hlu i).1 (hμ.1 i).1
  have hiff : IsChamberVertex (chamberSet m l u side) μ ↔
      ∀ i : Fin 15, ∃ j : Fin 15,
        Relation.ReflTransGen (activeEqAdj μ) i j ∧ isAnchored m l u μ j := by
    constructor
    · intro hv
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀_no⟩
      let K : Finset (Fin 15) := Finset.univ.filter (fun k => Relation.ReflTransGen (activeEqAdj μ) i₀ k)
      have hi₀_mem : i₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hK_unanch : ∀ k ∈ K, ¬ isAnchored m l u μ k := by
        intro k hk
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hi₀_no k hk
      have hK_strict : ∀ k ∈ K, k.val < m ∧ l k < μ k ∧ μ k < u k := by
        intro k hk
        have hna := hK_unanch k hk
        unfold isAnchored at hna
        push Not at hna
        refine ⟨by omega, lt_of_le_of_ne (hμ.1 k).1 (Ne.symm hna.2.1),
          lt_of_le_of_ne (hμ.1 k).2 hna.2.2⟩
      let boundGap (k : Fin 15) : ℝ :=
        if k ∈ K then min ((μ k - l k) / μ k) ((u k - μ k) / μ k) else 1
      let ordGap (p : Fin 15 × Fin 15) : ℝ :=
        if μ p.1 ≠ μ p.2 then |μ p.1 - μ p.2| / (2 * max (μ p.1) (μ p.2)) else 1
      let halfGap (a : Fin 15) : ℝ :=
        if 2 * μ a ≠ μ idx0_15 then
          |2 * μ a - μ idx0_15| / (2 * max (2 * μ a) (μ idx0_15))
        else 1
      have hne15 : (Finset.univ : Finset (Fin 15)).Nonempty := ⟨idx0_15, Finset.mem_univ _⟩
      have hne15p : (Finset.univ : Finset (Fin 15 × Fin 15)).Nonempty :=
        ⟨(idx0_15, idx0_15), Finset.mem_univ _⟩
      let ε₁ := Finset.univ.inf' hne15 boundGap
      let ε₂ := Finset.univ.inf' hne15p ordGap
      let ε₃ := Finset.univ.inf' hne15 halfGap
      let ε := min (1 / 2 : ℝ) (min ε₁ (min ε₂ ε₃))
      have hε₁_pos : 0 < ε₁ := by
        rw [Finset.lt_inf'_iff]
        intro k _
        simp only [boundGap]
        split_ifs with hk
        · have hs := hK_strict k hk
          have hpos : 0 < μ k := by linarith [hμ_ge2 k]
          exact lt_min (div_pos (by linarith) hpos) (div_pos (by linarith) hpos)
        · norm_num
      have hε₂_pos : 0 < ε₂ := by
        rw [Finset.lt_inf'_iff]
        intro p _
        simp only [ordGap]
        split_ifs with hne
        · have hnum : 0 < |μ p.1 - μ p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hden : 0 < 2 * max (μ p.1) (μ p.2) := by
            have := hμ_ge2 p.1
            have := le_max_left (μ p.1) (μ p.2)
            linarith
          exact div_pos hnum hden
        · norm_num
      have hε₃_pos : 0 < ε₃ := by
        rw [Finset.lt_inf'_iff]
        intro a _
        simp only [halfGap]
        split_ifs with hne
        · have hnum : 0 < |2 * μ a - μ idx0_15| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hden : 0 < 2 * max (2 * μ a) (μ idx0_15) := by
            have := hμ_ge2 a
            have := le_max_left (2 * μ a) (μ idx0_15)
            linarith
          exact div_pos hnum hden
        · norm_num
      have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos))
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_le_bg : ∀ k ∈ K, ε ≤ min ((μ k - l k) / μ k) ((u k - μ k) / μ k) := by
        intro k hk
        have h1 : ε ≤ ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : ε₁ ≤ boundGap k := Finset.inf'_le boundGap (Finset.mem_univ k)
        simpa only [boundGap, hk, ↓reduceIte] using le_trans h1 h2
      have hε_le_og : ∀ a b : Fin 15, μ a ≠ μ b →
          ε ≤ |μ a - μ b| / (2 * max (μ a) (μ b)) := by
        intro a b hne
        have h1 : ε ≤ ε₂ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have h2 : ε₂ ≤ ordGap (a, b) := Finset.inf'_le ordGap (Finset.mem_univ (a, b))
        have h3 := le_trans h1 h2
        simp only [ordGap] at h3
        rwa [ite_eq_left hne] at h3
      have hε_le_hg : ∀ a : Fin 15, 2 * μ a ≠ μ idx0_15 →
          ε ≤ |2 * μ a - μ idx0_15| / (2 * max (2 * μ a) (μ idx0_15)) := by
        intro a hne
        have h1 : ε ≤ ε₃ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have h2 : ε₃ ≤ halfGap a := Finset.inf'_le halfGap (Finset.mem_univ a)
        have h3 := le_trans h1 h2
        simp only [halfGap] at h3
        rwa [ite_eq_left hne] at h3
      have hK_closed : ∀ a b : Fin 15, activeEqAdj μ a b → (a ∈ K ↔ b ∈ K) := by
        intro a b hadj
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ha => Relation.ReflTransGen.tail ha hadj,
               fun hb => Relation.ReflTransGen.tail hb (activeEqAdj_symm μ hadj)⟩
      let perturb (s : ℝ) : Fin 15 → ℝ := fun k => if k ∈ K then (1 + s) * μ k else μ k
      have hpert_mem : ∀ s : ℝ, |s| ≤ ε → perturb s ∈ chamberSet m l u side := by
        intro s hs
        have hs_abs : -ε ≤ s ∧ s ≤ ε := abs_le.mp hs
        have h1s_pos : 0 < 1 + s := by linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k
          simp only [perturb]
          split_ifs with hk
          · have hbg := hε_le_bg k hk
            have hpos : 0 < μ k := by linarith [hμ_ge2 k]
            have hlo : ε * μ k ≤ μ k - l k := (le_div_iff₀ hpos).mp (le_trans hbg (min_le_left _ _))
            have hhi : ε * μ k ≤ u k - μ k := (le_div_iff₀ hpos).mp (le_trans hbg (min_le_right _ _))
            constructor <;> nlinarith
          · exact hμ.1 k
        · intro a b hab
          have hμba : μ b ≤ μ a := hμ.2.1 hab
          simp only [perturb]
          by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> simp only [ha, hb, ↓reduceIte]
          · exact mul_le_mul_of_nonneg_left hμba (le_of_lt h1s_pos)
          · have hne : μ a ≠ μ b := by
              intro heq
              exact hb ((hK_closed a b (Or.inl heq)).mp ha)
            have hlt : μ b < μ a := lt_of_le_of_ne hμba (Ne.symm hne)
            have hεb := hε_le_og a b hne
            have hmax : max (μ a) (μ b) = μ a := max_eq_left hμba
            have hpos : 0 < 2 * μ a := by linarith [hμ_ge2 a]
            rw [hmax, abs_of_pos (sub_pos.mpr hlt), le_div_iff₀ hpos] at hεb
            nlinarith [hμ_ge2 a]
          · have hne : μ a ≠ μ b := by
              intro heq
              exact ha ((hK_closed a b (Or.inl heq)).mpr hb)
            have hlt : μ b < μ a := lt_of_le_of_ne hμba (Ne.symm hne)
            have hεb := hε_le_og a b hne
            have hmax : max (μ a) (μ b) = μ a := max_eq_left hμba
            have hpos : 0 < 2 * μ a := by linarith [hμ_ge2 a]
            rw [hmax, abs_of_pos (sub_pos.mpr hlt), le_div_iff₀ hpos] at hεb
            nlinarith [hμ_ge2 b]
          · exact hμba
        · intro k hk
          have hnotK : k ∉ K := fun hmem => absurd (hK_strict k hmem).1 (by omega)
          simp only [perturb, hnotK, ↓reduceIte]
          exact hμ.2.2.1 k hk
        · intro a
          have hside := hμ.2.2.2 a
          simp only [perturb]
          by_cases h0 : (idx0_15 : Fin 15) ∈ K <;> by_cases ha : a ∈ K <;>
            simp only [h0, ha, ↓reduceIte]
          · cases hs' : side a <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> nlinarith
          · have hne : 2 * μ a ≠ μ idx0_15 := by
              intro heq
              exact ha ((hK_closed idx0_15 a (Or.inr (Or.inl ⟨rfl, heq⟩))).mp h0)
            have hεb := hε_le_hg a hne
            have hden_pos : 0 < 2 * max (2 * μ a) (μ idx0_15) := by
              have := hμ_ge2 a
              have := le_max_left (2 * μ a) (μ idx0_15)
              linarith
            rw [le_div_iff₀ hden_pos] at hεb
            cases hs' : side a <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hside ⊢
            · have hlt : 2 * μ a < μ idx0_15 := lt_of_le_of_ne hside hne
              rw [max_eq_right hside, abs_of_neg (sub_neg.mpr hlt)] at hεb
              nlinarith [hμ_ge2 idx0_15]
            · have hlt : μ idx0_15 < 2 * μ a := lt_of_le_of_ne hside (Ne.symm hne)
              rw [max_eq_left hside, abs_of_pos (sub_pos.mpr hlt)] at hεb
              nlinarith [hμ_ge2 idx0_15]
          · have hne : 2 * μ a ≠ μ idx0_15 := by
              intro heq
              exact h0 ((hK_closed idx0_15 a (Or.inr (Or.inl ⟨rfl, heq⟩))).mpr ha)
            have hεb := hε_le_hg a hne
            have hden_pos : 0 < 2 * max (2 * μ a) (μ idx0_15) := by
              have := hμ_ge2 a
              have := le_max_left (2 * μ a) (μ idx0_15)
              linarith
            rw [le_div_iff₀ hden_pos] at hεb
            cases hs' : side a <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hside ⊢
            · have hlt : 2 * μ a < μ idx0_15 := lt_of_le_of_ne hside hne
              rw [max_eq_right hside, abs_of_neg (sub_neg.mpr hlt)] at hεb
              nlinarith [hμ_ge2 a]
            · have hlt : μ idx0_15 < 2 * μ a := lt_of_le_of_ne hside (Ne.symm hne)
              rw [max_eq_left hside, abs_of_pos (sub_pos.mpr hlt)] at hεb
              nlinarith [hμ_ge2 a]
          · exact hside
      have hx_mem : perturb ε ∈ chamberSet m l u side := hpert_mem ε (by rw [abs_of_pos hε_pos])
      have hy_mem : perturb (-ε) ∈ chamberSet m l u side :=
        hpert_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
      have hmid : ∀ i, (perturb ε i + perturb (-ε) i) / 2 = μ i := by
        intro i
        simp only [perturb]
        split_ifs <;> ring
      have heq := (hv.2 (perturb ε) hx_mem (perturb (-ε)) hy_mem hmid).1
      have hi₀_eq := congr_fun heq i₀
      simp only [perturb, hi₀_mem, ↓reduceIte] at hi₀_eq
      nlinarith [hμ_ge2 i₀]
    · intro hall
      refine ⟨hμ, fun x hx y hy hmid => ?_⟩
      have hanch_eq : ∀ j : Fin 15, isAnchored m l u μ j → x j = μ j ∧ y j = μ j := by
        intro j hj
        have hmj := hmid j
        rcases hj with hm' | hl' | hu'
        · exact ⟨by rw [hx.2.2.1 j hm', hμ.2.2.1 j hm'], by rw [hy.2.2.1 j hm', hμ.2.2.1 j hm']⟩
        · have hx1 := (hx.1 j).1; have hy1 := (hy.1 j).1
          constructor <;> linarith
        · have hx2 := (hx.1 j).2; have hy2 := (hy.1 j).2
          constructor <;> linarith
      have hrtg_eq : ∀ a b : Fin 15, Relation.ReflTransGen (activeEqAdj μ) a b →
          ((x a = μ a ∧ y a = μ a) ↔ (x b = μ b ∧ y b = μ b)) := by
        intro a b h
        induction h with
        | refl => exact Iff.rfl
        | tail _ hbc ih => exact ih.trans (activeEq_midpoint_eq hx hy hmid hbc)
      have hall_xy : ∀ i : Fin 15, x i = μ i ∧ y i = μ i := by
        intro i
        rcases hall i with ⟨j, hij, hanch⟩
        exact (hrtg_eq i j hij).mpr (hanch_eq j hanch)
      exact ⟨funext fun i => (hall_xy i).1, funext fun i => (hall_xy i).2⟩
  refine ⟨hiff, fun hv => ?_⟩
  have hall := hiff.mp hv
  constructor
  · rcases hall idx0_15 with ⟨j, h0j, hanch⟩
    have hj_mem : μ j ∈ boxEndpoints l u := anchored_mem_boxEndpoints m l u side μ hμ j hanch
    rcases activeEq_rtg_values μ h0j with heq | ⟨_, hj0 | hjhalf⟩
    · exact Or.inl (heq.symm ▸ hj_mem)
    · exact Or.inl (hj0 ▸ hj_mem)
    · exact Or.inr ⟨μ j, hj_mem, hjhalf.symm⟩
  · intro i
    refine ⟨?_, (hμ.1 i).1, (hμ.1 i).2⟩
    rcases hall i with ⟨j, hij, hanch⟩
    have hj_mem : μ j ∈ boxEndpoints l u := anchored_mem_boxEndpoints m l u side μ hμ j hanch
    rcases activeEq_rtg_values μ hij with heq | ⟨hi0 | hihalf, _⟩
    · exact Or.inl (heq.symm ▸ hj_mem)
    · exact Or.inr (Or.inl hi0)
    · exact Or.inr (Or.inr (by linarith))

/-! ## C10: Proposition 4.2 — Normalized Polytope and Dirichlet Convexity -/

private lemma cauchy_schwarz_ratio {ι : Type*} [Fintype ι]
    (b Δh d : ι → ℝ) (hb : ∀ t, 0 ≤ b t) (hb_sum : ∑ t, b t = 1) (hd : ∀ t, 0 < d t) :
    (∑ t, b t * Δh t) ^ 2 / (∑ t, b t * d t) ≤ ∑ t, b t * (Δh t) ^ 2 / d t := by
  have hden_pos : 0 < ∑ t, b t * d t := by
    have hex : ∃ t₀ : ι, 0 < b t₀ := by
      by_contra h
      push Not at h
      have hzero : ∑ t, b t = 0 := Finset.sum_eq_zero fun t _ => le_antisymm (h t) (hb t)
      linarith
    rcases hex with ⟨t₀, ht₀⟩
    exact lt_of_lt_of_le (mul_pos ht₀ (hd t₀))
      (Finset.single_le_sum (fun t _ => mul_nonneg (hb t) (le_of_lt (hd t))) (Finset.mem_univ t₀))
  rw [div_le_iff₀ hden_pos]
  let f : ι → ℝ := fun t => Real.sqrt (b t * d t)
  let g : ι → ℝ := fun t => Real.sqrt (b t) * Δh t / Real.sqrt (d t)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
  have hfg : ∑ t, f t * g t = ∑ t, b t * Δh t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [f, g]
    have hdt : Real.sqrt (d t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd t))
    rw [Real.sqrt_mul (hb t)]
    field_simp [hdt]
    rw [Real.sq_sqrt (hb t)]
    ring
  have hf2 : ∑ t, f t ^ 2 = ∑ t, b t * d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [f]
    exact Real.sq_sqrt (mul_nonneg (hb t) (le_of_lt (hd t)))
  have hg2 : ∑ t, g t ^ 2 = ∑ t, b t * Δh t ^ 2 / d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [g]
    rw [div_pow, mul_pow, Real.sq_sqrt (hb t), Real.sq_sqrt (le_of_lt (hd t))]
  rw [hfg, hf2, hg2] at hcs
  linarith

theorem prop_normalized_convexity_proved
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (_hm : m ≤ 14) (l u : Fin 15 → ℝ)
    (hlu : ∀ i : Fin 15, 2 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 12)
    (side : Fin 15 → Bool)
    (v : ι → Fin 15 → ℝ) (hv : ∀ t, v t ∈ chamberSet m l u side)
    (a : ι → ℝ) (ha_nonneg : ∀ t, 0 ≤ a t) (ha_sum : ∑ t, a t = 1) :
    let T_v (t : ι) : ℝ := ∑ i : Fin 15, v t i
    let μ (i : Fin 15) : ℝ := ∑ t, a t * v t i
    let T : ℝ := ∑ i : Fin 15, μ i
    let b (t : ι) : ℝ := a t * T_v t / T
    0 < T ∧ (∀ t, 0 ≤ b t) ∧ (∑ t, b t = 1) ∧
    (∀ i : Fin 15, μ i / T = ∑ t, b t * (v t i / T_v t)) ∧
    (∀ (Δh d : ι → ℝ), (∀ t, 0 < d t) →
      (∑ t, b t * Δh t) ^ 2 / (∑ t, b t * d t) ≤ ∑ t, b t * (Δh t) ^ 2 / d t) ∧
    (∀ (e : Fin 15) (g : ℝ), 0 ≤ g →
      g * min (T / μ e) (2 * T / μ idx0_15) ≤
        ∑ t, b t * (g * min (T_v t / v t e) (2 * T_v t / v t idx0_15))) ∧
    (∀ (Δh d : Fin 7 → Fin 13 → ι → ℝ) (e : Fin 7 → Fin 15) (g : Fin 7 → ℝ),
      (∀ ax j t, 0 < d ax j t) → (∀ ax, 0 ≤ g ax) →
      (∀ t, ∑ ax : Fin 7,
        ((∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t) +
          g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15)) < 14) →
      ∑ ax : Fin 7,
        ((∑ j : Fin 13, (∑ t, b t * Δh ax j t) ^ 2 / (∑ t, b t * d ax j t)) +
          g ax * min (T / μ (e ax)) (2 * T / μ idx0_15)) < 14) := by
  dsimp only
  let T_v (t : ι) : ℝ := ∑ i : Fin 15, v t i
  let μ (i : Fin 15) : ℝ := ∑ t, a t * v t i
  let T : ℝ := ∑ i : Fin 15, μ i
  let b (t : ι) : ℝ := a t * T_v t / T
  have hv_ge2 : ∀ t (i : Fin 15), 2 ≤ v t i := fun t i => le_trans (hlu i).1 ((hv t).1 i).1
  have hTv_pos : ∀ t, 0 < T_v t := fun t => by
    have h1 : (30 : ℝ) ≤ T_v t := by
      calc (30 : ℝ) = ∑ _ : Fin 15, (2 : ℝ) := by norm_num
        _ ≤ ∑ i : Fin 15, v t i := Finset.sum_le_sum fun i _ => hv_ge2 t i
    linarith
  have hμ_ge2 : ∀ i : Fin 15, 2 ≤ μ i := fun i => by
    calc (2 : ℝ) = ∑ t, a t * 2 := by rw [← Finset.sum_mul, ha_sum, one_mul]
      _ ≤ ∑ t, a t * v t i := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hv_ge2 t i) (ha_nonneg t)
  have hT_eq : T = ∑ t, a t * T_v t := by
    simp only [T, μ, T_v, Finset.mul_sum]
    exact Finset.sum_comm
  have hT_pos : 0 < T := by
    have h1 : (30 : ℝ) ≤ T := by
      calc (30 : ℝ) = ∑ _ : Fin 15, (2 : ℝ) := by norm_num
        _ ≤ ∑ i : Fin 15, μ i := Finset.sum_le_sum fun i _ => hμ_ge2 i
    linarith
  have hb_nonneg : ∀ t, 0 ≤ b t := fun t =>
    div_nonneg (mul_nonneg (ha_nonneg t) (le_of_lt (hTv_pos t))) (le_of_lt hT_pos)
  have hb_sum : ∑ t, b t = 1 := by
    simp only [b]
    rw [← Finset.sum_div, ← hT_eq, div_self (ne_of_gt hT_pos)]
  have hnorm : ∀ i : Fin 15, μ i / T = ∑ t, b t * (v t i / T_v t) := by
    intro i
    simp only [b, μ]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hTv0 : T_v t ≠ 0 := ne_of_gt (hTv_pos t)
    have hT0 : T ≠ 0 := ne_of_gt hT_pos
    field_simp [hTv0, hT0]
  have hcs : ∀ (Δh d : ι → ℝ), (∀ t, 0 < d t) →
      (∑ t, b t * Δh t) ^ 2 / (∑ t, b t * d t) ≤ ∑ t, b t * (Δh t) ^ 2 / d t :=
    fun Δh d hd => cauchy_schwarz_ratio b Δh d hb_nonneg hb_sum hd
  have hinv_conv : ∀ (i : Fin 15), T / μ i ≤ ∑ t, b t * (T_v t / v t i) := by
    intro i
    have hx_pos : ∀ t, 0 < v t i / T_v t := fun t =>
      div_pos (by linarith [hv_ge2 t i]) (hTv_pos t)
    have h := hcs (fun _ => 1) (fun t => v t i / T_v t) hx_pos
    simp only [mul_one, one_pow] at h
    rw [hb_sum, one_pow, ← hnorm i] at h
    have hL : 1 / (μ i / T) = T / μ i := by
      have hμ0 : μ i ≠ 0 := by linarith [hμ_ge2 i]
      have hT0 : T ≠ 0 := ne_of_gt hT_pos
      field_simp [hμ0, hT0]
    have hR : ∑ t, b t / (v t i / T_v t) = ∑ t, b t * (T_v t / v t i) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hv0 : v t i ≠ 0 := by linarith [hv_ge2 t i]
      have hTv0 : T_v t ≠ 0 := ne_of_gt (hTv_pos t)
      field_simp [hv0, hTv0]
    simpa only [hL, hR] using h
  have hspan : ∀ (e : Fin 15) (g : ℝ), 0 ≤ g →
      g * min (T / μ e) (2 * T / μ idx0_15) ≤
        ∑ t, b t * (g * min (T_v t / v t e) (2 * T_v t / v t idx0_15)) := by
    intro e g hg
    have hμe_pos : 0 < μ e := by linarith [hμ_ge2 e]
    have hμ0_pos : 0 < μ idx0_15 := by linarith [hμ_ge2 idx0_15]
    cases hs : side e
    · have hvt : ∀ t, 2 * v t e ≤ v t idx0_15 := fun t => by
        have h := (hv t).2.2.2 e
        simpa [hs] using h
      have hμ_ineq : 2 * μ e ≤ μ idx0_15 := by
        simp only [μ, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        have := mul_le_mul_of_nonneg_left (hvt t) (ha_nonneg t)
        linarith
      have hmin_μ : min (T / μ e) (2 * T / μ idx0_15) = 2 * T / μ idx0_15 := by
        apply min_eq_right
        rw [div_le_div_iff₀ hμ0_pos hμe_pos]
        nlinarith
      have hmin_v : ∀ t, min (T_v t / v t e) (2 * T_v t / v t idx0_15) =
          2 * T_v t / v t idx0_15 := fun t => by
        apply min_eq_right
        rw [div_le_div_iff₀ (by linarith [hv_ge2 t idx0_15]) (by linarith [hv_ge2 t e])]
        nlinarith [hvt t, hTv_pos t]
      rw [hmin_μ]
      simp_rw [hmin_v]
      have h2 := hinv_conv idx0_15
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * g by linarith)
      calc g * (2 * T / μ idx0_15)
          = (2 * g) * (T / μ idx0_15) := by ring
        _ ≤ (2 * g) * ∑ t, b t * (T_v t / v t idx0_15) := hmul
        _ = ∑ t, b t * (g * (2 * T_v t / v t idx0_15)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
    · have hvt : ∀ t, v t idx0_15 ≤ 2 * v t e := fun t => by
        have h := (hv t).2.2.2 e
        simpa [hs] using h
      have hμ_ineq : μ idx0_15 ≤ 2 * μ e := by
        simp only [μ, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        have := mul_le_mul_of_nonneg_left (hvt t) (ha_nonneg t)
        linarith
      have hmin_μ : min (T / μ e) (2 * T / μ idx0_15) = T / μ e := by
        apply min_eq_left
        rw [div_le_div_iff₀ hμe_pos hμ0_pos]
        nlinarith
      have hmin_v : ∀ t, min (T_v t / v t e) (2 * T_v t / v t idx0_15) =
          T_v t / v t e := fun t => by
        apply min_eq_left
        rw [div_le_div_iff₀ (by linarith [hv_ge2 t e]) (by linarith [hv_ge2 t idx0_15])]
        nlinarith [hvt t, hTv_pos t]
      rw [hmin_μ]
      simp_rw [hmin_v]
      have h2 := hinv_conv e
      calc g * (T / μ e)
          ≤ g * ∑ t, b t * (T_v t / v t e) := mul_le_mul_of_nonneg_left h2 hg
        _ = ∑ t, b t * (g * (T_v t / v t e)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hT_pos, hb_nonneg, hb_sum, hnorm, hcs, hspan, ?_⟩
  intro Δh d e g hd hg hlt
  have hle :
      ∑ ax : Fin 7,
        ((∑ j : Fin 13, (∑ t, b t * Δh ax j t) ^ 2 / (∑ t, b t * d ax j t)) +
          g ax * min (T / μ (e ax)) (2 * T / μ idx0_15)) ≤
      ∑ t, b t * ∑ ax : Fin 7,
        ((∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t) +
          g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15)) := by
    calc ∑ ax : Fin 7,
          ((∑ j : Fin 13, (∑ t, b t * Δh ax j t) ^ 2 / (∑ t, b t * d ax j t)) +
            g ax * min (T / μ (e ax)) (2 * T / μ idx0_15))
        ≤ ∑ ax : Fin 7,
            ((∑ j : Fin 13, ∑ t, b t * (Δh ax j t) ^ 2 / d ax j t) +
              ∑ t, b t * (g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15))) := by
          refine Finset.sum_le_sum fun ax _ => add_le_add ?_ (hspan (e ax) (g ax) (hg ax))
          exact Finset.sum_le_sum fun j _ => hcs (Δh ax j) (d ax j) (hd ax j)
      _ = ∑ t, b t * ∑ ax : Fin 7,
            ((∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t) +
              g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15)) := by
          have h1 : ∀ ax : Fin 7,
              (∑ j : Fin 13, ∑ t, b t * (Δh ax j t) ^ 2 / d ax j t) =
              ∑ t, b t * ∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t := fun ax => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [h1, ← Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          symm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ax _ => by ring
  have hstrict :
      ∑ t, b t * ∑ ax : Fin 7,
        ((∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t) +
          g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15)) < 14 := by
    have hex : ∃ t₀ : ι, 0 < b t₀ := by
      by_contra h
      push Not at h
      have hzero : ∑ t, b t = 0 := Finset.sum_eq_zero fun t _ => le_antisymm (h t) (hb_nonneg t)
      linarith
    rcases hex with ⟨t₀, ht₀⟩
    calc ∑ t, b t * ∑ ax : Fin 7,
          ((∑ j : Fin 13, (Δh ax j t) ^ 2 / d ax j t) +
            g ax * min (T_v t / v t (e ax)) (2 * T_v t / v t idx0_15))
        < ∑ t, b t * 14 := by
          refine Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt t)) (hb_nonneg t))
            ⟨t₀, Finset.mem_univ t₀, mul_lt_mul_of_pos_left (hlt t₀) ht₀⟩
      _ = 14 := by rw [← Finset.sum_mul, hb_sum, one_mul]
  exact lt_of_le_of_lt hle hstrict

/-! ## C11: Section 4.3 — Block-Split Matching Separation -/

theorem block_split_matching_separation_proved
    (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12)
    (pairs : Fin 7 → ℕ × ℕ) :
    (IsClassA k pairs ∨ ¬ IsClassA k pairs) ∧
    (IsClassA k pairs →
      ∀ a₁ a₂ : Fin 7,
        ((pairs a₁).1 < k ∨ (pairs a₁).2 < k) →
        (k ≤ (pairs a₂).1 ∨ k ≤ (pairs a₂).2) →
        a₁ ≠ a₂) ∧
    (IsClassA k pairs →
      (∀ r : Fin k, ∃ a : Fin 7, a.val < k / 2 ∧ ((pairs a).1 = r.val ∨ (pairs a).2 = r.val)) →
      ∀ r : Fin k,
        ((Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val)).card +
         (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val)).card) = 1) := by
  refine ⟨em (IsClassA k pairs), ?_, ?_⟩
  · intro hA a₁ a₂ h1 h2 heq
    subst heq
    by_cases hlt : a₁.val < k / 2
    · have hlo := hA.1 a₁ hlt
      omega
    · have hhi := hA.2 a₁ (by omega)
      omega
  · intro hA hcov
    let c (r : Fin k) : ℕ :=
      (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val)).card +
      (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val)).card
    have hc_ge : ∀ r : Fin k, 1 ≤ c r := by
      intro r
      rcases hcov r with ⟨a, ha, h1 | h2⟩
      · have hmem : a ∈ Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, h1⟩
        have hpos : 0 < (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val)).card :=
          Finset.card_pos.mpr ⟨a, hmem⟩
        dsimp only [c]
        omega
      · have hmem : a ∈ Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, h2⟩
        have hpos : 0 < (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val)).card :=
          Finset.card_pos.mpr ⟨a, hmem⟩
        dsimp only [c]
        omega
    have hhi_card : (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2)).card = k / 2 := by
      have hk_le : k / 2 ≤ 7 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hbij : Finset.univ.filter (fun a : Fin 7 => a.val < k / 2) =
          Finset.univ.image (fun i : Fin (k / 2) => (⟨i.val, by omega⟩ : Fin 7)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ha
          exact ⟨⟨a.val, ha⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.isLt
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact Fin.ext (by simpa using congr_arg Fin.val hij)
    have hsum1 : ∑ r : Fin k,
        (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val)).card = k / 2 := by
      calc ∑ r : Fin k,
            (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).1 = r.val)).card
          = ∑ r : Fin k, ∑ a : Fin 7, if a.val < k / 2 ∧ (pairs a).1 = r.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.card_filter]
        _ = ∑ a : Fin 7, ∑ r : Fin k, if a.val < k / 2 ∧ (pairs a).1 = r.val then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ a : Fin 7, if a.val < k / 2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a.val < k / 2
              · simp only [ha, true_and, ↓reduceIte]
                have hlt : (pairs a).1 < k := (hA.1 a ha).1
                rw [Finset.sum_eq_single (⟨(pairs a).1, hlt⟩ : Fin k)]
                · simp
                · intro r _ hne
                  have : (pairs a).1 ≠ r.val := fun h => hne (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [ha]
        _ = (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2)).card := by
              rw [Finset.card_filter]
        _ = k / 2 := hhi_card
    have hsum2 : ∑ r : Fin k,
        (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val)).card = k / 2 := by
      calc ∑ r : Fin k,
            (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2 ∧ (pairs a).2 = r.val)).card
          = ∑ r : Fin k, ∑ a : Fin 7, if a.val < k / 2 ∧ (pairs a).2 = r.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.card_filter]
        _ = ∑ a : Fin 7, ∑ r : Fin k, if a.val < k / 2 ∧ (pairs a).2 = r.val then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ a : Fin 7, if a.val < k / 2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a.val < k / 2
              · simp only [ha, true_and, ↓reduceIte]
                have hlt : (pairs a).2 < k := (hA.1 a ha).2
                rw [Finset.sum_eq_single (⟨(pairs a).2, hlt⟩ : Fin k)]
                · simp
                · intro r _ hne
                  have : (pairs a).2 ≠ r.val := fun h => hne (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [ha]
        _ = (Finset.univ.filter (fun a : Fin 7 => a.val < k / 2)).card := by
              rw [Finset.card_filter]
        _ = k / 2 := hhi_card
    have hsum_c : ∑ r : Fin k, c r = k := by
      have hk_even : k / 2 + k / 2 = k := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      simp only [c, Finset.sum_add_distrib, hsum1, hsum2, hk_even]
    intro r
    by_contra hne
    have hge1 : 1 ≤ c r := hc_ge r
    have hgt : 1 < c r := by
      dsimp only [c] at hge1 hne ⊢
      omega
    have hsum_gt : k < ∑ r' : Fin k, c r' := by
      calc k = ∑ _ : Fin k, (1 : ℕ) := by simp
        _ < ∑ r' : Fin k, c r' := Finset.sum_lt_sum (fun r' _ => hc_ge r') ⟨r, Finset.mem_univ r, hgt⟩
    omega

end Kusner7D
end
