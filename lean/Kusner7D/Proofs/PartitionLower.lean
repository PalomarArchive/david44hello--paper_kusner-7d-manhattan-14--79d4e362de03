/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-! ## Private Basic ClippedConfig Helpers (self-contained for Track B) -/

private lemma coord_box_axis_id (yk yu yv : ℝ) :
    2 * (max 0 (min yu yv - yk) + max 0 (yk - max yu yv)) =
      |yk - yu| + |yk - yv| - |yu - yv| := by
  rcases le_total yu yv with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]
    rcases le_total yk yu with hku | huk
    · rw [max_eq_right (sub_nonneg.mpr hku), max_eq_left (by linarith),
          abs_of_nonpos (sub_nonpos.mpr hku), abs_of_nonpos (by linarith)]
      ring
    · rcases le_total yk yv with hkv | hvk
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            abs_of_nonneg (sub_nonneg.mpr huk), abs_of_nonpos (sub_nonpos.mpr hkv)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr hvk),
            abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hvk)]
        ring
  · rw [min_eq_right hvu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    rcases le_total yk yv with hkv | hvk
    · rw [max_eq_right (sub_nonneg.mpr hkv), max_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (sub_nonpos.mpr hkv)]
      ring
    · rcases le_total yk yu with hku | huk
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            abs_of_nonpos (sub_nonpos.mpr hku), abs_of_nonneg (sub_nonneg.mpr hvk)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr huk),
            abs_of_nonneg (sub_nonneg.mpr huk), abs_of_nonneg (by linarith)]
        ring

private lemma r_nonneg_aux (cfg : ClippedConfig) (k : Fin 15) : 0 ≤ cfg.r k := by
  obtain ⟨u, v, huv, _, _⟩ := cfg.hlow_two ⟨0, by omega⟩
  have hpick : ∃ i j : Fin 15, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    let a : Fin 15 := ⟨(k.val + 1) % 15, by omega⟩
    let b : Fin 15 := ⟨(k.val + 2) % 15, by omega⟩
    refine ⟨a, b, ?_, ?_, ?_⟩ <;> intro h <;> have hval := congr_arg Fin.val h <;>
      dsimp only [a, b] at hval <;> omega
  rcases hpick with ⟨i, j, hij, hik, hjk⟩
  have htri : l1Dist (cfg.y i) (cfg.y j) ≤ l1Dist (cfg.y i) (cfg.y k) + l1Dist (cfg.y k) (cfg.y j) := by
    unfold l1Dist
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have := abs_add_le (cfg.y i a - cfg.y k a) (cfg.y k a - cfg.y j a)
    simpa [sub_add_sub_cancel] using this
  have h1 := cfg.hstar i j hij
  have h2 := cfg.hstar i k hik
  have h3 := cfg.hstar k j (Ne.symm hjk)
  unfold ClippedConfig.r
  linarith

private lemma coordBoxDist_le_r (cfg : ClippedConfig) (k u v : Fin 15) (huv : u ≠ v) :
    coordBoxDist cfg.y k u v ≤ cfg.r k := by
  by_cases hku : k = u
  · subst hku
    have h0 : coordBoxDist cfg.y k k v = 0 := by
      unfold coordBoxDist
      refine Finset.sum_eq_zero fun a _ => ?_
      have h1 : min (cfg.y k a) (cfg.y v a) - cfg.y k a ≤ 0 := by
        linarith [min_le_left (cfg.y k a) (cfg.y v a)]
      have h2 : cfg.y k a - max (cfg.y k a) (cfg.y v a) ≤ 0 := by
        linarith [le_max_left (cfg.y k a) (cfg.y v a)]
      rw [max_eq_left h1, max_eq_left h2, add_zero]
    rw [h0]
    exact r_nonneg_aux cfg k
  · by_cases hkv : k = v
    · subst hkv
      have h0 : coordBoxDist cfg.y k u k = 0 := by
        unfold coordBoxDist
        refine Finset.sum_eq_zero fun a _ => ?_
        have h1 : min (cfg.y u a) (cfg.y k a) - cfg.y k a ≤ 0 := by
          linarith [min_le_right (cfg.y u a) (cfg.y k a)]
        have h2 : cfg.y k a - max (cfg.y u a) (cfg.y k a) ≤ 0 := by
          linarith [le_max_right (cfg.y u a) (cfg.y k a)]
        rw [max_eq_left h1, max_eq_left h2, add_zero]
      rw [h0]
      exact r_nonneg_aux cfg k
    · have h2 : 2 * coordBoxDist cfg.y k u v =
          l1Dist (cfg.y k) (cfg.y u) + l1Dist (cfg.y k) (cfg.y v) - l1Dist (cfg.y u) (cfg.y v) := by
        unfold coordBoxDist l1Dist
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => coord_box_axis_id (cfg.y k a) (cfg.y u a) (cfg.y v a)
      have hku' := cfg.hstar k u hku
      have hkv' := cfg.hstar k v hkv
      have huv' := cfg.hstar u v huv
      unfold ClippedConfig.r
      linarith

private lemma y_le_r_aux (cfg : ClippedConfig) (k : Fin 15) (a : Fin 7) :
    cfg.y k a ≤ cfg.r k := by
  obtain ⟨u, v, huv, hu0, hv0⟩ := cfg.hlow_two a
  have hle := coordBoxDist_le_r cfg k u v huv
  have hterm : cfg.y k a ≤ coordBoxDist cfg.y k u v := by
    unfold coordBoxDist
    have hnonneg : ∀ b : Fin 7,
        0 ≤ max 0 (min (cfg.y u b) (cfg.y v b) - cfg.y k b) +
            max 0 (cfg.y k b - max (cfg.y u b) (cfg.y v b)) := fun b =>
      add_nonneg (le_max_left _ _) (le_max_left _ _)
    have h1 := Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
    rw [hu0, hv0, min_self, max_self, sub_zero] at h1
    have hya : 0 ≤ cfg.y k a := (cfg.hy_mem k a).1
    have h2 : cfg.y k a ≤ max 0 (0 - cfg.y k a) + max 0 (cfg.y k a) := by
      rw [max_eq_right hya]
      linarith [le_max_left (0 : ℝ) (0 - cfg.y k a)]
    exact le_trans h2 h1
  exact le_trans hterm hle

private lemma L_sub_y_le_r_aux (cfg : ClippedConfig) (k : Fin 15) (a : Fin 7) :
    cfg.L a - cfg.y k a ≤ cfg.r k := by
  obtain ⟨u, v, huv, huL, hvL⟩ := cfg.hhigh_two a
  have hle := coordBoxDist_le_r cfg k u v huv
  have hterm : cfg.L a - cfg.y k a ≤ coordBoxDist cfg.y k u v := by
    unfold coordBoxDist
    have hnonneg : ∀ b : Fin 7,
        0 ≤ max 0 (min (cfg.y u b) (cfg.y v b) - cfg.y k b) +
            max 0 (cfg.y k b - max (cfg.y u b) (cfg.y v b)) := fun b =>
      add_nonneg (le_max_left _ _) (le_max_left _ _)
    have h1 := Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
    rw [huL, hvL, min_self, max_self] at h1
    have hya : 0 ≤ cfg.L a - cfg.y k a := sub_nonneg.mpr (cfg.hy_mem k a).2
    have h2 : cfg.L a - cfg.y k a ≤
        max 0 (cfg.L a - cfg.y k a) + max 0 (cfg.y k a - cfg.L a) := by
      rw [max_eq_right hya]
      linarith [le_max_left (0 : ℝ) (cfg.y k a - cfg.L a)]
    exact le_trans h2 h1
  exact le_trans hterm hle

private lemma L_le_r_end_aux (cfg : ClippedConfig) (a : Fin 7) (e : Fin 15)
    (he : cfg.y e a = 0 ∨ cfg.y e a = cfg.L a) : cfg.L a ≤ cfg.r e := by
  rcases he with h0 | hL
  · have := L_sub_y_le_r_aux cfg e a; linarith
  · have := y_le_r_aux cfg e a; linarith

private lemma L_le_two_r_aux (cfg : ClippedConfig) (a : Fin 7) (i : Fin 15) :
    cfg.L a ≤ 2 * cfg.r i := by
  linarith [y_le_r_aux cfg i a, L_sub_y_le_r_aux cfg i a]

private lemma exists_nonowner_aux (cfg : ClippedConfig) : ∃ c : Fin 15, cfg.C c = 0 := by
  by_contra h
  push_neg at h
  have hall : cfg.ownerSet = Finset.univ := by
    ext i
    simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_le_of_ne (cfg.hC_nonneg i) (Ne.symm (h i))
  have hcard : cfg.ownerSet.card = 15 := by rw [hall]; simp
  have hle := cfg.howners_le
  unfold ClippedConfig.ownerSet at hcard
  omega

private lemma r_ge_inv12_aux (cfg : ClippedConfig) (i : Fin 15) :
    (1 : ℝ) / 12 ≤ cfg.r i ∧ cfg.r i ≤ 1 / 2 := by
  have hle : cfg.r i ≤ 1 / 2 := by
    unfold ClippedConfig.r; linarith [cfg.hC_nonneg i]
  refine ⟨?_, hle⟩
  obtain ⟨c, hc⟩ := exists_nonowner_aux cfg
  by_cases hic : i = c
  · subst hic; unfold ClippedConfig.r; rw [hc]; norm_num
  · have hdist := cfg.hstar i c hic
    have hsum : l1Dist (cfg.y i) (cfg.y c) ≤ 7 * cfg.r i := by
      unfold l1Dist
      calc ∑ a : Fin 7, |cfg.y i a - cfg.y c a|
          ≤ ∑ _a : Fin 7, cfg.r i := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hi := cfg.hy_mem i a
            have hc' := cfg.hy_mem c a
            have h1 := y_le_r_aux cfg i a
            have h2 := L_sub_y_le_r_aux cfg i a
            rw [abs_le]
            constructor <;> linarith
        _ = 7 * cfg.r i := by norm_num
    unfold ClippedConfig.r at *
    rw [hc] at hdist
    linarith

private lemma mu_bounds_aux (cfg : ClippedConfig) (i : Fin 15) :
    2 ≤ cfg.mu i ∧ cfg.mu i ≤ 12 := by
  obtain ⟨hlo, hhi⟩ := r_ge_inv12_aux cfg i
  have hrpos : 0 < cfg.r i := by linarith
  unfold ClippedConfig.mu
  constructor
  · rw [le_inv_comm₀ (by norm_num) hrpos]; linarith
  · rw [inv_le_comm₀ hrpos (by norm_num)]; linarith

private lemma mu_gt_two_iff_C_pos (cfg : ClippedConfig) (i : Fin 15) :
    2 < cfg.mu i ↔ 0 < cfg.C i := by
  obtain ⟨hlo, _⟩ := r_ge_inv12_aux cfg i
  have hrpos : 0 < cfg.r i := by linarith
  unfold ClippedConfig.mu ClippedConfig.r at *
  rw [lt_inv_comm₀ (by norm_num) hrpos]
  constructor <;> intro h <;> linarith

private lemma sortedMass_antitone (cfg : ClippedConfig) : Antitone cfg.sortedMass := by
  intro i j hij
  have hmono := Tuple.monotone_sort (fun k : Fin 15 => OrderDual.toDual (cfg.mu k)) hij
  exact hmono

private lemma sortedAxisMaxEndMass_antitone (cfg : ClippedConfig) :
    Antitone cfg.sortedAxisMaxEndMass := by
  intro i j hij
  have hmono := Tuple.monotone_sort (fun a : Fin 7 => OrderDual.toDual (cfg.axisMaxEndMass a)) hij
  exact hmono

private lemma axisMaxEndMass_ge_two (cfg : ClippedConfig) (a : Fin 7) :
    2 ≤ cfg.axisMaxEndMass a := by
  obtain ⟨u, _, _, hu0, _⟩ := cfg.hlow_two a
  have hle : (if cfg.y u a = 0 ∨ cfg.y u a = cfg.L a then cfg.mu u else 0) ≤
      cfg.axisMaxEndMass a :=
    Finset.le_sup' (fun i : Fin 15 => if cfg.y i a = 0 ∨ cfg.y i a = cfg.L a then cfg.mu i else 0)
      (Finset.mem_univ u)
  simp only [hu0, true_or, ↓reduceIte] at hle
  exact le_trans (mu_bounds_aux cfg u).1 hle

private lemma axisMaxEndMass_ge_of_end (cfg : ClippedConfig) (a : Fin 7) (i : Fin 15)
    (hi : cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) :
    cfg.mu i ≤ cfg.axisMaxEndMass a := by
  unfold ClippedConfig.axisMaxEndMass
  have hle := Finset.le_sup'
    (fun k : Fin 15 => if cfg.y k a = 0 ∨ cfg.y k a = cfg.L a then cfg.mu k else 0)
    (Finset.mem_univ i)
  simpa only [hi, ↓reduceIte] using hle

private lemma L_le_inv_axisMaxEndMass (cfg : ClippedConfig) (a : Fin 7) :
    cfg.L a ≤ (cfg.axisMaxEndMass a)⁻¹ := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i : Fin 15 => if cfg.y i a = 0 ∨ cfg.y i a = cfg.L a then cfg.mu i else 0)
  have hge2 : 2 ≤ cfg.axisMaxEndMass a := axisMaxEndMass_ge_two cfg a
  have hpos : 0 < cfg.axisMaxEndMass a := by linarith
  change cfg.axisMaxEndMass a = _ at he
  have hend : cfg.y e a = 0 ∨ cfg.y e a = cfg.L a := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at he
    linarith
  have hval : cfg.axisMaxEndMass a = cfg.mu e := by
    simpa only [hend, ↓reduceIte] using he
  rw [hval]
  have hle := L_le_r_end_aux cfg a e hend
  unfold ClippedConfig.mu
  rw [inv_inv]
  exact hle

private lemma sortedMass_le_sortedAxisMaxEndMass_of_owner (cfg : ClippedConfig)
    (j : Fin 7) (hj : 2 * j.val < cfg.ownerCount) :
    cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ cfg.sortedAxisMaxEndMass j := by
  let σ := Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i))
  let τ := Tuple.sort (fun a : Fin 7 => OrderDual.toDual (cfg.axisMaxEndMass a))
  let topSet : Finset (Fin 15) := Finset.univ.image (fun t : Fin (2 * j.val + 1) => σ ⟨t.val, by omega⟩)
  have htop_card : topSet.card = 2 * j.val + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ ht
      have := σ.injective ht
      exact Fin.ext (by simpa using congr_arg Fin.val this)
  have htop_ge : ∀ i ∈ topSet, cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ cfg.mu i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
    have hle : (⟨t.val, by omega⟩ : Fin 15) ≤ ⟨2 * j.val, by omega⟩ := by
      show t.val ≤ 2 * j.val; omega
    exact sortedMass_antitone cfg hle
  have htop_owners : ∀ i ∈ topSet, 0 < cfg.C i := by
    intro i hi
    by_contra hnot
    have hCi0 : cfg.C i = 0 := le_antisymm (not_lt.mp hnot) (cfg.hC_nonneg i)
    have hmui : cfg.mu i = 2 := by unfold ClippedConfig.mu ClippedConfig.r; rw [hCi0]; norm_num
    have hsm_le : cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ 2 := by
      have := htop_ge i hi; linarith
    have hbot_nonowner : ∀ k : Fin 15, 2 * j.val ≤ k.val → cfg.mu (σ k) = 2 := by
      intro k hk
      have h1 : cfg.sortedMass k ≤ cfg.sortedMass ⟨2 * j.val, by omega⟩ :=
        sortedMass_antitone cfg (show (⟨2 * j.val, by omega⟩ : Fin 15) ≤ k from hk)
      have h2 : 2 ≤ cfg.mu (σ k) := (mu_bounds_aux cfg (σ k)).1
      change cfg.mu (σ k) ≤ _ at h1
      linarith
    have hsub : cfg.ownerSet ⊆ Finset.univ.image (fun t : Fin (2 * j.val) => σ ⟨t.val, by omega⟩) := by
      intro x hx
      simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hgt : 2 < cfg.mu x := (mu_gt_two_iff_C_pos cfg x).mpr hx
      let k := σ.symm x
      have hkx : σ k = x := σ.apply_symm_apply x
      have hklt : k.val < 2 * j.val := by
        by_contra hge
        push_neg at hge
        have := hbot_nonowner k hge
        rw [hkx] at this
        linarith
      exact Finset.mem_image.mpr ⟨⟨k.val, hklt⟩, Finset.mem_univ _, hkx⟩
    have hcard_le := Finset.card_le_card hsub
    have himg_le : (Finset.univ.image (fun t : Fin (2 * j.val) => σ ⟨t.val, by omega⟩)).card ≤ 2 * j.val := by
      calc _ ≤ (Finset.univ : Finset (Fin (2 * j.val))).card := Finset.card_image_le
        _ = 2 * j.val := by simp
    unfold ClippedConfig.ownerCount at hj
    omega
  obtain ⟨endOf, hend_y, hend_inj⟩ := cfg.howner_ends
  let hitAxes : Finset (Fin 7) := topSet.image (fun i => (endOf i).1)
  have hhit_card : j.val + 1 ≤ hitAxes.card := by
    have h1 : (topSet.image endOf).card = topSet.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy heq
      exact hend_inj x y (htop_owners x hx) (htop_owners y hy) heq
    have h2 : topSet.image endOf ⊆ hitAxes ×ˢ (Finset.univ : Finset Bool) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
    have h3 := Finset.card_le_card h2
    rw [h1, htop_card, Finset.card_product, Finset.card_univ, Fintype.card_bool] at h3
    omega
  have hhit_ge : ∀ a ∈ hitAxes, cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ cfg.axisMaxEndMass a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hyi := hend_y i (htop_owners i hi)
    have hend : cfg.y i (endOf i).1 = 0 ∨ cfg.y i (endOf i).1 = cfg.L (endOf i).1 := by
      cases hs : (endOf i).2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hyi
      · exact Or.inl hyi
      · exact Or.inr hyi
    exact le_trans (htop_ge i hi) (axisMaxEndMass_ge_of_end cfg (endOf i).1 i hend)
  by_contra hlt
  push_neg at hlt
  have hsub : hitAxes ⊆ Finset.univ.image (fun t : Fin j.val => τ ⟨t.val, by omega⟩) := by
    intro a ha
    let p := τ.symm a
    have hpa : τ p = a := τ.apply_symm_apply a
    have hplt : p.val < j.val := by
      by_contra hge
      push_neg at hge
      have h1 : cfg.sortedAxisMaxEndMass p ≤ cfg.sortedAxisMaxEndMass j :=
        sortedAxisMaxEndMass_antitone cfg hge
      change cfg.axisMaxEndMass (τ p) ≤ _ at h1
      rw [hpa] at h1
      linarith [hhit_ge a ha]
    exact Finset.mem_image.mpr ⟨⟨p.val, hplt⟩, Finset.mem_univ _, hpa⟩
  have hle := Finset.card_le_card hsub
  have himg_le : (Finset.univ.image (fun t : Fin j.val => τ ⟨t.val, by omega⟩)).card ≤ j.val := by
    calc _ ≤ (Finset.univ : Finset (Fin j.val)).card := Finset.card_image_le
      _ = j.val := by simp
  omega

/-! ## C12: Lemma B.1 — Exact Finite Discrete-Bin Boundary Coverage -/

private lemma orderedBinStrings_finite {n : ℕ} (L U : Fin n → ℤ) :
    (orderedBinStrings L U).Finite := by
  have hsub : orderedBinStrings L U ⊆
      Set.pi Set.univ (fun i : Fin n => Set.Ico (L i) (U i)) := by
    intro b hb i _
    exact hb.2 i
  exact (Set.Finite.pi fun i => Set.finite_Ico (L i) (U i)).subset hsub

private def binMidpoint {n : ℕ} (b : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (b i : ℝ) + ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1)

private lemma binMidpoint_mem_open {n : ℕ} {l u : Fin n → ℤ} {b : Fin n → ℤ}
    (hb : b ∈ orderedBinStrings l u) :
    binMidpoint b ∈ orderedIntBoxOpen l u := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hbij : b j ≤ b i := hb.1 (le_of_lt hij)
    have hbij_r : (b j : ℝ) ≤ (b i : ℝ) := Int.cast_le.mpr hbij
    have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold binMidpoint
    have hfrac : ((n : ℝ) - (j.val : ℝ)) / ((n : ℝ) + 1) <
        ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff_of_pos_right hden]
      linarith
    linarith
  · intro i
    have hbi := hb.2 i
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt_n : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
    have hfrac_pos : 0 < ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1) :=
      div_pos (by linarith) hden
    have hfrac_lt1 : ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one hden]
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith
    have hli : (l i : ℝ) ≤ (b i : ℝ) := Int.cast_le.mpr hbi.1
    have hui : (b i : ℝ) + 1 ≤ (u i : ℝ) := by
      have : b i + 1 ≤ u i := by omega
      exact_mod_cast this
    unfold binMidpoint
    constructor <;> linarith

theorem lem_boundary_coverage_proved
    {n K : ℕ} (L U : Fin n → ℤ)
    (_hL : Antitone L) (hU : Antitone U) (hLU : ∀ i, L i < U i)
    (l u : Fin K → Fin n → ℤ)
    (_hl : ∀ k, Antitone (l k)) (_hu : ∀ k, Antitone (u k))
    (_hlu : ∀ k i, l k i < u k i)
    (hsub : ∀ k, orderedIntBox (l k) (u k) ⊆ orderedIntBox L U)
    (hdisj : ∀ a b : Fin K, a ≠ b →
      Disjoint (orderedIntBoxOpen (l a) (u a)) (orderedIntBoxOpen (l b) (u b)))
    (hcount : (∑ k : Fin K, (orderedBinStrings (l k) (u k)).ncard) =
      (orderedBinStrings L U).ncard) :
    (⋃ k : Fin K, orderedIntBox (l k) (u k)) = orderedIntBox L U := by
  have hbin_sub : ∀ k : Fin K, orderedBinStrings (l k) (u k) ⊆ orderedBinStrings L U := by
    intro k b hb
    have hopen := binMidpoint_mem_open hb
    have hbox : binMidpoint b ∈ orderedIntBox (l k) (u k) :=
      ⟨hopen.1.antitone, fun i => ⟨le_of_lt (hopen.2 i).1, le_of_lt (hopen.2 i).2⟩⟩
    have hLU_mem := hsub k hbox
    refine ⟨hb.1, fun i => ?_⟩
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt_n : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.isLt
    have hfrac_pos : 0 < ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1) :=
      div_pos (by linarith) hden
    have hfrac_lt1 : ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one hden]
      have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith
    have hmem := hLU_mem.2 i
    unfold binMidpoint at hmem
    have h1 : (L i : ℝ) < (b i : ℝ) + 1 := by linarith
    have h2 : (b i : ℝ) < (U i : ℝ) := by linarith
    have h1' : L i < b i + 1 := by exact_mod_cast h1
    have h2' : b i < U i := by exact_mod_cast h2
    exact ⟨by omega, h2'⟩
  have hbin_disj : ∀ a b : Fin K, a ≠ b →
      Disjoint (orderedBinStrings (l a) (u a)) (orderedBinStrings (l b) (u b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro s hsa hsb
    exact Set.disjoint_left.mp (hdisj a b hab) (binMidpoint_mem_open hsa) (binMidpoint_mem_open hsb)
  have hfin_LU : (orderedBinStrings L U).Finite := orderedBinStrings_finite L U
  have hfin_k : ∀ k : Fin K, (orderedBinStrings (l k) (u k)).Finite := fun k =>
    orderedBinStrings_finite (l k) (u k)
  let F_LU : Finset (Fin n → ℤ) := hfin_LU.toFinset
  let F_k (k : Fin K) : Finset (Fin n → ℤ) := (hfin_k k).toFinset
  have hFk_sub : ∀ k : Fin K, F_k k ⊆ F_LU := by
    intro k b hb
    exact (Set.Finite.mem_toFinset _).mpr (hbin_sub k ((Set.Finite.mem_toFinset _).mp hb))
  have hFk_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) F_k := by
    intro a _ b _ hab
    change Disjoint (F_k a) (F_k b)
    rw [Finset.disjoint_left]
    intro s hsa hsb
    exact Set.disjoint_left.mp (hbin_disj a b hab)
      ((Set.Finite.mem_toFinset _).mp hsa) ((Set.Finite.mem_toFinset _).mp hsb)
  have hbiUnion_eq : Finset.univ.biUnion F_k = F_LU := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨k, _, hsk⟩
      exact hFk_sub k hsk
    · rw [Finset.card_biUnion hFk_disj]
      have hcard_LU : (orderedBinStrings L U).ncard = F_LU.card :=
        Set.ncard_eq_toFinset_card (orderedBinStrings L U) hfin_LU
      have hcard_k : ∀ k, (F_k k).card = (orderedBinStrings (l k) (u k)).ncard := fun k =>
        (Set.ncard_eq_toFinset_card (orderedBinStrings (l k) (u k)) (hfin_k k)).symm
      simp_rw [hcard_k, hcount, hcard_LU]
      exact le_refl _
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset hsub
  · intro x hx
    let b : Fin n → ℤ := fun i => min ⌊x i⌋ (U i - 1)
    have hb_mem : b ∈ orderedBinStrings L U := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have h1 : ⌊x j⌋ ≤ ⌊x i⌋ := Int.floor_mono (hx.1 hij)
        have h2 : U j - 1 ≤ U i - 1 := by have := hU hij; omega
        exact min_le_min h1 h2
      · intro i
        have hL_le : L i ≤ ⌊x i⌋ := Int.le_floor.mpr (hx.2 i).1
        have hLUi := hLU i
        constructor
        · exact le_min hL_le (by omega)
        · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hb_F : b ∈ F_LU := (Set.Finite.mem_toFinset _).mpr hb_mem
    rw [← hbiUnion_eq] at hb_F
    rcases Finset.mem_biUnion.mp hb_F with ⟨k, _, hbk⟩
    have hbk' : b ∈ orderedBinStrings (l k) (u k) := (Set.Finite.mem_toFinset _).mp hbk
    refine Set.mem_iUnion.mpr ⟨k, hx.1, fun i => ?_⟩
    have hbi := hbk'.2 i
    have hb_le_x : (b i : ℝ) ≤ x i := by
      have h1 : (b i : ℝ) ≤ (⌊x i⌋ : ℝ) := Int.cast_le.mpr (min_le_left _ _)
      exact le_trans h1 (Int.floor_le (x i))
    have hx_le_b1 : x i ≤ (b i : ℝ) + 1 := by
      by_cases hle : ⌊x i⌋ ≤ U i - 1
      · have hbi_eq : b i = ⌊x i⌋ := min_eq_left hle
        rw [hbi_eq]
        exact le_of_lt (Int.lt_floor_add_one (x i))
      · have hbi_eq : b i = U i - 1 := min_eq_right (le_of_not_ge hle)
        rw [hbi_eq]
        have : ((U i - 1 : ℤ) : ℝ) + 1 = (U i : ℝ) := by push_cast; ring
        rw [this]
        exact (hx.2 i).2
    have hli : (l k i : ℝ) ≤ (b i : ℝ) := Int.cast_le.mpr hbi.1
    have hui : (b i : ℝ) + 1 ≤ (u k i : ℝ) := by
      have : b i + 1 ≤ u k i := by omega
      exact_mod_cast this
    exact ⟨le_trans hli hb_le_x, le_trans hx_le_b1 hui⟩

/-! ## C13: Lemma B.2 — Exact Zero-Vertex Width Exclusion at Scale 64 -/

theorem lem_zero_vertex_width_exclusion_proved
    (cfg : ClippedConfig) (ℓ u : Fin 15 → ℕ)
    (hℓ_pos : ∀ i, 0 < ℓ i)
    (hbounds : ∀ i : Fin 15,
      (ℓ i : ℝ) / 64 ≤ cfg.sortedMass i ∧ cfg.sortedMass i ≤ (u i : ℝ) / 64) :
    (13 ≤ cfg.ownerCount →
      cfg.totalWidth ≤
        ∑ j : Fin 7,
          min ((128 : ℝ) / (ℓ idx0_15 : ℝ))
              ((64 : ℝ) / (ℓ (evenRank7 j) : ℝ))) ∧
    (cfg.ownerCount = 13 → 1 ≤ cfg.totalWidth) ∧
    (cfg.ownerCount = 14 → 0 < u idx13_15 →
      (1 : ℝ) / 2 + 64 / (u idx13_15 : ℝ) ≤ cfg.totalWidth) := by
  have hdist_le_W0 : ∀ i j : Fin 15, l1Dist (cfg.y i) (cfg.y j) ≤ cfg.totalWidth := by
    intro i j
    unfold l1Dist ClippedConfig.totalWidth
    refine Finset.sum_le_sum fun a _ => ?_
    have hi := cfg.hy_mem i a
    have hj := cfg.hy_mem j a
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h13
    let σ := Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i))
    let τ := Tuple.sort (fun a : Fin 7 => OrderDual.toDual (cfg.axisMaxEndMass a))
    have hW0_eq : cfg.totalWidth = ∑ j : Fin 7, cfg.L (τ j) := by
      unfold ClippedConfig.totalWidth
      exact (Equiv.sum_comp τ (fun a => cfg.L a)).symm
    rw [hW0_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : cfg.L (τ j) ≤ (128 : ℝ) / (ℓ ⟨0, by omega⟩ : ℝ) := by
      have hL2 := L_le_two_r_aux cfg (τ j) (σ ⟨0, by omega⟩)
      have hℓ0_pos : (0 : ℝ) < (ℓ ⟨0, by omega⟩ : ℝ) := Nat.cast_pos.mpr (hℓ_pos ⟨0, by omega⟩)
      have hsm0 : (ℓ ⟨0, by omega⟩ : ℝ) / 64 ≤ cfg.mu (σ ⟨0, by omega⟩) := (hbounds ⟨0, by omega⟩).1
      have hr0_pos : 0 < cfg.r (σ ⟨0, by omega⟩) := by linarith [(r_ge_inv12_aux cfg (σ ⟨0, by omega⟩)).1]
      have hmu0_pos : 0 < cfg.mu (σ ⟨0, by omega⟩) := by unfold ClippedConfig.mu; positivity
      have hr_le : cfg.r (σ ⟨0, by omega⟩) ≤ 64 / (ℓ ⟨0, by omega⟩ : ℝ) := by
        unfold ClippedConfig.mu at hsm0
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64)] at hsm0
        rw [le_div_iff₀ hℓ0_pos]
        have hmul := mul_le_mul_of_nonneg_right hsm0 (le_of_lt hr0_pos)
        rw [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hr0_pos), one_mul] at hmul
        linarith
      have h2x : 2 * (64 / (ℓ ⟨0, by omega⟩ : ℝ)) = 128 / (ℓ ⟨0, by omega⟩ : ℝ) := by ring
      linarith
    have h2 : cfg.L (τ j) ≤ (64 : ℝ) / (ℓ ⟨2 * j.val, by omega⟩ : ℝ) := by
      have hLa := L_le_inv_axisMaxEndMass cfg (τ j)
      have hge := sortedMass_le_sortedAxisMaxEndMass_of_owner cfg j (by omega)
      have hbd := (hbounds ⟨2 * j.val, by omega⟩).1
      have hℓj_pos : (0 : ℝ) < (ℓ ⟨2 * j.val, by omega⟩ : ℝ) :=
        Nat.cast_pos.mpr (hℓ_pos ⟨2 * j.val, by omega⟩)
      have hlo : (ℓ ⟨2 * j.val, by omega⟩ : ℝ) / 64 ≤ cfg.axisMaxEndMass (τ j) :=
        le_trans hbd hge
      have hinv : (cfg.axisMaxEndMass (τ j))⁻¹ ≤ 64 / (ℓ ⟨2 * j.val, by omega⟩ : ℝ) := by
        have : (64 : ℝ) / (ℓ ⟨2 * j.val, by omega⟩ : ℝ) = ((ℓ ⟨2 * j.val, by omega⟩ : ℝ) / 64)⁻¹ := by
          field_simp
        rw [this]
        exact inv_anti₀ (div_pos hℓj_pos (by norm_num)) hlo
      exact le_trans hLa hinv
    exact le_min h1 h2
  · intro h13
    have hnon_card : (Finset.univ \ cfg.ownerSet).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      unfold ClippedConfig.ownerCount at h13
      omega
    have h1lt : 1 < (Finset.univ \ cfg.ownerSet).card := by omega
    rcases Finset.one_lt_card.mp h1lt with ⟨c₁, hc₁, c₂, hc₂, hne⟩
    have hc1_0 : cfg.C c₁ = 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ClippedConfig.ownerSet,
        Finset.mem_filter, not_lt] at hc₁
      exact le_antisymm hc₁ (cfg.hC_nonneg c₁)
    have hc2_0 : cfg.C c₂ = 0 := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ClippedConfig.ownerSet,
        Finset.mem_filter, not_lt] at hc₂
      exact le_antisymm hc₂ (cfg.hC_nonneg c₂)
    have hst := cfg.hstar c₁ c₂ hne
    rw [hc1_0, hc2_0] at hst
    linarith [hdist_le_W0 c₁ c₂]
  · intro h14 hu13_pos
    let σ := Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i))
    obtain ⟨c, hc⟩ := exists_nonowner_aux cfg
    have hc_mu : cfg.mu c = 2 := by unfold ClippedConfig.mu ClippedConfig.r; rw [hc]; norm_num
    let i := σ ⟨13, by omega⟩
    have hi_ne_c : i ≠ c := by
      intro heq
      have hmu_i : cfg.mu i = 2 := heq ▸ hc_mu
      have hsub : cfg.ownerSet ⊆ Finset.univ.image (fun t : Fin 13 => σ ⟨t.val, by omega⟩) := by
        intro x hx
        simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hgt : 2 < cfg.mu x := (mu_gt_two_iff_C_pos cfg x).mpr hx
        let k := σ.symm x
        have hkx : σ k = x := σ.apply_symm_apply x
        have hklt : k.val < 13 := by
          by_contra hge
          push_neg at hge
          have hle : cfg.sortedMass k ≤ cfg.sortedMass ⟨13, by omega⟩ :=
            sortedMass_antitone cfg (show (⟨13, by omega⟩ : Fin 15) ≤ k from hge)
          change cfg.mu (σ k) ≤ cfg.mu i at hle
          rw [hkx, hmu_i] at hle
          linarith
        exact Finset.mem_image.mpr ⟨⟨k.val, hklt⟩, Finset.mem_univ _, hkx⟩
      have hcard := Finset.card_le_card hsub
      have himg : (Finset.univ.image (fun t : Fin 13 => σ ⟨t.val, by omega⟩)).card ≤ 13 := by
        calc _ ≤ (Finset.univ : Finset (Fin 13)).card := Finset.card_image_le
          _ = 13 := by simp
      unfold ClippedConfig.ownerCount at h14
      omega
    have hst := cfg.hstar c i (Ne.symm hi_ne_c)
    have hmu_le : cfg.mu i ≤ (u idx13_15 : ℝ) / 64 := (hbounds idx13_15).2
    have hr_pos : 0 < cfg.r i := by linarith [(r_ge_inv12_aux cfg i).1]
    have hu_rpos : (0 : ℝ) < (u idx13_15 : ℝ) := Nat.cast_pos.mpr hu13_pos
    have hri_ge : 64 / (u idx13_15 : ℝ) ≤ cfg.r i := by
      unfold ClippedConfig.mu at hmu_le
      rw [div_le_iff₀ hu_rpos]
      have hmul := mul_le_mul_of_nonneg_right hmu_le (le_of_lt hr_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hr_pos)] at hmul
      linarith
    unfold ClippedConfig.r at hri_ge
    rw [hc] at hst
    linarith [hdist_le_W0 c i]

/-! ## C14: Theorem 5.1 / Appendix B.1 — Two-Exhibit Analytical Reduction (`m ≤ 10`) -/

private lemma endSet_card_ge_four (cfg : ClippedConfig) (a : Fin 7) (hpos : 0 < cfg.L a) :
    4 ≤ (Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a)).card := by
  obtain ⟨u₁, u₂, hu12, hu1, hu2⟩ := cfg.hlow_two a
  obtain ⟨v₁, v₂, hv12, hv1, hv2⟩ := cfg.hhigh_two a
  have hdisj : Disjoint ({u₁, u₂} : Finset (Fin 15)) {v₁, v₂} := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    have hx0 : cfg.y x a = 0 := by rcases hxu with rfl | rfl <;> assumption
    have hxL : cfg.y x a = cfg.L a := by rcases hxv with rfl | rfl <;> assumption
    linarith
  have hsub : ({u₁, u₂} : Finset (Fin 15)) ∪ {v₁, v₂} ⊆
      Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · exact Or.inl hu1
    · exact Or.inl hu2
    · exact Or.inr hv1
    · exact Or.inr hv2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu12, Finset.card_pair hv12] at hcard
  exact hcard

private lemma wide_axis_endSet_subset_bot7 (cfg : ClippedConfig) (a : Fin 7)
    (hwide : 1 / cfg.sortedMass ⟨7, by omega⟩ < cfg.L a) :
    let σ := Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i))
    Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) ⊆
      Finset.univ.image (fun t : Fin 7 => σ ⟨t.val + 8, by omega⟩) := by
  intro σ i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  let k := σ.symm i
  have hki : σ k = i := σ.apply_symm_apply i
  have hkge : 8 ≤ k.val := by
    by_contra hlt
    push_neg at hlt
    have hle : cfg.sortedMass ⟨7, by omega⟩ ≤ cfg.sortedMass k :=
      sortedMass_antitone cfg (show k ≤ ⟨7, by omega⟩ by show k.val ≤ 7; omega)
    change _ ≤ cfg.mu (σ k) at hle
    rw [hki] at hle
    have hLa := L_le_r_end_aux cfg a i hi
    have hsm7_pos : 0 < cfg.sortedMass ⟨7, by omega⟩ := by
      have := (mu_bounds_aux cfg (σ ⟨7, by omega⟩)).1
      change 2 ≤ cfg.sortedMass ⟨7, by omega⟩ at this
      linarith
    have hri_le : cfg.r i ≤ 1 / cfg.sortedMass ⟨7, by omega⟩ := by
      unfold ClippedConfig.mu at hle
      have hri_pos : 0 < cfg.r i := by linarith [(r_ge_inv12_aux cfg i).1]
      rw [le_div_iff₀ hsm7_pos]
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hri_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hri_pos)] at hmul
      linarith
    linarith
  exact Finset.mem_image.mpr ⟨⟨k.val - 8, by omega⟩, Finset.mem_univ _, by
    convert hki using 2; ext; dsimp; omega⟩

private lemma pair_intersect_of_sub_bot7 {U : Finset (Fin 15)} (hU : U.card ≤ 7)
    {A B : Finset (Fin 15)} (hAU : A ⊆ U) (hBU : B ⊆ U) (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) :
    ∃ i : Fin 15, i ∈ A ∧ i ∈ B := by
  by_contra h
  push_neg at h
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr h
  have hsub : A ∪ B ⊆ U := Finset.union_subset hAU hBU
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  omega

theorem thm_lower_two_exhibit_reduction_proved (cfg : ClippedConfig) (hm : cfg.ownerCount ≤ 10) :
    (∀ j : Fin 5,
      cfg.sortedMass (evenRank5 j) ≤ cfg.sortedAxisMaxEndMass (castFin5to7 j)) ∧
    (Exhibit16Hyp cfg ∨ Exhibit17Hyp cfg) ∧
    (∀ H : ℝ, 0 ≤ H →
      (∀ a b : Fin 7, a ≠ b →
        (∃ i : Fin 15, (cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) ∧
                       (cfg.y i b = 0 ∨ cfg.y i b = cfg.L b)) →
        cfg.L a + cfg.L b ≤ H) →
      (∀ a₁ a₂ a₃ : Fin 7, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
        cfg.L a₁ + cfg.L a₂ + cfg.L a₃ ≤
          max (2 / cfg.sortedMass idx0_15 + 2 / cfg.sortedMass idx7_15)
            (max (H + 1 / cfg.sortedMass idx7_15) (3 * H / 2))) ∧
      (Exhibit17Hyp cfg →
        ∃ (e₁ e₂ : Fin 7), e₁ ≠ e₂ ∧
          (∀ i : Fin 15, (cfg.y i e₁ = 0 ∨ cfg.y i e₁ = cfg.L e₁) → cfg.C i = 0) ∧
          (∀ i : Fin 15, (cfg.y i e₂ = 0 ∨ cfg.y i e₂ = cfg.L e₂) → cfg.C i = 0) ∧
          ∀ S : Finset (Fin 7), e₁ ∉ S → e₂ ∉ S →
            cfg.L e₁ + cfg.L e₂ + (∑ a ∈ S, cfg.L a) ≤
              H + (S.card : ℝ) * max (1 / cfg.sortedMass idx7_15) (H / 2))) := by
  let σ := Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i))
  let τ := Tuple.sort (fun a : Fin 7 => OrderDual.toDual (cfg.axisMaxEndMass a))
  have hodd : ∀ j : Fin 5,
      cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ cfg.sortedAxisMaxEndMass ⟨j.val, by omega⟩ := by
    intro j
    by_cases hlt : 2 * j.val < cfg.ownerCount
    · exact sortedMass_le_sortedAxisMaxEndMass_of_owner cfg ⟨j.val, by omega⟩ hlt
    · have hge : cfg.ownerCount ≤ 2 * j.val := not_lt.mp hlt
      have hsm2 : cfg.sortedMass ⟨2 * j.val, by omega⟩ = 2 := by
        have hge2 : 2 ≤ cfg.sortedMass ⟨2 * j.val, by omega⟩ := (mu_bounds_aux cfg (σ ⟨2 * j.val, by omega⟩)).1
        by_contra hne
        have hgt2 : 2 < cfg.sortedMass ⟨2 * j.val, by omega⟩ := lt_of_le_of_ne hge2 (Ne.symm hne)
        have hsub : Finset.univ.image (fun t : Fin (2 * j.val + 1) => σ ⟨t.val, by omega⟩) ⊆ cfg.ownerSet := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : cfg.sortedMass ⟨2 * j.val, by omega⟩ ≤ cfg.sortedMass ⟨t.val, by omega⟩ :=
            sortedMass_antitone cfg (show (⟨t.val, by omega⟩ : Fin 15) ≤ ⟨2 * j.val, by omega⟩ by
              show t.val ≤ 2 * j.val; omega)
          exact (mu_gt_two_iff_C_pos cfg _).mp (lt_of_lt_of_le hgt2 h1)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective] at hcard
        · simp only [Finset.card_univ, Fintype.card_fin] at hcard
          unfold ClippedConfig.ownerCount at hge
          omega
        · intro t₁ t₂ ht
          exact Fin.ext (by simpa using congr_arg Fin.val (σ.injective ht))
      rw [hsm2]
      exact axisMaxEndMass_ge_two cfg (τ ⟨j.val, by omega⟩)
  have hdich : Exhibit16Hyp cfg ∨ Exhibit17Hyp cfg := by
    rcases le_or_gt (cfg.sortedMass ⟨9, by omega⟩) (cfg.sortedAxisMaxEndMass ⟨5, by omega⟩) with hle | hgt
    · exact Or.inl ⟨hm, hle, hodd⟩
    · have hb5_ge2 : 2 ≤ cfg.sortedAxisMaxEndMass ⟨5, by omega⟩ :=
        axisMaxEndMass_ge_two cfg (τ ⟨5, by omega⟩)
      have hm9_gt2 : 2 < cfg.sortedMass ⟨9, by omega⟩ := lt_of_le_of_lt hb5_ge2 hgt
      have hsub : Finset.univ.image (fun t : Fin 10 => σ ⟨t.val, by omega⟩) ⊆ cfg.ownerSet := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : cfg.sortedMass ⟨9, by omega⟩ ≤ cfg.sortedMass ⟨t.val, by omega⟩ :=
          sortedMass_antitone cfg (show (⟨t.val, by omega⟩ : Fin 15) ≤ ⟨9, by omega⟩ by
            show t.val ≤ 9; omega)
        exact (mu_gt_two_iff_C_pos cfg _).mp (lt_of_lt_of_le hm9_gt2 h1)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hcard
      · simp only [Finset.card_univ, Fintype.card_fin] at hcard
        have heq10 : cfg.ownerCount = 10 := by unfold ClippedConfig.ownerCount at *; omega
        exact Or.inr ⟨heq10, hgt, hodd⟩
      · intro t₁ t₂ ht
        exact Fin.ext (by simpa using congr_arg Fin.val (σ.injective ht))
  refine ⟨hodd, hdich, ?_⟩
  intro H hH hpair
  let bot7 : Finset (Fin 15) := Finset.univ.image (fun t : Fin 7 => σ ⟨t.val + 8, by omega⟩)
  have hbot7_card : bot7.card ≤ 7 := by
    calc bot7.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
      _ = 7 := by simp
  have hL_le_U : ∀ a : Fin 7, cfg.L a ≤ 2 / cfg.sortedMass idx0_15 := by
    intro a
    have hL2 := L_le_two_r_aux cfg a (σ idx0_15)
    have hr0_pos : 0 < cfg.r (σ idx0_15) := by linarith [(r_ge_inv12_aux cfg (σ idx0_15)).1]
    have hsm0 : cfg.sortedMass idx0_15 = (cfg.r (σ idx0_15))⁻¹ := rfl
    rw [hsm0, div_inv_eq_mul]
    linarith
  have hm7_pos : 0 < cfg.sortedMass idx7_15 := by
    have := (mu_bounds_aux cfg (σ idx7_15)).1
    change 2 ≤ cfg.sortedMass idx7_15 at this
    linarith
  have hwide_pair : ∀ a b : Fin 7, a ≠ b →
      1 / cfg.sortedMass idx7_15 < cfg.L a →
      1 / cfg.sortedMass idx7_15 < cfg.L b →
      cfg.L a + cfg.L b ≤ H := by
    intro a b hab ha hb
    have ha_pos : 0 < cfg.L a := lt_trans (div_pos one_pos hm7_pos) ha
    have hb_pos : 0 < cfg.L b := lt_trans (div_pos one_pos hm7_pos) hb
    obtain ⟨i, hiA, hiB⟩ := pair_intersect_of_sub_bot7 hbot7_card
      (wide_axis_endSet_subset_bot7 cfg a ha) (wide_axis_endSet_subset_bot7 cfg b hb)
      (endSet_card_ge_four cfg a ha_pos) (endSet_card_ge_four cfg b hb_pos)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    exact hpair a b hab ⟨i, hiA, hiB⟩
  constructor
  · intro a₁ a₂ a₃ h12 h13 h23
    let t := 1 / cfg.sortedMass idx7_15
    have ht2 : 2 * t = 2 / cfg.sortedMass idx7_15 := by simp only [t]; ring
    have hU1 := hL_le_U a₁; have hU2 := hL_le_U a₂; have hU3 := hL_le_U a₃
    by_cases w1 : t < cfg.L a₁ <;> by_cases w2 : t < cfg.L a₂ <;> by_cases w3 : t < cfg.L a₃
    · have p12 := hwide_pair a₁ a₂ h12 w1 w2
      have p13 := hwide_pair a₁ a₃ h13 w1 w3
      have p23 := hwide_pair a₂ a₃ h23 w2 w3
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have p12 := hwide_pair a₁ a₂ h12 w1 w2
      have h3 : cfg.L a₃ ≤ t := not_lt.mp w3
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have p13 := hwide_pair a₁ a₃ h13 w1 w3
      have h2 : cfg.L a₂ ≤ t := not_lt.mp w2
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h2 : cfg.L a₂ ≤ t := not_lt.mp w2
      have h3 : cfg.L a₃ ≤ t := not_lt.mp w3
      exact le_trans (by linarith) (le_max_left _ _)
    · have p23 := hwide_pair a₂ a₃ h23 w2 w3
      have h1 : cfg.L a₁ ≤ t := not_lt.mp w1
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h1 : cfg.L a₁ ≤ t := not_lt.mp w1
      have h3 : cfg.L a₃ ≤ t := not_lt.mp w3
      exact le_trans (by linarith) (le_max_left _ _)
    · have h1 : cfg.L a₁ ≤ t := not_lt.mp w1
      have h2 : cfg.L a₂ ≤ t := not_lt.mp w2
      exact le_trans (by linarith) (le_max_left _ _)
    · have h2 : cfg.L a₂ ≤ t := not_lt.mp w2
      have h3 : cfg.L a₃ ≤ t := not_lt.mp w3
      exact le_trans (by linarith) (le_max_left _ _)
  · intro h17
    let e₁ := τ idx5_7
    let e₂ := τ ⟨6, by omega⟩
    have he12 : e₁ ≠ e₂ := fun h => by
      have hval := congr_arg Fin.val (τ.injective h)
      dsimp [idx5_7] at hval
      omega
    have howner_ge_m9 : ∀ i : Fin 15, 0 < cfg.C i → cfg.sortedMass idx9_15 ≤ cfg.mu i := by
      intro i hi
      let k := σ.symm i
      have hki : σ k = i := σ.apply_symm_apply i
      by_contra hlt
      push Not at hlt
      have hk_gt9 : 10 ≤ k.val := by
        by_contra hle
        push Not at hle
        have h1 : cfg.sortedMass idx9_15 ≤ cfg.sortedMass k :=
          sortedMass_antitone cfg (show k ≤ idx9_15 by show k.val ≤ 9; omega)
        change _ ≤ cfg.mu (σ k) at h1
        rw [hki] at h1
        linarith
      have hsub : insert i (Finset.univ.image (fun t : Fin 10 => σ ⟨t.val, by omega⟩)) ⊆ cfg.ownerSet := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · rcases Finset.mem_image.mp hx' with ⟨t, _, rfl⟩
          have hb5_ge2 : 2 ≤ cfg.sortedAxisMaxEndMass idx5_7 :=
            axisMaxEndMass_ge_two cfg e₁
          have h1 : cfg.sortedMass idx9_15 ≤ cfg.sortedMass ⟨t.val, by omega⟩ :=
            sortedMass_antitone cfg (show (⟨t.val, by omega⟩ : Fin 15) ≤ idx9_15 by
              show t.val ≤ 9; omega)
          have hgt2 : 2 < cfg.mu (σ ⟨t.val, by omega⟩) := lt_of_le_of_lt hb5_ge2 (lt_of_lt_of_le h17.2.1 h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mu_gt_two_iff_C_pos cfg _).mp hgt2⟩
      have hi_not : i ∉ Finset.univ.image (fun t : Fin 10 => σ ⟨t.val, by omega⟩) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        have := congr_arg Fin.val (σ.injective (ht.trans hki.symm))
        dsimp at this
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hi_not, Finset.card_image_of_injective] at hcard
      · simp only [Finset.card_univ, Fintype.card_fin] at hcard
        have := h17.1
        unfold ClippedConfig.ownerCount at this
        omega
      · intro t₁ t₂ ht; exact Fin.ext (by simpa using congr_arg Fin.val (σ.injective ht))
    have he_nonowner : ∀ a : Fin 7, cfg.axisMaxEndMass a < cfg.sortedMass idx9_15 →
        ∀ i : Fin 15, (cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) → cfg.C i = 0 := by
      intro a ha i hi
      by_contra hne
      have hpos : 0 < cfg.C i := lt_of_le_of_ne (cfg.hC_nonneg i) (Ne.symm hne)
      have h1 := howner_ge_m9 i hpos
      have h2 := axisMaxEndMass_ge_of_end cfg a i hi
      linarith
    have he1_lt : cfg.axisMaxEndMass e₁ < cfg.sortedMass idx9_15 := h17.2.1
    have he2_lt : cfg.axisMaxEndMass e₂ < cfg.sortedMass idx9_15 :=
      lt_of_le_of_lt (sortedAxisMaxEndMass_antitone cfg (Fin.mk_le_mk.mpr (by omega))) h17.2.1
    have he1_no := he_nonowner e₁ he1_lt
    have he2_no := he_nonowner e₂ he2_lt
    have he_pos : ∀ a : Fin 7, cfg.axisMaxEndMass a < cfg.sortedMass idx9_15 → 0 < cfg.L a := by
      intro a ha
      by_contra hle
      have hL0 : cfg.L a = 0 := le_antisymm (not_lt.mp hle) (cfg.hL_nonneg a)
      have hi0 : cfg.y (σ idx0_15) a = 0 := by
        have hm' := cfg.hy_mem (σ idx0_15) a; linarith
      have h1 := axisMaxEndMass_ge_of_end cfg a (σ idx0_15) (Or.inl hi0)
      have h2 : cfg.sortedMass idx9_15 ≤ cfg.sortedMass idx0_15 :=
        sortedMass_antitone cfg (Fin.mk_le_mk.mpr (by omega))
      change cfg.sortedMass idx9_15 ≤ cfg.mu (σ idx0_15) at h2
      linarith
    have he_sub_bot7 : ∀ a : Fin 7, cfg.axisMaxEndMass a < cfg.sortedMass idx9_15 →
        Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) ⊆ bot7 := by
      intro a ha i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hCi0 : cfg.C i = 0 := he_nonowner a ha i hi
      have hmui : cfg.mu i = 2 := by unfold ClippedConfig.mu ClippedConfig.r; rw [hCi0]; norm_num
      let k := σ.symm i
      have hki : σ k = i := σ.apply_symm_apply i
      have hkge : 8 ≤ k.val := by
        by_contra hlt
        push Not at hlt
        have h1 : cfg.sortedMass idx9_15 ≤ cfg.sortedMass k :=
          sortedMass_antitone cfg (show k ≤ idx9_15 by show k.val ≤ 9; omega)
        change _ ≤ cfg.mu (σ k) at h1
        rw [hki, hmui] at h1
        have hb5_ge2 : 2 ≤ cfg.sortedAxisMaxEndMass idx5_7 :=
          axisMaxEndMass_ge_two cfg e₁
        linarith [h17.2.1]
      exact Finset.mem_image.mpr ⟨⟨k.val - 8, by omega⟩, Finset.mem_univ _, by
        convert hki using 2; ext; dsimp; omega⟩
    refine ⟨e₁, e₂, he12, he1_no, he2_no, ?_⟩
    intro S he1S he2S
    let t := 1 / cfg.sortedMass idx7_15
    let Sw := S.filter (fun a => t < cfg.L a)
    let Sn := S.filter (fun a => ¬ (t < cfg.L a))
    let Tset : Finset (Fin 7) := insert e₁ (insert e₂ Sw)
    have he2_not_Sw : e₂ ∉ Sw := fun h => he2S (Finset.mem_filter.mp h).1
    have he1_not_ins : e₁ ∉ insert e₂ Sw := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨he12, fun h => he1S (Finset.mem_filter.mp h).1⟩
    have hT_card : Tset.card = Sw.card + 2 := by
      simp only [Tset, Finset.card_insert_of_notMem he1_not_ins,
        Finset.card_insert_of_notMem he2_not_Sw]
    have hT_sub_bot7 : ∀ a ∈ Tset,
        4 ≤ (Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a)).card ∧
        Finset.univ.filter (fun i : Fin 15 => cfg.y i a = 0 ∨ cfg.y i a = cfg.L a) ⊆ bot7 := by
      intro a ha
      simp only [Tset, Finset.mem_insert] at ha
      rcases ha with rfl | rfl | haSw
      · exact ⟨endSet_card_ge_four cfg e₁ (he_pos e₁ he1_lt), he_sub_bot7 e₁ he1_lt⟩
      · exact ⟨endSet_card_ge_four cfg e₂ (he_pos e₂ he2_lt), he_sub_bot7 e₂ he2_lt⟩
      · have hw : t < cfg.L a := (Finset.mem_filter.mp haSw).2
        have hpos : 0 < cfg.L a := lt_trans (div_pos one_pos hm7_pos) hw
        exact ⟨endSet_card_ge_four cfg a hpos, wide_axis_endSet_subset_bot7 cfg a hw⟩
    have hT_pair : ∀ a ∈ Tset, ∀ b ∈ Tset, a ≠ b → cfg.L a + cfg.L b ≤ H := by
      intro a ha b hb hab
      obtain ⟨hA4, hAs⟩ := hT_sub_bot7 a ha
      obtain ⟨hB4, hBs⟩ := hT_sub_bot7 b hb
      obtain ⟨i, hiA, hiB⟩ := pair_intersect_of_sub_bot7 hbot7_card hAs hBs hA4 hB4
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
      exact hpair a b hab ⟨i, hiA, hiB⟩
    have hT_sum : ∑ a ∈ Tset, cfg.L a ≤ H + (Sw.card : ℝ) * (H / 2) := by
      have hdouble :
          ∑ a ∈ Tset, ∑ b ∈ Tset.erase a, (cfg.L a + cfg.L b) ≤
          ∑ a ∈ Tset, ∑ _b ∈ Tset.erase a, H := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        exact hT_pair a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.ne_of_mem_erase hb))
      have hL_eval :
          ∑ a ∈ Tset, ∑ b ∈ Tset.erase a, (cfg.L a + cfg.L b) =
          2 * ((Tset.card : ℝ) - 1) * ∑ a ∈ Tset, cfg.L a := by
        have h1 : ∀ a ∈ Tset,
            ∑ b ∈ Tset.erase a, (cfg.L a + cfg.L b) =
            ((Tset.card : ℝ) - 1) * cfg.L a + ((∑ b ∈ Tset, cfg.L b) - cfg.L a) := by
          intro a ha
          have h1le : 1 ≤ Tset.card := by omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem ha,
            nsmul_eq_mul, Nat.cast_sub h1le, Nat.cast_one, Finset.sum_erase_eq_sub ha]
        calc ∑ a ∈ Tset, ∑ b ∈ Tset.erase a, (cfg.L a + cfg.L b)
            = ∑ a ∈ Tset, (((Tset.card : ℝ) - 1) * cfg.L a + ((∑ b ∈ Tset, cfg.L b) - cfg.L a)) :=
              Finset.sum_congr rfl h1
          _ = ((Tset.card : ℝ) - 1) * (∑ a ∈ Tset, cfg.L a) +
              ((Tset.card : ℝ) * (∑ b ∈ Tset, cfg.L b) - ∑ a ∈ Tset, cfg.L a) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_const, nsmul_eq_mul]
          _ = 2 * ((Tset.card : ℝ) - 1) * ∑ a ∈ Tset, cfg.L a := by ring
      have hR_eval :
          ∑ a ∈ Tset, ∑ _b ∈ Tset.erase a, H =
          (Tset.card : ℝ) * ((Tset.card : ℝ) - 1) * H := by
        have h1 : ∀ a ∈ Tset, ∑ _b ∈ Tset.erase a, H = ((Tset.card : ℝ) - 1) * H := by
          intro a ha
          have h1le : 1 ≤ Tset.card := by omega
          rw [Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
            Nat.cast_sub h1le, Nat.cast_one]
        calc ∑ a ∈ Tset, ∑ _b ∈ Tset.erase a, H
            = ∑ _a ∈ Tset, (((Tset.card : ℝ) - 1) * H) := Finset.sum_congr rfl h1
          _ = (Tset.card : ℝ) * ((Tset.card : ℝ) - 1) * H := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hL_eval, hR_eval] at hdouble
      have hpos_m1 : (0 : ℝ) < (Tset.card : ℝ) - 1 := by
        rw [hT_card]; push_cast; linarith
      have hdiv : 2 * ∑ a ∈ Tset, cfg.L a ≤ (Tset.card : ℝ) * H := by
        nlinarith only [hdouble, hpos_m1]
      rw [hT_card] at hdiv
      push_cast at hdiv
      linarith
    have hS_split : ∑ a ∈ S, cfg.L a = (∑ a ∈ Sw, cfg.L a) + ∑ a ∈ Sn, cfg.L a :=
      (Finset.sum_filter_add_sum_filter_not S (fun a => t < cfg.L a) (fun a => cfg.L a)).symm
    have hS_card : Sw.card + Sn.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun a => t < cfg.L a)
    have hT_eq : ∑ a ∈ Tset, cfg.L a = cfg.L e₁ + cfg.L e₂ + ∑ a ∈ Sw, cfg.L a := by
      simp only [Tset, Finset.sum_insert he1_not_ins, Finset.sum_insert he2_not_Sw]
      ring
    have hSn_le : ∑ a ∈ Sn, cfg.L a ≤ (Sn.card : ℝ) * t := by
      calc ∑ a ∈ Sn, cfg.L a
          ≤ ∑ _a ∈ Sn, t := Finset.sum_le_sum fun a ha => not_lt.mp (Finset.mem_filter.mp ha).2
        _ = (Sn.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hS_split]
    have hcomb : cfg.L e₁ + cfg.L e₂ + ((∑ a ∈ Sw, cfg.L a) + ∑ a ∈ Sn, cfg.L a) ≤
        H + (Sw.card : ℝ) * (H / 2) + (Sn.card : ℝ) * t := by
      linarith [hT_sum, hT_eq, hSn_le]
    have hM1 : (Sw.card : ℝ) * (H / 2) ≤ (Sw.card : ℝ) * max t (H / 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
    have hM2 : (Sn.card : ℝ) * t ≤ (Sn.card : ℝ) * max t (H / 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    have hSc : (Sw.card : ℝ) + (Sn.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS_card
    have hM : (Sw.card : ℝ) * (H / 2) + (Sn.card : ℝ) * t ≤ (S.card : ℝ) * max t (H / 2) := by
      rw [← hSc, add_mul]
      linarith [hM1, hM2]
    dsimp only [t] at hcomb hM
    linarith [hcomb, hM]

/-! ## C15: Appendix B.2 — Global Span Inequalities and Intersecting-Quartet Bounds -/

private lemma abs_sub_eq_cut_sum {z : Fin 15 → ℝ} (hz : Monotone z)
    (hz0 : z ⟨0, by omega⟩ = z ⟨1, by omega⟩)
    (hz14 : z ⟨13, by omega⟩ = z ⟨14, by omega⟩) (p q : Fin 15) :
    |z p - z q| =
      ∑ k : Fin 12,
        (z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩) *
          (if (p.val < k.val + 2) ≠ (q.val < k.val + 2) then (1 : ℝ) else 0) := by
  suffices h : ∀ a b : Fin 15, a ≤ b →
      z b - z a =
        ∑ k : Fin 12,
          (z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩) *
            (if a.val < k.val + 2 ∧ k.val + 2 ≤ b.val then (1 : ℝ) else 0) by
    rcases le_total p q with hpq | hqp
    · rw [abs_of_nonpos (sub_nonpos.mpr (hz hpq)), neg_sub, h p q hpq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (p.val < k.val + 2 ∧ k.val + 2 ≤ q.val) ↔
          ((p.val < k.val + 2) ≠ (q.val < k.val + 2)) := by
        have : p.val ≤ q.val := hpq
        by_cases h1 : p.val < k.val + 2 <;> by_cases h2 : q.val < k.val + 2 <;> simp [h1, h2] <;> omega
      simp [hiff]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hz hqp)), h q p hqp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (q.val < k.val + 2 ∧ k.val + 2 ≤ p.val) ↔
          ((p.val < k.val + 2) ≠ (q.val < k.val + 2)) := by
        have : q.val ≤ p.val := hqp
        by_cases h1 : p.val < k.val + 2 <;> by_cases h2 : q.val < k.val + 2 <;> simp [h1, h2] <;> omega
      simp [hiff]
  intro a b hab
  have htelesc : ∀ (m : ℕ) (hm : m ≤ 14),
      z ⟨m, by omega⟩ - z ⟨0, by omega⟩ =
        ∑ k : Fin 12,
          (z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩) *
            (if k.val + 2 ≤ m then (1 : ℝ) else 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [sub_self]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (k.val + 2 ≤ 0) := by omega
      simp [this]
    | succ m ih =>
      have ih' := ih (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        rw [← hz0, sub_self]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (k.val + 2 ≤ 1) := by omega
        simp [this]
      · by_cases hm13 : m = 13
        · subst hm13
          rw [← hz14]
          have hstep : ∀ k : Fin 12, (k.val + 2 ≤ 14) ↔ (k.val + 2 ≤ 13) := fun k => by omega
          simp_rw [hstep]
          exact ih'
        · let k₀ : Fin 12 := ⟨m - 1, by omega⟩
          have hdiff :
              (∑ k : Fin 12, (z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩) *
                (if k.val + 2 ≤ m + 1 then (1 : ℝ) else 0)) -
              (∑ k : Fin 12, (z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩) *
                (if k.val + 2 ≤ m then (1 : ℝ) else 0)) =
              z ⟨m + 1, by omega⟩ - z ⟨m, by omega⟩ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
            · simp only [k₀]
              have h1 : m - 1 + 2 ≤ m + 1 := by omega
              have h2 : ¬ (m - 1 + 2 ≤ m) := by omega
              simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, sub_zero]
              congr 2 <;> ext <;> dsimp <;> omega
            · intro k _ hne
              have hk : k.val ≠ m - 1 := fun heq => hne (Fin.ext heq)
              by_cases hle : k.val + 2 ≤ m
              · have hle' : k.val + 2 ≤ m + 1 := by omega
                simp [hle, hle']
              · have hle' : ¬ (k.val + 2 ≤ m + 1) := by omega
                simp [hle, hle']
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
  have hA := htelesc a.val (by omega)
  have hB := htelesc b.val (by omega)
  have hsub : z b - z a = (z ⟨b.val, by omega⟩ - z ⟨0, by omega⟩) - (z ⟨a.val, by omega⟩ - z ⟨0, by omega⟩) := by
    simp
  rw [hsub, hB, hA, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : a.val ≤ b.val := hab
  by_cases h1 : k.val + 2 ≤ a.val
  · have h2 : k.val + 2 ≤ b.val := by omega
    have h3 : ¬ (a.val < k.val + 2 ∧ k.val + 2 ≤ b.val) := by omega
    simp [h1, h2, h3]
  · by_cases h2 : k.val + 2 ≤ b.val
    · have h3 : a.val < k.val + 2 ∧ k.val + 2 ≤ b.val := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (a.val < k.val + 2 ∧ k.val + 2 ≤ b.val) := by omega
      simp [h1, h2, h3]

private lemma cut_bipartite_count (S T P : Finset (Fin 15)) :
    (∑ u ∈ S, ∑ v ∈ T, if (u ∈ P) ≠ (v ∈ P) then (1 : ℝ) else 0) =
      ((S ∩ P).card : ℝ) * ((T \ P).card : ℝ) + ((S \ P).card : ℝ) * ((T ∩ P).card : ℝ) := by
  have hTin : (T.filter (fun v => v ∈ P)).card = (T ∩ P).card := rfl
  have hTout : (T.filter (fun v => v ∉ P)).card = (T \ P).card := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hSin : (S.filter (fun u => u ∈ P)).card = (S ∩ P).card := rfl
  have hSout : (S.filter (fun u => u ∉ P)).card = (S \ P).card := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hinner : ∀ u ∈ S,
      (∑ v ∈ T, if (u ∈ P) ≠ (v ∈ P) then (1 : ℝ) else 0) =
      if u ∈ P then ((T \ P).card : ℝ) else ((T ∩ P).card : ℝ) := by
    intro u _
    by_cases hu : u ∈ P
    · simp only [hu, ↓reduceIte]
      have h1 : ∀ v : Fin 15, (True ≠ (v ∈ P)) ↔ (v ∉ P) := fun v => by
        by_cases hv : v ∈ P <;> simp [hv]
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hTout]
    · simp only [hu, ↓reduceIte]
      have h1 : ∀ v : Fin 15, (False ≠ (v ∈ P)) ↔ (v ∈ P) := fun v => by
        by_cases hv : v ∈ P <;> simp [hv]
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hTin]
  calc ∑ u ∈ S, ∑ v ∈ T, (if (u ∈ P) ≠ (v ∈ P) then (1 : ℝ) else 0)
      = ∑ u ∈ S, if u ∈ P then ((T \ P).card : ℝ) else ((T ∩ P).card : ℝ) :=
        Finset.sum_congr rfl hinner
    _ = ((S ∩ P).card : ℝ) * ((T \ P).card : ℝ) + ((S \ P).card : ℝ) * ((T ∩ P).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          hSin, hSout]

private lemma sum_sum_cut_swap (S T : Finset (Fin 15))
    (δ : Fin 7 → Fin 12 → ℝ) (P : Fin 7 → Fin 12 → Finset (Fin 15)) :
    (∑ u ∈ S, ∑ v ∈ T, ∑ a : Fin 7, ∑ k : Fin 12,
      δ a k * (if (u ∈ P a k) ≠ (v ∈ P a k) then (1 : ℝ) else 0)) =
    ∑ a : Fin 7, ∑ k : Fin 12,
      δ a k * (((S ∩ P a k).card : ℝ) * ((T \ P a k).card : ℝ) +
               ((S \ P a k).card : ℝ) * ((T ∩ P a k).card : ℝ)) := by
  calc ∑ u ∈ S, ∑ v ∈ T, ∑ a : Fin 7, ∑ k : Fin 12,
        δ a k * (if (u ∈ P a k) ≠ (v ∈ P a k) then (1 : ℝ) else 0)
      = ∑ u ∈ S, ∑ a : Fin 7, ∑ k : Fin 12, ∑ v ∈ T,
          δ a k * (if (u ∈ P a k) ≠ (v ∈ P a k) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin 7, ∑ k : Fin 12, ∑ u ∈ S, ∑ v ∈ T,
          δ a k * (if (u ∈ P a k) ≠ (v ∈ P a k) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin 7, ∑ k : Fin 12,
          δ a k * (((S ∩ P a k).card : ℝ) * ((T \ P a k).card : ℝ) +
                   ((S \ P a k).card : ℝ) * ((T ∩ P a k).card : ℝ)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        simp_rw [← Finset.mul_sum]; congr 1
        exact cut_bipartite_count S T (P a k)

private lemma axis_G1_le_box_gap (y : Fin 15 → ℝ) (A B C D : Fin 15) :
    let σ := Tuple.sort y
    let z (p : Fin 15) : ℝ := y (σ p)
    let δ (k : Fin 12) : ℝ := z ⟨k.val + 2, by omega⟩ - z ⟨k.val + 1, by omega⟩
    let P (k : Fin 12) : Finset (Fin 15) := Finset.univ.filter (fun i : Fin 15 => (σ.symm i).val < k.val + 2)
    let isG1 (k : Fin 12) : Prop := (A ∈ P k ↔ B ∈ P k) ∧ (C ∈ P k ↔ D ∈ P k) ∧ (A ∈ P k ↔ C ∉ P k)
    (∑ k : Fin 12, if isG1 k then δ k else 0) ≤
      max 0 (min (y C) (y D) - max (y A) (y B)) +
      max 0 (min (y A) (y B) - max (y C) (y D)) := by
  intro σ z δ P isG1
  have hz_mono : Monotone z := Tuple.monotone_sort y
  have hδ_nonneg : ∀ k : Fin 12, 0 ≤ δ k := fun k =>
    sub_nonneg.mpr (hz_mono (show (⟨k.val + 1, by omega⟩ : Fin 15) ≤ ⟨k.val + 2, by omega⟩ by
      show k.val + 1 ≤ k.val + 2; omega))
  let vAB := max (y A) (y B)
  let uCD := min (y C) (y D)
  let vCD := max (y C) (y D)
  let uAB := min (y A) (y B)
  have hcase1 : ∀ k : Fin 12, isG1 k → A ∈ P k → 0 < δ k →
      vAB ≤ z ⟨k.val + 1, by omega⟩ ∧ z ⟨k.val + 2, by omega⟩ ≤ uCD := by
    intro k hg1 hA_in _
    have hB_in : B ∈ P k := hg1.1.mp hA_in
    have hC_out : C ∉ P k := hg1.2.2.mp hA_in
    have hD_out : D ∉ P k := fun hD => hC_out (hg1.2.1.mpr hD)
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hA_in hB_in hC_out hD_out
    have hA_le : y A ≤ z ⟨k.val + 1, by omega⟩ := by
      have := hz_mono (show σ.symm A ≤ ⟨k.val + 1, by omega⟩ by show _ ≤ k.val + 1; omega)
      simpa [z] using this
    have hB_le : y B ≤ z ⟨k.val + 1, by omega⟩ := by
      have := hz_mono (show σ.symm B ≤ ⟨k.val + 1, by omega⟩ by show _ ≤ k.val + 1; omega)
      simpa [z] using this
    have hC_ge : z ⟨k.val + 2, by omega⟩ ≤ y C := by
      have := hz_mono (show ⟨k.val + 2, by omega⟩ ≤ σ.symm C from hC_out)
      simpa [z] using this
    have hD_ge : z ⟨k.val + 2, by omega⟩ ≤ y D := by
      have := hz_mono (show ⟨k.val + 2, by omega⟩ ≤ σ.symm D from hD_out)
      simpa [z] using this
    exact ⟨max_le hA_le hB_le, le_min hC_ge hD_ge⟩
  have hcase2 : ∀ k : Fin 12, isG1 k → A ∉ P k → 0 < δ k →
      vCD ≤ z ⟨k.val + 1, by omega⟩ ∧ z ⟨k.val + 2, by omega⟩ ≤ uAB := by
    intro k hg1 hA_out _
    have hB_out : B ∉ P k := fun hB => hA_out (hg1.1.mpr hB)
    have hC_in : C ∈ P k := by by_contra hC; exact hA_out (hg1.2.2.mpr hC)
    have hD_in : D ∈ P k := hg1.2.1.mp hC_in
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hA_out hB_out hC_in hD_in
    have hC_le : y C ≤ z ⟨k.val + 1, by omega⟩ := by
      have := hz_mono (show σ.symm C ≤ ⟨k.val + 1, by omega⟩ by show _ ≤ k.val + 1; omega)
      simpa [z] using this
    have hD_le : y D ≤ z ⟨k.val + 1, by omega⟩ := by
      have := hz_mono (show σ.symm D ≤ ⟨k.val + 1, by omega⟩ by show _ ≤ k.val + 1; omega)
      simpa [z] using this
    have hA_ge : z ⟨k.val + 2, by omega⟩ ≤ y A := by
      have := hz_mono (show ⟨k.val + 2, by omega⟩ ≤ σ.symm A from hA_out)
      simpa [z] using this
    have hB_ge : z ⟨k.val + 2, by omega⟩ ≤ y B := by
      have := hz_mono (show ⟨k.val + 2, by omega⟩ ≤ σ.symm B from hB_out)
      simpa [z] using this
    exact ⟨max_le hC_le hD_le, le_min hA_ge hB_ge⟩
  have hsub_le : ∀ (lo hi : ℝ) (S : Finset (Fin 12)),
      (∀ k ∈ S, lo ≤ z ⟨k.val + 1, by omega⟩ ∧ z ⟨k.val + 2, by omega⟩ ≤ hi) →
      ∑ k ∈ S, δ k ≤ max 0 (hi - lo) := by
    intro lo hi S hS
    by_cases hne : S.Nonempty
    · let kmin := S.min' hne
      let kmax := S.max' hne
      have hkmin_mem : kmin ∈ S := Finset.min'_mem S hne
      have hkmax_mem : kmax ∈ S := Finset.max'_mem S hne
      have hS_sub : S ⊆ Finset.Icc kmin kmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
      have hsum_le : ∑ k ∈ S, δ k ≤ ∑ k ∈ Finset.Icc kmin kmax, δ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ => hδ_nonneg k
      have htelesc : ∑ k ∈ Finset.Icc kmin kmax, δ k =
          z ⟨kmax.val + 2, by omega⟩ - z ⟨kmin.val + 1, by omega⟩ := by
        have hkle : kmin.val ≤ kmax.val := Finset.min'_le S kmax hkmax_mem
        have haux : ∀ (d : ℕ) (hd : kmin.val + d < 12),
            ∑ k ∈ Finset.Icc kmin ⟨kmin.val + d, hd⟩, δ k =
            z ⟨kmin.val + d + 2, by omega⟩ - z ⟨kmin.val + 1, by omega⟩ := by
          intro d
          induction d with
          | zero =>
            intro hd
            have heq : (⟨kmin.val + 0, hd⟩ : Fin 12) = kmin := Fin.ext (by simp)
            rw [heq, Finset.Icc_self, Finset.sum_singleton]
          | succ d ih =>
            intro hd
            let kn : Fin 12 := ⟨kmin.val + (d + 1), hd⟩
            let kp : Fin 12 := ⟨kmin.val + d, by omega⟩
            have hsplit : Finset.Icc kmin kn = insert kn (Finset.Icc kmin kp) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, kn, kp]; omega
            have hnot : kn ∉ Finset.Icc kmin kp := by
              simp only [Finset.mem_Icc, Fin.le_def, kn, kp]; omega
            rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
            simp only [δ, kn]
            have h1 : (⟨kmin.val + (d + 1) + 2, by omega⟩ : Fin 15) = ⟨kmin.val + d + 1 + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨kmin.val + (d + 1) + 1, by omega⟩ : Fin 15) = ⟨kmin.val + d + 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h1, h2]; ring
        have := haux (kmax.val - kmin.val) (by omega)
        have hkmax_eq : (⟨kmin.val + (kmax.val - kmin.val), by omega⟩ : Fin 12) = kmax :=
          Fin.ext (by dsimp; omega)
        rw [hkmax_eq] at this
        have htop : (⟨kmin.val + (kmax.val - kmin.val) + 2, by omega⟩ : Fin 15) = ⟨kmax.val + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [htop] at this
        exact this
      have hlo := (hS kmin hkmin_mem).1
      have hhi := (hS kmax hkmax_mem).2
      exact le_trans hsum_le (le_trans (by linarith [htelesc]) (le_max_right _ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact le_max_left _ _
  let S_AB := Finset.univ.filter (fun k : Fin 12 => isG1 k ∧ A ∈ P k ∧ 0 < δ k)
  let S_CD := Finset.univ.filter (fun k : Fin 12 => isG1 k ∧ A ∉ P k ∧ 0 < δ k)
  have h1 := hsub_le vAB uCD S_AB (fun k hk => by
    have := Finset.mem_filter.mp hk; exact hcase1 k this.2.1 this.2.2.1 this.2.2.2)
  have h2 := hsub_le vCD uAB S_CD (fun k hk => by
    have := Finset.mem_filter.mp hk; exact hcase2 k this.2.1 this.2.2.1 this.2.2.2)
  have hsplit : (∑ k : Fin 12, if isG1 k then δ k else 0) =
      (∑ k ∈ S_AB, δ k) + (∑ k ∈ S_CD, δ k) := by
    rw [← Finset.sum_filter, ← Finset.sum_union]
    · refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
      · intro k hk hnot
        by_contra hne
        have hpos : 0 < δ k := lt_of_le_of_ne (hδ_nonneg k) (Ne.symm hne)
        apply hnot
        simp only [Finset.mem_union, S_AB, S_CD, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hA : A ∈ P k
        · exact Or.inl ⟨(Finset.mem_filter.mp hk).2, hA, hpos⟩
        · exact Or.inr ⟨(Finset.mem_filter.mp hk).2, hA, hpos⟩
      · intro k hk hnot
        exfalso; apply hnot
        simp only [Finset.mem_union, S_AB, S_CD, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rcases hk with ⟨hg, _⟩ | ⟨hg, _⟩ <;> exact hg
      · intro _ _ _; rfl
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2.2.1 (Finset.mem_filter.mp hk1).2.2.1
  linarith

private lemma app_b2_shared_partner (cfg : ClippedConfig) (a b : Fin 7) (p u : Fin 15)
    (hab : a ≠ b) (hpu : p ≠ u)
    (ha : (cfg.y p a = 0 ∧ cfg.y u a = 0) ∨ (cfg.y p a = cfg.L a ∧ cfg.y u a = cfg.L a))
    (hb : (cfg.y p b = 0 ∧ cfg.y u b = 0) ∨ (cfg.y p b = cfg.L b ∧ cfg.y u b = cfg.L b))
    (i : Fin 15) : cfg.L a + cfg.L b ≤ 3 * cfg.r i := by
  have hbox := coordBoxDist_le_r cfg i p u hpu
  have hterm_ab :
      (max 0 (min (cfg.y p a) (cfg.y u a) - cfg.y i a) +
        max 0 (cfg.y i a - max (cfg.y p a) (cfg.y u a))) +
      (max 0 (min (cfg.y p b) (cfg.y u b) - cfg.y i b) +
        max 0 (cfg.y i b - max (cfg.y p b) (cfg.y u b))) ≤
      coordBoxDist cfg.y i p u := by
    unfold coordBoxDist
    have hsub : ({a, b} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun c => max 0 (min (cfg.y p c) (cfg.y u c) - cfg.y i c) +
                     max 0 (cfg.y i c - max (cfg.y p c) (cfg.y u c)))
      (fun c _ _ => add_nonneg (le_max_left _ _) (le_max_left _ _))
    rwa [Finset.sum_pair hab] at h1
  have hia : 0 ≤ cfg.y i a ∧ cfg.y i a ≤ cfg.L a := cfg.hy_mem i a
  have hib : 0 ≤ cfg.y i b ∧ cfg.y i b ≤ cfg.L b := cfg.hy_mem i b
  have hya_r := y_le_r_aux cfg i a
  have hLa_r := L_sub_y_le_r_aux cfg i a
  have hyb_r := y_le_r_aux cfg i b
  have hLb_r := L_sub_y_le_r_aux cfg i b
  rcases ha with ⟨hpa0, hua0⟩ | ⟨hpaL, huaL⟩ <;> rcases hb with ⟨hpb0, hub0⟩ | ⟨hpbL, hubL⟩
  · simp only [hpa0, hua0, hpb0, hub0, min_self, max_self] at hterm_ab
    have h1 : cfg.y i a ≤ max 0 (0 - cfg.y i a) + max 0 (cfg.y i a - 0) := by
      rw [sub_zero, max_eq_right hia.1]; linarith [le_max_left (0 : ℝ) (0 - cfg.y i a)]
    have h2 : cfg.y i b ≤ max 0 (0 - cfg.y i b) + max 0 (cfg.y i b - 0) := by
      rw [sub_zero, max_eq_right hib.1]; linarith [le_max_left (0 : ℝ) (0 - cfg.y i b)]
    linarith
  · simp only [hpa0, hua0, hpbL, hubL, min_self, max_self] at hterm_ab
    have h1 : cfg.y i a ≤ max 0 (0 - cfg.y i a) + max 0 (cfg.y i a - 0) := by
      rw [sub_zero, max_eq_right hia.1]; linarith [le_max_left (0 : ℝ) (0 - cfg.y i a)]
    have h2 : cfg.L b - cfg.y i b ≤ max 0 (cfg.L b - cfg.y i b) + max 0 (cfg.y i b - cfg.L b) := by
      rw [max_eq_right (sub_nonneg.mpr hib.2)]; linarith [le_max_left (0 : ℝ) (cfg.y i b - cfg.L b)]
    linarith
  · simp only [hpaL, huaL, hpb0, hub0, min_self, max_self] at hterm_ab
    have h1 : cfg.L a - cfg.y i a ≤ max 0 (cfg.L a - cfg.y i a) + max 0 (cfg.y i a - cfg.L a) := by
      rw [max_eq_right (sub_nonneg.mpr hia.2)]; linarith [le_max_left (0 : ℝ) (cfg.y i a - cfg.L a)]
    have h2 : cfg.y i b ≤ max 0 (0 - cfg.y i b) + max 0 (cfg.y i b - 0) := by
      rw [sub_zero, max_eq_right hib.1]; linarith [le_max_left (0 : ℝ) (0 - cfg.y i b)]
    linarith
  · simp only [hpaL, huaL, hpbL, hubL, min_self, max_self] at hterm_ab
    have h1 : cfg.L a - cfg.y i a ≤ max 0 (cfg.L a - cfg.y i a) + max 0 (cfg.y i a - cfg.L a) := by
      rw [max_eq_right (sub_nonneg.mpr hia.2)]; linarith [le_max_left (0 : ℝ) (cfg.y i a - cfg.L a)]
    have h2 : cfg.L b - cfg.y i b ≤ max 0 (cfg.L b - cfg.y i b) + max 0 (cfg.y i b - cfg.L b) := by
      rw [max_eq_right (sub_nonneg.mpr hib.2)]; linarith [le_max_left (0 : ℝ) (cfg.y i b - cfg.L b)]
    linarith

theorem app_b2_span_inequalities_proved (cfg : ClippedConfig) :
    (∀ (j : Fin 7) (A B C D : Fin 15),
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      cfg.y A j = 0 → cfg.y B j = 0 → cfg.y C j = cfg.L j → cfg.y D j = cfg.L j →
      4 * cfg.totalWidth + 11 * cfg.L j ≤
        2 * (∑ i : Fin 15, cfg.r i) + (cfg.r A + cfg.r B + cfg.r C + cfg.r D) ∧
      ∀ e : Fin 15, (∀ i : Fin 15, cfg.r e ≤ cfg.r i) →
        3 * cfg.totalWidth + 12 * cfg.L j ≤
          2 * (∑ i : Fin 15, cfg.r i) + 4 * cfg.r e) ∧
    (∀ (a b : Fin 7) (p u : Fin 15), a ≠ b → p ≠ u →
      ((cfg.y p a = 0 ∧ cfg.y u a = 0) ∨ (cfg.y p a = cfg.L a ∧ cfg.y u a = cfg.L a)) →
      ((cfg.y p b = 0 ∧ cfg.y u b = 0) ∨ (cfg.y p b = cfg.L b ∧ cfg.y u b = cfg.L b)) →
      ∀ i : Fin 15, cfg.L a + cfg.L b ≤ 3 * cfg.r i) := by
  constructor
  · intro j A B C D hAB hAC hAD hBC hBD hCD hAj hBj hCj hDj
    let Q : Finset (Fin 15) := {A, B, C, D}
    have hQ_card : Q.card = 4 := by
      simp [Q, hAB, hAC, hAD, hBC, hBD, hCD]
    let Qc : Finset (Fin 15) := Finset.univ \ Q
    have hQc_card : Qc.card = 11 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQ_card]
    let σ (a : Fin 7) := Tuple.sort (fun i : Fin 15 => cfg.y i a)
    let z (a : Fin 7) (p : Fin 15) : ℝ := cfg.y (σ a p) a
    have hz_mono : ∀ a, Monotone (z a) := fun a => Tuple.monotone_sort (fun i : Fin 15 => cfg.y i a)
    have hz_low : ∀ a, z a ⟨0, by omega⟩ = 0 ∧ z a ⟨1, by omega⟩ = 0 := by
      intro a
      obtain ⟨u, v, huv, hu0, hv0⟩ := cfg.hlow_two a
      have hu_ge : ∀ p : Fin 15, 0 ≤ z a p := fun p => (cfg.hy_mem (σ a p) a).1
      let pu := (σ a).symm u
      let pv := (σ a).symm v
      have hpu_ne : pu ≠ pv := fun h => huv ((σ a).symm.injective h)
      have hpu0 : z a pu = 0 := by simp [z, pu]; exact hu0
      have hpv0 : z a pv = 0 := by simp [z, pv]; exact hv0
      have hz1 : z a ⟨1, by omega⟩ ≤ 0 := by
        rcases le_total pu.val pv.val with h | h
        · have h1pv : 1 ≤ pv.val := by have : pu.val ≠ pv.val := fun he => hpu_ne (Fin.ext he); omega
          exact le_trans (hz_mono a (Fin.mk_le_mk.mpr h1pv)) (le_of_eq hpv0)
        · have h1pu : 1 ≤ pu.val := by have : pu.val ≠ pv.val := fun he => hpu_ne (Fin.ext he); omega
          exact le_trans (hz_mono a (Fin.mk_le_mk.mpr h1pu)) (le_of_eq hpu0)
      have hz0 : z a ⟨0, by omega⟩ ≤ z a ⟨1, by omega⟩ := hz_mono a (Fin.mk_le_mk.mpr (by omega))
      exact ⟨le_antisymm (le_trans hz0 hz1) (hu_ge _), le_antisymm hz1 (hu_ge _)⟩
    have hz_high : ∀ a, z a ⟨13, by omega⟩ = cfg.L a ∧ z a ⟨14, by omega⟩ = cfg.L a := by
      intro a
      obtain ⟨u, v, huv, huL, hvL⟩ := cfg.hhigh_two a
      have hu_le : ∀ p : Fin 15, z a p ≤ cfg.L a := fun p => (cfg.hy_mem (σ a p) a).2
      let pu := (σ a).symm u
      let pv := (σ a).symm v
      have hpu_ne : pu ≠ pv := fun h => huv ((σ a).symm.injective h)
      have hpuL : z a pu = cfg.L a := by simp [z, pu]; exact huL
      have hpvL : z a pv = cfg.L a := by simp [z, pv]; exact hvL
      have hz13 : cfg.L a ≤ z a ⟨13, by omega⟩ := by
        rcases le_total pu.val pv.val with h | h
        · have hpu13 : pu.val ≤ 13 := by have : pu.val ≠ pv.val := fun he => hpu_ne (Fin.ext he); omega
          exact le_trans (le_of_eq hpuL.symm) (hz_mono a (Fin.mk_le_mk.mpr hpu13))
        · have hpv13 : pv.val ≤ 13 := by have : pu.val ≠ pv.val := fun he => hpu_ne (Fin.ext he); omega
          exact le_trans (le_of_eq hpvL.symm) (hz_mono a (Fin.mk_le_mk.mpr hpv13))
      have hz14 : z a ⟨13, by omega⟩ ≤ z a ⟨14, by omega⟩ := hz_mono a (Fin.mk_le_mk.mpr (by omega))
      exact ⟨le_antisymm (hu_le _) hz13, le_antisymm (hu_le _) (le_trans hz13 hz14)⟩
    let δ (a : Fin 7) (k : Fin 12) : ℝ := z a ⟨k.val + 2, by omega⟩ - z a ⟨k.val + 1, by omega⟩
    have hδ_nonneg : ∀ a k, 0 ≤ δ a k := fun a k => sub_nonneg.mpr (hz_mono a (by show k.val + 1 ≤ k.val + 2; omega))
    have hδ_sum : ∀ a : Fin 7, ∑ k : Fin 12, δ a k = cfg.L a := by
      intro a
      have h := abs_sub_eq_cut_sum (hz_mono a) (by rw [(hz_low a).1, (hz_low a).2])
        (by rw [(hz_high a).1, (hz_high a).2]) ⟨0, by omega⟩ ⟨14, by omega⟩
      rw [(hz_low a).1, (hz_high a).2, zero_sub, abs_neg, abs_of_nonneg (cfg.hL_nonneg a)] at h
      rw [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (0 : ℕ) < k.val + 2 := by omega
      have h2 : ¬ ((14 : ℕ) < k.val + 2) := by omega
      simp [δ, h1, h2]
    let P (a : Fin 7) (k : Fin 12) : Finset (Fin 15) :=
      Finset.univ.filter (fun i : Fin 15 => ((σ a).symm i).val < k.val + 2)
    have hP_card : ∀ a k, (P a k).card = k.val + 2 := by
      intro a k
      have hbij : P a k = Finset.univ.image (fun t : Fin (k.val + 2) => σ a ⟨t.val, by omega⟩) := by
        ext i
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨((σ a).symm i).val, hi⟩, by simp⟩
        · rintro ⟨t, rfl⟩; simp [t.isLt]
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro t₁ t₂ ht; exact Fin.ext (by simpa using congr_arg Fin.val ((σ a).injective ht))
    have hdist_cut : ∀ u v : Fin 15, l1Dist (cfg.y u) (cfg.y v) =
        ∑ a : Fin 7, ∑ k : Fin 12,
          δ a k * (if (u ∈ P a k) ≠ (v ∈ P a k) then (1 : ℝ) else 0) := by
      intro u v
      unfold l1Dist
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := abs_sub_eq_cut_sum (hz_mono a) (by rw [(hz_low a).1, (hz_low a).2])
        (by rw [(hz_high a).1, (hz_high a).2]) ((σ a).symm u) ((σ a).symm v)
      simpa [z, δ, P] using h
    let isG1 (a : Fin 7) (k : Fin 12) : Prop :=
      (A ∈ P a k ↔ B ∈ P a k) ∧ (C ∈ P a k ↔ D ∈ P a k) ∧ (A ∈ P a k ↔ C ∉ P a k)
    let isG2 (a : Fin 7) (k : Fin 12) : Prop :=
      (A ∈ P a k ↔ C ∈ P a k) ∧ (B ∈ P a k ↔ D ∈ P a k) ∧ (A ∈ P a k ↔ B ∉ P a k)
    let isG3 (a : Fin 7) (k : Fin 12) : Prop :=
      (A ∈ P a k ↔ D ∈ P a k) ∧ (B ∈ P a k ↔ C ∈ P a k) ∧ (A ∈ P a k ↔ B ∉ P a k)
    let isS1 (a : Fin 7) (k : Fin 12) : Prop :=
      (P a k ∩ Q).card = 1 ∨ (P a k ∩ Q).card = 3
    let G1 : ℝ := ∑ a : Fin 7, ∑ k : Fin 12, if isG1 a k then δ a k else 0
    let G2 : ℝ := ∑ a : Fin 7, ∑ k : Fin 12, if isG2 a k then δ a k else 0
    let G3 : ℝ := ∑ a : Fin 7, ∑ k : Fin 12, if isG3 a k then δ a k else 0
    let S1 : ℝ := ∑ a : Fin 7, ∑ k : Fin 12, if isS1 a k then δ a k else 0
    let RQ : ℝ := cfg.r A + cfg.r B + cfg.r C + cfg.r D
    have hsplit_cases : ∀ a k,
        (let sA := A ∈ P a k; let sB := B ∈ P a k; let sC := C ∈ P a k; let sD := D ∈ P a k
         (if sA ≠ sB then (1 : ℝ) else 0) + (if sC ≠ sD then 1 else 0) =
           (if isS1 a k then 1 else 0) + 2 * (if isG2 a k then 1 else 0) + 2 * (if isG3 a k then 1 else 0)) ∧
        (let sA := A ∈ P a k; let sB := B ∈ P a k; let sC := C ∈ P a k; let sD := D ∈ P a k
         (if sA ≠ sC then (1 : ℝ) else 0) + (if sB ≠ sD then 1 else 0) =
           (if isS1 a k then 1 else 0) + 2 * (if isG1 a k then 1 else 0) + 2 * (if isG3 a k then 1 else 0)) ∧
        (let sA := A ∈ P a k; let sB := B ∈ P a k; let sC := C ∈ P a k; let sD := D ∈ P a k
         (if sA ≠ sD then (1 : ℝ) else 0) + (if sB ≠ sC then 1 else 0) =
           (if isS1 a k then 1 else 0) + 2 * (if isG1 a k then 1 else 0) + 2 * (if isG2 a k then 1 else 0)) ∧
        ((if (P a k ∩ Q).card = 2 then (1 : ℝ) else 0) =
           (if isG1 a k then 1 else 0) + (if isG2 a k then 1 else 0) + (if isG3 a k then 1 else 0)) := by
      intro a k
      have hcard_eq : (P a k ∩ Q).card =
          (if A ∈ P a k then 1 else 0) + (if B ∈ P a k then 1 else 0) +
          (if C ∈ P a k then 1 else 0) + (if D ∈ P a k then 1 else 0) := by
        have h1 : P a k ∩ Q = Q.filter (fun x => x ∈ P a k) := by
          ext x; simp [and_comm]
        rw [h1, Finset.card_filter]
        simp only [Q, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, hAB, hAC, hAD, hBC, hBD, hCD, or_self, not_false_eq_true]
        ring
      by_cases hA : A ∈ P a k <;> by_cases hB : B ∈ P a k <;>
        by_cases hC : C ∈ P a k <;> by_cases hD : D ∈ P a k <;>
        simp [isS1, isG1, isG2, isG3, hcard_eq, hA, hB, hC, hD] <;> norm_num
    have hRQ1 : RQ = S1 + 2 * G2 + 2 * G3 := by
      have hd : l1Dist (cfg.y A) (cfg.y B) + l1Dist (cfg.y C) (cfg.y D) = RQ := by
        rw [cfg.hstar A B hAB, cfg.hstar C D hCD]; unfold RQ ClippedConfig.r; ring
      rw [← hd, hdist_cut A B, hdist_cut C D]
      simp only [S1, G2, G3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hsc := (hsplit_cases a k).1
      dsimp only at hsc
      have hmul := congr_arg (fun t => δ a k * t) hsc
      split_ifs at hmul ⊢ <;> linarith
    have hRQ2 : RQ = S1 + 2 * G1 + 2 * G3 := by
      have hd : l1Dist (cfg.y A) (cfg.y C) + l1Dist (cfg.y B) (cfg.y D) = RQ := by
        rw [cfg.hstar A C hAC, cfg.hstar B D hBD]; unfold RQ ClippedConfig.r; ring
      rw [← hd, hdist_cut A C, hdist_cut B D]
      simp only [S1, G1, G3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hsc := (hsplit_cases a k).2.1
      dsimp only at hsc
      have hmul := congr_arg (fun t => δ a k * t) hsc
      split_ifs at hmul ⊢ <;> linarith
    have hRQ3 : RQ = S1 + 2 * G1 + 2 * G2 := by
      have hd : l1Dist (cfg.y A) (cfg.y D) + l1Dist (cfg.y B) (cfg.y C) = RQ := by
        rw [cfg.hstar A D hAD, cfg.hstar B C hBC]; unfold RQ ClippedConfig.r; ring
      rw [← hd, hdist_cut A D, hdist_cut B C]
      simp only [S1, G1, G2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hsc := (hsplit_cases a k).2.2.1
      dsimp only at hsc
      have hmul := congr_arg (fun t => δ a k * t) hsc
      split_ifs at hmul ⊢ <;> linarith
    have hG12 : G1 = G2 := by linarith
    have hG13 : G1 = G3 := by linarith
    have hLj_le_G1 : cfg.L j ≤ G1 := by
      have hj_term : cfg.L j ≤ ∑ k : Fin 12, if isG1 j k then δ j k else 0 := by
        rw [← hδ_sum j]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hpos : 0 < δ j k
        · have hA_in : A ∈ P j k := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            push_neg at hge
            have h1 : z j ⟨k.val + 2, by omega⟩ ≤ z j ((σ j).symm A) := hz_mono j hge
            have h2 : z j ((σ j).symm A) = 0 := by simp [z, hAj]
            have h3 : 0 ≤ z j ⟨k.val + 1, by omega⟩ := (cfg.hy_mem _ j).1
            unfold δ at hpos; linarith
          have hB_in : B ∈ P j k := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            push_neg at hge
            have h1 : z j ⟨k.val + 2, by omega⟩ ≤ z j ((σ j).symm B) := hz_mono j hge
            have h2 : z j ((σ j).symm B) = 0 := by simp [z, hBj]
            have h3 : 0 ≤ z j ⟨k.val + 1, by omega⟩ := (cfg.hy_mem _ j).1
            unfold δ at hpos; linarith
          have hC_out : C ∉ P j k := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            by_contra hlt
            push_neg at hlt
            have hle : ((σ j).symm C).val ≤ k.val + 1 := by omega
            have h1 : z j ((σ j).symm C) ≤ z j ⟨k.val + 1, by omega⟩ := hz_mono j hle
            have h2 : z j ((σ j).symm C) = cfg.L j := by simp [z, hCj]
            have h3 : z j ⟨k.val + 2, by omega⟩ ≤ cfg.L j := (cfg.hy_mem _ j).2
            unfold δ at hpos; linarith
          have hD_out : D ∉ P j k := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            by_contra hlt
            push_neg at hlt
            have hle : ((σ j).symm D).val ≤ k.val + 1 := by omega
            have h1 : z j ((σ j).symm D) ≤ z j ⟨k.val + 1, by omega⟩ := hz_mono j hle
            have h2 : z j ((σ j).symm D) = cfg.L j := by simp [z, hDj]
            have h3 : z j ⟨k.val + 2, by omega⟩ ≤ cfg.L j := (cfg.hy_mem _ j).2
            unfold δ at hpos; linarith
          have hg1 : isG1 j k := ⟨by simp [hA_in, hB_in], by simp [hC_out, hD_out], by simp [hA_in, hC_out]⟩
          simp [hg1]
        · have h0 : δ j k = 0 := le_antisymm (not_lt.mp hpos) (hδ_nonneg j k)
          rw [h0]; split_ifs <;> linarith
      exact le_trans hj_term (Finset.single_le_sum
        (f := fun a : Fin 7 => ∑ k : Fin 12, if isG1 a k then δ a k else 0)
        (fun a _ => Finset.sum_nonneg fun k _ => by by_cases h : isG1 a k <;> simp [h, hδ_nonneg a k])
        (Finset.mem_univ j))
    let Sedge : ℝ :=
      3 * (∑ u ∈ Q, ∑ v ∈ Qc, l1Dist (cfg.y u) (cfg.y v)) -
      (5 / 2 : ℝ) * (∑ u ∈ Q, ∑ v ∈ Q, l1Dist (cfg.y u) (cfg.y v))
    have hSedge_star : Sedge = 6 * (2 * (∑ i : Fin 15, cfg.r i) + RQ) := by
      have hQ_sum : ∑ u ∈ Q, cfg.r u = RQ := by
        simp [Q, RQ, hAB, hAC, hAD, hBC, hBD, hCD]; ring
      have hQc_sum : ∑ v ∈ Qc, cfg.r v = (∑ i : Fin 15, cfg.r i) - RQ := by
        have := Finset.sum_sdiff (Finset.subset_univ Q) (f := cfg.r)
        linarith
      have hcross : ∑ u ∈ Q, ∑ v ∈ Qc, l1Dist (cfg.y u) (cfg.y v) =
          11 * RQ + 4 * ((∑ i : Fin 15, cfg.r i) - RQ) := by
        have h1 : ∀ u ∈ Q, ∑ v ∈ Qc, l1Dist (cfg.y u) (cfg.y v) =
            11 * cfg.r u + ∑ v ∈ Qc, cfg.r v := by
          intro u hu
          have h2 : ∀ v ∈ Qc, l1Dist (cfg.y u) (cfg.y v) = cfg.r u + cfg.r v := by
            intro v hv
            have huv : u ≠ v := by
              intro h; subst h; exact (Finset.mem_sdiff.mp hv).2 hu
            exact cfg.hstar u v huv
          rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, hQc_card, nsmul_eq_mul]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          hQ_card, nsmul_eq_mul, hQ_sum, hQc_sum]
        norm_num
      have hinner : ∑ u ∈ Q, ∑ v ∈ Q, l1Dist (cfg.y u) (cfg.y v) = 6 * RQ := by
        have hself : ∀ u : Fin 15, l1Dist (cfg.y u) (cfg.y u) = 0 := fun u => by
          unfold l1Dist; simp
        simp only [Q, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, hAB, hAC, hAD, hBC, hBD, hCD, or_self, not_false_eq_true,
          hself, cfg.hstar A B hAB, cfg.hstar A C hAC, cfg.hstar A D hAD,
          cfg.hstar B A (Ne.symm hAB), cfg.hstar B C hBC, cfg.hstar B D hBD,
          cfg.hstar C A (Ne.symm hAC), cfg.hstar C B (Ne.symm hBC), cfg.hstar C D hCD,
          cfg.hstar D A (Ne.symm hAD), cfg.hstar D B (Ne.symm hBD), cfg.hstar D C (Ne.symm hCD)]
        unfold RQ ClippedConfig.r
        ring
      unfold Sedge
      rw [hcross, hinner]
      ring
    have hSedge_cuts : 24 * cfg.totalWidth + 22 * (G1 + G2 + G3) ≤ Sedge := by
      have hcut_expand : Sedge =
          ∑ a : Fin 7, ∑ k : Fin 12,
            δ a k *
              (let q : ℕ := (P a k ∩ Q).card
               let m : ℕ := (P a k \ Q).card
               3 * ((q : ℝ) * (11 - (m : ℝ)) + (4 - (q : ℝ)) * (m : ℝ)) -
               5 * (q : ℝ) * (4 - (q : ℝ))) := by
        have hcross_cut : ∑ u ∈ Q, ∑ v ∈ Qc, l1Dist (cfg.y u) (cfg.y v) =
            ∑ a : Fin 7, ∑ k : Fin 12,
              δ a k *
                (((P a k ∩ Q).card : ℝ) * (11 - ((P a k \ Q).card : ℝ)) +
                 (4 - ((P a k ∩ Q).card : ℝ)) * ((P a k \ Q).card : ℝ)) := by
          simp_rw [hdist_cut]
          rw [sum_sum_cut_swap Q Qc δ P]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hQP : (Q ∩ P a k).card = (P a k ∩ Q).card := by rw [Finset.inter_comm]
          have hQcP : (Qc ∩ P a k).card = (P a k \ Q).card := by
            congr 1; ext x; simp only [Qc, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact and_comm
          have hQs : ((Q \ P a k).card : ℝ) = 4 - ((P a k ∩ Q).card : ℝ) := by
            have h := Finset.card_sdiff_add_card_inter Q (P a k)
            rw [hQ_card, hQP] at h
            have hle : (P a k ∩ Q).card ≤ 4 := by omega
            have : (Q \ P a k).card = 4 - (P a k ∩ Q).card := by omega
            rw [this, Nat.cast_sub hle]; norm_num
          have hQcs : ((Qc \ P a k).card : ℝ) = 11 - ((P a k \ Q).card : ℝ) := by
            have h := Finset.card_sdiff_add_card_inter Qc (P a k)
            rw [hQc_card, hQcP] at h
            have hle : (P a k \ Q).card ≤ 11 := by omega
            have : (Qc \ P a k).card = 11 - (P a k \ Q).card := by omega
            rw [this, Nat.cast_sub hle]; norm_num
          rw [hQP, hQcP, hQs, hQcs]
        have hinner_cut : ∑ u ∈ Q, ∑ v ∈ Q, l1Dist (cfg.y u) (cfg.y v) =
            ∑ a : Fin 7, ∑ k : Fin 12,
              δ a k * (2 * ((P a k ∩ Q).card : ℝ) * (4 - ((P a k ∩ Q).card : ℝ))) := by
          simp_rw [hdist_cut]
          rw [sum_sum_cut_swap Q Q δ P]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hQP : (Q ∩ P a k).card = (P a k ∩ Q).card := by rw [Finset.inter_comm]
          have hQs : ((Q \ P a k).card : ℝ) = 4 - ((P a k ∩ Q).card : ℝ) := by
            have h := Finset.card_sdiff_add_card_inter Q (P a k)
            rw [hQ_card, hQP] at h
            have hle : (P a k ∩ Q).card ≤ 4 := by omega
            have : (Q \ P a k).card = 4 - (P a k ∩ Q).card := by omega
            rw [this, Nat.cast_sub hle]; norm_num
          rw [hQP, hQs]; ring
        unfold Sedge
        rw [hcross_cut, hinner_cut]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hcut_expand]
      have hW0_cut : cfg.totalWidth = ∑ a : Fin 7, ∑ k : Fin 12, δ a k := by
        unfold ClippedConfig.totalWidth
        exact Finset.sum_congr rfl fun a _ => (hδ_sum a).symm
      rw [hW0_cut]
      simp only [G1, G2, G3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
      have hsc2 := (hsplit_cases a k).2.2.2
      have hq_le : (P a k ∩ Q).card ≤ 4 := by
        calc (P a k ∩ Q).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
          _ = 4 := hQ_card
      have hqm : (P a k ∩ Q).card + (P a k \ Q).card = k.val + 2 := by
        rw [Finset.card_inter_add_card_sdiff, hP_card a k]
      have hm_le : (P a k \ Q).card ≤ 11 := by
        have hsub : P a k \ Q ⊆ Qc := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
        calc (P a k \ Q).card ≤ Qc.card := Finset.card_le_card hsub
          _ = 11 := hQc_card
      have hcoef :
          24 + 22 * ((if isG1 a k then (1 : ℝ) else 0) + (if isG2 a k then 1 else 0) + (if isG3 a k then 1 else 0)) ≤
          3 * (((P a k ∩ Q).card : ℝ) * (11 - ((P a k \ Q).card : ℝ)) +
            (4 - ((P a k ∩ Q).card : ℝ)) * ((P a k \ Q).card : ℝ)) -
          5 * ((P a k ∩ Q).card : ℝ) * (4 - ((P a k ∩ Q).card : ℝ)) := by
        rw [← hsc2]
        set q := (P a k ∩ Q).card
        set m := (P a k \ Q).card
        have hqm2 : 2 ≤ q + m ∧ q + m ≤ 13 := by omega
        have hqcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
        have hm_r : (m : ℝ) ≤ 11 := by exact_mod_cast hm_le
        have hm_lo : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rcases hqcases with hq0 | hq1 | hq2 | hq3 | hq4
        · rw [hq0]; norm_num
          have hmlo : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          linarith
        · rw [hq1]; norm_num
          have hmlo : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          linarith
        · rw [hq2]; norm_num; linarith
        · rw [hq3]; norm_num
          have hmhi : (m : ℝ) ≤ 10 := by exact_mod_cast (show m ≤ 10 by omega)
          linarith
        · rw [hq4]; norm_num
          have hmhi : (m : ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
          linarith
      have hmul := mul_le_mul_of_nonneg_left hcoef (hδ_nonneg a k)
      have hL :
          24 * δ a k + (22 * (if isG1 a k then δ a k else 0) + 22 * (if isG2 a k then δ a k else 0) +
            22 * (if isG3 a k then δ a k else 0)) =
          δ a k * (24 + 22 * ((if isG1 a k then 1 else 0) + (if isG2 a k then 1 else 0) +
            (if isG3 a k then 1 else 0))) := by
        split_ifs <;> ring
      linarith
    have hineq1 : 4 * cfg.totalWidth + 11 * cfg.L j ≤
        2 * (∑ i : Fin 15, cfg.r i) + (cfg.r A + cfg.r B + cfg.r C + cfg.r D) := by
      change 4 * cfg.totalWidth + 11 * cfg.L j ≤ 2 * (∑ i : Fin 15, cfg.r i) + RQ
      linarith
    refine ⟨hineq1, ?_⟩
    intro e he
    have hS1G_le_W0 : S1 + G1 + G2 + G3 ≤ cfg.totalWidth := by
      have hW0_cut : cfg.totalWidth = ∑ a : Fin 7, ∑ k : Fin 12, δ a k := by
        unfold ClippedConfig.totalWidth
        exact Finset.sum_congr rfl fun a _ => (hδ_sum a).symm
      rw [hW0_cut]
      simp only [S1, G1, G2, G3, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
      have hsc2 := (hsplit_cases a k).2.2.2
      have hG123 :
          (if isG1 a k then δ a k else 0) + (if isG2 a k then δ a k else 0) +
          (if isG3 a k then δ a k else 0) =
          δ a k * (if (P a k ∩ Q).card = 2 then (1 : ℝ) else 0) := by
        rw [hsc2]
        have h1 : (if isG1 a k then δ a k else 0) = δ a k * (if isG1 a k then 1 else 0) := by
          by_cases h : isG1 a k <;> simp [h]
        have h2 : (if isG2 a k then δ a k else 0) = δ a k * (if isG2 a k then 1 else 0) := by
          by_cases h : isG2 a k <;> simp [h]
        have h3 : (if isG3 a k then δ a k else 0) = δ a k * (if isG3 a k then 1 else 0) := by
          by_cases h : isG3 a k <;> simp [h]
        rw [h1, h2, h3]; ring
      have hLHS :
          ((if isS1 a k then δ a k else 0) + (if isG1 a k then δ a k else 0)) +
          (if isG2 a k then δ a k else 0) + (if isG3 a k then δ a k else 0) =
          (if isS1 a k then δ a k else 0) + δ a k * (if (P a k ∩ Q).card = 2 then (1 : ℝ) else 0) := by
        linarith [hG123]
      have hδnn := hδ_nonneg a k
      rw [hLHS]
      by_cases h2 : (P a k ∩ Q).card = 2
      · have hns1 : ¬ isS1 a k := by simp [isS1, h2]
        simp only [h2, hns1, ↓reduceIte, zero_add, mul_one, le_refl]
      · simp only [h2, ↓reduceIte, mul_zero, add_zero]
        by_cases hs1 : isS1 a k <;> simp [hs1, hδnn]
    have hG1_le_2re : G1 ≤ 2 * cfg.r e := by
      have hbox_sum : G1 ≤ coordBoxDist cfg.y e A B + coordBoxDist cfg.y e C D := by
        unfold G1 coordBoxDist
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        have hgap_le :
            (∑ k : Fin 12, if isG1 a k then δ a k else 0) ≤
            max 0 (min (cfg.y C a) (cfg.y D a) - max (cfg.y A a) (cfg.y B a)) +
            max 0 (min (cfg.y A a) (cfg.y B a) - max (cfg.y C a) (cfg.y D a)) :=
          axis_G1_le_box_gap (fun i => cfg.y i a) A B C D
        have htri :
            max 0 (min (cfg.y C a) (cfg.y D a) - max (cfg.y A a) (cfg.y B a)) +
            max 0 (min (cfg.y A a) (cfg.y B a) - max (cfg.y C a) (cfg.y D a)) ≤
            (max 0 (min (cfg.y A a) (cfg.y B a) - cfg.y e a) +
              max 0 (cfg.y e a - max (cfg.y A a) (cfg.y B a))) +
            (max 0 (min (cfg.y C a) (cfg.y D a) - cfg.y e a) +
              max 0 (cfg.y e a - max (cfg.y C a) (cfg.y D a))) := by
          have h1 : max 0 (min (cfg.y C a) (cfg.y D a) - max (cfg.y A a) (cfg.y B a)) ≤
              max 0 (cfg.y e a - max (cfg.y A a) (cfg.y B a)) +
              max 0 (min (cfg.y C a) (cfg.y D a) - cfg.y e a) := by
            apply max_le
            · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
            · linarith [le_max_right (0 : ℝ) (cfg.y e a - max (cfg.y A a) (cfg.y B a)),
                le_max_right (0 : ℝ) (min (cfg.y C a) (cfg.y D a) - cfg.y e a)]
          have h2 : max 0 (min (cfg.y A a) (cfg.y B a) - max (cfg.y C a) (cfg.y D a)) ≤
              max 0 (min (cfg.y A a) (cfg.y B a) - cfg.y e a) +
              max 0 (cfg.y e a - max (cfg.y C a) (cfg.y D a)) := by
            apply max_le
            · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
            · linarith [le_max_right (0 : ℝ) (min (cfg.y A a) (cfg.y B a) - cfg.y e a),
                le_max_right (0 : ℝ) (cfg.y e a - max (cfg.y C a) (cfg.y D a))]
          linarith
        exact le_trans hgap_le htri
      have hb1 := coordBoxDist_le_r cfg e A B hAB
      have hb2 := coordBoxDist_le_r cfg e C D hCD
      linarith
    linarith
  · exact fun a b p u hab hpu ha hb i => app_b2_shared_partner cfg a b p u hab hpu ha hb i

end Kusner7D
end
