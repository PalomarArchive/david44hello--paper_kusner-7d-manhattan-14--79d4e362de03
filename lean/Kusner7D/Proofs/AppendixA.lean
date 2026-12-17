/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-! ## Private Self-Contained Helpers for C16 (1-axis Dirichlet inequality & calculus) -/

private lemma r_ge_inv12_app (cfg : ClippedConfig) (i : Fin 15) :
    (1 : ℝ) / 12 ≤ cfg.r i ∧ cfg.r i ≤ 1 / 2 := by
  have hle : cfg.r i ≤ 1 / 2 := by unfold ClippedConfig.r; linarith [cfg.hC_nonneg i]
  refine ⟨?_, hle⟩
  have hex : ∃ c : Fin 15, cfg.C c = 0 := by
    by_contra h
    push Not at h
    have hall : cfg.ownerSet = Finset.univ := by
      ext k
      simp only [ClippedConfig.ownerSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_le_of_ne (cfg.hC_nonneg k) (Ne.symm (h k))
    have hcard : cfg.ownerSet.card = 15 := by rw [hall]; simp
    have := cfg.howners_le
    unfold ClippedConfig.ownerSet at hcard
    omega
  obtain ⟨c, hc⟩ := hex
  have hbox_le : ∀ (k u v : Fin 15), u ≠ v → coordBoxDist cfg.y k u v ≤ cfg.r k := by
    intro k u v huv
    have hr_nn : 0 ≤ cfg.r k := by
      let a : Fin 15 := ⟨(k.val + 1) % 15, by omega⟩
      let b : Fin 15 := ⟨(k.val + 2) % 15, by omega⟩
      have hab : a ≠ b := fun h => by have hv := congr_arg Fin.val h; dsimp only [a, b] at hv; omega
      have hak : a ≠ k := fun h => by have hv := congr_arg Fin.val h; dsimp only [a] at hv; omega
      have hbk : b ≠ k := fun h => by have hv := congr_arg Fin.val h; dsimp only [b] at hv; omega
      have htri : l1Dist (cfg.y a) (cfg.y b) ≤ l1Dist (cfg.y a) (cfg.y k) + l1Dist (cfg.y k) (cfg.y b) := by
        unfold l1Dist; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ax _ => by
          simpa [sub_add_sub_cancel] using abs_add_le (cfg.y a ax - cfg.y k ax) (cfg.y k ax - cfg.y b ax)
      have h1 := cfg.hstar a b hab; have h2 := cfg.hstar a k hak; have h3 := cfg.hstar k b (Ne.symm hbk)
      unfold ClippedConfig.r; linarith
    by_cases hku : k = u
    · subst hku
      have h0 : coordBoxDist cfg.y k k v = 0 := by
        unfold coordBoxDist; refine Finset.sum_eq_zero fun ax _ => ?_
        rw [max_eq_left (by linarith [min_le_left (cfg.y k ax) (cfg.y v ax)]),
          max_eq_left (by linarith [le_max_left (cfg.y k ax) (cfg.y v ax)]), add_zero]
      rw [h0]; exact hr_nn
    · by_cases hkv : k = v
      · subst hkv
        have h0 : coordBoxDist cfg.y k u k = 0 := by
          unfold coordBoxDist; refine Finset.sum_eq_zero fun ax _ => ?_
          rw [max_eq_left (by linarith [min_le_right (cfg.y u ax) (cfg.y k ax)]),
            max_eq_left (by linarith [le_max_right (cfg.y u ax) (cfg.y k ax)]), add_zero]
        rw [h0]; exact hr_nn
      · have h2 : 2 * coordBoxDist cfg.y k u v =
            l1Dist (cfg.y k) (cfg.y u) + l1Dist (cfg.y k) (cfg.y v) - l1Dist (cfg.y u) (cfg.y v) := by
          unfold coordBoxDist l1Dist
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ax _ => ?_
          set yk := cfg.y k ax; set yu := cfg.y u ax; set yv := cfg.y v ax
          rcases le_total yu yv with h | h
          · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
            rcases le_total yk yu with h1 | h1
            · rw [max_eq_right (sub_nonneg.mpr h1), max_eq_left (by linarith),
                abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (by linarith)]; ring
            · rcases le_total yk yv with h2 | h2
              · rw [max_eq_left (by linarith), max_eq_left (by linarith),
                  abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]; ring
              · rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr h2),
                  abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr h2)]; ring
          · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
            rcases le_total yk yv with h1 | h1
            · rw [max_eq_right (sub_nonneg.mpr h1), max_eq_left (by linarith),
                abs_of_nonpos (by linarith), abs_of_nonpos (sub_nonpos.mpr h1)]; ring
            · rcases le_total yk yu with h2 | h2
              · rw [max_eq_left (by linarith), max_eq_left (by linarith),
                  abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonneg (sub_nonneg.mpr h1)]; ring
              · rw [max_eq_left (by linarith), max_eq_right (sub_nonneg.mpr h2),
                  abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (by linarith)]; ring
        have h1 := cfg.hstar k u hku; have h2' := cfg.hstar k v hkv; have h3 := cfg.hstar u v huv
        unfold ClippedConfig.r; linarith
  by_cases hic : i = c
  · subst hic; unfold ClippedConfig.r; rw [hc]; norm_num
  · have hdist := cfg.hstar i c hic
    have hsum : l1Dist (cfg.y i) (cfg.y c) ≤ 7 * cfg.r i := by
      unfold l1Dist
      calc ∑ ax : Fin 7, |cfg.y i ax - cfg.y c ax|
          ≤ ∑ _ax : Fin 7, cfg.r i := by
            refine Finset.sum_le_sum fun ax _ => ?_
            obtain ⟨u₁, v₁, h1, hu1, hv1⟩ := cfg.hlow_two ax
            obtain ⟨u₂, v₂, h2, hu2, hv2⟩ := cfg.hhigh_two ax
            have hy1 : cfg.y i ax ≤ cfg.r i := by
              have hb := hbox_le i u₁ v₁ h1
              have hs := Finset.single_le_sum
                (f := fun b => max 0 (min (cfg.y u₁ b) (cfg.y v₁ b) - cfg.y i b) +
                               max 0 (cfg.y i b - max (cfg.y u₁ b) (cfg.y v₁ b)))
                (fun b _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ ax)
              rw [hu1, hv1, min_self, max_self, sub_zero, max_eq_right (cfg.hy_mem i ax).1] at hs
              unfold coordBoxDist at hb; linarith [le_max_left (0 : ℝ) (0 - cfg.y i ax)]
            have hy2 : cfg.L ax - cfg.y i ax ≤ cfg.r i := by
              have hb := hbox_le i u₂ v₂ h2
              have hs := Finset.single_le_sum
                (f := fun b => max 0 (min (cfg.y u₂ b) (cfg.y v₂ b) - cfg.y i b) +
                               max 0 (cfg.y i b - max (cfg.y u₂ b) (cfg.y v₂ b)))
                (fun b _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ ax)
              rw [hu2, hv2, min_self, max_self, max_eq_right (sub_nonneg.mpr (cfg.hy_mem i ax).2)] at hs
              unfold coordBoxDist at hb; linarith [le_max_left (0 : ℝ) (cfg.y i ax - cfg.L ax)]
            have hi := cfg.hy_mem i ax; have hc' := cfg.hy_mem c ax
            rw [abs_le]; constructor <;> linarith
        _ = 7 * cfg.r i := by norm_num
    unfold ClippedConfig.r at *; rw [hc] at hdist; linarith

private lemma mu_pos_app (cfg : ClippedConfig) (i : Fin 15) : 2 ≤ cfg.mu i := by
  obtain ⟨hlo, hhi⟩ := r_ge_inv12_app cfg i
  have hrpos : 0 < cfg.r i := by linarith
  unfold ClippedConfig.mu
  rw [le_inv_comm₀ (by norm_num) hrpos]; linarith

private lemma totalMass_pos_app (cfg : ClippedConfig) : 0 < cfg.totalMass := by
  have h : (30 : ℝ) ≤ cfg.totalMass := by
    calc (30 : ℝ) = ∑ _ : Fin 15, (2 : ℝ) := by norm_num
      _ ≤ ∑ i : Fin 15, cfg.mu i := Finset.sum_le_sum fun i _ => mu_pos_app cfg i
  linarith

private lemma ord_gap_nonneg_sum (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) :
    (∀ k : Fin 12, 0 ≤ ord.gap a k) ∧ ∑ k : Fin 12, ord.gap a k = cfg.L a := by
  constructor
  · intro k
    exact sub_nonneg.mpr (ord.hmono a (Fin.mk_le_mk.mpr (by omega)))
  · have haux : ∀ (m : ℕ) (hm : m ≤ 12),
        ∑ k : Fin 12, (if k.val < m then ord.gap a k else 0) =
          cfg.y (ord.perm a ⟨m + 1, by omega⟩) a - cfg.y (ord.perm a ⟨1, by omega⟩) a := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        let km : Fin 12 := ⟨m, by omega⟩
        have hdiff :
            (∑ k : Fin 12, if k.val < m + 1 then ord.gap a k else 0) -
            (∑ k : Fin 12, if k.val < m then ord.gap a k else 0) = ord.gap a km := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single km]
          · simp [km]
          · intro k _ hne
            have hk : k.val ≠ m := fun h => hne (Fin.ext h)
            by_cases h1 : k.val < m
            · have h2 : k.val < m + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ (k.val < m + 1) := by omega
              simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hgap : ord.gap a km =
            cfg.y (ord.perm a ⟨m + 1 + 1, by omega⟩) a - cfg.y (ord.perm a ⟨m + 1, by omega⟩) a := rfl
        linarith [hdiff, hgap, ih']
    have h12 := haux 12 (le_refl 12)
    have hall : ∀ k : Fin 12, k.val < 12 := fun k => k.isLt
    simp only [hall, ↓reduceIte] at h12
    have h13 : (⟨12 + 1, by omega⟩ : Fin 15) = idx13_15 := Fin.ext rfl
    have h1 : (⟨1, by omega⟩ : Fin 15) = idx1_15 := Fin.ext rfl
    rw [h13, h1, ord.hhigh13 a, ord.hlow1 a, sub_zero] at h12
    exact h12

private lemma ord_abs_sub_eq_cut_sum (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (a : Fin 7) (i j : Fin 15) :
    |cfg.y i a - cfg.y j a| =
      ∑ k : Fin 12, ord.gap a k * (if (i ∈ ord.prefixSet a k) ≠ (j ∈ ord.prefixSet a k) then (1 : ℝ) else 0) := by
  let z (p : Fin 15) : ℝ := cfg.y (ord.perm a p) a
  have hz : Monotone z := ord.hmono a
  have hz0 : z ⟨0, by omega⟩ = z ⟨1, by omega⟩ := by
    have h0 : (⟨0, by omega⟩ : Fin 15) = idx0_15 := Fin.ext rfl
    have h1 : (⟨1, by omega⟩ : Fin 15) = idx1_15 := Fin.ext rfl
    dsimp only [z]; rw [h0, h1, ord.hlow0 a, ord.hlow1 a]
  have hz14 : z ⟨13, by omega⟩ = z ⟨14, by omega⟩ := by
    have h13 : (⟨13, by omega⟩ : Fin 15) = idx13_15 := Fin.ext rfl
    have h14 : (⟨14, by omega⟩ : Fin 15) = idx14_15 := Fin.ext rfl
    dsimp only [z]; rw [h13, h14, ord.hhigh13 a, ord.hhigh14 a]
  have htel : ∀ (m : ℕ) (hm : m ≤ 14),
      z ⟨m, by omega⟩ - z ⟨0, by omega⟩ =
        ∑ k : Fin 12, ord.gap a k * (if k.val + 2 ≤ m then (1 : ℝ) else 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [sub_self]; symm
      refine Finset.sum_eq_zero fun k _ => by
        have h0 : ¬ (k.val + 2 ≤ 0) := by omega
        simp [h0]
    | succ m ih =>
      have ih' := ih (by omega)
      by_cases hm0 : m = 0
      · subst hm0; rw [← hz0, sub_self]; symm
        refine Finset.sum_eq_zero fun k _ => by
          have h1 : ¬ (k.val + 2 ≤ 1) := by omega
          simp [h1]
      · by_cases hm13 : m = 13
        · subst hm13; rw [← hz14]
          have hstep : ∀ k : Fin 12, (k.val + 2 ≤ 14) ↔ (k.val + 2 ≤ 13) := fun k => by omega
          simp_rw [hstep]; exact ih'
        · let k₀ : Fin 12 := ⟨m - 1, by omega⟩
          have hdiff :
              (∑ k : Fin 12, ord.gap a k * (if k.val + 2 ≤ m + 1 then (1 : ℝ) else 0)) -
              (∑ k : Fin 12, ord.gap a k * (if k.val + 2 ≤ m then (1 : ℝ) else 0)) =
              z ⟨m + 1, by omega⟩ - z ⟨m, by omega⟩ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
            · simp only [k₀, AxisOrdering.gap, cutRightPos, cutLeftPos, z]
              have h1 : m - 1 + 2 ≤ m + 1 := by omega
              have h2 : ¬ (m - 1 + 2 ≤ m) := by omega
              simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, sub_zero]
              have hi1 : (⟨m - 1 + 2, by omega⟩ : Fin 15) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hi2 : (⟨m - 1 + 1, by omega⟩ : Fin 15) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi1, hi2]
            · intro k _ hne
              have hk : k.val ≠ m - 1 := fun h => hne (Fin.ext h)
              by_cases h1 : k.val + 2 ≤ m
              · have h2 : k.val + 2 ≤ m + 1 := by omega
                simp [h1, h2]
              · have h2 : ¬ (k.val + 2 ≤ m + 1) := by omega
                simp [h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
  let pi := (ord.perm a).symm i
  let pj := (ord.perm a).symm j
  have hzi : z pi = cfg.y i a := by simp [z, pi]
  have hzj : z pj = cfg.y j a := by simp [z, pj]
  rw [← hzi, ← hzj]
  have hsub : ∀ p q : Fin 15, p ≤ q →
      z q - z p = ∑ k : Fin 12, ord.gap a k * (if p.val < k.val + 2 ∧ k.val + 2 ≤ q.val then (1 : ℝ) else 0) := by
    intro p q hpq
    have h1 := htel p.val (by omega)
    have h2 := htel q.val (by omega)
    have h3 : z q - z p = (z ⟨q.val, by omega⟩ - z ⟨0, by omega⟩) - (z ⟨p.val, by omega⟩ - z ⟨0, by omega⟩) := by simp
    rw [h3, h2, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : p.val ≤ q.val := hpq
    by_cases ha : k.val + 2 ≤ p.val
    · have hb : k.val + 2 ≤ q.val := by omega
      have hc : ¬ (p.val < k.val + 2 ∧ k.val + 2 ≤ q.val) := by omega
      simp [ha, hb, hc]
    · by_cases hb : k.val + 2 ≤ q.val
      · have hc : p.val < k.val + 2 ∧ k.val + 2 ≤ q.val := by omega
        simp [ha, hb, hc]
      · have hc : ¬ (p.val < k.val + 2 ∧ k.val + 2 ≤ q.val) := by omega
        simp [ha, hb, hc]
  rcases le_total pi pj with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.mpr (hz hpq)), neg_sub, hsub pi pj hpq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : (pi.val < k.val + 2 ∧ k.val + 2 ≤ pj.val) ↔
        ((i ∈ ord.prefixSet a k) ≠ (j ∈ ord.prefixSet a k)) := by
      simp only [AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      change (pi.val < k.val + 2 ∧ k.val + 2 ≤ pj.val) ↔ ((pi.val < k.val + 2) ≠ (pj.val < k.val + 2))
      have : pi.val ≤ pj.val := hpq
      by_cases h1 : pi.val < k.val + 2 <;> by_cases h2 : pj.val < k.val + 2 <;> simp [h1, h2] <;> omega
    simp [hiff]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hz hqp)), hsub pj pi hqp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : (pj.val < k.val + 2 ∧ k.val + 2 ≤ pi.val) ↔
        ((i ∈ ord.prefixSet a k) ≠ (j ∈ ord.prefixSet a k)) := by
      simp only [AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      change (pj.val < k.val + 2 ∧ k.val + 2 ≤ pi.val) ↔ ((pi.val < k.val + 2) ≠ (pj.val < k.val + 2))
      have : pj.val ≤ pi.val := hqp
      by_cases h1 : pi.val < k.val + 2 <;> by_cases h2 : pj.val < k.val + 2 <;> simp [h1, h2] <;> omega
    simp [hiff]

private lemma ord_step_partition (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) :
    (∀ j : Fin 13, ∀ i : Fin 15, i ∈ ord.stepSet a j ↔ ord.stepOf a i = j) ∧
    (∀ j : Fin 13, 0 < ord.stepMass a j) ∧
    (∀ k : Fin 12,
      ∑ i ∈ ord.prefixSet a k, cfg.mu i =
        ∑ j : Fin 13, if j.val ≤ k.val then ord.stepMass a j else 0) ∧
    (∑ j : Fin 13, ord.stepMass a j = cfg.totalMass) := by
  have hiff : ∀ j : Fin 13, ∀ i : Fin 15, i ∈ ord.stepSet a j ↔ ord.stepOf a i = j := by
    intro j i
    unfold AxisOrdering.stepSet AxisOrdering.stepOf
    dsimp only
    have hp : ord.perm a ((ord.perm a).symm i) = i := (ord.perm a).apply_symm_apply i
    have hinj : ∀ q : Fin 15, i = ord.perm a q ↔ ((ord.perm a).symm i).val = q.val := fun q => by
      constructor
      · intro h; have := (ord.perm a).injective (hp.trans h); exact congr_arg Fin.val this
      · intro h; rw [← hp]; congr 1; exact Fin.ext h
    have hp_lt : ((ord.perm a).symm i).val < 15 := ((ord.perm a).symm i).isLt
    have hj_lt : j.val < 13 := j.isLt
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, hinj, Fin.ext_iff,
      idx0_15, idx1_15, idx13_15, idx14_15, idx0_13, idx12_13] <;> omega
  have hpos : ∀ j : Fin 13, 0 < ord.stepMass a j := by
    intro j
    unfold AxisOrdering.stepMass
    have hne : (ord.stepSet a j).Nonempty := by
      unfold AxisOrdering.stepSet
      split_ifs <;> simp
    rcases hne with ⟨i, hi⟩
    have hge2 : 2 ≤ cfg.mu i := mu_pos_app cfg i
    have hle := Finset.single_le_sum (fun x _ => le_trans (by norm_num) (mu_pos_app cfg x)) hi
    linarith
  have hpref : ∀ k : Fin 12,
      ∑ i ∈ ord.prefixSet a k, cfg.mu i =
        ∑ j : Fin 13, if j.val ≤ k.val then ord.stepMass a j else 0 := by
    intro k
    have hmem_iff : ∀ i : Fin 15, i ∈ ord.prefixSet a k ↔ (ord.stepOf a i).val ≤ k.val := by
      intro i
      simp only [AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, AxisOrdering.stepOf]
      have hp_lt : ((ord.perm a).symm i).val < 15 := ((ord.perm a).symm i).isLt
      have hk_lt : k.val < 12 := k.isLt
      split_ifs <;> simp only [idx0_13, idx12_13] <;> omega
    calc ∑ i ∈ ord.prefixSet a k, cfg.mu i
        = ∑ i : Fin 15, if (ord.stepOf a i).val ≤ k.val then cfg.mu i else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp [hmem_iff]
      _ = ∑ j : Fin 13, ∑ i ∈ Finset.univ.filter (fun i => ord.stepOf a i = j),
            if (ord.stepOf a i).val ≤ k.val then cfg.mu i else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := ord.stepOf a) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ j : Fin 13, if j.val ≤ k.val then ord.stepMass a j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfilt : Finset.univ.filter (fun i : Fin 15 => ord.stepOf a i = j) = ord.stepSet a j := by
            ext i; simp [hiff]
          rw [hfilt]
          by_cases hjk : j.val ≤ k.val
          · simp only [hjk, ↓reduceIte, AxisOrdering.stepMass]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij := (hiff j i).mp hi
            simp [hij, hjk]
          · simp only [hjk, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij := (hiff j i).mp hi
            simp [hij, hjk]
  have htot : ∑ j : Fin 13, ord.stepMass a j = cfg.totalMass := by
    calc ∑ j : Fin 13, ord.stepMass a j
        = ∑ j : Fin 13, ∑ i ∈ Finset.univ.filter (fun i => ord.stepOf a i = j), cfg.mu i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold AxisOrdering.stepMass
          congr 1; ext i; simp [hiff]
      _ = ∑ i : Fin 15, cfg.mu i :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  exact ⟨hiff, hpos, hpref, htot⟩

private lemma cut_sq_eq_pair_sum (w : Fin 15 → ℝ) (hzero : ∑ i : Fin 15, w i = 0)
    (P : Finset (Fin 15)) :
    (∑ i ∈ P, w i) ^ 2 =
      -(1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15,
        w i * w j * (if (i ∈ P) ≠ (j ∈ P) then (1 : ℝ) else 0) := by
  set S := ∑ i ∈ P, w i
  have hcomp : ∑ j ∈ Finset.univ \ P, w j = -S := by
    have := Finset.sum_sdiff (Finset.subset_univ P) (f := w)
    linarith [hzero]
  have hinner : ∀ i : Fin 15,
      (∑ j : Fin 15, w i * w j * (if (i ∈ P) ≠ (j ∈ P) then (1 : ℝ) else 0)) =
      w i * (if i ∈ P then -S else S) := by
    intro i
    by_cases hi : i ∈ P
    · simp only [hi, ↓reduceIte]
      have h1 : ∀ j : Fin 15, ((True) ≠ (j ∈ P)) ↔ (j ∉ P) := fun j => by
        by_cases hj : j ∈ P <;> simp [hj]
      simp_rw [h1]
      have hfilt : Finset.univ.filter (fun j : Fin 15 => j ∉ P) = Finset.univ \ P := by ext j; simp
      calc ∑ j : Fin 15, w i * w j * (if j ∉ P then (1 : ℝ) else 0)
          = ∑ j : Fin 15, if j ∉ P then w i * w j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin 15 => j ∉ P), w i * w j := by rw [Finset.sum_filter]
        _ = w i * (-S) := by rw [hfilt, ← Finset.mul_sum, hcomp]
    · simp only [hi, ↓reduceIte]
      have h1 : ∀ j : Fin 15, ((False) ≠ (j ∈ P)) ↔ (j ∈ P) := fun j => by
        by_cases hj : j ∈ P <;> simp [hj]
      simp_rw [h1]
      have hfilt : Finset.univ.filter (fun j : Fin 15 => j ∈ P) = P := by ext j; simp
      calc ∑ j : Fin 15, w i * w j * (if j ∈ P then (1 : ℝ) else 0)
          = ∑ j : Fin 15, if j ∈ P then w i * w j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin 15 => j ∈ P), w i * w j := by rw [Finset.sum_filter]
        _ = w i * S := by rw [hfilt, ← Finset.mul_sum]
  have hsep : ∑ i : Fin 15, ∑ j : Fin 15,
      w i * w j * (if (i ∈ P) ≠ (j ∈ P) then (1 : ℝ) else 0) = 2 * S * (-S) := by
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 15))
      (fun i => i ∈ P) (fun i => w i * (if i ∈ P then -S else S))).symm
    rw [hsplit]
    have hp1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ P), w i * (if i ∈ P then -S else S) = S * (-S) := by
      have hfilt : Finset.univ.filter (fun i : Fin 15 => i ∈ P) = P := by ext i; simp
      rw [hfilt]
      calc ∑ i ∈ P, w i * (if i ∈ P then -S else S)
          = ∑ i ∈ P, w i * (-S) := Finset.sum_congr rfl fun i hi => by simp [hi]
        _ = S * (-S) := by rw [← Finset.sum_mul]
    have hp2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ P), w i * (if i ∈ P then -S else S) = (-S) * S := by
      have hfilt : Finset.univ.filter (fun i : Fin 15 => i ∉ P) = Finset.univ \ P := by ext i; simp
      rw [hfilt]
      calc ∑ i ∈ Finset.univ \ P, w i * (if i ∈ P then -S else S)
          = ∑ i ∈ Finset.univ \ P, w i * S :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = (-S) * S := by rw [← Finset.sum_mul, hcomp]
    rw [hp1, hp2]; ring
  rw [hsep]; ring

private lemma quad_isom_swap (cfg : ClippedConfig) (ord : AxisOrdering cfg) (w : Fin 15 → ℝ) :
    (∑ b : Fin 7, ∑ k : Fin 12,
      ord.gap b k * (-(1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15,
        w i * w j * (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0))) =
    -(1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15, w i * w j * l1Dist (cfg.y i) (cfg.y j) := by
  simp_rw [Finset.mul_sum]
  calc ∑ b : Fin 7, ∑ k : Fin 12, ∑ i : Fin 15, ∑ j : Fin 15,
        ord.gap b k * (-(1 / 2 : ℝ) * (w i * w j *
          (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0)))
      = ∑ b : Fin 7, ∑ i : Fin 15, ∑ k : Fin 12, ∑ j : Fin 15,
          ord.gap b k * (-(1 / 2 : ℝ) * (w i * w j *
            (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ i : Fin 15, ∑ b : Fin 7, ∑ k : Fin 12, ∑ j : Fin 15,
          ord.gap b k * (-(1 / 2 : ℝ) * (w i * w j *
            (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0))) :=
        Finset.sum_comm
    _ = ∑ i : Fin 15, ∑ j : Fin 15, ∑ b : Fin 7, ∑ k : Fin 12,
          ord.gap b k * (-(1 / 2 : ℝ) * (w i * w j *
            (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        trans ∑ b : Fin 7, ∑ j : Fin 15, ∑ k : Fin 12,
            ord.gap b k * (-(1 / 2 : ℝ) * (w i * w j *
              (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0)))
        · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ i : Fin 15, ∑ j : Fin 15, -(1 / 2 : ℝ) * (w i * w j * l1Dist (cfg.y i) (cfg.y j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold l1Dist
        simp_rw [ord_abs_sub_eq_cut_sum cfg ord _ i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

private lemma quad_isometry_app (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (f : Fin 15 → ℝ) (hzero_mean : ∑ i : Fin 15, cfg.mu i * f i = 0) :
    ∑ b : Fin 7, ∑ k : Fin 12, ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * f i) ^ 2 =
      ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
  have hsq_pair : ∀ (b : Fin 7) (k : Fin 12),
      (∑ i ∈ ord.prefixSet b k, cfg.mu i * f i) ^ 2 =
      -(1 / 2 : ℝ) * ∑ i : Fin 15, ∑ j : Fin 15,
        (cfg.mu i * f i) * (cfg.mu j * f j) *
          (if (i ∈ ord.prefixSet b k) ≠ (j ∈ ord.prefixSet b k) then (1 : ℝ) else 0) :=
    fun b k => cut_sq_eq_pair_sum (fun i => cfg.mu i * f i) hzero_mean (ord.prefixSet b k)
  simp_rw [hsq_pair]
  rw [quad_isom_swap cfg ord (fun i => cfg.mu i * f i)]
  have hpair : ∀ i j : Fin 15,
      (cfg.mu i * f i) * (cfg.mu j * f j) * l1Dist (cfg.y i) (cfg.y j) =
      if i = j then 0 else cfg.mu j * f i * f j + cfg.mu i * f i * f j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [l1Dist]
    · simp only [hij, ↓reduceIte, cfg.hstar i j hij]
      have hri : cfg.r i ≠ 0 := by linarith [(r_ge_inv12_app cfg i).1]
      have hrj : cfg.r j ≠ 0 := by linarith [(r_ge_inv12_app cfg j).1]
      change (cfg.r i)⁻¹ * f i * ((cfg.r j)⁻¹ * f j) * (cfg.r i + cfg.r j) =
        (cfg.r j)⁻¹ * f i * f j + (cfg.r i)⁻¹ * f i * f j
      field_simp [hri, hrj]
  simp_rw [hpair]
  have hsum_ij :
      (∑ i : Fin 15, ∑ j : Fin 15,
        if i = j then (0 : ℝ) else cfg.mu j * f i * f j + cfg.mu i * f i * f j) =
      -2 * ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
    have h1 : ∀ i : Fin 15,
        (∑ j : Fin 15, if i = j then (0 : ℝ) else cfg.mu j * f i * f j + cfg.mu i * f i * f j) =
        (∑ j : Fin 15, (cfg.mu j * f i * f j + cfg.mu i * f i * f j)) - 2 * cfg.mu i * (f i) ^ 2 := by
      intro i
      have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 15))
        (fun j => cfg.mu j * f i * f j + cfg.mu i * f i * f j) (Finset.mem_univ i)
      have hs' : (∑ j : Fin 15, if i = j then (0 : ℝ) else cfg.mu j * f i * f j + cfg.mu i * f i * f j) =
          ∑ j ∈ Finset.univ.erase i, (cfg.mu j * f i * f j + cfg.mu i * f i * f j) := by
        have hfilt : Finset.univ.filter (fun j : Fin 15 => ¬ i = j) = Finset.univ.erase i := by
          ext j; simp [eq_comm]
        have hif : ∀ j : Fin 15,
            (if i = j then (0 : ℝ) else cfg.mu j * f i * f j + cfg.mu i * f i * f j) =
            if ¬ i = j then cfg.mu j * f i * f j + cfg.mu i * f i * f j else 0 := by
          intro j; by_cases h : i = j <;> simp [h]
        simp_rw [hif, ← Finset.sum_filter, hfilt]
      rw [hs']; linarith [hs]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
    have hzero1 : ∑ i : Fin 15, ∑ j : Fin 15, (cfg.mu j * f i * f j + cfg.mu i * f i * f j) = 0 := by
      simp_rw [Finset.sum_add_distrib]
      have ha : ∑ i : Fin 15, ∑ j : Fin 15, cfg.mu j * f i * f j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ∑ j : Fin 15, cfg.mu j * f i * f j = f i * ∑ j : Fin 15, cfg.mu j * f j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hzero_mean, mul_zero]
      have hb : ∑ i : Fin 15, ∑ j : Fin 15, cfg.mu i * f i * f j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ∑ i : Fin 15, cfg.mu i * f i * f j = f j * ∑ i : Fin 15, cfg.mu i * f i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hzero_mean, mul_zero]
      linarith
    have h2 : ∑ i : Fin 15, 2 * cfg.mu i * (f i) ^ 2 = 2 * ∑ i : Fin 15, cfg.mu i * (f i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hsum_ij]; ring

private lemma extHeight_tel (φ : Fin 12 → ℝ) : ∀ (m : ℕ), m ≤ 13 →
    ∑ j : Fin 13, (if j.val < m then extHeight φ j.val - extHeight φ (j.val - 1) else 0) =
      extHeight φ ((m : ℤ) - 1) := by
  intro m
  induction m with
  | zero => intro _; simp [extHeight]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    let jm : Fin 13 := ⟨m, by omega⟩
    have hdiff :
        (∑ j : Fin 13, if j.val < m + 1 then extHeight φ j.val - extHeight φ (j.val - 1) else 0) -
        (∑ j : Fin 13, if j.val < m then extHeight φ j.val - extHeight φ (j.val - 1) else 0) =
        extHeight φ m - extHeight φ ((m : ℤ) - 1) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jm]
      · simp [jm]
      · intro j _ hne
        have hj : j.val ≠ m := fun h => hne (Fin.ext h)
        by_cases h1 : j.val < m
        · have h2 : j.val < m + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ (j.val < m + 1) := by omega
          simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hcast]; linarith

private lemma axis_testVec_identities (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (a : Fin 7) (φ : Fin 12 → ℝ) :
    (∑ i : Fin 15, cfg.mu i * ord.axisTestVec a φ i = 0) ∧
    (∀ k : Fin 12, ∑ i ∈ ord.prefixSet a k, cfg.mu i * ord.axisTestVec a φ i = φ k) ∧
    (∑ i : Fin 15, cfg.mu i * (ord.axisTestVec a φ i) ^ 2 =
      ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j) := by
  let f := ord.axisTestVec a φ
  obtain ⟨hiff, hstep_pos, _, _⟩ := ord_step_partition cfg ord a
  have hstep_sum : ∀ j : Fin 13,
      ∑ i ∈ ord.stepSet a j, cfg.mu i * f i = extHeight φ j.val - extHeight φ (j.val - 1) := by
    intro j
    have hconst : ∀ i ∈ ord.stepSet a j,
        cfg.mu i * f i = cfg.mu i * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) := by
      intro i hi
      simp only [f, AxisOrdering.axisTestVec, (hiff j i).mp hi]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    change ord.stepMass a j * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) = _
    exact mul_div_cancel₀ _ (ne_of_gt (hstep_pos j))
  have hstep_sq : ∀ j : Fin 13,
      ∑ i ∈ ord.stepSet a j, cfg.mu i * (f i) ^ 2 =
        (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j := by
    intro j
    have hconst : ∀ i ∈ ord.stepSet a j,
        cfg.mu i * (f i) ^ 2 = cfg.mu i * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) ^ 2 := by
      intro i hi
      simp only [f, AxisOrdering.axisTestVec, (hiff j i).mp hi]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    change ord.stepMass a j * ((extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j) ^ 2 = _
    have hne := ne_of_gt (hstep_pos j)
    field_simp [hne]
  have hfilt : ∀ j : Fin 13, Finset.univ.filter (fun i : Fin 15 => ord.stepOf a i = j) = ord.stepSet a j := by
    intro j; ext i; simp [hiff]
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ i : Fin 15, cfg.mu i * f i
        = ∑ j : Fin 13, ∑ i ∈ Finset.univ.filter (fun i => ord.stepOf a i = j), cfg.mu i * f i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := ord.stepOf a) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hfilt j]; exact hstep_sum j
      _ = 0 := by
          have h13 := extHeight_tel φ 13 (le_refl 13)
          have hall : ∀ j : Fin 13, j.val < 13 := fun j => j.isLt
          simp only [hall, ↓reduceIte] at h13
          rw [h13]; simp [extHeight]
  · intro k
    have hmem_iff : ∀ i : Fin 15, i ∈ ord.prefixSet a k ↔ (ord.stepOf a i).val ≤ k.val := by
      intro i
      simp only [AxisOrdering.prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, AxisOrdering.stepOf]
      have hp_lt : ((ord.perm a).symm i).val < 15 := ((ord.perm a).symm i).isLt
      have hk_lt : k.val < 12 := k.isLt
      split_ifs <;> simp only [idx0_13, idx12_13] <;> omega
    calc ∑ i ∈ ord.prefixSet a k, cfg.mu i * f i
        = ∑ i : Fin 15, if (ord.stepOf a i).val ≤ k.val then cfg.mu i * f i else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp [hmem_iff]
      _ = ∑ j : Fin 13, ∑ i ∈ Finset.univ.filter (fun i => ord.stepOf a i = j),
            if (ord.stepOf a i).val ≤ k.val then cfg.mu i * f i else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := ord.stepOf a) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ j : Fin 13, if j.val < k.val + 1 then extHeight φ j.val - extHeight φ (j.val - 1) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfilt j]
          have hlt_iff : j.val < k.val + 1 ↔ j.val ≤ k.val := by omega
          by_cases hjk : j.val ≤ k.val
          · simp only [hlt_iff.mpr hjk, ↓reduceIte]
            rw [← hstep_sum j]
            refine Finset.sum_congr rfl fun i hi => by simp [(hiff j i).mp hi, hjk]
          · simp only [show ¬ (j.val < k.val + 1) by omega, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi => by simp [(hiff j i).mp hi, hjk]
      _ = extHeight φ ((k.val + 1 : ℕ) - 1) := extHeight_tel φ (k.val + 1) (by omega)
      _ = φ k := by
          have hkcast : (((k.val + 1 : ℕ) : ℤ) - 1) = (k.val : ℤ) := by omega
          rw [hkcast]; unfold extHeight
          have hk : (0 : ℤ) ≤ (k.val : ℤ) ∧ (k.val : ℤ) < 12 := ⟨by omega, by omega⟩
          simp only [hk, and_self, ↓reduceDIte]
          exact congr_arg φ (Fin.ext (by simp))
  · calc ∑ i : Fin 15, cfg.mu i * (f i) ^ 2
        = ∑ j : Fin 13, ∑ i ∈ Finset.univ.filter (fun i => ord.stepOf a i = j), cfg.mu i * (f i) ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := ord.stepOf a) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hfilt j]; exact hstep_sq j

private lemma axis_dirichlet_le (cfg : ClippedConfig) (ord : AxisOrdering cfg)
    (a : Fin 7) (φ : Fin 12 → ℝ) :
    ∑ k : Fin 12, ord.gap a k * (φ k) ^ 2 ≤
      ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j := by
  obtain ⟨hzero_mean, hpref_eq, hsq_eq⟩ := axis_testVec_identities cfg ord a φ
  calc ∑ k : Fin 12, ord.gap a k * (φ k) ^ 2
      = ∑ k : Fin 12, ord.gap a k * (∑ i ∈ ord.prefixSet a k, cfg.mu i * ord.axisTestVec a φ i) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [hpref_eq k]
    _ ≤ ∑ b : Fin 7, ∑ k : Fin 12, ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec a φ i) ^ 2 :=
        Finset.single_le_sum
          (f := fun b : Fin 7 => ∑ k : Fin 12, ord.gap b k * (∑ i ∈ ord.prefixSet b k, cfg.mu i * ord.axisTestVec a φ i) ^ 2)
          (fun b _ => Finset.sum_nonneg fun k _ => mul_nonneg ((ord_gap_nonneg_sum cfg ord b).1 k) (sq_nonneg _))
          (Finset.mem_univ a)
    _ = ∑ i : Fin 15, cfg.mu i * (ord.axisTestVec a φ i) ^ 2 :=
        quad_isometry_app cfg ord (ord.axisTestVec a φ) hzero_mean
    _ = ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j :=
        hsq_eq

private lemma hybridAntideriv_hasDerivAt {T lam s : ℝ}
    (hT : 0 < T) (hlam0 : 0 ≤ lam) (hlam : lam < T / 4)
    (hs : |s - T / 2| < (T / 2) * Real.sqrt (1 - 4 * lam / T)) :
    let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
    HasDerivAt (hybridAntideriv T c)
      ((1 - 2 * s / T) ^ 2 / (4 * (cutWeight T s - lam))) s := by
  intro c
  have hrad_pos : 0 < 1 - 4 * lam / T := by
    have : 4 * lam / T < 1 := by rw [div_lt_one hT]; linarith
    linarith
  have hc_pos : 0 < c := mul_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)
  have hc_sq : c ^ 2 = T ^ 2 / 4 - lam * T := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    field_simp [ne_of_gt hT]; ring
  have hplus_pos : 0 < c + (s - T / 2) := by dsimp only [c]; linarith [(abs_lt.mp hs).1]
  have hminus_pos : 0 < c - (s - T / 2) := by dsimp only [c]; linarith [(abs_lt.mp hs).2]
  have hden_pos : 0 < cutWeight T s - lam := by
    have hprod : 0 < (c + (s - T / 2)) * (c - (s - T / 2)) := mul_pos hplus_pos hminus_pos
    have hid : (c + (s - T / 2)) * (c - (s - T / 2)) = T * (cutWeight T s - lam) := by
      unfold cutWeight
      have h1 : (c + (s - T / 2)) * (c - (s - T / 2)) = c ^ 2 - (s - T / 2) ^ 2 := by ring
      rw [h1, hc_sq]
      field_simp [ne_of_gt hT]; ring
    nlinarith
  have h1 : HasDerivAt (fun x => c + (x - T / 2)) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (T / 2) |>.const_add c
  have h2 : HasDerivAt (fun x => c - (x - T / 2)) (-1) s := by
    simpa using ((hasDerivAt_id s).sub_const (T / 2)).const_sub c
  have hdiv : HasDerivAt (fun x => (c + (x - T / 2)) / (c - (x - T / 2)))
      ((1 * (c - (s - T / 2)) - (c + (s - T / 2)) * (-1)) / (c - (s - T / 2)) ^ 2) s :=
    h1.div h2 (ne_of_gt hminus_pos)
  have hlog : HasDerivAt (fun x => Real.log ((c + (x - T / 2)) / (c - (x - T / 2))))
      (((1 * (c - (s - T / 2)) - (c + (s - T / 2)) * (-1)) / (c - (s - T / 2)) ^ 2) /
        ((c + (s - T / 2)) / (c - (s - T / 2)))) s :=
    hdiv.log (ne_of_gt (div_pos hplus_pos hminus_pos))
  have hsub : HasDerivAt (fun x => x - T / 2) 1 s := (hasDerivAt_id s).sub_const (T / 2)
  have hfull : HasDerivAt (hybridAntideriv T c)
      ((1 / T) * (c * ((1 / 2) *
        (((1 * (c - (s - T / 2)) - (c + (s - T / 2)) * (-1)) / (c - (s - T / 2)) ^ 2) /
          ((c + (s - T / 2)) / (c - (s - T / 2))))) - 1)) s := by
    unfold hybridAntideriv
    exact ((hlog.const_mul (1 / 2)).const_mul c |>.sub hsub).const_mul (1 / T)
  convert hfull using 1
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hp0 : c + (s - T / 2) ≠ 0 := ne_of_gt hplus_pos
  have hm0 : c - (s - T / 2) ≠ 0 := ne_of_gt hminus_pos
  have hq0 : cutWeight T s - lam ≠ 0 := ne_of_gt hden_pos
  have hprod : (c + (s - T / 2)) * (c - (s - T / 2)) = T * (cutWeight T s - lam) := by
    unfold cutWeight
    have h1' : (c + (s - T / 2)) * (c - (s - T / 2)) = c ^ 2 - (s - T / 2) ^ 2 := by ring
    rw [h1', hc_sq]; field_simp [hT0]; ring
  have hsq : (c + (s - T / 2)) * (c - (s - T / 2)) = T * (cutWeight T s - lam) := hprod
  have hstep :
      ((1 * (c - (s - T / 2)) - (c + (s - T / 2)) * (-1)) / (c - (s - T / 2)) ^ 2) /
        ((c + (s - T / 2)) / (c - (s - T / 2))) =
      2 * c / (T * (cutWeight T s - lam)) := by
    rw [← hsq]
    field_simp [hp0, hm0]; ring
  rw [hstep]
  have hc2 : c ^ 2 = T * (cutWeight T s - lam) + (s - T / 2) ^ 2 := by
    have : c ^ 2 - (s - T / 2) ^ 2 = T * (cutWeight T s - lam) := by linarith [hprod]
    linarith
  field_simp [hT0, hq0]
  rw [hc2]
  ring

private lemma central_arc_dirichlet_le {T lam a b : ℝ}
    (hT : 0 < T) (hlam0 : 0 ≤ lam) (hlam : lam < T / 4)
    (hab : a < b)
    (ha : (T / 2) - (T / 2) * Real.sqrt (1 - 4 * lam / T) < a)
    (hb : b < (T / 2) + (T / 2) * Real.sqrt (1 - 4 * lam / T)) :
    let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
    (Real.sqrt (cutWeight T b - lam) - Real.sqrt (cutWeight T a - lam)) ^ 2 / (b - a) ≤
      hybridAntideriv T c b - hybridAntideriv T c a := by
  intro c
  let φ (x : ℝ) : ℝ := Real.sqrt (cutWeight T x - lam)
  let q (x : ℝ) : ℝ :=
    if x = a then 0
    else hybridAntideriv T c x - hybridAntideriv T c a - (φ x - φ a) ^ 2 / (x - a)
  have hrad_pos : 0 < 1 - 4 * lam / T := by
    have : 4 * lam / T < 1 := by rw [div_lt_one hT]; linarith
    linarith
  have hc_sq : c ^ 2 = T ^ 2 / 4 - lam * T := by
    dsimp only [c]; rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    field_simp [ne_of_gt hT]; ring
  have hdom : ∀ x ∈ Set.Icc a b, |x - T / 2| < c ∧ 0 < cutWeight T x - lam := by
    intro x hx
    have hlt : |x - T / 2| < c := by
      dsimp only [c]; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hpos : 0 < cutWeight T x - lam := by
      have hc_pos : 0 < c := by linarith [abs_nonneg (x - T / 2)]
      have h1 : (x - T / 2) ^ 2 < c ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hc_pos]; exact hlt)
      have h2 : T * (cutWeight T x - lam) = c ^ 2 - (x - T / 2) ^ 2 := by
        unfold cutWeight; rw [hc_sq]; field_simp [ne_of_gt hT]; ring
      nlinarith
    exact ⟨hlt, hpos⟩
  have hφ_deriv : ∀ x ∈ Set.Icc a b,
      HasDerivAt φ ((1 - 2 * x / T) / (2 * φ x)) x := by
    intro x hx
    have hpos := (hdom x hx).2
    have hinner : HasDerivAt (fun y => cutWeight T y - lam) (1 - 2 * x / T) x := by
      have hbase : HasDerivAt (fun y => y - y ^ 2 / T - lam) (1 - 2 * x / T) x := by
        have h1 : HasDerivAt (fun y => y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y => y ^ 2 / T) (2 * x / T) x := by
          have := (hasDerivAt_pow 2 x).div_const T
          convert this using 1; norm_num
        exact (h1.sub h2).sub_const lam
      refine hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      unfold cutWeight; field_simp [ne_of_gt hT]
    have hsq := hinner.sqrt (ne_of_gt hpos)
    convert hsq using 1
  have hq_cont : ContinuousOn q (Set.Icc a b) := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      have hI_tend : Filter.Tendsto (fun y => hybridAntideriv T c y - hybridAntideriv T c a)
          (nhdsWithin a (Set.Icc a b)) (nhds 0) := by
        have hcI : Filter.Tendsto (hybridAntideriv T c) (nhds a) (nhds (hybridAntideriv T c a)) :=
          (hybridAntideriv_hasDerivAt hT hlam0 hlam (hdom a hx).1).continuousAt.tendsto
        have hsub := hcI.sub (tendsto_const_nhds (x := hybridAntideriv T c a))
        rw [sub_self] at hsub
        exact hsub.mono_left nhdsWithin_le_nhds
      have hφ_slope : Filter.Tendsto (fun y => (φ y - φ a) / (y - a))
          (nhdsWithin a (Set.Ioo a b)) (nhds ((1 - 2 * a / T) / (2 * φ a))) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp (hφ_deriv a hx)
        have hsub : Set.Ioo a b ⊆ {a}ᶜ := fun y hy => ne_of_gt hy.1
        have hs' := hs.mono_left (nhdsWithin_mono a hsub)
        refine hs'.congr fun y => ?_
        rw [slope_def_field]
      have hφ_zero : Filter.Tendsto (fun y => φ y - φ a)
          (nhdsWithin a (Set.Icc a b)) (nhds 0) := by
        have hcφ : Filter.Tendsto φ (nhds a) (nhds (φ a)) := (hφ_deriv a hx).continuousAt.tendsto
        have hsub := hcφ.sub (tendsto_const_nhds (x := φ a))
        rw [sub_self] at hsub
        exact hsub.mono_left nhdsWithin_le_nhds
      have hq_eq_0 : q a = 0 := if_pos rfl
      rw [ContinuousWithinAt, hq_eq_0]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhdsWithin_nhds.mp hI_tend (ε / 2) (by linarith)
      rcases h1 with ⟨δ₁, hδ₁_pos, hδ₁⟩
      have h2 := Metric.tendsto_nhdsWithin_nhds.mp
        (by
          have hmul := (hφ_zero.mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)).mul hφ_slope
          simpa using hmul : Filter.Tendsto (fun y => (φ y - φ a) * ((φ y - φ a) / (y - a)))
            (nhdsWithin a (Set.Ioo a b)) (nhds 0))
        (ε / 2) (by linarith)
      rcases h2 with ⟨δ₂, hδ₂_pos, hδ₂⟩
      refine ⟨min δ₁ (min δ₂ (b - a)), lt_min hδ₁_pos (lt_min hδ₂_pos (sub_pos.mpr hab)), fun y hy hdist => ?_⟩
      by_cases hya : y = a
      · subst hya; simp [q, hε]
      · have hy_oo : y ∈ Set.Ioo a b := by
          have h1' : a < y := lt_of_le_of_ne hy.1 (Ne.symm hya)
          have h2' : y < b := by
            have hd : |y - a| < b - a := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
            rw [abs_of_pos (sub_pos.mpr h1')] at hd; linarith
          exact ⟨h1', h2'⟩
        have hd1 := hδ₁ hy (lt_of_lt_of_le hdist (min_le_left _ _))
        have hd2 := hδ₂ hy_oo (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
        simp only [q, hya, ↓reduceIte, Real.dist_eq, sub_zero] at hd1 hd2 ⊢
        have hsq_eq : (φ y - φ a) ^ 2 / (y - a) = (φ y - φ a) * ((φ y - φ a) / (y - a)) := by ring
        rw [hsq_eq]
        have htri := abs_sub (hybridAntideriv T c y - hybridAntideriv T c a)
          ((φ y - φ a) * ((φ y - φ a) / (y - a)))
        linarith
    · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
      have hcont_at : ContinuousAt (fun y => hybridAntideriv T c y - hybridAntideriv T c a -
          (φ y - φ a) ^ 2 / (y - a)) x := by
        have hI := (hybridAntideriv_hasDerivAt hT hlam0 hlam (hdom x hx).1).continuousAt
        have hφ := (hφ_deriv x hx).continuousAt
        exact (hI.sub continuousAt_const).sub (((hφ.sub continuousAt_const).pow 2).div
          (continuousAt_id.sub continuousAt_const) hne)
      have hev : q =ᶠ[nhds x] fun y => hybridAntideriv T c y - hybridAntideriv T c a -
          (φ y - φ a) ^ 2 / (y - a) := by
        filter_upwards [isOpen_ne.mem_nhds hxa] with y hy
        exact if_neg hy
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hq_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt q (((1 - 2 * x / T) / (2 * φ x) - (φ x - φ a) / (x - a)) ^ 2) x := by
    intro x hx
    have hxcc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
    have hxa : x ≠ a := ne_of_gt hx.1
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hI := (hybridAntideriv_hasDerivAt hT hlam0 hlam (hdom x hxcc).1).sub_const (hybridAntideriv T c a)
    have hφ := hφ_deriv x hxcc
    have hnum : HasDerivAt (fun y => (φ y - φ a) ^ 2) (2 * (φ x - φ a) * ((1 - 2 * x / T) / (2 * φ x))) x := by
      have h := (hφ.sub_const (φ a)).pow 2
      convert h using 1; ring
    have hden : HasDerivAt (fun y => y - a) 1 x := (hasDerivAt_id x).sub_const a
    have hquot := hnum.div hden hne
    have hdiff := hI.sub hquot
    have hev : q =ᶠ[nhds x] fun y => hybridAntideriv T c y - hybridAntideriv T c a -
        (φ y - φ a) ^ 2 / (y - a) := by
      filter_upwards [isOpen_ne.mem_nhds hxa] with y hy
      exact if_neg hy
    refine (hdiff.congr_of_eventuallyEq hev).congr_deriv ?_
    have hφpos : 0 < φ x := Real.sqrt_pos.mpr (hdom x hxcc).2
    have hφsq : (φ x) ^ 2 = cutWeight T x - lam := Real.sq_sqrt (le_of_lt (hdom x hxcc).2)
    have hφ0 : φ x ≠ 0 := ne_of_gt hφpos
    have hq0 : cutWeight T x - lam ≠ 0 := ne_of_gt (hdom x hxcc).2
    field_simp [hne, hφ0, hq0]
    rw [← hφsq]
    ring
  have hmono : MonotoneOn q (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hq_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hq_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hq_deriv x hx).deriv]
      exact sq_nonneg _
  have hle := hmono (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) (le_of_lt hab)
  have hqa : q a = 0 := if_pos rfl
  have hqb : q b = hybridAntideriv T c b - hybridAntideriv T c a - (φ b - φ a) ^ 2 / (b - a) :=
    if_neg (ne_of_gt hab)
  rw [hqa, hqb] at hle
  linarith

private lemma two_step_cs {a b c va vb vc : ℝ} (hab : a < b) (hbc : b < c) :
    (vc - va) ^ 2 / (c - a) ≤ (vb - va) ^ 2 / (b - a) + (vc - vb) ^ 2 / (c - b) := by
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < c - b := sub_pos.mpr hbc
  have h3 : 0 < c - a := by linarith
  rw [div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2), div_le_div_iff₀ h3 (mul_pos h1 h2)]
  have hsq : 0 ≤ ((vb - va) * (c - b) - (vc - vb) * (b - a)) ^ 2 := sq_nonneg _
  nlinarith

/-! ## C16: Lemma A.1 — Hybrid Continuous Envelope, Span/Endpoint Bounds, and Monotonicity -/

private lemma hybrid_part2 (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7)
    (A B lam : ℝ)
    (hA : 0 < A) (hAA : A ≤ ord.stepMass a idx0_13)
    (hB : 0 < B) (hBB : B ≤ ord.stepMass a idx12_13)
    (hlam0 : 0 ≤ lam) (hlam : lam < cfg.totalMass / 4)
    (hs12 : max A (2 * lam) < cfg.totalMass - max B (2 * lam)) :
    let T := cfg.totalMass
    let s₁ := max A (2 * lam)
    let s₂ := T - max B (2 * lam)
    let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
    ord.axisEnergy a ≤
      (cutWeight T s₁ - lam) / s₁ + (cutWeight T s₂ - lam) / (T - s₂) +
        hybridAntideriv T c s₂ - hybridAntideriv T c s₁ + lam * cfg.L a := by
    intro T s₁ s₂ c
    have hT : 0 < T := totalMass_pos_app cfg
    have hs1_pos : 0 < s₁ := lt_of_lt_of_le hA (le_max_left _ _)
    have hTs2_pos : 0 < T - s₂ := by
      have : T - s₂ = max B (2 * lam) := by simp [s₂]
      rw [this]; exact lt_of_lt_of_le hB (le_max_left _ _)
    have hrad_pos : 0 < 1 - 4 * lam / T := by
      have : 4 * lam / T < 1 := by rw [div_lt_one hT]; linarith
      linarith
    have hc_sq : c ^ 2 = T ^ 2 / 4 - lam * T := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
      field_simp [ne_of_gt hT]; ring
    have hs1_gt_left : T / 2 - c < s₁ := by
      by_cases hlamz : lam = 0
      · subst hlamz
        have hc_eq : c = T / 2 := by simp [c]
        linarith
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamz)
        have hrad_lt1 : 1 - 4 * lam / T < 1 := by
          have : 0 < 4 * lam / T := div_pos (by linarith) hT; linarith
        have hlt_sq : 1 - 4 * lam / T < Real.sqrt (1 - 4 * lam / T) := by
          have hsqrt_pos := Real.sqrt_pos.mpr hrad_pos
          nlinarith [Real.sq_sqrt (le_of_lt hrad_pos)]
        have h2lam : 2 * lam ≤ s₁ := le_max_right _ _
        have hcalc : T / 2 - (T / 2) * (1 - 4 * lam / T) = 2 * lam := by
          field_simp [ne_of_gt hT]; ring
        have : (T / 2) * (1 - 4 * lam / T) < c := mul_lt_mul_of_pos_left hlt_sq (by linarith)
        linarith
    have hs2_lt_right : s₂ < T / 2 + c := by
      by_cases hlamz : lam = 0
      · subst hlamz
        have hc_eq : c = T / 2 := by simp [c]
        linarith
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamz)
        have hrad_lt1 : 1 - 4 * lam / T < 1 := by
          have : 0 < 4 * lam / T := div_pos (by linarith) hT; linarith
        have hlt_sq : 1 - 4 * lam / T < Real.sqrt (1 - 4 * lam / T) := by
          have hsqrt_pos := Real.sqrt_pos.mpr hrad_pos
          nlinarith [Real.sq_sqrt (le_of_lt hrad_pos)]
        have h2lam : 2 * lam ≤ T - s₂ := by simp only [s₂]; linarith [le_max_right B (2 * lam)]
        have hcalc : T / 2 - (T / 2) * (1 - 4 * lam / T) = 2 * lam := by
          field_simp [ne_of_gt hT]; ring
        have : (T / 2) * (1 - 4 * lam / T) < c := mul_lt_mul_of_pos_left hlt_sq (by linarith)
        linarith
    have hq_pos_on : ∀ s : ℝ, s₁ ≤ s → s ≤ s₂ → 0 < cutWeight T s - lam := by
      intro s h1 h2
      have habs : |s - T / 2| < c := by rw [abs_lt]; constructor <;> linarith
      have hsq : (s - T / 2) ^ 2 < c ^ 2 := by
        have hc_pos : 0 < c := by linarith
        exact sq_lt_sq.mpr (by rw [abs_of_pos hc_pos]; exact habs)
      have hid : T * (cutWeight T s - lam) = c ^ 2 - (s - T / 2) ^ 2 := by
        unfold cutWeight; rw [hc_sq]; field_simp [ne_of_gt hT]; ring
      nlinarith
    let m₁ : ℝ := Real.sqrt (cutWeight T s₁ - lam) / s₁
    let m₂ : ℝ := Real.sqrt (cutWeight T s₂ - lam) / (T - s₂)
    let env (s : ℝ) : ℝ :=
      if s < s₁ then m₁ * s
      else if s ≤ s₂ then Real.sqrt (cutWeight T s - lam)
      else m₂ * (T - s)
    have henv_dom : ∀ s : ℝ, A ≤ s → s ≤ T - B → cutWeight T s - lam ≤ (env s) ^ 2 := by
      intro s hAs hsB
      by_cases h1 : s < s₁
      · simp only [env, h1, ↓reduceIte]
        have hs1_eq : s₁ = 2 * lam := by
          have hnot : ¬ (s₁ = A) := fun heq => by linarith
          rcases max_choice A (2 * lam) with h | h
          · exact absurd h hnot
          · exact h
        have hlam_pos : 0 < lam := by linarith
        have hm1_sq : m₁ ^ 2 = (cutWeight T s₁ - lam) / s₁ ^ 2 := by
          dsimp only [m₁]; rw [div_pow, Real.sq_sqrt (le_of_lt (hq_pos_on s₁ (le_refl _) (le_of_lt hs12)))]
        have hsq_ge : 0 ≤ lam * (1 - s / (2 * lam)) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
        have hid : (m₁ * s) ^ 2 - (cutWeight T s - lam) = lam * (1 - s / (2 * lam)) ^ 2 := by
          rw [mul_pow, hm1_sq, hs1_eq]
          unfold cutWeight
          field_simp [ne_of_gt hT, ne_of_gt hlam_pos]; ring
        linarith
      · by_cases h2 : s ≤ s₂
        · simp only [env, h1, h2, ↓reduceIte]
          rw [Real.sq_sqrt (le_of_lt (hq_pos_on s (not_lt.mp h1) h2))]
        · simp only [env, h1, h2, ↓reduceIte]
          have hs2_eq : T - s₂ = 2 * lam := by
            have : T - s₂ = max B (2 * lam) := by simp [s₂]
            rw [this]
            have hnot : ¬ (max B (2 * lam) = B) := fun heq => by linarith
            rcases max_choice B (2 * lam) with h | h
            · exact absurd h hnot
            · exact h
          have hlam_pos : 0 < lam := by linarith
          have hm2_sq : m₂ ^ 2 = (cutWeight T s₂ - lam) / (T - s₂) ^ 2 := by
            dsimp only [m₂]; rw [div_pow, Real.sq_sqrt (le_of_lt (hq_pos_on s₂ (le_of_lt hs12) (le_refl _)))]
          have hsq_ge : 0 ≤ lam * (1 - (T - s) / (2 * lam)) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
          have hid : (m₂ * (T - s)) ^ 2 - (cutWeight T s - lam) = lam * (1 - (T - s) / (2 * lam)) ^ 2 := by
            rw [mul_pow, hm2_sq]
            have hs2_val : s₂ = T - 2 * lam := by linarith
            rw [hs2_eq, hs2_val]
            unfold cutWeight
            field_simp [ne_of_gt hT, ne_of_gt hlam_pos]; ring
          linarith
    -- Define the cumulative mass knots `knot j` for j = 0..13 (knot 0 = 0, knot (k+1) = μ(P_{a,k}), knot 13 = T)
    obtain ⟨_, hstep_pos, hpref_eq, htot_eq⟩ := ord_step_partition cfg ord a
    let knot (r : ℕ) : ℝ := ∑ j : Fin 13, if j.val < r then ord.stepMass a j else 0
    have hknot0 : knot 0 = 0 := by simp [knot]
    have hknot13 : knot 13 = T := by
      have hall : ∀ j : Fin 13, j.val < 13 := fun j => j.isLt
      simp only [knot, hall, ↓reduceIte]; exact htot_eq
    have hknot_step : ∀ j : Fin 13, knot (j.val + 1) - knot j.val = ord.stepMass a j := by
      intro j
      simp only [knot]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        have hi : i.val ≠ j.val := fun h => hne (Fin.ext h)
        by_cases h1 : i.val < j.val
        · have h2 : i.val < j.val + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ (i.val < j.val + 1) := by omega
          simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hknot_pref : ∀ k : Fin 12, knot (k.val + 1) = ∑ i ∈ ord.prefixSet a k, cfg.mu i := by
      intro k
      rw [hpref_eq k]
      simp only [knot]
      refine Finset.sum_congr rfl fun j _ => by
        have : j.val < k.val + 1 ↔ j.val ≤ k.val := by omega
        simp [this]
    have hknot_in_AB : ∀ k : Fin 12, A ≤ knot (k.val + 1) ∧ knot (k.val + 1) ≤ T - B := by
      intro k
      constructor
      · have h1 : ord.stepMass a idx0_13 ≤ knot (k.val + 1) := by
          have := Finset.single_le_sum (f := fun j : Fin 13 => if j.val < k.val + 1 then ord.stepMass a j else 0)
            (fun j _ => by split_ifs; exact le_of_lt (hstep_pos j); exact le_refl 0)
            (Finset.mem_univ idx0_13)
          have h0lt : idx0_13.val < k.val + 1 := by simp [idx0_13]
          simpa only [knot, h0lt, ↓reduceIte] using this
        linarith
      · have h1 : knot (k.val + 1) + ord.stepMass a idx12_13 ≤ T := by
          dsimp only [T]; rw [← htot_eq]
          have h12 : ¬ (idx12_13.val < k.val + 1) := by
            have hk12 : k.val < 12 := k.isLt
            simp only [idx12_13]; omega
          have hsub : knot (k.val + 1) ≤ ∑ j ∈ Finset.univ.erase idx12_13, ord.stepMass a j := by
            simp only [knot]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx12_13)]
            simp only [h12, ↓reduceIte, zero_add]
            exact Finset.sum_le_sum fun j _ => by
              split_ifs; exact le_refl _; exact le_of_lt (hstep_pos j)
          have htot' := Finset.add_sum_erase (Finset.univ : Finset (Fin 13))
            (fun j => ord.stepMass a j) (Finset.mem_univ idx12_13)
          linarith
        linarith
    let φ : Fin 12 → ℝ := fun k => env (knot (k.val + 1))
    have hEa_le : ord.axisEnergy a ≤
        lam * cfg.L a + ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j := by
      have hdir := axis_dirichlet_le cfg ord a φ
      have hE : ord.axisEnergy a ≤ lam * cfg.L a + ∑ k : Fin 12, ord.gap a k * (φ k) ^ 2 := by
        unfold AxisOrdering.axisEnergy
        have hLsum := (ord_gap_nonneg_sum cfg ord a).2
        rw [← hLsum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hdomk := henv_dom (knot (k.val + 1)) (hknot_in_AB k).1 (hknot_in_AB k).2
        rw [hknot_pref k] at hdomk
        have hg_nn := (ord_gap_nonneg_sum cfg ord a).1 k
        have hmul := mul_le_mul_of_nonneg_left hdomk hg_nn
        change ord.gap a k * cutWeight T (∑ i ∈ ord.prefixSet a k, cfg.mu i) ≤
          lam * ord.gap a k + ord.gap a k * (env (knot (k.val + 1))) ^ 2
        rw [hknot_pref k]
        linarith
      linarith
    -- Define the cumulative energy functional `J(s)` on `[0, T]` and bound each step `(env y - env x)^2 / (y - x) ≤ J y - J x`
    let J (s : ℝ) : ℝ :=
      if s < s₁ then m₁ ^ 2 * s
      else if s ≤ s₂ then m₁ ^ 2 * s₁ + (hybridAntideriv T c s - hybridAntideriv T c s₁)
      else m₁ ^ 2 * s₁ + (hybridAntideriv T c s₂ - hybridAntideriv T c s₁) + m₂ ^ 2 * (s - s₂)
    have hJ0 : J 0 = 0 := by simp [J, hs1_pos]
    have hJT : J T = (cutWeight T s₁ - lam) / s₁ + (cutWeight T s₂ - lam) / (T - s₂) +
        hybridAntideriv T c s₂ - hybridAntideriv T c s₁ := by
      have h1 : ¬ (T < s₁) := by linarith
      have h2 : ¬ (T ≤ s₂) := by linarith
      simp only [J, h1, h2, ↓reduceIte]
      have hm1_sq : m₁ ^ 2 * s₁ = (cutWeight T s₁ - lam) / s₁ := by
        dsimp only [m₁]; rw [div_pow, Real.sq_sqrt (le_of_lt (hq_pos_on s₁ (le_refl _) (le_of_lt hs12)))]
        field_simp [ne_of_gt hs1_pos]
      have hm2_sq : m₂ ^ 2 * (T - s₂) = (cutWeight T s₂ - lam) / (T - s₂) := by
        dsimp only [m₂]; rw [div_pow, Real.sq_sqrt (le_of_lt (hq_pos_on s₂ (le_of_lt hs12) (le_refl _)))]
        field_simp [ne_of_gt hTs2_pos]
      linarith
    have hs12' : s₁ ≤ s₂ := le_of_lt hs12
    have henv_s1 : env s₁ = m₁ * s₁ := by
      simp only [env, lt_irrefl, ↓reduceIte, hs12']
      dsimp only [m₁]
      exact (div_mul_cancel₀ _ (ne_of_gt hs1_pos)).symm
    have henv_s2 : env s₂ = m₂ * (T - s₂) := by
      simp only [env, show ¬ (s₂ < s₁) by linarith, ↓reduceIte, le_refl]
      dsimp only [m₂]
      exact (div_mul_cancel₀ _ (ne_of_gt hTs2_pos)).symm
    have hJ_step_sub : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T →
        (y ≤ s₁ ∨ (s₁ ≤ x ∧ y ≤ s₂) ∨ s₂ ≤ x) →
        (env y - env x) ^ 2 / (y - x) ≤ J y - J x := by
      intro x y hx0 hxy hyT hcase
      rcases hcase with hy1 | ⟨hx1, hy2⟩ | hx2
      · have hx1' : x < s₁ := lt_of_lt_of_le hxy hy1
        have hex : env x = m₁ * x := if_pos hx1'
        have hey : env y = m₁ * y := by
          by_cases hylt : y < s₁
          · exact if_pos hylt
          · have heq : y = s₁ := le_antisymm hy1 (not_lt.mp hylt)
            rw [heq]; exact henv_s1
        have hJx : J x = m₁ ^ 2 * x := if_pos hx1'
        have hJy : J y = m₁ ^ 2 * y := by
          by_cases hylt : y < s₁
          · exact if_pos hylt
          · have heq : y = s₁ := le_antisymm hy1 (not_lt.mp hylt)
            rw [heq]; simp only [J, lt_irrefl, ↓reduceIte, hs12', sub_self, add_zero]
        rw [hex, hey, hJx, hJy]
        have hne : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hxy)
        have : (m₁ * y - m₁ * x) ^ 2 / (y - x) = m₁ ^ 2 * y - m₁ ^ 2 * x := by field_simp [hne]
        linarith
      · have hex : env x = Real.sqrt (cutWeight T x - lam) := by
          simp only [env, show ¬ (x < s₁) by linarith, show x ≤ s₂ by linarith, ↓reduceIte]
        have hey : env y = Real.sqrt (cutWeight T y - lam) := by
          simp only [env, show ¬ (y < s₁) by linarith, hy2, ↓reduceIte]
        have hJx : J x = m₁ ^ 2 * s₁ + (hybridAntideriv T c x - hybridAntideriv T c s₁) := by
          simp only [J, show ¬ (x < s₁) by linarith, show x ≤ s₂ by linarith, ↓reduceIte]
        have hJy : J y = m₁ ^ 2 * s₁ + (hybridAntideriv T c y - hybridAntideriv T c s₁) := by
          simp only [J, show ¬ (y < s₁) by linarith, hy2, ↓reduceIte]
        rw [hex, hey, hJx, hJy]
        have hdir := central_arc_dirichlet_le hT hlam0 hlam hxy (by dsimp only [c] at hs1_gt_left; linarith)
          (by dsimp only [c] at hs2_lt_right; linarith)
        linarith
      · have hy2' : s₂ < y := lt_of_le_of_lt hx2 hxy
        have hex : env x = m₂ * (T - x) := by
          by_cases hxgt : s₂ < x
          · simp only [env, show ¬ (x < s₁) by linarith, show ¬ (x ≤ s₂) by linarith, ↓reduceIte]
          · have heq : x = s₂ := le_antisymm (not_lt.mp hxgt) hx2
            rw [heq]; exact henv_s2
        have hey : env y = m₂ * (T - y) := by
          simp only [env, show ¬ (y < s₁) by linarith, show ¬ (y ≤ s₂) by linarith, ↓reduceIte]
        have hJx : J x = m₁ ^ 2 * s₁ + (hybridAntideriv T c s₂ - hybridAntideriv T c s₁) + m₂ ^ 2 * (x - s₂) := by
          by_cases hxgt : s₂ < x
          · simp only [J, show ¬ (x < s₁) by linarith, show ¬ (x ≤ s₂) by linarith, ↓reduceIte]
          · have heq : x = s₂ := le_antisymm (not_lt.mp hxgt) hx2
            rw [heq]; simp [J, show ¬ (s₂ < s₁) by linarith]
        have hJy : J y = m₁ ^ 2 * s₁ + (hybridAntideriv T c s₂ - hybridAntideriv T c s₁) + m₂ ^ 2 * (y - s₂) := by
          simp only [J, show ¬ (y < s₁) by linarith, show ¬ (y ≤ s₂) by linarith, ↓reduceIte]
        rw [hex, hey, hJx, hJy]
        have hne : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hxy)
        have : (m₂ * (T - y) - m₂ * (T - x)) ^ 2 / (y - x) = m₂ ^ 2 * (y - s₂) - m₂ ^ 2 * (x - s₂) := by
          field_simp [hne]; ring
        linarith
    have hJ_step : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T →
        (env y - env x) ^ 2 / (y - x) ≤ J y - J x := by
      intro x y hx0 hxy hyT
      by_cases hy1 : y ≤ s₁
      · exact hJ_step_sub x y hx0 hxy hyT (Or.inl hy1)
      · by_cases hx1 : x < s₁
        · have h1 := hJ_step_sub x s₁ hx0 hx1 (by linarith) (Or.inl (le_refl _))
          by_cases hy2 : y ≤ s₂
          · have h2 := hJ_step_sub s₁ y (by linarith) (not_le.mp hy1) hyT (Or.inr (Or.inl ⟨le_refl _, hy2⟩))
            have hcs := two_step_cs (va := env x) (vb := env s₁) (vc := env y) hx1 (not_le.mp hy1)
            linarith
          · have h2 := hJ_step_sub s₁ s₂ (by linarith) hs12 (by linarith) (Or.inr (Or.inl ⟨le_refl _, le_refl _⟩))
            have h3 := hJ_step_sub s₂ y (by linarith) (not_le.mp hy2) hyT (Or.inr (Or.inr (le_refl _)))
            have hcs1 := two_step_cs (va := env x) (vb := env s₁) (vc := env y) hx1 (not_le.mp hy1)
            have hcs2 := two_step_cs (va := env s₁) (vb := env s₂) (vc := env y) hs12 (not_le.mp hy2)
            linarith
        · by_cases hy2 : y ≤ s₂
          · exact hJ_step_sub x y hx0 hxy hyT (Or.inr (Or.inl ⟨not_lt.mp hx1, hy2⟩))
          · by_cases hx2 : x < s₂
            · have h1 := hJ_step_sub x s₂ hx0 hx2 (by linarith) (Or.inr (Or.inl ⟨not_lt.mp hx1, le_refl _⟩))
              have h2 := hJ_step_sub s₂ y (by linarith) (not_le.mp hy2) hyT (Or.inr (Or.inr (le_refl _)))
              have hcs := two_step_cs (va := env x) (vb := env s₂) (vc := env y) hx2 (not_le.mp hy2)
              linarith
            · exact hJ_step_sub x y hx0 hxy hyT (Or.inr (Or.inr (not_lt.mp hx2)))
    have hdir_le_JT : ∑ j : Fin 13, (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j ≤ J T := by
      have hext_eq : ∀ j : Fin 13,
          extHeight φ j.val = env (knot (j.val + 1)) ∧ extHeight φ (j.val - 1) = env (knot j.val) := by
        intro j
        constructor
        · by_cases hj12 : j.val < 12
          · unfold extHeight
            have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < 12 := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceDIte, φ]
            exact congr_arg (fun t => env (knot (t + 1))) (Int.toNat_natCast j.val)
          · have hj : j.val = 12 := by omega
            have hcond : ¬ ((0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < 12) := by omega
            simp only [extHeight, hj, hknot13]
            simp [env, show ¬ (T < s₁) by linarith, show ¬ (T ≤ s₂) by linarith]
        · by_cases hj0 : j.val = 0
          · simp only [extHeight, hj0, hknot0]
            simp [env, hs1_pos]
          · unfold extHeight
            have hcond : (0 : ℤ) ≤ ((j.val : ℤ) - 1) ∧ ((j.val : ℤ) - 1) < 12 := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceDIte, φ]
            congr 2; omega
      have hterm_le : ∀ j : Fin 13,
          (extHeight φ j.val - extHeight φ (j.val - 1)) ^ 2 / ord.stepMass a j ≤
            J (knot (j.val + 1)) - J (knot j.val) := by
        intro j
        rw [(hext_eq j).1, (hext_eq j).2, ← hknot_step j]
        have hx0 : 0 ≤ knot j.val := Finset.sum_nonneg fun i _ => by
          split_ifs; exact le_of_lt (hstep_pos i); exact le_refl 0
        have hlt : knot j.val < knot (j.val + 1) := by linarith [hknot_step j, hstep_pos j]
        have hyT : knot (j.val + 1) ≤ T := by
          dsimp only [T]; rw [← htot_eq]
          exact Finset.sum_le_sum fun i _ => by split_ifs; exact le_refl _; exact le_of_lt (hstep_pos i)
        exact hJ_step (knot j.val) (knot (j.val + 1)) hx0 hlt hyT
      have htel_J : ∑ j : Fin 13, (J (knot (j.val + 1)) - J (knot j.val)) = J T := by
        have haux : ∀ (m : ℕ) (hm : m ≤ 13),
            ∑ j : Fin 13, (if j.val < m then J (knot (j.val + 1)) - J (knot j.val) else 0) =
              J (knot m) - J (knot 0) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            have ih' := ih (by omega)
            let jm : Fin 13 := ⟨m, by omega⟩
            have hdiff :
                (∑ j : Fin 13, if j.val < m + 1 then J (knot (j.val + 1)) - J (knot j.val) else 0) -
                (∑ j : Fin 13, if j.val < m then J (knot (j.val + 1)) - J (knot j.val) else 0) =
                J (knot (m + 1)) - J (knot m) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jm]
              · simp [jm]
              · intro j _ hne
                have hj : j.val ≠ m := fun h => hne (Fin.ext h)
                by_cases h1 : j.val < m
                · have h2 : j.val < m + 1 := by omega
                  simp [h1, h2]
                · have h2 : ¬ (j.val < m + 1) := by omega
                  simp [h1, h2]
              · intro h; exact absurd (Finset.mem_univ _) h
            linarith
        have h13 := haux 13 (le_refl 13)
        have hall : ∀ j : Fin 13, j.val < 13 := fun j => j.isLt
        simp only [hall, ↓reduceIte] at h13
        rw [h13, hknot13, hknot0, hJ0, sub_zero]
      exact le_trans (Finset.sum_le_sum fun j _ => hterm_le j) (le_of_eq htel_J)
    linarith [hEa_le, hdir_le_JT, hJT]

private lemma hybrid_part3 (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) (R : ℝ)
    (hR : 1 < R) :
    ord.axisEnergy a ≤ spanA R + spanB R * cfg.totalMass * cfg.L a := by
    let T := cfg.totalMass
    have hT : 0 < T := totalMass_pos_app cfg
    obtain ⟨_, hstep_pos, _, _⟩ := ord_step_partition cfg ord a
    let lam := T * R / (R + 1) ^ 2
    have hlam_pos : 0 < lam := div_pos (mul_pos hT (by linarith)) (by positivity)
    have hlam_lt : lam < T / 4 := by
      dsimp only [lam]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < (R - 1) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    let A := min (ord.stepMass a idx0_13) (2 * lam)
    let B := min (ord.stepMass a idx12_13) (2 * lam)
    have hA_pos : 0 < A := lt_min (hstep_pos idx0_13) (by linarith)
    have hB_pos : 0 < B := lt_min (hstep_pos idx12_13) (by linarith)
    have hs1 : max A (2 * lam) = 2 * lam := max_eq_right (min_le_right _ _)
    have hs2 : T - max B (2 * lam) = T - 2 * lam := by rw [max_eq_right (min_le_right _ _)]
    have h2 := hybrid_part2 cfg ord a A B lam hA_pos (min_le_left _ _) hB_pos (min_le_left _ _)
      (le_of_lt hlam_pos) hlam_lt (by rw [hs1, hs2]; linarith)
    dsimp only at h2
    rw [hs1, hs2] at h2
    have hR1 : R + 1 ≠ 0 := by linarith
    have hrad : 1 - 4 * lam / T = ((R - 1) / (R + 1)) ^ 2 := by
      dsimp only [lam]; field_simp [ne_of_gt hT, hR1]; ring
    have hsqrt : Real.sqrt (1 - 4 * lam / T) = (R - 1) / (R + 1) := by
      rw [hrad, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
    have hc_val : (T / 2) * Real.sqrt (1 - 4 * lam / T) = (T / 2) * ((R - 1) / (R + 1)) := by rw [hsqrt]
    have hrat1 : ((T / 2) * ((R - 1) / (R + 1)) + (T - 2 * lam - T / 2)) /
        ((T / 2) * ((R - 1) / (R + 1)) - (T - 2 * lam - T / 2)) = R := by
      dsimp only [lam]
      have hnum : (T / 2) * ((R - 1) / (R + 1)) + (T - 2 * (T * R / (R + 1) ^ 2) - T / 2) =
          T * R * (R - 1) / (R + 1) ^ 2 := by field_simp [hR1]; ring
      have hden : (T / 2) * ((R - 1) / (R + 1)) - (T - 2 * (T * R / (R + 1) ^ 2) - T / 2) =
          T * (R - 1) / (R + 1) ^ 2 := by field_simp [hR1]; ring
      rw [hnum, hden]
      have hT0 : T ≠ 0 := ne_of_gt hT
      have hRm1 : R - 1 ≠ 0 := by linarith
      field_simp [hT0, hRm1, hR1]
    have hrat2 : ((T / 2) * ((R - 1) / (R + 1)) + (2 * lam - T / 2)) /
        ((T / 2) * ((R - 1) / (R + 1)) - (2 * lam - T / 2)) = R⁻¹ := by
      dsimp only [lam]
      have hnum : (T / 2) * ((R - 1) / (R + 1)) + (2 * (T * R / (R + 1) ^ 2) - T / 2) =
          T * (R - 1) / (R + 1) ^ 2 := by field_simp [hR1]; ring
      have hden : (T / 2) * ((R - 1) / (R + 1)) - (2 * (T * R / (R + 1) ^ 2) - T / 2) =
          T * R * (R - 1) / (R + 1) ^ 2 := by field_simp [hR1]; ring
      rw [hnum, hden]
      have hT0 : T ≠ 0 := ne_of_gt hT
      have hRm1 : R - 1 ≠ 0 := by linarith
      have hR0 : R ≠ 0 := by linarith
      field_simp [hT0, hRm1, hR1, hR0]
    have heq_rhs :
        (cutWeight T (2 * lam) - lam) / (2 * lam) + (cutWeight T (T - 2 * lam) - lam) / (T - (T - 2 * lam)) +
          hybridAntideriv T ((T / 2) * Real.sqrt (1 - 4 * lam / T)) (T - 2 * lam) -
          hybridAntideriv T ((T / 2) * Real.sqrt (1 - 4 * lam / T)) (2 * lam) + lam * cfg.L a =
        spanA R + spanB R * T * cfg.L a := by
      have hR0 : R ≠ 0 := by linarith
      have hT0 : T ≠ 0 := ne_of_gt hT
      have hsh : (cutWeight T (2 * lam) - lam) / (2 * lam) +
          (cutWeight T (T - 2 * lam) - lam) / (T - (T - 2 * lam)) = ((R - 1) / (R + 1)) ^ 2 := by
        unfold cutWeight; dsimp only [lam]; field_simp [hT0, hR1, hR0]; ring
      have hant : hybridAntideriv T ((T / 2) * Real.sqrt (1 - 4 * lam / T)) (T - 2 * lam) -
          hybridAntideriv T ((T / 2) * Real.sqrt (1 - 4 * lam / T)) (2 * lam) =
          spanA R - ((R - 1) / (R + 1)) ^ 2 := by
        rw [hc_val]; unfold hybridAntideriv spanA
        rw [hrat1, hrat2, Real.log_inv]
        set Llog := Real.log R
        dsimp only [lam]
        field_simp [hT0, hR1, hR0]; ring
      have hspan_term : lam * cfg.L a = spanB R * T * cfg.L a := by
        unfold spanB; dsimp only [lam]; ring
      linarith [hsh, hant, hspan_term]
    linarith [h2, heq_rhs]

private lemma hybrid_part4 (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) :
    ord.axisEnergy a ≤
      1 + (1 / 4) * (endpointLog cfg.totalMass (ord.stepMass a idx0_13) +
                     endpointLog cfg.totalMass (ord.stepMass a idx12_13)) := by
    let T := cfg.totalMass
    have hT : 0 < T := totalMass_pos_app cfg
    obtain ⟨_, hstep_pos, _, htot⟩ := ord_step_partition cfg ord a
    let A := ord.stepMass a idx0_13
    let B := ord.stepMass a idx12_13
    have hA_pos : 0 < A := hstep_pos idx0_13
    have hB_pos : 0 < B := hstep_pos idx12_13
    have hAB_lt : A + B < T := by
      dsimp only [T]; rw [← htot]
      have hsub : ({idx0_13, ⟨1, by omega⟩, idx12_13} : Finset (Fin 13)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun j => ord.stepMass a j)
        (fun j _ _ => le_of_lt (hstep_pos j))
      have h01 : idx0_13 ≠ (⟨1, by omega⟩ : Fin 13) := by decide
      have h012 : idx0_13 ≠ idx12_13 := by decide
      have h112 : (⟨1, by omega⟩ : Fin 13) ≠ idx12_13 := by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        h01, h012, h112, or_self, not_false_eq_true] at hsum
      linarith [hstep_pos ⟨1, by omega⟩]
    have h2 := hybrid_part2 cfg ord a A B 0 hA_pos (le_refl _) hB_pos (le_refl _) (le_refl _) (by linarith)
      (by simp [max_eq_left (le_of_lt hA_pos), max_eq_left (le_of_lt hB_pos)]; linarith)
    dsimp only at h2
    simp only [mul_zero, max_eq_left (le_of_lt hA_pos), max_eq_left (le_of_lt hB_pos),
      zero_div, sub_zero, Real.sqrt_one, mul_one, zero_mul, add_zero] at h2
    have hrat1 : (T / 2 + (T - B - T / 2)) / (T / 2 - (T - B - T / 2)) = (T - B) / B := by
      have hn : T / 2 + (T - B - T / 2) = T - B := by ring
      have hd : T / 2 - (T - B - T / 2) = B := by ring
      rw [hn, hd]
    have hrat2 : (T / 2 + (A - T / 2)) / (T / 2 - (A - T / 2)) = A / (T - A) := by
      have hn : T / 2 + (A - T / 2) = A := by ring
      have hd : T / 2 - (A - T / 2) = T - A := by ring
      rw [hn, hd]
    have heq_rhs :
        cutWeight T A / A + cutWeight T (T - B) / (T - (T - B)) +
          hybridAntideriv T (T / 2) (T - B) - hybridAntideriv T (T / 2) A =
        1 + (1 / 4) * (endpointLog T A + endpointLog T B) := by
      unfold hybridAntideriv endpointLog cutWeight
      rw [hrat1, hrat2, Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hB_pos),
        Real.log_div (ne_of_gt hA_pos) (ne_of_gt (by linarith))]
      field_simp [ne_of_gt hT, ne_of_gt hA_pos, ne_of_gt hB_pos]
      ring
    linarith [h2, heq_rhs]

private lemma hybrid_part5 (T Δ A B lam : ℝ)
    (hT : 0 < T) (hΔ : 0 ≤ Δ) (hA : 0 < A) (hB : 0 < B) (hlam0 : 0 ≤ lam) (hlam : lam < T / 4)
    (hs12 : max A (2 * lam) < T - max B (2 * lam)) :
    let s₁ := max A (2 * lam)
    let s₂ := T - max B (2 * lam)
    let T' := T + Δ
    let s₂' := T' - max B (2 * lam)
    let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
    let c' := (T' / 2) * Real.sqrt (1 - 4 * lam / T')
    (cutWeight T s₁ - lam) / s₁ + (cutWeight T s₂ - lam) / (T - s₂) +
        hybridAntideriv T c s₂ - hybridAntideriv T c s₁ ≤
    (cutWeight T' s₁ - lam) / s₁ + (cutWeight T' s₂' - lam) / (T' - s₂') +
        hybridAntideriv T' c' s₂' - hybridAntideriv T' c' s₁ := by
    intro s₁ s₂ T' s₂' c c'
    let b := max B (2 * lam)
    have hs1_pos : 0 < s₁ := lt_of_lt_of_le hA (le_max_left _ _)
    have hb_pos : 0 < b := lt_of_lt_of_le hB (le_max_left _ _)
    have hs1_2lam : 2 * lam ≤ s₁ := le_max_right _ _
    have hb_2lam : 2 * lam ≤ b := le_max_right _ _
    have hs1b_lt : s₁ + b < T := by
      have : s₂ = T - b := rfl
      linarith
    let G (t : ℝ) : ℝ :=
      1 - lam / s₁ - lam / b +
      (Real.sqrt (1 - 4 * lam / t) / 4) *
        (Real.log ((Real.sqrt (1 - 4 * lam / t) + (1 - 2 * b / t)) /
                   (Real.sqrt (1 - 4 * lam / t) - (1 - 2 * b / t))) +
         Real.log ((Real.sqrt (1 - 4 * lam / t) + (1 - 2 * s₁ / t)) /
                   (Real.sqrt (1 - 4 * lam / t) - (1 - 2 * s₁ / t))))
    have hF_eq_G : ∀ t : ℝ, T ≤ t →
        (cutWeight t s₁ - lam) / s₁ + (cutWeight t (t - b) - lam) / (t - (t - b)) +
          hybridAntideriv t ((t / 2) * Real.sqrt (1 - 4 * lam / t)) (t - b) -
          hybridAntideriv t ((t / 2) * Real.sqrt (1 - 4 * lam / t)) s₁ = G t := by
      intro t ht
      have ht_pos : 0 < t := by linarith
      have ht0 : t ≠ 0 := ne_of_gt ht_pos
      set rt := Real.sqrt (1 - 4 * lam / t)
      have hrad_pos : 0 < 1 - 4 * lam / t := by
        have : 4 * lam / t < 1 := by rw [div_lt_one ht_pos]; linarith
        linarith
      have hrt_pos : 0 < rt := Real.sqrt_pos.mpr hrad_pos
      have hrt_sq : rt ^ 2 = 1 - 4 * lam / t := Real.sq_sqrt (le_of_lt hrad_pos)
      have hrb_gt : |1 - 2 * b / t| < rt := by
        have hsq : (1 - 2 * b / t) ^ 2 < rt ^ 2 := by
          rw [hrt_sq]
          have h1 : 0 < b - lam - b ^ 2 / t := by
            have hlt : b < t - s₁ := by linarith
            have hb_lt_t : b < t := by linarith
            have hmul : b * (t - b) - lam * t = (b - 2 * lam) * (t - b) + lam * (t - 2 * b) := by ring
            have hcheck : 0 < 4 * (b * (t - b) - lam * t) := by
              have h2 : (t - 2 * b) ^ 2 < t * (t - 4 * lam) := by
                have hlo : 2 * lam ≤ b := hb_2lam
                have hhi : b < t - 2 * lam := by linarith
                nlinarith
              nlinarith
            have : (b - lam - b ^ 2 / t) * t = b * (t - b) - lam * t := by field_simp [ht0]; ring
            nlinarith
          have : rt ^ 2 - (1 - 2 * b / t) ^ 2 = 4 / t * (b - lam - b ^ 2 / t) := by
            rw [hrt_sq]; field_simp [ht0]; ring
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) ht_pos]
        exact abs_lt_of_sq_lt_sq hsq (le_of_lt hrt_pos)
      have hrs1_gt : |1 - 2 * s₁ / t| < rt := by
        have hsq : (1 - 2 * s₁ / t) ^ 2 < rt ^ 2 := by
          rw [hrt_sq]
          have h1 : 0 < s₁ - lam - s₁ ^ 2 / t := by
            have hcheck : 0 < 4 * (s₁ * (t - s₁) - lam * t) := by
              have hhi : s₁ < t - 2 * lam := by linarith
              have h2 : (t - 2 * s₁) ^ 2 < t * (t - 4 * lam) := by nlinarith
              nlinarith
            have : (s₁ - lam - s₁ ^ 2 / t) * t = s₁ * (t - s₁) - lam * t := by field_simp [ht0]; ring
            nlinarith
          have : rt ^ 2 - (1 - 2 * s₁ / t) ^ 2 = 4 / t * (s₁ - lam - s₁ ^ 2 / t) := by
            rw [hrt_sq]; field_simp [ht0]; ring
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) ht_pos]
        exact abs_lt_of_sq_lt_sq hsq (le_of_lt hrt_pos)
      have harg1 : ((t / 2) * rt + (t - b - t / 2)) / ((t / 2) * rt - (t - b - t / 2)) =
          (rt + (1 - 2 * b / t)) / (rt - (1 - 2 * b / t)) := by
        have hden : rt - (1 - 2 * b / t) ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hrb_gt).2])
        field_simp [ht0, hden]; ring
      have harg2 : ((t / 2) * rt + (s₁ - t / 2)) / ((t / 2) * rt - (s₁ - t / 2)) =
          ((rt + (1 - 2 * s₁ / t)) / (rt - (1 - 2 * s₁ / t)))⁻¹ := by
        have hden1 : rt - (1 - 2 * s₁ / t) ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hrs1_gt).2])
        have hden2 : rt + (1 - 2 * s₁ / t) ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hrs1_gt).1])
        rw [inv_div]; field_simp [ht0, hden1, hden2]; ring
      have htb : t - (t - b) = b := by ring
      have hrt_def : Real.sqrt (1 - 4 * lam / t) = rt := rfl
      unfold hybridAntideriv cutWeight G
      simp only [hrt_def]
      rw [htb, harg1, harg2, Real.log_inv]
      set L1 := Real.log ((rt + (1 - 2 * b / t)) / (rt - (1 - 2 * b / t)))
      set L2 := Real.log ((rt + (1 - 2 * s₁ / t)) / (rt - (1 - 2 * s₁ / t)))
      field_simp [ht0, ne_of_gt hs1_pos, ne_of_gt hb_pos]
      ring
    have hG_deriv : ∀ t ∈ Set.Icc T T',
        ∃ dG : ℝ, 0 ≤ dG ∧ HasDerivAt G dG t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := ne_of_gt ht_pos
      set rt := Real.sqrt (1 - 4 * lam / t)
      have hrad_pos : 0 < 1 - 4 * lam / t := by
        have : 4 * lam / t < 1 := by rw [div_lt_one ht_pos]; linarith [ht.1]
        linarith
      have hrt_pos : 0 < rt := Real.sqrt_pos.mpr hrad_pos
      have hrt_sq : rt ^ 2 = 1 - 4 * lam / t := Real.sq_sqrt (le_of_lt hrad_pos)
      have hpair_pos : ∀ u : ℝ, 0 < u → 2 * lam ≤ u → u < t - 2 * lam →
          0 < rt + (1 - 2 * u / t) ∧ 0 < rt - (1 - 2 * u / t) ∧
          0 < rt ^ 2 - (1 - 2 * u / t) ^ 2 := by
        intro u hu0 hu1 hu2
        have hsq : (1 - 2 * u / t) ^ 2 < rt ^ 2 := by
          rw [hrt_sq]
          have h1 : (t - 2 * u) ^ 2 < t * (t - 4 * lam) := by nlinarith
          have : (1 - 4 * lam / t) - (1 - 2 * u / t) ^ 2 =
              (t * (t - 4 * lam) - (t - 2 * u) ^ 2) / t ^ 2 := by field_simp [ht0]
          linarith [div_pos (sub_pos.mpr h1) (sq_pos_of_pos ht_pos)]
        have habs := abs_lt_of_sq_lt_sq hsq (le_of_lt hrt_pos)
        exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2], by linarith⟩
      obtain ⟨hb_p, hb_m, hb_d⟩ := hpair_pos b hb_pos hb_2lam (by linarith [ht.1])
      obtain ⟨hs_p, hs_m, hs_d⟩ := hpair_pos s₁ hs1_pos hs1_2lam (by linarith [ht.1])
      have hdt : HasDerivAt (fun x => Real.sqrt (1 - 4 * lam / x)) ((2 * lam / t ^ 2) / rt) t := by
        have h1 : HasDerivAt (fun x => 1 - 4 * lam / x) (4 * lam / t ^ 2) t := by
          have hinv := ((hasDerivAt_inv ht0).const_mul (4 * lam)).const_sub 1
          refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
          · simp only [div_eq_mul_inv]
          · ring
        have hsq := h1.sqrt (ne_of_gt hrad_pos)
        refine hsq.congr_deriv ?_
        have hrt_def : Real.sqrt (1 - 4 * lam / t) = rt := rfl
        rw [hrt_def]
        field_simp [ne_of_gt hrt_pos, ht0]; ring
      have hlog_deriv : ∀ u : ℝ, 0 < rt + (1 - 2 * u / t) → 0 < rt - (1 - 2 * u / t) →
          HasDerivAt (fun x => Real.log ((Real.sqrt (1 - 4 * lam / x) + (1 - 2 * u / x)) /
            (Real.sqrt (1 - 4 * lam / x) - (1 - 2 * u / x))))
            ((2 * (rt * (2 * u / t ^ 2) - (1 - 2 * u / t) * ((2 * lam / t ^ 2) / rt))) /
              (rt ^ 2 - (1 - 2 * u / t) ^ 2)) t := by
        intro u hup hum
        have hdu : HasDerivAt (fun x => 1 - 2 * u / x) (2 * u / t ^ 2) t := by
          have hinv := ((hasDerivAt_inv ht0).const_mul (2 * u)).const_sub 1
          refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
          · simp only [div_eq_mul_inv]
          · ring
        have h1 := hdt.add hdu
        have h2 := hdt.sub hdu
        have hdiv := h1.div h2 (ne_of_gt hum)
        have hlog := hdiv.log (ne_of_gt (div_pos hup hum))
        refine hlog.congr_deriv ?_
        have hrt_def : Real.sqrt (1 - 4 * lam / t) = rt := rfl
        simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, hrt_def]
        have hp0 := ne_of_gt hup
        have hm0 := ne_of_gt hum
        have hd0 : rt ^ 2 - (1 - 2 * u / t) ^ 2 ≠ 0 := by
          have : rt ^ 2 - (1 - 2 * u / t) ^ 2 = (rt + (1 - 2 * u / t)) * (rt - (1 - 2 * u / t)) := by ring
          rw [this]; exact mul_ne_zero hp0 hm0
        field_simp [hp0, hm0, hd0, ne_of_gt hrt_pos, ht0]
        ring
      have hlb := hlog_deriv b hb_p hb_m
      have hls := hlog_deriv s₁ hs_p hs_m
      let Lsum : ℝ :=
        Real.log ((rt + (1 - 2 * b / t)) / (rt - (1 - 2 * b / t))) +
        Real.log ((rt + (1 - 2 * s₁ / t)) / (rt - (1 - 2 * s₁ / t)))
      let termB : ℝ := (b - lam - 2 * b * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * b / t) ^ 2))
      let termS : ℝ := (s₁ - lam - 2 * s₁ * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2))
      let dG : ℝ := (lam / (2 * t ^ 2 * rt)) * Lsum + (termB + termS)
      refine ⟨dG, ?_, ?_⟩
      · have hLsum_pos : 0 < Lsum := by
          dsimp only [Lsum]
          rw [← Real.log_mul (ne_of_gt (div_pos hb_p hb_m)) (ne_of_gt (div_pos hs_p hs_m))]
          apply Real.log_pos
          rw [div_mul_div_comm, one_lt_div (mul_pos hb_m hs_m)]
          have hsum_r : 0 < (1 - 2 * b / t) + (1 - 2 * s₁ / t) := by
            have : (1 - 2 * b / t) + (1 - 2 * s₁ / t) = 2 * (t - (s₁ + b)) / t := by
              field_simp [ht0]; ring
            rw [this]; exact div_pos (by linarith [ht.1]) ht_pos
          have hid : (rt + (1 - 2 * b / t)) * (rt + (1 - 2 * s₁ / t)) -
              (rt - (1 - 2 * b / t)) * (rt - (1 - 2 * s₁ / t)) =
              2 * rt * ((1 - 2 * b / t) + (1 - 2 * s₁ / t)) := by ring
          nlinarith [mul_pos hrt_pos hsum_r]
        have htB_nn : 0 ≤ termB := by
          apply div_nonneg _ (mul_nonneg (sq_nonneg _) (le_of_lt hb_d))
          have h1 : b - lam - 2 * b * lam / t =
              (b - 2 * lam) * (1 - 2 * lam / t) + lam * (1 - 4 * lam / t) := by field_simp [ht0]; ring
          rw [h1]
          have h2 : 0 ≤ 1 - 2 * lam / t := by
            have : 2 * lam / t < 1 := by rw [div_lt_one ht_pos]; linarith [ht.1]
            linarith
          exact add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg hlam0 (le_of_lt hrad_pos))
        have htS_nn : 0 ≤ termS := by
          apply div_nonneg _ (mul_nonneg (sq_nonneg _) (le_of_lt hs_d))
          have h1 : s₁ - lam - 2 * s₁ * lam / t =
              (s₁ - 2 * lam) * (1 - 2 * lam / t) + lam * (1 - 4 * lam / t) := by field_simp [ht0]; ring
          rw [h1]
          have h2 : 0 ≤ 1 - 2 * lam / t := by
            have : 2 * lam / t < 1 := by rw [div_lt_one ht_pos]; linarith [ht.1]
            linarith
          exact add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg hlam0 (le_of_lt hrad_pos))
        have hfirst_nn : 0 ≤ (lam / (2 * t ^ 2 * rt)) * Lsum :=
          mul_nonneg (div_nonneg hlam0 (by positivity)) (le_of_lt hLsum_pos)
        linarith
      · have hmul := (hdt.div_const 4).mul (hlb.add hls)
        have hfull := hmul.const_add (1 - lam / s₁ - lam / b)
        refine hfull.congr_deriv ?_
        dsimp only [dG, Lsum, termB, termS]
        have hb0 := ne_of_gt hb_d
        have hs0 := ne_of_gt hs_d
        have hrt0 := ne_of_gt hrt_pos
        have hnumB : rt * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt)) =
            2 * (b - lam - 2 * b * lam / t) / t ^ 2 := by
          have : rt * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt)) =
              rt ^ 2 * (2 * b / t ^ 2) - (1 - 2 * b / t) * (2 * lam / t ^ 2) := by
            field_simp [hrt0, ht0]
          rw [this, hrt_sq]; field_simp [ht0]; ring
        have hnumS : rt * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt)) =
            2 * (s₁ - lam - 2 * s₁ * lam / t) / t ^ 2 := by
          have : rt * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt)) =
              rt ^ 2 * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * (2 * lam / t ^ 2) := by
            field_simp [hrt0, ht0]
          rw [this, hrt_sq]; field_simp [ht0]; ring
        have hsplit : (rt / 4) *
            ((2 * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt))) / (rt ^ 2 - (1 - 2 * b / t) ^ 2) +
             (2 * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt))) / (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) =
            (b - lam - 2 * b * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * b / t) ^ 2)) +
            (s₁ - lam - 2 * s₁ * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) := by
          have h1 : (rt / 4) * ((2 * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt))) /
              (rt ^ 2 - (1 - 2 * b / t) ^ 2)) =
              (b - lam - 2 * b * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * b / t) ^ 2)) := by
            have hpull : (rt / 4) * ((2 * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt))) /
                (rt ^ 2 - (1 - 2 * b / t) ^ 2)) =
                (rt * (rt * (2 * b / t ^ 2) - (1 - 2 * b / t) * ((2 * lam / t ^ 2) / rt))) /
                  (2 * (rt ^ 2 - (1 - 2 * b / t) ^ 2)) := by field_simp [hb0]; ring
            rw [hpull, hnumB]; field_simp [hb0, ht0]
          have h2 : (rt / 4) * ((2 * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt))) /
              (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) =
              (s₁ - lam - 2 * s₁ * lam / t) / (t ^ 2 * (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) := by
            have hpull : (rt / 4) * ((2 * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt))) /
                (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) =
                (rt * (rt * (2 * s₁ / t ^ 2) - (1 - 2 * s₁ / t) * ((2 * lam / t ^ 2) / rt))) /
                  (2 * (rt ^ 2 - (1 - 2 * s₁ / t) ^ 2)) := by field_simp [hs0]; ring
            rw [hpull, hnumS]; field_simp [hs0, ht0]
          rw [mul_add, h1, h2]
        have h1 : (2 * lam / t ^ 2 / rt / 4) * Lsum = lam / (2 * t ^ 2 * rt) * Lsum := by
          field_simp [ht0, hrt0]; ring
        have hrt_def : Real.sqrt (1 - 4 * lam / t) = rt := rfl
        simp only [Pi.add_apply, hrt_def]
        dsimp only [Lsum] at h1
        linarith [hsplit, h1]
    have hmono : MonotoneOn G (Set.Icc T T') := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc T T')
      · intro t ht
        rcases hG_deriv t ht with ⟨_, _, hd⟩
        exact hd.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases hG_deriv t (Set.Ioo_subset_Icc_self ht) with ⟨_, _, hd⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases hG_deriv t (Set.Ioo_subset_Icc_self ht) with ⟨dG, hnn, hd⟩
        rwa [hd.deriv]
    have hTT' : T ≤ T' := by dsimp only [T']; linarith
    have hle := hmono (Set.left_mem_Icc.mpr hTT') (Set.right_mem_Icc.mpr hTT') hTT'
    have hL := hF_eq_G T (le_refl T)
    have hR := hF_eq_G T' hTT'
    dsimp only [s₂, s₂', b, c, c'] at hL hR ⊢
    linarith

theorem lem_hybrid_envelope_proved :
    (∀ T lam s : ℝ, 0 < T → 0 ≤ lam → lam < T / 4 →
      let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
      |s - T / 2| < c →
      HasDerivAt (hybridAntideriv T c)
        ((1 - 2 * s / T) ^ 2 / (4 * (cutWeight T s - lam))) s) ∧
    (∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) (A B lam : ℝ),
      let T := cfg.totalMass
      0 < A → A ≤ ord.stepMass a idx0_13 →
      0 < B → B ≤ ord.stepMass a idx12_13 →
      0 ≤ lam → lam < T / 4 →
      let s₁ := max A (2 * lam)
      let s₂ := T - max B (2 * lam)
      s₁ < s₂ →
      let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
      ord.axisEnergy a ≤
        (cutWeight T s₁ - lam) / s₁ + (cutWeight T s₂ - lam) / (T - s₂) +
          hybridAntideriv T c s₂ - hybridAntideriv T c s₁ + lam * cfg.L a) ∧
    (∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7) (R : ℝ),
      1 < R →
      ord.axisEnergy a ≤ spanA R + spanB R * cfg.totalMass * cfg.L a) ∧
    (∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg) (a : Fin 7),
      ord.axisEnergy a ≤
        1 + (1 / 4) * (endpointLog cfg.totalMass (ord.stepMass a idx0_13) +
                       endpointLog cfg.totalMass (ord.stepMass a idx12_13))) ∧
    (∀ T Δ A B lam : ℝ, 0 < T → 0 ≤ Δ → 0 < A → 0 < B → 0 ≤ lam → lam < T / 4 →
      let s₁ := max A (2 * lam)
      let s₂ := T - max B (2 * lam)
      let T' := T + Δ
      let s₂' := T' - max B (2 * lam)
      s₁ < s₂ →
      let c := (T / 2) * Real.sqrt (1 - 4 * lam / T)
      let c' := (T' / 2) * Real.sqrt (1 - 4 * lam / T')
      (cutWeight T s₁ - lam) / s₁ + (cutWeight T s₂ - lam) / (T - s₂) +
          hybridAntideriv T c s₂ - hybridAntideriv T c s₁ ≤
      (cutWeight T' s₁ - lam) / s₁ + (cutWeight T' s₂' - lam) / (T' - s₂') +
          hybridAntideriv T' c' s₂' - hybridAntideriv T' c' s₁) :=
  ⟨fun _ _ _ hT hlam0 hlam hs => hybridAntideriv_hasDerivAt hT hlam0 hlam hs,
   fun cfg ord a A B lam hA hAA hB hBB hlam0 hlam hs12 =>
     hybrid_part2 cfg ord a A B lam hA hAA hB hBB hlam0 hlam hs12,
   fun cfg ord a R hR => hybrid_part3 cfg ord a R hR,
   fun cfg ord a => hybrid_part4 cfg ord a,
   fun T Δ A B lam hT hΔ hA hB hlam0 hlam hs12 =>
     hybrid_part5 T Δ A B lam hT hΔ hA hB hlam0 hlam hs12⟩

/-! ## C17: Appendices A.2 & A.3 — Paid Affine Bounds, Local Drops, and Direct Floors -/

theorem app_a2_a3_affine_and_floors_proved :
    (∀ R A B p s h : ℝ, 0 < R → A ^ 2 + B ^ 2 = 1 → 0 < B → 0 ≤ p → 0 ≤ h →
      let g := (1 : ℝ) / 4 - R ^ 2
      let L (t : ℝ) := (R - A * (t - 1 / 2)) / B
      L s - (1 - Real.sqrt (max 0 (1 - p / R ^ 2))) * L (1 / 2) ≤ h →
      s * (1 - s) - g - p ≤ h ^ 2) ∧
    (∀ h hL hR dL dR u : ℝ, 0 < dL → 0 < dR →
      ((h - hL) ^ 2 / dL + (hR - h) ^ 2 / dR) -
        (((h - u) - hL) ^ 2 / dL + (hR - (h - u)) ^ 2 / dR) =
      2 * u * ((h - hL) / dL - (hR - h) / dR) - u ^ 2 * (1 / dL + 1 / dR)) ∧
    (∀ hL h1 h2 hR dL dM dR u1 u2 : ℝ, 0 < dL → 0 < dM → 0 < dR → 0 ≤ u1 → 0 ≤ u2 →
      let base := (h1 - hL) ^ 2 / dL + (h2 - h1) ^ 2 / dM + (hR - h2) ^ 2 / dR
      let both := ((h1 - u1) - hL) ^ 2 / dL + ((h2 - u2) - (h1 - u1)) ^ 2 / dM +
                    (hR - (h2 - u2)) ^ 2 / dR
      let sav1 := (h1 - hL) ^ 2 / dL + (h2 - h1) ^ 2 / dM -
                    (((h1 - u1) - hL) ^ 2 / dL + (h2 - (h1 - u1)) ^ 2 / dM)
      let sav2 := (h2 - h1) ^ 2 / dM + (hR - h2) ^ 2 / dR -
                    (((h2 - u2) - h1) ^ 2 / dM + (hR - (h2 - u2)) ^ 2 / dR)
      base - both = sav1 + sav2 + 2 * u1 * u2 / dM ∧ 0 ≤ 2 * u1 * u2 / dM) ∧
    (∀ (l u μ : Fin 15 → ℝ) (i j : Fin 15), i ≠ j →
      (∀ k, 2 ≤ l k ∧ l k ≤ μ k ∧ μ k ≤ u k ∧ u k ≤ 12) →
      let sumL := ∑ k ∈ (Finset.univ.erase i).erase j, l k
      let sumU := ∑ k ∈ (Finset.univ.erase i).erase j, u k
      let sMinus := (l i + l j) / (l i + l j + sumU)
      let sPlus := (u i + u j) / (u i + u j + sumL)
      let sTrue := (μ i + μ j) / (∑ k : Fin 15, μ k)
      let ρ := (l i / (l i + u j)) ^ 2
      sMinus ≤ sTrue ∧ sTrue ≤ sPlus ∧ sPlus ≤ 12 / 25 ∧
      ∀ (B z h : ℝ) (f w : ℕ),
        0 ≤ B → 0 ≤ z →
        (f : ℝ) ≤ (heightScaleK : ℝ) * Real.sqrt B →
        (w : ℝ) ≤ (weightScaleW : ℝ) * ρ * ((f : ℝ) / (heightScaleK : ℝ)) ^ 2 →
        z ≤ (w : ℝ) / (weightScaleW : ℝ) →
        let c := Nat.ceil ((heightScaleK : ℝ) * Real.sqrt (z / ρ))
        c ≤ f ∧ ((c : ℝ) / (heightScaleK : ℝ) ≤ h → z ≤ (μ i / (μ i + μ j)) ^ 2 * h ^ 2)) ∧
    (∀ R H P M D₀ : ℝ, 0 ≤ H → H ≤ R → 0 ≤ P → P ≤ M → 0 ≤ D₀ →
      D₀ ≤ R - Real.sqrt (max 0 (R ^ 2 - P)) →
      H ^ 2 - (max 0 (H - D₀)) ^ 2 ≤ 2 * R * D₀ - D₀ ^ 2 ∧
      2 * R * D₀ - D₀ ^ 2 ≤ P ∧ P ≤ M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R A B p s h hR hAB hB hp hh g L haff
    by_cases hpR : R ^ 2 ≤ p
    · have : s * (1 - s) - g - p = R ^ 2 - p - (s - 1 / 2) ^ 2 := by dsimp only [g]; ring
      nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg h]
    · push Not at hpR
      have h1p_pos : 0 < 1 - p / R ^ 2 := by
        rw [sub_pos, div_lt_one (sq_pos_of_pos hR)]; exact hpR
      rw [max_eq_right (le_of_lt h1p_pos)] at haff
      set r := R * Real.sqrt (1 - p / R ^ 2)
      have hr_pos : 0 < r := mul_pos hR (Real.sqrt_pos.mpr h1p_pos)
      have hr_sq : r ^ 2 = R ^ 2 - p := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt (le_of_lt h1p_pos)]
        field_simp [ne_of_gt hR]
      have hlin : r ≤ A * (s - 1 / 2) + B * h := by
        have hLsimp : L s - (1 - Real.sqrt (1 - p / R ^ 2)) * L (1 / 2) =
            (r - A * (s - 1 / 2)) / B := by
          dsimp only [L, r]; field_simp [ne_of_gt hB]; ring
        rw [hLsimp, div_le_iff₀ hB] at haff
        linarith
      have hcs : (A * (s - 1 / 2) + B * h) ^ 2 ≤ (s - 1 / 2) ^ 2 + h ^ 2 := by
        have : (A ^ 2 + B ^ 2) * ((s - 1 / 2) ^ 2 + h ^ 2) - (A * (s - 1 / 2) + B * h) ^ 2 =
            (A * h - B * (s - 1 / 2)) ^ 2 := by ring
        rw [hAB, one_mul] at this
        nlinarith [sq_nonneg (A * h - B * (s - 1 / 2))]
      have hr2_le : r ^ 2 ≤ (A * (s - 1 / 2) + B * h) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos (lt_of_lt_of_le hr_pos hlin)]; exact hlin)
      have hid : s * (1 - s) - g - p = r ^ 2 - (s - 1 / 2) ^ 2 := by dsimp only [g]; linarith [hr_sq]
      linarith
  · intro h hL hR dL dR u hdL hdR
    field_simp [ne_of_gt hdL, ne_of_gt hdR]; ring
  · intro hL h1 h2 hR dL dM dR u1 u2 hdL hdM hdR hu1 hu2
    refine ⟨?_, by positivity⟩
    field_simp [ne_of_gt hdL, ne_of_gt hdM, ne_of_gt hdR]; ring
  · intro l u μ i j hij hlu sumL sumU sMinus sPlus sTrue ρ
    let rem : Finset (Fin 15) := (Finset.univ.erase i).erase j
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hrem_card : rem.card = 13 := by
      dsimp only [rem]
      rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    let sumμ : ℝ := ∑ k ∈ rem, μ k
    have hT_split : ∑ k : Fin 15, μ k = μ i + μ j + sumμ := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 15)) μ (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) μ hj_in
      dsimp only [sumμ, rem]; linarith
    have hsumL_le : sumL ≤ sumμ := Finset.sum_le_sum fun k _ => (hlu k).2.1
    have hsumμ_le : sumμ ≤ sumU := Finset.sum_le_sum fun k _ => (hlu k).2.2.1
    have hsumL_ge26 : 26 ≤ sumL := by
      calc (26 : ℝ) = ∑ _k ∈ rem, (2 : ℝ) := by rw [Finset.sum_const, hrem_card, nsmul_eq_mul]; norm_num
        _ ≤ sumL := Finset.sum_le_sum fun k _ => (hlu k).1
    have hli_ge2 : 2 ≤ l i := (hlu i).1
    have hlj_ge2 : 2 ≤ l j := (hlu j).1
    have hμi_ge : l i ≤ μ i ∧ μ i ≤ u i := ⟨(hlu i).2.1, (hlu i).2.2.1⟩
    have hμj_ge : l j ≤ μ j ∧ μ j ≤ u j := ⟨(hlu j).2.1, (hlu j).2.2.1⟩
    have hui_le12 : u i ≤ 12 := (hlu i).2.2.2
    have huj_le12 : u j ≤ 12 := (hlu j).2.2.2
    have hs1 : sMinus ≤ sTrue := by
      dsimp only [sMinus, sTrue]; rw [hT_split]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hs2 : sTrue ≤ sPlus := by
      dsimp only [sTrue, sPlus]; rw [hT_split]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hs3 : sPlus ≤ 12 / 25 := by
      dsimp only [sPlus]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    refine ⟨hs1, hs2, hs3, ?_⟩
    intro B z h f w hB hz _ hw_le hz_le c
    have hρ_pos : 0 < ρ := sq_pos_of_pos (div_pos (by linarith) (by linarith))
    have hK_pos : (0 : ℝ) < (heightScaleK : ℝ) := by unfold heightScaleK; positivity
    have hW_pos : (0 : ℝ) < (weightScaleW : ℝ) := by unfold weightScaleW; positivity
    have hcf : c ≤ f := by
      dsimp only [c]
      rw [Nat.ceil_le]
      have hz_f : z ≤ ρ * ((f : ℝ) / (heightScaleK : ℝ)) ^ 2 := by
        have h1 : (w : ℝ) / (weightScaleW : ℝ) ≤ ρ * ((f : ℝ) / (heightScaleK : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hW_pos]; linarith
        exact le_trans hz_le h1
      have hdiv : z / ρ ≤ ((f : ℝ) / (heightScaleK : ℝ)) ^ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith)
      have hsqrt_f : Real.sqrt (z / ρ) ≤ (f : ℝ) / (heightScaleK : ℝ) := by
        calc Real.sqrt (z / ρ)
            ≤ Real.sqrt (((f : ℝ) / (heightScaleK : ℝ)) ^ 2) := Real.sqrt_le_sqrt hdiv
          _ = (f : ℝ) / (heightScaleK : ℝ) :=
            Real.sqrt_sq (div_nonneg (Nat.cast_nonneg f) (le_of_lt hK_pos))
      have hmul := mul_le_mul_of_nonneg_left hsqrt_f (le_of_lt hK_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at hmul
    refine ⟨hcf, fun hh_ge => ?_⟩
    have hc_ge : (heightScaleK : ℝ) * Real.sqrt (z / ρ) ≤ (c : ℝ) := Nat.le_ceil _
    have hsqrt_le : Real.sqrt (z / ρ) ≤ h := by
      have h1 : Real.sqrt (z / ρ) ≤ (c : ℝ) / (heightScaleK : ℝ) := by
        rw [le_div_iff₀ hK_pos]; linarith
      exact le_trans h1 hh_ge
    have hz_le_ρh2 : z ≤ ρ * h ^ 2 := by
      have hsq : z / ρ ≤ h ^ 2 := by
        have h1 : (Real.sqrt (z / ρ)) ^ 2 ≤ h ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (le_trans (Real.sqrt_nonneg _) hsqrt_le)]; exact hsqrt_le)
        rwa [Real.sq_sqrt (div_nonneg hz (le_of_lt hρ_pos))] at h1
      have := (div_le_iff₀ hρ_pos).mp hsq
      linarith
    have hρ_le_ratio : ρ ≤ (μ i / (μ i + μ j)) ^ 2 := by
      dsimp only [ρ]
      have h1 : l i / (l i + u j) ≤ μ i / (μ i + μ j) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
          abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
        exact h1)
    nlinarith [sq_nonneg h]
  · intro R H P M D₀ hH hHR hP hPM hD0 hD0_le
    have hD0_le_R : D₀ ≤ R := by linarith [Real.sqrt_nonneg (max 0 (R ^ 2 - P))]
    refine ⟨?_, ?_, hPM⟩
    · by_cases hHD : H ≤ D₀
      · rw [max_eq_left (sub_nonpos.mpr hHD)]
        nlinarith
      · push Not at hHD
        rw [max_eq_right (sub_nonneg.mpr (le_of_lt hHD))]
        nlinarith
    · by_cases hPR : R ^ 2 ≤ P
      · rw [max_eq_left (sub_nonpos.mpr hPR), Real.sqrt_zero, sub_zero] at hD0_le
        nlinarith [sq_nonneg (R - D₀)]
      · push Not at hPR
        rw [max_eq_right (sub_nonneg.mpr (le_of_lt hPR))] at hD0_le
        have h1 : Real.sqrt (R ^ 2 - P) ≤ R - D₀ := by linarith
        have h2 : R ^ 2 - P ≤ (R - D₀) ^ 2 := by
          have hsq : (Real.sqrt (R ^ 2 - P)) ^ 2 ≤ (R - D₀) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (R ^ 2 - P), h1]
          rwa [Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hPR))] at hsq
        nlinarith

/-! ## C18: Appendix A.4 & Table 3 — Exact Integer Arithmetic Soundness and 128-Bit Safety -/

theorem app_a4_integer_arithmetic_soundness_proved :
    (strictThreshold = 240518168576 ∧ heightScaleK = 4294967296 ∧ weightScaleW = 68719476736) ∧
    (∀ (L0 L1 s : ℝ) (a b r : ℕ), 0 ≤ s → s ≤ 1 → 0 ≤ L0 → 0 ≤ L1 →
      (heightScaleK : ℝ) * L0 ≤ (a : ℝ) → (a : ℝ) < (heightScaleK : ℝ) * L0 + 1 →
      (heightScaleK : ℝ) * L1 ≤ (b : ℝ) → (b : ℝ) < (heightScaleK : ℝ) * L1 + 1 →
      let Lbar := ((1 - s) * (a : ℝ) + s * (b : ℝ)) / (heightScaleK : ℝ)
      let Lmid := (L0 + L1) / 2
      (1 - s) * L0 + s * L1 ≤ Lbar ∧
      ((max (0 : ℤ) ((a : ℤ) + (b : ℤ) - 2) : ℝ) / (2 * (heightScaleK : ℝ))) ≤ Lmid ∧
      ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
        (heightScaleK : ℝ) * q ≤ (r : ℝ) → r ≤ heightScaleK →
        (((heightScaleK - r) * (a + b - 2) / (2 * heightScaleK) : ℕ) : ℝ) / (heightScaleK : ℝ) ≤
          (1 - q) * Lmid) ∧
    (∀ (V d : ℕ) (ΔH : ℤ), 0 < V → 0 < d →
      let exact := (((ΔH : ℝ) / ((V : ℝ) * (heightScaleK : ℝ))) ^ 2 / ((d : ℝ) / (V : ℝ))) *
        (scoreScale : ℝ)
      exact ≤ (((ΔH.natAbs ^ 2 + 2 ^ 30 * V * d - 1) / (2 ^ 30 * V * d) : ℕ) : ℝ)) ∧
    (∀ (V dL dR H HL HR u : ℕ), 0 < V → 0 < dL → 0 < dR →
      let D : ℤ := ((H : ℤ) - (HL : ℤ)) * (dR : ℤ) - ((HR : ℤ) - (H : ℤ)) * (dL : ℤ)
      0 < D → (u : ℤ) * ((dL : ℤ) + (dR : ℤ)) ≤ D →
      let num : ℕ := u * (2 * D.toNat - u * (dL + dR))
      let exact : ℝ :=
        (2 * ((u : ℝ) / ((V : ℝ) * (heightScaleK : ℝ))) *
          ((((H : ℝ) - (HL : ℝ)) / ((V : ℝ) * (heightScaleK : ℝ))) / ((dL : ℝ) / (V : ℝ)) -
           (((HR : ℝ) - (H : ℝ)) / ((V : ℝ) * (heightScaleK : ℝ))) / ((dR : ℝ) / (V : ℝ))) -
         ((u : ℝ) / ((V : ℝ) * (heightScaleK : ℝ))) ^ 2 *
          (1 / ((dL : ℝ) / (V : ℝ)) + 1 / ((dR : ℝ) / (V : ℝ)))) * (scoreScale : ℝ)
      ((num / (2 ^ 30 * V * dL * dR) : ℕ) : ℝ) ≤ exact) ∧
    (∀ {α : Type*} (S Q : Finset α) (fee : α → ℕ) (hS : S.Nonempty) (hSQ : S ⊆ Q),
      Q.inf' (hS.mono hSQ) fee ≤ S.inf' hS fee) ∧
    (∀ (N D' r : ℕ), 0 < D' →
      (((r = 0 ∧ N = 0) ∨ (1 ≤ r ∧ D' * (r - 1) ^ 2 < N ∧ N ≤ D' * r ^ 2)) ↔
      (r : ℝ) = (Nat.ceil (Real.sqrt ((N : ℝ) / (D' : ℝ))) : ℝ))) ∧
    (∀ (V dL dR H HL HR u : ℕ),
      V ≤ 184320 → dL + dR ≤ 36864 → 0 < dL + dR →
      H ≤ 23 * V * heightScaleK →
      let D : ℤ := (H : ℤ) * ((dL : ℤ) + (dR : ℤ)) - (HL : ℤ) * (dR : ℤ) - (HR : ℤ) * (dL : ℤ)
      0 < D → (u : ℤ) * ((dL : ℤ) + (dR : ℤ)) ≤ D →
      u * (2 * D.toNat - u * (dL + dR)) < 2 ^ 124) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold strictThreshold heightScaleK weightScaleW; norm_num
  · intro L0 L1 s a b r hs0 hs1 hL0 hL1 ha1 ha2 hb1 hb2 Lbar Lmid
    have hK_pos : (0 : ℝ) < (heightScaleK : ℝ) := by unfold heightScaleK; positivity
    have h1 : (1 - s) * L0 + s * L1 ≤ Lbar := by
      dsimp only [Lbar]
      rw [le_div_iff₀ hK_pos]
      nlinarith
    have h2 : ((max (0 : ℤ) ((a : ℤ) + (b : ℤ) - 2) : ℝ) / (2 * (heightScaleK : ℝ))) ≤ Lmid := by
      dsimp only [Lmid]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      by_cases hab2 : 2 ≤ a + b
      · have hge : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) - 2 := by
          have : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hab2
          linarith
        push_cast
        rw [max_eq_right hge]
        linarith
      · have hle : (a : ℝ) + (b : ℝ) - 2 ≤ 0 := by
          have : (a : ℝ) + (b : ℝ) ≤ 2 := by exact_mod_cast (show a + b ≤ 2 by omega)
          linarith
        push_cast
        rw [max_eq_left hle]
        nlinarith
    refine ⟨h1, h2, ?_⟩
    intro q hq0 hq1 hqr hrK
    have h2K_pos : (0 : ℝ) < ((2 * heightScaleK : ℕ) : ℝ) := by unfold heightScaleK; norm_num
    have hdiv_le : (((heightScaleK - r) * (a + b - 2) / (2 * heightScaleK) : ℕ) : ℝ) ≤
        (((heightScaleK - r) * (a + b - 2) : ℕ) : ℝ) / ((2 * heightScaleK : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2K_pos]
      exact_mod_cast Nat.div_mul_le_self _ _
    have hKr : ((heightScaleK - r : ℕ) : ℝ) ≤ (heightScaleK : ℝ) * (1 - q) := by
      rw [Nat.cast_sub hrK]; linarith
    have hab_le : ((a + b - 2 : ℕ) : ℝ) ≤ (heightScaleK : ℝ) * (L0 + L1) := by
      by_cases hab2 : 2 ≤ a + b
      · rw [Nat.cast_sub hab2]; push_cast; linarith
      · have : a + b - 2 = 0 := by omega
        rw [this, Nat.cast_zero]; nlinarith
    have hprod_le : (((heightScaleK - r) * (a + b - 2) : ℕ) : ℝ) ≤
        ((heightScaleK : ℝ) * (1 - q)) * ((heightScaleK : ℝ) * (L0 + L1)) := by
      push_cast
      exact mul_le_mul hKr hab_le (Nat.cast_nonneg _) (mul_nonneg (le_of_lt hK_pos) (by linarith))
    have hstep : (((heightScaleK - r) * (a + b - 2) / (2 * heightScaleK) : ℕ) : ℝ) / (heightScaleK : ℝ) ≤
        (((heightScaleK - r) * (a + b - 2) : ℕ) : ℝ) / ((2 * heightScaleK : ℕ) : ℝ) / (heightScaleK : ℝ) :=
      div_le_div_of_nonneg_right hdiv_le (le_of_lt hK_pos)
    have hstep2 : (((heightScaleK - r) * (a + b - 2) : ℕ) : ℝ) / ((2 * heightScaleK : ℕ) : ℝ) / (heightScaleK : ℝ) ≤
        (((heightScaleK : ℝ) * (1 - q)) * ((heightScaleK : ℝ) * (L0 + L1))) /
          ((2 * heightScaleK : ℕ) : ℝ) / (heightScaleK : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hprod_le (le_of_lt h2K_pos)) (le_of_lt hK_pos)
    have hsimp : (((heightScaleK : ℝ) * (1 - q)) * ((heightScaleK : ℝ) * (L0 + L1))) /
        ((2 * heightScaleK : ℕ) : ℝ) / (heightScaleK : ℝ) = (1 - q) * Lmid := by
      dsimp only [Lmid]; push_cast; field_simp [ne_of_gt hK_pos]
    linarith
  · intro V d ΔH hV hd
    let M : ℕ := 2 ^ 30 * V * d
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hexact_eq : (((ΔH : ℝ) / ((V : ℝ) * (heightScaleK : ℝ))) ^ 2 / ((d : ℝ) / (V : ℝ))) *
        (scoreScale : ℝ) = ((ΔH.natAbs ^ 2 : ℕ) : ℝ) / (M : ℝ) := by
      have hsq : ((ΔH : ℝ)) ^ 2 = ((ΔH.natAbs : ℝ)) ^ 2 := by
        rw [← sq_abs (ΔH : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hV)
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
      unfold heightScaleK scoreScale
      dsimp only [M]; push_cast
      rw [← hsq]
      field_simp [hV0, hd0]
      ring
    rw [hexact_eq, div_le_iff₀ hM_rpos]
    have hnat : ΔH.natAbs ^ 2 ≤ ((ΔH.natAbs ^ 2 + M - 1) / M) * M := by
      have hrem : (ΔH.natAbs ^ 2 + M - 1) % M < M := Nat.mod_lt _ hM_pos
      have hdiv := Nat.div_add_mod (ΔH.natAbs ^ 2 + M - 1) M
      have : M * ((ΔH.natAbs ^ 2 + M - 1) / M) = ((ΔH.natAbs ^ 2 + M - 1) / M) * M := mul_comm _ _
      omega
    exact_mod_cast hnat
  · intro V dL dR H HL HR u hV hdL hdR D hD huD num exact
    let M : ℕ := 2 ^ 30 * V * dL * dR
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hD_cast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (le_of_lt hD)
    have hD_rcast : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast hD_cast
    have hu_nat : u * (dL + dR) ≤ 2 * D.toNat := by
      have h1 : ((u * (dL + dR) : ℕ) : ℤ) ≤ ((2 * D.toNat : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat_le.mp h1
    have hnum_cast : (num : ℝ) = (u : ℝ) * (2 * (D : ℝ) - (u : ℝ) * ((dL : ℝ) + (dR : ℝ))) := by
      dsimp only [num]
      rw [Nat.cast_mul, Nat.cast_sub hu_nat]
      push_cast; rw [hD_rcast]
    have hexact_eq : exact = (num : ℝ) / (M : ℝ) := by
      rw [hnum_cast]
      have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hV)
      have hdL0 : (dL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdL)
      have hdR0 : (dR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdR)
      dsimp only [exact, D, M]
      unfold heightScaleK scoreScale
      push_cast
      field_simp [hV0, hdL0, hdR0]
      ring
    rw [hexact_eq, le_div_iff₀ hM_rpos]
    exact_mod_cast Nat.div_mul_le_self num M
  · intro α S Q fee hS hSQ
    exact Finset.inf'_mono fee hSQ hS
  · intro N D' r hD'
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
    have hD'_nn : (0 : ℝ) ≤ (D' : ℝ) := le_of_lt hD'_pos
    rw [Nat.cast_inj]
    constructor
    · intro h
      symm
      rcases h with ⟨rfl, rfl⟩ | ⟨hr1, hlt, hle⟩
      · simp
      · rw [Nat.ceil_eq_iff (by omega : r ≠ 0)]
        constructor
        · have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [Real.lt_sqrt hr1_nn, lt_div_iff₀ hD'_pos]
          have : ((D' * (r - 1) ^ 2 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
          push_cast at this; linarith
        · rw [Real.sqrt_le_left (Nat.cast_nonneg r), div_le_iff₀ hD'_pos]
          have : (N : ℝ) ≤ ((D' * r ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
          push_cast at this; linarith
    · intro heq
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, Nat.ceil_zero] at heq
        exact Or.inl ⟨heq, rfl⟩
      · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
        have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) / (D' : ℝ)) :=
          Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hN_pos) hD'_pos)
        have hr_pos : 0 < r := by rw [heq]; exact Nat.ceil_pos.mpr hsqrt_pos
        have hceil := (Nat.ceil_eq_iff (Nat.pos_iff_ne_zero.mp hr_pos)).mp heq.symm
        right
        refine ⟨hr_pos, ?_, ?_⟩
        · have h1 := hceil.1
          have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [Real.lt_sqrt hr1_nn, lt_div_iff₀ hD'_pos] at h1
          have h1' : ((D' * (r - 1) ^ 2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
          exact Nat.cast_lt.mp h1'
        · have h2 := hceil.2
          rw [Real.sqrt_le_left (Nat.cast_nonneg r), div_le_iff₀ hD'_pos] at h2
          have h2' : (N : ℝ) ≤ ((D' * r ^ 2 : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.cast_le.mp h2'
  · intro V dL dR H HL HR u hV hdLR hpos hH D hD huD
    have hD_cast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (le_of_lt hD)
    have hD_le : D.toNat ≤ H * (dL + dR) := by
      have : (D : ℤ) ≤ (H : ℤ) * ((dL : ℤ) + (dR : ℤ)) := by
        dsimp only [D]
        have h1 : (0 : ℤ) ≤ (HL : ℤ) * (dR : ℤ) := by positivity
        have h2 : (0 : ℤ) ≤ (HR : ℤ) * (dL : ℤ) := by positivity
        linarith
      have hcast : (D.toNat : ℤ) ≤ ((H * (dL + dR) : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat_le.mp hcast
    have hu_le : u * (dL + dR) ≤ D.toNat := by
      have h1 : ((u * (dL + dR) : ℕ) : ℤ) ≤ (D.toNat : ℤ) := by push_cast; linarith
      exact Int.ofNat_le.mp h1
    have hquad : u * (2 * D.toNat - u * (dL + dR)) * (dL + dR) ≤ D.toNat ^ 2 := by
      have h1 : (u * (dL + dR)) * (2 * D.toNat - u * (dL + dR)) ≤ D.toNat ^ 2 := by
        zify [show u * (dL + dR) ≤ 2 * D.toNat by omega]
        nlinarith [sq_nonneg ((D.toNat : ℤ) - (u : ℤ) * ((dL : ℤ) + (dR : ℤ)))]
      linarith [show u * (2 * D.toNat - u * (dL + dR)) * (dL + dR) =
        (u * (dL + dR)) * (2 * D.toNat - u * (dL + dR)) by ring]
    have hD2 : D.toNat ^ 2 ≤ H ^ 2 * (dL + dR) ^ 2 := by
      calc D.toNat ^ 2 ≤ (H * (dL + dR)) ^ 2 := Nat.pow_le_pow_left hD_le 2
        _ = H ^ 2 * (dL + dR) ^ 2 := by ring
    have hcancel : u * (2 * D.toNat - u * (dL + dR)) ≤ H ^ 2 * (dL + dR) := by
      have hmul : u * (2 * D.toNat - u * (dL + dR)) * (dL + dR) ≤ (H ^ 2 * (dL + dR)) * (dL + dR) := by
        calc u * (2 * D.toNat - u * (dL + dR)) * (dL + dR)
            ≤ D.toNat ^ 2 := hquad
          _ ≤ H ^ 2 * (dL + dR) ^ 2 := hD2
          _ = (H ^ 2 * (dL + dR)) * (dL + dR) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
    have hH_le : H ≤ 23 * 184320 * 2 ^ 32 := by
      unfold heightScaleK at hH
      calc H ≤ 23 * V * 2 ^ 32 := hH
        _ ≤ 23 * 184320 * 2 ^ 32 := by nlinarith
    have hH2 : H ^ 2 ≤ (23 * 184320 * 2 ^ 32) ^ 2 := Nat.pow_le_pow_left hH_le 2
    have hfin : H ^ 2 * (dL + dR) ≤ (23 * 184320 * 2 ^ 32) ^ 2 * 36864 :=
      Nat.mul_le_mul hH2 hdLR
    have hnum : (23 * 184320 * 2 ^ 32) ^ 2 * 36864 < 2 ^ 124 := by norm_num
    omega

end Kusner7D
end
