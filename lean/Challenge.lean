/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Kusner7D.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-!
# Comparator Challenge Surface

Statement-only Comparator challenge module for all 20 declarations of `Kusner7D`.
The 20 placeholders below are deliberate Comparator challenge slots; the proved library
in `Kusner7D/` and `Solution.lean` contains zero placeholders and zero custom
foundational declarations.
-/

theorem thm_lower_bound_14 :
    HasEquilateralSet 7 14 ∧
    ∀ c : ℝ, 0 < c → ∃ x : Fin 14 → Fin 7 → ℝ, IsEquilateral c x := by
  sorry

theorem clipping_construction
    (x : Fin 15 → Fin 7 → ℝ) (hx : IsEquilateral 1 x) :
    ∃ (cfg : ClippedConfig) (_ : AxisOrdering cfg) (c : Fin 15),
      cfg.C c = 0 ∧ cfg.r c = 1 / 2 := by
  sorry

theorem lem_radii (cfg : ClippedConfig) :
    (∀ k u v : Fin 15, k ≠ u → k ≠ v → u ≠ v → coordBoxDist cfg.y k u v = cfg.r k) ∧
    (∀ i : Fin 15, (1 : ℝ) / 12 ≤ cfg.r i ∧ cfg.r i ≤ 1 / 2) ∧
    (∀ a : Fin 7, ∀ e : Fin 15, (cfg.y e a = 0 ∨ cfg.y e a = cfg.L a) → cfg.L a ≤ cfg.r e) ∧
    (∀ a : Fin 7, ∀ i : Fin 15, cfg.L a ≤ 2 * cfg.r i) ∧
    (∀ i : Fin 15, 2 ≤ cfg.mu i ∧ cfg.mu i ≤ 12 ∧ (cfg.C i = 0 → cfg.mu i = 2)) := by
  sorry

theorem cut_energy_identity (cfg : ClippedConfig) (ord : AxisOrdering cfg) :
    0 < cfg.totalMass ∧
    (∀ a : Fin 7, (∀ k : Fin 12, 0 ≤ ord.gap a k) ∧ (∑ k : Fin 12, ord.gap a k) = cfg.L a) ∧
    (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i + cfg.mu j) / cfg.totalMass else 0) = 14 ∧
    (∑ i : Fin 15, ∑ j : Fin 15,
      if i < j then (cfg.mu i * cfg.mu j / cfg.totalMass) * l1Dist (cfg.y i) (cfg.y j) else 0) = 14 ∧
    ord.totalEnergy = 14 := by
  sorry

theorem owner_profiles_and_m12_transfer :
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
  sorry

theorem prop_isometry (cfg : ClippedConfig) (ord : AxisOrdering cfg) :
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
  sorry

theorem thm_finite_min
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
    (hg : ∀ b, 0 ≤ g b ∧ g b < 1 / 4)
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
  sorry

theorem thm_dim_free :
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
  sorry

theorem lem_list_vertex_characterization
    (m : ℕ) (hm : m ≤ 14) (l u : Fin 15 → ℝ)
    (hlu : ∀ i : Fin 15, 2 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 12)
    (hnon : ∀ i : Fin 15, m ≤ i.val → l i = 2 ∧ u i = 2)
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
  sorry

theorem prop_normalized_convexity
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (hm : m ≤ 14) (l u : Fin 15 → ℝ)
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
  sorry

theorem block_split_matching_separation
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
  sorry

theorem lem_boundary_coverage
    {n K : ℕ} (L U : Fin n → ℤ)
    (hL : Antitone L) (hU : Antitone U) (hLU : ∀ i, L i < U i)
    (l u : Fin K → Fin n → ℤ)
    (hl : ∀ k, Antitone (l k)) (hu : ∀ k, Antitone (u k))
    (hlu : ∀ k i, l k i < u k i)
    (hsub : ∀ k, orderedIntBox (l k) (u k) ⊆ orderedIntBox L U)
    (hdisj : ∀ a b : Fin K, a ≠ b →
      Disjoint (orderedIntBoxOpen (l a) (u a)) (orderedIntBoxOpen (l b) (u b)))
    (hcount : (∑ k : Fin K, (orderedBinStrings (l k) (u k)).ncard) =
      (orderedBinStrings L U).ncard) :
    (⋃ k : Fin K, orderedIntBox (l k) (u k)) = orderedIntBox L U := by
  sorry

theorem lem_zero_vertex_width_exclusion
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
  sorry

theorem thm_lower_two_exhibit_reduction (cfg : ClippedConfig) (hm : cfg.ownerCount ≤ 10) :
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
  sorry

theorem app_b2_span_inequalities (cfg : ClippedConfig) :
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
  sorry

theorem lem_hybrid_envelope :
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
          hybridAntideriv T' c' s₂' - hybridAntideriv T' c' s₁) := by
  sorry

theorem app_a2_a3_affine_and_floors :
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
  sorry

theorem app_a4_integer_arithmetic_soundness :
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
  sorry

theorem thm_main_kusner_7d (hclose : ExhaustiveRegimeClosure) :
    HasEquilateralSet 7 14 ∧ ∀ N : ℕ, 15 ≤ N → ¬ HasEquilateralSet 7 N := by
  sorry

theorem interfaces_nonvacuous :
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
  sorry

end Kusner7D
end
