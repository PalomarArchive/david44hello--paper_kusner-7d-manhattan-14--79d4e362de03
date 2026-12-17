/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Relation

@[expose] public section
noncomputable section
namespace Kusner7D

open scoped BigOperators Classical

/-!
# Core Definitions for Equilateral Sets in Seven-Dimensional Manhattan Space

Trust-surface definitions for coordinate clipping, star-metric cut energies, finite-minimum
cross-axis cancellation, chamber vertices, discrete-bin partitions, and integer-scaled
verification bounds.
-/

/-! ## Named Index Helpers (zero generated proof obligations in theorem signatures) -/

def idx0_15 : Fin 15 := ⟨0, by decide⟩
def idx1_15 : Fin 15 := ⟨1, by decide⟩
def idx7_15 : Fin 15 := ⟨7, by decide⟩
def idx9_15 : Fin 15 := ⟨9, by decide⟩
def idx13_15 : Fin 15 := ⟨13, by decide⟩
def idx14_15 : Fin 15 := ⟨14, by decide⟩

def idx0_13 : Fin 13 := ⟨0, by decide⟩
def idx12_13 : Fin 13 := ⟨12, by decide⟩

def idx0_12 : Fin 12 := ⟨0, by decide⟩
def idx11_12 : Fin 12 := ⟨11, by decide⟩

def idx5_7 : Fin 7 := ⟨5, by decide⟩

def interiorPos (p : Fin 11) : Fin 15 := ⟨p.val + 2, by omega⟩
def prefixBefore (p : Fin 11) : Fin 12 := p.castSucc
def prefixAfter (p : Fin 11) : Fin 12 := p.succ
def cutLeftPos (k : Fin 12) : Fin 15 := ⟨k.val + 1, by omega⟩
def cutRightPos (k : Fin 12) : Fin 15 := ⟨k.val + 2, by omega⟩
def evenRank7 (j : Fin 7) : Fin 15 := ⟨2 * j.val, by omega⟩
def evenRank5 (j : Fin 5) : Fin 15 := ⟨2 * j.val, by omega⟩
def castFin5to7 (j : Fin 5) : Fin 7 := ⟨j.val, by omega⟩

/-! ## Section 1: Manhattan Distance and Equilateral Sets -/

/-- The Manhattan (`ℓ₁`) distance between two points in `ℝ^d`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, |x a - y a|

/-- A family of `N` points in `ℝ^d` is equilateral at distance `c > 0` when every pair of
distinct indices lies at `ℓ₁`-distance `c`. -/
def IsEquilateral {d N : ℕ} (c : ℝ) (x : Fin N → Fin d → ℝ) : Prop :=
  0 < c ∧ ∀ i j : Fin N, i ≠ j → l1Dist (x i) (x j) = c

/-- Existence of an equilateral set of cardinality `N` in `ℓ₁^d`. -/
def HasEquilateralSet (d N : ℕ) : Prop :=
  ∃ (c : ℝ) (x : Fin N → Fin d → ℝ), IsEquilateral c x

/-! ## Section 2: Coordinate Clipping, Star Metric, and Cut Energy -/

/-- A clipped 15-point configuration in `ℝ^7`.
Each axis `a` has clipped interval `[0, L a]` with at least two labels at `0` and at least
two labels at `L a`; each label `i` loses total private-tip length `C i ≥ 0` and has radius
`r i = 1/2 - C i`, obeying the star-metric identity `d(i, j) = r_i + r_j` (`i ≠ j`), with an
injective signed-end assignment for owners (`C i > 0`) and at most 14 owners. -/
structure ClippedConfig where
  y : Fin 15 → Fin 7 → ℝ
  L : Fin 7 → ℝ
  C : Fin 15 → ℝ
  hL_nonneg : ∀ a, 0 ≤ L a
  hC_nonneg : ∀ i, 0 ≤ C i
  hy_mem : ∀ i a, 0 ≤ y i a ∧ y i a ≤ L a
  hstar : ∀ i j, i ≠ j → l1Dist (y i) (y j) = (1 / 2 - C i) + (1 / 2 - C j)
  hlow_two : ∀ a, ∃ i j : Fin 15, i ≠ j ∧ y i a = 0 ∧ y j a = 0
  hhigh_two : ∀ a, ∃ i j : Fin 15, i ≠ j ∧ y i a = L a ∧ y j a = L a
  howner_ends : ∃ (endOf : Fin 15 → Fin 7 × Bool),
    (∀ i, 0 < C i → y i (endOf i).1 = if (endOf i).2 then L (endOf i).1 else 0) ∧
    (∀ i j, 0 < C i → 0 < C j → endOf i = endOf j → i = j)
  howners_le : (Finset.univ.filter (fun i : Fin 15 => 0 < C i)).card ≤ 14

/-- Radius `r_i := 1/2 - C_i` of label `i` in a clipped configuration. -/
def ClippedConfig.r (cfg : ClippedConfig) (i : Fin 15) : ℝ :=
  1 / 2 - cfg.C i

/-- Reciprocal mass `μ_i := 1 / r_i` of label `i`. -/
def ClippedConfig.mu (cfg : ClippedConfig) (i : Fin 15) : ℝ :=
  (cfg.r i)⁻¹

/-- Total reciprocal mass `T := ∑_{i=0}^{14} μ_i`. -/
def ClippedConfig.totalMass (cfg : ClippedConfig) : ℝ :=
  ∑ i : Fin 15, cfg.mu i

/-- Set of owner labels (`C_i > 0`). -/
def ClippedConfig.ownerSet (cfg : ClippedConfig) : Finset (Fin 15) :=
  Finset.univ.filter (fun i : Fin 15 => 0 < cfg.C i)

/-- Number of owners `m ∈ {0, ..., 14}`. -/
def ClippedConfig.ownerCount (cfg : ClippedConfig) : ℕ :=
  cfg.ownerSet.card

/-- Total clipped span `W₀ := ∑_{a=0}^6 L_a`. -/
def ClippedConfig.totalWidth (cfg : ClippedConfig) : ℝ :=
  ∑ a : Fin 7, cfg.L a

/-- Coordinatewise `ℓ₁`-distance from `y k` to the coordinate box
`box(u, v) = ∏_a [min(y_a(u), y_a(v)), max(y_a(u), y_a(v))]`. -/
def coordBoxDist (y : Fin 15 → Fin 7 → ℝ) (k u v : Fin 15) : ℝ :=
  ∑ a : Fin 7,
    (max 0 (min (y u a) (y v a) - y k a) + max 0 (y k a - max (y u a) (y v a)))

/-- An ordering of the 15 labels on each axis consistent with `cfg.y`, grouping two labels
at `0` (positions `0, 1`), eleven interior singletons (`2..12`), and two labels at `L a`
(`13, 14`). -/
structure AxisOrdering (cfg : ClippedConfig) where
  perm : Fin 7 → Equiv.Perm (Fin 15)
  hmono : ∀ a, Monotone (fun p : Fin 15 => cfg.y (perm a p) a)
  hlow0 : ∀ a, cfg.y (perm a idx0_15) a = 0
  hlow1 : ∀ a, cfg.y (perm a idx1_15) a = 0
  hhigh13 : ∀ a, cfg.y (perm a idx13_15) a = cfg.L a
  hhigh14 : ∀ a, cfg.y (perm a idx14_15) a = cfg.L a

/-- Prefix `P_{a,k}` consisting of the first `k + 2` labels on axis `a` (`k = 0, ..., 11`). -/
def AxisOrdering.prefixSet {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (k : Fin 12) : Finset (Fin 15) :=
  Finset.univ.filter (fun i : Fin 15 => ((ord.perm a).symm i).val < k.val + 2)

/-- Gap `δ_{a,k} ≥ 0` between positions `k + 1` and `k + 2` (0-indexed) on axis `a`. -/
def AxisOrdering.gap {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (k : Fin 12) : ℝ :=
  cfg.y (ord.perm a (cutRightPos k)) a - cfg.y (ord.perm a (cutLeftPos k)) a

/-- Step label set `j ∈ {0, ..., 12}` on axis `a`: lower end pair (`j = 0`),
eleven interior singletons (`j = 1..11`), upper end pair (`j = 12`). -/
def AxisOrdering.stepSet {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (j : Fin 13) : Finset (Fin 15) :=
  if j.val = 0 then
    {ord.perm a idx0_15, ord.perm a idx1_15}
  else if hj : j.val ≤ 11 then
    {ord.perm a ⟨j.val + 1, by omega⟩}
  else
    {ord.perm a idx13_15, ord.perm a idx14_15}

/-- Ordered step mass `μ_{step, j}` on axis `a`. -/
def AxisOrdering.stepMass {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (j : Fin 13) : ℝ :=
  ∑ i ∈ ord.stepSet a j, cfg.mu i

/-- Step index (`0..12`) containing label `i` on axis `a`. -/
def AxisOrdering.stepOf {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (i : Fin 15) : Fin 13 :=
  let p := ((ord.perm a).symm i).val
  if p ≤ 1 then idx0_13
  else if hp : p ≤ 12 then ⟨p - 1, by omega⟩
  else idx12_13

/-- Cut-weight function `q_T(s) := s (T - s) / T`. -/
def cutWeight (T s : ℝ) : ℝ :=
  s * (T - s) / T

/-- Axis cut energy `E_a := ∑_{k=0}^{11} δ_{a,k} q_T(μ(P_{a,k}))`. -/
def AxisOrdering.axisEnergy {cfg : ClippedConfig} (ord : AxisOrdering cfg) (a : Fin 7) : ℝ :=
  ∑ k : Fin 12, ord.gap a k * cutWeight cfg.totalMass (∑ i ∈ ord.prefixSet a k, cfg.mu i)

/-- Total cut energy `∑_{a=0}^6 E_a`. -/
def AxisOrdering.totalEnergy {cfg : ClippedConfig} (ord : AxisOrdering cfg) : ℝ :=
  ∑ a : Fin 7, ord.axisEnergy a

/-- Boundary-extended trial height `φ_{-1} = 0`, `φ_k` (`0 ≤ k ≤ 11`), `φ_{12} = 0`. -/
def extHeight (φ : Fin 12 → ℝ) (idx : ℤ) : ℝ :=
  if h : 0 ≤ idx ∧ idx < 12 then φ ⟨idx.toNat, by omega⟩ else 0

/-- Piecewise-constant zero-mean trial vector `f^{(a)}_i = (φ_j - φ_{j-1}) / μ_{step, j}`. -/
def AxisOrdering.axisTestVec {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (a : Fin 7) (φ : Fin 12 → ℝ) (i : Fin 15) : ℝ :=
  let j := ord.stepOf a i
  (extHeight φ j.val - extHeight φ (j.val - 1)) / ord.stepMass a j

/-- Normalized leakage sum `Z_c(P) = T^{-1/2} ∑_{i ∈ P} μ_i f^{(c)}_i`. -/
def AxisOrdering.normLeakage {cfg : ClippedConfig} (ord : AxisOrdering cfg)
    (c : Fin 7) (φc : Fin 12 → ℝ) (P : Finset (Fin 15)) : ℝ :=
  (Real.sqrt cfg.totalMass)⁻¹ * ∑ i ∈ P, cfg.mu i * ord.axisTestVec c φc i

/-! ## Section 3: Direction Words, Payment Table, and Dimension-Free Path System -/

/-- Binary direction word `w ∈ {-, +}^{7 × 11}` (`false` = preceding cut,
`true` = following cut). -/
abbrev DirWord := Fin 7 → Fin 11 → Bool

/-- Two-donor cut payment rule `p_k(w)`.
`distinct = true` when the two adjacent interior donors are certified to have distinct home axes.
`a, b ≥ 0` are the committed receiving weights of the left and right adjacent interior donors
(`0` when absent at an end cut), and `inA, inB` record whether each donor points into the cut. -/
def pairPayment (distinct : Bool) (a b : ℝ) (inA inB : Bool) : ℝ :=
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

/-- Cut payment `p_{b,j}(w)` on axis `b`, cut `j ∈ {0, ..., 11}` given per-axis interior
commitment weights `wt b p ≥ 0` (`p : Fin 11`) and distinct-home certification flags
`sep b j` (for interior cuts `1 ≤ j ≤ 10`). -/
def cutPayment (wt : Fin 7 → Fin 11 → ℝ) (sep : Fin 7 → Fin 12 → Bool)
    (w : DirWord) (b : Fin 7) (j : Fin 12) : ℝ :=
  let a := if h : 0 < j.val then wt b ⟨j.val - 1, by omega⟩ else 0
  let inA := if h : 0 < j.val then w b ⟨j.val - 1, by omega⟩ else false
  let b' := if h : j.val < 11 then wt b ⟨j.val, h⟩ else 0
  let inB := if h : j.val < 11 then !(w b ⟨j.val, h⟩) else false
  pairPayment (sep b j) a b' inA inB

/-- Finite gap-weighted payment sum `P(w) = ∑_{b=0}^6 ∑_{j=0}^{11} δ_{b,j} p_{b,j}(w)`. -/
def totalPayment (δ : Fin 7 → Fin 12 → ℝ) (wt : Fin 7 → Fin 11 → ℝ)
    (sep : Fin 7 → Fin 12 → Bool) (w : DirWord) : ℝ :=
  ∑ b : Fin 7, ∑ j : Fin 12, δ b j * cutPayment wt sep w b j

/-- Orthogonal projection predicate on a real inner product space. -/
def IsOrthogonalProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) : Prop :=
  (∀ x y : H, inner ℝ (R x) y = inner ℝ x (R y)) ∧ (∀ x : H, R (R x) = R x)

/-- Two linear maps have mutually orthogonal ranges. -/
def OrthRanges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R₁ R₂ : H →L[ℝ] H) : Prop :=
  ∀ x y : H, inner ℝ (R₁ x) (R₂ y) = 0

/-- Expected payment `E(u, v)` for a general table `(A, B, C)` under the nested comparison. -/
def nestedExpPayment (A B C u v : ℝ) : ℝ :=
  if v ≤ u then A * (u - v) + C * v else B * (v - u) + C * u

/-- Dimension-free vertex-disjoint path system. -/
structure PathSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  numPaths : ℕ
  pathEdges : Fin numPaths → ℕ
  δ : (r : Fin numPaths) → Fin (pathEdges r + 1) → ℝ
  hδ_nonneg : ∀ r v, 0 ≤ δ r v
  commit : (r : Fin numPaths) → Fin (pathEdges r) → ℝ
  hcommit_nonneg : ∀ r e, 0 ≤ commit r e
  proj : (r : Fin numPaths) → Fin (pathEdges r) → (H →L[ℝ] H)
  hproj : ∀ r e, IsOrthogonalProj (proj r e)
  sep : (r : Fin numPaths) → Fin (pathEdges r + 1) → Bool
  hsep : ∀ r (v : Fin (pathEdges r + 1)) (h₁ : 0 < v.val) (h₂ : v.val < pathEdges r),
    sep r v = true →
      OrthRanges (proj r ⟨v.val - 1, by omega⟩) (proj r ⟨v.val, h₂⟩)

/-- Direction word on a general `PathSystem`: `false` directs edge `e = (e, e+1)` to vertex `e`,
`true` directs it to vertex `e + 1`. -/
def PathDirWord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : PathSystem H) : Type :=
  (r : Fin G.numPaths) → Fin (G.pathEdges r) → Bool

/-- Vertex payment on a general `PathSystem`. -/
def PathSystem.vertexPayment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : PathSystem H) (w : PathDirWord G) (r : Fin G.numPaths)
    (v : Fin (G.pathEdges r + 1)) : ℝ :=
  let a := if h : 0 < v.val then G.commit r ⟨v.val - 1, by omega⟩ else 0
  let inA := if h : 0 < v.val then w r ⟨v.val - 1, by omega⟩ else false
  let b := if h : v.val < G.pathEdges r then G.commit r ⟨v.val, h⟩ else 0
  let inB := if h : v.val < G.pathEdges r then !(w r ⟨v.val, h⟩) else false
  pairPayment (G.sep r v) a b inA inB

/-- Total weighted payment on a `PathSystem`. -/
def PathSystem.totalPayment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : PathSystem H) (w : PathDirWord G) : ℝ :=
  ∑ r : Fin G.numPaths, ∑ v : Fin (G.pathEdges r + 1), G.δ r v * G.vertexPayment w r v

/-! ## Section 4: Chambers, Active-Equality Graph, and Matching Separation -/

/-- Closed ordered box chamber in `R_m` (`m ≤ 14`), with clipped bounds `[l i, u i] ⊆ [2, 12]`,
nonowners (`i ≥ m`) fixed at `2`, and half-top sign flags `side i` (`true`: `2 μ_i ≥ μ_0`,
`false`: `2 μ_i ≤ μ_0`). -/
def chamberSet (m : ℕ) (l u : Fin 15 → ℝ) (side : Fin 15 → Bool) : Set (Fin 15 → ℝ) :=
  { μ | (∀ i : Fin 15, l i ≤ μ i ∧ μ i ≤ u i) ∧
        Antitone μ ∧
        (∀ i : Fin 15, m ≤ i.val → μ i = 2) ∧
        (∀ i : Fin 15, if side i then μ idx0_15 ≤ 2 * μ i else 2 * μ i ≤ μ idx0_15) }

/-- Extreme point (vertex) of a subset `S ⊆ (Fin 15 → ℝ)` via midpoint indecomposability. -/
def IsChamberVertex (S : Set (Fin 15 → ℝ)) (μ : Fin 15 → ℝ) : Prop :=
  μ ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, (∀ i, (x i + y i) / 2 = μ i) → x = μ ∧ y = μ

/-- Finite endpoint set `D` of a box (all `l i, u i` together with the fixed nonowner mass `2`). -/
def boxEndpoints (l u : Fin 15 → ℝ) : Finset ℝ :=
  insert (2 : ℝ) (Finset.univ.image l ∪ Finset.univ.image u)

/-- Active-equality adjacency on ranks `0..14`: joins `i, j` when `μ_i = μ_j`, or joins
rank `0` (`H = μ_0`) to any rank `i` with `2 μ_i = μ_0`. -/
def activeEqAdj (μ : Fin 15 → ℝ) (i j : Fin 15) : Prop :=
  μ i = μ j ∨
    (i = idx0_15 ∧ 2 * μ j = μ idx0_15) ∨
    (j = idx0_15 ∧ 2 * μ i = μ idx0_15)

/-- Rank `i` is anchored at `μ` if it is a fixed nonowner (`i ≥ m`) or hits its box bound. -/
def isAnchored (m : ℕ) (l u : Fin 15 → ℝ) (μ : Fin 15 → ℝ) (i : Fin 15) : Prop :=
  m ≤ i.val ∨ μ i = l i ∨ μ i = u i

/-- Matching of 14 end codes on 7 axes (`pairs : Fin 7 → ℕ × ℕ`), with Class A block-split
condition at even split `k ∈ {2, 4, 6, 8, 10, 12}`. -/
def IsClassA (k : ℕ) (pairs : Fin 7 → ℕ × ℕ) : Prop :=
  (∀ a : Fin 7, a.val < k / 2 → (pairs a).1 < k ∧ (pairs a).2 < k) ∧
  (∀ a : Fin 7, k / 2 ≤ a.val → k ≤ (pairs a).1 ∧ k ≤ (pairs a).2)

/-! ## Appendix A & B: Continuous Envelopes, Integer Scaling, and Discrete-Bin Partitions -/

/-- Antiderivative `I(s) = (1/T) (c * artanh((s - T/2)/c) - (s - T/2))`,
written using `Real.log` via `artanh x = (1/2) log((1+x)/(1-x))`. -/
def hybridAntideriv (T c s : ℝ) : ℝ :=
  (1 / T) * (c * ((1 / 2) * Real.log ((c + (s - T / 2)) / (c - (s - T / 2)))) - (s - T / 2))

/-- Span-bound coefficients `a(R), b(R)`. -/
def spanA (R : ℝ) : ℝ := (R - 1) / (2 * (R + 1)) * Real.log R
def spanB (R : ℝ) : ℝ := R / (R + 1) ^ 2

/-- Endpoint-bound logarithm `ℓ(T, u) = log(T - u) - log u`. -/
def endpointLog (T u : ℝ) : ℝ := Real.log (T - u) - Real.log u

/-- Normalized shifted envelope `H_g(s)` on `[0, 1]` with central arc `√(s(1-s) - g)`
on `[2g, 1 - 2g]` and linear tangent shoulders to `0` at `s = 0` and `s = 1`. -/
def shiftedEnvelope (g s : ℝ) : ℝ :=
  if s < 2 * g then
    (Real.sqrt (2 * g * (1 - 2 * g) - g) / (2 * g)) * s
  else if s ≤ 1 - 2 * g then
    Real.sqrt (s * (1 - s) - g)
  else
    (Real.sqrt (2 * g * (1 - 2 * g) - g) / (2 * g)) * (1 - s)

/-- Exact integer scales `K = 2^{32}`, `W = 2^{36}`, score scale `2^{34}`,
and strict contradiction threshold `STRICT = 14 * 2^{34} = 240,518,168,576`. -/
def heightScaleK : ℕ := 2 ^ 32
def weightScaleW : ℕ := 2 ^ 36
def scoreScale : ℕ := 2 ^ 34
def strictThreshold : ℕ := 14 * 2 ^ 34

/-- Closed ordered box `B` in `ℝ^n` specified by integer rank bounds `[l i, u i]` (`l i < u i`). -/
def orderedIntBox {n : ℕ} (l u : Fin n → ℤ) : Set (Fin n → ℝ) :=
  { x | Antitone x ∧ ∀ i : Fin n, (l i : ℝ) ≤ x i ∧ x i ≤ (u i : ℝ) }

/-- Open interior of an ordered integer box (strict inequalities and strict rank order). -/
def orderedIntBoxOpen {n : ℕ} (l u : Fin n → ℤ) : Set (Fin n → ℝ) :=
  { x | StrictAnti x ∧ ∀ i : Fin n, (l i : ℝ) < x i ∧ x i < (u i : ℝ) }

/-- Nonincreasing integer bin strings `b : Fin n → ℤ` in `[l i, u i - 1]`. -/
def orderedBinStrings {n : ℕ} (l u : Fin n → ℤ) : Set (Fin n → ℤ) :=
  { b | Antitone b ∧ ∀ i : Fin n, l i ≤ b i ∧ b i < u i }

/-! ## Section 5 / Appendix B.1: Two-Exhibit Reduction Predicates (`m ≤ 10`) -/

/-- Sorted nonincreasing mass vector `m_0 ≥ m_1 ≥ ... ≥ m_14` of a clipped configuration. -/
def ClippedConfig.sortedMass (cfg : ClippedConfig) : Fin 15 → ℝ :=
  cfg.mu ∘ (Tuple.sort (fun i : Fin 15 => OrderDual.toDual (cfg.mu i)))

/-- Maximum clipped end mass on axis `a`: `max { μ_i : y_a(i) = 0 ∨ y_a(i) = L_a }`. -/
def ClippedConfig.axisMaxEndMass (cfg : ClippedConfig) (a : Fin 7) : ℝ :=
  Finset.univ.sup' ⟨idx0_15, Finset.mem_univ _⟩
    (fun i : Fin 15 => if cfg.y i a = 0 ∨ cfg.y i a = cfg.L a then cfg.mu i else 0)

/-- Sorted nonincreasing per-axis maximum end masses `b_0 ≥ b_1 ≥ ... ≥ b_6`. -/
def ClippedConfig.sortedAxisMaxEndMass (cfg : ClippedConfig) : Fin 7 → ℝ :=
  cfg.axisMaxEndMass ∘ (Tuple.sort (fun a : Fin 7 => OrderDual.toDual (cfg.axisMaxEndMass a)))

/-- Analytic Case 1 mass predicate for `m ≤ 10` (`b_6 ≥ m_{10}` in 1-based indexing). -/
def Exhibit16Hyp (cfg : ClippedConfig) : Prop :=
  cfg.ownerCount ≤ 10 ∧
  cfg.sortedMass idx9_15 ≤ cfg.sortedAxisMaxEndMass idx5_7 ∧
  (∀ j : Fin 5, cfg.sortedMass (evenRank5 j) ≤ cfg.sortedAxisMaxEndMass (castFin5to7 j))

/-- Analytic Case 2 mass predicate for `m ≤ 10` (`b_6 < m_{10}` in 1-based indexing,
forcing `m = 10` with all ten owners on the first five axes). -/
def Exhibit17Hyp (cfg : ClippedConfig) : Prop :=
  cfg.ownerCount = 10 ∧
  cfg.sortedAxisMaxEndMass idx5_7 < cfg.sortedMass idx9_15 ∧
  (∀ j : Fin 5, cfg.sortedMass (evenRank5 j) ≤ cfg.sortedAxisMaxEndMass (castFin5to7 j))

/-! ## Conditional Reduction Hypothesis for Theorem 1.1 -/

/-- Named hypothesis bundling the strict cut-energy upper bounds across all owner-count
regimes (`m ≤ 10` split into `Exhibit16Hyp` and `Exhibit17Hyp`, plus `m = 11, 12, 13, 14`).
Passed explicitly to `thm_main_kusner_7d` as a conditional reduction hypothesis; discharging
these real energy bounds from the external finite verification packages and remaining
analytic bridges is outside this Lean formalization. -/
structure ExhaustiveRegimeClosure : Prop where
  exhibit16_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    Exhibit16Hyp cfg → ord.totalEnergy < 14
  exhibit17_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    Exhibit17Hyp cfg → ord.totalEnergy < 14
  regime11_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    cfg.ownerCount = 11 → ord.totalEnergy < 14
  regime12_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    cfg.ownerCount = 12 → ord.totalEnergy < 14
  regime13_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    cfg.ownerCount = 13 → ord.totalEnergy < 14
  regime14_closed : ∀ (cfg : ClippedConfig) (ord : AxisOrdering cfg),
    cfg.ownerCount = 14 → ord.totalEnergy < 14

end Kusner7D
end
