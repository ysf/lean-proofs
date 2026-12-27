/-
Copyright (c) 2026 ysf. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat

/-!
# Vizing's Theorem (1964)

Self-contained Lean 4.35 formalization of Vizing's edge-coloring theorem:
every finite simple graph `G` satisfies `G.maxDegree ≤ G.chromaticIndex ≤ G.maxDegree + 1`.

Includes the exact upstream definitions of `SimpleGraph.EdgesAdjacent`,
`SimpleGraph.IsProperEdgeColoring`, `SimpleGraph.EdgeColorable`, and `SimpleGraph.chromaticIndex`
from `google-deepmind/formal-conjectures`, and proves
`OverfullConjecture.overfull_conjecture.variants.vizing`.

## Proof Overview

1. **Lower bound (`G.maxDegree ≤ G.chromaticIndex`):** Any proper `k`-edge-coloring maps
   the edges incident to a vertex `v` injectively into `Fin k`, so `G.degree v ≤ k` for all `v`.
2. **Upper bound (`G.chromaticIndex ≤ G.maxDegree + 1`):** We work with partial
   `(Δ + 1)`-edge-colorings `PartialColoring G (G.maxDegree + 1)` and reduce the number of
   uncolored edges one at a time via maximal Vizing fans and Kempe `(c₀, d)`-chain swaps.
   The Kempe component argument uses a 25-line structural path-fork impossibility lemma on
   subgraphs of maximum degree `≤ 2`, avoiding any explicit alternating-path list construction
   or handshaking-lemma subgraph machinery.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges are **adjacent** if they share a vertex. -/
def EdgesAdjacent (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

/-- An edge labelling is a **proper edge colouring** if distinct adjacent edges receive
different colours. -/
def IsProperEdgeColoring {α : Type*} (c : G.EdgeLabeling α) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → EdgesAdjacent e.val f.val → c e ≠ c f

/-- `G` is **`n`-edge-colourable** if it has a proper edge colouring with `n` colours. -/
def EdgeColorable (n : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n), G.IsProperEdgeColoring c

/-- The **chromatic index** `χ'(G)`: the least number of colours in a proper edge colouring. -/
noncomputable def chromaticIndex : ℕ :=
  sInf {n | G.EdgeColorable n}

end SimpleGraph

namespace OverfullConjecture

open SimpleGraph

/-! ### Elementary Helpers -/

/-- Any nonempty bounded predicate on `ℕ` attains a maximum. -/
lemma exists_max_nat {P : ℕ → Prop} (h0 : ∃ n, P n) :
    ∀ N : ℕ, (∀ n, P n → n ≤ N) → ∃ m, P m ∧ ∀ n, P n → n ≤ m
  | 0, hb => by
      obtain ⟨n, hn⟩ := h0
      have hzero : n = 0 := Nat.le_zero.mp (hb n hn)
      exact ⟨0, hzero ▸ hn, hb⟩
  | N + 1, hb => by
      by_cases hN : P (N + 1)
      · exact ⟨N + 1, hN, hb⟩
      · exact exists_max_nat h0 N fun n hn => by
          have hle := hb n hn
          have hne : n ≠ N + 1 := fun heq => hN (heq ▸ hn)
          omega

/-- Any `Option` satisfying `o.isSome` equals `some (o.get h)`. -/
lemma option_eq_some_get {α : Type*} :
    ∀ (o : Option α) (h : o.isSome), o = some (o.get h)
  | some _, _ => rfl
  | none, h => by simp at h

/-- Transposition swapping `a` and `b` in `Fin k`. -/
def swapFin {k : ℕ} (a b c : Fin k) : Fin k :=
  if c = a then b else if c = b then a else c

/-- `swapFin a b` is an involution. -/
lemma swapFin_involutive {k : ℕ} (a b c : Fin k) :
    swapFin a b (swapFin a b c) = c := by
  unfold swapFin
  by_cases hca : c = a
  · subst hca
    by_cases hba : b = c <;> simp [hba]
  · by_cases hcb : c = b
    · subst hcb
      simp [hca]
    · simp [hca, hcb]

/-- `swapFin a b` maps `a` to `b`. -/
lemma swapFin_self_left {k : ℕ} (a b : Fin k) : swapFin a b a = b := by
  simp [swapFin]

/-- `swapFin a b` maps `b` to `a`. -/
lemma swapFin_self_right {k : ℕ} (a b : Fin k) : swapFin a b b = a := by
  unfold swapFin
  by_cases h : b = a <;> simp [h]

/-- `swapFin a b` fixes every element distinct from `a` and `b`. -/
lemma swapFin_of_ne {k : ℕ} {a b c : Fin k} (ha : c ≠ a) (hb : c ≠ b) :
    swapFin a b c = c := by
  simp [swapFin, ha, hb]

def swapOpt {k : ℕ} (a b : Fin k) : Option (Fin k) → Option (Fin k)
  | some c => some (swapFin a b c)
  | none => none

lemma swapOpt_involutive {k : ℕ} (a b : Fin k) (o : Option (Fin k)) :
    swapOpt a b (swapOpt a b o) = o := by
  cases o with
  | none => rfl
  | some c => simp [swapOpt, swapFin_involutive]

lemma swapOpt_eq_some_iff {k : ℕ} (a b c : Fin k) (o : Option (Fin k)) :
    swapOpt a b o = some c ↔ o = some (swapFin a b c) := by
  cases o with
  | none => simp [swapOpt]
  | some d =>
    simp only [swapOpt, Option.some.injEq]
    constructor
    · intro h
      rw [← h, swapFin_involutive]
    · intro h
      rw [h, swapFin_involutive]

lemma swapOpt_eq_none_iff {k : ℕ} (a b : Fin k) (o : Option (Fin k)) :
    swapOpt a b o = none ↔ o = none := by
  cases o <;> simp [swapOpt]

lemma swapOpt_of_ne {k : ℕ} {a b : Fin k} {o : Option (Fin k)}
    (ha : o ≠ some a) (hb : o ≠ some b) : swapOpt a b o = o := by
  cases o with
  | none => rfl
  | some c =>
      have hca : c ≠ a := fun h => ha (congrArg some h)
      have hcb : c ≠ b := fun h => hb (congrArg some h)
      simp [swapOpt, swapFin_of_ne hca hcb]

/-! ### Degree-≤2 Kempe Component Lemma -/

/-- In a graph of maximum degree at most `2`, two paths from `u` to distinct degree-`≤ 1`
endpoints `b` and `c` cannot both avoid a common neighbor `prev` of `u`. -/
lemma fork_with_prev {V : Type*} {K : SimpleGraph V}
    (hdeg2 : ∀ u v₁ v₂ v₃, K.Adj u v₁ → K.Adj u v₂ → K.Adj u v₃ →
      v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃)
    {b c : V} (hbc : b ≠ c)
    (hb : ∀ v₁ v₂, K.Adj b v₁ → K.Adj b v₂ → v₁ = v₂)
    (hc : ∀ v₁ v₂, K.Adj c v₁ → K.Adj c v₂ → v₁ = v₂)
    {u : V} (p : K.Walk u b) :
    ∀ (q : K.Walk u c), p.IsPath → q.IsPath →
      ∀ prev : V, K.Adj u prev → prev ∉ p.support → prev ∉ q.support → False := by
  induction p with
  | nil =>
    intro q _ _ prev hprev _ hq_prev
    cases q with
    | nil => exact hbc rfl
    | @cons _ w _ hadj_q q' =>
      have hw_mem : w ∈ (SimpleGraph.Walk.cons hadj_q q').support :=
        List.Mem.tail _ q'.start_mem_support
      have hw_ne : w ≠ prev := fun heq => hq_prev (heq ▸ hw_mem)
      exact hw_ne (hb w prev hadj_q hprev)
  | @cons u v₁ _ hadj_p p' ih =>
    intro q hp hq prev hprev hp_prev hq_prev
    cases q with
    | nil =>
      have hv_mem : v₁ ∈ (SimpleGraph.Walk.cons hadj_p p').support :=
        List.Mem.tail _ p'.start_mem_support
      have hv_ne : v₁ ≠ prev := fun heq => hp_prev (heq ▸ hv_mem)
      exact hv_ne (hc v₁ prev hadj_p hprev)
    | @cons _ v₂ _ hadj_q q' =>
      have hv₁_ne : v₁ ≠ prev := fun heq =>
        hp_prev (heq ▸ List.Mem.tail u p'.start_mem_support)
      have hv₂_ne : v₂ ≠ prev := fun heq =>
        hq_prev (heq ▸ List.Mem.tail u q'.start_mem_support)
      have hv₁₂ : v₁ = v₂ := by
        rcases hdeg2 u prev v₁ v₂ hprev hadj_p hadj_q with h | h | h
        · exact absurd h.symm hv₁_ne
        · exact absurd h.symm hv₂_ne
        · exact h
      subst hv₁₂
      have hp_nd := List.nodup_cons.mp hp.support_nodup
      have hq_nd := List.nodup_cons.mp hq.support_nodup
      exact ih hbc hb q' hp.of_cons hq.of_cons u hadj_p.symm hp_nd.1 hq_nd.1

/-- Three pairwise distinct vertices of degree at most `1` cannot all lie in the same
connected component of a graph of maximum degree at most `2`. -/
lemma not_reachable_both {V : Type*} {K : SimpleGraph V}
    (hdeg2 : ∀ u v₁ v₂ v₃, K.Adj u v₁ → K.Adj u v₂ → K.Adj u v₃ →
      v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃)
    {a b c : V} (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (ha : ∀ v₁ v₂, K.Adj a v₁ → K.Adj a v₂ → v₁ = v₂)
    (hb : ∀ v₁ v₂, K.Adj b v₁ → K.Adj b v₂ → v₁ = v₂)
    (hc : ∀ v₁ v₂, K.Adj c v₁ → K.Adj c v₂ → v₁ = v₂)
    (hab : K.Reachable a b) (hac : K.Reachable a c) : False := by
  obtain ⟨p, hp⟩ := hab.exists_isPath
  obtain ⟨q, hq⟩ := hac.exists_isPath
  cases p with
  | nil => exact hab_ne rfl
  | @cons _ v₁ _ hadj_p p' =>
    cases q with
    | nil => exact hac_ne rfl
    | @cons _ v₂ _ hadj_q q' =>
      have hv₁₂ : v₁ = v₂ := ha v₁ v₂ hadj_p hadj_q
      subst hv₁₂
      have hp_nd := List.nodup_cons.mp hp.support_nodup
      have hq_nd := List.nodup_cons.mp hq.support_nodup
      exact fork_with_prev hdeg2 hbc_ne hb hc p' q' hp.of_cons hq.of_cons a hadj_p.symm hp_nd.1 hq_nd.1

/-! ### Partial Proper Edge Colorings -/

/-- A partial proper `k`-edge-coloring of `G`. -/
structure PartialColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  color : Sym2 V → Option (Fin k)
  proper : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
    ∀ a : Fin k, color s(u, v) = some a → color s(u, w) ≠ some a

/-- Color `a` is missing at vertex `v` if no edge of `G` incident to `v` has color `a`. -/
def PartialColoring.IsMissing {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (v : V) (a : Fin k) : Prop :=
  ∀ w : V, G.Adj v w → c.color s(v, w) ≠ some a

def PartialColoring.empty {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    PartialColoring G k where
  color _ := none
  proper _ _ _ _ _ _ _ h := by cases h

def PartialColoring.uncoloredEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : PartialColoring G k) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => c.color e = none

def PartialColoring.uncolorEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y : V) : PartialColoring G k where
  color e := if e = s(x, y) then none else c.color e
  proper u v w huv huw hvw a h1 h2 := by
    by_cases he1 : s(u, v) = s(x, y)
    · simp [he1] at h1
    · by_cases he2 : s(u, w) = s(x, y)
      · simp [he2] at h2
      · simp [he1] at h1
        simp [he2] at h2
        exact c.proper u v w huv huw hvw a h1 h2

lemma PartialColoring.uncolorEdge_isMissing {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y : V) {u : V} {a : Fin k} (hu : c.IsMissing u a) :
    (c.uncolorEdge x y).IsMissing u a := by
  intro w huw
  dsimp [PartialColoring.uncolorEdge]
  split_ifs
  · intro h; cases h
  · exact hu w huw

lemma PartialColoring.uncolorEdge_isMissing_of_color {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y : V} {a : Fin k}
    (hxy : G.Adj x y) (hcol : c.color s(x, y) = some a) :
    (c.uncolorEdge x y).IsMissing x a := by
  intro w hxw
  dsimp [PartialColoring.uncolorEdge]
  split_ifs with he
  · intro h; cases h
  · have hwy : y ≠ w := fun h => he (by rw [h])
    exact c.proper x y w hxy hxw hwy a hcol

def PartialColoring.colorEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y : V) (a : Fin k)
    (hx : c.IsMissing x a) (hy : c.IsMissing y a) : PartialColoring G k where
  color e := if e = s(x, y) then some a else c.color e
  proper u v w huv huw hvw b h1 h2 := by
    split_ifs at h1 with he1
    · cases h1
      split_ifs at h2 with he2
      · have hvw_eq : s(u, v) = s(u, w) := he1.trans he2.symm
        rcases Sym2.eq_iff.mp hvw_eq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hvw h
        · exact G.ne_of_adj huw h
      · have hu_mem : u ∈ s(x, y) := he1 ▸ Sym2.mem_iff.mpr (Or.inl rfl)
        rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        · exact hx w huw h2
        · exact hy w huw h2
    · split_ifs at h2 with he2
      · cases h2
        have hu_mem : u ∈ s(x, y) := he2 ▸ Sym2.mem_iff.mpr (Or.inl rfl)
        rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        · exact hx v huv h1
        · exact hy v huv h1
      · exact c.proper u v w huv huw hvw b h1 h2

/-- Coloring an edge `s(x, y)` removes `s(x, y)` from the set of uncolored edges. -/
lemma PartialColoring.colorEdge_uncoloredEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : PartialColoring G k) (x y : V) (a : Fin k)
    (hx : c.IsMissing x a) (hy : c.IsMissing y a) :
    (c.colorEdge x y a hx hy).uncoloredEdges = c.uncoloredEdges.erase s(x, y) := by
  ext e
  simp only [PartialColoring.uncoloredEdges, Finset.mem_erase, Finset.mem_filter]
  by_cases he : e = s(x, y) <;> simp [PartialColoring.colorEdge, he]

/-- Coloring an edge `s(x, y)` preserves missing colors at every vertex other than `x` and `y`. -/
lemma PartialColoring.colorEdge_isMissing_of_ne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y : V) (a : Fin k)
    (hx : c.IsMissing x a) (hy : c.IsMissing y a)
    {u : V} {b : Fin k} (hux : u ≠ x) (huy : u ≠ y) (hu : c.IsMissing u b) :
    (c.colorEdge x y a hx hy).IsMissing u b := by
  intro w huw
  have hne : s(u, w) ≠ s(x, y) := by
    intro heq
    have hu_mem : u ∈ s(x, y) := heq ▸ Sym2.mem_iff.mpr (Or.inl rfl)
    rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
    · exact hux rfl
    · exact huy rfl
  dsimp [PartialColoring.colorEdge]
  split
  · rename_i h; exact absurd h hne
  · exact hu w huw

/-- Coloring an edge `s(x, y)` with `a` preserves every missing color `b ≠ a` at `x`. -/
lemma PartialColoring.colorEdge_isMissing_left_of_ne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y : V) (a : Fin k)
    (hx : c.IsMissing x a) (hy : c.IsMissing y a)
    {b : Fin k} (hab : a ≠ b) (hxb : c.IsMissing x b) :
    (c.colorEdge x y a hx hy).IsMissing x b := by
  intro w hxw
  dsimp [PartialColoring.colorEdge]
  split
  · exact fun h => hab (Option.some.inj h)
  · exact hxb w hxw

/-- Shift color `a` from edge `s(x, y₁)` onto edge `s(x, y₀)`, leaving `s(x, y₁)` uncolored. -/
def PartialColoring.shiftEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x y₀ y₁ : V) (a : Fin k)
    (hadj1 : G.Adj x y₁) (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a) :
    PartialColoring G k :=
  (c.uncolorEdge x y₁).colorEdge x y₀ a
    (c.uncolorEdge_isMissing_of_color hadj1 hcol1)
    (c.uncolorEdge_isMissing x y₁ hmiss0)

/-- Shifting color `a` from `s(x, y₁)` onto a distinct edge `s(x, y₀)` leaves `s(x, y₁)`
uncolored. -/
lemma PartialColoring.shiftEdge_color_second {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y₀ y₁ : V} {a : Fin k}
    (hadj0 : G.Adj x y₀) (hadj1 : G.Adj x y₁) (hy01 : y₀ ≠ y₁)
    (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a) :
    (c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0).color s(x, y₁) = none := by
  have hs10 : s(x, y₁) ≠ s(x, y₀) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hy01 h.symm
    · exact G.ne_of_adj hadj0 h
  dsimp [PartialColoring.shiftEdge, PartialColoring.colorEdge, PartialColoring.uncolorEdge]
  split
  · rename_i h; exact absurd h hs10
  · split
    · rfl
    · rename_i h; exact absurd rfl h

/-- Shifting color `a` from `s(x, y₁)` onto `s(x, y₀)` leaves the color of every other edge
unchanged. -/
lemma PartialColoring.shiftEdge_color_of_ne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y₀ y₁ : V} {a : Fin k}
    (hadj1 : G.Adj x y₁) (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a)
    {e : Sym2 V} (he0 : e ≠ s(x, y₀)) (he1 : e ≠ s(x, y₁)) :
    (c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0).color e = c.color e := by
  simp only [PartialColoring.shiftEdge, PartialColoring.colorEdge, PartialColoring.uncolorEdge,
    eq_false he0, eq_false he1, ↓reduceIte]

/-- Shifting color `a` from `s(x, y₁)` onto `s(x, y₀)` preserves missing colors at every vertex
distinct from `x` and `y₀`. -/
lemma PartialColoring.shiftEdge_isMissing_of_ne {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y₀ y₁ : V} {a : Fin k}
    (hadj1 : G.Adj x y₁) (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a)
    {u : V} {b : Fin k} (hux : u ≠ x) (huy0 : u ≠ y₀) (hu : c.IsMissing u b) :
    (c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0).IsMissing u b :=
  (c.uncolorEdge x y₁).colorEdge_isMissing_of_ne x y₀ a
    (c.uncolorEdge_isMissing_of_color hadj1 hcol1)
    (c.uncolorEdge_isMissing x y₁ hmiss0)
    hux huy0 (c.uncolorEdge_isMissing x y₁ hu)

/-- Shifting color `a` from `s(x, y₁)` onto `s(x, y₀)` preserves every missing color `d` at `x`. -/
lemma PartialColoring.shiftEdge_isMissing_left {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y₀ y₁ : V} {a d : Fin k}
    (hadj1 : G.Adj x y₁) (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a)
    (hdx : c.IsMissing x d) :
    (c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0).IsMissing x d := by
  have had : a ≠ d := fun h => hdx y₁ hadj1 (h ▸ hcol1)
  exact (c.uncolorEdge x y₁).colorEdge_isMissing_left_of_ne x y₀ a
    (c.uncolorEdge_isMissing_of_color hadj1 hcol1)
    (c.uncolorEdge_isMissing x y₁ hmiss0)
    had (c.uncolorEdge_isMissing x y₁ hdx)

/-- Shifting color `a` from `s(x, y₁)` onto `s(x, y₀)` and erasing `s(x, y₁)` from the
uncolored edges gives the same uncolored-edge set as erasing `s(x, y₀)` from `c`. -/
lemma PartialColoring.shiftEdge_uncoloredEdges_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : PartialColoring G k) {x y₀ y₁ : V} {a : Fin k}
    (hadj1 : G.Adj x y₁) (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a) :
    (c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0).uncoloredEdges.erase s(x, y₁) =
      c.uncoloredEdges.erase s(x, y₀) := by
  ext e
  simp only [PartialColoring.uncoloredEdges, Finset.mem_erase, Finset.mem_filter]
  by_cases he0 : e = s(x, y₀)
  · subst he0
    simp [PartialColoring.shiftEdge, PartialColoring.colorEdge]
  · by_cases he1 : e = s(x, y₁)
    · subst he1
      simp [hcol1]
    · simp [PartialColoring.shiftEdge, PartialColoring.colorEdge,
        PartialColoring.uncolorEdge, he0, he1]

/-- With `G.maxDegree + 1` colors, every vertex is missing at least one color. -/
lemma PartialColoring.exists_missing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : PartialColoring G (G.maxDegree + 1)) (v : V) :
    ∃ a : Fin (G.maxDegree + 1), c.IsMissing v a := by
  by_contra h
  have hall : ∀ a : Fin (G.maxDegree + 1), ∃ w : V, G.Adj v w ∧ c.color s(v, w) = some a := by
    intro a
    by_contra ha
    exact h ⟨a, fun w hvw hcol => ha ⟨w, hvw, hcol⟩⟩
  let f : Fin (G.maxDegree + 1) → V := fun a => (hall a).choose
  have hf_adj : ∀ a, G.Adj v (f a) := fun a => (hall a).choose_spec.1
  have hf_col : ∀ a, c.color s(v, f a) = some a := fun a => (hall a).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hcol : (some a : Option (Fin (G.maxDegree + 1))) = some b := by
      rw [← hf_col a, ← hf_col b, hab]
    exact Option.some.inj hcol
  have hsub : Finset.univ.image f ⊆ G.neighborFinset v := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, -, rfl⟩
    exact (G.mem_neighborFinset v (f a)).mpr (hf_adj a)
  have hcard : G.maxDegree + 1 ≤ G.degree v := by
    calc G.maxDegree + 1
        = (Finset.univ : Finset (Fin (G.maxDegree + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_neighborFinset_eq_degree v
  have hle := G.degree_le_maxDegree v
  omega

/-! ### Kempe `(a, b)`-Subgraph and Component Swap -/

def PartialColoring.kempeGraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (c.color s(u, v) = some a ∨ c.color s(u, v) = some b)
  symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.ne_of_adj h rfl⟩

lemma PartialColoring.kempeGraph_deg_le_two {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (u v₁ v₂ v₃ : V)
    (h1 : (c.kempeGraph a b).Adj u v₁)
    (h2 : (c.kempeGraph a b).Adj u v₂)
    (h3 : (c.kempeGraph a b).Adj u v₃) :
    v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
  by_contra hne
  have h12 : v₁ ≠ v₂ := fun h => hne (Or.inl h)
  have h13 : v₁ ≠ v₃ := fun h => hne (Or.inr (Or.inl h))
  have h23 : v₂ ≠ v₃ := fun h => hne (Or.inr (Or.inr h))
  rcases h1.2 with ha1 | hb1 <;> rcases h2.2 with ha2 | hb2 <;> rcases h3.2 with ha3 | hb3
  · exact c.proper u v₁ v₂ h1.1 h2.1 h12 a ha1 ha2
  · exact c.proper u v₁ v₂ h1.1 h2.1 h12 a ha1 ha2
  · exact c.proper u v₁ v₃ h1.1 h3.1 h13 a ha1 ha3
  · exact c.proper u v₂ v₃ h2.1 h3.1 h23 b hb2 hb3
  · exact c.proper u v₂ v₃ h2.1 h3.1 h23 a ha2 ha3
  · exact c.proper u v₁ v₃ h1.1 h3.1 h13 b hb1 hb3
  · exact c.proper u v₁ v₂ h1.1 h2.1 h12 b hb1 hb2
  · exact c.proper u v₁ v₂ h1.1 h2.1 h12 b hb1 hb2

lemma PartialColoring.kempeGraph_deg_le_one_left {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) {u : V} (ha : c.IsMissing u a)
    (v₁ v₂ : V) (h1 : (c.kempeGraph a b).Adj u v₁) (h2 : (c.kempeGraph a b).Adj u v₂) :
    v₁ = v₂ := by
  by_contra hne
  have hb1 : c.color s(u, v₁) = some b := h1.2.resolve_left (ha v₁ h1.1)
  have hb2 : c.color s(u, v₂) = some b := h2.2.resolve_left (ha v₂ h2.1)
  exact c.proper u v₁ v₂ h1.1 h2.1 hne b hb1 hb2

lemma PartialColoring.kempeGraph_deg_le_one_right {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) {u : V} (hb : c.IsMissing u b)
    (v₁ v₂ : V) (h1 : (c.kempeGraph a b).Adj u v₁) (h2 : (c.kempeGraph a b).Adj u v₂) :
    v₁ = v₂ := by
  by_contra hne
  have ha1 : c.color s(u, v₁) = some a := h1.2.resolve_right (hb v₁ h1.1)
  have ha2 : c.color s(u, v₂) = some a := h2.2.resolve_right (hb v₂ h2.1)
  exact c.proper u v₁ v₂ h1.1 h2.1 hne a ha1 ha2

noncomputable def PartialColoring.kempeSwapColor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) (e : Sym2 V) : Option (Fin k) :=
  open Classical in
  if e ∈ G.edgeSet ∧ ∃ u ∈ e, (c.kempeGraph a b).Reachable x u then
    swapOpt a b (c.color e)
  else
    c.color e

lemma PartialColoring.kempeSwapColor_of_reachable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) {u v : V}
    (huv : G.Adj u v) (hu : (c.kempeGraph a b).Reachable x u) :
    c.kempeSwapColor a b x s(u, v) = swapOpt a b (c.color s(u, v)) := by
  unfold PartialColoring.kempeSwapColor
  split
  · rfl
  · rename_i hcond
    exact absurd ⟨G.mem_edgeSet.mpr huv, u, Sym2.mem_iff.mpr (Or.inl rfl), hu⟩ hcond

lemma PartialColoring.kempeSwapColor_of_not_reachable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (c : PartialColoring G k) (a b : Fin k) (x : V) {u v : V}
    (huv : G.Adj u v) (hu : ¬ (c.kempeGraph a b).Reachable x u) :
    c.kempeSwapColor a b x s(u, v) = c.color s(u, v) := by
  unfold PartialColoring.kempeSwapColor
  split
  · rename_i hcond
    rcases hcond.2 with ⟨z, hz, hxz⟩
    rcases Sym2.mem_iff.mp hz with hzu | hzv
    · exact absurd (hzu ▸ hxz) hu
    · have hxv : (c.kempeGraph a b).Reachable x v := hzv ▸ hxz
      apply swapOpt_of_ne
      · intro hcol
        have hadj : (c.kempeGraph a b).Adj v u :=
          ⟨huv.symm, Or.inl (by rwa [Sym2.eq_swap])⟩
        exact hu (hxv.trans hadj.reachable)
      · intro hcol
        have hadj : (c.kempeGraph a b).Adj v u :=
          ⟨huv.symm, Or.inr (by rwa [Sym2.eq_swap])⟩
        exact hu (hxv.trans hadj.reachable)
  · rfl

noncomputable def PartialColoring.kempeSwap {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) : PartialColoring G k where
  color := c.kempeSwapColor a b x
  proper u v w huv huw hvw col h1 h2 := by
    by_cases hu : (c.kempeGraph a b).Reachable x u
    · rw [c.kempeSwapColor_of_reachable a b x huv hu, swapOpt_eq_some_iff] at h1
      rw [c.kempeSwapColor_of_reachable a b x huw hu, swapOpt_eq_some_iff] at h2
      exact c.proper u v w huv huw hvw (swapFin a b col) h1 h2
    · rw [c.kempeSwapColor_of_not_reachable a b x huv hu] at h1
      rw [c.kempeSwapColor_of_not_reachable a b x huw hu] at h2
      exact c.proper u v w huv huw hvw col h1 h2

lemma PartialColoring.kempeSwap_uncoloredEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) :
    (c.kempeSwap a b x).uncoloredEdges = c.uncoloredEdges := by
  ext e
  simp only [PartialColoring.uncoloredEdges, Finset.mem_filter]
  simp only [PartialColoring.kempeSwap, PartialColoring.kempeSwapColor]
  split
  · rw [swapOpt_eq_none_iff]
  · rfl

lemma PartialColoring.kempeSwap_none {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) {u v : V}
    (huv : G.Adj u v) (hnone : c.color s(u, v) = none) :
    (c.kempeSwap a b x).color s(u, v) = none := by
  change c.kempeSwapColor a b x s(u, v) = none
  by_cases hu : (c.kempeGraph a b).Reachable x u
  · rw [c.kempeSwapColor_of_reachable a b x huv hu, hnone]; rfl
  · rw [c.kempeSwapColor_of_not_reachable a b x huv hu, hnone]

lemma PartialColoring.kempeSwap_color_of_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x : V) {u v : V} {col : Fin k}
    (huv : G.Adj u v) (hcol : c.color s(u, v) = some col) (ha : col ≠ a) (hb : col ≠ b) :
    (c.kempeSwap a b x).color s(u, v) = some col := by
  change c.kempeSwapColor a b x s(u, v) = some col
  by_cases hu : (c.kempeGraph a b).Reachable x u
  · rw [c.kempeSwapColor_of_reachable a b x huv hu, hcol]
    simp [swapOpt, swapFin_of_ne ha hb]
  · rw [c.kempeSwapColor_of_not_reachable a b x huv hu, hcol]

lemma PartialColoring.kempeSwap_isMissing_of_reachable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (c : PartialColoring G k) (a b : Fin k) (x u : V) (col : Fin k)
    (hu : (c.kempeGraph a b).Reachable x u) :
    (c.kempeSwap a b x).IsMissing u col ↔ c.IsMissing u (swapFin a b col) := by
  constructor
  · intro hm w huw hcol
    apply hm w huw
    change c.kempeSwapColor a b x s(u, w) = some col
    rw [c.kempeSwapColor_of_reachable a b x huw hu, swapOpt_eq_some_iff]
    exact hcol
  · intro hm w huw hcol
    change c.kempeSwapColor a b x s(u, w) = some col at hcol
    rw [c.kempeSwapColor_of_reachable a b x huw hu, swapOpt_eq_some_iff] at hcol
    exact hm w huw hcol

lemma PartialColoring.kempeSwap_isMissing_of_not_reachable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (c : PartialColoring G k) (a b : Fin k) (x u : V) (col : Fin k)
    (hu : ¬ (c.kempeGraph a b).Reachable x u) :
    (c.kempeSwap a b x).IsMissing u col ↔ c.IsMissing u col := by
  constructor
  · intro hm w huw hcol
    apply hm w huw
    change c.kempeSwapColor a b x s(u, w) = some col
    rw [c.kempeSwapColor_of_not_reachable a b x huw hu]
    exact hcol
  · intro hm w huw hcol
    change c.kempeSwapColor a b x s(u, w) = some col at hcol
    rw [c.kempeSwapColor_of_not_reachable a b x huw hu] at hcol
    exact hm w huw hcol

lemma PartialColoring.kempeSwap_isMissing_of_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) (x u : V) {col : Fin k}
    (ha : col ≠ a) (hb : col ≠ b) :
    (c.kempeSwap a b x).IsMissing u col ↔ c.IsMissing u col := by
  by_cases hu : (c.kempeGraph a b).Reachable x u
  · rw [c.kempeSwap_isMissing_of_reachable a b x u col hu, swapFin_of_ne ha hb]
  · exact c.kempeSwap_isMissing_of_not_reachable a b x u col hu

/-- Swapping the `(a, b)` Kempe component of `x` makes `b` missing at `x` whenever `a` was
missing at `x`. -/
lemma PartialColoring.kempeSwap_isMissing_self_right {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (a b : Fin k) {x : V} (ha : c.IsMissing x a) :
    (c.kempeSwap a b x).IsMissing x b :=
  (c.kempeSwap_isMissing_of_reachable a b x x b (SimpleGraph.Reachable.refl x)).mpr
    (by rw [swapFin_self_right]; exact ha)

/-! ### Vizing Fans and One-Edge Extension -/

/-- A Vizing fan at `x` for the partial coloring `c`. -/
structure IsFan {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) (x : V) (L : List V) : Prop where
  nonempty : L ≠ []
  nodup : L.Nodup
  adj : ∀ y ∈ L, G.Adj x y
  first_none : ∀ (h : 0 < L.length), c.color s(x, L[0]) = none
  step : ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : Fin k, c.color s(x, L[i + 1]) = some a ∧ c.IsMissing L[i] a

/-- Every Vizing fan has positive length. -/
lemma IsFan.length_pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} (hfan : IsFan c x L) :
    0 < L.length := by
  cases hL : L with
  | nil => exact absurd hL hfan.nonempty
  | cons _ _ => simp

/-- Any uncolored edge `s(x, y₀)` of `G` forms a length-`1` Vizing fan `[y₀]` at `x`. -/
lemma IsFan.singleton {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x y₀ : V}
    (hxy0 : G.Adj x y₀) (hnone : c.color s(x, y₀) = none) :
    IsFan c x [y₀] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton y₀,
    fun y hy => by rwa [List.mem_singleton.mp hy],
    fun _ => hnone,
    fun i hi => by simp at hi⟩

/-- The first edge `s(x, L[0])` of any Vizing fan `L` at `x` belongs to `c.uncoloredEdges`. -/
lemma IsFan.first_mem_uncoloredEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V}
    (hfan : IsFan c x L) (hL_pos : 0 < L.length) :
    s(x, L[0]) ∈ c.uncoloredEdges :=
  Finset.mem_filter.mpr
    ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hfan.adj _ (List.getElem_mem hL_pos))),
      hfan.first_none hL_pos⟩

/-- Given an uncolored edge `s(x, y₀)`, there exists a maximum-length Vizing fan at `x`. -/
lemma IsFan.exists_maximal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (c : PartialColoring G k) {x y₀ : V}
    (hxy0 : G.Adj x y₀) (hnone : c.color s(x, y₀) = none) :
    ∃ L : List V, IsFan c x L ∧ ∀ L' : List V, IsFan c x L' → L'.length ≤ L.length := by
  have hmax_ex := exists_max_nat
    (P := fun n => ∃ L : List V, IsFan c x L ∧ L.length = n)
    ⟨1, [y₀], IsFan.singleton hxy0 hnone, rfl⟩
    (Fintype.card V)
    (fun n ⟨L, hL, hlen⟩ => by
      rw [← hlen, ← List.toFinset_card_of_nodup hL.nodup]
      exact Finset.card_le_univ _)
  obtain ⟨_, ⟨L, hfan, rfl⟩, hmax_len⟩ := hmax_ex
  exact ⟨L, hfan, fun L' hL' => hmax_len L'.length ⟨L', hL', rfl⟩⟩

/-- Appending a new neighbor `w ∉ L` whose edge `s(x, w)` has a color `d` missing at the last
vertex of a Vizing fan `L` yields a strictly longer Vizing fan `L ++ [w]`. -/
lemma IsFan.append_of_color_missing {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x w : V} {L : List V} {d : Fin k}
    (hfan : IsFan c x L) (hL_pos : 0 < L.length) (hw_notMem : w ∉ L)
    (hAdj_xw : G.Adj x w) (hcol_xw : c.color s(x, w) = some d)
    (hd_last : c.IsMissing L[L.length - 1] d) :
    IsFan c x (L ++ [w]) := by
  refine ⟨by simp,
    hfan.nodup.append (List.nodup_singleton w)
      (by intro a ha hmem; exact hw_notMem ((List.mem_singleton.mp hmem) ▸ ha)),
    fun y hy => (List.mem_append.mp hy).elim (hfan.adj y)
      (fun h => (List.mem_singleton.mp h) ▸ hAdj_xw),
    fun _ => by rw [List.getElem_append_left hL_pos]; exact hfan.first_none hL_pos, ?_⟩
  intro i hi
  have hi' : i + 1 < L.length + 1 := by simpa using hi
  by_cases hlt : i + 1 < L.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < L.length)]
    exact hfan.step i hlt
  · have heq : i = L.length - 1 := by omega
    have hidx : i + 1 - L.length = 0 := by omega
    have h1 : (L ++ [w])[i + 1] = w := by
      rw [List.getElem_append_right (by omega : L.length ≤ i + 1)]
      simp [hidx]
    have h0 : (L ++ [w])[i] = L[L.length - 1] := by
      rw [List.getElem_append_left (by omega : i < L.length)]
      simp only [heq]
    rw [h1, h0]
    exact ⟨d, hcol_xw, hd_last⟩

/-- In a maximal Vizing fan `L` at `x`, if a color `d` is missing at the last vertex
`L[L.length - 1]` and present at `x`, then `d` appears on some fan edge `s(x, L[j' + 1])`
and is also missing at its predecessor `L[j']`. -/
lemma IsFan.exists_repeat_index_of_maximal {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} {d : Fin k}
    (hfan : IsFan c x L) (hmax : ∀ L' : List V, IsFan c x L' → L'.length ≤ L.length)
    (hL_pos : 0 < L.length) (hd_last : c.IsMissing L[L.length - 1] d)
    (hd_not_x : ¬ c.IsMissing x d) :
    ∃ j' : ℕ, ∃ hj : j' + 1 < L.length,
      c.color s(x, L[j' + 1]) = some d ∧ c.IsMissing L[j'] d := by
  have hex_w : ∃ w : V, G.Adj x w ∧ c.color s(x, w) = some d := by
    by_contra h
    exact hd_not_x fun w hxw hcol => h ⟨w, hxw, hcol⟩
  obtain ⟨w, hAdj_xw, hcol_xw⟩ := hex_w
  have hw_mem : w ∈ L := by
    by_contra hw_notMem
    have hle := hmax (L ++ [w])
      (hfan.append_of_color_missing hL_pos hw_notMem hAdj_xw hcol_xw hd_last)
    simp at hle
  obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp hw_mem
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hw0 : L[0] = w := by simpa [hj0] using hLj
    have hnone0 := hfan.first_none hL_pos
    rw [hw0, hcol_xw] at hnone0
    cases hnone0
  let j' : ℕ := j - 1
  have hj'_succ : j' + 1 = j := by omega
  have hj'1_lt : j' + 1 < L.length := by omega
  have hcol_Lj1 : c.color s(x, L[j' + 1]) = some d := by
    have hLj1 : L[j' + 1] = w := by simpa [hj'_succ] using hLj
    rw [hLj1, hcol_xw]
  have hd_j' : c.IsMissing L[j'] d := by
    obtain ⟨a, ha_col, ha_miss⟩ := hfan.step j' hj'1_lt
    have ha_eq : a = d := Option.some.inj (ha_col.symm.trans hcol_Lj1)
    exact ha_eq ▸ ha_miss
  exact ⟨j', hj'1_lt, hcol_Lj1, hd_j'⟩

/-- In the `(c₀, d)` Kempe subgraph, if `c₀` is missing at `x` and `d` is missing at two
distinct vertices `L[i]` and `L[m]` of a Vizing fan `L` at `x`, then `x` cannot be reachable
to both `L[i]` and `L[m]`. -/
lemma IsFan.kempe_not_reachable_both {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} {c₀ d : Fin k} {i m : ℕ}
    (hfan : IsFan c x L) (hi : i < L.length) (hm : m < L.length) (him : i ≠ m)
    (hc0_x : c.IsMissing x c₀) (hd_i : c.IsMissing L[i] d) (hd_m : c.IsMissing L[m] d) :
    ¬ ((c.kempeGraph c₀ d).Reachable x L[i] ∧ (c.kempeGraph c₀ d).Reachable x L[m]) := by
  have hx_ne_i : x ≠ L[i] := G.ne_of_adj (hfan.adj _ (List.getElem_mem hi))
  have hx_ne_m : x ≠ L[m] := G.ne_of_adj (hfan.adj _ (List.getElem_mem hm))
  have hi_ne_m : L[i] ≠ L[m] := fun h =>
    him ((hfan.nodup.getElem_inj_iff (i := i) (hi := hi) (j := m) (hj := hm)).mp h)
  exact fun ⟨h1, h2⟩ =>
    not_reachable_both (c.kempeGraph_deg_le_two c₀ d) hx_ne_i hx_ne_m hi_ne_m
      (c.kempeGraph_deg_le_one_left c₀ d hc0_x)
      (c.kempeGraph_deg_le_one_right c₀ d hd_i)
      (c.kempeGraph_deg_le_one_right c₀ d hd_m) h1 h2

/-- Swapping the `(c₀, d)` Kempe component of `x` preserves the full Vizing fan `L` whenever
`L[j']` (the predecessor of the `d`-colored fan vertex `L[j]`) is reachable from `x`. -/
lemma IsFan.kempeSwap_preserve_full {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} {c₀ d : Fin k} {j j' : ℕ}
    (hfan : IsFan c x L) (hc0_x : c.IsMissing x c₀)
    (hj : j < L.length) (hj'_succ : j' + 1 = j) (hj'_lt : j' < L.length)
    (hcol_Lj : c.color s(x, L[j]) = some d) (hd_j' : c.IsMissing L[j'] d)
    (hr : (c.kempeGraph c₀ d).Reachable x L[j']) :
    IsFan (c.kempeSwap c₀ d x) x L := by
  refine ⟨hfan.nonempty, hfan.nodup, hfan.adj,
    fun h => c.kempeSwap_none c₀ d x (hfan.adj _ (List.getElem_mem h)) (hfan.first_none h),
    ?_⟩
  intro i hi
  by_cases hij : i = j'
  · refine ⟨c₀, ?_, ?_⟩
    · have hi1 : i + 1 = j := by omega
      have hLi1 : L[i + 1] = L[j] := by simp only [hi1]
      rw [hLi1]
      change c.kempeSwapColor c₀ d x s(x, L[j]) = some c₀
      rw [c.kempeSwapColor_of_reachable c₀ d x (hfan.adj _ (List.getElem_mem hj))
        (SimpleGraph.Reachable.refl x), hcol_Lj]
      simp [swapOpt, swapFin_self_right]
    · have hLi : L[i] = L[j'] := by simp only [hij]
      rw [hLi]
      exact (c.kempeSwap_isMissing_of_reachable c₀ d x L[j'] c₀ hr).mpr
        (by rw [swapFin_self_left]; exact hd_j')
  · obtain ⟨a, ha_col, ha_miss⟩ := hfan.step i hi
    have hadj_i1 : G.Adj x L[i + 1] := hfan.adj _ (List.getElem_mem hi)
    have ha_ne_c0 : a ≠ c₀ := fun h => hc0_x L[i + 1] hadj_i1 (h ▸ ha_col)
    have hLi1_ne_Lj : L[i + 1] ≠ L[j] := fun h =>
      absurd ((hfan.nodup.getElem_inj_iff (i := i + 1) (hi := hi) (j := j) (hj := hj)).mp h)
        (by omega)
    have ha_ne_d : a ≠ d := fun h =>
      c.proper x L[i + 1] L[j] hadj_i1 (hfan.adj _ (List.getElem_mem hj))
        hLi1_ne_Lj d (h ▸ ha_col) hcol_Lj
    exact ⟨a, c.kempeSwap_color_of_ne c₀ d x hadj_i1 ha_col ha_ne_c0 ha_ne_d,
      (c.kempeSwap_isMissing_of_ne c₀ d x L[i] ha_ne_c0 ha_ne_d).mpr ha_miss⟩

/-- Swapping the `(c₀, d)` Kempe component of `x` preserves the prefix Vizing fan
`L.take (j' + 1)` terminating at `L[j']`. -/
lemma IsFan.kempeSwap_preserve_take {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} {c₀ d : Fin k} {j j' : ℕ}
    (hfan : IsFan c x L) (hL_pos : 0 < L.length) (hc0_x : c.IsMissing x c₀)
    (hj : j < L.length) (hj'_succ : j' + 1 = j)
    (hcol_Lj : c.color s(x, L[j]) = some d) :
    IsFan (c.kempeSwap c₀ d x) x (L.take (j' + 1)) := by
  have hL1_len : (L.take (j' + 1)).length = j' + 1 := by
    simp [List.length_take]
    omega
  refine ⟨by intro h; simp [h] at hL1_len,
    List.Nodup.of_append_left (l₂ := L.drop (j' + 1)) (by
      rw [List.take_append_drop]
      exact hfan.nodup),
    fun y hy => hfan.adj y (List.mem_of_mem_take hy),
    fun h => by
      have h0eq : (L.take (j' + 1))[0] = L[0] := by simp
      rw [h0eq]
      exact c.kempeSwap_none c₀ d x (hfan.adj _ (List.getElem_mem hL_pos))
        (hfan.first_none hL_pos), ?_⟩
  intro i hi
  have hi_L : i + 1 < L.length := by omega
  obtain ⟨a, ha_col, ha_miss⟩ := hfan.step i hi_L
  have hadj_i1 : G.Adj x L[i + 1] := hfan.adj _ (List.getElem_mem hi_L)
  have ha_ne_c0 : a ≠ c₀ := fun h => hc0_x L[i + 1] hadj_i1 (h ▸ ha_col)
  have hLi1_ne_Lj : L[i + 1] ≠ L[j] := fun h =>
    absurd ((hfan.nodup.getElem_inj_iff (i := i + 1) (hi := hi_L) (j := j) (hj := hj)).mp h)
      (by omega)
  have ha_ne_d : a ≠ d := fun h =>
    c.proper x L[i + 1] L[j] hadj_i1 (hfan.adj _ (List.getElem_mem hj))
      hLi1_ne_Lj d (h ▸ ha_col) hcol_Lj
  have h1eq : (L.take (j' + 1))[i + 1] = L[i + 1] := by simp
  have h0eq : (L.take (j' + 1))[i] = L[i] := by simp
  rw [h1eq, h0eq]
  exact ⟨a, c.kempeSwap_color_of_ne c₀ d x hadj_i1 ha_col ha_ne_c0 ha_ne_d,
    (c.kempeSwap_isMissing_of_ne c₀ d x L[i] ha_ne_c0 ha_ne_d).mpr ha_miss⟩

/-- Shifting the color `a` of the second fan edge `s(x, y₁)` onto the first fan edge
`s(x, y₀)` produces a valid Vizing fan on the tail `y₁ :: rest`. -/
lemma IsFan.shift_tail {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x y₀ y₁ : V} {rest : List V} {a : Fin k}
    (hfan : IsFan c x (y₀ :: y₁ :: rest))
    (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a) :
    IsFan (c.shiftEdge x y₀ y₁ a (hfan.adj y₁ (by simp)) hcol1 hmiss0) x (y₁ :: rest) := by
  have hnd := List.nodup_cons.mp hfan.nodup
  have hy0_notMem : y₀ ∉ y₁ :: rest := hnd.1
  have hnd_tail : (y₁ :: rest).Nodup := hnd.2
  have hy01 : y₀ ≠ y₁ := fun h => hy0_notMem (by simp [h])
  have hadj0 : G.Adj x y₀ := hfan.adj y₀ (by simp)
  have hadj1 : G.Adj x y₁ := hfan.adj y₁ (by simp)
  refine ⟨List.cons_ne_nil _ _, hnd_tail,
    fun y hy => hfan.adj y (List.Mem.tail y₀ hy),
    fun _ => c.shiftEdge_color_second hadj0 hadj1 hy01 hcol1 hmiss0, ?_⟩
  intro i hi
  obtain ⟨b, hcol_b, hmiss_b⟩ := hfan.step (i + 1) (by simpa using Nat.succ_lt_succ hi)
  dsimp only [List.getElem_cons_succ] at hcol_b hmiss_b
  refine ⟨b, ?_, ?_⟩
  · have hv_ne0 : (y₁ :: rest)[i + 1] ≠ y₀ := fun heq =>
      hy0_notMem (heq ▸ List.getElem_mem hi)
    have hv_ne1 : (y₁ :: rest)[i + 1] ≠ y₁ := by
      intro heq
      have hinj := (hnd_tail.getElem_inj_iff (i := i + 1) (hi := hi)
        (j := 0) (hj := by simp)).mp heq
      omega
    have hs_ne0 : s(x, (y₁ :: rest)[i + 1]) ≠ s(x, y₀) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hv_ne0 h
      · exact G.ne_of_adj hadj0 h
    have hs_ne1 : s(x, (y₁ :: rest)[i + 1]) ≠ s(x, y₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hv_ne1 h
      · exact G.ne_of_adj hadj1 h
    rw [c.shiftEdge_color_of_ne hadj1 hcol1 hmiss0 hs_ne0 hs_ne1]
    dsimp only [List.getElem_cons_succ]
    exact hcol_b
  · have hu_mem : (y₁ :: rest)[i] ∈ y₁ :: rest := List.getElem_mem (by omega)
    have hu_ne_x : (y₁ :: rest)[i] ≠ x :=
      (G.ne_of_adj (hfan.adj _ (List.Mem.tail y₀ hu_mem))).symm
    have hu_ne_y0 : (y₁ :: rest)[i] ≠ y₀ := fun heq => hy0_notMem (heq ▸ hu_mem)
    exact c.shiftEdge_isMissing_of_ne hadj1 hcol1 hmiss0 hu_ne_x hu_ne_y0 hmiss_b

/-- Shifting the first fan edge preserves any missing color `d` at the last vertex of the fan. -/
lemma IsFan.shift_tail_isMissing_last {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    {c : PartialColoring G k} {x y₀ y₁ : V} {rest : List V} {a d : Fin k}
    (hfan : IsFan c x (y₀ :: y₁ :: rest))
    (hcol1 : c.color s(x, y₁) = some a) (hmiss0 : c.IsMissing y₀ a)
    (hdy : ∀ (h : (y₀ :: y₁ :: rest).length - 1 < (y₀ :: y₁ :: rest).length),
      c.IsMissing (y₀ :: y₁ :: rest)[(y₀ :: y₁ :: rest).length - 1] d) :
    ∀ (h : (y₁ :: rest).length - 1 < (y₁ :: rest).length),
      (c.shiftEdge x y₀ y₁ a (hfan.adj y₁ (by simp)) hcol1 hmiss0).IsMissing
        (y₁ :: rest)[(y₁ :: rest).length - 1] d := by
  have hy0_notMem : y₀ ∉ y₁ :: rest := (List.nodup_cons.mp hfan.nodup).1
  intro h
  have hlast_eq : (y₀ :: y₁ :: rest)[(y₀ :: y₁ :: rest).length - 1]'(by simp) =
      (y₁ :: rest)[(y₁ :: rest).length - 1]'h := by
    simp [List.length_cons]
  have hlast_c : c.IsMissing (y₁ :: rest)[(y₁ :: rest).length - 1] d := by
    rw [← hlast_eq]
    exact hdy (by simp)
  have hlast_mem : (y₁ :: rest)[(y₁ :: rest).length - 1] ∈ y₁ :: rest := List.getElem_mem h
  have hlast_ne_x : (y₁ :: rest)[(y₁ :: rest).length - 1] ≠ x :=
    (G.ne_of_adj (hfan.adj _ (List.Mem.tail y₀ hlast_mem))).symm
  have hlast_ne_y0 : (y₁ :: rest)[(y₁ :: rest).length - 1] ≠ y₀ :=
    fun heq => hy0_notMem (heq ▸ hlast_mem)
  exact c.shiftEdge_isMissing_of_ne (hfan.adj y₁ (by simp)) hcol1 hmiss0
    hlast_ne_x hlast_ne_y0 hlast_c

/-- If a color `d` is missing at both `x` and the last vertex of a Vizing fan `L`,
we can shift the fan and color `s(x, L[0])`, strictly reducing the set of uncolored edges. -/
lemma color_of_fan_common_missing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (x : V) :
    ∀ (L : List V) (c : PartialColoring G k) (d : Fin k),
      IsFan c x L →
      c.IsMissing x d →
      (∀ (h : L.length - 1 < L.length), c.IsMissing L[L.length - 1] d) →
      ∃ c' : PartialColoring G k,
        ∀ (h0 : 0 < L.length), c'.uncoloredEdges = c.uncoloredEdges.erase s(x, L[0])
  | [], _, _, hfan, _, _ => absurd rfl hfan.nonempty
  | [y₀], c, d, _, hdx, hdy =>
      ⟨c.colorEdge x y₀ d hdx (hdy (by simp)),
        fun _ => c.colorEdge_uncoloredEdges x y₀ d hdx (hdy (by simp))⟩
  | y₀ :: y₁ :: rest, c, d, hfan, hdx, hdy => by
      obtain ⟨a, hcol1, hmiss0⟩ := hfan.step 0 (by simp)
      dsimp at hcol1 hmiss0
      have hadj1 : G.Adj x y₁ := hfan.adj y₁ (by simp)
      let c₂ := c.shiftEdge x y₀ y₁ a hadj1 hcol1 hmiss0
      have hc2x_d : c₂.IsMissing x d := c.shiftEdge_isMissing_left hadj1 hcol1 hmiss0 hdx
      have hfan2 : IsFan c₂ x (y₁ :: rest) := hfan.shift_tail hcol1 hmiss0
      have hc2_last_d := hfan.shift_tail_isMissing_last hcol1 hmiss0 hdy
      obtain ⟨c', hc'⟩ := color_of_fan_common_missing x (y₁ :: rest) c₂ d hfan2 hc2x_d hc2_last_d
      refine ⟨c', fun _ => ?_⟩
      rw [hc' (by simp)]
      exact c.shiftEdge_uncoloredEdges_erase hadj1 hcol1 hmiss0

/-- Given a Vizing fan `L` at `x`, a color `c₀` missing at `x`, and a color `d` missing at both
the last vertex `L[L.length - 1]` and an earlier vertex `L[j']` whose successor edge
`s(x, L[j' + 1])` has color `d`, swapping the `(c₀, d)` Kempe component of `x` yields a
partial coloring with `s(x, L[0])` erased from `uncoloredEdges`. -/
lemma IsFan.color_via_kempe_swap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : PartialColoring G k} {x : V} {L : List V} {c₀ d : Fin k} {j' : ℕ}
    (hfan : IsFan c x L) (hL_pos : 0 < L.length) (hj'1 : j' + 1 < L.length)
    (hc0_x : c.IsMissing x c₀) (hd_last : c.IsMissing L[L.length - 1] d)
    (hcol_j1 : c.color s(x, L[j' + 1]) = some d) (hd_j' : c.IsMissing L[j'] d) :
    ∃ c'' : PartialColoring G k,
      c''.uncoloredEdges = c.uncoloredEdges.erase s(x, L[0]) := by
  let m : ℕ := L.length - 1
  have hm : m < L.length := by omega
  have hj'_lt : j' < L.length := by omega
  have hj'_ne_m : j' ≠ m := by omega
  let K := c.kempeGraph c₀ d
  let c' := c.kempeSwap c₀ d x
  have hnot_both : ¬ (K.Reachable x L[j'] ∧ K.Reachable x L[m]) :=
    hfan.kempe_not_reachable_both hj'_lt hm hj'_ne_m hc0_x hd_j' hd_last
  have hd_x' : c'.IsMissing x d := c.kempeSwap_isMissing_self_right c₀ d hc0_x
  have hc'_uncol : c'.uncoloredEdges = c.uncoloredEdges :=
    c.kempeSwap_uncoloredEdges c₀ d x
  by_cases hr : K.Reachable x L[j']
  · have hnot_m : ¬ K.Reachable x L[m] := fun hm' => hnot_both ⟨hr, hm'⟩
    have hd_m' : c'.IsMissing L[m] d :=
      (c.kempeSwap_isMissing_of_not_reachable c₀ d x L[m] d hnot_m).mpr hd_last
    have hfan' : IsFan c' x L :=
      hfan.kempeSwap_preserve_full hc0_x hj'1 rfl hj'_lt hcol_j1 hd_j' hr
    obtain ⟨c'', hc''⟩ := color_of_fan_common_missing x L c' d hfan' hd_x' (fun _ => hd_m')
    exact ⟨c'', by rw [hc'' hL_pos, hc'_uncol]⟩
  · let L₁ : List V := L.take (j' + 1)
    have hL1_len : L₁.length = j' + 1 := by
      simp [L₁, List.length_take]
      omega
    have hL1_pos : 0 < L₁.length := by omega
    have hd_j'_c' : c'.IsMissing L[j'] d :=
      (c.kempeSwap_isMissing_of_not_reachable c₀ d x L[j'] d hr).mpr hd_j'
    have hfan1 : IsFan c' x L₁ :=
      hfan.kempeSwap_preserve_take hL_pos hc0_x hj'1 rfl hcol_j1
    have hlast1 : ∀ (h : L₁.length - 1 < L₁.length), c'.IsMissing L₁[L₁.length - 1] d := by
      intro h
      have hidx : L₁.length - 1 = j' := by omega
      have hlast_eq : L₁[L₁.length - 1]'h = L[j']'hj'_lt := by
        simp only [hidx, L₁, List.getElem_take]
      rw [hlast_eq]
      exact hd_j'_c'
    obtain ⟨c'', hc''⟩ := color_of_fan_common_missing x L₁ c' d hfan1 hd_x' hlast1
    have h0eq : L₁[0] = L[0] := by simp [L₁]
    exact ⟨c'', by rw [hc'' hL1_pos, h0eq, hc'_uncol]⟩

/-- Any partial `(Δ + 1)`-edge-coloring with an uncolored edge can be recolored to strictly
decrease the number of uncolored edges. -/
lemma extend_one_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : PartialColoring G (G.maxDegree + 1)) (e₀ : Sym2 V)
    (he₀ : e₀ ∈ c.uncoloredEdges) :
    ∃ c' : PartialColoring G (G.maxDegree + 1),
      c'.uncoloredEdges.card < c.uncoloredEdges.card := by
  have he₀_edge : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp he₀).1
  have he₀_none : c.color e₀ = none := (Finset.mem_filter.mp he₀).2
  induction e₀ using Sym2.inductionOn with
  | _ x y₀ =>
    have hxy0 : G.Adj x y₀ := G.mem_edgeSet.mp he₀_edge
    obtain ⟨L, hfan, hmax⟩ := IsFan.exists_maximal c hxy0 he₀_none
    have hL_pos : 0 < L.length := hfan.length_pos
    have hfirst_uncol : s(x, L[0]) ∈ c.uncoloredEdges := hfan.first_mem_uncoloredEdges hL_pos
    obtain ⟨d, hd_last⟩ := c.exists_missing L[L.length - 1]
    obtain ⟨c₀, hc0_x⟩ := c.exists_missing x
    by_cases hd_x : c.IsMissing x d
    · obtain ⟨c', hc'⟩ := color_of_fan_common_missing x L c d hfan hd_x (fun _ => hd_last)
      exact ⟨c', by rw [hc' hL_pos]; exact Finset.card_erase_lt_of_mem hfirst_uncol⟩
    · obtain ⟨j', hj'1, hcol_j1, hd_j'⟩ :=
        hfan.exists_repeat_index_of_maximal hmax hL_pos hd_last hd_x
      obtain ⟨c'', hc''⟩ :=
        hfan.color_via_kempe_swap hL_pos hj'1 hc0_x hd_last hcol_j1 hd_j'
      exact ⟨c'', by rw [hc'']; exact Finset.card_erase_lt_of_mem hfirst_uncol⟩

lemma exists_total_partialColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (n : ℕ) (c : PartialColoring G (G.maxDegree + 1)),
      c.uncoloredEdges.card ≤ n →
      ∃ c' : PartialColoring G (G.maxDegree + 1), c'.uncoloredEdges = ∅
  | 0, c, hcard =>
      ⟨c, Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)⟩
  | n + 1, c, hcard => by
      by_cases hemp : c.uncoloredEdges = ∅
      · exact ⟨c, hemp⟩
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨c₁, hc₁⟩ := extend_one_edge c e₀ he₀
        exact exists_total_partialColoring G n c₁ (by omega)

/-- Any partial `k`-edge-coloring with no uncolored edges induces a proper `k`-edge-coloring
of `G`. -/
lemma PartialColoring.exists_isProperEdgeColoring_of_uncoloredEdges_empty
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : PartialColoring G k) (hc_empty : c.uncoloredEdges = ∅) :
    ∃ f : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring f := by
  have hne_none : ∀ e : G.edgeSet, c.color e.val ≠ none := by
    intro e hnone
    have hmem : e.val ∈ c.uncoloredEdges :=
      Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.property, hnone⟩
    simp [hc_empty] at hmem
  have hisSome : ∀ e : G.edgeSet, (c.color e.val).isSome := by
    intro e
    cases h : c.color e.val with
    | none => exact absurd h (hne_none e)
    | some _ => rfl
  refine ⟨fun e => (c.color e.val).get (hisSome e), ?_⟩
  intro e f hef ⟨u, hue, huf⟩ hcol
  obtain ⟨v, he_eq⟩ := Sym2.mem_iff_exists.mp hue
  obtain ⟨w, hf_eq⟩ := Sym2.mem_iff_exists.mp huf
  have huv : G.Adj u v := by
    have h := e.property
    rw [he_eq] at h
    exact G.mem_edgeSet.mp h
  have huw : G.Adj u w := by
    have h := f.property
    rw [hf_eq] at h
    exact G.mem_edgeSet.mp h
  have hvw : v ≠ w := by
    intro h
    apply hef
    exact Subtype.ext (he_eq.trans (h ▸ hf_eq.symm))
  have hce : c.color s(u, v) = some ((c.color e.val).get (hisSome e)) := by
    rw [← he_eq]
    exact option_eq_some_get (c.color e.val) (hisSome e)
  have hcf : c.color s(u, w) = some ((c.color e.val).get (hisSome e)) := by
    dsimp only at hcol
    rw [hcol, ← hf_eq]
    exact option_eq_some_get (c.color f.val) (hisSome f)
  exact c.proper u v w huv huw hvw _ hce hcf

/-- Every finite simple graph `G` is `(G.maxDegree + 1)`-edge-colorable. -/
lemma edgeColorable_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) := by
  let c0 := PartialColoring.empty G (G.maxDegree + 1)
  obtain ⟨c, hc_empty⟩ := exists_total_partialColoring G c0.uncoloredEdges.card c0 le_rfl
  exact c.exists_isProperEdgeColoring_of_uncoloredEdges_empty hc_empty

/-- Every `k`-edge-colorable finite simple graph `G` has maximum degree at most `k`. -/
lemma maxDegree_le_of_edgeColorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (h : G.EdgeColorable k) :
    G.maxDegree ≤ k := by
  obtain ⟨c, hc⟩ := h
  apply G.maxDegree_le_of_forall_degree_le k
  intro v
  let f : {w : V // w ∈ G.neighborFinset v} → Fin k :=
    fun w => c ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hfeq
    by_contra hne
    have hw_ne : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
    have h1 : G.Adj v w₁.1 := (G.mem_neighborFinset v w₁.1).mp w₁.2
    have h2 : G.Adj v w₂.1 := (G.mem_neighborFinset v w₂.1).mp w₂.2
    have he_ne : (⟨s(v, w₁.1), G.mem_edgeSet.mpr h1⟩ : G.edgeSet) ≠
        ⟨s(v, w₂.1), G.mem_edgeSet.mpr h2⟩ := by
      intro heq
      have hs := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact hw_ne h
      · exact G.ne_of_adj h2 h
    have hadj : SimpleGraph.EdgesAdjacent s(v, w₁.1) s(v, w₂.1) :=
      ⟨v, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
    exact hc _ _ he_ne hadj hfeq
  calc G.degree v
      = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
    _ = Fintype.card {w : V // w ∈ G.neighborFinset v} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective f hf_inj
    _ = k := Fintype.card_fin k

/--
**Vizing's theorem (1964).**

Every finite simple graph satisfies $\Delta(G) \le \chi'(G) \le \Delta(G) + 1$.
-/
theorem overfull_conjecture.variants.vizing
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex ∧ G.chromaticIndex ≤ G.maxDegree + 1 := by
  have hupper : G.EdgeColorable (G.maxDegree + 1) := edgeColorable_maxDegree_add_one G
  have hne : {n | G.EdgeColorable n}.Nonempty := ⟨G.maxDegree + 1, hupper⟩
  have hmem : G.EdgeColorable G.chromaticIndex := Nat.sInf_mem hne
  exact ⟨maxDegree_le_of_edgeColorable G hmem, Nat.sInf_le hupper⟩

end OverfullConjecture
