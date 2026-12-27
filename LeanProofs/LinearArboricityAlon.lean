/-
SPDX-License-Identifier: CC-BY-NC-4.0 AND Apache-2.0
Copyright (c) 2026 ysf

Original proofs and helper lemmas in this file are licensed under the Creative Commons
Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0).

Portions of this file (`IsLinearForest`, `HasLinearForestDecomposition`, `linearArboricity`,
and the theorem statement `linear_arboricity_conjecture.variants.alon`) are reproduced verbatim
from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/LinearArboricityConjecture.lean`)
under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Alon's Asymptotic Linear Arboricity Theorem (1988)

Self-contained Lean 4.35 formalization of Alon's theorem [Al88]: for every `ε > 0` there exists
`Δ₀ : ℕ` such that every finite simple graph `G` with `G.maxDegree ≤ Δ` and `Δ ≥ Δ₀` satisfies
`(linearArboricity G : ℝ) ≤ (1 / 2 + ε) * Δ`.

## Proof Architecture (Elementary, Zero Measure Theory)

1. **Covering & `2d`-Regularization:** Covering edges by `k` linear forests yields a disjoint
   `k`-linear-forest decomposition (`linearArboricity G ≤ k`). Iterated `Sum`-doubling embeds
   any finite graph of max degree `≤ 2 d` into a `2 d`-regular finite simple graph `H`.
2. **Eulerian Orientation:** Strong induction on `|E(H)|` using longest-path cycle extraction
   orients any even-degree graph so `outDeg(v) = inDeg(v) = d` for all `v`.
3. **Finite-Space Lovász Local Lemma & Chernoff Bound:** Purely finite counting via `Set.ncard`
   on uniform product spaces `ι → α`, proving the Asymmetric/Symmetric LLL and an elementary
   Chernoff tail bound via `Finset.prod_univ_sum` and `Real.add_one_le_exp`.
4. **Bipartite Regularization & Hall Splitting:** Transposed `Sum`-doubling embeds any digraph
   with `inDeg ≤ m`, `outDeg ≤ m` into an `m`-regular bipartite graph, and Hall's Marriage
   Theorem peels it into `m` partial bijections (`inDeg ≤ 1`, `outDeg ≤ 1`).
5. **High-Girth Cycle Breaking (Second LLL):** In each `Hᵢ` (`c v - c u = i ≠ 0` in `ZMod p`),
   every undirected cycle of every `F_{i,j}` is a directed cycle of length `≥ p`. Truncating
   each cycle to a subpath of exact length `p` (Alon's key trick), the Symmetric LLL selects
   one edge per cycle forming a single matching `M`, leaving `m` acyclic linear forests.
6. **First LLL Vertex Coloring & Assembly:** With `k ^ 12 ≤ d < (k + 1) ^ 12`, Bertrand prime
   `k ^ 8 < p ≤ 2 * k ^ 8`, and `m = ⌊(1 + 1 / k) * (d / p)⌋₊`, the First Symmetric LLL gives
   `c : W → ZMod p` with `outDeg_r(v) ≤ m` and `inDeg_r(v) ≤ m`. Combining `H₀` (`4 m + 1`
   matchings) with `p - 1` high-girth pieces (`m + 1` linear forests each) yields
   `(p - 1) * (m + 1) + (4 * m + 1) ≤ (1 / 2 + ε) * Δ` for `Δ ≥ Δ₀(ε)`.
-/

@[expose] public section

namespace LinearArboricityConjecture

open SimpleGraph

variable {V : Type*}

/-- A **linear forest** is a graph whose connected components are paths: an acyclic graph in
which every vertex has at most two neighbours. -/
def IsLinearForest (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v, (F.neighborSet v).ncard ≤ 2

/-- `G` decomposes into `k` linear forests: there are `k` linear-forest subgraphs of `G`
such that every edge of `G` lies in exactly one of them. -/
def HasLinearForestDecomposition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Fin k → SimpleGraph V, (∀ i, IsLinearForest (D i) ∧ D i ≤ G) ∧
    ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v

/-- The **linear arboricity** `la(G)`: the least number of linear forests into which the edges
of `G` can be partitioned. -/
noncomputable def linearArboricity (G : SimpleGraph V) : ℕ :=
  sInf {k | HasLinearForestDecomposition G k}

/-! ### Section 1: Linear Forest Coverings, Matchings, Greedy Coloring, and Regularization -/

section BasicLinearForest

/-- Bridge between `Set.ncard` and `Finset.card` for any `DecidablePred` instance, avoiding
`DecidablePred` diamonds across theorem boundaries. -/
lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : ({x : α | P x}).ncard = (Finset.univ.filter P).card := by
  have hset : {x : α | P x} = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]

/-- Any subgraph of a linear forest on a finite vertex type is a linear forest. -/
lemma isLinearForest_mono {V : Type*} [Finite V] {F₁ F₂ : SimpleGraph V}
    (hle : F₁ ≤ F₂) (hF₂ : IsLinearForest F₂) : IsLinearForest F₁ := by
  refine ⟨hF₂.1.comap ⟨id, fun h => hle h⟩ Function.injective_id, fun v => ?_⟩
  exact (Set.ncard_le_ncard (fun w hw => hle hw) (Set.toFinite _)).trans (hF₂.2 v)

/-- Pulling back a linear forest along an injective map yields a linear forest. -/
lemma isLinearForest_comap {V W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : IsLinearForest F) {f : V → W} (hf : Function.Injective f) :
    IsLinearForest (F.comap f) := by
  refine ⟨SimpleGraph.IsAcyclic.of_comap ⟨f, hf⟩ hF.1, fun v => ?_⟩
  have hsub : f '' (F.comap f).neighborSet v ⊆ F.neighborSet (f v) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  calc
    ((F.comap f).neighborSet v).ncard
        = (f '' (F.comap f).neighborSet v).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ (F.neighborSet (f v)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := hF.2 (f v)

/-- A covering of the edges of `G` by `k` linear forests yields a disjoint linear-forest
decomposition of size `k`, hence `linearArboricity G ≤ k`. -/
lemma linearArboricity_le_of_cover {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (D : Fin k → SimpleGraph V) (hD : ∀ i, IsLinearForest (D i))
    (hcov : ∀ u v, G.Adj u v → ∃ i, (D i).Adj u v) :
    linearArboricity G ≤ k := by
  classical
  let D' : Fin k → SimpleGraph V := fun i =>
    { Adj := fun u v => G.Adj u v ∧ (D i).Adj u v ∧ ∀ j : Fin k, j < i → ¬ (D j).Adj u v
      symm := ⟨fun _ _ ⟨hg, hd, hmin⟩ =>
        ⟨G.adj_symm hg, (D i).adj_symm hd, fun j hj hdj => hmin j hj ((D j).adj_symm hdj)⟩⟩
      loopless := ⟨fun _ ⟨hg, _, _⟩ => G.irrefl hg⟩ }
  have hdec : HasLinearForestDecomposition G k := by
    refine ⟨D', fun i => ⟨isLinearForest_mono (fun u v h => h.2.1) (hD i),
      fun u v h => h.1⟩, fun u v => ?_⟩
    constructor
    · intro huv
      let S : Finset (Fin k) := Finset.univ.filter (fun i => (D i).Adj u v)
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hcov u v huv
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin k := S.min' hSne
      have hi₀_mem : (D i₀).Adj u v := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hi₀_min : ∀ j : Fin k, j < i₀ → ¬ (D j).Adj u v := by
        intro j hj hdj
        have hle : i₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)
        exact not_lt_of_ge hle hj
      refine ⟨i₀, ⟨huv, hi₀_mem, hi₀_min⟩, fun j ⟨_, hdj, hjmin⟩ => ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hi₀_min j hlt hdj
      · exact hjmin i₀ hgt hi₀_mem
    · rintro ⟨i, ⟨huv, _, _⟩, _⟩
      exact huv
  exact Nat.sInf_le hdec

/-- Linear arboricity is monotone under injective graph homomorphisms. -/
lemma linearArboricity_le_of_hom {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ}
    (D : Fin k → SimpleGraph W) (hD : ∀ i, IsLinearForest (D i))
    (hcov : ∀ u v, H.Adj u v → ∃ i, (D i).Adj u v) :
    linearArboricity G ≤ k := by
  refine linearArboricity_le_of_cover (fun i => (D i).comap f)
    (fun i => isLinearForest_comap (hD i) hf) (fun u v huv => ?_)
  exact hcov (f u) (f v) (f.map_rel huv)

/-- Every matching (graph in which every vertex has at most one neighbor) is a linear forest. -/
lemma isLinearForest_of_deg_le_one {V : Type*} [Finite V] {M : SimpleGraph V}
    (hdeg : ∀ v, (M.neighborSet v).ncard ≤ 1) : IsLinearForest M := by
  refine ⟨?_, fun v => (hdeg v).trans (by omega)⟩
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have h1 : M.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have h2 : M.Adj (c.getVert (c.length - 1)) (c.getVert c.length) := by
    have hlt : c.length - 1 < c.length := by omega
    have hstep := c.adj_getVert_succ hlt
    have heq : c.length - 1 + 1 = c.length := by omega
    rwa [heq] at hstep
  rw [Walk.getVert_zero] at h1
  rw [Walk.getVert_length] at h2
  have hmem1 : c.getVert 1 ∈ M.neighborSet v := h1
  have hmem2 : c.getVert (c.length - 1) ∈ M.neighborSet v := M.adj_symm h2
  have hne : c.getVert 1 ≠ c.getVert (c.length - 1) := by
    intro heq
    have hnodup : c.support.dropLast.Nodup := hc.nodup_dropLast_support
    have hlen_dl : c.support.dropLast.length = c.length := by
      simp [Walk.length_support]
    have h1_lt : 1 < c.support.dropLast.length := by omega
    have h2_lt : c.length - 1 < c.support.dropLast.length := by omega
    have hget1 : c.support.dropLast[1]'h1_lt = c.getVert 1 := by
      rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
    have hget2 : c.support.dropLast[c.length - 1]'h2_lt = c.getVert (c.length - 1) := by
      rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
    have hidx : 1 = c.length - 1 :=
      (hnodup.getElem_inj_iff (hi := h1_lt) (hj := h2_lt)).mp (by rw [hget1, hget2]; exact heq)
    omega
  have hsub : ({c.getVert 1, c.getVert (c.length - 1)} : Set V) ⊆ M.neighborSet v := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hmem1
    · exact hmem2
  have htwo : 2 ≤ (M.neighborSet v).ncard := by
    calc
      2 = ({c.getVert 1, c.getVert (c.length - 1)} : Set V).ncard := by
        rw [Set.ncard_pair hne]
      _ ≤ (M.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact absurd (htwo.trans (hdeg v)) (by omega)

/-- A proper `k`-edge-coloring of a finite simple graph partitions its edges into `k` matchings,
hence `k` linear forests. -/
lemma matching_cover_of_proper_edge_coloring {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k)
    (hc : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) :
    ∃ D : Fin k → SimpleGraph V,
      (∀ i, IsLinearForest (D i)) ∧ ∀ u v, G.Adj u v → ∃ i, (D i).Adj u v := by
  refine ⟨fun i =>
    { Adj := fun u v => G.Adj u v ∧ c s(u, v) = i
      symm := ⟨fun _ _ ⟨huv, hcol⟩ => ⟨G.adj_symm huv, by simpa [Sym2.eq_swap] using hcol⟩⟩
      loopless := ⟨fun _ ⟨hv, _⟩ => G.irrefl hv⟩ },
    fun i => ?_, fun u v huv => ⟨c s(u, v), huv, rfl⟩⟩
  apply isLinearForest_of_deg_le_one
  intro v
  by_cases hne : ∃ w, G.Adj v w ∧ c s(v, w) = i
  · obtain ⟨w₀, hw₀, hcw₀⟩ := hne
    have hsub : {w : V | G.Adj v w ∧ c s(v, w) = i} ⊆ {w₀} := by
      intro w ⟨hw, hcw⟩
      by_contra hwne
      exact hc v w w₀ hw hw₀ hwne (hcw.trans hcw₀.symm)
    calc
      ({w : V | G.Adj v w ∧ c s(v, w) = i} : Set V).ncard
          ≤ ({w₀} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton w₀
  · have hempty : {w : V | G.Adj v w ∧ c s(v, w) = i} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hne ⟨w, hw⟩
    change ({w : V | G.Adj v w ∧ c s(v, w) = i} : Set V).ncard ≤ 1
    rw [hempty, Set.ncard_empty]
    omega

/-- Extending a proper `(2 * Δ₀ + 1)`-edge-coloring across a single edge `s(a, b)` in a graph of
maximum degree `≤ Δ₀`. -/
lemma proper_edge_coloring_extend_edge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Δ₀ : ℕ)
    (hHdeg : ∀ v, H.degree v ≤ Δ₀) (a b : V)
    (c' : Sym2 V → Fin (2 * Δ₀ + 1))
    (hc' : ∀ u v w, (H.Adj u v ∧ s(u, v) ≠ s(a, b)) → (H.Adj u w ∧ s(u, w) ≠ s(a, b)) →
      v ≠ w → c' s(u, v) ≠ c' s(u, w)) :
    ∃ c : Sym2 V → Fin (2 * Δ₀ + 1),
      ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  let H' : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ s(u, v) ≠ s(a, b)
      symm := ⟨fun _ _ ⟨huv, hne'⟩ => ⟨H.adj_symm huv, by simpa [Sym2.eq_swap] using hne'⟩⟩
      loopless := ⟨fun _ ⟨hv, _⟩ => H.irrefl hv⟩ }
  have hH'le : H' ≤ H := fun _ _ h => h.1
  have hH'deg : ∀ v, H'.degree v ≤ Δ₀ := fun v =>
    (Finset.card_le_card fun w hw => by
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hH'le hw).trans (hHdeg v)
  let usedA : Finset (Fin (2 * Δ₀ + 1)) := (H'.neighborFinset a).image (fun w => c' s(a, w))
  let usedB : Finset (Fin (2 * Δ₀ + 1)) := (H'.neighborFinset b).image (fun w => c' s(b, w))
  have husedA : usedA.card ≤ Δ₀ :=
    Finset.card_image_le.trans
      (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hH'deg a)
  have husedB : usedB.card ≤ Δ₀ :=
    Finset.card_image_le.trans
      (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hH'deg b)
  have hused : (usedA ∪ usedB).card < (Finset.univ : Finset (Fin (2 * Δ₀ + 1))).card := by
    have h1 : (usedA ∪ usedB).card ≤ usedA.card + usedB.card := Finset.card_union_le _ _
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
  refine ⟨fun e' => if e' = s(a, b) then col else c' e', fun u v w huv huw hvw => ?_⟩
  by_cases hv : s(u, v) = s(a, b)
  · by_cases hw : s(u, w) = s(a, b)
    · exfalso
      have h1 := Sym2.eq_iff.mp hv
      have h2 := Sym2.eq_iff.mp hw
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hvw h4.symm
      · exact H.irrefl (h3 ▸ huv)
      · exact H.irrefl (h3 ▸ huv)
      · exact hvw h4.symm
    · simp only [hv, hw, ↓reduceIte]
      intro hEq
      have huw' : H'.Adj u w := ⟨huw, hw⟩
      rcases Sym2.eq_iff.mp hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · apply hcol_not
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨w, (H'.mem_neighborFinset u w).mpr huw', hEq.symm⟩)
      · apply hcol_not
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨w, (H'.mem_neighborFinset u w).mpr huw', hEq.symm⟩)
  · by_cases hw : s(u, w) = s(a, b)
    · simp only [hv, hw, ↓reduceIte]
      intro hEq
      have huv' : H'.Adj u v := ⟨huv, hv⟩
      rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · apply hcol_not
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨v, (H'.mem_neighborFinset u v).mpr huv', hEq⟩)
      · apply hcol_not
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v, (H'.mem_neighborFinset u v).mpr huv', hEq⟩)
    · simp only [hv, hw, ↓reduceIte]
      exact hc' u v w ⟨huv, hv⟩ ⟨huw, hw⟩ hvw

/-- Greedy `(2 * Δ₀ + 1)`-edge-coloring for any finite simple graph of maximum degree `≤ Δ₀`. -/
lemma exists_proper_edge_coloring_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ₀ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ₀) :
    ∃ c : Sym2 V → Fin (2 * Δ₀ + 1),
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  suffices h : ∀ (n : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n → (∀ v, H.degree v ≤ Δ₀) →
      ∃ c : Sym2 V → Fin (2 * Δ₀ + 1),
        ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) by
    exact h G.edgeFinset.card G rfl hdeg
  intro n
  induction n with
  | zero =>
    intro H _ hcard _
    refine ⟨fun _ => ⟨0, by omega⟩, fun u v _ huv _ _ => ?_⟩
    have hmem : s(u, v) ∈ H.edgeFinset := H.mem_edgeFinset.mpr huv
    have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    omega
  | succ n ih =>
    intro H _ hcard hHdeg
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ a b =>
      let H' : SimpleGraph V :=
        { Adj := fun u v => H.Adj u v ∧ s(u, v) ≠ s(a, b)
          symm := ⟨fun _ _ ⟨huv, hne'⟩ => ⟨H.adj_symm huv, by simpa [Sym2.eq_swap] using hne'⟩⟩
          loopless := ⟨fun _ ⟨hv, _⟩ => H.irrefl hv⟩ }
      have hH'le : H' ≤ H := fun _ _ h => h.1
      have hH'edges : H'.edgeFinset = H.edgeFinset.erase s(a, b) := by
        ext e'
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeSet]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      have hH'card : H'.edgeFinset.card = n := by
        rw [hH'edges, Finset.card_erase_of_mem he, hcard]
        omega
      have hH'deg : ∀ v, H'.degree v ≤ Δ₀ := fun v =>
        (Finset.card_le_card fun w hw => by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hH'le hw).trans (hHdeg v)
      obtain ⟨c', hc'⟩ := ih H' hH'card hH'deg
      exact proper_edge_coloring_extend_edge H Δ₀ hHdeg a b c' hc'

/-- Greedy `(2 * Δ₀ + 1)`-edge-coloring decomposes any finite graph of max degree `≤ Δ₀` into
`2 * Δ₀ + 1` matchings (hence `2 * Δ₀ + 1` linear forests). -/
lemma exists_matching_cover_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ₀ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ₀) :
    ∃ D : Fin (2 * Δ₀ + 1) → SimpleGraph V,
      (∀ i, IsLinearForest (D i)) ∧ ∀ u v, G.Adj u v → ∃ i, (D i).Adj u v := by
  obtain ⟨c, hc⟩ := exists_proper_edge_coloring_of_degree_le G Δ₀ hdeg
  exact matching_cover_of_proper_edge_coloring G c hc

/-- Twin-doubling graph on `V ⊕ V` linking each vertex of `G` with degree `< D` to its twin. -/
def regularDoubleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v ∧ G.degree u < D
    | Sum.inr u, Sum.inl v => u = v ∧ G.degree u < D
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.adj_symm h
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (u | u) h <;> exact G.irrefl h⟩

/-- Left-copy degree in `regularDoubleGraph G D`: increases by `1` whenever `G.degree u < D`. -/
lemma regularDoubleGraph_degree_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) [DecidableRel (regularDoubleGraph G D).Adj] (u : V) :
    (regularDoubleGraph G D).degree (Sum.inl u) =
      if G.degree u < D then G.degree u + 1 else G.degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hlt : G.degree u < D
  · simp only [hlt, ↓reduceIte]
    have heq : (regularDoubleGraph G D).neighborFinset (Sum.inl u) =
        insert (Sum.inr u) ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext y
      cases y with
      | inl v =>
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj u v ↔ _
        simp [SimpleGraph.mem_neighborFinset]
      | inr v =>
        rw [SimpleGraph.mem_neighborFinset]
        change (u = v ∧ G.degree u < D) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
    rw [heq, Finset.card_insert_of_notMem, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp
  · simp only [hlt, ↓reduceIte]
    have heq : (regularDoubleGraph G D).neighborFinset (Sum.inl u) =
        (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y
      cases y with
      | inl v =>
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj u v ↔ _
        simp [SimpleGraph.mem_neighborFinset]
      | inr v =>
        rw [SimpleGraph.mem_neighborFinset]
        change (u = v ∧ G.degree u < D) ↔ _
        simp [hlt]
    rw [heq, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

/-- Right-copy degree in `regularDoubleGraph G D`: increases by `1` whenever `G.degree u < D`. -/
lemma regularDoubleGraph_degree_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) [DecidableRel (regularDoubleGraph G D).Adj] (u : V) :
    (regularDoubleGraph G D).degree (Sum.inr u) =
      if G.degree u < D then G.degree u + 1 else G.degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hlt : G.degree u < D
  · simp only [hlt, ↓reduceIte]
    have heq : (regularDoubleGraph G D).neighborFinset (Sum.inr u) =
        insert (Sum.inl u) ((G.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext y
      cases y with
      | inl v =>
        rw [SimpleGraph.mem_neighborFinset]
        change (u = v ∧ G.degree u < D) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
      | inr v =>
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj u v ↔ _
        simp [SimpleGraph.mem_neighborFinset]
    rw [heq, Finset.card_insert_of_notMem, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp
  · simp only [hlt, ↓reduceIte]
    have heq : (regularDoubleGraph G D).neighborFinset (Sum.inr u) =
        (G.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y
      cases y with
      | inl v =>
        rw [SimpleGraph.mem_neighborFinset]
        change (u = v ∧ G.degree u < D) ↔ _
        simp [hlt]
      | inr v =>
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj u v ↔ _
        simp [SimpleGraph.mem_neighborFinset]
    rw [heq, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

/-- Doubling step for `D`-regularization: taking two copies of `G` and linking each vertex of
degree `< D` to its twin increases every vertex degree `< D` by `1` without exceeding `D`. -/
lemma exists_regular_embedding_aux (D : ℕ) :
    ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → (∀ v, D - G.degree v ≤ k) →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
        (f : G →g H), Function.Injective f ∧ ∀ w, H.degree w = D := by
  intro k
  induction k with
  | zero =>
    intro V _ G _ hle hdef
    refine ⟨V, inferInstance, G, inferInstance, SimpleGraph.Hom.id, Function.injective_id,
      fun v => ?_⟩
    have h1 := hle v
    have h2 := hdef v
    omega
  | succ k ih =>
    intro V _ G _ hle hdef
    classical
    have hle' : ∀ x : V ⊕ V, (regularDoubleGraph G D).degree x ≤ D := by
      rintro (u | u)
      · rw [regularDoubleGraph_degree_inl]; have := hle u; split_ifs <;> omega
      · rw [regularDoubleGraph_degree_inr]; have := hle u; split_ifs <;> omega
    have hdef' : ∀ x : V ⊕ V, D - (regularDoubleGraph G D).degree x ≤ k := by
      rintro (u | u)
      · rw [regularDoubleGraph_degree_inl]; have := hle u; have := hdef u; split_ifs <;> omega
      · rw [regularDoubleGraph_degree_inr]; have := hle u; have := hdef u; split_ifs <;> omega
    obtain ⟨W, hWfin, H, hHdec, g, hginj, hHreg⟩ :=
      ih (V ⊕ V) (regularDoubleGraph G D) hle' hdef'
    let inlHom : G →g regularDoubleGraph G D := ⟨Sum.inl, fun h => h⟩
    exact ⟨W, hWfin, H, hHdec, g.comp inlHom, hginj.comp Sum.inl_injective, hHreg⟩

/-- Every finite simple graph with all degrees `≤ D` embeds into a `D`-regular finite simple graph. -/
lemma exists_regular_embedding {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (hle : ∀ v, G.degree v ≤ D) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (f : G →g H), Function.Injective f ∧ ∀ w, H.degree w = D :=
  exists_regular_embedding_aux D D V G hle (fun _ => Nat.sub_le _ _)

end BasicLinearForest

/-! ### Section 2: Balanced (Eulerian) Orientation of Even-Degree Graphs -/

section EulerianOrientation

/-- A nonempty bounded predicate on `ℕ` attains its maximum. -/
lemma exists_max_nat {P : ℕ → Prop} (h0 : ∃ n, P n) (hbd : ∃ B, ∀ n, P n → n ≤ B) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  obtain ⟨B, hB⟩ := hbd
  let S : Finset ℕ := (Finset.range (B + 1)).filter P
  have hSne : S.Nonempty := by
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hB n hn; omega), hn⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun n hn => ?_⟩
  exact Finset.le_max' S n
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hB n hn; omega), hn⟩)

/-- Endpoints of an edge in `p.edges` lie in `p.support`. -/
lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {x y a b : V} (p : G.Walk x y) (h : s(a, b) ∈ p.edges) :
    a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => simp at h
  | @cons u v w huv q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp [Walk.start_mem_support]⟩
      · exact ⟨by simp [Walk.start_mem_support], by simp⟩
    · obtain ⟨ha, hb⟩ := ih hmem
      exact ⟨by simp [ha], by simp [hb]⟩

/-- Every finite even-degree graph with at least one edge contains a simple cycle
`Walk.cons hbw r` where `r` is a path avoiding `s(b, w)`. -/
lemma exists_cycle_of_even_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : ∀ v, Even (H.degree v)) (hne : ∃ u v, H.Adj u v) :
    ∃ (b w : V) (_ : H.Adj b w) (r : H.Walk w b), r.IsPath ∧ s(b, w) ∉ r.edges := by
  let P : ℕ → Prop := fun n => ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = n
  have h1 : P 1 := by
    obtain ⟨u, v, huv⟩ := hne
    refine ⟨u, v, Walk.cons huv .nil, Walk.IsPath.mk' ?_, rfl⟩
    simp [H.ne_of_adj huv]
  have hbd : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨a, b, p, hp, rfl⟩
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    omega
  obtain ⟨m, ⟨a, b, p, hp, hplen⟩, hmax⟩ := exists_max_nat ⟨1, h1⟩ ⟨Fintype.card V, hbd⟩
  have hm1 : 1 ≤ m := hmax 1 h1
  have hrev_len : p.reverse.length = m := by simpa [Walk.length_reverse] using hplen
  cases hrev : p.reverse with
  | nil =>
    rw [hrev, Walk.length_nil] at hrev_len
    omega
  | @cons _ b' _ hbb' q =>
    have hp_rev : (Walk.cons hbb' q).IsPath := hrev ▸ hp.reverse
    have hb_not_q : b ∉ q.support := (List.nodup_cons.mp hp_rev.support_nodup).1
    have hdeg_pos : 1 ≤ H.degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨b', (H.mem_neighborFinset b b').mpr hbb'⟩
    have hdeg_ge2 : 2 ≤ H.degree b := by
      obtain ⟨t, ht⟩ := heven b
      omega
    have herase_pos : 0 < ((H.neighborFinset b).erase b').card := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b b').mpr hbb'),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp herase_pos
    have hwb' : w ≠ b' := (Finset.mem_erase.mp hw_mem).1
    have hbw : H.Adj b w := (H.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw_mem).2
    have hw_supp : w ∈ p.support := by
      by_contra hw_not
      have hw_not_rev : w ∉ p.reverse.support := by
        simpa [Walk.support_reverse] using hw_not
      let p' : H.Walk w a := Walk.cons (H.adj_symm hbw) p.reverse
      have hp'_path : p'.IsPath :=
        Walk.IsPath.mk' (List.nodup_cons.mpr ⟨hw_not_rev, hp.reverse.support_nodup⟩)
      have hp'_len : p'.length = m + 1 := by
        simp [p', hrev_len]
      have hle := hmax (m + 1) ⟨w, a, p', hp'_path, hp'_len⟩
      omega
    let r : H.Walk w b := p.dropUntil w hw_supp
    have hr_path : r.IsPath :=
      Walk.IsPath.mk' (hp.support_nodup.sublist (p.support_dropUntil_suffix_support hw_supp).sublist)
    have hr_not_edge : s(b, w) ∉ r.edges := by
      intro hmem
      have hmem_p : s(b, w) ∈ p.edges := p.edges_dropUntil_subset_edges hw_supp hmem
      have hmem_rev : s(b, w) ∈ p.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]
        exact hmem_p
      rw [hrev, Walk.edges_cons, List.mem_cons] at hmem_rev
      rcases hmem_rev with heq | hmem_q
      · rcases Sym2.eq_iff.mp heq with ⟨_, h1'⟩ | ⟨h1', _⟩
        · exact hwb' h1'
        · exact H.ne_of_adj hbb' h1'
      · exact hb_not_q (mem_support_of_mem_edges q hmem_q).1
    exact ⟨b, w, hbw, r, hr_path, hr_not_edge⟩

/-- Directed edge relation obtained by orienting each edge along a walk `p`. -/
def walkDir {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → V → V → Prop
  | _, _, .nil, _, _ => False
  | _, _, .cons (u := a) (v := b) _ q, u, v => (u = a ∧ v = b) ∨ walkDir q u v

lemma walkDir_mem_support {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) (h : walkDir p u v) :
    u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact ⟨by simp, by simp [Walk.start_mem_support]⟩
    · obtain ⟨hu, hv⟩ := ih hq
      exact ⟨by simp [hu], by simp [hv]⟩

lemma walkDir_snd_mem_support_tail {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) (h : walkDir p u v) :
    v ∈ p.support.tail := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab q _ =>
    simp only [Walk.support_cons, List.tail_cons]
    rcases h with ⟨_, rfl⟩ | hq
    · exact Walk.start_mem_support q
    · exact (walkDir_mem_support q hq).2

lemma walkDir_mem_edges {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) (h : walkDir p u v) :
    s(u, v) ∈ p.edges := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab q ih =>
    simp only [Walk.edges_cons, List.mem_cons]
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact Or.inl rfl
    · exact Or.inr (ih hq)

lemma mem_edges_iff_walkDir {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) :
    s(u, v) ∈ p.edges ↔ walkDir p u v ∨ walkDir p v u := by
  induction p with
  | nil => simp [walkDir]
  | @cons a b c hab q ih =>
    simp only [Walk.edges_cons, List.mem_cons, walkDir, Sym2.eq_iff, ih]
    tauto

lemma walkDir_antisymm {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) (hnodup : p.edges.Nodup) (h : walkDir p u v) :
    ¬ walkDir p v u := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab q ih =>
    simp only [Walk.edges_cons, List.nodup_cons] at hnodup
    rcases h with ⟨rfl, rfl⟩ | hq
    · rintro (⟨h1, _⟩ | hq')
      · exact G.ne_of_adj hab h1.symm
      · have hmem : s(u, v) ∈ q.edges := by
          simpa [Sym2.eq_swap] using walkDir_mem_edges q hq'
        exact hnodup.1 hmem
    · rintro (⟨rfl, rfl⟩ | hq')
      · have hmem : s(v, u) ∈ q.edges := by
          simpa [Sym2.eq_swap] using walkDir_mem_edges q hq
        exact hnodup.1 hmem
      · exact ih hnodup.2 hq hq'

lemma walkDir_path_out_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (z : V) :
    ({v : V | walkDir p z v}).ncard = if z ∈ p.support ∧ z ≠ y then 1 else 0 := by
  classical
  rw [ncard_setOf_eq_card_filter]
  induction p with
  | @nil w =>
    have h0 : (Finset.univ.filter fun v => walkDir (Walk.nil : G.Walk w w) z v) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      simp [walkDir] at h
    rw [h0, Finset.card_empty]
    simp
  | @cons a b c hab q ih =>
    have hnodup : (a :: q.support).Nodup := by simpa [Walk.support_cons] using hp.support_nodup
    have ha_not : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := Walk.IsPath.mk' (List.nodup_cons.mp hnodup).2
    by_cases hza : z = a
    · subst hza
      have hac : z ≠ c := fun h => ha_not (h ▸ Walk.end_mem_support q)
      have hfilt : (Finset.univ.filter fun v => walkDir (Walk.cons hab q) z v) = {b} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, walkDir]
        constructor
        · rintro (⟨_, rfl⟩ | hq')
          · rfl
          · exact (ha_not (walkDir_mem_support q hq').1).elim
        · rintro rfl
          simp
      rw [hfilt, Finset.card_singleton]
      simp [hac]
    · have hfilt : (Finset.univ.filter fun v => walkDir (Walk.cons hab q) z v) =
          (Finset.univ.filter fun v => walkDir q z v) := by
        ext v
        simp [walkDir, hza]
      rw [hfilt, ih hq_path]
      simp [hza]

lemma walkDir_path_in_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (z : V) :
    ({u : V | walkDir p u z}).ncard = if z ∈ p.support ∧ z ≠ x then 1 else 0 := by
  classical
  rw [ncard_setOf_eq_card_filter]
  induction p with
  | @nil w =>
    have h0 : (Finset.univ.filter fun u => walkDir (Walk.nil : G.Walk w w) u z) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      simp [walkDir] at h
    rw [h0, Finset.card_empty]
    simp
  | @cons a b c hab q ih =>
    have hnodup : (a :: q.support).Nodup := by simpa [Walk.support_cons] using hp.support_nodup
    have ha_not : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := Walk.IsPath.mk' (List.nodup_cons.mp hnodup).2
    by_cases hzb : z = b
    · subst hzb
      have hba : z ≠ a := (G.ne_of_adj hab).symm
      have hfilt : (Finset.univ.filter fun u => walkDir (Walk.cons hab q) u z) = {a} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, walkDir]
        constructor
        · rintro (⟨rfl, _⟩ | hq')
          · rfl
          · have htail : z ∈ q.support.tail := walkDir_snd_mem_support_tail q hq'
            have hcons : q.support = z :: q.support.tail := by
              cases q <;> rfl
            have hqnd : (z :: q.support.tail).Nodup := hcons ▸ hq_path.support_nodup
            exact ((List.nodup_cons.mp hqnd).1 htail).elim
        · rintro rfl
          simp
      rw [hfilt, Finset.card_singleton]
      simp [hba, Walk.start_mem_support]
    · have hfilt : (Finset.univ.filter fun u => walkDir (Walk.cons hab q) u z) =
          (Finset.univ.filter fun u => walkDir q u z) := by
        ext u
        simp [walkDir, hzb]
      rw [hfilt, ih hq_path]
      by_cases hza : z = a
      · subst hza
        simp [ha_not]
      · simp [hza, hzb]

/-- Out-degree of a vertex `z` in the directed cycle `Walk.cons hbw r` closing a path
`r : G.Walk w b` with edge `hbw : G.Adj b w`. -/
lemma walkDir_cycle_out_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {b w : V} (hbw : G.Adj b w) (r : G.Walk w b) (hr_path : r.IsPath) (z : V) :
    ({v : V | walkDir (Walk.cons hbw r) z v}).ncard = if z ∈ r.support then 1 else 0 := by
  classical
  rw [ncard_setOf_eq_card_filter]
  let c : G.Walk b b := Walk.cons hbw r
  change (Finset.univ.filter (walkDir c z ·)).card = if z ∈ r.support then 1 else 0
  by_cases hzb : z = b
  · subst hzb
    have hr_zero : (Finset.univ.filter (walkDir r z ·)).card = 0 := by
      rw [← ncard_setOf_eq_card_filter, walkDir_path_out_card r hr_path z]
      simp
    have hfilt : (Finset.univ.filter (walkDir c z ·)) = {w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c, walkDir]
      constructor
      · rintro (⟨_, rfl⟩ | hrv)
        · rfl
        · exfalso
          have hpos : 0 < (Finset.univ.filter (walkDir r z ·)).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrv⟩⟩
          omega
      · rintro rfl
        simp
    rw [hfilt, Finset.card_singleton]
    simp [Walk.end_mem_support]
  · have hfilt : (Finset.univ.filter (walkDir c z ·)) = (Finset.univ.filter (walkDir r z ·)) := by
      ext v
      simp [c, walkDir, hzb]
    rw [hfilt, ← ncard_setOf_eq_card_filter, walkDir_path_out_card r hr_path z]
    simp [hzb]

/-- In-degree of a vertex `z` in the directed cycle `Walk.cons hbw r` closing a path
`r : G.Walk w b` with edge `hbw : G.Adj b w`. -/
lemma walkDir_cycle_in_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {b w : V} (hbw : G.Adj b w) (r : G.Walk w b) (hr_path : r.IsPath) (z : V) :
    ({u : V | walkDir (Walk.cons hbw r) u z}).ncard = if z ∈ r.support then 1 else 0 := by
  classical
  rw [ncard_setOf_eq_card_filter]
  let c : G.Walk b b := Walk.cons hbw r
  change (Finset.univ.filter (walkDir c · z)).card = if z ∈ r.support then 1 else 0
  by_cases hzw : z = w
  · subst hzw
    have hr_zero : (Finset.univ.filter (walkDir r · z)).card = 0 := by
      rw [← ncard_setOf_eq_card_filter, walkDir_path_in_card r hr_path z]
      simp
    have hfilt : (Finset.univ.filter (walkDir c · z)) = {b} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c, walkDir]
      constructor
      · rintro (⟨rfl, _⟩ | hru)
        · rfl
        · exfalso
          have hpos : 0 < (Finset.univ.filter (walkDir r · z)).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru⟩⟩
          omega
      · rintro rfl
        simp
    rw [hfilt, Finset.card_singleton]
    simp [Walk.start_mem_support]
  · have hfilt : (Finset.univ.filter (walkDir c · z)) = (Finset.univ.filter (walkDir r · z)) := by
      ext u
      simp [c, walkDir, hzw]
    rw [hfilt, ← ncard_setOf_eq_card_filter, walkDir_path_in_card r hr_path z]
    simp [hzw]

/-- Deleting the edges of a simple cycle `Walk.cons hbw r` from an even-degree graph preserves
even degree at every vertex. -/
lemma even_degree_remove_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hGeven : ∀ v, Even (G.degree v))
    {b w : V} (hbw : G.Adj b w) (r : G.Walk w b) (hr_path : r.IsPath)
    (hnot_mem : s(b, w) ∉ r.edges)
    (hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ (Walk.cons hbw r).edges) :
    ∀ z : V, Even (G'.degree z) := by
  classical
  let c : G.Walk b b := Walk.cons hbw r
  have hc_edges_nodup : c.edges.Nodup :=
    List.nodup_cons.mpr ⟨hnot_mem, hr_path.edges_nodup⟩
  intro z
  let Sout := Finset.univ.filter (walkDir c z ·)
  let Sin := Finset.univ.filter (walkDir c · z)
  have hdisj_oi : Disjoint Sout Sin := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact walkDir_antisymm c hc_edges_nodup (Finset.mem_filter.mp hv1).2
      (Finset.mem_filter.mp hv2).2
  have hpart : G.neighborFinset z = G'.neighborFinset z ∪ (Sout ∪ Sin) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Sout, Sin, hG'_adj]
    constructor
    · intro hzv
      by_cases hmem : s(z, v) ∈ c.edges
      · exact Or.inr ((mem_edges_iff_walkDir c).mp hmem)
      · exact Or.inl ⟨hzv, hmem⟩
    · rintro (⟨hzv, _⟩ | (h1 | h2))
      · exact hzv
      · exact Walk.adj_of_mem_edges c (walkDir_mem_edges c h1)
      · exact G.adj_symm (Walk.adj_of_mem_edges c (walkDir_mem_edges c h2))
  have hdisj_g : Disjoint (G'.neighborFinset z) (Sout ∪ Sin) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hnot : s(z, v) ∉ c.edges := ((hG'_adj z v).mp ((G'.mem_neighborFinset z v).mp hv1)).2
    rcases Finset.mem_union.mp hv2 with h1 | h2
    · exact hnot (walkDir_mem_edges c (Finset.mem_filter.mp h1).2)
    · exact hnot (by simpa [Sym2.eq_swap] using walkDir_mem_edges c (Finset.mem_filter.mp h2).2)
  have hdeg_eq : G.degree z = G'.degree z + (Sout.card + Sin.card) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, hpart,
      Finset.card_union_of_disjoint hdisj_g, Finset.card_union_of_disjoint hdisj_oi]
  have hsame : Sout.card = Sin.card := by
    dsimp only [Sout, Sin]
    rw [← ncard_setOf_eq_card_filter, ← ncard_setOf_eq_card_filter]
    dsimp only [c]
    rw [walkDir_cycle_out_card hbw r hr_path z, walkDir_cycle_in_card hbw r hr_path z]
  obtain ⟨t, ht⟩ := hGeven z
  refine ⟨t - Sout.card, ?_⟩
  omega

/-- Combining a directed simple cycle `Walk.cons hbw r` with a balanced orientation `dir'` of the
edge-complement graph `G'` yields a balanced orientation of `G`. -/
lemma balanced_orientation_union_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) {b w : V} (hbw : G.Adj b w) (r : G.Walk w b) (hr_path : r.IsPath)
    (hnot_mem : s(b, w) ∉ r.edges)
    (hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ (Walk.cons hbw r).edges)
    {dir' : V → V → Prop}
    (hanti' : ∀ u v, dir' u v → ¬ dir' v u)
    (hor' : ∀ u v, (dir' u v ∨ dir' v u) ↔ G'.Adj u v)
    (hbal' : ∀ v, ({u : V | dir' v u}).ncard = ({u : V | dir' u v}).ncard) :
    let dir : V → V → Prop := fun u v => walkDir (Walk.cons hbw r) u v ∨ dir' u v
    (∀ u v, dir u v → ¬ dir v u) ∧
    (∀ u v, (dir u v ∨ dir v u) ↔ G.Adj u v) ∧
    (∀ z, ({v : V | dir z v}).ncard = ({u : V | dir u z}).ncard) := by
  classical
  let c : G.Walk b b := Walk.cons hbw r
  have hc_edges_nodup : c.edges.Nodup :=
    List.nodup_cons.mpr ⟨hnot_mem, hr_path.edges_nodup⟩
  refine ⟨fun u v h => ?_, fun u v => ?_, fun z => ?_⟩
  · rcases h with hc' | hd'
    · rintro (hc'' | hd'')
      · exact walkDir_antisymm c hc_edges_nodup hc' hc''
      · have hnot := ((hG'_adj v u).mp ((hor' v u).mp (Or.inl hd''))).2
        exact hnot (by rw [Sym2.eq_swap]; exact walkDir_mem_edges c hc')
    · rintro (hc'' | hd'')
      · have hnot := ((hG'_adj u v).mp ((hor' u v).mp (Or.inl hd'))).2
        exact hnot (by rw [Sym2.eq_swap]; exact walkDir_mem_edges c hc'')
      · exact hanti' u v hd' hd''
  · constructor
    · rintro ((h1 | h2) | (h3 | h4))
      · exact Walk.adj_of_mem_edges c (walkDir_mem_edges c h1)
      · exact ((hG'_adj u v).mp ((hor' u v).mp (Or.inl h2))).1
      · exact G.adj_symm (Walk.adj_of_mem_edges c (walkDir_mem_edges c h3))
      · exact ((hG'_adj u v).mp ((hor' u v).mp (Or.inr h4))).1
    · intro huv
      by_cases hmem : s(u, v) ∈ c.edges
      · rcases (mem_edges_iff_walkDir c).mp hmem with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
      · rcases (hor' u v).mpr ((hG'_adj u v).mpr ⟨huv, hmem⟩) with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)
  · have hout_u : (Finset.univ.filter fun v => walkDir c z v ∨ dir' z v) =
        (Finset.univ.filter (walkDir c z ·)) ∪ (Finset.univ.filter (dir' z ·)) := by
      ext v; simp
    have hin_u : (Finset.univ.filter fun u => walkDir c u z ∨ dir' u z) =
        (Finset.univ.filter (walkDir c · z)) ∪ (Finset.univ.filter (dir' · z)) := by
      ext u; simp
    have hdisj_out : Disjoint (Finset.univ.filter (walkDir c z ·))
        (Finset.univ.filter (dir' z ·)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hnot := ((hG'_adj z v).mp ((hor' z v).mp (Or.inl (Finset.mem_filter.mp hv2).2))).2
      exact hnot (walkDir_mem_edges c (Finset.mem_filter.mp hv1).2)
    have hdisj_in : Disjoint (Finset.univ.filter (walkDir c · z))
        (Finset.univ.filter (dir' · z)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hnot := ((hG'_adj u z).mp ((hor' u z).mp (Or.inl (Finset.mem_filter.mp hu2).2))).2
      exact hnot (walkDir_mem_edges c (Finset.mem_filter.mp hu1).2)
    rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
    change (Finset.univ.filter fun v => walkDir c z v ∨ dir' z v).card =
      (Finset.univ.filter fun u => walkDir c u z ∨ dir' u z).card
    rw [hout_u, hin_u, Finset.card_union_of_disjoint hdisj_out,
      Finset.card_union_of_disjoint hdisj_in,
      ← ncard_setOf_eq_card_filter, ← ncard_setOf_eq_card_filter,
      ← ncard_setOf_eq_card_filter, ← ncard_setOf_eq_card_filter]
    dsimp only [c]
    rw [walkDir_cycle_out_card hbw r hr_path z, walkDir_cycle_in_card hbw r hr_path z, hbal' z]

/-- Every finite even-degree simple graph admits a balanced orientation (`outDeg v = inDeg v`). -/
lemma exists_balanced_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (heven : ∀ v, Even (H.degree v)) :
    ∃ dir : V → V → Prop,
      (∀ u v, dir u v → ¬ dir v u) ∧
      (∀ u v, (dir u v ∨ dir v u) ↔ H.Adj u v) ∧
      (∀ v, ({u : V | dir v u}).ncard = ({u : V | dir u v}).ncard) := by
  classical
  suffices h : ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ n → (∀ v, Even (G.degree v)) →
      ∃ dir : V → V → Prop,
        (∀ u v, dir u v → ¬ dir v u) ∧
        (∀ u v, (dir u v ∨ dir v u) ↔ G.Adj u v) ∧
        (∀ v, ({u : V | dir v u}).ncard = ({u : V | dir u v}).ncard) by
    exact h H.edgeFinset.card H le_rfl heven
  intro n
  induction n with
  | zero =>
    intro G _ hcard _
    refine ⟨fun _ _ => False, fun _ _ h => h.elim, fun u v => ?_, fun _ => rfl⟩
    simp only [or_self, false_iff]
    intro huv
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
    omega
  | succ n ih =>
    intro G _ hcard hGeven
    by_cases hedge : ∃ u v, G.Adj u v
    · obtain ⟨b, w, hbw, r, hr_path, hnot_mem⟩ := exists_cycle_of_even_degree G hGeven hedge
      let c : G.Walk b b := Walk.cons hbw r
      let G' : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ c.edges
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨G.adj_symm h1, by simpa [Sym2.eq_swap] using h2⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => G.irrefl h1⟩ }
      have hG'_card : G'.edgeFinset.card ≤ n := by
        have hss : G'.edgeFinset ⊂ G.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => ?_⟩
          · induction e using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
              exact he.1
          · have hmem : s(b, w) ∈ G'.edgeFinset := heq ▸ G.mem_edgeFinset.mpr hbw
            have hnot : s(b, w) ∉ c.edges := (G'.mem_edgeFinset.mp hmem).2
            exact hnot (by simp [c])
        have hlt := Finset.card_lt_card hss
        omega
      have hG'_even : ∀ z : V, Even (G'.degree z) :=
        even_degree_remove_cycle G G' hGeven hbw r hr_path hnot_mem (fun _ _ => Iff.rfl)
      obtain ⟨dir', hanti', hor', hbal'⟩ := ih G' hG'_card hG'_even
      exact ⟨_, balanced_orientation_union_cycle G G' hbw r hr_path hnot_mem
        (fun _ _ => Iff.rfl) hanti' hor' hbal'⟩
    · refine ⟨fun _ _ => False, fun _ _ h => h.elim, fun u v => ?_, fun _ => rfl⟩
      simp only [or_self, false_iff]
      intro huv
      exact hedge ⟨u, v, huv⟩

/-- In a `2 * d`-regular graph, a balanced orientation has `outDeg v = d` and `inDeg v = d`. -/
lemma exists_d_regular_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (hreg : ∀ v, H.degree v = 2 * d) :
    ∃ dir : V → V → Prop,
      (∀ u v, dir u v → ¬ dir v u) ∧
      (∀ u v, (dir u v ∨ dir v u) ↔ H.Adj u v) ∧
      (∀ v, ({u : V | dir v u}).ncard = d) ∧
      (∀ v, ({u : V | dir u v}).ncard = d) := by
  classical
  have heven : ∀ v, Even (H.degree v) := fun v => ⟨d, by rw [hreg v]; omega⟩
  obtain ⟨dir, hanti, hor, hbal⟩ := exists_balanced_orientation H heven
  have hsum : ∀ v, ({u : V | dir v u}).ncard + ({u : V | dir u v}).ncard = 2 * d := by
    intro v
    rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
    have hpart : H.neighborFinset v =
        (Finset.univ.filter (dir v ·)) ∪ (Finset.univ.filter (dir · v)) := by
      ext u
      simp [SimpleGraph.mem_neighborFinset, hor]
    have hdisj : Disjoint (Finset.univ.filter (dir v ·)) (Finset.univ.filter (dir · v)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hanti v u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart,
      SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  refine ⟨dir, hanti, hor, fun v => ?_, fun v => ?_⟩
  · have := hsum v; have := hbal v; omega
  · have := hsum v; have := hbal v; omega

end EulerianOrientation

/-! ### Section 3: Finite-Space Uniform Probability, Lovász Local Lemma, and Chernoff Bound -/

section FiniteProbLLL

/-- Uniform probability on the finite product space `ι → α` defined via `Set.ncard`
(avoiding any `DecidablePred` diamond). -/
noncomputable def uprob {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : (ι → α) → Prop) : ℝ :=
  (({ω : ι → α | A ω}).ncard : ℝ) / (Fintype.card (ι → α) : ℝ)

lemma card_fun_pos {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    (0 : ℝ) < (Fintype.card (ι → α) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := ι → α)

lemma uprob_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : (ι → α) → Prop) : 0 ≤ uprob A := by
  unfold uprob
  positivity

lemma uprob_congr {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {A B : (ι → α) → Prop} (h : ∀ ω, A ω ↔ B ω) : uprob A = uprob B := by
  unfold uprob
  have hset : {ω : ι → α | A ω} = {ω : ι → α | B ω} := Set.ext h
  rw [hset]

lemma uprob_mono {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {A B : (ι → α) → Prop} (h : ∀ ω, A ω → B ω) : uprob A ≤ uprob B := by
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard h (Set.toFinite _)

lemma uprob_true {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    uprob (fun _ : ι → α => True) = 1 := by
  unfold uprob
  have hset : {ω : ι → α | True} = Set.univ := rfl
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card,
    div_self (ne_of_gt (card_fun_pos (ι := ι) (α := α)))]

lemma uprob_pos_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (A : (ι → α) → Prop) : 0 < uprob A ↔ ∃ ω : ι → α, A ω := by
  unfold uprob
  rw [div_pos_iff_of_pos_right (card_fun_pos (ι := ι) (α := α))]
  norm_cast
  rw [Set.ncard_pos (Set.toFinite _)]
  rfl

lemma uprob_compl_and {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A B : (ι → α) → Prop) :
    uprob (fun ω => ¬ A ω ∧ B ω) + uprob (fun ω => A ω ∧ B ω) = uprob B := by
  unfold uprob
  rw [← add_div]
  congr 1
  norm_cast
  rw [← Set.ncard_union_eq]
  · congr 1
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · rw [Set.disjoint_left]
    intro ω h1 h2
    exact h1.1 h2.1

lemma uprob_union_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A B : (ι → α) → Prop) :
    uprob (fun ω => A ω ∨ B ω) ≤ uprob A + uprob B := by
  unfold uprob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  have hset : {ω : ι → α | A ω ∨ B ω} = {ω : ι → α | A ω} ∪ {ω : ι → α | B ω} := rfl
  rw [hset]
  exact Set.ncard_union_le _ _

/-- An event `A` depends only on coordinates in `S : Finset ι`. -/
def DependsOn {ι α : Type*} (S : Finset ι) (A : (ι → α) → Prop) : Prop :=
  ∀ ω₁ ω₂ : ι → α, (∀ i ∈ S, ω₁ i = ω₂ i) → (A ω₁ ↔ A ω₂)

/-- Product-space independence for events depending on disjoint coordinate sets. -/
lemma uprob_indep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {S T : Finset ι} {A B : (ι → α) → Prop}
    (hA : DependsOn S A) (hB : DependsOn T B) (hdisj : Disjoint S T) :
    uprob (fun ω => A ω ∧ B ω) = uprob A * uprob B := by
  let e : (ι → α) ≃ ({i // i ∈ S} → α) × ({i // i ∉ S} → α) :=
    { toFun := fun ω => (fun x => ω x.1, fun y => ω y.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun ω => by
        funext i
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f, g⟩ =>
        Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  let a₀ : α := Classical.arbitrary α
  let A' : ({i // i ∈ S} → α) → Prop := fun f => A (e.symm (f, fun _ => a₀))
  let B' : ({i // i ∉ S} → α) → Prop := fun g => B (e.symm (fun _ => a₀, g))
  have hA_eq : ∀ f g, A (e.symm (f, g)) ↔ A' f := fun f g =>
    hA _ _ (fun i hi => by simp [e, hi])
  have hB_eq : ∀ f g, B (e.symm (f, g)) ↔ B' g := fun f g =>
    hB _ _ (fun i hi => by
      have hnot : i ∉ S := Finset.disjoint_right.mp hdisj hi
      simp [e, hnot])
  have hAB_img : e '' {ω | A ω ∧ B ω} = {f | A' f} ×ˢ {g | B' g} := by
    ext ⟨f, g⟩
    constructor
    · rintro ⟨ω, ⟨h1, h2⟩, hEq⟩
      have hω : ω = e.symm (f, g) := e.injective (by simpa using hEq)
      subst hω
      exact ⟨(hA_eq f g).mp h1, (hB_eq f g).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨e.symm (f, g), ⟨(hA_eq f g).mpr h1, (hB_eq f g).mpr h2⟩, e.apply_symm_apply _⟩
  have hA_img : e '' {ω | A ω} = {f | A' f} ×ˢ (Set.univ : Set ({i // i ∉ S} → α)) := by
    ext ⟨f, g⟩
    constructor
    · rintro ⟨ω, h1, hEq⟩
      have hω : ω = e.symm (f, g) := e.injective (by simpa using hEq)
      subst hω
      exact ⟨(hA_eq f g).mp h1, trivial⟩
    · rintro ⟨h1, _⟩
      exact ⟨e.symm (f, g), (hA_eq f g).mpr h1, e.apply_symm_apply _⟩
  have hB_img : e '' {ω | B ω} = (Set.univ : Set ({i // i ∈ S} → α)) ×ˢ {g | B' g} := by
    ext ⟨f, g⟩
    constructor
    · rintro ⟨ω, h2, hEq⟩
      have hω : ω = e.symm (f, g) := e.injective (by simpa using hEq)
      subst hω
      exact ⟨trivial, (hB_eq f g).mp h2⟩
    · rintro ⟨_, h2⟩
      exact ⟨e.symm (f, g), (hB_eq f g).mpr h2, e.apply_symm_apply _⟩
  have hcard_AB : ({ω | A ω ∧ B ω}).ncard = ({f | A' f}).ncard * ({g | B' g}).ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective, hAB_img, Set.ncard_prod]
  have hcard_A : ({ω | A ω}).ncard =
      ({f | A' f}).ncard * Fintype.card ({i // i ∉ S} → α) := by
    rw [← Set.ncard_image_of_injective _ e.injective, hA_img, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hcard_B : ({ω | B ω}).ncard =
      Fintype.card ({i // i ∈ S} → α) * ({g | B' g}).ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective, hB_img, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hcard_tot : Fintype.card (ι → α) =
      Fintype.card ({i // i ∈ S} → α) * Fintype.card ({i // i ∉ S} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have h1pos : (0 : ℝ) < (Fintype.card ({i // i ∈ S} → α) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := {i // i ∈ S} → α)
  have h2pos : (0 : ℝ) < (Fintype.card ({i // i ∉ S} → α) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := {i // i ∉ S} → α)
  unfold uprob
  rw [hcard_AB, hcard_A, hcard_B, hcard_tot]
  push_cast
  rw [mul_div_mul_right _ _ (ne_of_gt h2pos), mul_div_mul_left _ _ (ne_of_gt h1pos),
    div_mul_div_comm]

/-- Single-coordinate marginal probability on `ι → α`. -/
lemma uprob_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i₀ : ι) (P : α → Prop) :
    uprob (fun ω : ι → α => P (ω i₀)) =
      (({a : α | P a}).ncard : ℝ) / (Fintype.card α : ℝ) := by
  let e : (ι → α) ≃ α × ({i // i ≠ i₀} → α) :=
    { toFun := fun ω => (ω i₀, fun x => ω x.1)
      invFun := fun p i => if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun ω => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun ⟨a, g⟩ =>
        Prod.ext (by simp) (funext fun x => by simp [x.2]) }
  have himg : e '' {ω : ι → α | P (ω i₀)} =
      {a : α | P a} ×ˢ (Set.univ : Set ({i // i ≠ i₀} → α)) := by
    ext ⟨a, g⟩
    constructor
    · rintro ⟨ω, hP, hEq⟩
      have hω : ω = e.symm (a, g) := e.injective (by simpa using hEq)
      subst hω
      exact ⟨by simpa [e] using hP, trivial⟩
    · rintro ⟨hP, _⟩
      exact ⟨e.symm (a, g), by simpa [e] using hP, e.apply_symm_apply _⟩
  have hcard : ({ω : ι → α | P (ω i₀)}).ncard =
      ({a : α | P a}).ncard * Fintype.card ({i // i ≠ i₀} → α) := by
    rw [← Set.ncard_image_of_injective _ e.injective, himg, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have htot : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({i // i ≠ i₀} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hg_pos : (0 : ℝ) < (Fintype.card ({i // i ≠ i₀} → α) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := {i // i ≠ i₀} → α)
  unfold uprob
  rw [hcard, htot]
  push_cast
  rw [mul_div_mul_right _ _ (ne_of_gt hg_pos)]

/-- Avoiding a finite family `T` of events depends only on the union of their coordinate supports. -/
lemma dependsOn_good_finset {ι α J : Type*} [DecidableEq ι]
    (A : J → (ι → α) → Prop) (supp : J → Finset ι)
    (hdep : ∀ j, DependsOn (supp j) (A j)) (T : Finset J) :
    DependsOn (T.biUnion supp) (fun ω => ∀ k ∈ T, ¬ A k ω) := by
  intro ω₁ ω₂ hEq
  constructor <;> intro h k hk
  · exact fun hAk => h k hk ((hdep k ω₁ ω₂ (fun i hi =>
      hEq i (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩))).mpr hAk)
  · exact fun hAk => h k hk ((hdep k ω₁ ω₂ (fun i hi =>
      hEq i (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩))).mp hAk)

/-- Probability decomposition for adding one avoided event `k` to a finite set `S`. -/
lemma uprob_good_insert {ι α J : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq J]
    (A : J → (ι → α) → Prop) (S : Finset J) (k : J) :
    uprob (fun ω => ∀ m ∈ insert k S, ¬ A m ω) +
      uprob (fun ω => A k ω ∧ ∀ m ∈ S, ¬ A m ω) =
    uprob (fun ω => ∀ m ∈ S, ¬ A m ω) := by
  rw [← uprob_compl_and (A k) (fun ω => ∀ m ∈ S, ¬ A m ω)]
  congr 1
  apply uprob_congr
  intro ω
  simp only [Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h k (Or.inl rfl), fun m hm => h m (Or.inr hm)⟩
  · rintro ⟨h1, h2⟩ m (rfl | hm)
    · exact h1
    · exact h2 m hm

/-- Restricting a finite product of factors `1 - x k ∈ [0, 1]` to a subset increases the product. -/
lemma prod_one_sub_le_of_subset {J : Type*} [DecidableEq J] {S₁ S : Finset J}
    (hsub : S₁ ⊆ S) {x : J → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k < 1) :
    ∏ k ∈ S, (1 - x k) ≤ ∏ k ∈ S₁, (1 - x k) := by
  have hsplit : S = S₁ ∪ (S \ S₁) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hle1 : ∏ k ∈ S \ S₁, (1 - x k) ≤ 1 := by
    induction (S \ S₁) using Finset.induction_on with
    | empty => simp
    | @insert k U hkU ihU =>
      rw [Finset.prod_insert hkU]
      have h2 : 1 - x k ≤ 1 := by linarith [hx0 k]
      have h3 : 0 ≤ ∏ m ∈ U, (1 - x m) := Finset.prod_nonneg (fun m _ => by linarith [hx1 m])
      calc
        (1 - x k) * ∏ m ∈ U, (1 - x m) ≤ 1 * 1 := mul_le_mul h2 ihU h3 zero_le_one
        _ = 1 := mul_one 1
  have hnn : 0 ≤ ∏ k ∈ S₁, (1 - x k) := Finset.prod_nonneg (fun k _ => by linarith [hx1 k])
  calc
    (∏ k ∈ S₁, (1 - x k)) * (∏ k ∈ S \ S₁, (1 - x k))
        ≤ (∏ k ∈ S₁, (1 - x k)) * 1 := mul_le_mul_of_nonneg_left hle1 hnn
    _ = ∏ k ∈ S₁, (1 - x k) := mul_one _

/-- Inductive lower bound on `uprob (Good (S₂ ∪ S₁))` from conditional upper bounds on each step
adding `k ∈ S₁`. -/
lemma uprob_good_union_ge_prod {ι α J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq J]
    (A : J → (ι → α) → Prop) (x : J → ℝ) (hx1 : ∀ k, x k < 1)
    (S₂ S₁ : Finset J)
    (hcond : ∀ U : Finset J, U ⊆ S₁ → ∀ k ∈ S₁, k ∉ U →
      uprob (fun ω => A k ω ∧ ∀ m ∈ S₂ ∪ U, ¬ A m ω) ≤
        x k * uprob (fun ω => ∀ m ∈ S₂ ∪ U, ¬ A m ω)) :
    (∏ k ∈ S₁, (1 - x k)) * uprob (fun ω => ∀ m ∈ S₂, ¬ A m ω) ≤
      uprob (fun ω => ∀ m ∈ S₂ ∪ S₁, ¬ A m ω) := by
  suffices hsub : ∀ U : Finset J, U ⊆ S₁ →
      (∏ k ∈ U, (1 - x k)) * uprob (fun ω => ∀ m ∈ S₂, ¬ A m ω) ≤
        uprob (fun ω => ∀ m ∈ S₂ ∪ U, ¬ A m ω) by
    exact hsub S₁ (Finset.Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert k U hkU ihU =>
    intro hUsub
    have hkS₁ : k ∈ S₁ := hUsub (Finset.mem_insert_self k U)
    have hUsub' : U ⊆ S₁ := Finset.Subset.trans (Finset.subset_insert k U) hUsub
    have hck := hcond U hUsub' k hkS₁ hkU
    have hstep : uprob (fun ω => ∀ m ∈ S₂ ∪ insert k U, ¬ A m ω) +
        uprob (fun ω => A k ω ∧ ∀ m ∈ S₂ ∪ U, ¬ A m ω) =
        uprob (fun ω => ∀ m ∈ S₂ ∪ U, ¬ A m ω) := by
      rw [Finset.union_insert]
      exact uprob_good_insert A (S₂ ∪ U) k
    have h1mk : 0 ≤ 1 - x k := by linarith [hx1 k]
    have hge1 : (1 - x k) * uprob (fun ω => ∀ m ∈ S₂ ∪ U, ¬ A m ω) ≤
        uprob (fun ω => ∀ m ∈ S₂ ∪ insert k U, ¬ A m ω) := by
      linarith
    rw [Finset.prod_insert hkU, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ihU hUsub') h1mk).trans hge1

/-- Positivity preservation for avoiding `S`: if avoiding `S.erase k` has positive probability
and the conditional probability of `A k` given `Good (S.erase k)` is at most `xk < 1`, then
avoiding `S` still has positive probability. -/
lemma uprob_good_pos_of_erase {ι α J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq J]
    (A : J → (ι → α) → Prop) {S : Finset J} {k : J} (hk : k ∈ S) {xk : ℝ} (hxk : xk < 1)
    (hTpos : 0 < uprob (fun ω => ∀ m ∈ S.erase k, ¬ A m ω))
    (hcond : uprob (fun ω => A k ω ∧ ∀ m ∈ S.erase k, ¬ A m ω) ≤
      xk * uprob (fun ω => ∀ m ∈ S.erase k, ¬ A m ω)) :
    0 < uprob (fun ω => ∀ m ∈ S, ¬ A m ω) := by
  have hsplit : uprob (fun ω => ∀ m ∈ S, ¬ A m ω) +
      uprob (fun ω => A k ω ∧ ∀ m ∈ S.erase k, ¬ A m ω) =
      uprob (fun ω => ∀ m ∈ S.erase k, ¬ A m ω) := by
    have h := uprob_good_insert A (S.erase k) k
    rwa [Finset.insert_erase hk] at h
  have hge : (1 - xk) * uprob (fun ω => ∀ m ∈ S.erase k, ¬ A m ω) ≤
      uprob (fun ω => ∀ m ∈ S, ¬ A m ω) := by linarith
  exact lt_of_lt_of_le (mul_pos (by linarith) hTpos) hge

/-- Finite-space **Asymmetric Lovász Local Lemma** (zero measure theory). -/
lemma asymmetric_lll {ι α J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype J] [DecidableEq J]
    (A : J → (ι → α) → Prop) (supp : J → Finset ι)
    (hdep : ∀ j, DependsOn (supp j) (A j))
    (x : J → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hlll : ∀ j, uprob (A j) ≤
      x j * ∏ k ∈ Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k)),
        (1 - x k)) :
    ∃ ω : ι → α, ∀ j : J, ¬ A j ω := by
  let dep : J → Finset J := fun j =>
    Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k))
  let Good : Finset J → (ι → α) → Prop := fun S ω => ∀ k ∈ S, ¬ A k ω
  have hmain : ∀ n : ℕ, ∀ S : Finset J, S.card = n →
      0 < uprob (Good S) ∧
      ∀ j, j ∉ S → uprob (fun ω => A j ω ∧ Good S ω) ≤ x j * uprob (Good S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      have hpos : 0 < uprob (Good S) := by
        by_cases hSe : S = ∅
        · subst hSe
          have h1 : uprob (Good ∅) = 1 := by
            rw [uprob_congr (B := fun _ => True) (fun _ => by simp [Good]), uprob_true]
          linarith
        · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          have hTlt : (S.erase k).card < n := by
            rw [Finset.card_erase_of_mem hk, hScard]
            have : 0 < S.card := Finset.card_pos.mpr ⟨k, hk⟩
            omega
          obtain ⟨hTpos, hTbd⟩ := ih (S.erase k).card hTlt (S.erase k) rfl
          exact uprob_good_pos_of_erase A hk (hx1 k) hTpos (hTbd k (Finset.notMem_erase k S))
      refine ⟨hpos, fun j hj => ?_⟩
      let S₁ := S ∩ dep j
      let S₂ := S \ dep j
      have hS_eq : S = S₂ ∪ S₁ := by
        ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hS₁₂_disj : Disjoint S₂ S₁ := by
        rw [Finset.disjoint_left]
        intro k hk2 hk1
        exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2
      have hdisj_supp : Disjoint (supp j) (S₂.biUnion supp) := by
        rw [Finset.disjoint_biUnion_right]
        intro k hk
        have hkj : k ≠ j := fun h => hj (h ▸ (Finset.mem_sdiff.mp hk).1)
        by_contra hnd
        exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj, hnd⟩)
      have hnum : uprob (fun ω => A j ω ∧ Good S ω) ≤ uprob (A j) * uprob (Good S₂) :=
        (uprob_mono fun ω ⟨h1, h2⟩ => ⟨h1, fun k hk => h2 k (Finset.mem_sdiff.mp hk).1⟩).trans
          (uprob_indep (hdep j) (dependsOn_good_finset A supp hdep S₂) hdisj_supp).le
      have hden : (∏ k ∈ S₁, (1 - x k)) * uprob (Good S₂) ≤ uprob (Good S) := by
        rw [hS_eq]
        refine uprob_good_union_ge_prod A x hx1 S₂ S₁ (fun U hUsub' k hkS₁ hkU => ?_)
        have hk_not_S₂U : k ∉ S₂ ∪ U := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Finset.disjoint_left.mp hS₁₂_disj h1 hkS₁
          · exact hkU h2
        have hcard_lt : (S₂ ∪ U).card < n := by
          have hss : S₂ ∪ U ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨by rw [hS_eq]; exact Finset.union_subset_union_right hUsub', fun heq =>
              hk_not_S₂U (heq ▸ (Finset.mem_inter.mp hkS₁).1)⟩
          have := Finset.card_lt_card hss
          omega
        exact (ih (S₂ ∪ U).card hcard_lt (S₂ ∪ U) rfl).2 k hk_not_S₂U
      have hprod_le : ∏ k ∈ dep j, (1 - x k) ≤ ∏ k ∈ S₁, (1 - x k) :=
        prod_one_sub_le_of_subset Finset.inter_subset_right hx0 hx1
      have hS₂_nn : 0 ≤ uprob (Good S₂) := uprob_nonneg _
      have hxj_nn : 0 ≤ x j := hx0 j
      calc
        uprob (fun ω => A j ω ∧ Good S ω)
            ≤ uprob (A j) * uprob (Good S₂) := hnum
        _ ≤ (x j * ∏ k ∈ dep j, (1 - x k)) * uprob (Good S₂) :=
            mul_le_mul_of_nonneg_right (hlll j) hS₂_nn
        _ ≤ (x j * ∏ k ∈ S₁, (1 - x k)) * uprob (Good S₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hxj_nn) hS₂_nn
        _ = x j * ((∏ k ∈ S₁, (1 - x k)) * uprob (Good S₂)) := by ring
        _ ≤ x j * uprob (Good S) := mul_le_mul_of_nonneg_left hden hxj_nn
  obtain ⟨hpos_univ, _⟩ := hmain Finset.univ.card Finset.univ rfl
  obtain ⟨ω, hω⟩ := (uprob_pos_iff (Good Finset.univ)).mp hpos_univ
  exact ⟨ω, fun j => hω j (Finset.mem_univ j)⟩

/-- Elementary bound `Real.exp 1 ≤ 4` from `Real.add_one_le_exp (-1/2)`. -/
lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsq]
  nlinarith

/-- Finite-space **Symmetric Lovász Local Lemma** (`4 * p_bad * (D + 1) ≤ 1`). -/
lemma symmetric_lll {ι α J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype J] [DecidableEq J]
    (A : J → (ι → α) → Prop) (supp : J → Finset ι)
    (hdep : ∀ j, DependsOn (supp j) (A j))
    (D : ℕ) (p_bad : ℝ)
    (hD : ∀ j, ({k : J | k ≠ j ∧ ¬ Disjoint (supp j) (supp k)}).ncard ≤ D)
    (hp : ∀ j, uprob (A j) ≤ p_bad)
    (hcond : 4 * p_bad * ((D : ℝ) + 1) ≤ 1) :
    ∃ ω : ι → α, ∀ j : J, ¬ A j ω := by
  have hD' : ∀ j, (Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k))).card ≤ D :=
    fun j => by rw [← ncard_setOf_eq_card_filter]; exact hD j
  by_cases hD0 : D = 0
  · subst hD0
    apply asymmetric_lll A supp hdep (fun _ => (1 / 2 : ℝ))
      (fun _ => by norm_num) (fun _ => by norm_num)
    intro j
    have hempty : Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hD' j))
    rw [hempty, Finset.prod_empty, mul_one]
    have h1 : p_bad ≤ 1 / 4 := by simp at hcond; linarith
    exact (hp j).trans (by linarith)
  · have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
    let x₀ : ℝ := 1 / ((D : ℝ) + 1)
    have hx0 : 0 ≤ x₀ := by positivity
    have hx1 : x₀ < 1 := by
      dsimp [x₀]
      rw [div_lt_one (by linarith)]
      linarith
    have hpow : (1 / 4 : ℝ) ≤ (1 - x₀) ^ D := by
      have h1mx : 1 - x₀ = (D : ℝ) / ((D : ℝ) + 1) := by
        dsimp [x₀]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (D : ℝ) + 1)]
        ring
      have hinv : (1 - x₀)⁻¹ = 1 + 1 / (D : ℝ) := by
        rw [h1mx, inv_div]
        field_simp [ne_of_gt hDpos]
      have hstep : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (D : ℝ))]
      have hpow_le : (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 := by
        calc
          (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
            pow_le_pow_left₀ (by positivity) hstep D
          _ = Real.exp ((D : ℝ) * (1 / (D : ℝ))) := (Real.exp_nat_mul _ D).symm
          _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hDpos]
      have hpow_le4 : ((1 - x₀)⁻¹) ^ D ≤ 4 := by
        rw [hinv]
        exact hpow_le.trans exp_one_le_four
      have hpos_pow : 0 < (1 - x₀) ^ D := pow_pos (by linarith) D
      have hmul : 1 ≤ 4 * (1 - x₀) ^ D := by
        have h1 := mul_le_mul_of_nonneg_right hpow_le4 hpos_pow.le
        rw [inv_pow, inv_mul_cancel₀ (ne_of_gt hpos_pow)] at h1
        exact h1
      linarith
    apply asymmetric_lll A supp hdep (fun _ => x₀) (fun _ => hx0) (fun _ => hx1)
    intro j
    let N := Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k))
    have hprod : (1 - x₀) ^ D ≤ ∏ _k ∈ N, (1 - x₀) := by
      rw [Finset.prod_const]
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (hD' j)
    have hp_le : p_bad ≤ x₀ * (1 / 4) := by
      dsimp [x₀]
      have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    calc
      uprob (A j) ≤ p_bad := hp j
      _ ≤ x₀ * (1 / 4) := hp_le
      _ ≤ x₀ * (1 - x₀) ^ D := mul_le_mul_of_nonneg_left hpow hx0
      _ ≤ x₀ * ∏ _k ∈ N, (1 - x₀) := mul_le_mul_of_nonneg_left hprod hx0

/-- Elementary quadratic upper bound `exp s ≤ 1 + s + 2 s^2` for `s ≤ 1/2`. -/
lemma exp_le_quad {s : ℝ} (hs1 : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + s + 2 * s ^ 2 := by
  have hneg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  rw [Real.exp_neg] at hneg
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have h1ms_pos : 0 < 1 - s := by linarith
  have hmul : (1 - s) * Real.exp s ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hneg hexp_pos.le
    rwa [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at this
  have hpoly : 1 ≤ (1 - s) * (1 + s + 2 * s ^ 2) := by
    nlinarith [sq_nonneg s]
  nlinarith

/-- Exponential Markov inequality on the finite uniform product space `ι → α`. -/
lemma uprob_exp_markov {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (X : (ι → α) → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (t : ℝ) :
    uprob (fun ω => t ≤ X ω) * Real.exp (s * t) ≤
      (∑ ω : ι → α, Real.exp (s * X ω)) / (Fintype.card (ι → α) : ℝ) := by
  classical
  let A : (ι → α) → Prop := fun ω => t ≤ X ω
  have htot_pos : (0 : ℝ) < (Fintype.card (ι → α) : ℝ) := card_fun_pos (ι := ι) (α := α)
  have hcard_eq : (({ω : ι → α | A ω}).ncard : ℝ) = ((Finset.univ.filter A).card : ℝ) := by
    norm_cast
    exact ncard_setOf_eq_card_filter A
  unfold uprob
  change (({ω : ι → α | A ω}).ncard : ℝ) / (Fintype.card (ι → α) : ℝ) * Real.exp (s * t) ≤ _
  rw [hcard_eq, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ htot_pos.le
  calc
    ((Finset.univ.filter A).card : ℝ) * Real.exp (s * t)
        = ∑ _ω ∈ Finset.univ.filter A, Real.exp (s * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter A, Real.exp (s * X ω) := by
          apply Finset.sum_le_sum
          intro ω hω
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hs0
    _ ≤ ∑ ω : ι → α, Real.exp (s * X ω) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => (Real.exp_pos _).le)

/-- Exact moment generating function of the binomial count `ω ↦ (S.filter (ω · = r)).card` on the
uniform product space `ι → α`. -/
lemma binom_mgf_eq {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    (S : Finset ι) (r : α) (s : ℝ) :
    (∑ ω : ι → α, Real.exp (s * ((S.filter fun i => ω i = r).card : ℝ))) /
      (Fintype.card (ι → α) : ℝ) =
    (1 + (Real.exp s - 1) / (Fintype.card α : ℝ)) ^ S.card := by
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  let g : ι → α → ℝ := fun i a => if i ∈ S then (if a = r then Real.exp s else 1) else 1
  have hexp_prod : ∀ ω : ι → α,
      Real.exp (s * ((S.filter fun i => ω i = r).card : ℝ)) = ∏ i : ι, g i (ω i) := by
    intro ω
    have hX : ((S.filter fun i => ω i = r).card : ℝ) =
        ∑ i ∈ S, (if ω i = r then (1 : ℝ) else 0) := by
      simp [Finset.sum_boole]
    rw [hX, Finset.mul_sum, Real.exp_sum]
    have hprod_S : ∏ i : ι, g i (ω i) = ∏ i ∈ S, (if ω i = r then Real.exp s else 1) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [g, hi]
      · intro i _ hi
        simp [g, hi]
    rw [hprod_S]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : ω i = r <;> simp [h]
  have hsum : ∑ ω : ι → α, Real.exp (s * ((S.filter fun i => ω i = r).card : ℝ)) =
      ∏ i : ι, ∑ a : α, g i a := by
    simp_rw [hexp_prod]
    have := (Finset.prod_univ_sum (t := fun _ : ι => (Finset.univ : Finset α)) g).symm
    simpa [Fintype.piFinset_univ] using this
  rw [hsum, Fintype.card_fun, Nat.cast_pow]
  have hdenom : ((Fintype.card α : ℝ) ^ Fintype.card ι) = ∏ _i : ι, (Fintype.card α : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hdenom, ← Finset.prod_div_distrib, ← Finset.prod_subset (Finset.subset_univ S)]
  · rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hsum_i : ∑ a : α, g i a = (Fintype.card α : ℝ) + (Real.exp s - 1) := by
      have hsplit : ∑ a : α, (if a = r then Real.exp s else (1 : ℝ)) =
          Real.exp s + ∑ a ∈ Finset.univ.erase r, (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        simp [(Finset.mem_erase.mp ha).1]
      have herase : (∑ _a ∈ Finset.univ.erase r, (1 : ℝ)) = (Fintype.card α : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_univ]
        have h1 : 1 ≤ Fintype.card α := Fintype.card_pos (α := α)
        rw [Nat.cast_sub h1, Nat.cast_one]
      simp only [g, hi, ↓reduceIte, hsplit, herase]
      ring
    rw [hsum_i, add_div, div_self (ne_of_gt hα_pos)]
  · intro i _ hi
    have hsum_i : ∑ a : α, g i a = (Fintype.card α : ℝ) := by
      simp [g, hi]
    rw [hsum_i, div_self (ne_of_gt hα_pos)]

/-- Quadratic exponential upper bound for the binomial MGF `(1 + (exp s - 1) / q) ^ n` when
`0 ≤ s ≤ 1 / 2`. -/
lemma binom_mgf_le_exp_quad {n : ℕ} {q s : ℝ} (hq : 0 < q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (1 + (Real.exp s - 1) / q) ^ n ≤ Real.exp (((n : ℝ) / q) * (s + 2 * s ^ 2)) := by
  have hexp_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hbase_nn : 0 ≤ 1 + (Real.exp s - 1) / q := by
    have : 0 ≤ Real.exp s - 1 := by linarith
    positivity
  have hbase_le : 1 + (Real.exp s - 1) / q ≤ Real.exp ((Real.exp s - 1) / q) := by
    linarith [Real.add_one_le_exp ((Real.exp s - 1) / q)]
  calc
    (1 + (Real.exp s - 1) / q) ^ n
        ≤ (Real.exp ((Real.exp s - 1) / q)) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
    _ = Real.exp ((n : ℝ) * ((Real.exp s - 1) / q)) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (((n : ℝ) / q) * (Real.exp s - 1)) := by congr 1; ring
    _ ≤ Real.exp (((n : ℝ) / q) * (s + 2 * s ^ 2)) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n : ℝ) / q)
          linarith [exp_le_quad hs1]

/-- Elementary Chernoff upper tail for `Bin(|S|, 1 / |α|)` on `ι → α` (zero measure theory). -/
lemma chernoff_upper_tail {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    (S : Finset ι) (r : α) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := (S.card : ℝ) / (Fintype.card α : ℝ)
    uprob (fun ω : ι → α => (1 + δ) * μ ≤ ((S.filter fun i => ω i = r).card : ℝ)) ≤
      Real.exp (-μ * δ ^ 2 / 8) := by
  intro μ
  let s : ℝ := δ / 4
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 / 2 := by dsimp [s]; linarith
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hmarkov := uprob_exp_markov
    (fun ω : ι → α => ((S.filter fun i => ω i = r).card : ℝ)) hs0 ((1 + δ) * μ)
  have hmgf := binom_mgf_eq S r s
  have hmgf_le : (1 + (Real.exp s - 1) / (Fintype.card α : ℝ)) ^ S.card ≤
      Real.exp (μ * (s + 2 * s ^ 2)) :=
    binom_mgf_le_exp_quad hα_pos hs0 hs1
  have hcomb : uprob (fun ω : ι → α => (1 + δ) * μ ≤ ((S.filter fun i => ω i = r).card : ℝ)) *
      Real.exp (s * ((1 + δ) * μ)) ≤ Real.exp (μ * (s + 2 * s ^ 2)) :=
    hmarkov.trans (hmgf.symm ▸ hmgf_le)
  have hpos_e : 0 < Real.exp (s * ((1 + δ) * μ)) := Real.exp_pos _
  rw [← le_div_iff₀ hpos_e, ← Real.exp_sub] at hcomb
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  dsimp [s]
  ring_nf
  linarith

end FiniteProbLLL

/-! ### Section 4: Bipartite Regularization and Hall's Marriage Splitting -/

section BipartiteHallSplitting

/-- Transposed `Sum`-doubling of a finite bipartite relation `R`, linking each vertex of
out- or in-degree `< m` to its twin in the transposed copy. -/
def bipartiteDoubleRel {U : Type*} [Fintype U] (R : U → U → Prop) (m : ℕ) :
    (U ⊕ U) → (U ⊕ U) → Prop :=
  fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => R u v
    | Sum.inr u, Sum.inr v => R v u
    | Sum.inl u, Sum.inr v => u = v ∧ ({w : U | R u w}).ncard < m
    | Sum.inr u, Sum.inl v => u = v ∧ ({w : U | R w u}).ncard < m

/-- Left-copy out-degree in `bipartiteDoubleRel R m`: increases by `1` whenever `< m`. -/
lemma bipartiteDoubleRel_left_inl {U : Type*} [Fintype U] (R : U → U → Prop) (m : ℕ) (u : U) :
    ({y : U ⊕ U | bipartiteDoubleRel R m (Sum.inl u) y}).ncard =
      if ({w : U | R u w}).ncard < m then ({w : U | R u w}).ncard + 1
      else ({w : U | R u w}).ncard := by
  classical
  rw [ncard_setOf_eq_card_filter]
  by_cases hlt : ({w : U | R u w}).ncard < m
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m (Sum.inl u) ·)) =
        insert (Sum.inr u) ((Finset.univ.filter (R u ·)).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext y
      cases y with
      | inl v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R u v ↔ _
        simp
      | inr v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R u w}).ncard < m) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map, ← ncard_setOf_eq_card_filter]
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m (Sum.inl u) ·)) =
        (Finset.univ.filter (R u ·)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y
      cases y with
      | inl v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R u v ↔ _
        simp
      | inr v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R u w}).ncard < m) ↔ _
        simp [hlt]
    rw [heq, Finset.card_map, ← ncard_setOf_eq_card_filter]

/-- Right-copy out-degree in `bipartiteDoubleRel R m`: equals `min (inDeg u + 1) m`. -/
lemma bipartiteDoubleRel_left_inr {U : Type*} [Fintype U] (R : U → U → Prop) (m : ℕ) (u : U) :
    ({y : U ⊕ U | bipartiteDoubleRel R m (Sum.inr u) y}).ncard =
      if ({w : U | R w u}).ncard < m then ({w : U | R w u}).ncard + 1
      else ({w : U | R w u}).ncard := by
  classical
  rw [ncard_setOf_eq_card_filter]
  by_cases hlt : ({w : U | R w u}).ncard < m
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m (Sum.inr u) ·)) =
        insert (Sum.inl u) ((Finset.univ.filter (R · u)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext y
      cases y with
      | inl v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R w u}).ncard < m) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hlt⟩⟩
      | inr v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R v u ↔ _
        simp
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map, ← ncard_setOf_eq_card_filter]
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m (Sum.inr u) ·)) =
        (Finset.univ.filter (R · u)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y
      cases y with
      | inl v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R w u}).ncard < m) ↔ _
        simp [hlt]
      | inr v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R v u ↔ _
        simp
    rw [heq, Finset.card_map, ← ncard_setOf_eq_card_filter]

/-- Left-copy in-degree in `bipartiteDoubleRel R m`: increases by `1` whenever `< m`. -/
lemma bipartiteDoubleRel_right_inl {U : Type*} [Fintype U] (R : U → U → Prop) (m : ℕ) (v : U) :
    ({x : U ⊕ U | bipartiteDoubleRel R m x (Sum.inl v)}).ncard =
      if ({w : U | R w v}).ncard < m then ({w : U | R w v}).ncard + 1
      else ({w : U | R w v}).ncard := by
  classical
  rw [ncard_setOf_eq_card_filter]
  by_cases hlt : ({w : U | R w v}).ncard < m
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m · (Sum.inl v))) =
        insert (Sum.inr v) ((Finset.univ.filter (R · v)).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext x
      cases x with
      | inl u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R u v ↔ _
        simp
      | inr u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R w u}).ncard < m) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map, ← ncard_setOf_eq_card_filter]
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m · (Sum.inl v))) =
        (Finset.univ.filter (R · v)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      cases x with
      | inl u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R u v ↔ _
        simp
      | inr u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R w u}).ncard < m) ↔ _
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, iff_false]
        rintro ⟨rfl, h⟩
        exact hlt h
    rw [heq, Finset.card_map, ← ncard_setOf_eq_card_filter]

/-- Right-copy in-degree in `bipartiteDoubleRel R m`: equals `min (outDeg v + 1) m`. -/
lemma bipartiteDoubleRel_right_inr {U : Type*} [Fintype U] (R : U → U → Prop) (m : ℕ) (v : U) :
    ({x : U ⊕ U | bipartiteDoubleRel R m x (Sum.inr v)}).ncard =
      if ({w : U | R v w}).ncard < m then ({w : U | R v w}).ncard + 1
      else ({w : U | R v w}).ncard := by
  classical
  rw [ncard_setOf_eq_card_filter]
  by_cases hlt : ({w : U | R v w}).ncard < m
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m · (Sum.inr v))) =
        insert (Sum.inl v) ((Finset.univ.filter (R v ·)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext x
      cases x with
      | inl u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R u w}).ncard < m) ↔ _
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
      | inr u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R v u ↔ _
        simp
    rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map, ← ncard_setOf_eq_card_filter]
  · simp only [hlt, ↓reduceIte]
    have heq : (Finset.univ.filter (bipartiteDoubleRel R m · (Sum.inr v))) =
        (Finset.univ.filter (R v ·)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (u = v ∧ ({w : U | R u w}).ncard < m) ↔ _
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, iff_false]
        rintro ⟨rfl, h⟩
        exact hlt h
      | inr u =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R v u ↔ _
        simp
    rw [heq, Finset.card_map, ← ncard_setOf_eq_card_filter]

/-- Transposed `Sum`-doubling embeds any finite bipartite relation with max left- and
right-degrees `≤ m` into an `m`-regular bipartite relation. -/
lemma exists_bipartite_regular_aux (m : ℕ) :
    ∀ (k : ℕ) (U : Type) [Fintype U] (R : U → U → Prop),
      (∀ u, ({v : U | R u v}).ncard ≤ m) →
      (∀ v, ({u : U | R u v}).ncard ≤ m) →
      (∀ u, m - ({v : U | R u v}).ncard ≤ k) →
      (∀ v, m - ({u : U | R u v}).ncard ≤ k) →
      ∃ (U' : Type) (_ : Fintype U') (R' : U' → U' → Prop) (ι : U → U'),
        Function.Injective ι ∧
        (∀ u v, R u v → R' (ι u) (ι v)) ∧
        (∀ u, ({v : U' | R' u v}).ncard = m) ∧
        (∀ v, ({u : U' | R' u v}).ncard = m) := by
  intro k
  induction k with
  | zero =>
    intro U _ R hL hR hdL hdR
    refine ⟨U, inferInstance, R, id, Function.injective_id, fun _ _ h => h, fun u => ?_, fun v => ?_⟩
    · have := hL u; have := hdL u; omega
    · have := hR v; have := hdR v; omega
  | succ k ih =>
    intro U _ R hL hR hdL hdR
    have hL₁ : ∀ x : U ⊕ U, ({y : U ⊕ U | bipartiteDoubleRel R m x y}).ncard ≤ m := by
      rintro (u | u)
      · rw [bipartiteDoubleRel_left_inl]; have := hL u; split_ifs <;> omega
      · rw [bipartiteDoubleRel_left_inr]; have := hR u; split_ifs <;> omega
    have hR₁ : ∀ y : U ⊕ U, ({x : U ⊕ U | bipartiteDoubleRel R m x y}).ncard ≤ m := by
      rintro (v | v)
      · rw [bipartiteDoubleRel_right_inl]; have := hR v; split_ifs <;> omega
      · rw [bipartiteDoubleRel_right_inr]; have := hL v; split_ifs <;> omega
    have hdL₁ : ∀ x : U ⊕ U, m - ({y : U ⊕ U | bipartiteDoubleRel R m x y}).ncard ≤ k := by
      rintro (u | u)
      · rw [bipartiteDoubleRel_left_inl]; have := hL u; have := hdL u; split_ifs <;> omega
      · rw [bipartiteDoubleRel_left_inr]; have := hR u; have := hdR u; split_ifs <;> omega
    have hdR₁ : ∀ y : U ⊕ U, m - ({x : U ⊕ U | bipartiteDoubleRel R m x y}).ncard ≤ k := by
      rintro (v | v)
      · rw [bipartiteDoubleRel_right_inl]; have := hR v; have := hdR v; split_ifs <;> omega
      · rw [bipartiteDoubleRel_right_inr]; have := hL v; have := hdL v; split_ifs <;> omega
    obtain ⟨U', hU'fin, R', ι', hι'_inj, hι'_rel, hL_fin, hR_fin⟩ :=
      ih (U ⊕ U) (bipartiteDoubleRel R m) hL₁ hR₁ hdL₁ hdR₁
    exact ⟨U', hU'fin, R', ι' ∘ Sum.inl, hι'_inj.comp Sum.inl_injective,
      fun u v huv => hι'_rel _ _ huv, hL_fin, hR_fin⟩

/-- Hall's Marriage Theorem applied to an `(m + 1)`-regular finite bipartite relation yields a
bijective matching `g : U → U` with `R u (g u)` for all `u`. -/
lemma exists_perfect_matching_of_regular_bipartite {U : Type*} [Fintype U] {m : ℕ}
    (R : U → U → Prop)
    (hL : ∀ u, ({v : U | R u v}).ncard = m + 1)
    (hR : ∀ v, ({u : U | R u v}).ncard = m + 1) :
    ∃ g : U → U, Function.Injective g ∧ ∀ u, R u (g u) := by
  classical
  have hL' : ∀ u, (Finset.univ.filter (R u ·)).card = m + 1 := fun u => by
    rw [← ncard_setOf_eq_card_filter]; exact hL u
  have hR' : ∀ v, (Finset.univ.filter (R · v)).card = m + 1 := fun v => by
    rw [← ncard_setOf_eq_card_filter]; exact hR v
  let t : U → Finset U := fun u => Finset.univ.filter (R u ·)
  have hhall : ∀ S : Finset U, S.card ≤ (S.biUnion t).card := by
    intro S
    have h1 : (m + 1) * S.card = ∑ u ∈ S, (t u).card := by
      rw [Finset.sum_const_nat (fun u _ => hL' u), mul_comm]
    have h2 : ∑ u ∈ S, (t u).card =
        ((S ×ˢ (S.biUnion t)).filter fun p => R p.1 p.2).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, t]
      exact ⟨fun hv => ⟨⟨u, hu, hv⟩, hv⟩, fun ⟨_, hv⟩ => hv⟩
    have h3 : ((S ×ˢ (S.biUnion t)).filter fun p => R p.1 p.2).card ≤
        (m + 1) * (S.biUnion t).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      calc
        ∑ v ∈ S.biUnion t, ∑ u ∈ S, (if R u v then 1 else 0)
            ≤ ∑ v ∈ S.biUnion t, ∑ u : U, (if R u v then 1 else 0) := by
              apply Finset.sum_le_sum
              intro v _
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ v ∈ S.biUnion t, (Finset.univ.filter (R · v)).card := by
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.card_filter]
        _ = (m + 1) * (S.biUnion t).card := by
              rw [Finset.sum_const_nat (fun v _ => hR' v), mul_comm]
    have hle : (m + 1) * S.card ≤ (m + 1) * (S.biUnion t).card := by omega
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨g, hginj, fun u => (Finset.mem_filter.mp (hgmem u)).2⟩

/-- Every `m`-regular finite bipartite relation decomposes into `m` bijective matchings via
Hall's Marriage Theorem. -/
lemma split_regular_bipartite {U : Type*} [Fintype U] :
    ∀ (m : ℕ) (R : U → U → Prop),
      (∀ u, ({v : U | R u v}).ncard = m) →
      (∀ v, ({u : U | R u v}).ncard = m) →
      ∃ f : Fin m → U → U,
        (∀ j, Function.Injective (f j)) ∧
        (∀ j u, R u (f j u)) ∧
        (∀ u v, R u v → ∃ j, f j u = v) := by
  intro m
  induction m with
  | zero =>
    intro R hL _
    classical
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun u v huv => ?_⟩
    have hpos : 0 < (Finset.univ.filter (R u ·)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
    have h0 : (Finset.univ.filter (R u ·)).card = 0 := by
      rw [← ncard_setOf_eq_card_filter]
      exact hL u
    omega
  | succ m ih =>
    intro R hL hR
    classical
    obtain ⟨g, hginj, hgrel⟩ := exists_perfect_matching_of_regular_bipartite R hL hR
    have hgsurj : Function.Surjective g := Finite.surjective_of_injective hginj
    let R' : U → U → Prop := fun u v => R u v ∧ v ≠ g u
    have hL_rem : ∀ u, ({v : U | R' u v}).ncard = m := by
      intro u
      rw [ncard_setOf_eq_card_filter]
      have heq : Finset.univ.filter (R' u ·) = (Finset.univ.filter (R u ·)).erase (g u) := by
        ext v; simp [R', and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgrel u⟩),
        ← ncard_setOf_eq_card_filter, hL u]
      omega
    have hR_rem : ∀ v, ({u : U | R' u v}).ncard = m := by
      intro v
      rw [ncard_setOf_eq_card_filter]
      obtain ⟨u₀, rfl⟩ := hgsurj v
      have heq : Finset.univ.filter (R' · (g u₀)) = (Finset.univ.filter (R · (g u₀))).erase u₀ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R']
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (h ▸ rfl), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h1 (hginj h.symm)⟩
      have hmem : u₀ ∈ Finset.univ.filter (R · (g u₀)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hgrel u₀⟩
      rw [heq, Finset.card_erase_of_mem hmem, ← ncard_setOf_eq_card_filter, hR (g u₀)]
      omega
    obtain ⟨f', hf'inj, hf'rel, hf'cov⟩ := ih R' hL_rem hR_rem
    refine ⟨Fin.cons g f', fun j => ?_, fun j u => ?_, fun u v huv => ?_⟩
    · refine Fin.cases hginj hf'inj j
    · refine Fin.cases (hgrel u) (fun j' => (hf'rel j' u).1) j
    · by_cases hv : v = g u
      · exact ⟨0, hv.symm⟩
      · obtain ⟨j', hj'⟩ := hf'cov u v ⟨huv, hv⟩
        exact ⟨j'.succ, hj'⟩

/-- Every directed graph on a finite type with `outDeg ≤ m` and `inDeg ≤ m` splits into `m`
partial bijections (`outDeg ≤ 1`, `inDeg ≤ 1`). -/
lemma split_bounded_digraph {W : Type} [Fintype W]
    (D : W → W → Prop) (m : ℕ)
    (hL : ∀ u, ({v : W | D u v}).ncard ≤ m)
    (hR : ∀ v, ({u : W | D u v}).ncard ≤ m) :
    ∃ F : Fin m → W → W → Prop,
      (∀ j u v, F j u v → D u v) ∧
      (∀ u v, D u v → ∃ j, F j u v) ∧
      (∀ j u v₁ v₂, F j u v₁ → F j u v₂ → v₁ = v₂) ∧
      (∀ j u₁ u₂ v, F j u₁ v → F j u₂ v → u₁ = u₂) := by
  obtain ⟨U', hU'fin, R', ι, hι_inj, hι_rel, hL', hR'⟩ :=
    exists_bipartite_regular_aux m m W D hL hR (fun _ => Nat.sub_le _ _) (fun _ => Nat.sub_le _ _)
  obtain ⟨f, hfinj, _, hfcov⟩ := split_regular_bipartite m R' hL' hR'
  refine ⟨fun j u v => D u v ∧ f j (ι u) = ι v,
    fun _ _ _ h => h.1,
    fun u v huv => ?_,
    fun j u v₁ v₂ h1 h2 => hι_inj (h1.2.symm.trans h2.2),
    fun j u₁ u₂ v h1 h2 => hι_inj (hfinj j (h1.2.trans h2.2.symm))⟩
  obtain ⟨j, hj⟩ := hfcov (ι u) (ι v) (hι_rel u v huv)
  exact ⟨j, huv, hj⟩

end BipartiteHallSplitting

/-! ### Section 5: High-Girth Partial Bijections and Second LLL Cycle Breaking -/

section HighGirthCycleBreaking

/-- Partial successor map of a partial bijection `F : W → W → Prop`. -/
noncomputable def pnext {W : Type*} (F : W → W → Prop) (u : W) : Option W :=
  by classical exact if h : ∃ v, F u v then some (Classical.choose h) else none

lemma pnext_eq_some_iff {W : Type*} {F : W → W → Prop}
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂) (u v : W) :
    pnext F u = some v ↔ F u v := by
  classical
  unfold pnext
  by_cases h : ∃ w, F u w
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro huv
      exact hout u _ v (Classical.choose_spec h) huv
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro huv
    exact h ⟨v, huv⟩

/-- `n`-fold iteration of `pnext F`. -/
noncomputable def iterNext {W : Type*} (F : W → W → Prop) (u : W) : ℕ → Option W
  | 0 => some u
  | n + 1 => (iterNext F u n).bind (pnext F)

lemma iterNext_add {W : Type*} (F : W → W → Prop) (u : W) (a b : ℕ) :
    iterNext F u (a + b) = (iterNext F u a).bind (fun v => iterNext F v b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, iterNext]
    cases iterNext F u a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc, iterNext, ih]
    cases iterNext F u a <;> rfl

lemma iterNext_step {W : Type*} {F : W → W → Prop}
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂) {u v : W} {n : ℕ}
    (hn : iterNext F u n = some v) (w : W) :
    iterNext F u (n + 1) = some w ↔ F v w := by
  rw [iterNext, hn]
  exact pnext_eq_some_iff hout v w

/-- Every edge step shifts the `ZMod p` color by `i`. -/
lemma iterNext_color {W : Type*} {p : ℕ} {F : W → W → Prop}
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    {c : W → ZMod p} {i : ZMod p} (hcol : ∀ u v, F u v → c v - c u = i)
    {u v : W} {n : ℕ} (h : iterNext F u n = some v) :
    c v = c u + (n : ZMod p) * i := by
  induction n generalizing v with
  | zero =>
    simp only [iterNext, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [iterNext] at h
    cases hprev : iterNext F u n with
    | none => simp [hprev] at h
    | some w =>
      rw [hprev] at h
      have hF : F w v := (pnext_eq_some_iff hout w v).mp h
      have hcw := ih hprev
      have hdiff := hcol w v hF
      push_cast
      calc
        c v = c w + (c v - c w) := by ring
        _ = c u + (n : ZMod p) * i + i := by rw [hdiff, hcw]
        _ = c u + ((n : ZMod p) + 1) * i := by ring

/-- A vertex `u` is cyclic under `F` if some positive iterate returns to `u`. -/
def IsCyclic {W : Type*} (F : W → W → Prop) (u : W) : Prop :=
  ∃ k : ℕ, 0 < k ∧ iterNext F u k = some u

/-- Minimal positive return period of a cyclic vertex. -/
noncomputable def cyclePeriod {W : Type*} (F : W → W → Prop) (u : W)
    (h : IsCyclic F u) : ℕ := by
  classical exact Nat.find h

lemma cyclePeriod_pos {W : Type*} (F : W → W → Prop) (u : W) (h : IsCyclic F u) :
    0 < cyclePeriod F u h := by
  classical exact (Nat.find_spec h).1

lemma iterNext_cyclePeriod {W : Type*} (F : W → W → Prop) (u : W) (h : IsCyclic F u) :
    iterNext F u (cyclePeriod F u h) = some u := by
  classical exact (Nat.find_spec h).2

lemma iterNext_mod_period {W : Type*} (F : W → W → Prop) (u : W) (h : IsCyclic F u)
    (n : ℕ) : iterNext F u n = iterNext F u (n % cyclePeriod F u h) := by
  set L := cyclePeriod F u h
  have hLpos : 0 < L := cyclePeriod_pos F u h
  have hLret : iterNext F u L = some u := iterNext_cyclePeriod F u h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < L
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : L ≤ n := le_of_not_gt hlt
      have hsub : n = L + (n - L) := (Nat.add_sub_of_le hge).symm
      have hmod : n % L = (n - L) % L := by
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left]
      rw [hsub, iterNext_add, hLret]
      change iterNext F u (n - L) = iterNext F u ((L + (n - L)) % L)
      rw [← hsub, hmod]
      exact ih (n - L) (by omega)

lemma iterNext_isSome_of_isCyclic {W : Type*} (F : W → W → Prop) (u : W)
    (h : IsCyclic F u) (n : ℕ) : (iterNext F u n).isSome := by
  rw [iterNext_mod_period F u h n]
  set r := n % cyclePeriod F u h
  have hr : r ≤ cyclePeriod F u h := le_of_lt (Nat.mod_lt n (cyclePeriod_pos F u h))
  have hret := iterNext_cyclePeriod F u h
  have hsplit : cyclePeriod F u h = r + (cyclePeriod F u h - r) := (Nat.add_sub_of_le hr).symm
  rw [hsplit, iterNext_add] at hret
  cases hval : iterNext F u r with
  | none => simp [hval] at hret
  | some _ => rfl

/-- Total `n`-th vertex along the periodic orbit of a cyclic vertex `u`. -/
noncomputable def orbitVert {W : Type*} (F : W → W → Prop) (u : W)
    (h : IsCyclic F u) (n : ℕ) : W :=
  (iterNext F u n).get (iterNext_isSome_of_isCyclic F u h n)

lemma iterNext_eq_some_orbitVert {W : Type*} (F : W → W → Prop) (u : W)
    (h : IsCyclic F u) (n : ℕ) : iterNext F u n = some (orbitVert F u h n) :=
  (Option.some_get _).symm

lemma orbitVert_step {W : Type*} {F : W → W → Prop}
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (u : W) (h : IsCyclic F u) (n : ℕ) :
    F (orbitVert F u h n) (orbitVert F u h (n + 1)) :=
  (iterNext_step hout (iterNext_eq_some_orbitVert F u h n) _).mp
    (iterNext_eq_some_orbitVert F u h (n + 1))

/-- Every cycle in a high-girth `ZMod p`-shifted partial bijection has period `≥ p`. -/
lemma prime_le_cyclePeriod {W : Type*} {p : ℕ} (hp : p.Prime)
    {F : W → W → Prop} (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    {c : W → ZMod p} {i : ZMod p} (hi : i ≠ 0)
    (hcol : ∀ u v, F u v → c v - c u = i)
    (u : W) (h : IsCyclic F u) : p ≤ cyclePeriod F u h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hLpos : 0 < cyclePeriod F u h := cyclePeriod_pos F u h
  have hceq := iterNext_color hout hcol (iterNext_cyclePeriod F u h)
  have hzero : ((cyclePeriod F u h : ZMod p) * i) = 0 := by
    have := congrArg (fun z => z - c u) hceq
    simpa using this.symm
  have hval_zero : (((cyclePeriod F u h * i.val : ℕ) : ZMod p)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hzero
  have hdvd : p ∣ cyclePeriod F u h * i.val := (ZMod.natCast_eq_zero_iff _ _).mp hval_zero
  rcases hp.dvd_mul.mp hdvd with hdL | hdi
  · exact Nat.le_of_dvd hLpos hdL
  · exfalso
    have hival_pos : 0 < i.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero i).mp hi)
    have hle : p ≤ i.val := Nat.le_of_dvd hival_pos hdi
    have hlt : i.val < p := ZMod.val_lt i
    omega

/-- The first `cyclePeriod` vertices of a cyclic orbit are pairwise distinct. -/
lemma orbitVert_inj_lt_period {W : Type*} {F : W → W → Prop}
    (u : W) (h : IsCyclic F u) {a b : ℕ}
    (ha : a < cyclePeriod F u h) (hb : b < cyclePeriod F u h)
    (heq : orbitVert F u h a = orbitVert F u h b) : a = b := by
  classical
  set L := cyclePeriod F u h
  suffices hle_case : ∀ x y : ℕ, x < L → y < L → x ≤ y →
      orbitVert F u h x = orbitVert F u h y → x = y by
    rcases le_total a b with h1 | h2
    · exact hle_case a b ha hb h1 heq
    · exact (hle_case b a hb ha h2 heq.symm).symm
  intro x y hx hy hxy hEq
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hxy hne
  set d := y - x
  have hd_pos : 0 < d := by omega
  have hd_lt : d < L := by omega
  set v := orbitVert F u h x
  have hiter_x : iterNext F u x = some v := iterNext_eq_some_orbitVert F u h x
  have hiter_y : iterNext F u y = some v := by
    rw [hEq]; exact iterNext_eq_some_orbitVert F u h y
  have hiter_vd : iterNext F v d = some v := by
    have h1 : y = x + d := by omega
    rw [h1, iterNext_add, hiter_x] at hiter_y
    exact hiter_y
  have hiter_vLx : iterNext F v (L - x) = some u := by
    have h1 : L = x + (L - x) := by omega
    have hret : iterNext F u L = some u := iterNext_cyclePeriod F u h
    rw [h1, iterNext_add, hiter_x] at hret
    exact hret
  have hiter_ud : iterNext F u d = some u := by
    have h1 : iterNext F v ((L - x) + d) = iterNext F u d := by
      rw [iterNext_add, hiter_vLx]; rfl
    have h2 : iterNext F v (d + (L - x)) = some u := by
      rw [iterNext_add, hiter_vd]; exact hiter_vLx
    rw [Nat.add_comm] at h1
    exact h1.symm.trans h2
  have hmin : L ≤ d := Nat.find_min' h ⟨hd_pos, hiter_ud⟩
  omega

/-- Underlying undirected simple graph of an antisymmetric, irreflexive relation `F`. -/
def undirGraph {W : Type*} (F : W → W → Prop) (hirrefl : ∀ u, ¬ F u u) :
    SimpleGraph W where
  Adj u v := F u v ∨ F v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (hirrefl u) (hirrefl u)⟩

lemma undirGraph_deg_le_two {W : Type*} [Finite W] {F : W → W → Prop}
    (hirrefl : ∀ u, ¬ F u u)
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, F u₁ v → F u₂ v → u₁ = u₂) (v : W) :
    ((undirGraph F hirrefl).neighborSet v).ncard ≤ 2 := by
  have hsplit : (undirGraph F hirrefl).neighborSet v = {w | F v w} ∪ {w | F w v} := rfl
  rw [hsplit]
  have h1 : ({w | F v w} : Set W).ncard ≤ 1 := by
    by_cases h : ∃ w, F v w
    · obtain ⟨w₀, hw₀⟩ := h
      have hsub : {w | F v w} ⊆ {w₀} := fun w hw => hout v w w₀ hw hw₀
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · have hempty : {w | F v w} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => h ⟨w, hw⟩
      rw [hempty, Set.ncard_empty]; omega
  have h2 : ({w | F w v} : Set W).ncard ≤ 1 := by
    by_cases h : ∃ w, F w v
    · obtain ⟨w₀, hw₀⟩ := h
      have hsub : {w | F w v} ⊆ {w₀} := fun w hw => hin w w₀ v hw hw₀
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · have hempty : {w | F w v} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => h ⟨w, hw⟩
      rw [hempty, Set.ncard_empty]; omega
  exact (Set.ncard_union_le _ _).trans (by omega)

/-- Every undirected edge `s(w.getVert r, w.getVert (r + 1))` along a walk lies in `w.edges`. -/
lemma getVert_edge_mem_edges {W : Type*} {G : SimpleGraph W} {x y : W}
    (w : G.Walk x y) : ∀ r < w.length, s(w.getVert r, w.getVert (r + 1)) ∈ w.edges := by
  induction w with
  | nil => intro r hr; simp at hr
  | @cons a b c hab q ih =>
    intro r hr
    cases r with
    | zero =>
      simp [Walk.getVert_zero]
    | succ r =>
      simp only [Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih r (by simpa using hr))

/-- Every undirected cycle in the underlying graph of a partial bijection `F` is consistently
oriented either forward or backward along `F`. -/
lemma undirGraph_cycle_consistent_dir {W : Type*} {F : W → W → Prop}
    (hirrefl : ∀ u, ¬ F u u)
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, F u₁ v → F u₂ v → u₁ = u₂)
    {v₀ : W} (c : (undirGraph F hirrefl).Walk v₀ v₀) (hc : c.IsCycle) :
    (∀ t < c.length, F (c.getVert t) (c.getVert (t + 1))) ∨
    (∀ t < c.length, F (c.getVert (t + 1)) (c.getVert t)) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hne_two : ∀ t, t + 2 ≤ c.length → c.getVert t ≠ c.getVert (t + 2) := by
    intro t ht heq
    have hnodup : c.support.dropLast.Nodup := hc.nodup_dropLast_support
    have hlen_dl : c.support.dropLast.length = c.length := by simp [Walk.length_support]
    by_cases hlt : t + 2 < c.length
    · have h1 : t < c.support.dropLast.length := by omega
      have h2 : t + 2 < c.support.dropLast.length := by omega
      have hg1 : c.support.dropLast[t]'h1 = c.getVert t := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have hg2 : c.support.dropLast[t + 2]'h2 = c.getVert (t + 2) := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have hidx : t = t + 2 :=
        (hnodup.getElem_inj_iff (hi := h1) (hj := h2)).mp (by rw [hg1, hg2]; exact heq)
      omega
    · have heq_len : t + 2 = c.length := by omega
      have heq0 : c.getVert t = c.getVert 0 :=
        calc
          c.getVert t = c.getVert (t + 2) := heq
          _ = c.getVert c.length := by rw [heq_len]
          _ = v₀ := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
      have h1 : t < c.support.dropLast.length := by omega
      have h0 : 0 < c.support.dropLast.length := by omega
      have hg1 : c.support.dropLast[t]'h1 = c.getVert t := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have hg0 : c.support.dropLast[0]'h0 = c.getVert 0 := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have hidx : t = 0 :=
        (hnodup.getElem_inj_iff (hi := h1) (hj := h0)).mp (by rw [hg1, hg0]; exact heq0)
      omega
  have h0 : F (c.getVert 0) (c.getVert 1) ∨ F (c.getVert 1) (c.getVert 0) :=
    c.adj_getVert_succ (by omega)
  rcases h0 with h0f | h0b
  · left
    intro t ht
    induction t with
    | zero => exact h0f
    | succ t ih =>
      have hprev : F (c.getVert t) (c.getVert (t + 1)) := ih (by omega)
      have hadj : F (c.getVert (t + 1)) (c.getVert (t + 2)) ∨
          F (c.getVert (t + 2)) (c.getVert (t + 1)) := c.adj_getVert_succ ht
      rcases hadj with hf | hb
      · exact hf
      · exact (hne_two t (by omega) (hin _ _ _ hprev hb)).elim
  · right
    intro t ht
    induction t with
    | zero => exact h0b
    | succ t ih =>
      have hprev : F (c.getVert (t + 1)) (c.getVert t) := ih (by omega)
      have hadj : F (c.getVert (t + 1)) (c.getVert (t + 2)) ∨
          F (c.getVert (t + 2)) (c.getVert (t + 1)) := c.adj_getVert_succ ht
      rcases hadj with hf | hb
      · exact (hne_two t (by omega) (hout _ _ _ hprev hf)).elim
      · exact hb

/-- A forward-oriented cycle in `undirGraph F` witnesses `IsCyclic F v` and contains every edge
of the `F`-orbit starting from `v`. -/
lemma forward_cycle_contains_orbit_edge {W : Type*} {F : W → W → Prop}
    (hirrefl : ∀ u, ¬ F u u)
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    {v : W} (c : (undirGraph F hirrefl).Walk v v) (hc : c.IsCycle)
    (hfwd : ∀ t < c.length, F (c.getVert t) (c.getVert (t + 1))) :
    IsCyclic F v ∧
      ∀ k u u', iterNext F v k = some u → F u u' → s(u, u') ∈ c.edges := by
  have hiter : ∀ t ≤ c.length, iterNext F v t = some (c.getVert t) := by
    intro t ht
    induction t with
    | zero => simp [iterNext, Walk.getVert_zero]
    | succ t ih =>
      exact (iterNext_step hout (ih (by omega)) _).mpr (hfwd t (by omega))
  have hret : iterNext F v c.length = some v := by
    simpa [Walk.getVert_length] using hiter c.length le_rfl
  have hcyc : IsCyclic F v := ⟨c.length, by have := hc.three_le_length; omega, hret⟩
  have hiter_mod : ∀ k, iterNext F v k = some (c.getVert (k % c.length)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      by_cases hlt : k < c.length
      · rw [Nat.mod_eq_of_lt hlt]
        exact hiter k (le_of_lt hlt)
      · have hge : c.length ≤ k := le_of_not_gt hlt
        have hsub : k = c.length + (k - c.length) := (Nat.add_sub_of_le hge).symm
        have hmod : k % c.length = (k - c.length) % c.length := by
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left]
        have hlen_pos : 0 < c.length := by have := hc.three_le_length; omega
        rw [hsub, iterNext_add, hret]
        change iterNext F v (k - c.length) = some (c.getVert ((c.length + (k - c.length)) % c.length))
        rw [← hsub, hmod]
        exact ihk (k - c.length) (by omega)
  refine ⟨hcyc, fun k u u' hku huu' => ?_⟩
  have hu : u = c.getVert (k % c.length) := Option.some.inj (hku.symm.trans (hiter_mod k))
  have hlt : k % c.length < c.length := Nat.mod_lt k (by have := hc.three_le_length; omega)
  have hstep : F u (c.getVert (k % c.length + 1)) := hu ▸ hfwd (k % c.length) hlt
  have hu' : u' = c.getVert (k % c.length + 1) := hout u u' _ huu' hstep
  rw [hu, hu']
  exact getVert_edge_mem_edges c (k % c.length) hlt

/-- Every undirected cycle in `undirGraph F` visits a cyclic vertex and contains every edge
in that vertex's `F`-orbit. -/
lemma cycle_contains_orbit_edge {W : Type*} {F : W → W → Prop}
    (hirrefl : ∀ u, ¬ F u u)
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, F u₁ v → F u₂ v → u₁ = u₂)
    {v : W} (w : (undirGraph F hirrefl).Walk v v) (hw : w.IsCycle) :
    IsCyclic F v ∧
      ∀ k u u', iterNext F v k = some u → F u u' → s(u, u') ∈ w.edges := by
  rcases undirGraph_cycle_consistent_dir hirrefl hout hin w hw with hfwd | hbwd
  · exact forward_cycle_contains_orbit_edge hirrefl hout w hw hfwd
  · have hrev_fwd : ∀ t < w.reverse.length,
        F (w.reverse.getVert t) (w.reverse.getVert (t + 1)) := by
      intro t ht
      rw [Walk.length_reverse] at ht
      have hget1 : w.reverse.getVert t = w.getVert (w.length - t) :=
        Walk.getVert_reverse w t
      have hget2 : w.reverse.getVert (t + 1) = w.getVert (w.length - (t + 1)) :=
        Walk.getVert_reverse w (t + 1)
      rw [hget1, hget2]
      have heq : w.length - (t + 1) + 1 = w.length - t := by omega
      have h := hbwd (w.length - (t + 1)) (by omega)
      rwa [heq] at h
    obtain ⟨hcyc, hedges⟩ := forward_cycle_contains_orbit_edge hirrefl hout w.reverse hw.reverse hrev_fwd
    refine ⟨hcyc, fun k u u' hku huu' => ?_⟩
    have hmem := hedges k u u' hku huu'
    rwa [Walk.edges_reverse, List.mem_reverse] at hmem

/-- Any vertex reachable from a cyclic vertex is cyclic and reaches back to it. -/
lemma orbit_symm_of_isCyclic {W : Type*} {F : W → W → Prop}
    {u v : W} (hu : IsCyclic F u) {k : ℕ} (hk : iterNext F u k = some v) :
    IsCyclic F v ∧ ∃ m : ℕ, iterNext F v m = some u := by
  set L := cyclePeriod F u hu
  have hLpos : 0 < L := cyclePeriod_pos F u hu
  set r := k % L
  have hr : r < L := Nat.mod_lt k hLpos
  have hiter_r : iterNext F u r = some v := (iterNext_mod_period F u hu k).symm.trans hk
  have hback : iterNext F v (L - r) = some u := by
    have hret : iterNext F u L = some u := iterNext_cyclePeriod F u hu
    have hsplit : L = r + (L - r) := by omega
    rw [hsplit, iterNext_add, hiter_r] at hret
    exact hret
  have hcyc_v : IsCyclic F v := by
    refine ⟨L, hLpos, ?_⟩
    have hsplit : L = (L - r) + r := by omega
    rw [hsplit, iterNext_add, hback]
    exact hiter_r
  exact ⟨hcyc_v, L - r, hback⟩

/-- Canonical cycle root: a cyclic vertex minimizing `rank` on its orbit. -/
def IsCycleRoot {W : Type*} [Fintype W] (rank : W ↪ Fin (Fintype.card W))
    (F : W → W → Prop) (u : W) : Prop :=
  IsCyclic F u ∧ ∀ k w, iterNext F u k = some w → rank u ≤ rank w

lemma exists_cycleRoot {W : Type*} [Fintype W]
    (rank : W ↪ Fin (Fintype.card W)) {F : W → W → Prop} {v : W} (hv : IsCyclic F v) :
    ∃ u, IsCycleRoot rank F u ∧ ∃ k, iterNext F u k = some v := by
  classical
  let O : Finset W := Finset.univ.filter fun w => ∃ k, iterNext F v k = some w
  have hvO : v ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ v, 0, rfl⟩
  let R : Finset (Fin (Fintype.card W)) := O.image rank
  have hRne : R.Nonempty := ⟨rank v, Finset.mem_image.mpr ⟨v, hvO, rfl⟩⟩
  obtain ⟨u, huO, hurank⟩ := Finset.mem_image.mp (Finset.min'_mem R hRne)
  obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp huO).2
  obtain ⟨hcyc_u, m₀, hm₀⟩ := orbit_symm_of_isCyclic hv hk₀
  refine ⟨u, ⟨hcyc_u, fun k w hkw => ?_⟩, m₀, hm₀⟩
  have hwO : w ∈ O := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, k₀ + k, ?_⟩
    rw [iterNext_add, hk₀]
    exact hkw
  have hle : R.min' hRne ≤ rank w := Finset.min'_le R (rank w) (Finset.mem_image.mpr ⟨w, hwO, rfl⟩)
  rw [hurank]
  exact hle

lemma cycleRoot_unique {W : Type*} [Fintype W]
    (rank : W ↪ Fin (Fintype.card W)) {F : W → W → Prop} {u₁ u₂ w : W}
    (h1 : IsCycleRoot rank F u₁) (h2 : IsCycleRoot rank F u₂)
    {k₁ k₂ : ℕ} (hk1 : iterNext F u₁ k₁ = some w) (hk2 : iterNext F u₂ k₂ = some w) :
    u₁ = u₂ := by
  obtain ⟨_, m₁, hm₁⟩ := orbit_symm_of_isCyclic h1.1 hk1
  obtain ⟨_, m₂, hm₂⟩ := orbit_symm_of_isCyclic h2.1 hk2
  have h12 : iterNext F u₁ (k₁ + m₂) = some u₂ := by rw [iterNext_add, hk1]; exact hm₂
  have h21 : iterNext F u₂ (k₂ + m₁) = some u₁ := by rw [iterNext_add, hk2]; exact hm₁
  have hle1 : rank u₁ ≤ rank u₂ := h1.2 (k₁ + m₂) u₂ h12
  have hle2 : rank u₂ ≤ rank u₁ := h2.2 (k₂ + m₁) u₁ h21
  exact rank.injective (le_antisymm hle1 hle2)

/-- Along the first `p` edges of a cyclic orbit of period `≥ p` in a partial bijection `F`,
any vertex `x` is incident to at most `2` edges. -/
lemma orbit_prefix_edge_incidence_le_two {W : Type*} {F : W → W → Prop}
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, F u₁ v → F u₂ v → u₁ = u₂)
    {p : ℕ} {u : W} (h : IsCyclic F u) (hL : p ≤ cyclePeriod F u h) (x : W) :
    ({t : Fin p | x ∈ s(orbitVert F u h t.val, orbitVert F u h (t.val + 1))} : Set (Fin p)).ncard ≤ 2 := by
  have hsub : {t : Fin p | x ∈ s(orbitVert F u h t.val, orbitVert F u h (t.val + 1))} ⊆
      {t : Fin p | orbitVert F u h t.val = x} ∪
      {t : Fin p | orbitVert F u h (t.val + 1) = x} := by
    intro t ht
    rcases Sym2.mem_iff.mp ht with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have h1 : ({t : Fin p | orbitVert F u h t.val = x} : Set (Fin p)).ncard ≤ 1 := by
    by_cases hne : ∃ t₀ : Fin p, orbitVert F u h t₀.val = x
    · obtain ⟨t₀, ht₀⟩ := hne
      have hs : {t : Fin p | orbitVert F u h t.val = x} ⊆ {t₀} := by
        intro t ht
        have heq := orbitVert_inj_lt_period u h (lt_of_lt_of_le t.isLt hL)
          (lt_of_lt_of_le t₀.isLt hL) (ht.trans ht₀.symm)
        exact Fin.ext heq
      exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (by simp)
    · have hemp : {t : Fin p | orbitVert F u h t.val = x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ht => hne ⟨t, ht⟩
      rw [hemp, Set.ncard_empty]; omega
  have h2 : ({t : Fin p | orbitVert F u h (t.val + 1) = x} : Set (Fin p)).ncard ≤ 1 := by
    by_cases hne : ∃ t₀ : Fin p, orbitVert F u h (t₀.val + 1) = x
    · obtain ⟨t₀, ht₀⟩ := hne
      have hs : {t : Fin p | orbitVert F u h (t.val + 1) = x} ⊆ {t₀} := by
        intro t ht
        have hstep1 := orbitVert_step hout u h t.val
        have hstep2 := orbitVert_step hout u h t₀.val
        have hprev : orbitVert F u h t.val = orbitVert F u h t₀.val :=
          hin _ _ x (ht ▸ hstep1) (ht₀ ▸ hstep2)
        have heq := orbitVert_inj_lt_period u h (lt_of_lt_of_le t.isLt hL)
          (lt_of_lt_of_le t₀.isLt hL) hprev
        exact Fin.ext heq
      exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (by simp)
    · have hemp : {t : Fin p | orbitVert F u h (t.val + 1) = x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ht => hne ⟨t, ht⟩
      rw [hemp, Set.ncard_empty]; omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (by omega))

/-- Each vertex `x` appears among the first `p + 1` orbit vertices of at most `m` canonical
cycle roots across `m` partial bijections `F : Fin m → W → W → Prop`. -/
lemma cycleRoots_covering_vertex_le {W : Type*} [Fintype W] [DecidableEq W]
    (rank : W ↪ Fin (Fintype.card W)) {m : ℕ} (F : Fin m → W → W → Prop) (p : ℕ) (x : W) :
    ({a : { a : Fin m × W // IsCycleRoot rank (F a.1) a.2 } |
      x ∈ Finset.univ.image (fun t : Fin (p + 1) =>
        orbitVert (F a.1.1) a.1.2 a.2.1 t.val)}).ncard ≤ m := by
  classical
  rw [ncard_setOf_eq_card_filter]
  let CycleIdx := { a : Fin m × W // IsCycleRoot rank (F a.1) a.2 }
  let Sx : Finset CycleIdx := Finset.univ.filter fun a : CycleIdx =>
    x ∈ Finset.univ.image (fun t : Fin (p + 1) => orbitVert (F a.1.1) a.1.2 a.2.1 t.val)
  have hinj : Set.InjOn (fun a : CycleIdx => a.1.1) (Sx : Set CycleIdx) := by
    intro a ha b hb hjeq
    dsimp only at hjeq
    have hxa := (Finset.mem_filter.mp ha).2
    have hxb := (Finset.mem_filter.mp hb).2
    obtain ⟨ta, _, hta⟩ := Finset.mem_image.mp hxa
    obtain ⟨tb, _, htb⟩ := Finset.mem_image.mp hxb
    apply Subtype.ext
    apply Prod.ext hjeq
    have ha_iter : iterNext (F b.1.1) a.1.2 ta.val = some x := by
      rw [← hjeq, ← hta]
      exact iterNext_eq_some_orbitVert (F a.1.1) a.1.2 a.2.1 ta.val
    have hb_iter : iterNext (F b.1.1) b.1.2 tb.val = some x := by
      rw [← htb]
      exact iterNext_eq_some_orbitVert (F b.1.1) b.1.2 b.2.1 tb.val
    have ha_root : IsCycleRoot rank (F b.1.1) a.1.2 := by
      rw [← hjeq]; exact a.2
    exact cycleRoot_unique rank ha_root b.2 ha_iter hb_iter
  calc
    Sx.card = (Sx.image (fun a : CycleIdx => a.1.1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp

/-- For two distinct indices `a ≠ b` in `I → Fin p`, if each edge list `cedge c` has at most `2`
edges incident to `x`, the collision probability at `x` is at most `4 / p ^ 2`. -/
lemma pair_collision_prob_le {W I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (hp_pos : 0 < p) (cedge : I → Fin p → Sym2 W)
    (hinc : ∀ (a : I) (x : W), ({t : Fin p | x ∈ cedge a t} : Set (Fin p)).ncard ≤ 2)
    {a b : I} (hab : a ≠ b) (x : W) :
    uprob (fun ω : I → Fin p => x ∈ cedge a (ω a) ∧ x ∈ cedge b (ω b)) ≤ 4 / (p : ℝ) ^ 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  have hdisj : Disjoint ({a} : Finset I) ({b} : Finset I) := Finset.disjoint_singleton.mpr hab
  have hdep1 : DependsOn ({a} : Finset I) (fun ω : I → Fin p => x ∈ cedge a (ω a)) :=
    fun _ _ hEq => by dsimp only; rw [hEq _ (Finset.mem_singleton_self _)]
  have hdep2 : DependsOn ({b} : Finset I) (fun ω : I → Fin p => x ∈ cedge b (ω b)) :=
    fun _ _ hEq => by dsimp only; rw [hEq _ (Finset.mem_singleton_self _)]
  rw [uprob_indep hdep1 hdep2 hdisj,
    uprob_coord a (fun t => x ∈ cedge a t),
    uprob_coord b (fun t => x ∈ cedge b t),
    Fintype.card_fin]
  have h1 : (({t : Fin p | x ∈ cedge a t}).ncard : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hinc a x) (Nat.cast_nonneg p)
  have h2 : (({t : Fin p | x ∈ cedge b t}).ncard : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hinc b x) (Nat.cast_nonneg p)
  calc
    (({t : Fin p | x ∈ cedge a t}).ncard : ℝ) / (p : ℝ) *
        ((({t : Fin p | x ∈ cedge b t}).ncard : ℝ) / (p : ℝ))
        ≤ (2 / (p : ℝ)) * (2 / (p : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 / (p : ℝ) ^ 2 := by ring

/-- Counting shared-vertex pair collisions `(x, a, b)` with fixed first index `a` when every
`cverts c` has size `≤ p + 1` and every vertex lies in at most `m` sets `cverts c`. -/
lemma collision_count_fixed_fst_le {W I : Type*} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] {p m : ℕ} (cverts : I → Finset W)
    (hcverts_card : ∀ a : I, (cverts a).card ≤ p + 1)
    (hcov : ∀ x : W, ({a : I | x ∈ cverts a}).ncard ≤ m) (a : I) :
    ({q' : { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 } |
      q'.1.2.1 = a}).ncard ≤ (p + 1) * m := by
  classical
  rw [ncard_setOf_eq_card_filter]
  let BadIdx := { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 }
  have hcov' : ∀ x : W, (Finset.univ.filter fun c' : I => x ∈ cverts c').card ≤ m := fun x => by
    rw [← ncard_setOf_eq_card_filter]; exact hcov x
  let T := (cverts a).biUnion fun y =>
    (Finset.univ.filter fun c' : I => y ∈ cverts c').image fun c' => (y, a, c')
  have hTcard : T.card ≤ (p + 1) * m := by
    calc
      T.card ≤ ∑ y ∈ cverts a,
          ((Finset.univ.filter fun c' : I => y ∈ cverts c').image
            fun c' => (y, a, c')).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ cverts a, (Finset.univ.filter fun c' : I => y ∈ cverts c').card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _y ∈ cverts a, m := Finset.sum_le_sum fun y _ => hcov' y
      _ = (cverts a).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (p + 1) * m := Nat.mul_le_mul_right m (hcverts_card a)
  have hinj : Set.InjOn (fun q' : BadIdx => q'.1)
      ((Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a : Finset BadIdx) : Set BadIdx) :=
    fun _ _ _ _ h => Subtype.ext h
  have hsub : (Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a).image (fun q' : BadIdx => q'.1)
      ⊆ T := by
    intro x hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hx
    have ha_eq : q'.1.2.1 = a := (Finset.mem_filter.mp hq').2
    refine Finset.mem_biUnion.mpr ⟨q'.1.1, ha_eq ▸ q'.2.2.1, Finset.mem_image.mpr
      ⟨q'.1.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q'.2.2.2⟩,
        Prod.ext rfl (Prod.ext ha_eq.symm rfl)⟩⟩
  calc
    (Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a).card
        = ((Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a).image
            (fun q' : BadIdx => q'.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (p + 1) * m := hTcard

/-- Dependency degree bound `≤ 4 * (p + 1) * m` for pairwise vertex-collision events supported on
pairs `{q.1.2.1, q.1.2.2}`. -/
lemma collision_dep_deg_le {W I : Type*} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] {p m : ℕ} (cverts : I → Finset W)
    (hcverts_card : ∀ a : I, (cverts a).card ≤ p + 1)
    (hcov : ∀ x : W, ({a : I | x ∈ cverts a}).ncard ≤ m)
    (q : { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 }) :
    ({q' : { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 } |
      q' ≠ q ∧ ¬ Disjoint ({q.1.2.1, q.1.2.2} : Finset I) {q'.1.2.1, q'.1.2.2}}).ncard ≤
    4 * (p + 1) * m := by
  classical
  let BadIdx := { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 }
  have hcount_fixed : ∀ a : I, (Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a).card ≤
      (p + 1) * m := fun a => by
    rw [← ncard_setOf_eq_card_filter]
    exact collision_count_fixed_fst_le cverts hcverts_card hcov a
  have hcount_fixed_snd : ∀ a : I, (Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = a).card ≤
      (p + 1) * m := by
    intro a
    let swap : BadIdx → BadIdx := fun q' =>
      ⟨(q'.1.1, q'.1.2.2, q'.1.2.1), q'.2.1.symm, q'.2.2.2, q'.2.2.1⟩
    have hswap_inj : Function.Injective swap := by
      intro x y h
      have hv := congrArg Subtype.val h
      apply Subtype.ext
      rcases x with ⟨⟨x1, x2, x3⟩, _⟩
      rcases y with ⟨⟨y1, y2, y3⟩, _⟩
      simp only [swap, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      rfl
    have hsub : (Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = a).image swap ⊆
        Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a := by
      intro r hr
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq').2⟩
    calc
      (Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = a).card
          = ((Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = a).image swap).card :=
            (Finset.card_image_of_injective _ hswap_inj).symm
      _ ≤ (Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = a).card := Finset.card_le_card hsub
      _ ≤ (p + 1) * m := hcount_fixed a
  rw [ncard_setOf_eq_card_filter]
  let S1 := Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = q.1.2.1
  let S2 := Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = q.1.2.1
  let S3 := Finset.univ.filter fun q' : BadIdx => q'.1.2.1 = q.1.2.2
  let S4 := Finset.univ.filter fun q' : BadIdx => q'.1.2.2 = q.1.2.2
  have hsub : (Finset.univ.filter fun q' : BadIdx =>
      q' ≠ q ∧ ¬ Disjoint ({q.1.2.1, q.1.2.2} : Finset I) {q'.1.2.1, q'.1.2.2}) ⊆
      (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro q' hq'
    have hnd := (Finset.mem_filter.mp hq').2.2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨c₀, hc1, hc2⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc1 with rfl | rfl <;> rcases hc2 with h1 | h2
    · exact Or.inl (Or.inl h1.symm)
    · exact Or.inl (Or.inr h2.symm)
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr h2.symm)
  calc
    (Finset.univ.filter fun q' : BadIdx =>
        q' ≠ q ∧ ¬ Disjoint ({q.1.2.1, q.1.2.2} : Finset I) {q'.1.2.1, q'.1.2.2}).card
        ≤ ((S1 ∪ S2) ∪ (S3 ∪ S4)).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + (S3 ∪ S4).card := Finset.card_union_le _ _
    _ ≤ (S1.card + S2.card) + (S3.card + S4.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ ((p + 1) * m + (p + 1) * m) + ((p + 1) * m + (p + 1) * m) :=
          Nat.add_le_add
            (Nat.add_le_add (hcount_fixed q.1.2.1) (hcount_fixed_snd q.1.2.1))
            (Nat.add_le_add (hcount_fixed q.1.2.2) (hcount_fixed_snd q.1.2.2))
    _ = 4 * (p + 1) * m := by ring

/-- **Symmetric LLL Disjoint Edge Selection:** Given a finite family of `p`-edge choices `cedge`
contained in vertex sets `cverts` of size `≤ p + 1`, with vertex incidence `≤ 2` per choice and
at most `m` sets covering any vertex, if `16 * (4 * (p + 1) * m + 1) ≤ p ^ 2` then one edge can
be selected from each family so that all selected edges are pairwise vertex-disjoint. -/
lemma exists_disjoint_edge_selection_lll {W I : Type*} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] {p m : ℕ} (hp_pos : 0 < p)
    (cedge : I → Fin p → Sym2 W) (cverts : I → Finset W)
    (hcverts_card : ∀ a : I, (cverts a).card ≤ p + 1)
    (hmem_cverts : ∀ (a : I) (t : Fin p) (x : W), x ∈ cedge a t → x ∈ cverts a)
    (hinc : ∀ (a : I) (x : W), ({t : Fin p | x ∈ cedge a t} : Set (Fin p)).ncard ≤ 2)
    (hcov : ∀ x : W, ({a : I | x ∈ cverts a}).ncard ≤ m)
    (hlll_cond : 16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) ≤ (p : ℝ) ^ 2) :
    ∃ ω : I → Fin p, ∀ (a b : I) (x : W),
      x ∈ cedge a (ω a) → x ∈ cedge b (ω b) → a = b := by
  classical
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  let BadIdx := { q : W × I × I // q.2.1 ≠ q.2.2 ∧ q.1 ∈ cverts q.2.1 ∧ q.1 ∈ cverts q.2.2 }
  let Ev : BadIdx → (I → Fin p) → Prop := fun q ω =>
    q.1.1 ∈ cedge q.1.2.1 (ω q.1.2.1) ∧ q.1.1 ∈ cedge q.1.2.2 (ω q.1.2.2)
  let supp : BadIdx → Finset I := fun q => {q.1.2.1, q.1.2.2}
  have hdep : ∀ q : BadIdx, DependsOn (supp q) (Ev q) := by
    intro q ω₁ ω₂ hEq
    have h1 : ω₁ q.1.2.1 = ω₂ q.1.2.1 := hEq _ (by simp [supp])
    have h2 : ω₁ q.1.2.2 = ω₂ q.1.2.2 := hEq _ (by simp [supp])
    simp [Ev, h1, h2]
  have hprob_bd : ∀ q : BadIdx, uprob (Ev q) ≤ 4 / (p : ℝ) ^ 2 := fun q =>
    pair_collision_prob_le hp_pos cedge hinc q.2.1 q.1.1
  have hD_bd : ∀ q : BadIdx,
      ({q' : BadIdx | q' ≠ q ∧ ¬ Disjoint (supp q) (supp q')}).ncard ≤ 4 * (p + 1) * m :=
    fun q => collision_dep_deg_le cverts hcverts_card hcov q
  have hlll_check : 4 * (4 / (p : ℝ) ^ 2) * (((4 * (p + 1) * m : ℕ) : ℝ) + 1) ≤ 1 := by
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    push_cast
    rw [show 4 * (4 / (p : ℝ) ^ 2) * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) =
        (16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1)) / (p : ℝ) ^ 2 by ring]
    exact (div_le_one hp2_pos).mpr hlll_cond
  obtain ⟨ω, hω⟩ := symmetric_lll Ev supp hdep (4 * (p + 1) * m) (4 / (p : ℝ) ^ 2)
    hD_bd hprob_bd hlll_check
  refine ⟨ω, fun a b x hxa hxb => ?_⟩
  by_contra hne
  let q : BadIdx := ⟨(x, a, b), hne,
    hmem_cverts a (ω a) x hxa, hmem_cverts b (ω b) x hxb⟩
  exact hω q ⟨hxa, hxb⟩

/-- Any family of loopless, pairwise vertex-disjoint edges forms a matching (hence a linear
forest). -/
lemma exists_matching_of_disjoint_edges {W I : Type*} [Finite W]
    (e : I → Sym2 W)
    (hloopless : ∀ (a : I) (u : W), s(u, u) ≠ e a)
    (hdisj : ∀ (a b : I) (x : W), x ∈ e a → x ∈ e b → a = b) :
    ∃ M : SimpleGraph W,
      (∀ u v, M.Adj u v ↔ ∃ a : I, s(u, v) = e a) ∧ IsLinearForest M := by
  let M : SimpleGraph W :=
    { Adj := fun u v => ∃ a : I, s(u, v) = e a
      symm := ⟨fun _ _ ⟨a, ha⟩ => ⟨a, by simpa [Sym2.eq_swap] using ha⟩⟩
      loopless := ⟨fun u ⟨a, ha⟩ => hloopless a u ha⟩ }
  refine ⟨M, fun _ _ => Iff.rfl, ?_⟩
  apply isLinearForest_of_deg_le_one
  intro v
  by_cases hne : ∃ w, M.Adj v w
  · obtain ⟨w₀, a₀, ha₀⟩ := hne
    have hsub : M.neighborSet v ⊆ {w₀} := by
      intro w ⟨a, ha⟩
      have hv_a : v ∈ e a := ha ▸ Sym2.mem_mk_left v w
      have hv_a0 : v ∈ e a₀ := ha₀ ▸ Sym2.mem_mk_left v w₀
      have haeq : a = a₀ := hdisj a a₀ v hv_a hv_a0
      have heq : s(v, w) = s(v, w₀) := ha.trans (haeq ▸ ha₀.symm)
      rcases Sym2.eq_iff.mp heq with ⟨_, hww0⟩ | ⟨hvw0, hwv⟩
      · exact hww0
      · exact hwv.trans hvw0
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · have hemp : M.neighborSet v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hne ⟨w, hw⟩
    rw [hemp, Set.ncard_empty]
    omega

/-- Removing a graph `M` that hits at least one edge on every canonical cycle of a partial
bijection `F` leaves an acyclic graph of max degree `≤ 2`, hence a linear forest. -/
lemma isLinearForest_diff_of_hits_cycles {W : Type*} [Fintype W]
    (rank : W ↪ Fin (Fintype.card W)) {F : W → W → Prop}
    (hirrefl : ∀ u, ¬ F u u)
    (hout : ∀ u v₁ v₂, F u v₁ → F u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, F u₁ v → F u₂ v → u₁ = u₂)
    (M : SimpleGraph W)
    (hhit : ∀ (u : W) (hu : IsCycleRoot rank F u),
      ∃ t : ℕ, M.Adj (orbitVert F u hu.1 t) (orbitVert F u hu.1 (t + 1))) :
    IsLinearForest
      { Adj := fun u v => (F u v ∨ F v u) ∧ ¬ M.Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun hm => h2 (M.adj_symm hm)⟩⟩
        loopless := ⟨fun v ⟨h1, _⟩ => h1.elim (hirrefl v) (hirrefl v)⟩ } := by
  let Rem : SimpleGraph W :=
    { Adj := fun u v => (F u v ∨ F v u) ∧ ¬ M.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun hm => h2 (M.adj_symm hm)⟩⟩
      loopless := ⟨fun v ⟨h1, _⟩ => h1.elim (hirrefl v) (hirrefl v)⟩ }
  change IsLinearForest Rem
  refine ⟨?_, ?_⟩
  · intro v c hc
    have hle : Rem ≤ undirGraph F hirrefl := fun _ _ h => h.1
    let c' : (undirGraph F hirrefl).Walk v v := c.mapLe hle
    have hc' : c'.IsCycle := hc.mapLe hle
    obtain ⟨hcyc_v, horb_edges⟩ := cycle_contains_orbit_edge hirrefl hout hin c' hc'
    obtain ⟨u, huroot, k₀, hk₀⟩ := exists_cycleRoot rank hcyc_v
    obtain ⟨t₀, ht₀⟩ := hhit u huroot
    obtain ⟨_, m₀, hm₀⟩ := orbit_symm_of_isCyclic huroot.1 hk₀
    have hiter_vt : iterNext F v (m₀ + t₀) = some (orbitVert F u huroot.1 t₀) := by
      rw [iterNext_add, hm₀]
      exact iterNext_eq_some_orbitVert F u huroot.1 t₀
    have hstep : F (orbitVert F u huroot.1 t₀) (orbitVert F u huroot.1 (t₀ + 1)) :=
      orbitVert_step hout u huroot.1 t₀
    have hmem_c' : s(orbitVert F u huroot.1 t₀, orbitVert F u huroot.1 (t₀ + 1)) ∈ c'.edges :=
      horb_edges (m₀ + t₀) _ _ hiter_vt hstep
    have hmem_c : s(orbitVert F u huroot.1 t₀, orbitVert F u huroot.1 (t₀ + 1)) ∈ c.edges := by
      rwa [Walk.edges_mapLe_eq_edges] at hmem_c'
    have hadj_rem : Rem.Adj (orbitVert F u huroot.1 t₀) (orbitVert F u huroot.1 (t₀ + 1)) :=
      Walk.adj_of_mem_edges c hmem_c
    exact hadj_rem.2 ht₀
  · intro v
    have hsub : Rem.neighborSet v ⊆ (undirGraph F hirrefl).neighborSet v := fun _ h => h.1
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (undirGraph_deg_le_two hirrefl hout hin v)

/-- **Second LLL (Alon 1988 Cycle Breaking):** Given `m` high-girth partial bijections
`F : Fin m → W → W → Prop` with color shift `i ≠ 0` in `ZMod p` (`p` prime) satisfying
`16 * (4 * (p + 1) * m + 1) ≤ p ^ 2`, their union is covered by `m + 1` linear forests
(one matching `M` breaking every cycle simultaneously, plus `m` acyclic remainders). -/
lemma decompose_high_girth_piece {W : Type*} [Fintype W] [DecidableEq W]
    {p m : ℕ} (hp : p.Prime) {c : W → ZMod p} {i : ZMod p} (hi : i ≠ 0)
    (F : Fin m → W → W → Prop)
    (hirrefl : ∀ j u, ¬ F j u u)
    (hout : ∀ j u v₁ v₂, F j u v₁ → F j u v₂ → v₁ = v₂)
    (hin : ∀ j u₁ u₂ v, F j u₁ v → F j u₂ v → u₁ = u₂)
    (hcol : ∀ j u v, F j u v → c v - c u = i)
    (hlll_cond : 16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) ≤ (p : ℝ) ^ 2) :
    ∃ L : Fin (m + 1) → SimpleGraph W,
      (∀ t, IsLinearForest (L t)) ∧
      (∀ j u v, F j u v → ∃ t, (L t).Adj u v) := by
  classical
  let rank : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let CycleIdx := { a : Fin m × W // IsCycleRoot rank (F a.1) a.2 }
  let seq : CycleIdx → Fin (p + 1) → W := fun a t =>
    orbitVert (F a.1.1) a.1.2 a.2.1 t.val
  let cedge : CycleIdx → Fin p → Sym2 W := fun a t =>
    s(seq a ⟨t.val, by omega⟩, seq a ⟨t.val + 1, by omega⟩)
  let cverts : CycleIdx → Finset W := fun a => Finset.univ.image (seq a)
  have hcverts_card : ∀ a : CycleIdx, (cverts a).card ≤ p + 1 := fun a =>
    Finset.card_image_le.trans (by simp)
  have hmem_cverts : ∀ (a : CycleIdx) (t : Fin p) (x : W), x ∈ cedge a t → x ∈ cverts a := by
    intro a t x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨⟨t.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨t.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hinc_le_two : ∀ (a : CycleIdx) (x : W),
      ({t : Fin p | x ∈ cedge a t} : Set (Fin p)).ncard ≤ 2 := fun a x =>
    orbit_prefix_edge_incidence_le_two (hout a.1.1) (hin a.1.1) a.2.1
      (prime_le_cyclePeriod hp (hout a.1.1) hi (hcol a.1.1) a.1.2 a.2.1) x
  have hcov_le_m : ∀ x : W, ({a : CycleIdx | x ∈ cverts a}).ncard ≤ m := fun x =>
    cycleRoots_covering_vertex_le rank F p x
  obtain ⟨ω, hdisj_edges⟩ := exists_disjoint_edge_selection_lll hp.pos cedge cverts
    hcverts_card hmem_cverts hinc_le_two hcov_le_m hlll_cond
  have hloopless : ∀ (a : CycleIdx) (u : W), s(u, u) ≠ cedge a (ω a) := by
    intro a u ha
    have hstep : F a.1.1 (seq a ⟨(ω a).val, by omega⟩) (seq a ⟨(ω a).val + 1, by omega⟩) :=
      orbitVert_step (hout a.1.1) a.1.2 a.2.1 (ω a).val
    have hne : seq a ⟨(ω a).val, by omega⟩ ≠ seq a ⟨(ω a).val + 1, by omega⟩ :=
      fun h => hirrefl a.1.1 _ (h ▸ hstep)
    rcases Sym2.eq_iff.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)
  obtain ⟨M, hM_adj, hM_lf⟩ :=
    exists_matching_of_disjoint_edges (fun a : CycleIdx => cedge a (ω a)) hloopless hdisj_edges
  let Rem : Fin m → SimpleGraph W := fun j =>
    { Adj := fun u v => (F j u v ∨ F j v u) ∧ ¬ M.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun hm => h2 (M.adj_symm hm)⟩⟩
      loopless := ⟨fun v ⟨h1, _⟩ => h1.elim (hirrefl j v) (hirrefl j v)⟩ }
  have hRem_lf : ∀ j : Fin m, IsLinearForest (Rem j) := fun j =>
    isLinearForest_diff_of_hits_cycles rank (hirrefl j) (hout j) (hin j) M fun u huroot =>
      ⟨(ω ⟨(j, u), huroot⟩).val, (hM_adj _ _).mpr ⟨⟨(j, u), huroot⟩, rfl⟩⟩
  refine ⟨Fin.cons M Rem, fun t => Fin.cases hM_lf hRem_lf t, fun j u v huv => ?_⟩
  by_cases hM : M.Adj u v
  · exact ⟨0, hM⟩
  · exact ⟨j.succ, Or.inl huv, hM⟩

end HighGirthCycleBreaking

/-! ### Section 6: First LLL Vertex Coloring and Proof of Alon's Theorem -/

section MainTheorem

/-- Every positive integer `d ≥ 1` lies in `[k ^ 12, (k + 1) ^ 12)` for some `k ≥ 1`. -/
lemma exists_pow12_bracket {d : ℕ} (hd : 1 ≤ d) :
    ∃ k : ℕ, 1 ≤ k ∧ k ^ 12 ≤ d ∧ d < (k + 1) ^ 12 := by
  let P : ℕ → Prop := fun k => k ^ 12 ≤ d
  have h1 : P 1 := by simpa [P] using hd
  have hbd : ∀ k, P k → k ≤ d := fun k hk => by
    have hle : k ≤ k ^ 12 := Nat.le_self_pow (by omega) k
    exact hle.trans hk
  obtain ⟨k, hkP, hkmax⟩ := exists_max_nat ⟨1, h1⟩ ⟨d, hbd⟩
  refine ⟨k, hkmax 1 h1, hkP, ?_⟩
  by_contra hge
  have hle : (k + 1) ^ 12 ≤ d := le_of_not_gt hge
  have := hkmax (k + 1) hle
  omega

/-- Elementary exponential domination: for `k ≥ 528`, `(k : ℝ) ^ 33 ≤ exp (k ^ 2 / 16)`. -/
lemma exp_domination {k : ℕ} (hk : 528 ≤ k) :
    (k : ℝ) ^ 33 ≤ Real.exp ((k : ℝ) ^ 2 / 16) := by
  have hk_real : (528 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : (k : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / 528) := by
    have h1 : (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 / 528 := by nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / 528)])
  calc
    (k : ℝ) ^ 33 ≤ (Real.exp ((k : ℝ) ^ 2 / 528)) ^ 33 :=
      pow_le_pow_left₀ (by positivity) hbase 33
    _ = Real.exp ((33 : ℕ) * ((k : ℝ) ^ 2 / 528)) := (Real.exp_nat_mul _ 33).symm
    _ = Real.exp ((k : ℝ) ^ 2 / 16) := by congr 1; push_cast; ring

/-- For `k ≥ 100`, `((k : ℝ) + 1) ^ 12 ≤ 2 * (k : ℝ) ^ 12`. -/
lemma add_one_pow12_le_two_mul {k : ℕ} (hk : 100 ≤ k) :
    ((k : ℝ) + 1) ^ 12 ≤ 2 * (k : ℝ) ^ 12 := by
  have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (k : ℝ) + 1 ≤ (101 / 100 : ℝ) * (k : ℝ) := by linarith
  calc
    ((k : ℝ) + 1) ^ 12 ≤ ((101 / 100 : ℝ) * (k : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by positivity) h1 12
    _ = (101 / 100 : ℝ) ^ 12 * (k : ℝ) ^ 12 := mul_pow _ _ 12
    _ ≤ 2 * (k : ℝ) ^ 12 := by
      have hnum : (101 / 100 : ℝ) ^ 12 ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)

/-- Chernoff tail bound for exceeding `⌊(1 + δ) * (d / |α|)⌋₊` hits in a `d`-element subset `S`
under a uniform coloring `ι → α`. -/
lemma uprob_filter_card_gt_floor_le {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
    (S : Finset ι) (r : α) {d : ℕ} (hS : S.card = d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := (d : ℝ) / (Fintype.card α : ℝ)
    uprob (fun c : ι → α => ⌊(1 + δ) * μ⌋₊ < (S.filter fun u => c u = r).card) ≤
      Real.exp (-μ * δ ^ 2 / 8) := by
  intro μ
  have hfloor_lt : (1 + δ) * μ < (⌊(1 + δ) * μ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmono : uprob (fun c : ι → α => ⌊(1 + δ) * μ⌋₊ < (S.filter fun u => c u = r).card) ≤
      uprob (fun c : ι → α =>
        (1 + δ) * ((S.card : ℝ) / (Fintype.card α : ℝ)) ≤
          ((S.filter fun u => c u = r).card : ℝ)) := by
    apply uprob_mono
    intro c hc
    have hlt : (⌊(1 + δ) * μ⌋₊ : ℝ) + 1 ≤ ((S.filter fun u => c u = r).card : ℝ) := by
      exact_mod_cast hc
    rw [hS]
    change (1 + δ) * μ ≤ _
    linarith
  have hch := chernoff_upper_tail S r δ hδ0 hδ1
  have hch' : uprob (fun c : ι → α =>
        (1 + δ) * ((S.card : ℝ) / (Fintype.card α : ℝ)) ≤
          ((S.filter fun u => c u = r).card : ℝ)) ≤
      Real.exp (-μ * δ ^ 2 / 8) := by
    simpa [hS, μ] using hch
  exact hmono.trans hch'

/-- In a `2 * d`-regular graph `H`, at most `4 * d ^ 2 * |α|` pairs `(u, r') ∈ W × α` have
`H.neighborFinset u` intersecting `H.neighborFinset vr.1`. -/
lemma card_neighbor_overlap_pairs_le {W α : Type*} [Fintype W] [DecidableEq W]
    [Fintype α] [DecidableEq α] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hreg : ∀ v, H.degree v = 2 * d) (vr : W × α) :
    ({ur : W × α | ur ≠ vr ∧ ¬ Disjoint (H.neighborFinset vr.1) (H.neighborFinset ur.1)}).ncard ≤
      4 * d ^ 2 * Fintype.card α := by
  classical
  rcases vr with ⟨v, r⟩
  rw [ncard_setOf_eq_card_filter]
  let N2 : Finset W := (H.neighborFinset v).biUnion (fun w => H.neighborFinset w)
  have hN2_card : N2.card ≤ 4 * d ^ 2 := by
    calc
      N2.card ≤ ∑ w ∈ H.neighborFinset v, (H.neighborFinset w).card := Finset.card_biUnion_le
      _ = ∑ _w ∈ H.neighborFinset v, (2 * d) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w]
      _ = (H.neighborFinset v).card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * d) * (2 * d) := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
      _ = 4 * d ^ 2 := by ring
  have hsub : (Finset.univ.filter fun ur : W × α =>
      ur ≠ (v, r) ∧ ¬ Disjoint (H.neighborFinset v) (H.neighborFinset ur.1)) ⊆
      N2 ×ˢ (Finset.univ : Finset α) := by
    intro ⟨u, r'⟩ hur
    have hnd := (Finset.mem_filter.mp hur).2.2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hw1, hw2⟩ := hnd
    refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hw1, ?_⟩, Finset.mem_univ r'⟩
    rw [SimpleGraph.mem_neighborFinset] at hw2 ⊢
    exact H.adj_symm hw2
  calc
    (Finset.univ.filter fun ur : W × α =>
        ur ≠ (v, r) ∧ ¬ Disjoint (H.neighborFinset v) (H.neighborFinset ur.1)).card
        ≤ (N2 ×ˢ (Finset.univ : Finset α)).card := Finset.card_le_card hsub
    _ = N2.card * Fintype.card α := by rw [Finset.card_product, Finset.card_univ]
    _ ≤ (4 * d ^ 2) * Fintype.card α := Nat.mul_le_mul_right _ hN2_card
    _ = 4 * d ^ 2 * Fintype.card α := by ring

/-- Arithmetic verification of Alon's First Symmetric LLL condition
`4 * (2 * exp (-(d / p) * (1 / k) ^ 2 / 8)) * (4 * d ^ 2 * p + 1) ≤ 1`. -/
lemma first_lll_numeric_cond {d k p : ℕ} (hk : 528 ≤ k) (hdk1 : k ^ 12 ≤ d)
    (hdk2 : d < (k + 1) ^ 12) (hp_pos_nat : 0 < p) (hpk2 : p ≤ 2 * k ^ 8) :
    4 * (2 * Real.exp (-((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8)) *
      (((4 * d ^ 2 * p : ℕ) : ℝ) + 1) ≤ 1 := by
  have hk_r : (528 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hd_lo : (k : ℝ) ^ 12 ≤ (d : ℝ) := by exact_mod_cast hdk1
  have hd_hi_nat : (d : ℝ) ≤ ((k : ℝ) + 1) ^ 12 := by
    have : d ≤ (k + 1) ^ 12 := le_of_lt hdk2
    exact_mod_cast this
  have hd_hi : (d : ℝ) ≤ 2 * (k : ℝ) ^ 12 :=
    hd_hi_nat.trans (add_one_pow12_le_two_mul (by omega))
  have hp_hi : (p : ℝ) ≤ 2 * (k : ℝ) ^ 8 := by exact_mod_cast hpk2
  have hμ_lo : (k : ℝ) ^ 4 / 2 ≤ (d : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hp_pos]
    calc
      (k : ℝ) ^ 4 * (p : ℝ) ≤ (k : ℝ) ^ 4 * (2 * (k : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left hp_hi (by positivity)
      _ = (k : ℝ) ^ 12 * 2 := by ring
      _ ≤ (d : ℝ) * 2 := mul_le_mul_of_nonneg_right hd_lo (by norm_num)
  have hexp_arg : (k : ℝ) ^ 2 / 16 ≤ ((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8 := by
    have h1 : (k : ℝ) ^ 4 / 2 * (1 / (k : ℝ)) ^ 2 / 8 ≤
        ((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right hμ_lo (by positivity)
    have h2 : (k : ℝ) ^ 4 / 2 * (1 / (k : ℝ)) ^ 2 / 8 = (k : ℝ) ^ 2 / 16 := by
      field_simp [ne_of_gt hk_pos]
      ring
    linarith
  have hd2p_hi : (d : ℝ) ^ 2 * (p : ℝ) ≤ 8 * (k : ℝ) ^ 32 := by
    have hd2 : (d : ℝ) ^ 2 ≤ (2 * (k : ℝ) ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hd_hi 2
    calc
      (d : ℝ) ^ 2 * (p : ℝ) ≤ (2 * (k : ℝ) ^ 12) ^ 2 * (2 * (k : ℝ) ^ 8) :=
        mul_le_mul hd2 hp_hi (by positivity) (by positivity)
      _ = 8 * (k : ℝ) ^ 32 := by ring
  have hd2p_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (p : ℝ) := by
    have h1 : 1 ≤ d ^ 2 * p :=
      Nat.mul_pos (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < k)) hdk1)) hp_pos_nat
    exact_mod_cast h1
  have hpoly_le : 8 * (((4 * d ^ 2 * p : ℕ) : ℝ) + 1) ≤ (k : ℝ) ^ 33 := by
    push_cast
    calc
      8 * (4 * (d : ℝ) ^ 2 * (p : ℝ) + 1)
          ≤ 8 * (5 * ((d : ℝ) ^ 2 * (p : ℝ))) := by linarith
      _ ≤ 8 * (5 * (8 * (k : ℝ) ^ 32)) := by linarith
      _ = 320 * (k : ℝ) ^ 32 := by ring
      _ ≤ 528 * (k : ℝ) ^ 32 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hk_pos.le 32)
      _ ≤ (k : ℝ) * (k : ℝ) ^ 32 := mul_le_mul_of_nonneg_right hk_r (pow_nonneg hk_pos.le 32)
      _ = (k : ℝ) ^ 33 := by ring
  have hexp_ge : 8 * (((4 * d ^ 2 * p : ℕ) : ℝ) + 1) ≤
      Real.exp (((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8) :=
    hpoly_le.trans ((exp_domination hk).trans (Real.exp_le_exp.mpr hexp_arg))
  have hpos_e : 0 < Real.exp (((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8) := Real.exp_pos _
  have hneg_eq : Real.exp (-((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8) =
      (Real.exp (((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  rw [hneg_eq]
  have hrew : 4 * (2 * (Real.exp (((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8))⁻¹) *
        (((4 * d ^ 2 * p : ℕ) : ℝ) + 1) =
      (8 * (((4 * d ^ 2 * p : ℕ) : ℝ) + 1)) /
        Real.exp (((d : ℝ) / (p : ℝ)) * (1 / (k : ℝ)) ^ 2 / 8) := by ring
  rw [hrew]
  exact (div_le_one hpos_e).mpr hexp_ge

/-- **First LLL Coloring:** For a `2d`-regular graph with balanced orientation `dir`, there exists
`c : W → ZMod p` such that every vertex has at most `m` out-neighbors and at most `m` in-neighbors
of each color `r : ZMod p`. -/
lemma exists_balanced_zmod_coloring {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (dir : W → W → Prop)
    (hor : ∀ u v, (dir u v ∨ dir v u) ↔ H.Adj u v)
    {d k p : ℕ} (hk : 528 ≤ k) (hdk1 : k ^ 12 ≤ d) (hdk2 : d < (k + 1) ^ 12)
    (hp : p.Prime) (hpk2 : p ≤ 2 * k ^ 8)
    (hreg : ∀ v, H.degree v = 2 * d)
    (hout_deg : ∀ v, ({u : W | dir v u}).ncard = d)
    (hin_deg : ∀ v, ({u : W | dir u v}).ncard = d) :
    let m : ℕ := ⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊
    ∃ c : W → ZMod p,
      ∀ (v : W) (r : ZMod p),
        ({u : W | dir v u ∧ c u = r}).ncard ≤ m ∧
        ({u : W | dir u v ∧ c u = r}).ncard ≤ m := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nonempty (ZMod p) := ⟨0⟩
  intro m
  let δ : ℝ := 1 / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hk_pos]
    exact_mod_cast (by omega : 1 ≤ k)
  let μ : ℝ := (d : ℝ) / (p : ℝ)
  let outN : W → Finset W := fun v => Finset.univ.filter (dir v ·)
  let inN : W → Finset W := fun v => Finset.univ.filter (dir · v)
  have houtN_card : ∀ v, (outN v).card = d := fun v => by
    rw [← ncard_setOf_eq_card_filter]; exact hout_deg v
  have hinN_card : ∀ v, (inN v).card = d := fun v => by
    rw [← ncard_setOf_eq_card_filter]; exact hin_deg v
  let Bad : (W × ZMod p) → (W → ZMod p) → Prop := fun vr c =>
    m < (outN vr.1 |>.filter fun u => c u = vr.2).card ∨
    m < (inN vr.1 |>.filter fun u => c u = vr.2).card
  let supp : (W × ZMod p) → Finset W := fun vr => H.neighborFinset vr.1
  have hdep : ∀ vr, DependsOn (supp vr) (Bad vr) := by
    intro ⟨v, r⟩ c₁ c₂ hEq
    have hout_eq : (outN v).filter (fun u => c₁ u = r) = (outN v).filter (fun u => c₂ u = r) := by
      apply Finset.filter_congr
      intro u hu
      have huv : H.Adj v u := (hor v u).mp (Or.inl (Finset.mem_filter.mp hu).2)
      rw [hEq u ((H.mem_neighborFinset v u).mpr huv)]
    have hin_eq : (inN v).filter (fun u => c₁ u = r) = (inN v).filter (fun u => c₂ u = r) := by
      apply Finset.filter_congr
      intro u hu
      have huv : H.Adj v u := H.adj_symm ((hor u v).mp (Or.inl (Finset.mem_filter.mp hu).2))
      rw [hEq u ((H.mem_neighborFinset v u).mpr huv)]
    simp [Bad, hout_eq, hin_eq]
  have hprob_bd : ∀ vr, uprob (Bad vr) ≤ 2 * Real.exp (-μ * δ ^ 2 / 8) := by
    intro ⟨v, r⟩
    have h1 : uprob (fun c : W → ZMod p => m < ((outN v).filter fun u => c u = r).card) ≤
        Real.exp (-μ * δ ^ 2 / 8) := by
      simpa [ZMod.card, m, μ, δ] using
        uprob_filter_card_gt_floor_le (outN v) r (houtN_card v) hδ0 hδ1
    have h2 : uprob (fun c : W → ZMod p => m < ((inN v).filter fun u => c u = r).card) ≤
        Real.exp (-μ * δ ^ 2 / 8) := by
      simpa [ZMod.card, m, μ, δ] using
        uprob_filter_card_gt_floor_le (inN v) r (hinN_card v) hδ0 hδ1
    exact (uprob_union_le _ _).trans (by linarith)
  have hD_bd : ∀ vr : W × ZMod p,
      ({ur : W × ZMod p | ur ≠ vr ∧ ¬ Disjoint (supp vr) (supp ur)}).ncard ≤ 4 * d ^ 2 * p := by
    intro vr
    have h := card_neighbor_overlap_pairs_le H hreg vr
    rwa [ZMod.card] at h
  have hlll_cond : 4 * (2 * Real.exp (-μ * δ ^ 2 / 8)) * (((4 * d ^ 2 * p : ℕ) : ℝ) + 1) ≤ 1 :=
    first_lll_numeric_cond hk hdk1 hdk2 hp.pos hpk2
  obtain ⟨c, hc⟩ := symmetric_lll Bad supp hdep (4 * d ^ 2 * p) (2 * Real.exp (-μ * δ ^ 2 / 8))
    hD_bd hprob_bd hlll_cond
  refine ⟨c, fun v r => ?_⟩
  have hnot := hc (v, r)
  simp only [Bad, not_or, not_lt] at hnot
  rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
  have hout_eq : (Finset.univ.filter fun u => dir v u ∧ c u = r) =
      (outN v).filter (fun u => c u = r) := by
    ext u; simp [outN]
  have hin_eq : (Finset.univ.filter fun u => dir u v ∧ c u = r) =
      (inN v).filter (fun u => c u = r) := by
    ext u; simp [inN]
  rw [hout_eq, hin_eq]
  exact hnot

/-- Upper bound `m ≤ 4 * k ^ 4` for Alon's per-color degree cap `m = ⌊(1 + 1 / k) * (d / p)⌋₊`. -/
lemma alon_m_le_four_mul_pow4 {d k p : ℕ} (hk : 100 ≤ k) (hdk2 : d < (k + 1) ^ 12)
    (hp1_nat : 1 ≤ p) (hpk1 : k ^ 8 < p) :
    (⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊ : ℝ) ≤ 4 * (k : ℝ) ^ 4 := by
  have hk_r : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_lo : (k : ℝ) ^ 8 ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hpk1)
  have hd_hi : (d : ℝ) ≤ 2 * (k : ℝ) ^ 12 :=
    (by exact_mod_cast (le_of_lt hdk2) : (d : ℝ) ≤ ((k : ℝ) + 1) ^ 12).trans
      (add_one_pow12_le_two_mul hk)
  have h1 : 1 + 1 / (k : ℝ) ≤ 2 := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
    linarith
  have h2 : (d : ℝ) / (p : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    rw [div_le_iff₀ hp_pos]
    calc
      (d : ℝ) ≤ 2 * (k : ℝ) ^ 12 := hd_hi
      _ = 2 * (k : ℝ) ^ 4 * (k : ℝ) ^ 8 := by ring
      _ ≤ 2 * (k : ℝ) ^ 4 * (p : ℝ) := mul_le_mul_of_nonneg_left hp_lo (by positivity)
  calc
    (⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊ : ℝ)
        ≤ (1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ)) := Nat.floor_le (by positivity)
    _ ≤ 2 * (2 * (k : ℝ) ^ 4) := mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 4 * (k : ℝ) ^ 4 := by ring

/-- Arithmetic verification of Alon's Second LLL condition `16 * (4 * (p + 1) * m + 1) ≤ p ^ 2`. -/
lemma alon_second_lll_numeric {d k p : ℕ} (hk_528 : 528 ≤ k) (hdk2 : d < (k + 1) ^ 12)
    (hp1_nat : 1 ≤ p) (hpk1 : k ^ 8 < p) :
    let m : ℕ := ⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊
    16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) ≤ (p : ℝ) ^ 2 := by
  intro m
  have hk_r : (528 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_528
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_lo : (k : ℝ) ^ 8 ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hpk1)
  have hm_le_4k4 : (m : ℝ) ≤ 4 * (k : ℝ) ^ 4 :=
    alon_m_le_four_mul_pow4 (by omega) hdk2 hp1_nat hpk1
  have h528_le : (528 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1_r
    have hmul : (528 : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) ^ 3 :=
      mul_le_mul hk_r hk3 (by norm_num) (by positivity)
    linarith [show (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 by ring]
  have h1_le_k4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1_r
  have h1_le_pk4 : (1 : ℝ) ≤ (p : ℝ) * (k : ℝ) ^ 4 := by
    simpa using mul_le_mul hp1 h1_le_k4 (by norm_num) hp_pos.le
  have h4pm : 4 * ((p : ℝ) + 1) * (m : ℝ) ≤ 4 * (2 * (p : ℝ)) * (4 * (k : ℝ) ^ 4) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h4p : 4 * ((p : ℝ) + 1) ≤ 4 * (2 * (p : ℝ)) := by linarith
    exact mul_le_mul h4p hm_le_4k4 hm_nn (by positivity)
  calc
    16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1)
        ≤ 16 * (4 * (2 * (p : ℝ)) * (4 * (k : ℝ) ^ 4) + (p : ℝ) * (k : ℝ) ^ 4) := by linarith
    _ = (528 * (k : ℝ) ^ 4) * (p : ℝ) := by ring
    _ ≤ ((k : ℝ) ^ 4 * (k : ℝ) ^ 4) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h528_le (by positivity)) hp_pos.le
    _ = (k : ℝ) ^ 8 * (p : ℝ) := by ring
    _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hp_lo hp_pos.le
    _ = (p : ℝ) ^ 2 := by ring

/-- Bounding Alon's total linear-forest count `(p - 1) * (m + 1) + (4 * m + 1)` by
`(1 + 3 / k) * d`. -/
lemma alon_forest_count_le_d {d k p : ℕ} (hk_528 : 528 ≤ k) (hdk1 : k ^ 12 ≤ d)
    (hdk2 : d < (k + 1) ^ 12) (hp1_nat : 1 ≤ p) (hpk1 : k ^ 8 < p) (hpk2 : p ≤ 2 * k ^ 8) :
    let m : ℕ := ⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊
    (((p - 1) * (m + 1) + (2 * (2 * m) + 1) : ℕ) : ℝ) ≤ (1 + 3 / (k : ℝ)) * (d : ℝ) := by
  intro m
  have hk_r : (528 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_528
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_hi : (p : ℝ) ≤ 2 * (k : ℝ) ^ 8 := by exact_mod_cast hpk2
  have hd_lo : (k : ℝ) ^ 12 ≤ (d : ℝ) := by exact_mod_cast hdk1
  have hm_le_real : (m : ℝ) ≤ (1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ)) :=
    Nat.floor_le (by positivity)
  have hm_le_4k4 : (m : ℝ) ≤ 4 * (k : ℝ) ^ 4 :=
    alon_m_le_four_mul_pow4 (by omega) hdk2 hp1_nat hpk1
  have hstep1 : (((p - 1) * (m + 1) + (2 * (2 * m) + 1) : ℕ) : ℝ) ≤
      (p : ℝ) * (m : ℝ) + (p : ℝ) + 4 * (m : ℝ) + 1 := by
    have hnat : (p - 1) * (m + 1) + (2 * (2 * m) + 1) ≤ p * m + p + 4 * m + 1 := by
      have hle : (p - 1) * (m + 1) ≤ p * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.sub_le p 1)
      linarith
    exact_mod_cast hnat
  have hpm : (p : ℝ) * (m : ℝ) ≤ (d : ℝ) + (d : ℝ) / (k : ℝ) := by
    have hrw : (p : ℝ) * ((1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))) = (d : ℝ) + (d : ℝ) / (k : ℝ) := by
      calc
        (p : ℝ) * ((1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ)))
            = (1 + 1 / (k : ℝ)) * ((p : ℝ) * ((d : ℝ) / (p : ℝ))) := by ring
        _ = (1 + 1 / (k : ℝ)) * (d : ℝ) := by rw [mul_div_cancel₀ _ (ne_of_gt hp_pos)]
        _ = (d : ℝ) + (d : ℝ) / (k : ℝ) := by ring
    calc
      (p : ℝ) * (m : ℝ) ≤ (p : ℝ) * ((1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hm_le_real hp_pos.le
      _ = (d : ℝ) + (d : ℝ) / (k : ℝ) := hrw
  have hp_small : (p : ℝ) ≤ (d : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h2_le_k3 : (2 : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1_r
      have hmul : (2 : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul (by linarith) hk2 (by norm_num) (by positivity)
      linarith [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
    calc
      (p : ℝ) * (k : ℝ) ≤ (2 * (k : ℝ) ^ 8) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hp_hi hk_pos.le
      _ = 2 * (k : ℝ) ^ 9 := by ring
      _ ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 9 := mul_le_mul_of_nonneg_right h2_le_k3 (by positivity)
      _ = (k : ℝ) ^ 12 := by ring
      _ ≤ (d : ℝ) := hd_lo
  have h4m1_small : 4 * (m : ℝ) + 1 ≤ (d : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h17_le : (17 : ℝ) ≤ (k : ℝ) ^ 7 := by
      have hk6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1_r
      have hmul : (17 : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) ^ 6 :=
        mul_le_mul (by linarith) hk6 (by norm_num) (by positivity)
      linarith [show (k : ℝ) * (k : ℝ) ^ 6 = (k : ℝ) ^ 7 by ring]
    have h1_le_k4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1_r
    calc
      (4 * (m : ℝ) + 1) * (k : ℝ)
          ≤ (4 * (4 * (k : ℝ) ^ 4) + (k : ℝ) ^ 4) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
      _ = 17 * (k : ℝ) ^ 5 := by ring
      _ ≤ (k : ℝ) ^ 7 * (k : ℝ) ^ 5 := mul_le_mul_of_nonneg_right h17_le (by positivity)
      _ = (k : ℝ) ^ 12 := by ring
      _ ≤ (d : ℝ) := hd_lo
  have hrw : (d : ℝ) + (d : ℝ) / (k : ℝ) + (d : ℝ) / (k : ℝ) + (d : ℝ) / (k : ℝ) =
      (1 + 3 / (k : ℝ)) * (d : ℝ) := by ring
  linarith

/-- Converting `(1 + 3 / k) * d` into Alon's asymptotic bound `(1 / 2 + ε) * Δ`. -/
lemma alon_d_bound_le_delta {ε : ℝ} (hε : 0 < ε) {Δ d k : ℕ}
    (h2d_le : 2 * d ≤ Δ + 1) (hk_528 : 528 ≤ k) (hk_eps : 6 / ε < (k : ℝ))
    (hdk1 : k ^ 12 ≤ d) :
    (1 + 3 / (k : ℝ)) * (d : ℝ) ≤ (1 / 2 + ε) * (Δ : ℝ) := by
  have hk_r : (528 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_528
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_le_Δ : (d : ℝ) ≤ ((Δ : ℝ) + 1) / 2 := by
    have h2d_r : 2 * (d : ℝ) ≤ (Δ : ℝ) + 1 := by exact_mod_cast h2d_le
    linarith
  have hΔ_ge_2k : 2 * (k : ℝ) ≤ (Δ : ℝ) := by
    have hk2 : 2 * k ≤ k ^ 2 := by
      have : 2 ≤ k := by omega
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := (sq k).symm
    have hpow : k ^ 2 ≤ k ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_nat : 2 * k ≤ Δ := by omega
    exact_mod_cast hle_nat
  have hconst : (1 + 3 / (k : ℝ)) / 2 ≤ (Δ : ℝ) / (2 * (k : ℝ)) := by
    have hleft : (1 + 3 / (k : ℝ)) / 2 ≤ 1 := by
      have : 3 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
      linarith
    have hright : 1 ≤ (Δ : ℝ) / (2 * (k : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact hΔ_ge_2k
    exact hleft.trans hright
  have h2k_le_eps : 2 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have hmul := mul_lt_mul_of_pos_right hk_eps hε
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  calc
    (1 + 3 / (k : ℝ)) * (d : ℝ)
        ≤ (1 + 3 / (k : ℝ)) * (((Δ : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left hd_le_Δ (by positivity)
    _ = (1 / 2 + 3 / (2 * (k : ℝ))) * (Δ : ℝ) + (1 + 3 / (k : ℝ)) / 2 := by ring
    _ ≤ (1 / 2 + 3 / (2 * (k : ℝ))) * (Δ : ℝ) + (Δ : ℝ) / (2 * (k : ℝ)) := by linarith
    _ = (1 / 2 + 2 / (k : ℝ)) * (Δ : ℝ) := by ring
    _ ≤ (1 / 2 + ε) * (Δ : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hΔ_nn
        linarith

/-- Pure arithmetic verification for Alon's Second LLL condition and final linear-forest count,
factored into a small context for fast elaboration. -/
lemma alon_numeric_bounds {ε : ℝ} (hε : 0 < ε) {Δ d k p : ℕ}
    (h2d_le : 2 * d ≤ Δ + 1) (hk_528 : 528 ≤ k) (hk_eps : 6 / ε < (k : ℝ))
    (hdk1 : k ^ 12 ≤ d) (hdk2 : d < (k + 1) ^ 12)
    (hp1_nat : 1 ≤ p) (hpk1 : k ^ 8 < p) (hpk2 : p ≤ 2 * k ^ 8) :
    let m : ℕ := ⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊
    16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) ≤ (p : ℝ) ^ 2 ∧
    (((p - 1) * (m + 1) + (2 * (2 * m) + 1) : ℕ) : ℝ) ≤ (1 / 2 + ε) * (Δ : ℝ) :=
  ⟨alon_second_lll_numeric hk_528 hdk2 hp1_nat hpk1,
    (alon_forest_count_le_d hk_528 hdk1 hdk2 hp1_nat hpk1 hpk2).trans
      (alon_d_bound_le_delta hε h2d_le hk_528 hk_eps hdk1)⟩

/-- Given a coloring `c : W → α` where every vertex has at most `m` out- and `m` in-neighbors of
each color, the monochromatic edges of `H` are covered by `2 * (2 * m) + 1` matchings (hence linear
forests). -/
lemma exists_mono_matching_cover {W α : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (dir : W → W → Prop)
    (hor : ∀ u v, (dir u v ∨ dir v u) ↔ H.Adj u v)
    (c : W → α) (m : ℕ)
    (hc : ∀ (v : W) (r : α),
      ({u : W | dir v u ∧ c u = r}).ncard ≤ m ∧ ({u : W | dir u v ∧ c u = r}).ncard ≤ m) :
    ∃ D₀ : Fin (2 * (2 * m) + 1) → SimpleGraph W,
      (∀ s, IsLinearForest (D₀ s)) ∧ ∀ u v, H.Adj u v → c u = c v → ∃ s, (D₀ s).Adj u v := by
  classical
  let H₀ : SimpleGraph W :=
    { Adj := fun u v => H.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨H.adj_symm h1, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => H.irrefl h1⟩ }
  have hH₀_deg : ∀ v : W, H₀.degree v ≤ 2 * m := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : H₀.neighborFinset v ⊆
        (Finset.univ.filter fun u => dir v u ∧ c u = c v) ∪
        (Finset.univ.filter fun u => dir u v ∧ c u = c v) := by
      intro u hu
      obtain ⟨hvu, hceq⟩ := (H₀.mem_neighborFinset v u).mp hu
      rw [Finset.mem_union]
      rcases (hor v u).mpr hvu with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1, hceq.symm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2, hceq.symm⟩)
    calc
      (H₀.neighborFinset v).card
          ≤ ((Finset.univ.filter fun u => dir v u ∧ c u = c v) ∪
              (Finset.univ.filter fun u => dir u v ∧ c u = c v)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun u => dir v u ∧ c u = c v).card +
            (Finset.univ.filter fun u => dir u v ∧ c u = c v).card := Finset.card_union_le _ _
      _ = ({u : W | dir v u ∧ c u = c v}).ncard + ({u : W | dir u v ∧ c u = c v}).ncard := by
            rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
      _ ≤ m + m := Nat.add_le_add (hc v (c v)).1 (hc v (c v)).2
      _ = 2 * m := by omega
  obtain ⟨D₀, hD₀_lf, hD₀_cov⟩ := exists_matching_cover_of_degree_le H₀ (2 * m) hH₀_deg
  exact ⟨D₀, hD₀_lf, fun u v huv hceq => hD₀_cov u v ⟨huv, hceq⟩⟩

/-- Decomposing the directed edges of nonzero color shift `c v - c u = i` in `ZMod p` into
`m + 1` linear forests via Hall splitting and Second-LLL cycle breaking. -/
lemma exists_shift_piece_cover {W : Type} [Fintype W] [DecidableEq W]
    (dir : W → W → Prop) (hanti : ∀ u v, dir u v → ¬ dir v u)
    {p m : ℕ} (hp : p.Prime) (c : W → ZMod p)
    (hc : ∀ (v : W) (r : ZMod p),
      ({u : W | dir v u ∧ c u = r}).ncard ≤ m ∧ ({u : W | dir u v ∧ c u = r}).ncard ≤ m)
    (hlll2_cond : 16 * (4 * ((p : ℝ) + 1) * (m : ℝ) + 1) ≤ (p : ℝ) ^ 2)
    {i : ZMod p} (hi : i ≠ 0) :
    ∃ L : Fin (m + 1) → SimpleGraph W,
      (∀ t, IsLinearForest (L t)) ∧
      ∀ u v, dir u v ∧ c v - c u = i → ∃ t, (L t).Adj u v := by
  let D_i : W → W → Prop := fun u v => dir u v ∧ c v - c u = i
  have hL_i : ∀ u, ({v : W | D_i u v}).ncard ≤ m := by
    intro u
    have heq : {v : W | D_i u v} = {v : W | dir u v ∧ c v = c u + i} := by
      ext v
      simp only [Set.mem_ofPred_eq, D_i]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, eq_add_of_sub_eq' h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, sub_eq_of_eq_add' h2⟩⟩
    rw [heq]
    exact (hc u (c u + i)).1
  have hR_i : ∀ v, ({u : W | D_i u v}).ncard ≤ m := by
    intro v
    have heq : {u : W | D_i u v} = {u : W | dir u v ∧ c u = c v - i} := by
      ext u
      simp only [Set.mem_ofPred_eq, D_i]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← h2]; ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2]; ring⟩
    rw [heq]
    exact (hc v (c v - i)).2
  obtain ⟨F_i, hFsub, hFcov, hFout, hFin⟩ := split_bounded_digraph D_i m hL_i hR_i
  have hFirrefl : ∀ j u, ¬ F_i j u u := fun j u h => by
    have h1 : dir u u := (hFsub j u u h).1
    exact hanti u u h1 h1
  have hFcol : ∀ j u v, F_i j u v → c v - c u = i := fun j u v h => (hFsub j u v h).2
  obtain ⟨L, hL_lf, hL_cov⟩ :=
    decompose_high_girth_piece hp hi F_i hFirrefl hFout hFin hFcol hlll2_cond
  refine ⟨L, hL_lf, fun u v huv => ?_⟩
  obtain ⟨j, hj⟩ := hFcov u v huv
  exact hL_cov j u v hj

/-- Combining a linear-forest cover of monochromatic edges (`c u = c v`) and covers for every
nonzero shift `i : {i : ZMod p // i ≠ 0}` into a single linear-forest cover of `H`. -/
lemma combine_zmod_linear_forest_covers {W : Type*}
    (H : SimpleGraph W) (dir : W → W → Prop)
    (hor : ∀ u v, (dir u v ∨ dir v u) ↔ H.Adj u v)
    {p m : ℕ} [NeZero p] (c : W → ZMod p)
    (D₀ : Fin (2 * (2 * m) + 1) → SimpleGraph W)
    (hD₀_lf : ∀ s, IsLinearForest (D₀ s))
    (hD₀_cov : ∀ u v, H.Adj u v → c u = c v → ∃ s, (D₀ s).Adj u v)
    (L_nz : {i : ZMod p // i ≠ 0} → Fin (m + 1) → SimpleGraph W)
    (hL_nz_lf : ∀ i t, IsLinearForest (L_nz i t))
    (hL_nz_cov : ∀ i u v, dir u v ∧ c v - c u = i.1 → ∃ t, (L_nz i t).Adj u v) :
    ∃ AllLF : Fin ((p - 1) * (m + 1) + (2 * (2 * m) + 1)) → SimpleGraph W,
      (∀ idx, IsLinearForest (AllLF idx)) ∧
      ∀ u v, H.Adj u v → ∃ idx, (AllLF idx).Adj u v := by
  let NZ := { i : ZMod p // i ≠ 0 }
  have hNZ_card : Fintype.card NZ = p - 1 := by
    have heq : (Finset.univ.filter fun i : ZMod p => i ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext i; simp
    rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  let eNZ : Fin (p - 1) ≃ NZ := (Fintype.equivFinOfCardEq hNZ_card).symm
  let total : ℕ := (p - 1) * (m + 1) + (2 * (2 * m) + 1)
  let eTot : Fin total ≃ (Fin (p - 1) × Fin (m + 1)) ⊕ Fin (2 * (2 * m) + 1) :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  let AllLF : Fin total → SimpleGraph W := fun idx =>
    match eTot idx with
    | Sum.inl ⟨a, t⟩ => L_nz (eNZ a) t
    | Sum.inr s => D₀ s
  refine ⟨AllLF, fun idx => ?_, fun u v huv => ?_⟩
  · dsimp [AllLF]
    cases eTot idx with
    | inl p' => exact hL_nz_lf (eNZ p'.1) p'.2
    | inr s => exact hD₀_lf s
  · by_cases hceq : c u = c v
    · obtain ⟨s, hs⟩ := hD₀_cov u v huv hceq
      refine ⟨eTot.symm (Sum.inr s), ?_⟩
      simpa [AllLF] using hs
    · rcases (hor u v).mpr huv with hdir | hdir
      · have hi : c v - c u ≠ 0 := sub_ne_zero.mpr (Ne.symm hceq)
        obtain ⟨t, ht⟩ := hL_nz_cov ⟨c v - c u, hi⟩ u v ⟨hdir, rfl⟩
        let a : Fin (p - 1) := eNZ.symm ⟨c v - c u, hi⟩
        refine ⟨eTot.symm (Sum.inl (a, t)), ?_⟩
        simpa [AllLF, a] using ht
      · have hi : c u - c v ≠ 0 := sub_ne_zero.mpr hceq
        obtain ⟨t, ht⟩ := hL_nz_cov ⟨c u - c v, hi⟩ v u ⟨hdir, rfl⟩
        let a : Fin (p - 1) := eNZ.symm ⟨c u - c v, hi⟩
        refine ⟨eTot.symm (Sum.inl (a, t)), ?_⟩
        simpa [AllLF, a] using (L_nz ⟨c u - c v, hi⟩ t).adj_symm ht

/--
**Alon (1988): the linear arboricity conjecture holds asymptotically.**

For every `ε > 0` there is a `Δ₀` such that every graph of maximum degree `Δ ≥ Δ₀` has linear
arboricity at most `(1 / 2 + ε) Δ`.

*Reference:* [Al88].
-/
theorem linear_arboricity_conjecture.variants.alon (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∀ [DecidableRel G.Adj], G.maxDegree ≤ Δ →
        (linearArboricity G : ℝ) ≤ (1 / 2 + ε) * Δ := by
  let K : ℕ := max 528 (⌈6 / ε⌉₊ + 1)
  refine ⟨2 * K ^ 12, fun Δ hΔ V _ G _ hmax => ?_⟩
  classical
  let d : ℕ := (Δ + 1) / 2
  have hΔ_le_2d : Δ ≤ 2 * d := by dsimp [d]; omega
  have h2d_le : 2 * d ≤ Δ + 1 := Nat.mul_div_le (Δ + 1) 2
  have hK_ge_528 : 528 ≤ K := le_max_left _ _
  have hK_ge_eps : 6 / ε < (K : ℝ) := by
    have h1 : ⌈6 / ε⌉₊ + 1 ≤ K := le_max_right _ _
    have h2 : 6 / ε ≤ (⌈6 / ε⌉₊ : ℝ) := Nat.le_ceil (6 / ε)
    have h3 : (⌈6 / ε⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  have hd_ge_K12 : K ^ 12 ≤ d := by dsimp [d]; omega
  have hd_ge_1 : 1 ≤ d := le_trans (Nat.one_le_pow 12 K (by omega)) hd_ge_K12
  have hdeg_le : ∀ v : V, G.degree v ≤ 2 * d := fun v =>
    (G.degree_le_maxDegree v).trans (hmax.trans hΔ_le_2d)
  obtain ⟨W, hWfin, H, hHdec, f, hfinj, hHreg⟩ := exists_regular_embedding G (2 * d) hdeg_le
  obtain ⟨dir, hanti, hor, hout_deg, hin_deg⟩ := exists_d_regular_orientation H d hHreg
  obtain ⟨k, _, hdk1, hdk2⟩ := exists_pow12_bracket hd_ge_1
  have hk_ge_K : K ≤ k := by
    by_contra hlt
    have hle : k + 1 ≤ K := by omega
    have h1 : (k + 1) ^ 12 ≤ K ^ 12 := Nat.pow_le_pow_left hle 12
    omega
  have hk_528 : 528 ≤ k := hK_ge_528.trans hk_ge_K
  have hk_eps : 6 / ε < (k : ℝ) := lt_of_lt_of_le hK_ge_eps (by exact_mod_cast hk_ge_K)
  have hk8_ne : k ^ 8 ≠ 0 := by positivity
  obtain ⟨p, hp, hpk1, hpk2⟩ := Nat.exists_prime_lt_and_le_two_mul (k ^ 8) hk8_ne
  have : NeZero p := ⟨hp.ne_zero⟩
  let m : ℕ := ⌊(1 + 1 / (k : ℝ)) * ((d : ℝ) / (p : ℝ))⌋₊
  obtain ⟨c, hc⟩ := exists_balanced_zmod_coloring H dir hor hk_528 hdk1 hdk2 hp hpk2
    hHreg hout_deg hin_deg
  obtain ⟨D₀, hD₀_lf, hD₀_cov⟩ := exists_mono_matching_cover H dir hor c m hc
  obtain ⟨hlll2_cond, htot_real⟩ :=
    alon_numeric_bounds hε h2d_le hk_528 hk_eps hdk1 hdk2 hp.one_le hpk1 hpk2
  have hpiece : ∀ i : { i : ZMod p // i ≠ 0 }, ∃ L : Fin (m + 1) → SimpleGraph W,
      (∀ t, IsLinearForest (L t)) ∧
      (∀ u v, dir u v ∧ c v - c u = i.1 → ∃ t, (L t).Adj u v) :=
    fun ⟨_, hi⟩ => exists_shift_piece_cover dir hanti hp c hc hlll2_cond hi
  choose L_nz hL_nz_lf hL_nz_cov using hpiece
  obtain ⟨AllLF, hAll_lf, hAll_cov⟩ :=
    combine_zmod_linear_forest_covers H dir hor c D₀ hD₀_lf hD₀_cov L_nz hL_nz_lf hL_nz_cov
  have hla_le : linearArboricity G ≤ (p - 1) * (m + 1) + (2 * (2 * m) + 1) :=
    linearArboricity_le_of_hom f hfinj AllLF hAll_lf hAll_cov
  exact (by exact_mod_cast hla_le :
    (linearArboricity G : ℝ) ≤ (((p - 1) * (m + 1) + (2 * (2 * m) + 1) : ℕ) : ℝ)).trans htot_real

end MainTheorem

end LinearArboricityConjecture
