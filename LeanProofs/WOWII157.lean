/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import LeanProofs.Defs

/-!
# Written on the Wall II: Conjecture 157

Kernel-verified proof of WOWII Conjecture 157 (E. DeLaViña): for every connected
nonempty finite simple graph `G`,
`f₁(G) + √(2 * max { |E(R(v))| : v a center of G }) ≤ Ls(G)`.

Proof outline (BFS spanning tree rooted at an optimal center):
1. Pick a center `v₀` of `G` maximizing `|E(R(v₀))|`, where `R(v₀)` is the set of
   vertices at distance `rad(G)` from `v₀`.
2. Build a shortest-path (BFS) spanning tree `T` of `G` rooted at `v₀` by assigning
   each `w ≠ v₀` a neighbor `parent w` with `dist(v₀, parent w) + 1 = dist(v₀, w)`.
3. Every pendant vertex of `G` (`deg_G(y) = 1`) is a leaf of `T`.
4. Every vertex `x ∈ R(v₀)` has maximum distance `rad(G)` from `v₀`, so `x` has no
   children in `T` and is also a leaf of `T`.
5. Let `A = { x ∈ R(v₀) | deg_G(x) ≥ 2 }`. Then `pendantVertices G` and `A` are disjoint
   subsets of the leaves of `T`.
6. Every edge in `E(R(v₀))` has both endpoints in `A` (each endpoint also has its BFS
   parent outside `R(v₀)`), so `2 |E(R(v₀))| ≤ |A|²`, hence `√(2 |E(R(v₀))|) ≤ |A|`.
7. Therefore `f₁(G) + √(2 |E(R(v₀))|) ≤ |pendantVertices G| + |A| ≤ |leaves T| ≤ Ls(G)`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture157

open SimpleGraph

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Any spanning tree `T` of `G` gives a lower bound on `Ls G` via its leaf count. -/
private theorem card_leaves_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : G.Subgraph) (hspan : T.IsSpanning) (htree : T.coe.IsTree) :
    open scoped Classical in
    ((T.verts.toFinset.filter fun v => T.degree v = 1).card : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  refine le_csSup ?_ ⟨T, ⟨hspan, htree⟩, rfl⟩
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨T', -, rfl⟩
  dsimp only
  exact_mod_cast (Finset.card_le_univ _)

omit [Fintype α] [DecidableEq α] in
/-- In a connected graph, every vertex `w ≠ v₀` has a neighbor strictly closer to `v₀`. -/
private theorem exists_bfs_parent (G : SimpleGraph α) (hG : G.Connected) (v₀ : α)
    {w : α} (hne : w ≠ v₀) :
    ∃ u : α, G.Adj w u ∧ G.dist v₀ u + 1 = G.dist v₀ w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w v₀
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj rest =>
    refine ⟨u, hadj, ?_⟩
    have hdu : G.dist v₀ u ≤ rest.length := by
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le rest
    have hdw : G.dist v₀ w = rest.length + 1 := by
      rw [SimpleGraph.dist_comm, ← hp, SimpleGraph.Walk.length_cons]
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v₀ u
    have htri : G.dist v₀ w ≤ G.dist v₀ u + 1 := by
      have hle := SimpleGraph.dist_le (q.concat hadj.symm)
      rw [SimpleGraph.Walk.length_concat, hq] at hle
      exact hle
    omega

/-- Choice of BFS parent for each vertex relative to root `v₀`. -/
private noncomputable def bfsParent (G : SimpleGraph α) (hG : G.Connected) (v₀ w : α) : α :=
  open scoped Classical in
  if hw : w ≠ v₀ then (exists_bfs_parent G hG v₀ hw).choose else v₀

omit [Fintype α] in
private theorem bfsParent_adj (G : SimpleGraph α) (hG : G.Connected) (v₀ : α)
    {w : α} (hw : w ≠ v₀) : G.Adj w (bfsParent G hG v₀ w) := by
  classical
  simpa [bfsParent, hw] using (exists_bfs_parent G hG v₀ hw).choose_spec.1

omit [Fintype α] in
private theorem bfsParent_dist (G : SimpleGraph α) (hG : G.Connected) (v₀ : α)
    {w : α} (hw : w ≠ v₀) : G.dist v₀ (bfsParent G hG v₀ w) + 1 = G.dist v₀ w := by
  classical
  simpa [bfsParent, hw] using (exists_bfs_parent G hG v₀ hw).choose_spec.2

/-- The BFS spanning subgraph rooted at `v₀`: connect each `w ≠ v₀` to `bfsParent w`. -/
private noncomputable def bfsSubgraph (G : SimpleGraph α) (hG : G.Connected) (v₀ : α) :
    G.Subgraph where
  verts := Set.univ
  Adj x y := (x ≠ v₀ ∧ bfsParent G hG v₀ x = y) ∨ (y ≠ v₀ ∧ bfsParent G hG v₀ y = x)
  adj_sub := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact bfsParent_adj G hG v₀ hx
    · exact (bfsParent_adj G hG v₀ hy).symm
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

omit [Fintype α] in
private theorem bfsSubgraph_isSpanning (G : SimpleGraph α) (hG : G.Connected) (v₀ : α) :
    (bfsSubgraph G hG v₀).IsSpanning :=
  fun _ => Set.mem_univ _

omit [Fintype α] in
private theorem bfsSubgraph_connected (G : SimpleGraph α) (hG : G.Connected) (v₀ : α) :
    (bfsSubgraph G hG v₀).coe.Connected := by
  let T := bfsSubgraph G hG v₀
  have hreach : ∀ d : ℕ, ∀ x : α, G.dist v₀ x = d →
      T.coe.Reachable ⟨v₀, Set.mem_univ v₀⟩ ⟨x, Set.mem_univ x⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hdx
      by_cases hxv : x = v₀
      · subst hxv; exact SimpleGraph.Reachable.refl _
      · have hpd := bfsParent_dist G hG v₀ hxv
        have hlt : G.dist v₀ (bfsParent G hG v₀ x) < d := by omega
        have hr := ih _ hlt (bfsParent G hG v₀ x) rfl
        have hadj : T.coe.Adj ⟨bfsParent G hG v₀ x, Set.mem_univ _⟩ ⟨x, Set.mem_univ _⟩ :=
          Or.inr ⟨hxv, rfl⟩
        exact hr.trans hadj.reachable
  have : Nonempty T.verts := ⟨⟨v₀, Set.mem_univ v₀⟩⟩
  exact SimpleGraph.Connected.mk fun a b =>
    (hreach _ a.1 rfl).symm.trans (hreach _ b.1 rfl)

omit [DecidableEq α] in
/-- Every BFS spanning subgraph is acyclic, hence a tree. -/
private theorem bfsSubgraph_isTree (G : SimpleGraph α) (hG : G.Connected) (v₀ : α) :
    (bfsSubgraph G hG v₀).coe.IsTree := by
  classical
  let T := bfsSubgraph G hG v₀
  refine ⟨bfsSubgraph_connected G hG v₀, ?_⟩
  intro v c hc
  -- Pick a vertex `x` on the cycle maximizing `G.dist v₀ x.1`.
  have hsupp_ne : c.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun z : T.verts => G.dist v₀ z.1) hsupp_ne
  have hx_supp : x ∈ c.support := List.mem_toFinset.mp hx_mem
  -- Rotate the cycle so it starts and ends at `x`.
  let c' := c.rotate x hx_supp
  have hc' : c'.IsCycle := hc.rotate hx_supp
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  have hnodup : c'.edges.Nodup := hc'.edges_nodup
  -- Any `T`-neighbor `y` of `x` with `dist v₀ y ≤ dist v₀ x` must be `bfsParent x`.
  have neighbor_eq_parent : ∀ {y : T.verts}, T.coe.Adj x y →
      G.dist v₀ y.1 ≤ G.dist v₀ x.1 → y.1 = bfsParent G hG v₀ x.1 := by
    intro y hadj hle
    rcases hadj with ⟨_, hpx⟩ | ⟨hy, hpy⟩
    · exact hpx.symm
    · have := bfsParent_dist G hG v₀ hy
      rw [hpy] at this
      omega
  -- Compare the first edge `s(x, y₁)` and the last edge `s(y₂, x)` of `c'`.
  cases hce : c' with
  | nil =>
    rw [hce, SimpleGraph.Walk.length_nil] at hlen3
    omega
  | @cons _ y₁ _ h1 rest =>
    cases hrev : c'.reverse with
    | nil =>
      have hlenr : c'.reverse.length = c'.length := SimpleGraph.Walk.length_reverse c'
      rw [hrev, SimpleGraph.Walk.length_nil] at hlenr
      omega
    | @cons _ y₂ _ h2 rest2 =>
      have hy₁_mem : y₁ ∈ c.support.toFinset := by
        have hm : y₁ ∈ c'.support := by
          rw [hce, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x rest.start_mem_support
        exact List.mem_toFinset.mpr ((c.mem_support_rotate_iff x hx_supp).mp hm)
      have hy₂_mem : y₂ ∈ c.support.toFinset := by
        have hm : y₂ ∈ c'.reverse.support := by
          rw [hrev, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem x rest2.start_mem_support
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
        exact List.mem_toFinset.mpr ((c.mem_support_rotate_iff x hx_supp).mp hm)
      have hy₁_eq : y₁.1 = bfsParent G hG v₀ x.1 :=
        neighbor_eq_parent h1 (hx_max y₁ hy₁_mem)
      have hy₂_eq : y₂.1 = bfsParent G hG v₀ x.1 :=
        neighbor_eq_parent h2 (hx_max y₂ hy₂_mem)
      have hy_eq : y₁ = y₂ := Subtype.ext (hy₁_eq.trans hy₂_eq.symm)
      -- First edge `s(x, y₁)` equals last edge `s(x, y₂)` of `c'.edges`, violating `Nodup`.
      have hedg1 : c'.edges = s(x, y₁) :: rest.edges := by
        rw [hce, SimpleGraph.Walk.edges_cons]
      have hedg2 : c'.edges.reverse = s(x, y₂) :: rest2.edges := by
        rw [← SimpleGraph.Walk.edges_reverse, hrev, SimpleGraph.Walk.edges_cons]
      have hrest_ne : rest.edges ≠ [] := by
        intro hnil
        have hrl : rest.length = 0 := by
          have := SimpleGraph.Walk.length_edges rest
          rw [hnil, List.length_nil] at this
          exact this.symm
        rw [hce, SimpleGraph.Walk.length_cons, hrl] at hlen3
        omega
      have hlast : c'.edges.getLast (by rw [hedg1]; exact List.cons_ne_nil _ _) = s(x, y₂) := by
        have hhead := congrArg List.head? hedg2
        rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil (by rw [hedg1]; exact List.cons_ne_nil _ _)] at hhead
        exact Option.some.inj hhead
      have hmem_rest : s(x, y₁) ∈ rest.edges := by
        have hgl_mem : c'.edges.getLast (by rw [hedg1]; exact List.cons_ne_nil _ _) ∈ rest.edges := by
          have h1' : (s(x, y₁) :: rest.edges).getLast (List.cons_ne_nil _ _) =
              rest.edges.getLast hrest_ne := List.getLast_cons hrest_ne
          have h2' : c'.edges.getLast (by rw [hedg1]; exact List.cons_ne_nil _ _) =
              rest.edges.getLast hrest_ne := by
            simp only [hedg1]
            exact List.getLast_cons hrest_ne
          rw [h2']
          exact List.getLast_mem hrest_ne
        rw [hlast, ← hy_eq] at hgl_mem
        exact hgl_mem
      rw [hedg1, List.nodup_cons] at hnodup
      exact hnodup.1 hmem_rest

omit [DecidableEq α] in
/-- Every pendant vertex (`G.degree y = 1`) is a leaf of any spanning tree of `G` when `|V| ≥ 2`. -/
private theorem pendant_degree_eq_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : G.Subgraph) (hspan : T.IsSpanning) (hconn : T.coe.Connected)
    {y : α} (hy : y ∈ pendantVertices G) :
    open scoped Classical in T.degree y = 1 := by
  classical
  have hdegG : G.degree y = 1 := (Finset.mem_filter.mp hy).2
  have hle : T.degree y ≤ G.degree y := by
    rw [SimpleGraph.Subgraph.degree, ← Set.toFinset_card, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro z hz
    rw [Set.mem_toFinset] at hz
    rw [SimpleGraph.mem_neighborFinset]
    exact T.adj_sub hz
  have hpos : 1 ≤ T.degree y := by
    obtain ⟨w, hwy⟩ := exists_ne y
    obtain ⟨p⟩ := hconn ⟨y, hspan y⟩ ⟨w, hspan w⟩
    cases p with
    | nil => exact absurd rfl hwy.symm
    | @cons _ u _ hadj _ =>
      rw [SimpleGraph.Subgraph.degree, ← Set.toFinset_card]
      exact Finset.one_le_card.mpr ⟨u.1, Set.mem_toFinset.mpr hadj⟩
  omega

omit [Fintype α] [DecidableEq α] in
/-- In a connected nontrivial graph, every vertex at distance `G.radius` from a center `v₀`
    has strictly positive distance from `v₀`. -/
private theorem dist_pos_of_eq_radius [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) {v₀ : α} (hv₀ : G.eccent v₀ = G.radius)
    {x : α} (hx : (G.dist v₀ x : ℕ∞) = G.radius) :
    0 < G.dist v₀ x := by
  obtain ⟨w, hw⟩ := exists_ne v₀
  have hw_pos : 0 < G.dist v₀ w := (hG.preconnected v₀ w).pos_dist_of_ne hw.symm
  have hw_le : (G.dist v₀ w : ℕ∞) ≤ G.radius := by
    rw [← hv₀, (hG.preconnected v₀ w).coe_dist_eq_edist]
    exact SimpleGraph.edist_le_eccent
  rw [← hx] at hw_le
  have hw_nat : G.dist v₀ w ≤ G.dist v₀ x := Nat.cast_le.mp hw_le
  omega

/-- Every vertex at distance `G.radius` from a center `v₀` has no children in `bfsSubgraph`,
    hence has degree 1 in `bfsSubgraph` whenever `|V| ≥ 2`. -/
private theorem radius_vertex_bfs_degree_eq_one [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) {v₀ : α} (hv₀ : G.eccent v₀ = G.radius)
    {x : α} (hx : (G.dist v₀ x : ℕ∞) = G.radius) :
    open scoped Classical in (bfsSubgraph G hG v₀).degree x = 1 := by
  classical
  have hrad_pos : 0 < G.dist v₀ x := dist_pos_of_eq_radius G hG hv₀ hx
  have hx_ne : x ≠ v₀ := by
    intro heq
    rw [heq, SimpleGraph.dist_self] at hrad_pos
    omega
  have hnb : ((bfsSubgraph G hG v₀).neighborSet x).toFinset = {bfsParent G hG v₀ x} := by
    ext z
    simp only [Set.mem_toFinset, SimpleGraph.Subgraph.mem_neighborSet, Finset.mem_singleton]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hz, hpz⟩)
      · rfl
      · have hdist_z := bfsParent_dist G hG v₀ hz
        rw [hpz] at hdist_z
        have hz_le : (G.dist v₀ z : ℕ∞) ≤ G.radius := by
          rw [← hv₀, (hG.preconnected v₀ z).coe_dist_eq_edist]
          exact SimpleGraph.edist_le_eccent
        rw [← hx] at hz_le
        have hz_nat : G.dist v₀ z ≤ G.dist v₀ x := Nat.cast_le.mp hz_le
        omega
    · rintro rfl
      exact Or.inl ⟨hx_ne, rfl⟩
  rw [SimpleGraph.Subgraph.degree, ← Set.toFinset_card, hnb, Finset.card_singleton]

/-- Twice the number of internal edges on a vertex subset `A` is at most `|A|²`. -/
private theorem two_mul_internalEdges_le_sq (G : SimpleGraph α) [DecidableRel G.Adj]
    (A : Finset α) : 2 * (internalEdges G A).card ≤ A.card ^ 2 := by
  classical
  let H : SimpleGraph A := G.induce (A : Set α)
  -- Map each edge of `internalEdges G A` injectively into `H.edgeFinset`.
  have hcard_le : (internalEdges G A).card ≤ H.edgeFinset.card := by
    let f : Sym2 A → Sym2 α := Sym2.map Subtype.val
    have hsub : internalEdges G A ⊆ H.edgeFinset.image f := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, heA⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
        have hu : u ∈ A := heA (by simp)
        have hv : v ∈ A := heA (by simp)
        refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact hadj
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hsum_le : ∑ v : A, H.degree v ≤ A.card ^ 2 := by
    calc
      ∑ v : A, H.degree v ≤ ∑ _v : A, Fintype.card A := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact Finset.card_le_univ _
      _ = Fintype.card A * Fintype.card A := by simp [Finset.sum_const, smul_eq_mul]
      _ = A.card ^ 2 := by simp [Fintype.card_coe, sq]
  omega

end Helpers

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
Proof of Written on the Wall II Conjecture 157:
for every connected nonempty finite simple graph `G`,
`f₁(G) + √(2 * max { |E(R(v))| : v a center of G }) ≤ Ls(G)`.
-/
theorem conjecture157 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  classical
  dsimp only
  set R : α → Finset α := fun v => Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
  set centers := Finset.univ.filter fun v : α => G.eccent v = G.radius
  set maxE := centers.sup fun v => (internalEdges G (R v)).card
  -- Case 1: 1-vertex graph (`Subsingleton α`), where both `pendantVertices` and `internalEdges` are empty.
  by_cases hsub : Subsingleton α
  · have hpend : pendantVertices G = ∅ := by
      ext v
      simp only [pendantVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have hnb : G.neighborFinset v = ∅ := by
        ext w
        simp [Subsingleton.elim w v]
      unfold SimpleGraph.degree
      rw [hnb, Finset.card_empty]
      omega
    have hmaxE : maxE = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun v _ => ?_
      have hemp : internalEdges G (R v) = ∅ := by
        ext e
        simp only [internalEdges, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heG _
        induction e using Sym2.ind with
        | _ a b => exact (SimpleGraph.mem_edgeFinset.mp heG).ne (Subsingleton.elim a b)
      rw [hemp, Finset.card_empty]
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    have hLs0 : (0 : ℝ) ≤ Ls G := by
      have hle := card_leaves_le_Ls G (bfsSubgraph G h v₀)
        (bfsSubgraph_isSpanning G h v₀) (bfsSubgraph_isTree G h v₀)
      linarith [Nat.cast_nonneg (α := ℝ) ((bfsSubgraph G h v₀).verts.toFinset.filter
        fun v => (bfsSubgraph G h v₀).degree v = 1).card]
    rw [hpend, Finset.card_empty, hmaxE]
    simpa using hLs0
  -- Case 2: `|V| ≥ 2` (`Nontrivial α`). Pick a center `v₀` achieving `maxE` and form its BFS tree.
  · have : Nontrivial α := not_subsingleton_iff_nontrivial.mp hsub
    have hcenters_ne : centers.Nonempty := by
      obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨v₀, hv₀_mem, hmax_eq⟩ :=
      Finset.exists_mem_eq_sup centers hcenters_ne (fun v => (internalEdges G (R v)).card)
    have hv₀ : G.eccent v₀ = G.radius := (Finset.mem_filter.mp hv₀_mem).2
    let T := bfsSubgraph G h v₀
    let A := (R v₀).filter fun x => 2 ≤ G.degree x
    -- Every edge in `E(R(v₀))` has both endpoints in `A` (each also has its BFS parent outside `R(v₀)`).
    have hE_sub : internalEdges G (R v₀) ⊆ internalEdges G A := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, heR⟩
      refine Finset.mem_filter.mpr ⟨heG, ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
        have hxR : x ∈ R v₀ := heR (by simp)
        have hyR : y ∈ R v₀ := heR (by simp)
        have deg_ge2 : ∀ {a b : α}, a ∈ R v₀ → b ∈ R v₀ → G.Adj a b → 2 ≤ G.degree a := by
          intro a b haR hbR hab
          have ha_rad : (G.dist v₀ a : ℕ∞) = G.radius := (Finset.mem_filter.mp haR).2
          have hb_rad : (G.dist v₀ b : ℕ∞) = G.radius := (Finset.mem_filter.mp hbR).2
          have ha_pos : 0 < G.dist v₀ a := dist_pos_of_eq_radius G h hv₀ ha_rad
          have ha_ne : a ≠ v₀ := fun heq => by rw [heq, SimpleGraph.dist_self] at ha_pos; omega
          have hpa_adj : G.Adj a (bfsParent G h v₀ a) := bfsParent_adj G h v₀ ha_ne
          have hpa_dist := bfsParent_dist G h v₀ ha_ne
          have hpa_ne_b : bfsParent G h v₀ a ≠ b := by
            intro heq
            have hda_eq_db : G.dist v₀ a = G.dist v₀ b := Nat.cast_injective (ha_rad.trans hb_rad.symm)
            rw [heq, ← hda_eq_db] at hpa_dist
            omega
          have hpair : ({bfsParent G h v₀ a, b} : Finset α) ⊆ G.neighborFinset a := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact hpa_adj
            · exact hab
          have h2 : ({bfsParent G h v₀ a, b} : Finset α).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hpa_ne_b]), Finset.card_singleton]
          calc
            2 = ({bfsParent G h v₀ a, b} : Finset α).card := h2.symm
            _ ≤ (G.neighborFinset a).card := Finset.card_le_card hpair
            _ = G.degree a := rfl
        intro z hz
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hxR, deg_ge2 hxR hyR hadj⟩
        · exact Finset.mem_filter.mpr ⟨hyR, deg_ge2 hyR hxR hadj.symm⟩
    -- Hence `2 * maxE ≤ A.card²`, so `√(2 * maxE) ≤ A.card`.
    have h2maxE : 2 * maxE ≤ A.card ^ 2 := by
      have h1 : maxE = (internalEdges G (R v₀)).card := hmax_eq
      have h2 : (internalEdges G (R v₀)).card ≤ (internalEdges G A).card := Finset.card_le_card hE_sub
      have h3 := two_mul_internalEdges_le_sq G A
      omega
    have hsqrt : Real.sqrt (2 * (maxE : ℝ)) ≤ (A.card : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast h2maxE
    -- Both `pendantVertices G` and `A` are disjoint subsets of the leaves of `T`.
    have hdisj : Disjoint (pendantVertices G) A := by
      rw [Finset.disjoint_left]
      intro x hxP hxA
      have h1 : G.degree x = 1 := (Finset.mem_filter.mp hxP).2
      have h2 : 2 ≤ G.degree x := (Finset.mem_filter.mp hxA).2
      omega
    have hsub_leaves : pendantVertices G ∪ A ⊆ T.verts.toFinset.filter fun v => T.degree v = 1 := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Set.mem_toFinset.mpr (Set.mem_univ x), ?_⟩
      rcases Finset.mem_union.mp hx with hxP | hxA
      · exact pendant_degree_eq_one G T (bfsSubgraph_isSpanning G h v₀)
          (bfsSubgraph_connected G h v₀) hxP
      · have hxR : x ∈ R v₀ := (Finset.mem_filter.mp hxA).1
        exact radius_vertex_bfs_degree_eq_one G h hv₀ (Finset.mem_filter.mp hxR).2
    have hcard_leaves : (pendantVertices G).card + A.card ≤
        (T.verts.toFinset.filter fun v => T.degree v = 1).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub_leaves
    have hLs := card_leaves_le_Ls G T (bfsSubgraph_isSpanning G h v₀) (bfsSubgraph_isTree G h v₀)
    have hcard_r : ((pendantVertices G).card : ℝ) + (A.card : ℝ) ≤
        ((T.verts.toFinset.filter fun v => T.degree v = 1).card : ℝ) := by
      exact_mod_cast hcard_leaves
    linarith

end WrittenOnTheWallII.GraphConjecture157
