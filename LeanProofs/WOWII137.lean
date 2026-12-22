/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import LeanProofs.Defs

/-!
# Written on the Wall II: Conjecture 137

Kernel-verified proof of WOWII Conjecture 137 (E. DeLaViña): for every connected
nontrivial finite simple graph `G`,
`(4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path`.

Proof outline:
1. Every nontrivial graph has `1 ≤ Gᶜ.pathCoverNumber`, and every connected nontrivial
   graph has an edge, so `2 ≤ G.path`.
2. If `2 ≤ Gᶜ.pathCoverNumber`, then `4 / Gᶜ.pathCoverNumber ≤ 2 ≤ G.path`.
3. If `Gᶜ.pathCoverNumber = 1`, then a single path covers `Gᶜ`, so `Gᶜ` is connected.
4. By Seinsche's theorem (1974), any finite nontrivial graph `G` with both `G` and `Gᶜ`
   connected contains an induced `P₄`, giving `4 ≤ G.path` and `4 / 1 ≤ G.path`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture137

open SimpleGraph

section Helpers

universe u
variable {β : Type u} [Fintype β] [DecidableEq β]

/-- An induced path `l` certifies that `G.path` is at least `l.length`. -/
private theorem length_le_path_of_isInducedPath (G : SimpleGraph β) {l : List β}
    (hl : G.isInducedPath l) : l.length ≤ G.path := by
  classical
  unfold SimpleGraph.path
  set S := (Finset.univ.filter fun s : Finset β =>
    ∃ l' : List β, l'.toFinset = s ∧ G.isInducedPath l').image Finset.card
  have himg : l.length ∈ S := by
    rw [← List.toFinset_card_of_nodup hl.1]
    exact Finset.mem_image_of_mem Finset.card
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, rfl, hl⟩)
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨l.length, himg⟩
  have hle := Finset.le_max himg
  rw [hm] at hle
  change l.length ≤ Option.getD S.max 0
  rw [hm]
  exact WithBot.coe_le_coe.mp hle

/-- The trivial partition into singletons is always a path cover. -/
private theorem isPathCover_singletons (G : SimpleGraph β) :
    G.IsPathCover (Finset.univ.image fun v : β => ({v} : Finset β)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 hs1 s2 hs2 hne
    rcases Finset.mem_image.mp hs1 with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨v, -, rfl⟩
    exact Finset.disjoint_singleton.mpr fun h => hne (by rw [h])
  · intro v _
    exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v),
      Finset.mem_singleton_self v⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, -, rfl⟩
    exact ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- Every finite graph admits a path cover realizing `G.pathCoverNumber`. -/
private theorem exists_min_pathCover (G : SimpleGraph β) :
    ∃ P : Finset (Finset β), P.card = G.pathCoverNumber ∧ G.IsPathCover P := by
  have hne : { k | ∃ P : Finset (Finset β), P.card = k ∧ G.IsPathCover P }.Nonempty :=
    ⟨_, _, rfl, isPathCover_singletons G⟩
  exact Nat.sInf_mem hne

/-- In a connected nontrivial graph, every vertex has a neighbor. -/
private theorem exists_neighbor_of_connected {γ : Type*} [Nontrivial γ] {G : SimpleGraph γ}
    (hG : G.Connected) (u : γ) : ∃ w : γ, G.Adj u w := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- A nonempty graph cannot be covered by zero paths. -/
private theorem one_le_pathCoverNumber [Nonempty β] (G : SimpleGraph β) :
    1 ≤ G.pathCoverNumber := by
  obtain ⟨P, hcard, hcov⟩ := exists_min_pathCover G
  by_contra hlt
  have hPempty : P = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨v⟩ := (inferInstance : Nonempty β)
  have hv := hcov.2.1 (Finset.mem_univ v)
  simp [hPempty] at hv

/-- Any connected nontrivial graph has an edge, hence an induced path on 2 vertices. -/
private theorem two_le_path [Nontrivial β] (G : SimpleGraph β) (hG : G.Connected) :
    2 ≤ G.path := by
  obtain ⟨u⟩ := (inferInstance : Nonempty β)
  obtain ⟨w, hadj⟩ := exists_neighbor_of_connected hG u
  have h2 : G.isInducedPath [u, w] := by
    refine ⟨by simp [hadj.ne], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hadj, hadj.symm]
  exact length_le_path_of_isInducedPath G h2

/-- If a single path covers all vertices of `G`, then `G` is connected. -/
private theorem connected_of_pathCoverNumber_eq_one [Nonempty β] (G : SimpleGraph β)
    (h1 : G.pathCoverNumber = 1) : G.Connected := by
  obtain ⟨P, hcard, hcov⟩ := exists_min_pathCover G
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h1)
  obtain ⟨u, _, p, -, hs⟩ := hcov.2.2 s (Finset.mem_singleton_self s)
  have hreach_u : ∀ x : β, G.Reachable u x := fun x => by
    have hx : x ∈ s := by simpa using hcov.2.1 (Finset.mem_univ x)
    rw [hs, List.mem_toFinset] at hx
    exact ⟨p.takeUntil x hx⟩
  exact SimpleGraph.Connected.mk fun x y => (hreach_u x).symm.trans (hreach_u y)

omit [Fintype β] [DecidableEq β] in
/-- A walk avoiding `x₀` induces reachability in `G - x₀`. -/
private theorem induce_reachable_of_walk_avoiding {G : SimpleGraph β} {x₀ : β} :
    ∀ {u v : β} (p : G.Walk u v) (hu : u ≠ x₀) (hv : v ≠ x₀),
      x₀ ∉ p.support → (G.induce {z : β | z ≠ x₀}).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | u, _, .nil, hu, _, _ => SimpleGraph.Reachable.refl (⟨u, hu⟩ : {z : β | z ≠ x₀})
  | u, v, .cons (v := w) hadj rest, hu, hv, havoid => by
    have hw : w ≠ x₀ := fun h => havoid (List.mem_cons_of_mem u (h ▸ rest.start_mem_support))
    have hrest : x₀ ∉ rest.support := fun h => havoid (List.mem_cons_of_mem u h)
    have hstep : (G.induce {z : β | z ≠ x₀}).Adj ⟨u, hu⟩ ⟨w, hw⟩ := hadj
    exact hstep.reachable.trans (induce_reachable_of_walk_avoiding rest hw hv hrest)

omit [Fintype β] [DecidableEq β] in
/-- Before a walk starting at `u ≠ x₀` first hits `x₀`, it reaches some neighbor of `x₀`
    while staying inside `K - x₀`. -/
private theorem exists_pre_hit_avoiding {K : SimpleGraph β} {x₀ : β} :
    ∀ {u v : β} (p : K.Walk u v) (hu : u ≠ x₀), x₀ ∈ p.support →
      ∃ w : {z : β | z ≠ x₀}, (K.induce {z : β | z ≠ x₀}).Reachable ⟨u, hu⟩ w ∧ K.Adj w.1 x₀
  | _, _, .nil, hu, hmem => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact absurd hmem.symm hu
  | u, _, .cons (v := w) hadj rest, hu, hmem => by
    by_cases hwx : w = x₀
    · subst hwx
      exact ⟨⟨u, hu⟩, SimpleGraph.Reachable.refl _, hadj⟩
    · have hmem' : x₀ ∈ rest.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        exact hmem.resolve_left hu.symm
      obtain ⟨t, ht_reach, ht_adj⟩ := exists_pre_hit_avoiding rest hwx hmem'
      have hstep : (K.induce {z : β | z ≠ x₀}).Adj ⟨u, hu⟩ ⟨w, hwx⟩ := hadj
      exact ⟨t, hstep.reachable.trans ht_reach, ht_adj⟩

/-- Along any walk from a vertex satisfying `P` to one violating `P`, some edge crosses
    from `P` to `¬P`. -/
private theorem exists_edge_crossing {γ : Type*} {K : SimpleGraph γ} (P : γ → Prop) :
    ∀ {u v : γ} (_p : K.Walk u v), P u → ¬ P v →
      ∃ a b : γ, K.Reachable u a ∧ K.Adj a b ∧ P a ∧ ¬ P b
  | _, _, .nil, hPu, hPv => absurd hPu hPv
  | u, _, .cons (v := w) hadj rest, hPu, hPv => by
    by_cases hPw : P w
    · obtain ⟨a, b, hra, hab, hPa, hPb⟩ := exists_edge_crossing P rest hPw hPv
      exact ⟨a, b, hadj.reachable.trans hra, hab, hPa, hPb⟩
    · exact ⟨u, w, SimpleGraph.Reachable.refl u, hadj, hPu, hPw⟩

private theorem walk_pos_length_of_ne {γ : Type*} {G : SimpleGraph γ} {a b : γ}
    (q : G.Walk a b) (hab : a ≠ b) : 0 < q.length := by
  cases q with
  | nil => exact absurd rfl hab
  | cons _ _ => simp

/-- Every connected graph on at least 2 vertices has a non-cut-vertex `x₀` (a vertex of
    maximum distance from a root `r`), so `G - x₀` remains connected. -/
private theorem exists_noncut_vertex (G : SimpleGraph β) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card β) :
    ∃ x₀ : β, (G.induce {z : β | z ≠ x₀}).Connected := by
  have : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r⟩ := (inferInstance : Nonempty β)
  obtain ⟨x₀, -, hx₀_max⟩ := Finset.exists_max_image Finset.univ (G.dist r) Finset.univ_nonempty
  have hx₀_ne_r : x₀ ≠ r := by
    obtain ⟨y, hy⟩ := exists_ne r
    have hpos : 0 < G.dist r y := (hG.preconnected r y).pos_dist_of_ne hy.symm
    have hle : G.dist r y ≤ G.dist r x₀ := hx₀_max y (Finset.mem_univ y)
    intro heq
    rw [heq, SimpleGraph.dist_self] at hle
    omega
  refine ⟨x₀, ?_⟩
  have : Nonempty {z : β | z ≠ x₀} := ⟨⟨r, hx₀_ne_r.symm⟩⟩
  have hreach_r : ∀ y : {z : β | z ≠ x₀},
      (G.induce {z : β | z ≠ x₀}).Reachable ⟨r, hx₀_ne_r.symm⟩ y := fun y => by
    obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist r y.1
    have havoid : x₀ ∉ p.support := by
      intro hmem
      have hsplit : (p.takeUntil x₀ hmem).length + (p.dropUntil x₀ hmem).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hdrop_pos : 0 < (p.dropUntil x₀ hmem).length :=
        walk_pos_length_of_ne (p.dropUntil x₀ hmem) y.2.symm
      have hdist_le : G.dist r x₀ ≤ (p.takeUntil x₀ hmem).length := SimpleGraph.dist_le _
      have hmax : G.dist r y.1 ≤ G.dist r x₀ := hx₀_max y.1 (Finset.mem_univ y.1)
      omega
    exact induce_reachable_of_walk_avoiding p hx₀_ne_r.symm y.2 havoid
  exact SimpleGraph.Connected.mk fun a b => (hreach_r a).symm.trans (hreach_r b)

/-- A graph with both `G` and `Gᶜ` connected cannot have only 2 vertices, so `3 ≤ card γ`. -/
private theorem three_le_card_of_connected_and_compl {γ : Type u} [Fintype γ] [DecidableEq γ]
    (G : SimpleGraph γ) (h2 : 2 ≤ Fintype.card γ) (hG : G.Connected) (hGc : Gᶜ.Connected) :
    3 ≤ Fintype.card γ := by
  have : Nontrivial γ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := (inferInstance : Nonempty γ)
  obtain ⟨w, hadj⟩ := exists_neighbor_of_connected hG u
  obtain ⟨t, hadjc⟩ := exists_neighbor_of_connected hGc u
  have htw : t ≠ w := fun h => hadjc.2 (h ▸ hadj)
  have h3 : ({u, w, t} : Finset γ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [htw.symm]
    · simp [hadj.ne, hadjc.ne]
  calc
    3 = ({u, w, t} : Finset γ).card := h3.symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card γ := Finset.card_univ

/-- Taking complements commutes with inducing a subgraph: `(G.induce S)ᶜ = Gᶜ.induce S`. -/
private theorem compl_induce_eq {γ : Type u} (G : SimpleGraph γ) (S : Set γ) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp [SimpleGraph.compl_adj]

/-- Seinsche's Theorem (1974): if both a finite nontrivial simple graph `G` and its
    complement `Gᶜ` are connected, then `G` contains an induced `P₄`. -/
private theorem exists_induced_P4 :
    ∀ n : ℕ, ∀ {γ : Type u} [Fintype γ] [DecidableEq γ] (G : SimpleGraph γ),
      Fintype.card γ = n → 2 ≤ n → G.Connected → Gᶜ.Connected →
      ∃ a b c d : γ, G.isInducedPath [a, b, c, d] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro γ _ _ G hcard hn2 hG hGc
    classical
    have h3 : 3 ≤ Fintype.card γ := three_le_card_of_connected_and_compl G (by omega) hG hGc
    -- Step 1: Delete a non-cut-vertex `x₀` so `H = G - x₀` stays connected.
    obtain ⟨x₀, hH_conn⟩ := exists_noncut_vertex G hG (by omega)
    let S : Set γ := {z : γ | z ≠ x₀}
    let H : SimpleGraph S := G.induce S
    have hScard : Fintype.card S = n - 1 := by
      have h1 := Fintype.card_subtype_compl (fun z : γ => z = x₀)
      have h2 : Fintype.card {z : γ // z = x₀} = 1 := Fintype.card_unique
      change Fintype.card {z : γ // ¬ z = x₀} = n - 1
      rw [h1, h2, hcard]
    by_cases hHc : Hᶜ.Connected
    · -- Step 2 (Case A): `Hᶜ` is also connected; apply the induction hypothesis to `H`.
      obtain ⟨a, b, c, d, hP4⟩ := ih (n - 1) (by omega) H hScard (by omega) hH_conn hHc
      refine ⟨a.1, b.1, c.1, d.1, by simpa [Subtype.ext_iff] using hP4.1, fun i j => ?_⟩
      have hij := hP4.2 i j
      fin_cases i <;> fin_cases j <;> simpa [H, SimpleGraph.induce_adj] using hij
    · -- Step 3 (Case B): `Hᶜ` is disconnected; construct an induced `P₄ = [x₀, a, c, b]`.
      have : Nontrivial γ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      -- Pick a `G`-neighbor `u ∈ S` of `x₀`, and a vertex `z ∈ S` in another `Hᶜ`-component.
      obtain ⟨u₀, hu_adj⟩ := exists_neighbor_of_connected hG x₀
      let u : S := ⟨u₀, hu_adj.ne.symm⟩
      have : Nonempty S := ⟨u⟩
      have hnot_pre : ¬ Hᶜ.Preconnected := fun hpre => hHc (SimpleGraph.Connected.mk hpre)
      unfold SimpleGraph.Preconnected at hnot_pre
      push Not at hnot_pre
      obtain ⟨p₁, p₂, hp₁₂⟩ := hnot_pre
      have ⟨z, huz⟩ : ∃ z : S, ¬ Hᶜ.Reachable u z := by
        by_cases h1 : Hᶜ.Reachable u p₁
        · exact ⟨p₂, fun h2 => hp₁₂ (h1.symm.trans h2)⟩
        · exact ⟨p₁, h1⟩
      -- Any `Gᶜ`-walk from `u` to `z` must visit `x₀` (otherwise `u` would reach `z` in `Hᶜ`).
      obtain ⟨pw⟩ := hGc u.1 z.1
      have hx₀_in_pw : x₀ ∈ pw.support := by
        by_contra havoid
        have hreach : (Gᶜ.induce S).Reachable u z :=
          induce_reachable_of_walk_avoiding pw u.2 z.2 havoid
        rw [← compl_induce_eq] at hreach
        exact huz hreach
      -- Splitting at `x₀` yields `w` (in `u`'s `Hᶜ`-component) and `c` (in `z`'s `Hᶜ`-component),
      -- both non-adjacent to `x₀` in `G`.
      obtain ⟨w, hw_ind, hw_adjc⟩ := exists_pre_hit_avoiding pw u.2 hx₀_in_pw
      have hw_reach : Hᶜ.Reachable u w := by rwa [← compl_induce_eq] at hw_ind
      have hx₀_in_rev : x₀ ∈ pw.reverse.support := by
        simpa [SimpleGraph.Walk.support_reverse] using hx₀_in_pw
      obtain ⟨c, hc_ind, hc_adjc⟩ := exists_pre_hit_avoiding pw.reverse z.2 hx₀_in_rev
      have hc_reach_z : Hᶜ.Reachable z c := by rwa [← compl_induce_eq] at hc_ind
      have huc : ¬ Hᶜ.Reachable u c := fun h => huz (h.trans hc_reach_z.symm)
      -- Walk in `Hᶜ` from `u` (`G`-adjacent to `x₀`) to `w` (not `G`-adjacent to `x₀`) to get
      -- a crossing `Hᶜ`-edge `(a, b)` with `G.Adj x₀ a` and `¬ G.Adj x₀ b`.
      obtain ⟨p_uw⟩ := hw_reach
      have hnot_x₀w : ¬ G.Adj x₀ w.1 := fun hadj => hw_adjc.2 hadj.symm
      obtain ⟨a, b, hua, hab_Hc, hxa, hnot_xb⟩ :=
        exists_edge_crossing (fun v : S => G.Adj x₀ v.1) p_uw hu_adj hnot_x₀w
      have hub : Hᶜ.Reachable u b := hua.trans hab_Hc.reachable
      -- Vertices in different `Hᶜ`-components cannot be non-adjacent in `G`, so both `a` and `b`
      -- are adjacent to `c` in `G`.
      have adj_of_not_reach {x y : S} (hxy : ¬ Hᶜ.Reachable x y) : G.Adj x.1 y.1 := by
        by_contra hnot
        have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h ▸ SimpleGraph.Reachable.refl x)
        have hstep : Hᶜ.Adj x y := by rw [compl_induce_eq]; exact ⟨hne, hnot⟩
        exact hxy hstep.reachable
      have hac : G.Adj a.1 c.1 := adj_of_not_reach fun h => huc (hua.trans h)
      have hcb : G.Adj c.1 b.1 := (adj_of_not_reach fun h => huc (hub.trans h)).symm
      have hnot_xc : ¬ G.Adj x₀ c.1 := fun hadj => hc_adjc.2 hadj.symm
      have hnot_ab : ¬ G.Adj a.1 b.1 := by rw [compl_induce_eq] at hab_Hc; exact hab_Hc.2
      have hac_ne : a ≠ c := fun h => huc (h ▸ hua)
      have hbc_ne : b ≠ c := fun h => huc (h ▸ hub)
      -- Verify `[x₀, a, c, b]` is an induced `P₄` in `G`.
      refine ⟨x₀, a.1, c.1, b.1, ?_, fun i j => ?_⟩
      · simp [a.2.symm, c.2.symm, b.2.symm, Subtype.coe_ne_coe.mpr hac_ne,
          Subtype.coe_ne_coe.mpr hab_Hc.ne, Subtype.coe_ne_coe.mpr hbc_ne.symm]
      · have hnot_cx : ¬ G.Adj c.1 x₀ := fun h => hnot_xc h.symm
        have hnot_bx : ¬ G.Adj b.1 x₀ := fun h => hnot_xb h.symm
        have hnot_ba : ¬ G.Adj b.1 a.1 := fun h => hnot_ab h.symm
        fin_cases i <;> fin_cases j <;>
          simp [hxa, hxa.symm, hac, hac.symm, hcb, hcb.symm,
            hnot_xc, hnot_cx, hnot_xb, hnot_bx, hnot_ab, hnot_ba]

end Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
Proof of Written on the Wall II Conjecture 137:
for every connected nontrivial finite simple graph `G`,
`(4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path`.
-/
theorem conjecture137 [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path := by
  have hpc1 : 1 ≤ Gᶜ.pathCoverNumber := one_le_pathCoverNumber Gᶜ
  have hp2 : 2 ≤ G.path := two_le_path G h
  by_cases heq1 : Gᶜ.pathCoverNumber = 1
  · -- Case 1: `Gᶜ` is covered by a single path, so both `G` and `Gᶜ` are connected.
    have hGc : Gᶜ.Connected := connected_of_pathCoverNumber_eq_one Gᶜ heq1
    have hcard2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    obtain ⟨a, b, c, d, hP4⟩ := exists_induced_P4 (Fintype.card α) G rfl hcard2 h hGc
    have hp4 : 4 ≤ G.path := length_le_path_of_isInducedPath G hP4
    rw [heq1]
    norm_num
    exact_mod_cast hp4
  · -- Case 2: `Gᶜ.pathCoverNumber ≥ 2`, so `4 / Gᶜ.pathCoverNumber ≤ 2 ≤ G.path`.
    have hpc2 : 2 ≤ Gᶜ.pathCoverNumber := by omega
    have hpc_pos : (0 : ℝ) < (Gᶜ.pathCoverNumber : ℝ) := by
      exact_mod_cast (by omega : 0 < Gᶜ.pathCoverNumber)
    have hpc2_r : (2 : ℝ) ≤ (Gᶜ.pathCoverNumber : ℝ) := by exact_mod_cast hpc2
    have hp2_r : (2 : ℝ) ≤ (G.path : ℝ) := by exact_mod_cast hp2
    rw [div_le_iff₀ hpc_pos]
    nlinarith

end WrittenOnTheWallII.GraphConjecture137
