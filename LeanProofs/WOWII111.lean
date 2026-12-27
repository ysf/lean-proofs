/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import LeanProofs.Defs

/-!
# Written on the Wall II: Conjecture 111

Kernel-verified proof of the open conjecture `WrittenOnTheWallII.GraphConjecture111.conjecture111`
(E. DeLaViña, Graffiti.pc): for every connected nonempty finite simple graph `G`,
`α(G) ≤ ⌈1 + |N̄(S)| * (l(G) - 1)⌉`, where `S` is the set of vertices of maximum degree in `Gᶜ`
(equivalently minimum degree `δ(G)` in `G`), `N̄(S)` is the open neighbourhood of `S` in `Gᶜ`,
and `l(G)` is the average independence number of vertex neighbourhoods.

## Proof outline
Let `n = |V(G)|`, `α = α(G)`, `d = δ(G)`, and `Δ = ∑ v, (l(v) - 1)`.
If `α ≤ 1` the bound is immediate. Assume `α ≥ 2` (so `n ≥ 3` and `d ≥ 1`), and pick a maximum
independent set `I` of size `α`. The desired inequality is equivalent to `n * (α - 2) < |N̄(S)| * Δ`.

1. **Connectivity bound (`sum_l_sub_one_ge_indep_sub_one`):**
   By strong induction on `|V(G)|`. If `|I| ≤ 1` the bound is trivial; otherwise pick `u ∉ I`
   and decompose `H = G - u` into connected components. Let `A` be the family of `k` components
   meeting `I`. Connectivity of `G` yields a neighbour `w_C ∈ C` of `u` for each `C ∈ A`,
   and distinct components have no edges between them, so `{w_C : C ∈ A}` is an independent set
   in `N(u)`, giving `l(u) ≥ k`. Applying the induction hypothesis to each induced component `H[C]`
   yields `Δ ≥ (k - 1) + ∑_{C ∈ A} (|I ∩ C| - 1) = |I| - 1`.
2. **Degree-counting bound:**
   Every `v ∈ V \ I` satisfies `l(v) ≥ |N(v) ∩ I|`, so `Δ ≥ ∑_{u ∈ I} deg(u) - (n - α)`.
   In general `Δ ≥ α(d + 1) - n`; if `S` is a clique, then `|I ∩ S| ≤ 1`, so `d + 1 ≤ n - α`
   and `Δ ≥ α(d + 2) - n - 1`.
3. **Complement neighbourhood bound:**
   If `S` is not a clique, two non-adjacent vertices `u, v ∈ S` leave at most `d` common
   neighbours, giving `|N̄(S)| ≥ n - d`. If `S` is a clique, any `v₀ ∈ S` gives `|N̄(S)| ≥ n - 1 - d`.
4. **Concave quadratic closure:**
   In both cases, `(n - d) * max(α - 1, α(d + 1) - n) > n(α - 2)` and
   `(n - 1 - d) * max(α - 1, α(d + 2) - n - 1) > n(α - 2)` hold unconditionally.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture111

open SimpleGraph Finset

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Any independent finset `A ⊆ G.neighborSet v` bounds `indepNeighborsCard G v` from below. -/
lemma card_le_indepNeighborsCard (G : SimpleGraph α) (v : α) (A : Finset α)
    (hsub : ∀ x ∈ A, G.Adj v x) (hind : G.IsIndepSet (A : Set α)) :
    A.card ≤ indepNeighborsCard G v := by
  classical
  let f : {x : α // x ∈ A} ↪ G.neighborSet v :=
    ⟨fun x => ⟨x.1, hsub x.1 x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let B : Finset (G.neighborSet v) := A.attach.map f
  have hBind : (G.induce (G.neighborSet v)).IsNIndepSet A.card B := by
    refine ⟨fun x hx y hy hne => ?_, by simp [B]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
    exact hind a.2 b.2 fun hab => hne (congrArg f (Subtype.ext hab))
  unfold indepNeighborsCard SimpleGraph.indepNum
  exact le_csSup ⟨Fintype.card (G.neighborSet v), fun _ ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    ⟨B, hBind⟩

/-- In a connected graph on at least two vertices, every vertex has a neighbor. -/
lemma exists_neighbor_of_connected (G : SimpleGraph α) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : ∃ u : α, G.Adj v u := by
  have ⟨w, hw⟩ : ∃ w : α, w ≠ v := by
    by_contra hall
    push Not at hall
    have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ => exact ⟨u, hadj⟩

/-- In a connected graph on at least two vertices, every vertex has degree at least `1`. -/
lemma one_le_degree_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : 1 ≤ G.degree v := by
  obtain ⟨u, hadj⟩ := exists_neighbor_of_connected G hG hcard v
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- In a connected graph on at least two vertices, every vertex has `indepNeighborsCard G v ≥ 1`. -/
lemma one_le_indepNeighborsCard (G : SimpleGraph α) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : 1 ≤ indepNeighborsCard G v := by
  obtain ⟨u, hadj⟩ := exists_neighbor_of_connected G hG hcard v
  simpa using card_le_indepNeighborsCard G v {u} (by simpa using hadj)
    (by simp [SimpleGraph.IsIndepSet])

/-- In a connected graph on at least two vertices, the average neighbourhood independence
number satisfies `1 ≤ l G`. -/
lemma one_le_l_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected) (hcard : 2 ≤ Fintype.card α) :
    (1 : ℝ) ≤ l G := by
  have hpos := one_le_indepNeighborsCard G hG hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold l averageIndepNeighbors indepNeighbors
  rw [one_le_div hcard_pos]
  calc (Fintype.card α : ℝ) = ∑ _v : α, (1 : ℝ) := by simp
    _ ≤ ∑ v : α, (indepNeighborsCard G v : ℝ) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast hpos v

/-- When every vertex has `indepNeighborsCard G v ≥ 1` on a nonempty finite graph `G`,
`l G - 1` equals `(∑ v, (indepNeighborsCard G v - 1)) / |V(G)|`. -/
lemma l_sub_one_eq_sum_div {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) (hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v) :
    l G - 1 = ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  unfold l averageIndepNeighbors indepNeighbors
  have hΔ_real : ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) =
      (∑ v : α, (indepNeighborsCard G v : ℝ)) - (Fintype.card α : ℝ) := by
    have hcast : ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) =
        ∑ v : α, ((indepNeighborsCard G v : ℝ) - 1) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [Nat.cast_sub (hpos v), Nat.cast_one]
    rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hΔ_real, sub_div, div_self (by positivity)]

omit [DecidableEq α] in
/-- Every finite simple graph attains its independence number on some finset. -/
lemma exists_isNIndepSet_indepNum (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsNIndepSet G.indepNum I :=
  Nat.sSup_mem
    (⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩ :
      ({k : ℕ | ∃ s : Finset α, G.IsNIndepSet k s}).Nonempty)
    ⟨Fintype.card α, fun _ ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩

omit [DecidableEq α] in
/-- Restricting to an induced subgraph cannot increase the neighbourhood independence number. -/
lemma indepNeighborsCard_induce_le (G : SimpleGraph α) (S : Set α) [Fintype S] (v : S) :
    indepNeighborsCard (G.induce S) v ≤ indepNeighborsCard G v.1 := by
  classical
  obtain ⟨B, hB⟩ := exists_isNIndepSet_indepNum ((G.induce S).induce ((G.induce S).neighborSet v))
  let f : (G.induce S).neighborSet v → α := fun x => x.1.1
  have hinj : Function.Injective f := fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
  have hcard : (B.image f).card = indepNeighborsCard (G.induce S) v := by
    rw [Finset.card_image_of_injective _ hinj, hB.card_eq]; rfl
  rw [← hcard]
  refine card_le_indepNeighborsCard G v.1 (B.image f) ?_ ?_
  · intro a ha; rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩; exact x.2
  · intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
    exact hB.isIndepSet hx hy fun hxy => hab (congrArg f hxy)

/-- For any finset `C` of vertices of `G`, summing `indepNeighborsCard (G.induce C) v - 1`
over `C` is at most the corresponding sum in `G`. -/
lemma sum_indepNeighborsCard_induce_sub_one_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) (C : Finset α) :
    ∑ v : (C : Set α), (indepNeighborsCard (G.induce (C : Set α)) v - 1) ≤
      ∑ x ∈ C, (indepNeighborsCard G x - 1) := by
  calc ∑ v : (C : Set α), (indepNeighborsCard (G.induce (C : Set α)) v - 1)
      ≤ ∑ v : (C : Set α), (indepNeighborsCard G v.1 - 1) :=
        Finset.sum_le_sum fun v _ =>
          Nat.sub_le_sub_right (indepNeighborsCard_induce_le G (C : Set α) v) 1
    _ = ∑ x ∈ C, (indepNeighborsCard G x - 1) :=
        Finset.sum_coe_sort C (fun x : α => indepNeighborsCard G x - 1)

/-- In a connected graph, any independent set of size at least `2` omits some vertex. -/
lemma exists_notMem_of_connected_of_one_lt_card {α : Type*}
    (G : SimpleGraph α) (hG : G.Connected) (I : Finset α)
    (hI : G.IsIndepSet (I : Set α)) (hI1 : 1 < I.card) :
    ∃ u : α, u ∉ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hI1
  obtain ⟨p⟩ := hG a b
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ u _ hau _ => exact ⟨u, fun hu => hI ha hu (G.ne_of_adj hau) hau⟩

/-- Deleting a single element strictly reduces the cardinality of a finite type. -/
lemma card_subtype_ne_lt {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    Fintype.card {x : α // x ≠ u} < Fintype.card α := by
  have hcard_eq : Fintype.card {x : α // x ≠ u} = (Finset.univ.erase u).card := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
  rw [hcard_eq, ← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ u)

/-- Summing a function over `{x : α // x ≠ u}` equals summing over `Finset.univ.erase u`. -/
lemma sum_subtype_ne_eq_sum_erase {α : Type*} [Fintype α] [DecidableEq α]
    (u : α) (f : α → ℕ) :
    ∑ x : {x : α // x ≠ u}, f x.1 = ∑ v ∈ Finset.univ.erase u, f v :=
  Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- In a connected graph `G`, every vertex `a ≠ u` can reach a neighbor of `u` inside the
vertex-deleted graph `G.induce {x | x ≠ u}`. -/
lemma exists_reachable_adj_of_delete {α : Type*} (G : SimpleGraph α) (hG : G.Connected)
    {u a : α} (ha : a ≠ u) :
    ∃ x : {x : α // x ≠ u}, (G.induce {x : α | x ≠ u}).Reachable ⟨a, ha⟩ x ∧ G.Adj u x.1 := by
  obtain ⟨p⟩ := hG a u
  have hwalk : ∀ {v t : α} (q : G.Walk v t), t = u → (hv : v ≠ u) →
      ∃ x : {x : α // x ≠ u}, (G.induce {x : α | x ≠ u}).Reachable ⟨v, hv⟩ x ∧ G.Adj u x.1 := by
    intro v t q
    induction q with
    | nil => intro ht hv; exact absurd ht hv
    | @cons v b _ hadj _ ihw =>
      intro ht hv
      by_cases hb : b = u
      · exact ⟨⟨v, hv⟩, SimpleGraph.Reachable.refl _, hb ▸ hadj.symm⟩
      · obtain ⟨x, hrx, hux⟩ := ihw ht hb
        have hvb : (G.induce {x : α | x ≠ u}).Adj ⟨v, hv⟩ ⟨b, hb⟩ := hadj
        exact ⟨x, hvb.reachable.trans hrx, hux⟩
  exact hwalk p rfl ha

/-- Two connected-component finsets `comp x` and `comp y` coincide whenever `H.Reachable x y`. -/
lemma component_eq_of_reachable {γ : Type*} {H : SimpleGraph γ} {comp : γ → Finset γ}
    (hcomp : ∀ x y, y ∈ comp x ↔ H.Reachable x y) {x y : γ} (hxy : H.Reachable x y) :
    comp x = comp y := by
  ext z
  rw [hcomp, hcomp]
  exact ⟨hxy.symm.trans, hxy.trans⟩

/-- Any family `A` of connected-component finsets of a graph `H` is pairwise disjoint. -/
lemma pairwiseDisjoint_components {γ : Type*} {H : SimpleGraph γ}
    {comp : γ → Finset γ} (hcomp : ∀ x y, y ∈ comp x ↔ H.Reachable x y)
    (A : Finset (Finset γ)) (hA : ∀ C ∈ A, ∃ x, C = comp x) :
    Set.PairwiseDisjoint (A : Set (Finset γ)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, rfl⟩ := hA C₁ hC₁
  obtain ⟨x₂, rfl⟩ := hA C₂ hC₂
  exact hne (component_eq_of_reachable hcomp (((hcomp x₁ z).mp hz₁).trans ((hcomp x₂ z).mp hz₂).symm))

/-- The subgraph of `H` induced on a finset `C` equal to the connected component of `x₀` is
connected. -/
lemma connected_induce_component {γ : Type*} (H : SimpleGraph γ) (x₀ : γ) (C : Finset γ)
    (hC : ∀ y, y ∈ C ↔ H.Reachable x₀ y) :
    (H.induce (C : Set γ)).Connected := by
  refine { preconnected := fun a b => ?_,
           nonempty := ⟨⟨x₀, (hC x₀).mpr (SimpleGraph.Reachable.refl x₀)⟩⟩ }
  obtain ⟨p⟩ := ((hC a.1).mp a.2).symm.trans ((hC b.1).mp b.2)
  have hlift : ∀ {y z : γ} (q : H.Walk y z) (hy : y ∈ C) (hz : z ∈ C),
      (H.induce (C : Set γ)).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
    intro y z q
    induction q with
    | nil => intro _ _; exact SimpleGraph.Reachable.refl _
    | @cons y w z hyw _ ihl =>
      intro hy hz
      have hw : w ∈ C := (hC w).mpr (((hC y).mp hy).trans hyw.reachable)
      have hadj : (H.induce (C : Set γ)).Adj ⟨y, hy⟩ ⟨w, hw⟩ := hyw
      exact hadj.reachable.trans (ihl hw hz)
  exact hlift p a.2 b.2

/-- If `G` is connected and `A` is any finset of connected components of `G - u`, then
`A.card ≤ indepNeighborsCard G u` (choosing one neighbor of `u` per component yields an
independent set inside `N(u)`). -/
lemma card_components_le_indepNeighborsCard {α : Type*} [Fintype α]
    (G : SimpleGraph α) (hG : G.Connected) (u : α)
    {comp : {x : α // x ≠ u} → Finset {x : α // x ≠ u}}
    (hcomp : ∀ x y, y ∈ comp x ↔ (G.induce {x : α | x ≠ u}).Reachable x y)
    (A : Finset (Finset {x : α // x ≠ u})) (hA : ∀ C ∈ A, ∃ x, C = comp x) :
    A.card ≤ indepNeighborsCard G u := by
  classical
  let V' := {x : α // x ≠ u}
  let H : SimpleGraph V' := G.induce {x : α | x ≠ u}
  have hA_disj : Set.PairwiseDisjoint (A : Set (Finset V')) id :=
    pairwiseDisjoint_components hcomp A hA
  have hex_adj : ∀ C ∈ A, ∃ x ∈ C, G.Adj u x.1 := by
    intro C hC
    obtain ⟨x₀, rfl⟩ := hA C hC
    obtain ⟨x, hrx, hux⟩ := exists_reachable_adj_of_delete G hG x₀.2
    exact ⟨x, (hcomp x₀ x).mpr hrx, hux⟩
  let f : {C // C ∈ A} → V' := fun C => (hex_adj C.1 C.2).choose
  have hf_mem : ∀ C : {C // C ∈ A}, f C ∈ C.1 := fun C => (hex_adj C.1 C.2).choose_spec.1
  have hf_adj : ∀ C : {C // C ∈ A}, G.Adj u (f C).1 := fun C => (hex_adj C.1 C.2).choose_spec.2
  have hf_inj : Function.Injective (fun C => (f C).1) := fun C₁ C₂ heq => by
    by_contra hne
    have hCne : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
    have hfeq := Subtype.ext heq
    exact Finset.disjoint_left.mp (hA_disj C₁.2 C₂.2 hCne) (hf_mem C₁)
      (by rw [hfeq]; exact hf_mem C₂)
  have hcard_img : (A.attach.image fun C => (f C).1).card = A.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  rw [← hcard_img]
  refine card_le_indepNeighborsCard G u (A.attach.image fun C => (f C).1) ?_ ?_
  · intro v hv; rcases Finset.mem_image.mp hv with ⟨C, _, rfl⟩; exact hf_adj C
  · intro v₁ hv₁ v₂ hv₂ hne hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨C₂, _, rfl⟩
    have hCne : C₁.1 ≠ C₂.1 := fun h => hne (congrArg (fun C => (f C).1) (Subtype.ext h))
    obtain ⟨a₁, hC₁⟩ := hA C₁.1 C₁.2
    obtain ⟨a₂, hC₂⟩ := hA C₂.1 C₂.2
    have hHadj : H.Adj (f C₁) (f C₂) := hadj
    have hr₁ : H.Reachable a₁ (f C₁) := (hcomp a₁ (f C₁)).mp (hC₁ ▸ hf_mem C₁)
    have hr₂ : H.Reachable a₂ (f C₂) := (hcomp a₂ (f C₂)).mp (hC₂ ▸ hf_mem C₂)
    exact hCne (hC₁.trans ((component_eq_of_reachable hcomp
      ((hr₁.trans hHadj.reachable).trans hr₂.symm)).trans hC₂.symm))

/-- For a partition of a finset into nonempty pairwise disjoint blocks `{f C | C ∈ A}`,
the sum of `(f C).card - 1` plus `A.card` equals `(A.biUnion f).card`. -/
lemma sum_card_sub_one_add_card_eq {γ ι : Type*} [DecidableEq γ]
    (A : Finset ι) (f : ι → Finset γ)
    (hdisj : Set.PairwiseDisjoint (A : Set ι) f)
    (hpos : ∀ C ∈ A, 1 ≤ (f C).card) :
    ∑ C ∈ A, ((f C).card - 1) + A.card = (A.biUnion f).card := by
  rw [Finset.card_biUnion hdisj, show A.card = ∑ _C ∈ A, (1 : ℕ) by simp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C hC => Nat.sub_add_cancel (hpos C hC)

/-- **Connectivity lower bound:** for every connected graph `G` and every independent set `I`,
`∑ v, (indepNeighborsCard G v - 1) ≥ |I| - 1`.
Proved by strong induction on `|V(G)|` by deleting a vertex `u ∉ I` and splitting `G - u`
into its connected components. -/
lemma sum_l_sub_one_ge_indep_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected) (I : Finset α)
    (hI : G.IsIndepSet (I : Set α)) :
    I.card - 1 ≤ ∑ v : α, (indepNeighborsCard G v - 1) := by
  suffices hmain : ∀ n : ℕ, ∀ {β : Type _} [Fintype β] [DecidableEq β]
      (G : SimpleGraph β), Fintype.card β = n → G.Connected →
      ∀ I : Finset β, G.IsIndepSet (I : Set β) →
      I.card - 1 ≤ ∑ v : β, (indepNeighborsCard G v - 1) from
    hmain (Fintype.card α) G rfl hG I hI
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β _ _ G hcard hG I hI
    classical
    by_cases hI1 : I.card ≤ 1
    · omega
    obtain ⟨u, huI⟩ := exists_notMem_of_connected_of_one_lt_card G hG I hI (by omega)
    let V' := {x : β // x ≠ u}
    let H : SimpleGraph V' := G.induce {x : β | x ≠ u}
    let comp (x : V') : Finset V' := Finset.univ.filter fun y => H.Reachable x y
    have hcomp : ∀ x y : V', y ∈ comp x ↔ H.Reachable x y := fun x y => by simp [comp]
    have hcomp_self : ∀ x : V', x ∈ comp x := fun x => (hcomp x x).mpr (SimpleGraph.Reachable.refl x)
    have hV'_lt : Fintype.card V' < n := hcard ▸ card_subtype_ne_lt u
    let I' : Finset V' := Finset.univ.filter fun x => x.1 ∈ I
    have hI'_card : I'.card = I.card :=
      Finset.card_bij (fun x _ => x.1) (fun _ hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, fun h => huI (h ▸ ha)⟩, by simp [I', ha], rfl⟩)
    let A : Finset (Finset V') := I'.image comp
    have hA : ∀ C ∈ A, ∃ x, C = comp x := fun C hC => by
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    have hA_disj : Set.PairwiseDisjoint (A : Set (Finset V')) id :=
      pairwiseDisjoint_components hcomp A hA
    have hlu : A.card ≤ indepNeighborsCard G u :=
      card_components_le_indepNeighborsCard G hG u hcomp A hA
    let I_of (C : Finset V') : Finset V' := C.filter fun x => x.1 ∈ I
    have hcomp_ih : ∀ C ∈ A, (I_of C).card - 1 ≤
        ∑ x ∈ C, (indepNeighborsCard G x.1 - 1) := by
      intro C hC
      obtain ⟨x₀, rfl⟩ := hA C hC
      let SC : Set V' := (comp x₀ : Set V')
      let GC : SimpleGraph SC := H.induce SC
      have hC_conn : GC.Connected := connected_induce_component H x₀ (comp x₀) (hcomp x₀)
      have hC_lt : Fintype.card SC < n :=
        lt_of_le_of_lt (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hV'_lt
      let JC : Finset SC := Finset.univ.filter fun v => v.1.1 ∈ I
      have hJC_indep : GC.IsIndepSet (JC : Set SC) := fun a ha b hb hne hadj =>
        hI (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (fun h => hne (Subtype.ext (Subtype.ext h))) hadj
      have hJC_card : JC.card = (I_of (comp x₀)).card :=
        Finset.card_bij (fun (v : SC) _ => v.1)
          (fun v hv => Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      have hstep := ih (Fintype.card SC) hC_lt GC rfl hC_conn JC hJC_indep
      calc (I_of (comp x₀)).card - 1 = JC.card - 1 := by rw [hJC_card]
        _ ≤ ∑ v : SC, (indepNeighborsCard GC v - 1) := hstep
        _ ≤ ∑ x ∈ comp x₀, (indepNeighborsCard H x - 1) := by
            dsimp only [SC, GC]
            exact sum_indepNeighborsCard_induce_sub_one_le H (comp x₀)
        _ ≤ ∑ x ∈ comp x₀, (indepNeighborsCard G x.1 - 1) :=
            Finset.sum_le_sum fun x _ =>
              Nat.sub_le_sub_right (indepNeighborsCard_induce_le G {x : β | x ≠ u} x) 1
    have hbiU : A.biUnion I_of = I' := by
      ext x; simp only [Finset.mem_biUnion, I_of, Finset.mem_filter]
      exact ⟨fun ⟨_, _, _, hxI⟩ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩,
        fun hxI' => ⟨comp x, Finset.mem_image_of_mem _ hxI', hcomp_self x, (Finset.mem_filter.mp hxI').2⟩⟩
    have hI_disj : Set.PairwiseDisjoint (A : Set (Finset V')) I_of :=
      fun _ hC₁ _ hC₂ hne =>
        (hA_disj hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hI_pos : ∀ C ∈ A, 1 ≤ (I_of C).card := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hxI', rfl⟩
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hcomp_self x, (Finset.mem_filter.mp hxI').2⟩⟩
    have hA_pos : 1 ≤ A.card := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I'.card)
      exact Finset.one_le_card.mpr ⟨comp x, Finset.mem_image_of_mem _ hx⟩
    have hsum_I_sub : ∑ C ∈ A, ((I_of C).card - 1) + A.card = I.card := by
      rw [← hI'_card, ← hbiU]
      exact sum_card_sub_one_add_card_eq A I_of hI_disj hI_pos
    have hbiU_sum : ∑ x ∈ A.biUnion id, (indepNeighborsCard G x.1 - 1) =
        ∑ C ∈ A, ∑ x ∈ C, (indepNeighborsCard G x.1 - 1) :=
      Finset.sum_biUnion hA_disj
    have hsum_le : (indepNeighborsCard G u - 1) +
        ∑ C ∈ A, ∑ x ∈ C, (indepNeighborsCard G x.1 - 1) ≤
        ∑ v : β, (indepNeighborsCard G v - 1) := by
      rw [← hbiU_sum,
          ← Finset.add_sum_erase Finset.univ (fun v => indepNeighborsCard G v - 1) (Finset.mem_univ u),
          ← sum_subtype_ne_eq_sum_erase u (fun v => indepNeighborsCard G v - 1)]
      exact Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _
    have hsum_ih := Finset.sum_le_sum hcomp_ih
    omega

/-- Degree-counting lower bound: `∑_{u ∈ I} deg(u) ≤ (n - |I|) + ∑ v, (l(v) - 1)`. -/
lemma sum_deg_le_compl_add_sum_l_sub_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v)
    (I : Finset α) (hI : G.IsIndepSet (I : Set α)) :
    ∑ u ∈ I, G.degree u ≤ (Fintype.card α - I.card) + ∑ v : α, (indepNeighborsCard G v - 1) := by
  classical
  have hcompl_card : (Finset.univ \ I).card = Fintype.card α - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hdouble : ∑ u ∈ I, G.degree u = ∑ v ∈ Finset.univ \ I, (I.filter fun u => G.Adj v u).card := by
    have hdeg_eq : ∀ u ∈ I, G.degree u = ((Finset.univ \ I).filter fun v => G.Adj u v).card := by
      intro u hu
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun huv => ⟨fun hvI => hI hu hvI (G.ne_of_adj huv) huv, huv⟩, And.right⟩
    calc ∑ u ∈ I, G.degree u
        = ∑ u ∈ I, ∑ v ∈ Finset.univ \ I, if G.Adj u v then 1 else 0 :=
          Finset.sum_congr rfl fun u hu => by rw [hdeg_eq u hu, Finset.card_filter]
      _ = ∑ v ∈ Finset.univ \ I, ∑ u ∈ I, if G.Adj v u then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]
      _ = ∑ v ∈ Finset.univ \ I, (I.filter fun u => G.Adj v u).card :=
          Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  have hle_out : ∑ v ∈ Finset.univ \ I, (I.filter fun u => G.Adj v u).card ≤
      (Finset.univ \ I).card + ∑ v ∈ Finset.univ \ I, (indepNeighborsCard G v - 1) := by
    rw [show (Finset.univ \ I).card = ∑ _v ∈ Finset.univ \ I, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hlv := card_le_indepNeighborsCard G v (I.filter fun u => G.Adj v u)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun _ hx _ hy hne => hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne)
    have := hpos v
    omega
  have hsub_sum : ∑ v ∈ Finset.univ \ I, (indepNeighborsCard G v - 1) ≤
      ∑ v : α, (indepNeighborsCard G v - 1) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

/-- Every vertex satisfies `deg_G(v) + deg_{Gᶜ}(v) = |V| - 1`. -/
lemma degree_add_compl_degree (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.degree v + Gᶜ.degree v = Fintype.card α - 1 := by
  classical
  have := G.degree_lt_card_verts v
  rw [SimpleGraph.degree_compl]; omega

/-- The maximum degree of `Gᶜ` is at most `|V(G)| - 1`. -/
lemma compl_maxDegree_le_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    Gᶜ.maxDegree ≤ Fintype.card α - 1 :=
  Gᶜ.maxDegree_le_of_forall_degree_le (Fintype.card α - 1) fun v => by
    have := degree_add_compl_degree G v
    omega

/-- Every vertex `v` satisfies `|V(G)| - 1 - Δ(Gᶜ) ≤ deg_G(v)`. -/
lemma card_sub_one_sub_compl_maxDegree_le_degree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    Fintype.card α - 1 - Gᶜ.maxDegree ≤ G.degree v := by
  have := degree_add_compl_degree G v
  have := Gᶜ.degree_le_maxDegree v
  omega

/-- Every vertex attaining maximum degree in `Gᶜ` has degree `|V(G)| - 1 - Δ(Gᶜ)` in `G`. -/
lemma degree_eq_of_compl_degree_eq_maxDegree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {v : α} (hv : Gᶜ.degree v = Gᶜ.maxDegree) :
    G.degree v = Fintype.card α - 1 - Gᶜ.maxDegree := by
  have := degree_add_compl_degree G v
  omega

/-- Every vertex not attaining maximum degree in `Gᶜ` satisfies
`(|V(G)| - 1 - Δ(Gᶜ)) + 1 ≤ deg_G(v)`. -/
lemma succ_le_degree_of_compl_degree_ne_maxDegree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {v : α} (hv : Gᶜ.degree v ≠ Gᶜ.maxDegree) :
    (Fintype.card α - 1 - Gᶜ.maxDegree) + 1 ≤ G.degree v := by
  have := degree_add_compl_degree G v
  have := Gᶜ.degree_le_maxDegree v
  have := compl_maxDegree_le_card_sub_one G
  omega

/-- Any independent set `I` containing `u` satisfies `|I| + deg_G(u) ≤ |V(G)|`
(since `N_G(u) ⊆ V \ I`). -/
lemma card_indep_add_degree_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {I : Finset α} (hI : G.IsIndepSet (I : Set α)) {u : α} (huI : u ∈ I) :
    I.card + G.degree u ≤ Fintype.card α := by
  have hle := Finset.card_le_card (s := G.neighborFinset u) (t := Finset.univ \ I) fun w hw => by
    have huw := (G.mem_neighborFinset u w).mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
      fun hwI => hI huI hwI (G.ne_of_adj huw) huw⟩
  rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ] at hle
  have hIu : I.card ≤ Fintype.card α := by simpa using I.card_le_univ
  omega

/-- An independent set `I` and a clique `S` in a simple graph intersect in at most one vertex. -/
lemma card_inter_le_one_of_indep_of_clique {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) {I S : Finset α}
    (hI : G.IsIndepSet (I : Set α)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (I ∩ S).card ≤ 1 :=
  Finset.card_le_one.mpr fun u hu v hv => by
    by_contra hne
    exact hI (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne
      (hS u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 hne)

/-- If every vertex has degree at least `d`, every vertex outside `S` has degree at least `d + 1`,
and `|I ∩ S| ≤ 1`, then `|I| * (d + 1) ≤ (∑ u ∈ I, deg_G(u)) + 1`. -/
lemma card_mul_succ_le_sum_degree_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {I S : Finset α} {d : ℕ}
    (hdeg_ge : ∀ v : α, d ≤ G.degree v)
    (hdeg_gt : ∀ v : α, v ∉ S → d + 1 ≤ G.degree v)
    (hIS : (I ∩ S).card ≤ 1) :
    I.card * (d + 1) ≤ (∑ u ∈ I, G.degree u) + 1 := by
  have hpart : ∑ u ∈ I, G.degree u =
      ∑ u ∈ I \ S, G.degree u + ∑ u ∈ I ∩ S, G.degree u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
  have h1 : (I \ S).card * (d + 1) ≤ ∑ u ∈ I \ S, G.degree u := by
    simpa using Finset.sum_le_sum fun u (hu : u ∈ I \ S) =>
      hdeg_gt u (Finset.mem_sdiff.mp hu).2
  have h2 : (I ∩ S).card * d ≤ ∑ u ∈ I ∩ S, G.degree u := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ I ∩ S) => hdeg_ge u
  have := Finset.card_sdiff_add_card_inter I S
  nlinarith

/-- Every vertex `v₀ ∈ S` contributes all `|V(G)| - 1 - deg_G(v₀)` of its complement neighbors
to the open complement neighborhood `N̄(S)`. -/
lemma card_sub_one_sub_degree_le_compl_nhbd {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} {v₀ : α} (hv₀ : v₀ ∈ S) :
    Fintype.card α - 1 - G.degree v₀ ≤
      (Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w).card := by
  have hle := Finset.card_le_card (s := Gᶜ.neighborFinset v₀)
      (t := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w) fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, v₀, hv₀, (Gᶜ.mem_neighborFinset v₀ w).mp hw⟩
  rw [Gᶜ.card_neighborFinset_eq_degree] at hle
  have := degree_add_compl_degree G v₀
  omega

/-- If `S` contains two distinct vertices `u, v` that are non-adjacent in `G`, then
`|V(G)| - deg_G(u) ≤ |N̄(S)|` (every vertex outside `N̄(S)` is a `G`-neighbor of `u`). -/
lemma card_sub_degree_le_compl_nhbd_of_not_adj {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} {u v : α} (huS : u ∈ S) (hvS : v ∈ S)
    (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v) :
    Fintype.card α - G.degree u ≤
      (Finset.univ.filter fun w => ∃ x ∈ S, Gᶜ.Adj x w).card := by
  set NS := Finset.univ.filter fun w => ∃ x ∈ S, Gᶜ.Adj x w
  have hu_NS : u ∈ NS :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hvS, huv_ne.symm, fun hvu => huv_nadj hvu.symm⟩
  have hle := Finset.card_le_card (s := Finset.univ \ NS) (t := G.neighborFinset u)
    fun w hw => by
      have hwNotNS : w ∉ NS := (Finset.mem_sdiff.mp hw).2
      have hnotc : ¬ Gᶜ.Adj u w := fun hc =>
        hwNotNS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, u, huS, hc⟩)
      rw [SimpleGraph.compl_adj] at hnotc; push Not at hnotc
      exact (G.mem_neighborFinset u w).mpr (hnotc fun heq => hwNotNS (heq ▸ hu_NS))
  rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ] at hle
  omega

/-- On a nonempty finite graph `G` where every vertex has `indepNeighborsCard G v ≥ 1`, the
strict integer inequality `|V| * (a - 2) < m * ∑ v, (l(v) - 1)` implies the ceiling bound
`a ≤ ⌈1 + m * (l G - 1)⌉`. -/
lemma int_le_ceil_of_mul_lt_sum_l_sub_one {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) (hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v)
    {a m : ℕ}
    (hstrict : (Fintype.card α : ℤ) * ((a : ℤ) - 2) <
      (m : ℤ) * ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℤ)) :
    (a : ℤ) ≤ ⌈1 + (m : ℝ) * (l G - 1)⌉ := by
  have hl_sub := l_sub_one_eq_sum_div G hpos
  have hstrict_real : (Fintype.card α : ℝ) * ((a : ℝ) - 2) <
      (m : ℝ) * ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) := by
    exact_mod_cast hstrict
  have hdiv : (a : ℝ) - 2 < (m : ℝ) * (l G - 1) := by
    rw [hl_sub, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have hlt_r : (((a : ℤ) - 1 : ℤ) : ℝ) < (⌈1 + (m : ℝ) * (l G - 1)⌉ : ℝ) := by
    push_cast; linarith [Int.le_ceil (1 + (m : ℝ) * (l G - 1))]
  have hlt_int : (a : ℤ) - 1 < ⌈1 + (m : ℝ) * (l G - 1)⌉ := Int.cast_lt.mp hlt_r
  omega

/-- Base case of Conjecture 111: if `G` is connected with `α(G) ≤ 1`, then
`(G.indepNum : ℤ) ≤ ⌈1 + |N̄(S)| * (l(G) - 1)⌉` for every `S : Finset α`. -/
lemma indepNum_le_ceil_of_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (ha1 : G.indepNum ≤ 1) (S : Finset α) :
    (G.indepNum : ℤ) ≤
      ⌈1 + ((Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w).card : ℝ) * (l G - 1)⌉ := by
  set NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
  have hr1 : (1 : ℝ) ≤ 1 + (NS.card : ℝ) * (l G - 1) := by
    by_cases hcard1 : Fintype.card α ≤ 1
    · have hNS_empty : NS = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨v, _, hvw⟩
        exact hvw.1 (Fintype.card_le_one_iff.mp hcard1 v w)
      simp [hNS_empty]
    · have hl1 : (1 : ℝ) ≤ l G := one_le_l_of_connected G h (by omega)
      linarith [mul_nonneg (Nat.cast_nonneg NS.card) (sub_nonneg.mpr hl1)]
  have hceil_r : ((1 : ℤ) : ℝ) ≤ (⌈1 + (NS.card : ℝ) * (l G - 1)⌉ : ℝ) := by
    simpa using hr1.trans (Int.le_ceil _)
  have hceil : (1 : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := Int.cast_le.mp hceil_r
  omega

/-- A concave quadratic `f(x) = -x² + b * x + c` that is strictly positive at both endpoints
of `[n₁, n₂]` is strictly positive throughout `[n₁, n₂]`. -/
lemma concave_quad_pos_on_Icc {b c n₁ n₂ n : ℤ}
    (hn₁ : n₁ ≤ n) (hn₂ : n ≤ n₂)
    (hf1 : 0 < -n₁ ^ 2 + b * n₁ + c) (hf2 : 0 < -n₂ ^ 2 + b * n₂ + c) :
    0 < -n ^ 2 + b * n + c := by
  by_cases heq : n₁ = n₂
  · subst heq; rwa [show n = n₁ by omega]
  · have hdiff : 0 < n₂ - n₁ := by omega
    have hid : (n₂ - n₁) * (-n ^ 2 + b * n + c) =
        (n₂ - n) * (-n₁ ^ 2 + b * n₁ + c) + (n - n₁) * (-n₂ ^ 2 + b * n₂ + c) +
          (n₂ - n₁) * (n - n₁) * (n₂ - n) := by ring
    have h1 : n₂ - n ≤ (n₂ - n) * (-n₁ ^ 2 + b * n₁ + c) :=
      le_mul_of_one_le_right (by omega) (by omega)
    have h2 : n - n₁ ≤ (n - n₁) * (-n₂ ^ 2 + b * n₂ + c) :=
      le_mul_of_one_le_right (by omega) (by omega)
    have h3 : 0 ≤ (n₂ - n₁) * (n - n₁) * (n₂ - n) :=
      mul_nonneg (mul_nonneg hdiff.le (by omega)) (by omega)
    nlinarith

/-- Concave-quadratic closure for Case A (non-clique `S`):
`(n - d) * Δ > n * (a - 2)` whenever `Δ ≥ max(a - 1, a(d + 1) - n)`. -/
lemma quad_case_nonclique {n a d Δ : ℤ}
    (ha : 2 ≤ a) (hd : 1 ≤ d) (hsum : a + d ≤ n)
    (h1 : a - 1 ≤ Δ) (h2 : a * (d + 1) - n ≤ Δ) :
    n * (a - 2) < (n - d) * Δ := by
  by_cases hsplit : d * (a - 1) < n
  · nlinarith
  · push Not at hsplit
    have ha3 : 3 ≤ a := by nlinarith
    have hpos := concave_quad_pos_on_Icc
      (b := a * d + d + 2) (c := -d * a * (d + 1)) (n₁ := a + d) (n₂ := d * (a - 1)) (n := n)
      hsum hsplit
      (by have : -(a + d) ^ 2 + (a * d + d + 2) * (a + d) + -d * a * (d + 1) =
            (d - 1) * a * (a - 2) + 2 * d := by ring
          nlinarith [show (0 : ℤ) ≤ (d - 1) * a by nlinarith])
      (by have : -(d * (a - 1)) ^ 2 + (a * d + d + 2) * (d * (a - 1)) + -d * a * (d + 1) =
            d * (a - 2) * (d + 1) := by ring
          nlinarith [show (0 : ℤ) < d * (a - 2) by nlinarith])
    have heq : (n - d) * (a * (d + 1) - n) - n * (a - 2) =
        -n ^ 2 + (a * d + d + 2) * n + -d * a * (d + 1) := by ring
    nlinarith [show (0 : ℤ) ≤ n - d by omega]

/-- Concave-quadratic closure for Case B (clique `S`):
`(n - 1 - d) * Δ > n * (a - 2)` whenever `Δ ≥ max(a - 1, a(d + 2) - n - 1)`. -/
lemma quad_case_clique {n a d Δ : ℤ}
    (ha : 2 ≤ a) (hd : 1 ≤ d) (hsum : a + d ≤ n)
    (h1 : a - 1 ≤ Δ) (h2 : a * (d + 2) - n - 1 ≤ Δ) :
    n * (a - 2) < (n - 1 - d) * Δ := by
  by_cases hsplit : (d + 1) * (a - 1) < n
  · nlinarith
  · push Not at hsplit
    have ha3 : 3 ≤ a := by nlinarith
    have hpos := concave_quad_pos_on_Icc
      (b := a * d + a + d + 2) (c := -(d + 1) * (a * (d + 2) - 1))
      (n₁ := a + d) (n₂ := (d + 1) * (a - 1)) (n := n)
      hsum hsplit
      (by have : -(a + d) ^ 2 + (a * d + a + d + 2) * (a + d) + -(d + 1) * (a * (d + 2) - 1) =
            d * ((a - 2) ^ 2 + (a - 1)) + 1 := by ring
          nlinarith [sq_nonneg (a - 2)])
      (by have : -((d + 1) * (a - 1)) ^ 2 + (a * d + a + d + 2) * ((d + 1) * (a - 1)) +
            -(d + 1) * (a * (d + 2) - 1) = (d + 1) ^ 2 * (a - 2) := by ring
          nlinarith [show (0 : ℤ) < (d + 1) ^ 2 by nlinarith])
    have heq : (n - 1 - d) * (a * (d + 2) - n - 1) - n * (a - 2) =
        -n ^ 2 + (a * d + a + d + 2) * n + -(d + 1) * (a * (d + 2) - 1) := by ring
    nlinarith

end Helpers

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 111](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph `G`,
`α(G) ≤ ⌈1 + |N̄(S)| * (l(G) - 1)⌉`,
where `α(G)` is the independence number, `S` is the set of vertices of maximum degree
in the complement `Gᶜ`, `N̄(S)` is the set of vertices adjacent in `Gᶜ` to a vertex of `S`,
and `l(G)` is the average over `v` of the independence number of the neighbourhood of `v`.
-/
theorem conjecture111 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  intro S NS
  by_cases ha1 : G.indepNum ≤ 1
  · exact indepNum_le_ceil_of_le_one G h ha1 S
  · -- Main case: `α(G) ≥ 2`.
    have ha2 : 2 ≤ G.indepNum := by omega
    obtain ⟨I, hI⟩ := exists_isNIndepSet_indepNum G
    have hI_card : I.card = G.indepNum := hI.card_eq
    have hI_indep : G.IsIndepSet (I : Set α) := hI.isIndepSet
    have hcard2 : 2 ≤ Fintype.card α := by have := I.card_le_univ; omega
    have hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v := one_le_indepNeighborsCard G h hcard2
    -- Set `n = |V|`, `d = δ(G)`, `Δ = ∑ v, (l(v) - 1)`.
    set n : ℕ := Fintype.card α
    set d : ℕ := n - 1 - Gᶜ.maxDegree
    set Δ : ℕ := ∑ v : α, (indepNeighborsCard G v - 1)
    -- Basic degree properties of `S` and `d`.
    obtain ⟨v₀, hv₀_max⟩ := Gᶜ.exists_maximal_degree_vertex
    have hv₀_S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_max.symm⟩
    have hdeg_ge_d : ∀ v : α, d ≤ G.degree v :=
      card_sub_one_sub_compl_maxDegree_le_degree G
    have hdeg_eq_d : ∀ v ∈ S, G.degree v = d := fun _ hv =>
      degree_eq_of_compl_degree_eq_maxDegree G (Finset.mem_filter.mp hv).2
    have hdeg_gt_d : ∀ v : α, v ∉ S → d + 1 ≤ G.degree v := fun v hv =>
      succ_le_degree_of_compl_degree_ne_maxDegree G fun heq =>
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
    have hd_pos : 1 ≤ d := by
      have hdeg_pos : 1 ≤ G.degree v₀ := one_le_degree_of_connected G h hcard2 v₀
      have := hdeg_eq_d v₀ hv₀_S; omega
    -- `α + d ≤ n` since every vertex `u ∈ I` has `N(u) ⊆ V \ I`.
    have hsum_ad : G.indepNum + d ≤ n := by
      obtain ⟨u, huI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have h1 : I.card + G.degree u ≤ n := card_indep_add_degree_le G hI_indep huI
      have h2 : d ≤ G.degree u := hdeg_ge_d u
      omega
    -- Connectivity and degree-counting lower bounds on `Δ`.
    have hΔ1 : G.indepNum - 1 ≤ Δ := by
      have := sum_l_sub_one_ge_indep_sub_one G h I hI_indep; omega
    have hdeg_count : ∑ u ∈ I, G.degree u ≤ (n - G.indepNum) + Δ := by
      have := sum_deg_le_compl_add_sum_l_sub_one G hpos I hI_indep; omega
    -- Establish the strict integer inequality `n * (α - 2) < NS.card * Δ`.
    have hstrict : (n : ℤ) * ((G.indepNum : ℤ) - 2) < (NS.card : ℤ) * (Δ : ℤ) := by
      by_cases hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
      · -- Case B: `S` is a clique (`|N̄(S)| ≥ n - 1 - d`, `|I ∩ S| ≤ 1`).
        have hNS_ge : n - 1 - d ≤ NS.card := by
          rw [← hdeg_eq_d v₀ hv₀_S]
          exact card_sub_one_sub_degree_le_compl_nhbd G hv₀_S
        have hIS_le1 : (I ∩ S).card ≤ 1 :=
          card_inter_le_one_of_indep_of_clique G hI_indep hclique
        have hdeg_sum_clique : G.indepNum * (d + 1) ≤ (∑ u ∈ I, G.degree u) + 1 :=
          hI_card ▸ card_mul_succ_le_sum_degree_add_one G hdeg_ge_d hdeg_gt_d hIS_le1
        have hq := quad_case_clique (n := (n : ℤ)) (a := (G.indepNum : ℤ)) (d := (d : ℤ))
          (Δ := (Δ : ℤ)) (by omega) (by omega) (by omega) (by omega) (by
            have : (G.indepNum : ℤ) * ((d : ℤ) + 1) ≤ (∑ u ∈ I, G.degree u : ℕ) + 1 := by push_cast at *; linarith [hdeg_sum_clique]
            have : ((∑ u ∈ I, G.degree u : ℕ) : ℤ) ≤ (n : ℤ) - (G.indepNum : ℤ) + (Δ : ℤ) := by omega
            linarith)
        nlinarith [show (n : ℤ) - 1 - (d : ℤ) ≤ (NS.card : ℤ) by omega, Nat.cast_nonneg (α := ℤ) Δ]
      · -- Case A: `S` is not a clique (`|N̄(S)| ≥ n - d`).
        push Not at hclique
        obtain ⟨u, huS, v, hvS, huv_ne, huv_nadj⟩ := hclique
        have hNS_ge : n - d ≤ NS.card := by
          rw [← hdeg_eq_d u huS]
          exact card_sub_degree_le_compl_nhbd_of_not_adj G huS hvS huv_ne huv_nadj
        have hdeg_sum_gen : G.indepNum * d ≤ ∑ u ∈ I, G.degree u := by
          rw [← hI_card]
          simpa using Finset.sum_le_sum fun u (_ : u ∈ I) => hdeg_ge_d u
        have hq := quad_case_nonclique (n := (n : ℤ)) (a := (G.indepNum : ℤ)) (d := (d : ℤ))
          (Δ := (Δ : ℤ)) (by omega) (by omega) (by omega) (by omega) (by
            have : (G.indepNum : ℤ) * (d : ℤ) ≤ (∑ u ∈ I, G.degree u : ℕ) := by push_cast at *; linarith [hdeg_sum_gen]
            have : ((∑ u ∈ I, G.degree u : ℕ) : ℤ) ≤ (n : ℤ) - (G.indepNum : ℤ) + (Δ : ℤ) := by omega
            linarith)
        nlinarith [show (n : ℤ) - (d : ℤ) ≤ (NS.card : ℤ) by omega, Nat.cast_nonneg (α := ℤ) Δ]
    exact int_le_ceil_of_mul_lt_sum_l_sub_one G hpos hstrict

end WrittenOnTheWallII.GraphConjecture111
