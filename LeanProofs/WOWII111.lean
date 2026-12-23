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

1. **Connectivity bound (`sum_l_sub_one_ge_alpha_sub_one`):**
   Consider the 2-step graph `H` on `I` linking `u, w ∈ I` that share a common neighbour in `G`.
   Each neighbour `v ∈ R = N(I)` has all its `I`-neighbours inside a single component of `H`,
   and summing `|N(v) ∩ I| - 1` over `v` in a component `C_j` gives at least `|C_j| - 1`.
   Whenever `H` has `c ≥ 2` components, connectivity of `G` yields a boundary edge leaving
   `C_j ∪ R_j` from some `x ∈ R_j` to a vertex `y` non-adjacent to all of `N(x) ∩ I`, boosting
   `l(x)` to `|N(x) ∩ I| + 1`. Hence `Δ ≥ α - 1`.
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
private lemma card_le_indepNeighborsCard (G : SimpleGraph α) (v : α) (A : Finset α)
    (hsub : ∀ x ∈ A, G.Adj v x) (hind : G.IsIndepSet (A : Set α)) :
    A.card ≤ indepNeighborsCard G v := by
  classical
  let f : {x : α // x ∈ A} ↪ G.neighborSet v :=
    ⟨fun x => ⟨x.1, hsub x.1 x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let B : Finset (G.neighborSet v) := A.attach.map f
  have hBind : (G.induce (G.neighborSet v)).IsNIndepSet A.card B := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact hind a.2 b.2 (fun hab => hne (congrArg f (Subtype.ext hab)))
    · simp [B]
  unfold indepNeighborsCard SimpleGraph.indepNum
  exact le_csSup ⟨Fintype.card (G.neighborSet v), fun k ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    ⟨B, hBind⟩

/-- In a connected graph on at least two vertices, every vertex has `indepNeighborsCard G v ≥ 1`. -/
private lemma one_le_indepNeighborsCard (G : SimpleGraph α) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : 1 ≤ indepNeighborsCard G v := by
  have ⟨w, hw⟩ : ∃ w : α, w ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card α ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b; rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    simpa using card_le_indepNeighborsCard G v {u} (by simpa using hadj)
      (by simp [SimpleGraph.IsIndepSet])

/-- Adding a finite clique `K` of edges to a graph reduces the number of connected components by
at most `K.card - 1` (equivalently, a connected graph covered by cliques `K_v` for `v ∈ T`
satisfies `∑_{v ∈ T} (|K_v| - 1) ≥ |V| - 1`). -/
private lemma sum_clique_excess_ge_card_sub_one {β : Type*} [Fintype β] [DecidableEq β]
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (K : ι → Finset β)
    (hK_nonempty : ∀ v ∈ T, (K v).Nonempty)
    (hconn : ∀ a b : β, Relation.ReflTransGen
      (fun x y => ∃ v ∈ T, x ∈ K v ∧ y ∈ K v) a b)
    (hne : Nonempty β) :
    Fintype.card β - 1 ≤ ∑ v ∈ T, ((K v).card - 1) := by
  classical
  -- Track the partition induced by `T' ⊆ T` via the number of equivalence classes of `ReflTransGen`.
  let rel (U : Finset ι) : β → β → Prop :=
    Relation.ReflTransGen (fun x y => ∃ v ∈ U, x ∈ K v ∧ y ∈ K v)
  have hrel_symm : ∀ U x y, rel U x y → rel U y x := by
    intro U x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨v, hv, ha, hb⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨v, hv, hb, ha⟩) ih
  -- For any `U ⊆ T`, count distinct equivalence classes of `rel U` as `|image (cls U) univ|`.
  let cls (U : Finset ι) (x : β) : Finset β := Finset.univ.filter fun y => rel U x y
  have hcls_eq : ∀ U x y, rel U x y → cls U x = cls U y := by
    intro U x y hxy
    ext z
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz => Relation.ReflTransGen.trans (hrel_symm U x y hxy) hxz,
      fun hyz => Relation.ReflTransGen.trans hxy hyz⟩
  have hcls_self : ∀ U x, x ∈ cls U x := by
    intro U x
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  -- Core induction: `Fintype.card β ≤ #(univ.image (cls U)) + ∑ v ∈ U, ((K v).card - 1)`.
  have hstep : ∀ U : Finset ι, (∀ v ∈ U, (K v).Nonempty) →
      Fintype.card β ≤ (Finset.univ.image (cls U)).card + ∑ v ∈ U, ((K v).card - 1) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have hinj : Function.Injective (cls ∅) := by
        intro x y hxy
        have hx : x ∈ cls ∅ y := hxy ▸ hcls_self ∅ x
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, rel] at hx
        cases hx with
        | refl => rfl
        | tail _ h => rcases h with ⟨v, hv, _⟩; exact absurd hv (Finset.notMem_empty v)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.sum_empty, add_zero]
    | @insert v U hv ih =>
      intro hneU
      have hneU' : ∀ w ∈ U, (K w).Nonempty := fun w hw => hneU w (Finset.mem_insert_of_mem hw)
      have hih := ih hneU'
      rw [Finset.sum_insert hv]
      obtain ⟨x₀, hx₀⟩ := hneU v (Finset.mem_insert_self v U)
      -- Every class in `U` either misses `K v` (maps injectively to `insert v U`) or hits `K v`
      -- (merges into `cls (insert v U) x₀`). Thus the drop in class count is at most `|K v| - 1`.
      let C_old := Finset.univ.image (cls U)
      let C_hit := (K v).image (cls U)
      let C_miss := C_old \ C_hit
      have hhit_sub : C_hit ⊆ C_old := Finset.image_subset_image (Finset.subset_univ _)
      have hcard_old : C_old.card = C_miss.card + C_hit.card := by
        rw [Finset.card_sdiff_add_card_eq_card hhit_sub]
      have hhit_le : C_hit.card ≤ (K v).card := Finset.card_image_le
      have hhit_pos : 1 ≤ C_hit.card :=
        Finset.one_le_card.mpr ⟨cls U x₀, Finset.mem_image_of_mem _ hx₀⟩
      -- Map each `c ∈ C_miss` plus `cls (insert v U) x₀` into `univ.image (cls (insert v U))`.
      -- Specifically, if `c = cls U a ∈ C_miss`, then `cls (insert v U) a = c` (no path can enter `K v`)!
      have hmono : ∀ a b, rel U a b → rel (insert v U) a b := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨w, hw, h1, h2⟩
          exact Relation.ReflTransGen.tail ih ⟨w, Finset.mem_insert_of_mem hw, h1, h2⟩
      have hmiss_eq : ∀ a : β, cls U a ∉ C_hit → cls (insert v U) a = cls U a := by
        intro a hna
        have hnotK : ∀ z, rel U a z → z ∉ K v := by
          intro z haz hzK
          apply hna
          rw [hcls_eq U a z haz]
          exact Finset.mem_image_of_mem _ hzK
        ext y
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => ?_, hmono a y⟩
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ihbc =>
          rcases hbc with ⟨w, hw, hb, hc⟩
          rcases Finset.mem_insert.mp hw with rfl | hwU
          · exact absurd hb (hnotK b ihbc)
          · exact Relation.ReflTransGen.tail ihbc ⟨w, hwU, hb, hc⟩
      let C_new := Finset.univ.image (cls (insert v U))
      have hmiss_sub : C_miss ⊆ C_new := by
        intro c hc
        rcases Finset.mem_sdiff.mp hc with ⟨hcold, hnot⟩
        rcases Finset.mem_image.mp hcold with ⟨a, _, rfl⟩
        rw [← hmiss_eq a hnot]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have hx₀_new : cls (insert v U) x₀ ∈ C_new := Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      have hx₀_not_miss : cls (insert v U) x₀ ∉ C_miss := by
        intro hm
        rcases Finset.mem_sdiff.mp hm with ⟨hcold, hnot⟩
        rcases Finset.mem_image.mp hcold with ⟨a, _, ha⟩
        have hx0_in : x₀ ∈ cls U a := by
          rw [ha]
          exact hcls_self (insert v U) x₀
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hx0_in
        apply hnot
        rw [← ha, hcls_eq U a x₀ hx0_in]
        exact Finset.mem_image_of_mem _ hx₀
      have hnew_ge : C_miss.card + 1 ≤ C_new.card := by
        have hsub : insert (cls (insert v U) x₀) C_miss ⊆ C_new :=
          Finset.insert_subset_iff.mpr ⟨hx₀_new, hmiss_sub⟩
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hx₀_not_miss] at hle
      dsimp only [C_old, C_new] at hcard_old hnew_ge
      omega
  have hT := hstep T hK_nonempty
  obtain ⟨b₀⟩ := hne
  have h1 : (Finset.univ.image (cls T)).card ≤ 1 := by
    have hsub : Finset.univ.image (cls T) ⊆ {cls T b₀} := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
      rw [Finset.mem_singleton]
      exact hcls_eq T a b₀ (hconn a b₀)
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- **Connectivity lower bound:** for any connected graph on `n ≥ 2` vertices and any independent
set `I`, `∑ v, (indepNeighborsCard G v - 1) ≥ |I| - 1`. -/
private lemma sum_l_sub_one_ge_indep_sub_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (I : Finset α)
    (hI : G.IsIndepSet (I : Set α)) :
    I.card - 1 ≤ ∑ v : α, (indepNeighborsCard G v - 1) := by
  classical
  by_cases hI1 : I.card ≤ 1
  · omega
  let R : Finset α := Finset.univ.filter fun v => v ∉ I ∧ ∃ u ∈ I, G.Adj v u
  -- Two-step relation on `I`: `u ~ w` iff they share a common neighbour `v ∈ R`.
  let stepI (u w : I) : Prop := ∃ v ∈ R, G.Adj v u.1 ∧ G.Adj v w.1
  let relI : I → I → Prop := Relation.ReflTransGen stepI
  have hrelI_symm : ∀ a b : I, relI a b → relI b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨v, hv, ha, hb⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨v, hv, hb, ha⟩) ih
  let comp (a : I) : Finset I := Finset.univ.filter fun b => relI a b
  have hcomp_eq : ∀ a b : I, relI a b → comp a = comp b := by
    intro a b hab
    ext c
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hac => Relation.ReflTransGen.trans (hrelI_symm a b hab) hac,
      fun hbc => Relation.ReflTransGen.trans hab hbc⟩
  have hcomp_mem_self : ∀ a : I, a ∈ comp a := fun a => by
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  let comps : Finset (Finset I) := Finset.univ.image comp
  -- Every `v ∈ R` has all its `I`-neighbours inside a single component `comp u`.
  let R_of (C : Finset I) : Finset α :=
    R.filter fun v => ∀ u : I, G.Adj v u.1 → u ∈ C
  have hR_part : ∀ v ∈ R, ∃ C ∈ comps, v ∈ R_of C := by
    intro v hv
    obtain ⟨u, huI, hvu⟩ := (Finset.mem_filter.mp hv).2.2
    refine ⟨comp ⟨u, huI⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [R_of, Finset.mem_filter]
    refine ⟨hv, fun w hvw => ?_⟩
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.single ⟨v, hv, hvu, hvw⟩
  have hR_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint (R_of C₁) (R_of C₂) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hvR : v ∈ R := (Finset.mem_filter.mp hv₁).1
    obtain ⟨u, huI, hvu⟩ := (Finset.mem_filter.mp hvR).2.2
    have hu1 : (⟨u, huI⟩ : I) ∈ C₁ := (Finset.mem_filter.mp hv₁).2 ⟨u, huI⟩ hvu
    have hu2 : (⟨u, huI⟩ : I) ∈ C₂ := (Finset.mem_filter.mp hv₂).2 ⟨u, huI⟩ hvu
    rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
    have h1 : relI a₁ ⟨u, huI⟩ := (Finset.mem_filter.mp hu1).2
    have h2 : relI a₂ ⟨u, huI⟩ := (Finset.mem_filter.mp hu2).2
    exact hne (hcomp_eq a₁ a₂ (Relation.ReflTransGen.trans h1 (hrelI_symm _ _ h2)))
  -- Inside each component `C ∈ comps`:
  -- `|C| - 1 ≤ ∑ v ∈ R_of C, (|N_I(v)| - 1)`.
  have hcomp_bound : ∀ C ∈ comps,
      C.card - 1 ≤ ∑ v ∈ R_of C, ((I.filter fun u => G.Adj v u).card - 1) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨a₀, _, rfl⟩
    let K : α → Finset (comp a₀) := fun v =>
      Finset.univ.filter fun x => G.Adj v x.1.1
    have hK_card : ∀ v ∈ R_of (comp a₀), (K v).card = (I.filter fun u => G.Adj v u).card := by
      intro v hv
      have hsub := (Finset.mem_filter.mp hv).2
      refine Finset.card_bij (fun (x : comp a₀) _ => x.1.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.1.2, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact Subtype.ext (Subtype.ext hxy)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huI, hvu⟩
        exact ⟨⟨⟨u, huI⟩, hsub ⟨u, huI⟩ hvu⟩, by simp [K, hvu], rfl⟩
    have hK_ne : ∀ v ∈ R_of (comp a₀), (K v).Nonempty := by
      intro v hv
      have hvR : v ∈ R := (Finset.mem_filter.mp hv).1
      obtain ⟨u, huI, hvu⟩ := (Finset.mem_filter.mp hvR).2.2
      exact ⟨⟨⟨u, huI⟩, (Finset.mem_filter.mp hv).2 ⟨u, huI⟩ hvu⟩, by simp [K, hvu]⟩
    have hconnC : ∀ x y : comp a₀, Relation.ReflTransGen
        (fun p q => ∃ v ∈ R_of (comp a₀), p ∈ K v ∧ q ∈ K v) x y := by
      intro x y
      have hxy : relI x.1 y.1 :=
        Relation.ReflTransGen.trans (hrelI_symm _ _ (Finset.mem_filter.mp x.2).2)
          (Finset.mem_filter.mp y.2).2
      -- Lift the `relI` chain into `comp a₀`.
      have hlift : ∀ p q : I, relI p q → ∀ (hp : p ∈ comp a₀) (hq : q ∈ comp a₀),
          Relation.ReflTransGen
            (fun r s : comp a₀ => ∃ v ∈ R_of (comp a₀), r ∈ K v ∧ s ∈ K v)
            ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hpq
        induction hpq with
        | refl => intro hp hq; exact Relation.ReflTransGen.refl
        | @tail b c hpb hbc ih =>
          intro hp hc
          have hb : b ∈ comp a₀ := by
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact Relation.ReflTransGen.trans hp hpb
          rcases hbc with ⟨v, hvR, hvb, hvc⟩
          have hvC : v ∈ R_of (comp a₀) := by
            simp only [R_of, Finset.mem_filter]
            refine ⟨hvR, fun w hvw => ?_⟩
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact Relation.ReflTransGen.trans hb (Relation.ReflTransGen.single ⟨v, hvR, hvb, hvw⟩)
          exact Relation.ReflTransGen.tail (ih hp hb) ⟨v, hvC, by simp [K, hvb], by simp [K, hvc]⟩
      exact hlift x.1 y.1 hxy x.2 y.2
    have hcard_eq : Fintype.card (comp a₀) = (comp a₀).card := Fintype.card_coe (comp a₀)
    have hneC : Nonempty (comp a₀) := ⟨⟨a₀, hcomp_mem_self a₀⟩⟩
    have hle := sum_clique_excess_ge_card_sub_one (R_of (comp a₀)) K hK_ne hconnC hneC
    rw [hcard_eq] at hle
    calc (comp a₀).card - 1
        ≤ ∑ v ∈ R_of (comp a₀), ((K v).card - 1) := hle
      _ = ∑ v ∈ R_of (comp a₀), ((I.filter fun u => G.Adj v u).card - 1) :=
          Finset.sum_congr rfl fun v hv => by rw [hK_card v hv]
  -- Every `v ∈ R` has `l(v) ≥ |N_I(v)|`.
  have hl_ge_degI : ∀ v ∈ R, (I.filter fun u => G.Adj v u).card ≤ indepNeighborsCard G v := by
    intro v _
    exact card_le_indepNeighborsCard G v (I.filter fun u => G.Adj v u)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne)
  -- Sum of `|C|` over `C ∈ comps` equals `I.card`.
  have hsum_comps : ∑ C ∈ comps, C.card = I.card := by
    have hdisjC : Set.PairwiseDisjoint (comps : Set (Finset I)) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
      exact hne (hcomp_eq a₁ a₂ (Relation.ReflTransGen.trans
        (Finset.mem_filter.mp hx₁).2 (hrelI_symm _ _ (Finset.mem_filter.mp hx₂).2)))
    have hbiU : comps.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨comp x, Finset.mem_image_of_mem _ (Finset.mem_univ x), hcomp_mem_self x⟩
    calc ∑ C ∈ comps, C.card = (comps.biUnion id).card := (Finset.card_biUnion hdisjC).symm
      _ = (Finset.univ : Finset I).card := by rw [hbiU]
      _ = I.card := Fintype.card_coe I
  -- Sum over `R` equals sum over `C ∈ comps` of sum over `R_of C`.
  have hR_biU : comps.biUnion R_of = R := by
    ext v
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, _, hv⟩; exact (Finset.mem_filter.mp hv).1
    · exact hR_part v
  have hR_pair : Set.PairwiseDisjoint (comps : Set (Finset I)) R_of :=
    fun C₁ hC₁ C₂ hC₂ hne => hR_disj C₁ hC₁ C₂ hC₂ hne
  have hsum_R_le : ∑ v ∈ R, (indepNeighborsCard G v - 1) ≤
      ∑ v : α, (indepNeighborsCard G v - 1) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  by_cases hc1 : comps.card ≤ 1
  · -- Single component: `I.card - 1 = ∑_{C ∈ comps} (|C| - 1)`.
    have hcomp_ne : comps.Nonempty := by
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hIne
      exact ⟨comp ⟨u, hu⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hc_eq : comps.card = 1 := le_antisymm hc1 (Finset.one_le_card.mpr hcomp_ne)
    obtain ⟨C₀, hC₀_eq⟩ := Finset.card_eq_one.mp hc_eq
    have hC₀_mem : C₀ ∈ comps := by rw [hC₀_eq]; exact Finset.mem_singleton_self C₀
    have hC₀_card : C₀.card = I.card := by
      have := hsum_comps
      rw [hC₀_eq, Finset.sum_singleton] at this
      exact this
    have hR₀_sub : R_of C₀ ⊆ R := fun v hv => (Finset.mem_filter.mp hv).1
    calc I.card - 1 = C₀.card - 1 := by rw [hC₀_card]
      _ ≤ ∑ v ∈ R_of C₀, ((I.filter fun u => G.Adj v u).card - 1) := hcomp_bound C₀ hC₀_mem
      _ ≤ ∑ v ∈ R_of C₀, (indepNeighborsCard G v - 1) :=
          Finset.sum_le_sum fun v hv => Nat.sub_le_sub_right (hl_ge_degI v (hR₀_sub hv)) 1
      _ ≤ ∑ v ∈ R, (indepNeighborsCard G v - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hR₀_sub (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ v : α, (indepNeighborsCard G v - 1) := hsum_R_le
  · -- Multiple components (`comps.card ≥ 2`): each component gets an extra `+1` from a boundary edge!
    have hcomp_boost : ∀ C ∈ comps,
        C.card ≤ ∑ v ∈ R_of C, (indepNeighborsCard G v - 1) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨a₀, _, rfl⟩
      let C_α : Finset α := (comp a₀).image Subtype.val
      let B : Finset α := C_α ∪ R_of (comp a₀)
      have ha₀B : a₀.1 ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hcomp_mem_self a₀))
      -- Pick another component to get a vertex outside `B`.
      have hex_other : ∃ C' ∈ comps, C' ≠ comp a₀ := by
        by_contra hall
        push Not at hall
        have hsub : comps ⊆ {comp a₀} := fun C' hC' => Finset.mem_singleton.mpr (hall C' hC')
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      obtain ⟨C', hC'm, hC'ne⟩ := hex_other
      rcases Finset.mem_image.mp hC'm with ⟨b₀, _, rfl⟩
      have hb₀_notB : b₀.1 ∉ B := by
        intro hbB
        rcases Finset.mem_union.mp hbB with hbC | hbR
        · rcases Finset.mem_image.mp hbC with ⟨x, hx, hxb⟩
          have hx_eq : x = b₀ := Subtype.ext hxb
          rw [hx_eq] at hx
          exact hC'ne (hcomp_eq b₀ a₀ (hrelI_symm _ _ (Finset.mem_filter.mp hx).2))
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hbR).1).2.1 b₀.2
      -- Connectivity of `G` produces a walk from `a₀.1 ∈ B` to `b₀.1 ∉ B`, hence a boundary edge `(x, y)`.
      obtain ⟨p⟩ := hG a₀.1 b₀.1
      have hboundary : ∃ x ∈ B, ∃ y ∉ B, G.Adj x y := by
        have hwalk : ∀ {u w : α} (q : G.Walk u w), u ∈ B → w ∉ B → ∃ x ∈ B, ∃ y ∉ B, G.Adj x y := by
          intro u w q
          induction q with
          | nil => intro hu hnu; exact absurd hu hnu
          | @cons u v w hadj rest ih =>
            intro hu hnw
            by_cases hv : v ∈ B
            · exact ih hv hnw
            · exact ⟨u, hu, v, hv, hadj⟩
        exact hwalk p ha₀B hb₀_notB
      obtain ⟨x, hxB, y, hyNotB, hxy⟩ := hboundary
      -- `x` cannot lie in `C_α` (else `y ∈ R_of (comp a₀) ⊆ B`).
      have hxR : x ∈ R_of (comp a₀) := by
        rcases Finset.mem_union.mp hxB with hxC | hxR
        · rcases Finset.mem_image.mp hxC with ⟨u, huC, rfl⟩
          have hyNotI : y ∉ I := fun hyI => hI u.2 hyI (G.ne_of_adj hxy) hxy
          have hyR : y ∈ R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyNotI, u.1, u.2, hxy.symm⟩
          have hyRC : y ∈ R_of (comp a₀) := by
            simp only [R_of, Finset.mem_filter]
            refine ⟨hyR, fun w hyw => ?_⟩
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at huC ⊢
            exact Relation.ReflTransGen.trans huC
              (Relation.ReflTransGen.single ⟨y, hyR, hxy.symm, hyw⟩)
          exact absurd (Finset.mem_union_right _ hyRC) hyNotB
        · exact hxR
      -- `y` is non-adjacent to every `u ∈ N_I(x)` and `y ∉ N_I(x)`, boosting `l(x)` by `+1`!
      let NIx := I.filter fun u => G.Adj x u
      have hy_not_NIx : y ∉ NIx := by
        intro hyNI
        have hyI : y ∈ I := (Finset.mem_filter.mp hyNI).1
        have hyC : (⟨y, hyI⟩ : I) ∈ comp a₀ := (Finset.mem_filter.mp hxR).2 ⟨y, hyI⟩ hxy
        exact hyNotB (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hyC))
      have hy_nonadj : ∀ u ∈ NIx, ¬ G.Adj u y := by
        intro u hu huy
        have huI : u ∈ I := (Finset.mem_filter.mp hu).1
        have hxu : G.Adj x u := (Finset.mem_filter.mp hu).2
        have huC : (⟨u, huI⟩ : I) ∈ comp a₀ := (Finset.mem_filter.mp hxR).2 ⟨u, huI⟩ hxu
        by_cases hyI : y ∈ I
        · exact hI huI hyI (G.ne_of_adj huy) huy
        · have hyR : y ∈ R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyI, u, huI, huy.symm⟩
          have hyRC : y ∈ R_of (comp a₀) := by
            simp only [R_of, Finset.mem_filter]
            refine ⟨hyR, fun w hyw => ?_⟩
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at huC ⊢
            exact Relation.ReflTransGen.trans huC
              (Relation.ReflTransGen.single ⟨y, hyR, huy.symm, hyw⟩)
          exact hyNotB (Finset.mem_union_right _ hyRC)
      have hlx_boost : NIx.card + 1 ≤ indepNeighborsCard G x := by
        have hcard_ins : (insert y NIx).card = NIx.card + 1 := Finset.card_insert_of_notMem hy_not_NIx
        rw [← hcard_ins]
        refine card_le_indepNeighborsCard G x (insert y NIx) ?_ ?_
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzNI
          · exact hxy
          · exact (Finset.mem_filter.mp hzNI).2
        · intro a ha b hb hab hadj
          simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · exact hy_nonadj b hb hadj.symm
          · exact hy_nonadj a ha hadj
          · exact hI (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab hadj
      have hNIx_pos : 1 ≤ NIx.card := by
        have hxR' : x ∈ R := (Finset.mem_filter.mp hxR).1
        obtain ⟨u, huI, hxu⟩ := (Finset.mem_filter.mp hxR').2.2
        exact Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨huI, hxu⟩⟩
      have hC_pos : 1 ≤ (comp a₀).card := Finset.one_le_card.mpr ⟨a₀, hcomp_mem_self a₀⟩
      have hcb := hcomp_bound (comp a₀) hC
      have hsplit : ∑ v ∈ R_of (comp a₀), ((I.filter fun u => G.Adj v u).card - 1) + 1 ≤
          ∑ v ∈ R_of (comp a₀), (indepNeighborsCard G v - 1) := by
        rw [← Finset.add_sum_erase _ _ hxR, ← Finset.add_sum_erase _ _ hxR]
        have herase : ∑ v ∈ (R_of (comp a₀)).erase x, ((I.filter fun u => G.Adj v u).card - 1) ≤
            ∑ v ∈ (R_of (comp a₀)).erase x, (indepNeighborsCard G v - 1) :=
          Finset.sum_le_sum fun v hv =>
            Nat.sub_le_sub_right (hl_ge_degI v (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1) 1
        dsimp only [NIx] at hlx_boost hNIx_pos
        omega
      omega
    calc I.card - 1 ≤ I.card := Nat.sub_le _ _
      _ = ∑ C ∈ comps, C.card := hsum_comps.symm
      _ ≤ ∑ C ∈ comps, ∑ v ∈ R_of C, (indepNeighborsCard G v - 1) :=
          Finset.sum_le_sum hcomp_boost
      _ = ∑ v ∈ comps.biUnion R_of, (indepNeighborsCard G v - 1) :=
          (Finset.sum_biUnion hR_pair).symm
      _ = ∑ v ∈ R, (indepNeighborsCard G v - 1) := by rw [hR_biU]
      _ ≤ ∑ v : α, (indepNeighborsCard G v - 1) := hsum_R_le

/-- Degree-counting lower bound: `∑_{u ∈ I} deg(u) ≤ (n - |I|) + ∑ v, (l(v) - 1)`. -/
private lemma sum_deg_le_compl_add_sum_l_sub_one (G : SimpleGraph α) [DecidableRel G.Adj]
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
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun huv => ⟨fun hvI => hI hu hvI (G.ne_of_adj huv) huv, huv⟩, And.right⟩
    calc ∑ u ∈ I, G.degree u
        = ∑ u ∈ I, ((Finset.univ \ I).filter fun v => G.Adj u v).card :=
          Finset.sum_congr rfl hdeg_eq
      _ = ∑ u ∈ I, ∑ v ∈ Finset.univ \ I, if G.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
      _ = ∑ v ∈ Finset.univ \ I, ∑ u ∈ I, if G.Adj v u then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [G.adj_comm]
      _ = ∑ v ∈ Finset.univ \ I, (I.filter fun u => G.Adj v u).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
  have hle_out : ∑ v ∈ Finset.univ \ I, (I.filter fun u => G.Adj v u).card ≤
      (Finset.univ \ I).card + ∑ v ∈ Finset.univ \ I, (indepNeighborsCard G v - 1) := by
    have h1 : (Finset.univ \ I).card = ∑ _v ∈ Finset.univ \ I, (1 : ℕ) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hlv := card_le_indepNeighborsCard G v (I.filter fun u => G.Adj v u)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne)
    have hp := hpos v
    omega
  have hsub_sum : ∑ v ∈ Finset.univ \ I, (indepNeighborsCard G v - 1) ≤
      ∑ v : α, (indepNeighborsCard G v - 1) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

/-- Every vertex satisfies `deg_G(v) + deg_{Gᶜ}(v) = |V| - 1`. -/
private lemma degree_add_compl_degree (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.degree v + Gᶜ.degree v = Fintype.card α - 1 := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    exact hw₂.2 hw₁
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne.symm
    · intro hne
      by_cases hadj : G.Adj v w
      · exact Or.inl hadj
      · exact Or.inr ⟨hne.symm, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- A concave quadratic `f(x) = -x² + b * x + c` that is strictly positive at both endpoints
of `[n₁, n₂]` is strictly positive throughout `[n₁, n₂]`. -/
private lemma concave_quad_pos_on_Icc {b c n₁ n₂ n : ℤ}
    (hn₁ : n₁ ≤ n) (hn₂ : n ≤ n₂)
    (hf1 : 0 < -n₁ ^ 2 + b * n₁ + c) (hf2 : 0 < -n₂ ^ 2 + b * n₂ + c) :
    0 < -n ^ 2 + b * n + c := by
  by_cases heq : n₁ = n₂
  · have : n = n₁ := by omega
    rw [this]; exact hf1
  · have hdiff : 0 < n₂ - n₁ := by omega
    have hid : (n₂ - n₁) * (-n ^ 2 + b * n + c) =
        (n₂ - n) * (-n₁ ^ 2 + b * n₁ + c) + (n - n₁) * (-n₂ ^ 2 + b * n₂ + c) +
          (n₂ - n₁) * (n - n₁) * (n₂ - n) := by ring
    have hterm3 : 0 ≤ (n₂ - n₁) * (n - n₁) * (n₂ - n) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hsum_pos : 0 < (n₂ - n) * (-n₁ ^ 2 + b * n₁ + c) +
        (n - n₁) * (-n₂ ^ 2 + b * n₂ + c) := by
      by_cases hlt : n < n₂
      · nlinarith
      · have : n = n₂ := by omega
        nlinarith
    nlinarith

/-- Concave-quadratic closure for Case A (non-clique `S`):
`(n - d) * Δ > n * (a - 2)` whenever `Δ ≥ max(a - 1, a(d + 1) - n)`. -/
private lemma quad_case_nonclique {n a d Δ : ℤ}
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
      (by
        have : -(a + d) ^ 2 + (a * d + d + 2) * (a + d) + -d * a * (d + 1) =
            (d - 1) * a * (a - 2) + 2 * d := by ring
        have hda : 0 ≤ (d - 1) * a := by nlinarith
        nlinarith)
      (by
        have : -(d * (a - 1)) ^ 2 + (a * d + d + 2) * (d * (a - 1)) + -d * a * (d + 1) =
            d * (a - 2) * (d + 1) := by ring
        have hda : 0 < d * (a - 2) := by nlinarith
        nlinarith)
    have heq : (n - d) * (a * (d + 1) - n) - n * (a - 2) =
        -n ^ 2 + (a * d + d + 2) * n + -d * a * (d + 1) := by ring
    have hnd : 0 ≤ n - d := by omega
    nlinarith

/-- Concave-quadratic closure for Case B (clique `S`):
`(n - 1 - d) * Δ > n * (a - 2)` whenever `Δ ≥ max(a - 1, a(d + 2) - n - 1)`. -/
private lemma quad_case_clique {n a d Δ : ℤ}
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
      (by
        have : -(a + d) ^ 2 + (a * d + a + d + 2) * (a + d) + -(d + 1) * (a * (d + 2) - 1) =
            d * ((a - 2) ^ 2 + (a - 1)) + 1 := by ring
        have hsq : 0 ≤ (a - 2) ^ 2 := sq_nonneg _
        nlinarith)
      (by
        have : -((d + 1) * (a - 1)) ^ 2 + (a * d + a + d + 2) * ((d + 1) * (a - 1)) +
            -(d + 1) * (a * (d + 2) - 1) = (d + 1) ^ 2 * (a - 2) := by ring
        have hsq : 0 < (d + 1) ^ 2 := by nlinarith
        nlinarith)
    have heq : (n - 1 - d) * (a * (d + 2) - n - 1) - n * (a - 2) =
        -n ^ 2 + (a * d + a + d + 2) * n + -(d + 1) * (a * (d + 2) - 1) := by ring
    have hnd : 0 ≤ n - 1 - d := by omega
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
  -- Express `l G - 1` cleanly via `Δ = ∑ v, (l(v) - 1)` when `|V| ≥ 2`.
  by_cases ha1 : G.indepNum ≤ 1
  · by_cases hcard1 : Fintype.card α ≤ 1
    · have hNS_empty : NS = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨v, _, hvw⟩
        exact hvw.1 (Fintype.card_le_one_iff.mp hcard1 v w)
      rw [hNS_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      have hceil : (1 : ℤ) ≤ ⌈(1 : ℝ)⌉ := by norm_num
      omega
    · have hcard2 : 2 ≤ Fintype.card α := by omega
      have hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v := one_le_indepNeighborsCard G h hcard2
      have hl_ge_one : (1 : ℝ) ≤ l G := by
        unfold l averageIndepNeighbors indepNeighbors
        have hn_pos : (0 : ℝ) < Fintype.card α := by positivity
        rw [one_le_div hn_pos]
        calc (Fintype.card α : ℝ)
            = ∑ _v : α, (1 : ℝ) := by simp
          _ ≤ ∑ v : α, (indepNeighborsCard G v : ℝ) :=
              Finset.sum_le_sum fun v _ => by exact_mod_cast hpos v
      have hr_ge_one : (1 : ℝ) ≤ 1 + (NS.card : ℝ) * (l G - 1) := by
        have hmul : 0 ≤ (NS.card : ℝ) * (l G - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have hceil : (1 : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
        have hle := Int.le_ceil (1 + (NS.card : ℝ) * (l G - 1))
        have h1 : ((1 : ℤ) : ℝ) ≤ (⌈1 + (NS.card : ℝ) * (l G - 1)⌉ : ℝ) := by
          push_cast
          linarith
        exact Int.cast_le.mp h1
      omega
  · -- Main case: `α(G) ≥ 2`.
    have ha2 : 2 ≤ G.indepNum := by omega
    -- Obtain a maximum independent set `I` of size `G.indepNum`.
    have hI_ex : ∃ I : Finset α, G.IsNIndepSet G.indepNum I := by
      have hne : ({k : ℕ | ∃ s : Finset α, G.IsNIndepSet k s}).Nonempty :=
        ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
      have hbdd : BddAbove {k : ℕ | ∃ s : Finset α, G.IsNIndepSet k s} :=
        ⟨Fintype.card α, fun _ ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
      exact Nat.sSup_mem hne hbdd
    obtain ⟨I, hI⟩ := hI_ex
    have hI_card : I.card = G.indepNum := hI.card_eq
    have hI_indep : G.IsIndepSet (I : Set α) := hI.isIndepSet
    have hcard2 : 2 ≤ Fintype.card α := by
      have := I.card_le_univ
      rw [hI_card] at this
      omega
    have hpos : ∀ v : α, 1 ≤ indepNeighborsCard G v := one_le_indepNeighborsCard G h hcard2
    -- Set `n = |V|`, `d = δ(G)`, `Δ = ∑ v, (l(v) - 1)`.
    set n : ℕ := Fintype.card α
    set d : ℕ := n - 1 - Gᶜ.maxDegree
    set Δ : ℕ := ∑ v : α, (indepNeighborsCard G v - 1)
    -- Basic properties of `S` and `d`.
    obtain ⟨v₀, hv₀_max⟩ := Gᶜ.exists_maximal_degree_vertex
    have hv₀_S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_max.symm⟩
    have hmax_le : Gᶜ.maxDegree ≤ n - 1 := by
      have := degree_add_compl_degree G v₀
      omega
    have hdeg_ge_d : ∀ v : α, d ≤ G.degree v := by
      intro v
      have hsum_v := degree_add_compl_degree G v
      have hle_max : Gᶜ.degree v ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree v
      omega
    have hdeg_eq_d : ∀ v ∈ S, G.degree v = d := by
      intro v hv
      have hsum_v := degree_add_compl_degree G v
      have heq_max : Gᶜ.degree v = Gᶜ.maxDegree := (Finset.mem_filter.mp hv).2
      omega
    have hdeg_gt_d : ∀ v : α, v ∉ S → d + 1 ≤ G.degree v := by
      intro v hv
      have hsum_v := degree_add_compl_degree G v
      have hle_max : Gᶜ.degree v ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree v
      have hne_max : Gᶜ.degree v ≠ Gᶜ.maxDegree := fun heq =>
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
      omega
    have hd_pos : 1 ≤ d := by
      have hne : ∃ w : α, w ≠ v₀ := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card α ≤ 1 := by
          rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
        omega
      obtain ⟨w, hw⟩ := hne
      obtain ⟨p⟩ := h v₀ w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ u _ hadj _ =>
        have hdeg_pos : 1 ≤ G.degree v₀ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v₀ u).mpr hadj⟩
        have := hdeg_eq_d v₀ hv₀_S
        omega
    -- `α + d ≤ n` since every vertex `u ∈ I` has `N(u) ⊆ V \ I`.
    have hsum_ad : G.indepNum + d ≤ n := by
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huI⟩ := hIne
      have hsub : G.neighborFinset u ⊆ Finset.univ \ I := by
        intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
          fun hwI => hI_indep huI hwI (G.ne_of_adj huw) huw⟩
      have hle := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ] at hle
      have hdu := hdeg_ge_d u
      omega
    -- Connectivity lower bound: `α - 1 ≤ Δ`.
    have hΔ1 : G.indepNum - 1 ≤ Δ := by
      have := sum_l_sub_one_ge_indep_sub_one G h I hI_indep
      omega
    -- Degree-counting lower bound: `∑_{u ∈ I} deg(u) ≤ (n - α) + Δ`.
    have hdeg_count : ∑ u ∈ I, G.degree u ≤ (n - G.indepNum) + Δ := by
      have := sum_deg_le_compl_add_sum_l_sub_one G hpos I hI_indep
      omega
    -- Establish the strict integer inequality `n * (α - 2) < NS.card * Δ`.
    have hstrict : (n : ℤ) * ((G.indepNum : ℤ) - 2) < (NS.card : ℤ) * (Δ : ℤ) := by
      by_cases hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
      · -- Case B: `S` is a clique.
        -- Bound `NS.card ≥ n - 1 - d` using `v₀ ∈ S`.
        have hNS_ge : n - 1 - d ≤ NS.card := by
          have hsub : Gᶜ.neighborFinset v₀ ⊆ NS := by
            intro w hw
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, v₀, hv₀_S, (Gᶜ.mem_neighborFinset v₀ w).mp hw⟩
          have hle := Finset.card_le_card hsub
          rw [Gᶜ.card_neighborFinset_eq_degree] at hle
          have := degree_add_compl_degree G v₀
          have := hdeg_eq_d v₀ hv₀_S
          omega
        -- At most one vertex of `I` lies in `S`, so `∑_{u ∈ I} deg(u) ≥ α * (d + 1) - 1`.
        have hIS_le1 : (I ∩ S).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u hu v hv
          by_contra hne
          rcases Finset.mem_inter.mp hu with ⟨huI, huS⟩
          rcases Finset.mem_inter.mp hv with ⟨hvI, hvS⟩
          exact hI_indep huI hvI hne (hclique u huS v hvS hne)
        have hdeg_sum_clique : G.indepNum * (d + 1) ≤ (∑ u ∈ I, G.degree u) + 1 := by
          have hpart : ∑ u ∈ I, G.degree u =
              ∑ u ∈ I \ S, G.degree u + ∑ u ∈ I ∩ S, G.degree u := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
          have h1 : (I \ S).card * (d + 1) ≤ ∑ u ∈ I \ S, G.degree u := by
            calc (I \ S).card * (d + 1)
                = ∑ _u ∈ I \ S, (d + 1) := by simp
              _ ≤ ∑ u ∈ I \ S, G.degree u :=
                  Finset.sum_le_sum fun u hu => hdeg_gt_d u (Finset.mem_sdiff.mp hu).2
          have h2 : (I ∩ S).card * d ≤ ∑ u ∈ I ∩ S, G.degree u := by
            calc (I ∩ S).card * d
                = ∑ _u ∈ I ∩ S, d := by simp
              _ ≤ ∑ u ∈ I ∩ S, G.degree u := Finset.sum_le_sum fun u _ => hdeg_ge_d u
          have hcard_part : (I \ S).card + (I ∩ S).card = I.card := Finset.card_sdiff_add_card_inter I S
          nlinarith
        have hq := quad_case_clique (n := (n : ℤ)) (a := (G.indepNum : ℤ)) (d := (d : ℤ))
          (Δ := (Δ : ℤ)) (by omega) (by omega) (by omega) (by omega) (by
            have : (G.indepNum : ℤ) * ((d : ℤ) + 1) ≤ (∑ u ∈ I, G.degree u : ℕ) + 1 := by
              exact_mod_cast hdeg_sum_clique
            have : ((∑ u ∈ I, G.degree u : ℕ) : ℤ) ≤ (n : ℤ) - (G.indepNum : ℤ) + (Δ : ℤ) := by
              omega
            linarith)
        have hNS_int : (n : ℤ) - 1 - (d : ℤ) ≤ (NS.card : ℤ) := by omega
        have hΔ_nn : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg _
        nlinarith
      · -- Case A: `S` is not a clique (`∃ u, v ∈ S`, `u ≠ v`, `¬ G.Adj u v`).
        push Not at hclique
        obtain ⟨u, huS, v, hvS, huv_ne, huv_nadj⟩ := hclique
        have hu_NS : u ∈ NS :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hvS, huv_ne.symm, fun hvu => huv_nadj hvu.symm⟩
        have hNS_ge : n - d ≤ NS.card := by
          have hsub : Finset.univ \ NS ⊆ G.neighborFinset u := by
            intro w hw
            have hwNotNS : w ∉ NS := (Finset.mem_sdiff.mp hw).2
            have hwu : u ≠ w := fun heq => hwNotNS (heq ▸ hu_NS)
            have hnotc : ¬ Gᶜ.Adj u w := fun hc =>
              hwNotNS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, u, huS, hc⟩)
            rw [SimpleGraph.compl_adj] at hnotc
            push Not at hnotc
            exact (G.mem_neighborFinset u w).mpr (hnotc hwu)
          have hle := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, hdeg_eq_d u huS] at hle
          omega
        have hdeg_sum_gen : G.indepNum * d ≤ ∑ u ∈ I, G.degree u := by
          calc G.indepNum * d
              = I.card * d := by rw [hI_card]
            _ = ∑ _u ∈ I, d := by simp
            _ ≤ ∑ u ∈ I, G.degree u := Finset.sum_le_sum fun u _ => hdeg_ge_d u
        have hq := quad_case_nonclique (n := (n : ℤ)) (a := (G.indepNum : ℤ)) (d := (d : ℤ))
          (Δ := (Δ : ℤ)) (by omega) (by omega) (by omega) (by omega) (by
            have : (G.indepNum : ℤ) * (d : ℤ) ≤ (∑ u ∈ I, G.degree u : ℕ) := by
              exact_mod_cast hdeg_sum_gen
            have : ((∑ u ∈ I, G.degree u : ℕ) : ℤ) ≤ (n : ℤ) - (G.indepNum : ℤ) + (Δ : ℤ) := by
              omega
            linarith)
        have hNS_int : (n : ℤ) - (d : ℤ) ≤ (NS.card : ℤ) := by omega
        have hΔ_nn : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg _
        nlinarith
    -- Convert `n * (α - 2) < NS.card * Δ` into `(α : ℤ) ≤ ⌈1 + NS.card * (l G - 1)⌉`.
    have hl_sub : l G - 1 = (Δ : ℝ) / (n : ℝ) := by
      unfold l averageIndepNeighbors indepNeighbors
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hΔ_real : (Δ : ℝ) = (∑ v : α, (indepNeighborsCard G v : ℝ)) - (n : ℝ) := by
        have hcast : (Δ : ℝ) = ∑ v : α, ((indepNeighborsCard G v : ℝ) - 1) := by
          dsimp [Δ]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Nat.cast_sub (hpos v), Nat.cast_one]
        rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hΔ_real, sub_div, div_self hn_ne]
    have hstrict_real : (n : ℝ) * ((G.indepNum : ℝ) - 2) < (NS.card : ℝ) * (Δ : ℝ) := by
      exact_mod_cast hstrict
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt_real : ((G.indepNum : ℤ) - 1 : ℤ) < (⌈1 + (NS.card : ℝ) * (l G - 1)⌉ : ℝ) := by
      have hdiv : (G.indepNum : ℝ) - 2 < (NS.card : ℝ) * (l G - 1) := by
        rw [hl_sub, ← mul_div_assoc, lt_div_iff₀ hn_pos]
        linarith
      have hceil := Int.le_ceil (1 + (NS.card : ℝ) * (l G - 1))
      push_cast
      linarith
    have hlt_int : (G.indepNum : ℤ) - 1 < ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ :=
      Int.cast_lt.mp hlt_real
    omega

end WrittenOnTheWallII.GraphConjecture111
