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
   and decompose `G - u` into connected components. Let `A` be the family of `k` components
   meeting `I`. Connectivity of `G` yields a neighbour `w_C ∈ C` of `u` for each `C ∈ A`,
   and distinct components have no edges between them, so `{w_C : C ∈ A}` is an independent set
   in `N(u)`, giving `l(u) ≥ k`. Applying the induction hypothesis to each component `C ∈ A`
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

/-- In a connected graph on at least two vertices, every vertex has a neighbor. -/
private lemma exists_neighbor_of_connected (G : SimpleGraph α) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : ∃ u : α, G.Adj v u := by
  have ⟨w, hw⟩ : ∃ w : α, w ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card α ≤ 1 := by
      rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ => exact ⟨u, hadj⟩

/-- In a connected graph on at least two vertices, every vertex has `indepNeighborsCard G v ≥ 1`. -/
private lemma one_le_indepNeighborsCard (G : SimpleGraph α) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) (v : α) : 1 ≤ indepNeighborsCard G v := by
  obtain ⟨u, hadj⟩ := exists_neighbor_of_connected G hG hcard v
  simpa using card_le_indepNeighborsCard G v {u} (by simpa using hadj)
    (by simp [SimpleGraph.IsIndepSet])

omit [DecidableEq α] in
/-- Every finite simple graph attains its independence number on some finset. -/
private lemma exists_isNIndepSet_indepNum (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsNIndepSet G.indepNum I := by
  have hne : ({k : ℕ | ∃ s : Finset α, G.IsNIndepSet k s}).Nonempty :=
    ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
  have hbdd : BddAbove {k : ℕ | ∃ s : Finset α, G.IsNIndepSet k s} :=
    ⟨Fintype.card α, fun _ ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

omit [DecidableEq α] in
/-- Restricting to an induced subgraph cannot increase the neighbourhood independence number. -/
private lemma indepNeighborsCard_induce_le (G : SimpleGraph α) (S : Set α) [Fintype S] (v : S) :
    indepNeighborsCard (G.induce S) v ≤ indepNeighborsCard G v.1 := by
  classical
  obtain ⟨B, hB⟩ := exists_isNIndepSet_indepNum ((G.induce S).induce ((G.induce S).neighborSet v))
  let f : (G.induce S).neighborSet v → α := fun x => x.1.1
  have hinj : Function.Injective f := fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
  have hcard : (B.image f).card = indepNeighborsCard (G.induce S) v := by
    rw [Finset.card_image_of_injective _ hinj, hB.card_eq]; rfl
  rw [← hcard]
  refine card_le_indepNeighborsCard G v.1 (B.image f) ?_ ?_
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact x.2
  · intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
    exact hB.isIndepSet hx hy (fun hxy => hab (congrArg f hxy))

/-- **Connectivity lower bound:** for every connected graph `G` and every independent set `I`,
`∑ v, (indepNeighborsCard G v - 1) ≥ |I| - 1`.
Proved by strong induction on `|V(G)|` by deleting a vertex `u ∉ I` and splitting `G - u`
into its connected components. -/
private lemma sum_l_sub_one_ge_indep_sub_one {α : Type*} [Fintype α] [DecidableEq α]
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
    -- Pick a vertex `u ∉ I` (first step of any walk between two distinct vertices of `I`).
    have ⟨u, huI⟩ : ∃ u : β, u ∉ I := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
      obtain ⟨p⟩ := hG a b
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ u _ hau _ => exact ⟨u, fun hu => hI ha hu (G.ne_of_adj hau) hau⟩
    -- Delete `u` and decompose `H = G - u` into its connected components `comp x`.
    let V' := {x : β // x ≠ u}
    let H : SimpleGraph V' := G.induce {x : β | x ≠ u}
    let comp (x : V') : Finset V' := Finset.univ.filter fun y => H.Reachable x y
    have hcomp_self : ∀ x : V', x ∈ comp x := fun x => by
      simp [comp]
    have hcomp_eq : ∀ {x y : V'}, H.Reachable x y → comp x = comp y := fun hxy => by
      ext z; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy.symm.trans, hxy.trans⟩
    let I' : Finset V' := Finset.univ.filter fun x => x.1 ∈ I
    have hI'_card : I'.card = I.card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ?_)
      have hau : a ≠ u := fun h => huI (h ▸ ha)
      exact ⟨⟨a, hau⟩, by simp [I', ha], rfl⟩
    -- Active components of `G - u` meeting `I`.
    let A : Finset (Finset V') := I'.image comp
    have hA_disj : Set.PairwiseDisjoint (A : Set (Finset V')) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
      exact hne (hcomp_eq ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm))
    -- Every active component `C ∈ A` contains a neighbour of `u` in `G`.
    have hex_adj : ∀ C ∈ A, ∃ x ∈ C, G.Adj u x.1 := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x₀, _, rfl⟩
      obtain ⟨p⟩ := hG x₀.1 u
      have hwalk : ∀ {a t : β} (q : G.Walk a t) (ht : t = u) (ha : a ≠ u),
          ∃ x : V', H.Reachable ⟨a, ha⟩ x ∧ G.Adj u x.1 := by
        intro a t q
        induction q with
        | nil => intro ht ha; exact absurd ht ha
        | @cons a b _ hadj rest ihw =>
          intro ht ha
          by_cases hb : b = u
          · exact ⟨⟨a, ha⟩, SimpleGraph.Reachable.refl _, hb ▸ hadj.symm⟩
          · obtain ⟨x, hrx, hux⟩ := ihw ht hb
            have hab : H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
            exact ⟨x, hab.reachable.trans hrx, hux⟩
      obtain ⟨x, hrx, hux⟩ := hwalk p rfl x₀.2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx⟩, hux⟩
    -- Choosing one neighbour of `u` per component in `A` gives an independent set of size `|A|` in `N(u)`.
    have hlu : A.card ≤ indepNeighborsCard G u := by
      let w : Finset V' → β := fun C =>
        if hC : C ∈ A then (hex_adj C hC).choose.1 else u
      have hw_mem : ∀ C (hC : C ∈ A), ∃ x ∈ C, x.1 = w C ∧ G.Adj u (w C) := fun C hC =>
        ⟨(hex_adj C hC).choose, (hex_adj C hC).choose_spec.1,
          by simp [w, hC], by simpa [w, hC] using (hex_adj C hC).choose_spec.2⟩
      have hcard_img : (A.image w).card = A.card := by
        refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq => ?_
        obtain ⟨x₁, hx₁, hx₁w, _⟩ := hw_mem C₁ hC₁
        obtain ⟨x₂, hx₂, hx₂w, _⟩ := hw_mem C₂ hC₂
        have hx : x₁ = x₂ := Subtype.ext (hx₁w.trans (heq.trans hx₂w.symm))
        by_contra hne
        exact Finset.disjoint_left.mp (hA_disj hC₁ hC₂ hne) hx₁ (hx ▸ hx₂)
      rw [← hcard_img]
      refine card_le_indepNeighborsCard G u (A.image w) ?_ ?_
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨C, hC, rfl⟩
        exact (hw_mem C hC).choose_spec.2.2
      · intro v₁ hv₁ v₂ hv₂ hne hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨C₂, hC₂, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h => hne (congrArg w h)
        obtain ⟨x₁, hx₁, hx₁w, _⟩ := hw_mem C₁ hC₁
        obtain ⟨x₂, hx₂, hx₂w, _⟩ := hw_mem C₂ hC₂
        have hHadj : H.Adj x₁ x₂ := by change G.Adj x₁.1 x₂.1; rwa [hx₁w, hx₂w]
        rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
        exact hCne (hcomp_eq (((Finset.mem_filter.mp hx₁).2.trans hHadj.reachable).trans
          (Finset.mem_filter.mp hx₂).2.symm))
    -- Apply the induction hypothesis to each active component `C ∈ A`.
    let S_of (C : Finset V') : Finset β := C.image Subtype.val
    let I_of (C : Finset V') : Finset V' := C.filter fun x => x.1 ∈ I
    have hcomp_ih : ∀ C ∈ A, (I_of C).card - 1 ≤
        ∑ v ∈ S_of C, (indepNeighborsCard G v - 1) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x₀, hx₀I', rfl⟩
      let SC : Set β := (S_of (comp x₀) : Set β)
      let GC : SimpleGraph SC := G.induce SC
      have hSC_conn : GC.Connected := by
        refine { preconnected := ?_,
                 nonempty := ⟨⟨x₀.1, Finset.mem_image_of_mem _ (hcomp_self x₀)⟩⟩ }
        intro a b
        rcases Finset.mem_image.mp a.2 with ⟨xa, hxa, hxa_eq⟩
        rcases Finset.mem_image.mp b.2 with ⟨xb, hxb, hxb_eq⟩
        obtain ⟨p⟩ := (Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2
        have hlift : ∀ {y z : V'} (q : H.Walk y z),
            y ∈ comp x₀ → z ∈ comp x₀ →
            ∀ (ay : SC) (az : SC), ay.1 = y.1 → az.1 = z.1 → GC.Reachable ay az := by
          intro y z q
          induction q with
          | nil =>
            intro _ _ ay az hay haz
            have : ay = az := Subtype.ext (hay.trans haz.symm)
            rw [this]
          | @cons y w z hyw rest ihl =>
            intro hy hz ay az hay haz
            have hw : w ∈ comp x₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans hyw.reachable⟩
            let aw : SC := ⟨w.1, Finset.mem_image_of_mem _ hw⟩
            have hadj : GC.Adj ay aw := by
              change G.Adj ay.1 w.1; rw [hay]; exact hyw
            exact hadj.reachable.trans (ihl hw hz aw az rfl haz)
        exact hlift p hxa hxb a b hxa_eq.symm hxb_eq.symm
      have hu_notSC : u ∉ S_of (comp x₀) := by
        intro huS
        rcases Finset.mem_image.mp huS with ⟨x, _, hxu⟩
        exact x.2 hxu
      have hSC_lt : Fintype.card SC < n := by
        have hce : Fintype.card SC = (S_of (comp x₀)).card :=
          (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe)).trans
            (Fintype.card_coe (S_of (comp x₀)))
        rw [hce, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => hu_notSC (by rw [h]; exact Finset.mem_univ u)⟩)
      let JC : Finset SC := Finset.univ.filter fun v => v.1 ∈ I
      have hJC_indep : GC.IsIndepSet (JC : Set SC) := fun a ha b hb hne hadj =>
        hI (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (fun h => hne (Subtype.ext h)) hadj
      have hJC_card : JC.card = (I_of (comp x₀)).card := by
        refine Finset.card_bij (fun (v : SC) hv =>
          ⟨v.1, fun h => hu_notSC (h ▸ v.2)⟩) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_image.mp v.2 with ⟨x, hx, hxv⟩
          have hx' : (⟨v.1, fun h => hu_notSC (h ▸ v.2)⟩ : V') = x := Subtype.ext hxv.symm
          exact Finset.mem_filter.mpr ⟨hx' ▸ hx, (Finset.mem_filter.mp hv).2⟩
        · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxC, hxI⟩
          exact ⟨⟨x.1, Finset.mem_image_of_mem _ hxC⟩, by simp [JC, hxI], Subtype.ext rfl⟩
      have hstep := ih (Fintype.card SC) hSC_lt GC rfl hSC_conn JC hJC_indep
      calc (I_of (comp x₀)).card - 1 = JC.card - 1 := by rw [hJC_card]
        _ ≤ ∑ v : SC, (indepNeighborsCard GC v - 1) := hstep
        _ ≤ ∑ v : SC, (indepNeighborsCard G v.1 - 1) :=
            Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (indepNeighborsCard_induce_le G SC v) 1
        _ = ∑ v ∈ S_of (comp x₀), (indepNeighborsCard G v - 1) := by
            dsimp only [SC]
            exact Finset.sum_coe_sort (S_of (comp x₀)) (fun v => indepNeighborsCard G v - 1)
    -- Combine `u` with all active components `C ∈ A`.
    have hI_part : ∑ C ∈ A, (I_of C).card = I.card := by
      have hbiU : A.biUnion I_of = I' := by
        ext x; simp only [Finset.mem_biUnion, I_of, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, _, hxI⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩
        · intro hxI'
          exact ⟨comp x, Finset.mem_image_of_mem _ hxI', hcomp_self x, (Finset.mem_filter.mp hxI').2⟩
      have hI_disj : Set.PairwiseDisjoint (A : Set (Finset V')) I_of :=
        fun C₁ hC₁ C₂ hC₂ hne =>
          (hA_disj hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← hI'_card, ← hbiU, Finset.card_biUnion hI_disj]
    have hI_pos : ∀ C ∈ A, 1 ≤ (I_of C).card := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hxI', rfl⟩
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hcomp_self x, (Finset.mem_filter.mp hxI').2⟩⟩
    have hA_pos : 1 ≤ A.card := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I'.card)
      exact Finset.one_le_card.mpr ⟨comp x, Finset.mem_image_of_mem _ hx⟩
    have hsum_I_sub : ∑ C ∈ A, ((I_of C).card - 1) + A.card = I.card := by
      have hA_sum : A.card = ∑ _C ∈ A, (1 : ℕ) := by simp
      rw [← hI_part, hA_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C hC => Nat.sub_add_cancel (hI_pos C hC)
    have hS_disj : Set.PairwiseDisjoint (A : Set (Finset V')) S_of := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, heq⟩
      exact Finset.disjoint_left.mp (hA_disj hC₁ hC₂ hne) hx₁ (Subtype.ext heq ▸ hx₂)
    have hu_not_biU : u ∉ A.biUnion S_of := by
      intro huB
      rcases Finset.mem_biUnion.mp huB with ⟨C, _, huS⟩
      rcases Finset.mem_image.mp huS with ⟨x, _, hxu⟩
      exact x.2 hxu
    have hsum_le : (indepNeighborsCard G u - 1) +
        ∑ C ∈ A, ∑ v ∈ S_of C, (indepNeighborsCard G v - 1) ≤
        ∑ v : β, (indepNeighborsCard G v - 1) := by
      rw [← Finset.sum_biUnion hS_disj,
          ← Finset.sum_insert (f := fun v => indepNeighborsCard G v - 1) hu_not_biU]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_ih := Finset.sum_le_sum hcomp_ih
    omega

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
  have hle : G.degree v ≤ Fintype.card α - 1 := by
    have := G.degree_lt_card_verts v; omega
  rw [SimpleGraph.degree_compl]; omega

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
    obtain ⟨I, hI⟩ := exists_isNIndepSet_indepNum G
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
      obtain ⟨u, hadj⟩ := exists_neighbor_of_connected G h (by omega) v₀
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
