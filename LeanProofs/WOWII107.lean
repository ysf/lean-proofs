/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import FormalConjecturesUtil

/-!
# Written on the Wall II: Conjecture 107

Kernel-verified disproof of WOWII Conjecture 107 via a connected 10-vertex, 15-edge
counterexample (`α(G) ≥ 6`, `max_v dist_even(v) = 5`, `dist_avg(B, V) = 2`, yielding
`6 ≤ 5 * ⌈2 / 2⌉ = 5`, contradiction).

See `proofs/WOWII107/PROOF.md` for the walkthrough.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

/-- The 15 edges of the 10-vertex counterexample graph. -/
private def adjPairs : List (Fin 10 × Fin 10) :=
  [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9),
   (4, 7), (4, 8), (4, 9), (5, 9), (6, 7), (6, 8), (6, 9)]

private def adjBool (u v : Fin 10) : Bool :=
  adjPairs.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- Counterexample graph on `Fin 10` with independent set `{0, 1, 2, 3, 4, 5}` of size 6. -/
private def counterexampleGraph : SimpleGraph (Fin 10) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun v => by revert v; decide⟩

private instance : DecidableRel counterexampleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

/-- Direct 0/1/2/3-hop distance formula (exact because the graph has diameter 3). -/
private def distFn (u v : Fin 10) : ℕ :=
  if u = v then 0
  else if adjBool u v then 1
  else if (List.finRange 10).any (fun w => adjBool u w && adjBool w v) then 2
  else 3

private def eccFn (u : Fin 10) : ℕ := Finset.univ.sup (distFn u)
private def peripheryFn : Finset (Fin 10) := Finset.univ.filter fun v => eccFn v = 3
private def posPairsFn : Finset (Fin 10 × Fin 10) :=
  (peripheryFn ×ˢ Finset.univ).filter fun p => 0 < distFn p.1 p.2

/-- Every vertex is either `6`, adjacent to `6`, or adjacent to `9` (which is adjacent to `6`). -/
@[category API, AMS 5]
private theorem counterexampleGraph_connected : counterexampleGraph.Connected := by
  have hcover : ∀ w : Fin 10,
      w = 6 ∨ counterexampleGraph.Adj w 6 ∨
        (counterexampleGraph.Adj w 9 ∧ counterexampleGraph.Adj 9 6) := by
    decide
  have h6 : ∀ w : Fin 10, counterexampleGraph.Reachable w 6 := fun w => by
    rcases hcover w with rfl | hw6 | ⟨hw9, h96⟩
    · exact SimpleGraph.Reachable.refl 6
    · exact hw6.reachable
    · exact hw9.reachable.trans h96.reachable
  exact SimpleGraph.Connected.mk fun u v => (h6 u).trans (h6 v).symm

@[category API, AMS 5]
private theorem distFn_le_three (u v : Fin 10) : distFn u v ≤ 3 := by revert u v; decide

/-- The graph distance agrees with the 3-hop formula `distFn` on every pair of vertices. -/
@[category API, AMS 5]
private theorem dist_eq_distFn (u v : Fin 10) : counterexampleGraph.dist u v = distFn u v := by
  apply le_antisymm
  · have h0 : ∀ a b : Fin 10, distFn a b = 0 → a = b := by decide
    have h1 : ∀ a b : Fin 10, distFn a b = 1 → counterexampleGraph.Adj a b := by decide
    have h2 : ∀ a b : Fin 10, distFn a b = 2 →
        ∃ w : Fin 10, counterexampleGraph.Adj a w ∧ counterexampleGraph.Adj w b := by decide
    have h3 : ∀ a b : Fin 10, distFn a b = 3 →
        ∃ w₁ w₂ : Fin 10, counterexampleGraph.Adj a w₁ ∧
          counterexampleGraph.Adj w₁ w₂ ∧ counterexampleGraph.Adj w₂ b := by decide
    match hd : distFn u v with
    | 0 => rw [h0 u v hd, SimpleGraph.dist_self]
    | 1 => exact SimpleGraph.dist_le (.cons (h1 u v hd) .nil)
    | 2 =>
        obtain ⟨w, e1, e2⟩ := h2 u v hd
        exact SimpleGraph.dist_le (.cons e1 (.cons e2 .nil))
    | 3 =>
        obtain ⟨w₁, w₂, e1, e2, e3⟩ := h3 u v hd
        exact SimpleGraph.dist_le (.cons e1 (.cons e2 (.cons e3 .nil)))
    | _ + 4 => exact absurd (distFn_le_three u v) (by omega)
  · obtain ⟨p, hp⟩ := counterexampleGraph_connected.exists_walk_length_eq_dist u v
    rw [← hp]
    have hle1 : ∀ a b : Fin 10, counterexampleGraph.Adj a b → distFn a b ≤ 1 := by decide
    have hle2 : ∀ a w b : Fin 10,
        counterexampleGraph.Adj a w → counterexampleGraph.Adj w b → distFn a b ≤ 2 := by decide
    match p with
    | .nil => simp [distFn]
    | .cons e1 .nil => simpa using hle1 u v e1
    | .cons e1 (.cons e2 .nil) => simpa using hle2 u _ v e1 e2
    | .cons _ (.cons _ (.cons _ _)) =>
        have := distFn_le_three u v
        simp only [SimpleGraph.Walk.length_cons]
        omega

@[category API, AMS 5]
private theorem edist_eq_distFn (u v : Fin 10) :
    counterexampleGraph.edist u v = (distFn u v : ℕ∞) := by
  rw [← (counterexampleGraph_connected.preconnected u v).coe_dist_eq_edist, dist_eq_distFn]

/-- `{0, 1, 2, 3, 4, 5}` is an independent set of size 6, so `6 ≤ α(G)`. -/
@[category API, AMS 5]
private theorem six_le_indepNum : 6 ≤ counterexampleGraph.indepNum := by
  let S : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}
  have hdec : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ counterexampleGraph.Adj u v := by decide
  have hS : counterexampleGraph.IsIndepSet (S : Set (Fin 10)) := fun u hu v hv => hdec u hu v hv
  have hcard : S.card = 6 := by decide
  rw [← hcard]
  exact hS.card_le_indepNum

/-- Every vertex has at most 5 vertices at even distance (in fact, exactly 5). -/
@[category API, AMS 5]
private theorem distEven_le_five (v : Fin 10) : counterexampleGraph.distEven v ≤ 5 := by
  unfold SimpleGraph.distEven
  have heq :
      (Finset.univ.filter fun w => Even (counterexampleGraph.dist v w)) =
      (Finset.univ.filter fun w => distFn v w % 2 = 0) := by
    ext w; simp [dist_eq_distFn, Nat.even_iff]
  rw [heq]; clear heq; revert v; decide

@[category API, AMS 5]
private theorem eccent_eq_eccFn (u : Fin 10) : counterexampleGraph.eccent u = (eccFn u : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]; intro v; rw [edist_eq_distFn]
    exact_mod_cast Finset.le_sup (f := distFn u) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 10)) Finset.univ_nonempty (distFn u)
    rw [show eccFn u = distFn u v from hv, ← edist_eq_distFn]
    exact SimpleGraph.edist_le_eccent

@[category API, AMS 5]
private theorem ediam_eq_three : counterexampleGraph.ediam = (3 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]; intro u v; rw [edist_eq_distFn]
    exact_mod_cast distFn_le_three u v
  · have h05 : counterexampleGraph.edist 0 5 = 3 := by
      rw [edist_eq_distFn, show distFn 0 5 = 3 by decide]
      rfl
    exact h05 ▸ SimpleGraph.edist_le_ediam

@[category API, AMS 5]
private theorem posPairsFn_sum : (∑ p ∈ posPairsFn, distFn p.1 p.2) = 144 := by decide

@[category API, AMS 5]
private theorem posPairsFn_card : posPairsFn.card = 72 := by decide

open scoped Classical in
/-- Over the 8 periphery vertices (`B = {0,1,2,3,4,5,7,8}`), the 72 positive distances sum to 144,
so `dist_avg(B, V) = 144 / 72 = 2`. -/
@[category API, AMS 5]
private theorem avgB_eq_two :
    let B := Finset.univ.filter fun v => v ∈ counterexampleGraph.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < counterexampleGraph.dist p.1 p.2
    (∑ p ∈ PB, (counterexampleGraph.dist p.1 p.2 : ℝ)) / PB.card = 2 := by
  have hB :
      (Finset.univ.filter fun v => v ∈ counterexampleGraph.maxEccentricityVertices) =
        peripheryFn := by
    ext v
    simp only [peripheryFn, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.maxEccentricityVertices, Set.mem_ofPred_eq, eccent_eq_eccFn, ediam_eq_three]
    norm_cast
  have hPB :
      (((Finset.univ.filter fun v => v ∈ counterexampleGraph.maxEccentricityVertices) ×ˢ
          Finset.univ).filter fun p => 0 < counterexampleGraph.dist p.1 p.2) =
        posPairsFn := by
    rw [hB]; ext p; simp [posPairsFn, dist_eq_distFn]
  dsimp only
  rw [hPB]
  have hsum : (∑ p ∈ posPairsFn, (counterexampleGraph.dist p.1 p.2 : ℝ)) = 144 := by
    simp only [dist_eq_distFn]; exact_mod_cast posPairsFn_sum
  rw [hsum, posPairsFn_card]
  norm_num

open scoped Classical in
/-- Disproof of Written on the Wall II Conjecture 107. -/
@[category research solved, AMS 5]
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := by
  intro hall
  have h := hall (Fin 10) counterexampleGraph counterexampleGraph_connected
  dsimp only at h
  rw [avgB_eq_two, show ⌈(2 : ℝ) / 2⌉ = 1 by norm_num, mul_one] at h
  have hind : (6 : ℤ) ≤ (counterexampleGraph.indepNum : ℤ) := by exact_mod_cast six_le_indepNum
  have hsup : ((Finset.univ.sup (fun v => counterexampleGraph.distEven v) : ℕ) : ℤ) ≤ 5 := by
    exact_mod_cast Finset.sup_le fun v _ => distEven_le_five v
  omega

end WrittenOnTheWallII.GraphConjecture107
