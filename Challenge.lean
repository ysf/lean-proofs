/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib

/-!
# Written on the Wall II: Conjecture 107 (Challenge Statement)

Statement of Graffiti.pc / *Written on the Wall II* Conjecture 107 (E. DeLaViña),
refuting the claimed upper bound on the independence number `α(G)` of a connected
finite simple graph with at least two vertices in terms of the maximum even-distance
count and the average positive distance from the periphery `B`.

All terms in this Challenge statement use ordinary Mathlib4 definitions directly:
- `G.indepNum`: the independence number `α(G)`;
- `B`: the periphery `{v | G.eccent v = G.ediam}`;
- `dist_even(v)`: the number of vertices `w` with `Even (G.dist v w)`;
- `avgB`: the average of positive distances `G.dist b v` over ordered pairs `(b, v)` with `b ∈ B`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

open scoped Classical in
/--
Refutation of Written on the Wall II Conjecture 107: it is false that every connected
nontrivial finite simple graph `G` satisfies
`α(G) ≤ (max_v dist_even(v)) * ⌈dist_avg(B, V) / 2⌉`, where `B` is the periphery of `G`.
-/
theorem conjecture107_disproof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => G.eccent v = G.ediam
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤
        Finset.univ.sup (fun v => (Finset.univ.filter fun w => Even (G.dist v w)).card) *
          ⌈avgB / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture107
