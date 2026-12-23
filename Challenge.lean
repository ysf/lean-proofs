/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib

/-!
# Written on the Wall II: Conjecture 111 (Challenge Statement)

Verbatim statement of `FormalConjectures/WrittenOnTheWallII/GraphConjecture111.lean` over pure
Mathlib4:
- `WrittenOnTheWallII.GraphConjecture111.conjecture111`
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods. -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture111

open SimpleGraph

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
  sorry

end WrittenOnTheWallII.GraphConjecture111
