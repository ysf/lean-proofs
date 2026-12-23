/-
SPDX-License-Identifier: Apache-2.0

This file reuses and adapts definitions from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace SimpleGraph` (`maxEccentricityVertices`, `distEven`, `isInducedPath`, `path`,
  `IsPathCover`, `pathCoverNumber`, `Ls`, `pendantVertices`, `internalEdges`,
  `indepNeighborsCard`, `indepNeighbors`, `averageIndepNeighbors`, `l`):
  adapted from `FormalConjectures/WrittenOnTheWallII/`
  Copyright 2025-2026 The Formal Conjectures Authors.
- `namespace Set` (`Set.partialDensity`, `Set.HasDensity`):
  reused from `FormalConjecturesForMathlib/Data/Set/Density.lean`
  Copyright 2025 The Formal Conjectures Authors.

Upstream notice (preserved verbatim from `google-deepmind/formal-conjectures`):
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Local adaptations (standalone Mathlib4 packaging):
Copyright (c) 2026 ysf; likewise licensed under the Apache License, Version 2.0.
Full license text is included in `THIRD_PARTY_LICENSES/APACHE-2.0.txt`.
(Original proof files in this repository are separately licensed under CC-BY-NC-4.0; see `LICENSE`.)
-/
module

public import Mathlib

/-!
# Shared Graph & Density Definitions

Standard definitions matching `google-deepmind/formal-conjectures` over pure Mathlib4.
-/

@[expose] public section

-- Adapted from `google-deepmind/formal-conjectures`,
-- `FormalConjectures/WrittenOnTheWallII/` (Copyright 2025-2026 The Formal Conjectures Authors, Apache-2.0).
namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity (the periphery of `G`). -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- `distEven G v` counts the vertices at even distance from `v` in `G` (including `v`). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: the number of vertices of a largest induced path of `G`. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- A family of vertex-disjoint paths covering all vertices of `G`. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- The set of pendant vertices (leaves) of `G`: vertices of degree 1. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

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

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjecturesForMathlib/Data/Set/Density.lean` (Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
namespace Set

open Filter
open scoped Topology

/-- Partial natural density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- `HasDensity S α A` means the partial densities of `S` relative to `A` tend to `α`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set
