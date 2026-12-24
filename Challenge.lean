/-
SPDX-License-Identifier: Apache-2.0

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace SimpleGraph` (`SimpleGraph.EdgesAdjacent`, `SimpleGraph.IsProperEdgeColoring`,
  `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex`):
  reused verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/ChromaticIndex.lean`
  Copyright 2026 The Formal Conjectures Authors.
- `namespace OverfullConjecture` (`OverfullConjecture.overfull_conjecture.variants.vizing`):
  reused verbatim from `FormalConjectures/Wikipedia/OverfullConjecture.lean`
  Copyright 2026 The Formal Conjectures Authors.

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
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def EdgesAdjacent (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

def IsProperEdgeColoring {α : Type*} (c : G.EdgeLabeling α) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → EdgesAdjacent e.val f.val → c e ≠ c f

def EdgeColorable (n : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n), G.IsProperEdgeColoring c

noncomputable def chromaticIndex : ℕ :=
  sInf {n | G.EdgeColorable n}

end SimpleGraph

namespace OverfullConjecture

open SimpleGraph

theorem overfull_conjecture.variants.vizing
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex ∧ G.chromaticIndex ≤ G.maxDegree + 1 := by
  sorry

end OverfullConjecture
