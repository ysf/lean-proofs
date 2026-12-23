/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib
import LeanProofs.WOWII107

/-!
# Written on the Wall II: Conjecture 107 (Solution)

Supplies the kernel-verified disproof of `WrittenOnTheWallII.GraphConjecture107.conjecture107_disproof`
from `LeanProofs.WOWII107`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

open scoped Classical in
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
  intro hall
  apply WrittenOnTheWallII.GraphConjecture107.conjecture107
  intro α _ _ _ G _ hG
  simpa only [SimpleGraph.maxEccentricityVertices, Set.mem_ofPred_eq, SimpleGraph.distEven] using
    hall α G hG

end WrittenOnTheWallII.GraphConjecture107
