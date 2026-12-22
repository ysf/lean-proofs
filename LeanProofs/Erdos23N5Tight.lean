/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 23 (n = 5 Tightness)

Kernel-verified proof of `Erdos23.erdos_23.variants.n5_tight` via an explicit
GF(5) decomposition of the balanced 5-cycle blow-up `C_5[5]` on `Fin 25` into
25 pairwise edge-disjoint 5-cycles.

See `proofs/Erdos23/PROOF.md` for the walkthrough.
-/

@[expose] public section

open SimpleGraph

namespace Erdos23

/-- Cyclic adjacency on the 5 parts of `C_5`. -/
private def partAdj (p q : Fin 5) : Prop :=
  (p.val + 1) % 5 = q.val ∨ (q.val + 1) % 5 = p.val

private instance : DecidableRel partAdj :=
  fun p q => inferInstanceAs (Decidable ((p.val + 1) % 5 = q.val ∨ (q.val + 1) % 5 = p.val))

private def partOf (u : Fin 25) : Fin 5 := ⟨u.val / 5, by omega⟩

private def mkVertex (p idx : Fin 5) : Fin 25 := ⟨5 * p.val + idx.val, by omega⟩

/-- The balanced 5-blow-up `C_5[5]` on `Fin 25`: 5 independent parts of size 5,
with complete bipartite edges between cyclically adjacent parts. -/
private def blowupC5_25 : SimpleGraph (Fin 25) where
  Adj u v := partAdj (partOf u) (partOf v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by unfold partAdj at h; omega⟩

/-- `C_5[5]` is triangle-free because `C_5` has no triangles. -/
@[category API, AMS 5]
private theorem blowupC5_25_cliqueFree : blowupC5_25.CliqueFree 3 := by
  have hno3 : ∀ p q r : Fin 5, ¬ (partAdj p q ∧ partAdj q r ∧ partAdj r p) := by decide
  intro s hs
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :
      ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    exact ⟨u, by simp, v, by simp, w, by simp, huv, huw, hvw⟩
  exact hno3 (partOf u) (partOf v) (partOf w) ⟨hs.1 hu hv huv, hs.1 hv hw hvw, hs.1 hw hu huw.symm⟩

/-- The `i`-th vertex of the `(a, b)`-th 5-cycle in the GF(5) edge-disjoint decomposition of `C_5[5]`. -/
private def cycleVert (a b i : Fin 5) : Fin 25 :=
  match i.val with
  | 0 => mkVertex 0 a
  | 1 => mkVertex 1 b
  | 2 => mkVertex 2 ⟨(a.val + b.val) % 5, by omega⟩
  | 3 => mkVertex 3 ⟨(a.val + 2 * b.val) % 5, by omega⟩
  | _ => mkVertex 4 ⟨(a.val + 3 * b.val) % 5, by omega⟩

private def nextIdx (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩

private def cycleEdge (a b i : Fin 5) : Sym2 (Fin 25) :=
  s(cycleVert a b i, cycleVert a b (nextIdx i))

@[category API, AMS 5]
private theorem cycleEdge_adj (a b i : Fin 5) :
    blowupC5_25.Adj (cycleVert a b i) (cycleVert a b (nextIdx i)) := by
  change partAdj (partOf (cycleVert a b i)) (partOf (cycleVert a b (nextIdx i)))
  unfold partAdj partOf
  fin_cases i <;> simp [cycleVert, nextIdx, mkVertex] <;> omega

/-- The 25 5-cycles indexed by `(a, b) ∈ Fin 5 × Fin 5` are pairwise edge-disjoint:
comparing vertex parts forces `i₁ = i₂`, and solving the invertible `2 × 2` linear system
over `ℤ/5ℤ` recovers `(a₁, b₁) = (a₂, b₂)`. -/
@[category API, AMS 5]
private theorem cycleEdge_unique_cycle (a₁ b₁ i₁ a₂ b₂ i₂ : Fin 5)
    (h : cycleEdge a₁ b₁ i₁ = cycleEdge a₂ b₂ i₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hpart : ∀ a b i : Fin 5, (cycleVert a b i).val / 5 = i.val := by
    intro a b i; fin_cases i <;> simp [cycleVert, mkVertex] <;> omega
  rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hi : i₁ = i₂ := by
      have h1 := congrArg (fun x : Fin 25 => x.val / 5) hu
      rw [hpart, hpart] at h1
      exact Fin.ext h1
    subst hi
    have hm1 := congrArg (fun x : Fin 25 => x.val % 5) hu
    have hm2 := congrArg (fun x : Fin 25 => x.val % 5) hv
    fin_cases i₁ <;> simp [cycleVert, nextIdx, mkVertex] at hm1 hm2 <;>
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exfalso
    have h1 := congrArg (fun x : Fin 25 => x.val / 5) hu
    have h2 := congrArg (fun x : Fin 25 => x.val / 5) hv
    rw [hpart, hpart] at h1 h2
    simp only [nextIdx] at h1 h2
    omega

/-- Every 2-coloring of `Fin 25` must assign equal colors to the endpoints of at least one
edge of every 5-cycle. -/
@[category API, AMS 5]
private theorem exists_monochromatic_cycleEdge (c : Fin 25 → Fin 2) (a b : Fin 5) :
    ∃ i : Fin 5, c (cycleVert a b i) = c (cycleVert a b (nextIdx i)) := by
  by_contra h
  push Not at h
  have h0 := Fin.val_ne_of_ne (h 0)
  have h1 := Fin.val_ne_of_ne (h 1)
  have h2 := Fin.val_ne_of_ne (h 2)
  have h3 := Fin.val_ne_of_ne (h 3)
  have h4 := Fin.val_ne_of_ne (h 4)
  have hn0 : nextIdx 0 = 1 := rfl
  have hn1 : nextIdx 1 = 2 := rfl
  have hn2 : nextIdx 2 = 3 := rfl
  have hn3 : nextIdx 3 = 4 := rfl
  have hn4 : nextIdx 4 = 0 := rfl
  rw [hn0] at h0; rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3; rw [hn4] at h4
  omega

open scoped Classical in
/--
There exists a triangle-free graph on `Fin 25` such that at least 25 edges must be removed
to make it bipartite (Erdős Problem 23, `n = 5` tightness).
-/
@[category research solved, AMS 5]
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  refine ⟨blowupC5_25, blowupC5_25_cliqueFree, fun H _ hBip => ?_⟩
  obtain ⟨col⟩ := hBip
  have hmiss : ∀ p : Fin 5 × Fin 5,
      ∃ i : Fin 5, cycleEdge p.1 p.2 i ∈ blowupC5_25.edgeFinset \ H.edgeFinset := by
    intro ⟨a, b⟩
    obtain ⟨i, hi⟩ := exists_monochromatic_cycleEdge col a b
    refine ⟨i, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (cycleEdge_adj a b i)
    · intro hmem
      have hadj : H.Adj (cycleVert a b i) (cycleVert a b (nextIdx i)) :=
        SimpleGraph.mem_edgeFinset.mp hmem
      exact col.valid hadj hi
  let pick : Fin 5 × Fin 5 → Sym2 (Fin 25) := fun p => cycleEdge p.1 p.2 (Classical.choose (hmiss p))
  have hsub : Finset.univ.image pick ⊆ blowupC5_25.edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
    exact Classical.choose_spec (hmiss p)
  have hinj : Function.Injective pick := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    obtain ⟨ha, hb⟩ := cycleEdge_unique_cycle _ _ _ _ _ _ heq
    exact Prod.ext ha hb
  have hcard : (Finset.univ.image pick).card = 25 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  calc
    25 = (Finset.univ.image pick).card := hcard.symm
    _ ≤ (blowupC5_25.edgeFinset \ H.edgeFinset).card := Finset.card_le_card hsub

end Erdos23
