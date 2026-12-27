/-
SPDX-License-Identifier: CC-BY-NC-4.0 AND Apache-2.0
Copyright (c) 2026 ysf

Original proofs and helper lemmas in this file are licensed under the Creative Commons
Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0); see LICENSE.

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures) under the Apache License, Version 2.0:
- `namespace Set` (`Set.partialDensity`, `Set.HasDensity`):
  reused from `FormalConjecturesForMathlib/Data/Set/Density.lean`
  Copyright 2025 The Formal Conjectures Authors.
- `namespace Erdos50` (`Erdos50.IsDistributionOfPhiRatio`, `Erdos50.erdos_50_schoenberg`):
  reused from `FormalConjectures/ErdosProblems/50.lean`
  Copyright 2026 The Formal Conjectures Authors.

Upstream notice (preserved verbatim from `google-deepmind/formal-conjectures`):
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import LeanProofs.Defs

/-!
# Erdős Problem 50 (Schoenberg's 1928 Theorem)

Elementary, self-contained proof of Schoenberg's 1928 theorem (`Erdos50.erdos_50_schoenberg`):
there exists a function `f : ℝ → ℝ` such that for every `c ∈ [0, 1]`, the set
`{n : ℕ | (φ n : ℝ) < c * n}` has natural density `f c`.

## Proof architecture (zero measure theory, zero PNT, zero integrals)
1. **Truncated Euler ratio** `phiRatioY y n = ∏_{p ≤ y, p ∣ n} (1 - 1 / p)`, periodic modulo
   the primorial `P(y) = ∏_{p ≤ y} p`, with exact periodic density `F_y y c` increasing in `y`.
   Set `F c = sSup {F_y y c | y : ℕ}`.
2. **Tail Markov bound**: writing `(φ n : ℝ) / n = phiRatioY y n * exp (-R_y y n)` for `n ≥ 1`,
   `R_y y n = ∑_{p ∣ n, p > y} (-log (1 - 1 / p))` has average over `[1, b)` bounded by
   `∑_{k ∈ (y, b]} 2 / k^2 ≤ 2 / y`, giving a Markov tail bound `2 / (y * δ)`.
3. **Right-continuity of `F` on `(0, ∞)`**: assuming a right jump `∀ η > 0, F c + ε < F (c + η)`,
   we pick a finite set `Q` of large primes (`q > 4 / ε`, `∑_{q ∈ Q} 1 / q > 4 / ε`, proved
   elementarily via squarefree-times-square counting), choose `η = c / (max Q + 1)^2` so the
   scaled intervals `[(1 - 1 / q) c, (1 - 1 / q)(c + η))` are pairwise disjoint, and apply CRT
   splitting modulo `P(y) = q * M_q` to obtain `1 ≥ (ε / 2) * ∑_{q ∈ Q} 1 / q > 2`, contradiction.
4. **Sandwich**: combining the lower bound `F_y y₁ c` with the upper bound
   `F (c + η) + 2 / (y₂ * δ)` yields `HasDensity {n | φ n < c * n} (F c)` for all `c ∈ [0, 1]`.
-/

@[expose] public section

open Filter Set Topology
open scoped Nat Topology

namespace Erdos50

def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)

section SchoenbergProof

open scoped BigOperators Classical

/-! ### Part 1: Basic Finset and Periodic Density Helpers -/

/-- Product of numbers in `[0, 1]` is at most `1`. -/
lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Rewrite `partialDensity` on `ℕ` in terms of `Finset.range` filtering. -/
lemma partialDensity_eq_filter_card (S : Set ℕ) (b : ℕ) :
    S.partialDensity Set.univ b =
      (((Finset.range b).filter (· ∈ S)).card : ℝ) / (b : ℝ) := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have h1 : S ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
    ext x
    simp [Set.mem_Iio, and_comm]
  have h2 : (Set.Iio b).ncard = b := by
    rw [show Set.Iio b = ↑(Finset.range b) by ext x; simp [Set.mem_Iio]]
    simp
  rw [h1, Set.ncard_coe_finset, h2]

/-- Exact block counting for an `L`-periodic subset of `ℕ`. -/
lemma periodic_blocks_card {S : Set ℕ} {L : ℕ}
    (hper : ∀ n : ℕ, n + L ∈ S ↔ n ∈ S) (m : ℕ) :
    ((Finset.range (m * L)).filter (· ∈ S)).card =
      m * ((Finset.range L).filter (· ∈ S)).card := by
  have hper_mul : ∀ k r : ℕ, k * L + r ∈ S ↔ r ∈ S := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have : (k + 1) * L + r = (k * L + r) + L := by ring
      rw [this, hper, ih]
  set c : ℕ := ((Finset.range L).filter (· ∈ S)).card
  have hblock : ∀ k : ℕ, ((Finset.Ico (k * L) ((k + 1) * L)).filter (· ∈ S)).card = c := by
    intro k
    have himg : (Finset.Ico (k * L) ((k + 1) * L)).filter (· ∈ S) =
        ((Finset.range L).filter (· ∈ S)).image (fun j => k * L + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxS⟩
        have hkx : x < k * L + L := by linarith
        refine ⟨x - k * L, ⟨by omega, ?_⟩, by omega⟩
        have hsum : k * L + (x - k * L) = x := by omega
        exact (hper_mul k (x - k * L)).mp (hsum.symm ▸ hxS)
      · rintro ⟨j, ⟨hj, hjS⟩, rfl⟩
        exact ⟨⟨by omega, by nlinarith⟩, (hper_mul k j).mpr hjS⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.range ((m + 1) * L)).filter (· ∈ S) =
        ((Finset.range (m * L)).filter (· ∈ S)) ∪
        ((Finset.Ico (m * L) ((m + 1) * L)).filter (· ∈ S)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, hxS⟩
        by_cases hlt : x < m * L
        · exact Or.inl ⟨hlt, hxS⟩
        · exact Or.inr ⟨⟨by omega, hx⟩, hxS⟩
      · rintro (⟨hx, hxS⟩ | ⟨⟨_, hx⟩, hxS⟩)
        · exact ⟨by nlinarith, hxS⟩
        · exact ⟨hx, hxS⟩
    have hdisj : Disjoint ((Finset.range (m * L)).filter (· ∈ S))
        ((Finset.Ico (m * L) ((m + 1) * L)).filter (· ∈ S)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hblock m]
    ring

/-- Explicit lower and upper bounds on `partialDensity` of an `L`-periodic set. -/
lemma partialDensity_periodic_bounds {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n : ℕ, n + L ∈ S ↔ n ∈ S) {b : ℕ} (hb : 1 ≤ b) :
    (((Finset.range L).filter (· ∈ S)).card : ℝ) / (L : ℝ) - (L : ℝ) / (b : ℝ) ≤
      S.partialDensity Set.univ b ∧
    S.partialDensity Set.univ b ≤
      (((Finset.range L).filter (· ∈ S)).card : ℝ) / (L : ℝ) + (L : ℝ) / (b : ℝ) := by
  set d : ℝ := (((Finset.range L).filter (· ∈ S)).card : ℝ) / (L : ℝ)
  set c : ℕ := ((Finset.range L).filter (· ∈ S)).card
  set q : ℕ := b / L
  have hqL : q * L + b % L = b := by
    simpa [mul_comm] using Nat.div_add_mod b L
  have hblocks : ((Finset.range (q * L)).filter (· ∈ S)).card = q * c :=
    periodic_blocks_card hper q
  have hsub : (Finset.range (q * L)).filter (· ∈ S) ⊆ (Finset.range b).filter (· ∈ S) :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hlow_nat : q * c ≤ ((Finset.range b).filter (· ∈ S)).card := by
    rw [← hblocks]
    exact Finset.card_le_card hsub
  have hsup : (Finset.range b).filter (· ∈ S) ⊆
      (Finset.range (q * L)).filter (· ∈ S) ∪ Finset.Ico (q * L) b := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hlt : x < q * L
    · exact Or.inl ⟨hlt, hx.2⟩
    · exact Or.inr ⟨by omega, hx.1⟩
  have hhi_nat : ((Finset.range b).filter (· ∈ S)).card ≤ q * c + L := by
    calc ((Finset.range b).filter (· ∈ S)).card
        ≤ ((Finset.range (q * L)).filter (· ∈ S) ∪ Finset.Ico (q * L) b).card :=
          Finset.card_le_card hsup
      _ ≤ ((Finset.range (q * L)).filter (· ∈ S)).card + (Finset.Ico (q * L) b).card :=
          Finset.card_union_le _ _
      _ = q * c + (b - q * L) := by rw [hblocks, Nat.card_Ico]
      _ ≤ q * c + L := by have := Nat.mod_lt b hL; omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hc_le_L : (c : ℝ) ≤ (L : ℝ) := by
    have : c ≤ L := by
      calc c ≤ (Finset.range L).card := Finset.card_filter_le _ _
        _ = L := Finset.card_range L
    exact_mod_cast this
  rw [partialDensity_eq_filter_card]
  constructor
  · have hlow : (q : ℝ) * (c : ℝ) ≤ (((Finset.range b).filter (· ∈ S)).card : ℝ) := by
      exact_mod_cast hlow_nat
    have hdiv_ge : (b : ℝ) / (L : ℝ) - 1 ≤ (q : ℝ) := by
      have hrem : b < (q + 1) * L := by
        have := Nat.mod_lt b hL
        nlinarith
      have hremR : (b : ℝ) < ((q : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hrem
      have := (div_lt_iff₀ hL_pos).mpr hremR
      linarith
    have hnum : ((b : ℝ) / (L : ℝ) - 1) * (c : ℝ) ≤
        (((Finset.range b).filter (· ∈ S)).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg c)).trans hlow
    rw [sub_mul, one_mul] at hnum
    rw [le_div_iff₀ hb_pos]
    have hrewrite : (d - (L : ℝ) / (b : ℝ)) * (b : ℝ) = (b : ℝ) / (L : ℝ) * (c : ℝ) - (L : ℝ) := by
      dsimp only [d, c]
      rw [sub_mul, div_mul_cancel₀ _ hb_pos.ne']
      ring
    linarith
  · have hhi : (((Finset.range b).filter (· ∈ S)).card : ℝ) ≤ (q : ℝ) * (c : ℝ) + (L : ℝ) := by
      exact_mod_cast hhi_nat
    have hdiv_le : (q : ℝ) ≤ (b : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]
      exact_mod_cast Nat.div_mul_le_self b L
    have hmul_le : (q : ℝ) * (c : ℝ) ≤ (b : ℝ) / (L : ℝ) * (c : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg c)
    rw [div_le_iff₀ hb_pos]
    have hrewrite : (d + (L : ℝ) / (b : ℝ)) * (b : ℝ) = (b : ℝ) / (L : ℝ) * (c : ℝ) + (L : ℝ) := by
      dsimp only [d, c]
      rw [add_mul, div_mul_cancel₀ _ hb_pos.ne']
      ring
    linarith

/-- Express the real cardinality of a filtered finite set as a sum of `0`/`1` indicators. -/
lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- If a family `B : ι → Finset α` is pairwise disjoint on `Q` and every `B q ⊆ s`, then the
    sum of cardinalities `∑ q ∈ Q, (B q).card` is at most `s.card`. -/
lemma sum_card_le_card_of_pairwiseDisjoint {ι α : Type*} (Q : Finset ι) (s : Finset α)
    (B : ι → Finset α) (hdisj : Set.PairwiseDisjoint (Q : Set ι) B)
    (hsub : ∀ q ∈ Q, B q ⊆ s) :
    ∑ q ∈ Q, ((B q).card : ℝ) ≤ (s.card : ℝ) := by
  have hsub_u : Q.biUnion B ⊆ s := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨q, hq, hrq⟩
    exact hsub q hq hrq
  have hcard : ∑ q ∈ Q, (B q).card ≤ s.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub_u
  exact_mod_cast hcard

/-- Archimedean threshold bound: for `a : ℝ`, `b > 0`, and any natural `n ≥ ⌈a / b⌉ + 1`,
    we have `a / n < b`. -/
lemma div_nat_lt_of_ceil_div_add_one_le {a b : ℝ} {n : ℕ} (hb : 0 < b)
    (hn : Nat.ceil (a / b) + 1 ≤ n) :
    a / (n : ℝ) < b := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hceil : a / b ≤ (Nat.ceil (a / b) : ℝ) := Nat.le_ceil (a / b)
  have hcast : ((Nat.ceil (a / b) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hcast
  have hn_gt : a / b < (n : ℝ) := by linarith
  have hmul : a < (n : ℝ) * b := (div_lt_iff₀ hb).mp hn_gt
  exact (div_lt_iff₀ hn_pos).mpr (by rw [mul_comm]; exact hmul)

/-- If `A ⊆ B` on positive integers (`n ≥ 1`), then `partialDensity` of `A` exceeds that of
    `B` by at most `1 / b` (accounting for `n = 0`). -/
lemma partialDensity_le_inv_add_of_subset_pos {A B : Set ℕ}
    (hsub : ∀ n : ℕ, 1 ≤ n → n ∈ A → n ∈ B) {b : ℕ} (hb : 1 ≤ b) :
    A.partialDensity Set.univ b ≤ 1 / (b : ℝ) + B.partialDensity Set.univ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub_fin : (Finset.range b).filter (· ∈ A) ⊆
      ({0} : Finset ℕ) ∪ (Finset.range b).filter (· ∈ B) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Finset.mem_union]
    by_cases hn0 : n = 0
    · exact Or.inl (Finset.mem_singleton.mpr hn0)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hn.1, hsub n (Nat.pos_of_ne_zero hn0) hn.2⟩)
  have hcard : ((Finset.range b).filter (· ∈ A)).card ≤
      1 + ((Finset.range b).filter (· ∈ B)).card := by
    calc ((Finset.range b).filter (· ∈ A)).card
        ≤ (({0} : Finset ℕ) ∪ (Finset.range b).filter (· ∈ B)).card := Finset.card_le_card hsub_fin
      _ ≤ ({0} : Finset ℕ).card + ((Finset.range b).filter (· ∈ B)).card := Finset.card_union_le _ _
      _ = 1 + ((Finset.range b).filter (· ∈ B)).card := by rw [Finset.card_singleton]
  rw [partialDensity_eq_filter_card, partialDensity_eq_filter_card, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb_pos.le
  exact_mod_cast hcard

/-- Finite-horizon upper bound on `partialDensity`: if `0 ∉ A` and every positive `n ∈ A`
    either lies in `B` or satisfies an exceptional predicate `P n`, then
    `A.partialDensity Set.univ b ≤ B.partialDensity Set.univ b + |{n ∈ [1, b) | P n}| / b`. -/
lemma partialDensity_le_add_Ico_filter_div {A B : Set ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h0 : 0 ∉ A) (hcov : ∀ n : ℕ, 1 ≤ n → n ∈ A → n ∈ B ∨ P n) {b : ℕ} (hb : 1 ≤ b) :
    A.partialDensity Set.univ b ≤
      B.partialDensity Set.univ b +
      (((Finset.Ico 1 b).filter P).card : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub : (Finset.range b).filter (· ∈ A) ⊆
      (Finset.range b).filter (· ∈ B) ∪ (Finset.Ico 1 b).filter P := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      exact h0 hn.2
    rcases hcov n hn1 hn.2 with hB | hP
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1, hB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hn.1⟩, hP⟩)
  have hcard : ((Finset.range b).filter (· ∈ A)).card ≤
      ((Finset.range b).filter (· ∈ B)).card + ((Finset.Ico 1 b).filter P).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [partialDensity_eq_filter_card, partialDensity_eq_filter_card, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hb_pos.le
  exact_mod_cast hcard

/-! ### Part 2: CRT Sum Splitting -/

/-- If `Nat.Coprime p M` and `f₁`, `f₂` are periodic modulo `p` and `M` respectively, then
    `∑ n ∈ range (p * M), f₁ n * f₂ n = (∑ a ∈ range p, f₁ a) * (∑ b ∈ range M, f₂ b)`. -/
lemma sum_range_mul_of_coprime {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (hcop : p.Coprime M)
    (f₁ f₂ : ℕ → ℝ) (hf₁ : ∀ a b : ℕ, a ≡ b [MOD p] → f₁ a = f₁ b)
    (hf₂ : ∀ a b : ℕ, a ≡ b [MOD M] → f₂ a = f₂ b) :
    ∑ n ∈ Finset.range (p * M), f₁ n * f₂ n =
      (∑ a ∈ Finset.range p, f₁ a) * (∑ b ∈ Finset.range M, f₂ b) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp hM).ne'⟩
  have h1 : ∀ {k : ℕ} [NeZero k] (g : ℕ → ℝ), (∀ a b : ℕ, a ≡ b [MOD k] → g a = g b) →
      ∑ n ∈ Finset.range k, g n = ∑ x : ZMod k, g x.val := by
    intro k hk g hg
    refine Finset.sum_bij (fun n _ => (n : ZMod k)) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : a < k := Finset.mem_range.mp ha
      have hb' : b < k := Finset.mem_range.mp hb
      have hmod : a ≡ b [MOD k] := (ZMod.natCast_eq_natCast_iff a b k).mp hab
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
      exact hmod
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro n hn
      have hn' : n < k := Finset.mem_range.mp hn
      rw [ZMod.val_natCast_of_lt hn']
  have hf12 : ∀ a b : ℕ, a ≡ b [MOD p * M] → f₁ a * f₂ a = f₁ b * f₂ b := by
    intro a b hab
    rw [hf₁ a b (hab.of_dvd (dvd_mul_right p M)), hf₂ a b (hab.of_dvd (dvd_mul_left M p))]
  rw [h1 (fun n => f₁ n * f₂ n) hf12, h1 f₁ hf₁, h1 f₂ hf₂]
  let e : ZMod (p * M) ≃+* ZMod p × ZMod M := ZMod.chineseRemainder hcop
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  have hp_eq : x.val ≡ (e x).1.val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    have hcast : (e x).1 = ZMod.castHom (dvd_mul_right p M) (ZMod p) x := by
      simp [e, ZMod.chineseRemainder]
    rw [hcast, ← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
  have hM_eq : x.val ≡ (e x).2.val [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    have hcast : (e x).2 = ZMod.castHom (dvd_mul_left M p) (ZMod M) x := by
      simp [e, ZMod.chineseRemainder]
    rw [hcast, ← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
  change f₁ x.val * f₂ x.val = f₁ (e x).1.val * f₂ (e x).2.val
  rw [hf₁ _ _ hp_eq, hf₂ _ _ hM_eq]

/-- Exactly one residue in `Finset.range q` (namely `0`) is divisible by `q > 0`. -/
lemma sum_range_ite_dvd {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ Finset.range q, (if q ∣ a then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a ha ha0
    have haq : a < q := Finset.mem_range.mp ha
    simp [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) haq]
  · intro h0
    exact absurd (Finset.mem_range.mpr hq) h0

/-- Exactly `q - 1` residues in `Finset.range q` are not divisible by `q > 0`. -/
lemma sum_range_ite_not_dvd {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ Finset.range q, (if ¬ q ∣ a then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
  have hdvd := sum_range_ite_dvd hq
  have hadd : (∑ a ∈ Finset.range q, (if q ∣ a then (1 : ℝ) else 0)) +
      ∑ a ∈ Finset.range q, (if ¬ q ∣ a then (1 : ℝ) else 0) = (q : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ a ∈ Finset.range q, ((if q ∣ a then (1 : ℝ) else 0) +
           (if ¬ q ∣ a then (1 : ℝ) else 0))
        = ∑ _a ∈ Finset.range q, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : q ∣ a <;> simp [h]
      _ = (q : ℝ) := by simp
  linarith

/-! ### Part 3: Elementary Divergence of `∑_{p > M} 1 / p` -/

/-- Number of multiples of `d ≥ 1` in `Finset.Icc 1 N` is at most `N / d`. -/
lemma card_Icc_multiples_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
  have hsub : (Finset.Icc 1 N).filter (fun n => d ∣ n) ⊆
      (Finset.Icc 1 (N / d)).image (fun k => k * d) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hn
    have hkd : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkd⟩, mul_comm k d⟩
  calc ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card
      ≤ ((Finset.Icc 1 (N / d)).image (fun k => k * d)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
    _ = N / d := by simp

/-- Every positive integer whose prime factors lie in `P` can be written as `(∏ p ∈ S, p) * k^2`
    with `S ⊆ P` and `k ≥ 1`. -/
lemma exists_sqfree_mul_sq {P : Finset ℕ} :
    ∀ n : ℕ, 1 ≤ n → (∀ p ∈ n.primeFactors, p ∈ P) →
      ∃ S ∈ P.powerset, ∃ k : ℕ, 1 ≤ k ∧ (∏ p ∈ S, p) * k ^ 2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hpf
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset P), 1, le_rfl, by simp⟩
    · have hq_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hq_mem : n.minFac ∈ P :=
        hpf n.minFac (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩)
      set q := n.minFac
      set m := n / q
      have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
      have hm1 : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
      have hmn : m < n := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hm_pf : ∀ p ∈ m.primeFactors, p ∈ P := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpm.trans ⟨q, by rw [mul_comm, hqm]⟩
        exact hpf p (Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩)
      rcases ih m hmn hm1 hm_pf with ⟨S, hSP, k, hk1, hmk⟩
      have hS_sub : S ⊆ P := Finset.mem_powerset.mp hSP
      by_cases hqS : q ∈ S
      · refine ⟨S.erase q, Finset.mem_powerset.mpr ((Finset.erase_subset q S).trans hS_sub),
          q * k, Nat.mul_pos hq_prime.pos hk1, ?_⟩
        have hprodS : ∏ p ∈ S, p = q * ∏ p ∈ S.erase q, p := by
          calc ∏ p ∈ S, p
              = ∏ p ∈ insert q (S.erase q), p := by rw [Finset.insert_erase hqS]
            _ = q * ∏ p ∈ S.erase q, p := Finset.prod_insert (Finset.notMem_erase q S)
        calc (∏ p ∈ S.erase q, p) * (q * k) ^ 2
            = q * ((q * ∏ p ∈ S.erase q, p) * k ^ 2) := by ring
          _ = q * ((∏ p ∈ S, p) * k ^ 2) := by rw [hprodS]
          _ = q * m := by rw [hmk]
          _ = n := hqm
      · refine ⟨insert q S, Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hq_mem, hS_sub⟩),
          k, hk1, ?_⟩
        rw [Finset.prod_insert hqS]
        calc q * (∏ p ∈ S, p) * k ^ 2
            = q * ((∏ p ∈ S, p) * k ^ 2) := by ring
          _ = q * m := by rw [hmk]
          _ = n := hqm

/-- Every positive integer in `[1, N]` is either `M`-smooth (all prime factors `≤ M`) or has
    a prime factor `> M`, so `N` is bounded by the sum of the two counts. -/
lemma le_card_Icc_smooth_add_hasPrimeFactor_gt (M N : ℕ) :
    N ≤ ((Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M)).card +
        ((Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q)).card := by
  have hcover : Finset.Icc 1 N ⊆
      (Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M) ∪
      (Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q) := by
    intro n hn
    rw [Finset.mem_union]
    by_cases h : ∀ q ∈ n.primeFactors, q ≤ M
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, h⟩)
    · push Not at h
      exact Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩)
  calc N = (Finset.Icc 1 N).card := by simp
    _ ≤ ((Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M) ∪
         (Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q)).card :=
        Finset.card_le_card hcover
    _ ≤ _ := Finset.card_union_le _ _

/-- Upper bound on the count of `M`-smooth integers in `[1, S^2]`: every such integer factors
    as a squarefree product of primes `≤ M` times a square `k^2 ≤ S^2`, giving at most
    `2^(π(M)) * S` such integers. -/
lemma card_Icc_smooth_le (M S : ℕ) :
    ((Finset.Icc 1 (S ^ 2)).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M)).card ≤
      2 ^ ((Finset.range (M + 1)).filter Nat.Prime).card * S := by
  let P : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime
  have hsub : (Finset.Icc 1 (S ^ 2)).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M) ⊆
      (P.powerset ×ˢ Finset.Icc 1 S).image (fun x => (∏ p ∈ x.1, p) * x.2 ^ 2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hpfP : ∀ p ∈ n.primeFactors, p ∈ P := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := hn.2 p hp; omega, Nat.prime_of_mem_primeFactors hp⟩
    rcases exists_sqfree_mul_sq n hn.1.1 hpfP with ⟨T, hTP, k, hk1, hTk⟩
    have hprod_pos : 1 ≤ ∏ p ∈ T, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).2.pos
    have hk_le : k ≤ S := by
      have hsq : k ^ 2 ≤ S ^ 2 := by
        calc k ^ 2 = 1 * k ^ 2 := (one_mul _).symm
          _ ≤ (∏ p ∈ T, p) * k ^ 2 := Nat.mul_le_mul_right _ hprod_pos
          _ = n := hTk
          _ ≤ S ^ 2 := hn.1.2
      nlinarith
    exact Finset.mem_image.mpr
      ⟨(T, k), Finset.mem_product.mpr ⟨hTP, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, hTk⟩
  calc ((Finset.Icc 1 (S ^ 2)).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M)).card
      ≤ ((P.powerset ×ˢ Finset.Icc 1 S).image (fun x => (∏ p ∈ x.1, p) * x.2 ^ 2)).card :=
        Finset.card_le_card hsub
    _ ≤ (P.powerset ×ˢ Finset.Icc 1 S).card := Finset.card_image_le
    _ = P.powerset.card * (Finset.Icc 1 S).card := Finset.card_product _ _
    _ = 2 ^ P.card * S := by rw [Finset.card_powerset]; simp

/-- Union bound for integers in `[1, N]` divisible by some prime `q > M`: the count is at
    most `∑_{M < q ≤ N, q prime} ⌊N / q⌋`. -/
lemma card_Icc_hasPrimeFactor_gt_le_sum_div (M N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q)).card ≤
      ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, N / q := by
  have hsub : (Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q) ⊆
      ((Finset.Ioc M N).filter Nat.Prime).biUnion
        (fun q => (Finset.Icc 1 N).filter (fun n => q ∣ n)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨q, hq_pf, hqM⟩
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_le : q ≤ N := (Nat.le_of_dvd (by omega) hq_dvd).trans hn.1.2
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqM, hq_le⟩, hq_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hq_dvd⟩⟩
  calc ((Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q)).card
      ≤ (((Finset.Ioc M N).filter Nat.Prime).biUnion
          (fun q => (Finset.Icc 1 N).filter (fun n => q ∣ n))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime,
          ((Finset.Icc 1 N).filter (fun n => q ∣ n)).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, N / q := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact card_Icc_multiples_le N q (Finset.mem_filter.mp hq).2.one_le

/-- Real upper bound replacing floor quotients `⌊N / q⌋` by `N * (1 / q)` over any finite
    set `s` of positive integers. -/
lemma sum_nat_div_le_mul_sum_inv (N : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q) :
    ((∑ q ∈ s, N / q : ℕ) : ℝ) ≤ (N : ℝ) * ∑ q ∈ s, (1 : ℝ) / (q : ℝ) := by
  rw [Nat.cast_sum]
  calc ∑ q ∈ s, ((N / q : ℕ) : ℝ)
      ≤ ∑ q ∈ s, (N : ℝ) * ((1 : ℝ) / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hs q hq
        rw [mul_one_div, le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self N q
    _ = (N : ℝ) * ∑ q ∈ s, (1 : ℝ) / (q : ℝ) := by
        rw [← Finset.mul_sum]

/-- Erdős's elementary step: for every `M : ℕ`, there exists `N > M` with
    `1 / 2 ≤ ∑_{M < q ≤ N, q prime} 1 / q`. -/
lemma exists_prime_block_sum_ge_half (M : ℕ) :
    ∃ N : ℕ, M < N ∧ (1 / 2 : ℝ) ≤ ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
  set K : ℕ := 2 ^ ((Finset.range (M + 1)).filter Nat.Prime).card
  set S_max : ℕ := max (M + 1) (2 * K)
  set N : ℕ := S_max ^ 2
  have hMN : M < N := by
    have hMS : M + 1 ≤ S_max := le_max_left _ _
    have hSN : S_max ≤ N := by dsimp only [N]; nlinarith
    omega
  refine ⟨N, hMN, ?_⟩
  let Small : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ M)
  let Big : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∃ q ∈ n.primeFactors, M < q)
  have hSmall_card : Small.card ≤ K * S_max := card_Icc_smooth_le M S_max
  have hBig_card : (Big.card : ℝ) ≤
      (N : ℝ) * ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
    (Nat.cast_le (α := ℝ).mpr (card_Icc_hasPrimeFactor_gt_le_sum_div M N)).trans
      (sum_nat_div_le_mul_sum_inv N _ fun _ hq => (Finset.mem_filter.mp hq).2.pos)
  have hN_le : N ≤ Small.card + Big.card := le_card_Icc_smooth_add_hasPrimeFactor_gt M N
  have hKS_le : 2 * (K * S_max) ≤ N := by
    have h2K : 2 * K ≤ S_max := le_max_right _ _
    dsimp only [N]
    nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hN_le_R : (N : ℝ) ≤ (Small.card : ℝ) + (Big.card : ℝ) := by exact_mod_cast hN_le
  have hSmall_R : (Small.card : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (Small.card : ℝ) ≤ (K * S_max : ℕ) := by exact_mod_cast hSmall_card
    have h2 : (2 : ℝ) * ((K * S_max : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKS_le
    linarith
  have hprod_ge : (N : ℝ) / 2 ≤
      (N : ℝ) * ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    linarith
  nlinarith

/-- For any `M : ℕ` and `B : ℝ`, there exists a finite set `Q` of primes `> M` with
    `B < ∑ q ∈ Q, 1 / q`. -/
lemma exists_primes_gt_sum_inv_gt (M : ℕ) (B : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ M < q) ∧ B < ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, M ≤ N ∧
      (k : ℝ) / 2 ≤ ∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨M, le_rfl, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨N₁, hMN₁, hsum₁⟩
      rcases exists_prime_block_sum_ge_half N₁ with ⟨N₂, hN₁N₂, hsum₂⟩
      refine ⟨N₂, le_trans hMN₁ hN₁N₂.le, ?_⟩
      have hunion : (Finset.Ioc M N₂).filter Nat.Prime =
          (Finset.Ioc M N₁).filter Nat.Prime ∪ (Finset.Ioc N₁ N₂).filter Nat.Prime := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hMq, hqN₂⟩, hqp⟩
          by_cases hle : q ≤ N₁
          · exact Or.inl ⟨⟨hMq, hle⟩, hqp⟩
          · exact Or.inr ⟨⟨by omega, hqN₂⟩, hqp⟩
        · rintro (⟨⟨hMq, hqN₁⟩, hqp⟩ | ⟨⟨hN₁q, hqN₂⟩, hqp⟩)
          · exact ⟨⟨hMq, le_trans hqN₁ hN₁N₂.le⟩, hqp⟩
          · exact ⟨⟨lt_of_le_of_lt hMN₁ hN₁q, hqN₂⟩, hqp⟩
      have hdisj : Disjoint ((Finset.Ioc M N₁).filter Nat.Prime)
          ((Finset.Ioc N₁ N₂).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hq1 hq2
        omega
      rw [hunion, Finset.sum_union hdisj]
      push_cast
      linarith
  set k : ℕ := Nat.ceil (2 * B) + 1
  rcases hstep k with ⟨N, _, hsum⟩
  refine ⟨(Finset.Ioc M N).filter Nat.Prime, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    exact ⟨hq.2, hq.1.1⟩
  · have hceil : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil (2 * B)
    have hk : 2 * B < (k : ℝ) := by
      dsimp only [k]
      push_cast
      linarith
    linarith

/-! ### Part 4: Truncated Euler Ratio `phiRatioY`, `F_y`, and `F` -/

def primesLe (y : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter Nat.Prime

def primorial (y : ℕ) : ℕ :=
  ∏ p ∈ primesLe y, p

noncomputable def phiRatioY (y n : ℕ) : ℝ :=
  ∏ p ∈ (primesLe y).filter (· ∣ n), (1 - 1 / (p : ℝ))

lemma mem_primesLe {y p : ℕ} : p ∈ primesLe y ↔ p ≤ y ∧ p.Prime := by
  simp only [primesLe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

lemma primorial_pos (y : ℕ) : 0 < primorial y :=
  Finset.prod_pos fun _ hp => (mem_primesLe.mp hp).2.pos

lemma dvd_primorial_of_mem {y p : ℕ} (hp : p ∈ primesLe y) : p ∣ primorial y :=
  Finset.dvd_prod_of_mem id hp

lemma one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlt : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

lemma one_sub_inv_prime_le_one (p : ℕ) : 1 - 1 / (p : ℝ) ≤ 1 := by
  have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  linarith

lemma phiRatioY_modEq {y a b : ℕ} (hab : a ≡ b [MOD primorial y]) :
    phiRatioY y a = phiRatioY y b := by
  unfold phiRatioY
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hp, hdvd⟩
  · exact ⟨hp, (Nat.ModEq.dvd_iff hab (dvd_primorial_of_mem hp)).mp hdvd⟩
  · exact ⟨hp, (Nat.ModEq.dvd_iff hab (dvd_primorial_of_mem hp)).mpr hdvd⟩

lemma phiRatioY_add_primorial (y n : ℕ) :
    phiRatioY y (n + primorial y) = phiRatioY y n :=
  phiRatioY_modEq (by show (n + primorial y) % primorial y = n % primorial y; rw [Nat.add_mod_right])

lemma phiRatioY_pos (y n : ℕ) : 0 < phiRatioY y n := by
  refine Finset.prod_pos fun p hp => ?_
  exact one_sub_inv_prime_pos (mem_primesLe.mp (Finset.mem_filter.mp hp).1).2

lemma phiRatioY_le_one (y n : ℕ) : phiRatioY y n ≤ 1 := by
  refine finset_prod_le_one _ _ (fun p hp => ?_) (fun p hp => ?_)
  · exact (one_sub_inv_prime_pos (mem_primesLe.mp (Finset.mem_filter.mp hp).1).2).le
  · exact one_sub_inv_prime_le_one p

lemma phiRatioY_antitone {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) (n : ℕ) :
    phiRatioY y₂ n ≤ phiRatioY y₁ n := by
  have hsub : (primesLe y₁).filter (· ∣ n) ⊆ (primesLe y₂).filter (· ∣ n) := by
    intro p hp
    simp only [Finset.mem_filter, mem_primesLe] at hp ⊢
    exact ⟨⟨le_trans hp.1.1 hy, hp.1.2⟩, hp.2⟩
  unfold phiRatioY
  rw [← Finset.prod_sdiff hsub]
  have hrest_le : ∏ p ∈ (primesLe y₂).filter (· ∣ n) \ (primesLe y₁).filter (· ∣ n),
      (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine finset_prod_le_one _ _ (fun p hp => ?_) (fun p hp => ?_)
    · exact (one_sub_inv_prime_pos
        (mem_primesLe.mp (Finset.mem_filter.mp (Finset.sdiff_subset hp)).1).2).le
    · exact one_sub_inv_prime_le_one p
  have hbase_nn : 0 ≤ ∏ p ∈ (primesLe y₁).filter (· ∣ n), (1 - 1 / (p : ℝ)) :=
    (phiRatioY_pos y₁ n).le
  nlinarith

lemma totient_div_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (φ n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hprod : (φ n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa [one_div] using hq
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hprod, mul_div_cancel_left₀ _ hn_ne]

lemma totient_div_eq_phiRatioY_mul_tail {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    (φ n : ℝ) / (n : ℝ) =
      phiRatioY y n * ∏ p ∈ n.primeFactors.filter (fun p => y < p), (1 - 1 / (p : ℝ)) := by
  rw [totient_div_eq_prod_primeFactors hn]
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ y)]
  congr 1
  · unfold phiRatioY
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, mem_primesLe]
    constructor
    · rintro ⟨⟨hpr, hdvd, _⟩, hle⟩
      exact ⟨⟨hle, hpr⟩, hdvd⟩
    · rintro ⟨⟨hle, hpr⟩, hdvd⟩
      exact ⟨⟨hpr, hdvd, by omega⟩, hle⟩
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, not_le]

lemma totient_div_le_phiRatioY {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    (φ n : ℝ) / (n : ℝ) ≤ phiRatioY y n := by
  rw [totient_div_eq_phiRatioY_mul_tail hn y]
  have htail_le : ∏ p ∈ n.primeFactors.filter (fun p => y < p), (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine finset_prod_le_one _ _ (fun p hp => ?_) (fun p hp => ?_)
    · exact (one_sub_inv_prime_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
    · exact one_sub_inv_prime_le_one p
  have hbase_nn : 0 ≤ phiRatioY y n := (phiRatioY_pos y n).le
  nlinarith

/-- Exact periodic density of `{n | phiRatioY y n < c}`. -/
noncomputable def F_y (y : ℕ) (c : ℝ) : ℝ :=
  (((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card : ℝ) /
    (primorial y : ℝ)

lemma F_y_nonneg (y : ℕ) (c : ℝ) : 0 ≤ F_y y c := by
  unfold F_y
  positivity

lemma F_y_le_one (y : ℕ) (c : ℝ) : F_y y c ≤ 1 := by
  unfold F_y
  have hpos : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
  rw [div_le_one hpos]
  have hcard : ((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card ≤
      primorial y := by
    calc ((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card
        ≤ (Finset.range (primorial y)).card := Finset.card_filter_le _ _
      _ = primorial y := Finset.card_range _
  exact_mod_cast hcard

lemma F_y_zero (y : ℕ) : F_y y 0 = 0 := by
  unfold F_y
  have hemp : (Finset.range (primorial y)).filter (fun r => phiRatioY y r < 0) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _
    exact not_lt.mpr (phiRatioY_pos y r).le
  rw [hemp]
  simp

lemma F_y_mono_c {y : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : F_y y c₁ ≤ F_y y c₂ := by
  unfold F_y
  have hpos : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hsub : (Finset.range (primorial y)).filter (fun r => phiRatioY y r < c₁) ⊆
      (Finset.range (primorial y)).filter (fun r => phiRatioY y r < c₂) := by
    intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, lt_of_lt_of_le hr.2 hc⟩
  exact_mod_cast Finset.card_le_card hsub

lemma F_y_mono_y {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) (c : ℝ) : F_y y₁ c ≤ F_y y₂ c := by
  have hsub_p : primesLe y₁ ⊆ primesLe y₂ := by
    intro p hp
    simp only [mem_primesLe] at hp ⊢
    exact ⟨le_trans hp.1 hy, hp.2⟩
  set k : ℕ := ∏ p ∈ primesLe y₂ \ primesLe y₁, p
  have hL2 : primorial y₂ = k * primorial y₁ := by
    dsimp only [primorial, k]
    rw [Finset.prod_sdiff hsub_p]
  have hk_pos : 0 < k :=
    Finset.prod_pos fun p hp => (mem_primesLe.mp (Finset.sdiff_subset hp)).2.pos
  have hL1_pos : (0 : ℝ) < (primorial y₁ : ℝ) := by exact_mod_cast primorial_pos y₁
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hblocks : ((Finset.range (k * primorial y₁)).filter (fun r => phiRatioY y₁ r < c)).card =
      k * ((Finset.range (primorial y₁)).filter (fun r => phiRatioY y₁ r < c)).card := by
    have hper : ∀ n : ℕ, n + primorial y₁ ∈ {r : ℕ | phiRatioY y₁ r < c} ↔
        n ∈ {r : ℕ | phiRatioY y₁ r < c} := by
      intro n
      simp only [Set.mem_ofPred_eq, phiRatioY_add_primorial]
    have h := periodic_blocks_card hper k
    have h1 : (Finset.range (k * primorial y₁)).filter (fun r => phiRatioY y₁ r < c) =
        (Finset.range (k * primorial y₁)).filter (· ∈ {r : ℕ | phiRatioY y₁ r < c}) := by
      ext r; simp
    have h2 : (Finset.range (primorial y₁)).filter (fun r => phiRatioY y₁ r < c) =
        (Finset.range (primorial y₁)).filter (· ∈ {r : ℕ | phiRatioY y₁ r < c}) := by
      ext r; simp
    rw [h1, h2, h]
  have hsub_f : (Finset.range (primorial y₂)).filter (fun r => phiRatioY y₁ r < c) ⊆
      (Finset.range (primorial y₂)).filter (fun r => phiRatioY y₂ r < c) := by
    intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, lt_of_le_of_lt (phiRatioY_antitone hy r) hr.2⟩
  have hcard : k * ((Finset.range (primorial y₁)).filter (fun r => phiRatioY y₁ r < c)).card ≤
      ((Finset.range (primorial y₂)).filter (fun r => phiRatioY y₂ r < c)).card := by
    rw [← hblocks, ← hL2]
    exact Finset.card_le_card hsub_f
  unfold F_y
  rw [hL2, Nat.cast_mul, div_le_div_iff₀ hL1_pos (mul_pos hk_posR hL1_pos)]
  have hcardR : (k : ℝ) * (((Finset.range (primorial y₁)).filter (fun r => phiRatioY y₁ r < c)).card : ℝ) ≤
      (((Finset.range (k * primorial y₁)).filter (fun r => phiRatioY y₂ r < c)).card : ℝ) := by
    rw [← hL2]
    exact_mod_cast hcard
  nlinarith

/-- Candidate Schoenberg distribution function `F c = sup_{y : ℕ} F_y y c`. -/
noncomputable def F (c : ℝ) : ℝ :=
  sSup (Set.range (fun y : ℕ => F_y y c))

lemma F_y_bddAbove (c : ℝ) : BddAbove (Set.range (fun y : ℕ => F_y y c)) :=
  ⟨1, by rintro _ ⟨y, rfl⟩; exact F_y_le_one y c⟩

lemma F_y_le_F (y : ℕ) (c : ℝ) : F_y y c ≤ F c :=
  le_csSup (F_y_bddAbove c) ⟨y, rfl⟩

lemma F_zero : F 0 = 0 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [F_y_zero]
  · exact (F_y_nonneg 0 0).trans (F_y_le_F 0 0)

lemma exists_F_y_gt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℕ, F c - ε < F_y y c := by
  by_contra h
  push Not at h
  have hle : F c ≤ F c - ε := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact h y
  linarith

/-! ### Part 5: Tail Sum `R_y` and Markov Bound -/

/-- Nonnegativity of `-log (1 - 1 / p)` for any prime `p`. -/
lemma neg_log_one_sub_inv_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ -Real.log (1 - 1 / (p : ℝ)) := by
  have hpos := one_sub_inv_prime_pos hp
  have hlog : Real.log (1 - 1 / (p : ℝ)) ≤ 0 := by
    calc Real.log (1 - 1 / (p : ℝ)) ≤ Real.log (Real.exp 0) :=
          Real.log_le_log hpos (by simp)
      _ = 0 := Real.log_exp 0
  linarith

/-- Elementary prime-tail bound `-log (1 - 1 / p) ≤ 2 / p`. -/
lemma neg_log_one_sub_inv_le {p : ℕ} (hp : p.Prime) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpos := one_sub_inv_prime_pos hp
  have hid : (1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
    field_simp [hp_pos.ne', hp1_pos.ne']; ring
  have hexp_ge : 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hmul : 1 ≤ (1 - 1 / (p : ℝ)) * Real.exp (1 / ((p : ℝ) - 1)) := by
    calc (1 : ℝ) = (1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := hid.symm
      _ ≤ (1 - 1 / (p : ℝ)) * Real.exp (1 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hexp_ge hpos.le
  have hexp_le : Real.exp (-(1 / ((p : ℝ) - 1))) ≤ 1 - 1 / (p : ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(1 / ((p : ℝ) - 1)))).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul'
    exact hmul'
  have hlog : -(1 / ((p : ℝ) - 1)) ≤ Real.log (1 - 1 / (p : ℝ)) := by
    calc -(1 / ((p : ℝ) - 1)) = Real.log (Real.exp (-(1 / ((p : ℝ) - 1)))) := (Real.log_exp _).symm
      _ ≤ Real.log (1 - 1 / (p : ℝ)) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hfrac : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ hp1_pos hp_pos]
    linarith
  linarith

noncomputable def R_y (y n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => y < p), (-Real.log (1 - 1 / (p : ℝ)))

lemma R_y_nonneg (y n : ℕ) : 0 ≤ R_y y n := by
  refine Finset.sum_nonneg fun p hp => ?_
  exact neg_log_one_sub_inv_nonneg (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

lemma totient_div_eq_phiRatioY_mul_exp_neg_R_y {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    (φ n : ℝ) / (n : ℝ) = phiRatioY y n * Real.exp (-R_y y n) := by
  rw [totient_div_eq_phiRatioY_mul_tail hn y]
  congr 1
  unfold R_y
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [neg_neg, Real.exp_log (one_sub_inv_prime_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))]

lemma totient_lt_imp_phiRatioY_lt_or_R_y_gt {n : ℕ} (hn : 1 ≤ n) {y : ℕ} {c δ : ℝ}
    (hlt : (φ n : ℝ) < c * (n : ℝ)) :
    phiRatioY y n < c * Real.exp δ ∨ δ < R_y y n := by
  by_cases hR : δ < R_y y n
  · exact Or.inr hR
  · left
    push Not at hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : (φ n : ℝ) / (n : ℝ) < c := (div_lt_iff₀ hn_pos).mpr hlt
    rw [totient_div_eq_phiRatioY_mul_exp_neg_R_y hn y] at hdiv
    have hexp_le : Real.exp (-δ) ≤ Real.exp (-R_y y n) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul_lt : phiRatioY y n * Real.exp (-δ) < c :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le (phiRatioY_pos y n).le) hdiv
    have hmul_pos := mul_lt_mul_of_pos_right hmul_lt (Real.exp_pos δ)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul_pos
    exact hmul_pos

/-- Telescoping tail bound `∑_{y < k ≤ b} 2 / k^2 ≤ 2 / y` for `y ≥ 1`. -/
lemma sum_Ioc_two_div_sq_le {y : ℕ} (hy : 1 ≤ y) (b : ℕ) :
    ∑ k ∈ Finset.Ioc y b, (2 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (y : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ioc y b,
      (2 : ℝ) / (k : ℝ) ^ 2 ≤ 2 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hdiff]
    have hle : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have h2eq : (2 : ℝ) / (k : ℝ) ^ 2 = 2 * (1 / (k : ℝ) ^ 2) := by ring
    linarith
  have htel : ∀ m : ℕ, y ≤ m →
      ∑ k ∈ Finset.Ioc y m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / (y : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hsplit : Finset.Ioc y (j + 1) = insert (j + 1) (Finset.Ioc y j) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : j + 1 ∉ Finset.Ioc y j := by
        simp only [Finset.mem_Ioc]
        omega
      rw [hsplit, Finset.sum_insert hnot, ih]
      have hcast : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [hcast]
      ring
  calc ∑ k ∈ Finset.Ioc y b, (2 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Ioc y b, 2 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.Ioc y b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (1 / (y : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hle : y ≤ b
        · rw [htel b hle]
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith
        · have hemp : Finset.Ioc y b = ∅ := by
            ext k
            simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
            omega
          rw [hemp, Finset.sum_empty]
          positivity
    _ = 2 / (y : ℝ) := by ring

lemma sum_Ico_R_y_le {y : ℕ} (hy : 1 ≤ y) (b : ℕ) :
    ∑ n ∈ Finset.Ico 1 b, R_y y n ≤ (b : ℝ) * (2 / (y : ℝ)) := by
  have hpoint : ∀ n ∈ Finset.Ico 1 b,
      R_y y n ≤ ∑ k ∈ Finset.Ioc y b, if k ∣ n then (2 : ℝ) / (k : ℝ) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnb : n < b := (Finset.mem_Ico.mp hn).2
    have hsub : n.primeFactors.filter (fun p => y < p) ⊆
        (Finset.Ioc y b).filter (fun k => k ∣ n) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
      have hple : p ≤ b := le_trans (Nat.le_of_dvd (by omega) hdvd) hnb.le
      exact ⟨⟨hp.2, hple⟩, hdvd⟩
    calc R_y y n
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => y < p), (2 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact neg_log_one_sub_inv_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      _ ≤ ∑ k ∈ (Finset.Ioc y b).filter (fun k => k ∣ n), (2 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.Ioc y b, if k ∣ n then (2 : ℝ) / (k : ℝ) else 0 := by
          rw [Finset.sum_filter]
  calc ∑ n ∈ Finset.Ico 1 b, R_y y n
      ≤ ∑ n ∈ Finset.Ico 1 b, ∑ k ∈ Finset.Ioc y b, if k ∣ n then (2 : ℝ) / (k : ℝ) else 0 :=
        Finset.sum_le_sum hpoint
    _ = ∑ k ∈ Finset.Ioc y b, ∑ n ∈ Finset.Ico 1 b, if k ∣ n then (2 : ℝ) / (k : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Ioc y b,
          (((Finset.Ico 1 b).filter (fun n => k ∣ n)).card : ℝ) * ((2 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ioc y b, ((b : ℝ) / (k : ℝ)) * ((2 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_Ioc.mp hk).1
          omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hsub_ico : (Finset.Ico 1 b).filter (fun n => k ∣ n) ⊆
            (Finset.Icc 1 b).filter (fun n => k ∣ n) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨hn.1.1, hn.1.2.le⟩, hn.2⟩
        have hcard : ((Finset.Ico 1 b).filter (fun n => k ∣ n)).card ≤ b / k :=
          (Finset.card_le_card hsub_ico).trans (card_Icc_multiples_le b k hk1)
        have hcardR : (((Finset.Ico 1 b).filter (fun n => k ∣ n)).card : ℝ) ≤ (b : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have h1 : (((Finset.Ico 1 b).filter (fun n => k ∣ n)).card : ℝ) ≤ ((b / k : ℕ) : ℝ) := by
            exact_mod_cast hcard
          have h2 : ((b / k : ℕ) : ℝ) * (k : ℝ) ≤ (b : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self b k
          nlinarith
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (b : ℝ) * ∑ k ∈ Finset.Ioc y b, (2 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (b : ℝ) * (2 / (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_two_div_sq_le hy b) (Nat.cast_nonneg b)

lemma card_R_y_gt_div_le {y b : ℕ} (hy : 1 ≤ y) (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) / (b : ℝ) ≤
      2 / ((y : ℝ) * δ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hmarkov :
      (((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) * δ ≤
        (b : ℝ) * (2 / (y : ℝ)) := by
    calc (((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) * δ
        = ∑ _n ∈ (Finset.Ico 1 b).filter (fun n => δ < R_y y n), δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.Ico 1 b).filter (fun n => δ < R_y y n), R_y y n :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ Finset.Ico 1 b, R_y y n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => R_y_nonneg y n
      _ ≤ (b : ℝ) * (2 / (y : ℝ)) := sum_Ico_R_y_le hy b
  rw [div_le_div_iff₀ hb_pos (mul_pos hy_pos hδ)]
  have hmul := mul_le_mul_of_nonneg_left hmarkov hy_pos.le
  have hlhs : (((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) * ((y : ℝ) * δ) =
      (y : ℝ) * ((((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) * δ) := by ring
  have hrhs : (y : ℝ) * ((b : ℝ) * (2 / (y : ℝ))) = 2 * (b : ℝ) := by
    field_simp [hy_pos.ne']
  linarith

/-! ### Part 6: Right-Continuity of `F` on `(0, ∞)` via CRT -/

noncomputable def phiRatioNoQ (y q n : ℕ) : ℝ :=
  ∏ p ∈ ((primesLe y).erase q).filter (· ∣ n), (1 - 1 / (p : ℝ))

lemma phiRatioY_eq_phiRatioNoQ_of_not_dvd {y q n : ℕ} (hqn : ¬ q ∣ n) :
    phiRatioY y n = phiRatioNoQ y q n := by
  unfold phiRatioY phiRatioNoQ
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨⟨?_, hp⟩, hdvd⟩
    rintro rfl
    exact hqn hdvd
  · rintro ⟨⟨_, hp⟩, hdvd⟩
    exact ⟨hp, hdvd⟩

lemma phiRatioY_eq_mul_phiRatioNoQ_of_dvd {y q n : ℕ} (hq : q ∈ primesLe y)
    (hqn : q ∣ n) :
    phiRatioY y n = (1 - 1 / (q : ℝ)) * phiRatioNoQ y q n := by
  have hq_flt : q ∈ (primesLe y).filter (· ∣ n) := Finset.mem_filter.mpr ⟨hq, hqn⟩
  have hset : ((primesLe y).filter (· ∣ n)).erase q = ((primesLe y).erase q).filter (· ∣ n) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  unfold phiRatioY phiRatioNoQ
  calc ∏ p ∈ (primesLe y).filter (· ∣ n), (1 - 1 / (p : ℝ))
      = ∏ p ∈ insert q (((primesLe y).filter (· ∣ n)).erase q), (1 - 1 / (p : ℝ)) := by
        rw [Finset.insert_erase hq_flt]
    _ = (1 - 1 / (q : ℝ)) *
          ∏ p ∈ ((primesLe y).filter (· ∣ n)).erase q, (1 - 1 / (p : ℝ)) :=
        Finset.prod_insert (Finset.notMem_erase q _)
    _ = (1 - 1 / (q : ℝ)) *
          ∏ p ∈ ((primesLe y).erase q).filter (· ∣ n), (1 - 1 / (p : ℝ)) := by
        rw [hset]

lemma phiRatioNoQ_modEq {y q a b : ℕ}
    (hab : a ≡ b [MOD ∏ p ∈ (primesLe y).erase q, p]) :
    phiRatioNoQ y q a = phiRatioNoQ y q b := by
  unfold phiRatioNoQ
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hp, hdvd⟩
  · exact ⟨hp, (Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id hp)).mp hdvd⟩
  · exact ⟨hp, (Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id hp)).mpr hdvd⟩

/-- Reusable half-open interval splitting for a filtered finite set:
for any `f : α → ℝ` and `c ≤ d`, filtering by `f x < d` splits disjointly into
`f x < c` and `c ≤ f x ∧ f x < d`. -/
lemma card_filter_halfOpen_add_lt {α : Type*} (s : Finset α) (f : α → ℝ) {c d : ℝ}
    (hcd : c ≤ d) :
    (s.filter (fun r => f r < d)).card =
      (s.filter (fun r => f r < c)).card +
      (s.filter (fun r => c ≤ f r ∧ f r < d)).card := by
  have hunion : s.filter (fun r => f r < d) =
      s.filter (fun r => f r < c) ∪ s.filter (fun r => c ≤ f r ∧ f r < d) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hlt⟩
      by_cases hc_lt : f r < c
      · exact Or.inl ⟨hr, hc_lt⟩
      · exact Or.inr ⟨hr, not_lt.mp hc_lt, hlt⟩
    · rintro (⟨hr, hlt⟩ | ⟨hr, _, hlt⟩)
      · exact ⟨hr, lt_of_lt_of_le hlt hcd⟩
      · exact ⟨hr, hlt⟩
  have hdisj : Disjoint (s.filter (fun r => f r < c))
      (s.filter (fun r => c ≤ f r ∧ f r < d)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    linarith
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Reusable scaling-gap lemma for Euler-factor intervals:
for positive naturals `a < b ≤ Q` and `c > 0` with `η = c / Q^2`, the scaled interval
`[(1 - 1/a) c, (1 - 1/a)(c + η))` lies strictly to the left of `[(1 - 1/b) c, (1 - 1/b)(c + η))`. -/
lemma one_sub_inv_mul_gap_le {a b Q : ℕ} {c : ℝ} (ha : 0 < a) (hab : a < b)
    (hbQ : b ≤ Q) (hc : 0 < c) :
    (1 - 1 / (a : ℝ)) * (c + c / (Q : ℝ) ^ 2) ≤ (1 - 1 / (b : ℝ)) * c := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (lt_trans ha hab) hbQ)
  have ha_le : (a : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (le_trans (le_of_lt hab) hbQ)
  have hb_le : (b : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hbQ
  have hdiff_ge : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : a + 1 ≤ b := hab
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
    linarith
  have hgap : 1 / (Q : ℝ) ^ 2 ≤ (1 - 1 / (b : ℝ)) - (1 - 1 / (a : ℝ)) := by
    have hrew : (1 - 1 / (b : ℝ)) - (1 - 1 / (a : ℝ)) =
        ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    rw [hrew]
    have hab_le_sq : (a : ℝ) * (b : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((a : ℝ) * (b : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hab_le_sq
    have h2 : 1 / ((a : ℝ) * (b : ℝ)) ≤ ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * (b : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (mul_pos ha_pos hb_pos).le
    exact h1.trans h2
  have ha_fac_le : 1 - 1 / (a : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (a : ℝ) := by positivity
    linarith
  have hη : 0 < c / (Q : ℝ) ^ 2 := div_pos hc (pow_pos hQ_pos 2)
  have hstep : (1 - 1 / (a : ℝ)) * (c / (Q : ℝ) ^ 2) ≤
      ((1 - 1 / (b : ℝ)) - (1 - 1 / (a : ℝ))) * c := by
    calc (1 - 1 / (a : ℝ)) * (c / (Q : ℝ) ^ 2)
        ≤ 1 * (c / (Q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right ha_fac_le hη.le
      _ = c * (1 / (Q : ℝ) ^ 2) := by ring
      _ ≤ c * ((1 - 1 / (b : ℝ)) - (1 - 1 / (a : ℝ))) :=
        mul_le_mul_of_nonneg_left hgap hc.le
      _ = ((1 - 1 / (b : ℝ)) - (1 - 1 / (a : ℝ))) * c := mul_comm _ _
  linarith

/-- Reusable pairwise disjointness of scaled half-open interval buckets:
for any `Q : Finset ℕ` of positive integers bounded by `Qmax`, any real-valued function `g`
on a finite domain `s`, and `c > 0`, the buckets
`B q = s.filter (fun r => (1 - 1/q) * c ≤ g r ∧ g r < (1 - 1/q) * (c + c / Qmax^2))`
are pairwise disjoint over `q ∈ Q`. -/
lemma scaled_inv_buckets_pairwiseDisjoint {α : Type*} (s : Finset α) (g : α → ℝ)
    (Q : Finset ℕ) (Qmax : ℕ) {c : ℝ} (hc : 0 < c)
    (hQ_pos : ∀ q ∈ Q, 0 < q) (hQ_le : ∀ q ∈ Q, q ≤ Qmax) :
    Set.PairwiseDisjoint (Q : Set ℕ) (fun q =>
      s.filter (fun r =>
        (1 - 1 / (q : ℝ)) * c ≤ g r ∧ g r < (1 - 1 / (q : ℝ)) * (c + c / (Qmax : ℝ) ^ 2))) := by
  intro q₁ hq₁ q₂ hq₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  simp only [Finset.mem_filter] at hr₁ hr₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := one_sub_inv_mul_gap_le (hQ_pos q₁ hq₁) hlt (hQ_le q₂ hq₂) hc
    linarith [hr₁.2.2, hr₂.2.1]
  · have := one_sub_inv_mul_gap_le (hQ_pos q₂ hq₂) hgt (hQ_le q₁ hq₁) hc
    linarith [hr₂.2.2, hr₁.2.1]

/-- Removing one prime `q` from `primesLe y` leaves a strictly positive product. -/
lemma prod_erase_primesLe_pos (y q : ℕ) : 0 < ∏ p ∈ (primesLe y).erase q, p :=
  Finset.prod_pos fun _ hp => (mem_primesLe.mp (Finset.erase_subset q _ hp)).2.pos

/-- Factoring a member prime `q ∈ primesLe y` out of `primorial y`. -/
lemma primorial_eq_mul_prod_erase {y q : ℕ} (hq : q ∈ primesLe y) :
    primorial y = q * ∏ p ∈ (primesLe y).erase q, p := by
  calc primorial y = ∏ p ∈ insert q ((primesLe y).erase q), p := by
        dsimp only [primorial]
        rw [Finset.insert_erase hq]
    _ = q * ∏ p ∈ (primesLe y).erase q, p := Finset.prod_insert (Finset.notMem_erase q _)

/-- A prime `q ∈ primesLe y` is coprime to the product of all other primes `≤ y`. -/
lemma coprime_prod_erase_primesLe {y q : ℕ} (hq : q ∈ primesLe y) :
    q.Coprime (∏ p ∈ (primesLe y).erase q, p) := by
  have hq_pr : q.Prime := (mem_primesLe.mp hq).2
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
  have hp_pr : p.Prime := (mem_primesLe.mp (Finset.mem_erase.mp hp).2).2
  exact hq_pr.coprime_iff_not_dvd.mpr fun hdvd =>
    hp_ne ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hdvd).symm

/-- Number of residues `r < primorial y` with `phiRatioY y r ∈ [c, d)` equals
    `(F_y y d - F_y y c) * primorial y`. -/
lemma card_filter_phiRatioY_halfOpen (y : ℕ) {c d : ℝ} (hcd : c ≤ d) :
    (((Finset.range (primorial y)).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < d)).card : ℝ) =
      (F_y y d - F_y y c) * (primorial y : ℝ) := by
  have hL_pos : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
  have hcard_add : ((Finset.range (primorial y)).filter (fun r => phiRatioY y r < d)).card =
      ((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card +
      ((Finset.range (primorial y)).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < d)).card :=
    card_filter_halfOpen_add_lt (Finset.range (primorial y)) (phiRatioY y) hcd
  have hcast : (((Finset.range (primorial y)).filter (fun r => phiRatioY y r < d)).card : ℝ) =
      (((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card : ℝ) +
      (((Finset.range (primorial y)).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < d)).card : ℝ) := by
    exact_mod_cast hcard_add
  have hFy_hi : F_y y d * (primorial y : ℝ) =
      (((Finset.range (primorial y)).filter (fun r => phiRatioY y r < d)).card : ℝ) := by
    unfold F_y; exact div_mul_cancel₀ _ hL_pos.ne'
  have hFy_lo : F_y y c * (primorial y : ℝ) =
      (((Finset.range (primorial y)).filter (fun r => phiRatioY y r < c)).card : ℝ) := by
    unfold F_y; exact div_mul_cancel₀ _ hL_pos.ne'
  rw [sub_mul, hFy_hi, hFy_lo]
  linarith

/-- CRT lifting into a scaled bucket: for `q ∈ primesLe y` and `M_q = primorial y / q`,
    every residue `b < M_q` with `phiRatioNoQ y q b ∈ [c, d)` lifts via `r ≡ 0 (mod q)` and
    `r ≡ b (mod M_q)` to a residue `r < primorial y` with
    `phiRatioY y r ∈ [(1 - 1/q) c, (1 - 1/q) d)`. -/
lemma card_phiRatioNoQ_halfOpen_le_scaled_bucket {y q : ℕ} (hq : q ∈ primesLe y) (c d : ℝ) :
    (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
        (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) ≤
      (((Finset.range (primorial y)).filter
        (fun r => (1 - 1 / (q : ℝ)) * c ≤ phiRatioY y r ∧
                  phiRatioY y r < (1 - 1 / (q : ℝ)) * d)).card : ℝ) := by
  have hq_pr : q.Prime := (mem_primesLe.mp hq).2
  set M_q : ℕ := ∏ p ∈ (primesLe y).erase q, p
  have hMq_pos : 0 < M_q := prod_erase_primesLe_pos y q
  have hcop : q.Coprime M_q := coprime_prod_erase_primesLe hq
  have hL_eq : primorial y = q * M_q := primorial_eq_mul_prod_erase hq
  let f_dvd : ℕ → ℝ := fun a => if q ∣ a then 1 else 0
  let f_good : ℕ → ℝ := fun b =>
    if c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d then 1 else 0
  have hf_dvd_mod : ∀ a b : ℕ, a ≡ b [MOD q] → f_dvd a = f_dvd b := by
    intro a b hab
    simp only [f_dvd, Nat.ModEq.dvd_iff hab dvd_rfl]
  have hf_good_mod : ∀ a b : ℕ, a ≡ b [MOD M_q] → f_good a = f_good b := by
    intro a b hab
    simp only [f_good, phiRatioNoQ_modEq hab]
  have hcrt : ∑ r ∈ Finset.range (primorial y), f_dvd r * f_good r =
      ∑ b ∈ Finset.range M_q, f_good b := by
    rw [hL_eq, sum_range_mul_of_coprime hq_pr.pos hMq_pos hcop f_dvd f_good
      hf_dvd_mod hf_good_mod]
    dsimp only [f_dvd]
    rw [sum_range_ite_dvd hq_pr.pos, one_mul]
  rw [card_filter_eq_sum_ite, card_filter_eq_sum_ite]
  change ∑ b ∈ Finset.range M_q, f_good b ≤ _
  rw [← hcrt]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hdvd : q ∣ r
  · by_cases hgood : c ≤ phiRatioNoQ y q r ∧ phiRatioNoQ y q r < d
    · have hscaled : (1 - 1 / (q : ℝ)) * c ≤ phiRatioY y r ∧
          phiRatioY y r < (1 - 1 / (q : ℝ)) * d := by
        rw [phiRatioY_eq_mul_phiRatioNoQ_of_dvd hq hdvd]
        have hfac_pos := one_sub_inv_prime_pos hq_pr
        exact ⟨mul_le_mul_of_nonneg_left hgood.1 hfac_pos.le,
          mul_lt_mul_of_pos_left hgood.2 hfac_pos⟩
      simp only [one_div] at hscaled
      simp [f_dvd, f_good, hdvd, hgood, hscaled]
    · simp [f_dvd, f_good, hdvd, hgood]
      split_ifs <;> norm_num
  · simp [f_dvd, hdvd]
    split_ifs <;> norm_num

/-- CRT splitting upper bound for `phiRatioY y r ∈ [c, d)`: among residues modulo
    `primorial y = q * M_q`, at most `M_q` are divisible by `q`, and the remaining `q - 1`
    residue classes modulo `q` contribute `(q - 1)` copies of the `phiRatioNoQ` count. -/
lemma card_phiRatioY_halfOpen_le_split {y q : ℕ} (hq : q ∈ primesLe y) (c d : ℝ) :
    (((Finset.range (primorial y)).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < d)).card : ℝ) ≤
      ((∏ p ∈ (primesLe y).erase q, p : ℕ) : ℝ) +
      ((q : ℝ) - 1) *
        (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
          (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) := by
  have hq_pr : q.Prime := (mem_primesLe.mp hq).2
  set M_q : ℕ := ∏ p ∈ (primesLe y).erase q, p
  have hMq_pos : 0 < M_q := prod_erase_primesLe_pos y q
  have hcop : q.Coprime M_q := coprime_prod_erase_primesLe hq
  have hL_eq : primorial y = q * M_q := primorial_eq_mul_prod_erase hq
  let f_dvd : ℕ → ℝ := fun a => if q ∣ a then 1 else 0
  let f_ndvd : ℕ → ℝ := fun a => if ¬ q ∣ a then 1 else 0
  let f_good : ℕ → ℝ := fun b =>
    if c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d then 1 else 0
  have hf_dvd_mod : ∀ a b : ℕ, a ≡ b [MOD q] → f_dvd a = f_dvd b := by
    intro a b hab
    simp only [f_dvd, Nat.ModEq.dvd_iff hab dvd_rfl]
  have hf_ndvd_mod : ∀ a b : ℕ, a ≡ b [MOD q] → f_ndvd a = f_ndvd b := by
    intro a b hab
    simp only [f_ndvd, Nat.ModEq.dvd_iff hab dvd_rfl]
  have hf_good_mod : ∀ a b : ℕ, a ≡ b [MOD M_q] → f_good a = f_good b := by
    intro a b hab
    simp only [f_good, phiRatioNoQ_modEq hab]
  have hcrt1 : ∑ r ∈ Finset.range (primorial y), f_dvd r * (1 : ℝ) = (M_q : ℝ) := by
    rw [hL_eq, sum_range_mul_of_coprime hq_pr.pos hMq_pos hcop f_dvd (fun _ => 1)
      hf_dvd_mod (fun _ _ _ => rfl)]
    dsimp only [f_dvd]
    rw [sum_range_ite_dvd hq_pr.pos, one_mul]
    simp
  have hcrt2 : ∑ r ∈ Finset.range (primorial y), f_ndvd r * f_good r =
      ((q : ℝ) - 1) * ∑ b ∈ Finset.range M_q, f_good b := by
    rw [hL_eq, sum_range_mul_of_coprime hq_pr.pos hMq_pos hcop f_ndvd f_good
      hf_ndvd_mod hf_good_mod]
    dsimp only [f_ndvd]
    rw [sum_range_ite_not_dvd hq_pr.pos]
  rw [card_filter_eq_sum_ite, card_filter_eq_sum_ite]
  change _ ≤ (M_q : ℝ) + ((q : ℝ) - 1) * ∑ b ∈ Finset.range M_q, f_good b
  rw [← hcrt1, ← hcrt2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hmem : c ≤ phiRatioY y r ∧ phiRatioY y r < d
  · by_cases hdvd : q ∣ r
    · simp [hmem, f_dvd, f_ndvd, hdvd]
    · have hgood : c ≤ phiRatioNoQ y q r ∧ phiRatioNoQ y q r < d := by
        rwa [phiRatioY_eq_phiRatioNoQ_of_not_dvd hdvd] at hmem
      simp [hmem, f_dvd, f_ndvd, f_good, hdvd, hgood]
  · simp only [hmem, ↓reduceIte]
    have h1 : 0 ≤ f_dvd r * 1 := by dsimp only [f_dvd]; split_ifs <;> norm_num
    have h2 : 0 ≤ f_ndvd r * f_good r := by
      dsimp only [f_ndvd, f_good]
      split_ifs <;> norm_num
    linarith

/-- Combining CRT splitting and lifting: for `q ∈ primesLe y`, the count of residues modulo
    `primorial y` with `phiRatioY y r ∈ [c, d)` is bounded by `primorial y / q` plus `q`
    times the count in the `(1 - 1/q)`-scaled bucket. -/
lemma card_phiRatioY_halfOpen_le_div_add_mul_scaled_bucket {y q : ℕ} (hq : q ∈ primesLe y)
    (c d : ℝ) :
    (((Finset.range (primorial y)).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < d)).card : ℝ) ≤
      (primorial y : ℝ) / (q : ℝ) +
      (q : ℝ) *
        (((Finset.range (primorial y)).filter
          (fun r => (1 - 1 / (q : ℝ)) * c ≤ phiRatioY y r ∧
                    phiRatioY y r < (1 - 1 / (q : ℝ)) * d)).card : ℝ) := by
  have hq_pr : q.Prime := (mem_primesLe.mp hq).2
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
  have hL_R : (primorial y : ℝ) =
      (q : ℝ) * ((∏ p ∈ (primesLe y).erase q, p : ℕ) : ℝ) := by
    exact_mod_cast primorial_eq_mul_prod_erase hq
  have hMq_eq : ((∏ p ∈ (primesLe y).erase q, p : ℕ) : ℝ) = (primorial y : ℝ) / (q : ℝ) := by
    rw [hL_R, mul_div_cancel_left₀ _ hq_posR.ne']
  have hsplit := card_phiRatioY_halfOpen_le_split hq c d
  have hlift := card_phiRatioNoQ_halfOpen_le_scaled_bucket hq c d
  have hG_nn : (0 : ℝ) ≤
      (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
        (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) :=
    Nat.cast_nonneg _
  have hstep : ((q : ℝ) - 1) *
      (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
        (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) ≤
      (q : ℝ) *
      (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
        (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hG_nn
  have hqB : (q : ℝ) *
      (((Finset.range (∏ p ∈ (primesLe y).erase q, p)).filter
        (fun b => c ≤ phiRatioNoQ y q b ∧ phiRatioNoQ y q b < d)).card : ℝ) ≤
      (q : ℝ) *
      (((Finset.range (primorial y)).filter
        (fun r => (1 - 1 / (q : ℝ)) * c ≤ phiRatioY y r ∧
                  phiRatioY y r < (1 - 1 / (q : ℝ)) * d)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hlift hq_posR.le
  linarith

/-- Right-continuity of `F` at every `c > 0`: `F` has no positive right jumps. -/
lemma F_right_continuous {c : ℝ} (hc : 0 < c) :
    ∀ ε > 0, ∃ η > 0, F (c + η) ≤ F c + ε := by
  intro ε hε
  by_contra hno
  push Not at hno
  -- Now `hno : ∀ η > 0, F c + ε < F (c + η)`.
  set M : ℕ := Nat.ceil ((1 : ℝ) / (ε / 4)) + 1
  rcases exists_primes_gt_sum_inv_gt M (4 / ε) with ⟨Q, hQ_prop, hQ_sum⟩
  set Qmax : ℕ := Q.sup id + 1
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : 1 ≤ Qmax := by omega
    exact_mod_cast this
  set η : ℝ := c / (Qmax : ℝ) ^ 2
  have hη : 0 < η := div_pos hc (pow_pos hQmax_pos 2)
  rcases exists_F_y_gt (c + η) (show 0 < ε / 4 by linarith) with ⟨y₀, hy₀⟩
  set y : ℕ := max y₀ Qmax
  set L : ℕ := primorial y
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast primorial_pos y
  have hFy_diff : 3 * ε / 4 ≤ F_y y (c + η) - F_y y c := by
    have h1 : F_y y₀ (c + η) ≤ F_y y (c + η) := F_y_mono_y (le_max_left _ _) (c + η)
    have h2 : F c + ε < F (c + η) := hno η hη
    have h3 : F_y y c ≤ F c := F_y_le_F y c
    linarith
  have hInInterval_card : (3 * ε / 4) * (L : ℝ) ≤
      (((Finset.range L).filter (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < c + η)).card : ℝ) := by
    dsimp only [L]
    rw [card_filter_phiRatioY_halfOpen y (by linarith)]
    exact mul_le_mul_of_nonneg_right hFy_diff hL_pos.le
  let B : ℕ → Finset ℕ := fun q =>
    (Finset.range L).filter (fun r =>
      (1 - 1 / (q : ℝ)) * c ≤ phiRatioY y r ∧ phiRatioY y r < (1 - 1 / (q : ℝ)) * (c + η))
  have hB_lower : ∀ q ∈ Q, ((ε / 2) * (L : ℝ)) * ((1 : ℝ) / (q : ℝ)) ≤ ((B q).card : ℝ) := by
    intro q hqQ
    have hq_pr : q.Prime := (hQ_prop q hqQ).1
    have hqM : M < q := (hQ_prop q hqQ).2
    have hq_le_Qmax : q ≤ Qmax := by
      have : q ≤ Q.sup id := Finset.le_sup (f := id) hqQ
      omega
    have hq_mem : q ∈ primesLe y :=
      mem_primesLe.mpr ⟨le_trans hq_le_Qmax (le_max_right _ _), hq_pr⟩
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
    have hinv_q_lt : (1 : ℝ) / (q : ℝ) < ε / 4 :=
      div_nat_lt_of_ceil_div_add_one_le (by linarith) hqM.le
    have hsplit : (((Finset.range L).filter
        (fun r => c ≤ phiRatioY y r ∧ phiRatioY y r < c + η)).card : ℝ) ≤
        (L : ℝ) / (q : ℝ) + (q : ℝ) * ((B q).card : ℝ) :=
      card_phiRatioY_halfOpen_le_div_add_mul_scaled_bucket hq_mem c (c + η)
    have hdiv_le : (L : ℝ) / (q : ℝ) ≤ (ε / 4) * (L : ℝ) := by
      rw [(mul_one_div (L : ℝ) (q : ℝ)).symm, mul_comm (ε / 4)]
      exact mul_le_mul_of_nonneg_left hinv_q_lt.le hL_pos.le
    have hlin : (3 * ε / 4) * (L : ℝ) - (ε / 4) * (L : ℝ) = (ε / 2) * (L : ℝ) := by ring
    have hqB : (ε / 2) * (L : ℝ) ≤ (q : ℝ) * ((B q).card : ℝ) := by linarith
    rw [mul_one_div, div_le_iff₀ hq_posR]
    linarith
  have hB_disj : Set.PairwiseDisjoint (Q : Set ℕ) B :=
    scaled_inv_buckets_pairwiseDisjoint (Finset.range L) (phiRatioY y) Q Qmax hc
      (fun q hq => (hQ_prop q hq).1.pos)
      (fun q hq => by
        have : q ≤ Q.sup id := Finset.le_sup (f := id) hq
        omega)
  have hsum_le_L : ∑ q ∈ Q, ((B q).card : ℝ) ≤ (L : ℝ) := by
    have h := sum_card_le_card_of_pairwiseDisjoint Q (Finset.range L) B hB_disj
      (fun q _ => Finset.filter_subset _ _)
    rwa [Finset.card_range] at h
  have hsum_gt : 2 * (L : ℝ) < ∑ q ∈ Q, ((B q).card : ℝ) := by
    calc 2 * (L : ℝ)
        = ((ε / 2) * (L : ℝ)) * (4 / ε) := by field_simp [hε.ne']; ring
      _ < ((ε / 2) * (L : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) :=
        mul_lt_mul_of_pos_left hQ_sum (by positivity)
      _ = ∑ q ∈ Q, ((ε / 2) * (L : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ q ∈ Q, ((B q).card : ℝ) := Finset.sum_le_sum hB_lower
  linarith

/-! ### Part 7: Natural Density of `{n : ℕ | (φ n : ℝ) < c * n}` -/

lemma hasDensity_phiRatio_zero :
    {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n}.HasDensity (F 0) := by
  rw [Set.HasDensity, F_zero]
  have hemp : {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, zero_mul, Set.mem_empty_iff_false, iff_false, not_lt]
    exact Nat.cast_nonneg _
  rw [hemp]
  have hzero : (fun b : ℕ => (∅ : Set ℕ).partialDensity Set.univ b) = fun _ => (0 : ℝ) := by
    ext b
    simp [Set.partialDensity]
  rw [hzero]
  exact tendsto_const_nhds

/-- Explicit finite-horizon partial density bounds for the `primorial y`-periodic level set
    `{n : ℕ | phiRatioY y n < c}` around its exact periodic density `F_y y c`. -/
lemma partialDensity_phiRatioY_lt_bounds (y : ℕ) (c : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    F_y y c - (primorial y : ℝ) / (b : ℝ) ≤
      {n : ℕ | phiRatioY y n < c}.partialDensity Set.univ b ∧
    {n : ℕ | phiRatioY y n < c}.partialDensity Set.univ b ≤
      F_y y c + (primorial y : ℝ) / (b : ℝ) := by
  have hper : ∀ n : ℕ, n + primorial y ∈ {n : ℕ | phiRatioY y n < c} ↔
      n ∈ {n : ℕ | phiRatioY y n < c} := by
    intro n
    simp only [Set.mem_ofPred_eq, phiRatioY_add_primorial]
  have hbd := partialDensity_periodic_bounds (primorial_pos y) hper hb
  have hflt : (Finset.range (primorial y)).filter (· ∈ {n : ℕ | phiRatioY y n < c}) =
      (Finset.range (primorial y)).filter (fun r => phiRatioY y r < c) := by
    ext r; simp
  have hd_eq : (((Finset.range (primorial y)).filter
      (· ∈ {n : ℕ | phiRatioY y n < c})).card : ℝ) / (primorial y : ℝ) = F_y y c := by
    unfold F_y; rw [hflt]
  rwa [hd_eq] at hbd

/-- Finite-horizon lower bound on the partial density of `{n | (φ n : ℝ) < c * n}` in terms
    of the truncated periodic density `F_y y c`. -/
lemma F_y_sub_le_partialDensity_phiRatio (y : ℕ) (c : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    F_y y c - ((primorial y : ℝ) + 1) / (b : ℝ) ≤
      {n : ℕ | (φ n : ℝ) < c * n}.partialDensity Set.univ b := by
  have hbd := (partialDensity_phiRatioY_lt_bounds y c hb).1
  have hdens : {n : ℕ | phiRatioY y n < c}.partialDensity Set.univ b ≤
      1 / (b : ℝ) + {n : ℕ | (φ n : ℝ) < c * n}.partialDensity Set.univ b := by
    refine partialDensity_le_inv_add_of_subset_pos (fun n hn hmem => ?_) hb
    simp only [Set.mem_ofPred_eq] at hmem ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_lt_iff₀ hn_pos).mp (lt_of_le_of_lt (totient_div_le_phiRatioY hn y) hmem)
  have hadd : ((primorial y : ℝ) + 1) / (b : ℝ) = (primorial y : ℝ) / (b : ℝ) + 1 / (b : ℝ) :=
    add_div _ _ _
  linarith

/-- Finite-horizon upper bound on the partial density of `{n | (φ n : ℝ) < c * n}` combining
    the periodic approximation `{n | phiRatioY y n < c + η}` with the Markov tail bound. -/
lemma partialDensity_phiRatio_le_F_y_add {y b : ℕ} (hy : 1 ≤ y) (hb : 1 ≤ b)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    {n : ℕ | (φ n : ℝ) < c * n}.partialDensity Set.univ b ≤
      F_y y (c + η) + (primorial y : ℝ) / (b : ℝ) +
      2 / ((y : ℝ) * Real.log (1 + η / c)) := by
  set δ : ℝ := Real.log (1 + η / c)
  have hδ_pos : 0 < δ := Real.log_pos (by have : 0 < η / c := div_pos hη hc; linarith)
  have hcexp : c * Real.exp δ = c + η := by
    dsimp only [δ]
    rw [Real.exp_log (by have : 0 < η / c := div_pos hη hc; linarith)]
    field_simp [hc.ne']
  have hbd := (partialDensity_phiRatioY_lt_bounds y (c + η) hb).2
  have h0 : 0 ∉ {n : ℕ | (φ n : ℝ) < c * n} := by simp
  have hdens : {n : ℕ | (φ n : ℝ) < c * n}.partialDensity Set.univ b ≤
      {n : ℕ | phiRatioY y n < c + η}.partialDensity Set.univ b +
      (((Finset.Ico 1 b).filter (fun n => δ < R_y y n)).card : ℝ) / (b : ℝ) := by
    refine partialDensity_le_add_Ico_filter_div h0 (fun n hn1 hmem => ?_) hb
    simp only [Set.mem_ofPred_eq] at hmem ⊢
    rcases totient_lt_imp_phiRatioY_lt_or_R_y_gt hn1 (y := y) (δ := δ) hmem with hleft | hright
    · rw [hcexp] at hleft
      exact Or.inl hleft
    · exact Or.inr hright
  have hmark := card_R_y_gt_div_le hy hb hδ_pos
  dsimp only [δ] at hdens hmark
  linarith

lemma hasDensity_phiRatio_pos {c : ℝ} (hc : 0 < c) :
    {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (F c) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  rcases exists_F_y_gt c (show 0 < ε / 2 by linarith) with ⟨y₁, hy₁⟩
  rcases F_right_continuous hc (ε / 4) (by linarith) with ⟨η, hη, hFη⟩
  set δ : ℝ := Real.log (1 + η / c)
  set y₂ : ℕ := Nat.ceil ((2 / δ) / (ε / 4)) + 1
  have hy₂1 : 1 ≤ y₂ := by omega
  have htail_lt : 2 / ((y₂ : ℝ) * Real.log (1 + η / c)) < ε / 4 := by
    have h : (2 / δ) / (y₂ : ℝ) < ε / 4 :=
      div_nat_lt_of_ceil_div_add_one_le (by linarith) le_rfl
    rw [div_div, mul_comm δ] at h
    exact h
  set N₁ : ℕ := Nat.ceil (((primorial y₁ : ℝ) + 1) / (ε / 4)) + 1
  set N₂ : ℕ := Nat.ceil ((primorial y₂ : ℝ) / (ε / 4)) + 1
  refine ⟨max 1 (max N₁ N₂), fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hbN₁ : N₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbN₂ : N₂ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hL₁_err : ((primorial y₁ : ℝ) + 1) / (b : ℝ) < ε / 4 :=
    div_nat_lt_of_ceil_div_add_one_le (by linarith) hbN₁
  have hL₂_err : (primorial y₂ : ℝ) / (b : ℝ) < ε / 4 :=
    div_nat_lt_of_ceil_div_add_one_le (by linarith) hbN₂
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlow := F_y_sub_le_partialDensity_phiRatio y₁ c hb1
    linarith
  · have hhi := partialDensity_phiRatio_le_F_y_add hy₂1 hb1 hc hη
    have hFy₂_le : F_y y₂ (c + η) ≤ F (c + η) := F_y_le_F y₂ (c + η)
    linarith

end SchoenbergProof

/-- Schoenberg's 1928 theorem (Erdős Problem 50): the Euler totient ratio `φ(n) / n` admits a
    limiting distribution function on `[0, 1]`. -/
theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, IsDistributionOfPhiRatio f := by
  refine ⟨F, fun c hc => ?_⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact hasDensity_phiRatio_zero
  · exact hasDensity_phiRatio_pos hc_pos

end Erdos50
