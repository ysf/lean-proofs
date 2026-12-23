/-
SPDX-License-Identifier: CC-BY-NC-4.0 AND Apache-2.0
Copyright (c) 2026 ysf

Original proofs and helper lemmas in this file are licensed under the Creative Commons
Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0); see LICENSE.

The definition `Erdos697.δ` and the theorem statement signatures `Erdos697.density_exists` and
`Erdos697.erdos_697.variants.delta_lt` are reused from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/697.lean`, Copyright 2026 The Formal Conjectures Authors)
under the Apache License, Version 2.0; see `THIRD_PARTY_LICENSES/APACHE-2.0.txt`
(https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import LeanProofs.Defs

/-!
# Erdős Problem 697 (`density_exists` and `variants.delta_lt`)

Kernel-verified proof of two unformalized theorems from `FormalConjectures/ErdosProblems/697.lean`:
1. `density_exists`: The set `A(m, α)` of natural numbers divisible by some `d ≡ 1 (mod m)`
   with `1 < d < exp (m ^ α)` is periodic (finite union of arithmetic progressions), hence
   admits an exact natural density `δ(m, α)`.
2. `erdos_697.variants.delta_lt`: For every `m > 0` and `α : ℝ`,
   `δ(m, α) < (m ^ α + 1) / m`, proved via the finite union bound on partial densities
   combined with a telescoping harmonic bound from `Real.add_one_le_exp`.
-/

@[expose] public section

open Filter Set Real
open scoped Topology BigOperators

namespace Erdos697

/-- Target divisibility set of Erdős Problem 697. -/
private def divSet (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}

/-- Finite set of admissible divisors `d ≡ 1 [MOD m]` with `1 < d < exp (m ^ α)`. -/
private noncomputable def validDivisors (m : ℕ) (α : ℝ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range (Nat.floor (exp (m ^ α)) + 2)).filter fun d =>
    d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α))

private lemma mem_validDivisors {m : ℕ} {α : ℝ} {d : ℕ} :
    d ∈ validDivisors m α ↔ d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) := by
  classical
  simp only [validDivisors, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, _, hd⟩
  have hlt : d < Nat.floor (exp (m ^ α)) + 1 := by
    exact_mod_cast (Nat.lt_floor_add_one (exp (m ^ α))).trans_le' hd.le
  omega

private lemma validDivisors_gt_one {m : ℕ} {α : ℝ} {d : ℕ} (hd : d ∈ validDivisors m α) :
    1 < d := by
  have h1 : (1 : ℝ) < (d : ℝ) := (mem_validDivisors.mp hd).2.1
  exact_mod_cast h1

private lemma divSet_eq_exists_validDivisors (m : ℕ) (α : ℝ) (n : ℕ) :
    n ∈ divSet m α ↔ ∃ d ∈ validDivisors m α, d ∣ n := by
  simp only [divSet, Set.mem_ofPred_eq, mem_validDivisors]
  constructor
  · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, ⟨h1, h2⟩, h3⟩
  · rintro ⟨d, ⟨h1, h2⟩, h3⟩; exact ⟨d, h1, h2, h3⟩

/-- Rewrite `partialDensity` on `ℕ` in terms of `Finset.range` filtering. -/
private lemma partialDensity_eq_filter_card (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N =
      open scoped Classical in (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  classical
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have h1 : S ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ S)) := by
    ext x; simp [Set.mem_Iio, and_comm]
  have h2 : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]
    simp
  rw [h1, Set.ncard_coe_finset, h2]

/-- Every `L`-periodic subset of `ℕ` (`L > 0`) admits natural density `|(S ∩ [0, L))| / L`. -/
private lemma hasDensity_of_periodic {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, n + L ∈ S ↔ n ∈ S) :
    HasDensity S (((S ∩ Set.Iio L).ncard : ℝ) / (L : ℝ)) := by
  classical
  have hper_mul : ∀ k r, k * L + r ∈ S ↔ r ∈ S := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have : (k + 1) * L + r = (k * L + r) + L := by ring
      rw [this, hper, ih]
  set c : ℕ := ((Finset.range L).filter (· ∈ S)).card
  have hc_eq : (S ∩ Set.Iio L).ncard = c := by
    have hset : S ∩ Set.Iio L = ↑((Finset.range L).filter (· ∈ S)) := by
      ext x
      simp [Set.mem_Iio, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hc_eq, HasDensity]
  have hcount : ∀ N : ℕ,
      (N / L) * c ≤ ((Finset.range N).filter (· ∈ S)).card ∧
      ((Finset.range N).filter (· ∈ S)).card ≤ (N / L) * c + L := by
    intro N
    set q := N / L
    set r := N % L
    have hqL : q * L + r = N := by
      simpa [mul_comm] using Nat.div_add_mod N L
    have hblock : ∀ k, ((Finset.Ico (k * L) ((k + 1) * L)).filter (· ∈ S)).card = c := by
      intro k
      have himg : (Finset.Ico (k * L) ((k + 1) * L)).filter (· ∈ S) =
          ((Finset.range L).filter (· ∈ S)).image (fun j => k * L + j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxS⟩
          have hkx : x < k * L + L := by linarith
          refine ⟨x - k * L, ⟨by omega, ?_⟩, by omega⟩
          have : k * L + (x - k * L) = x := by omega
          exact (hper_mul k (x - k * L)).mp (this.symm ▸ hxS)
        · rintro ⟨j, ⟨hj, hjS⟩, rfl⟩
          exact ⟨⟨by omega, by nlinarith⟩, (hper_mul k j).mpr hjS⟩
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    have hblocks_card : ∀ m : ℕ, ((Finset.range (m * L)).filter (· ∈ S)).card = m * c := by
      intro m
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
    have hsub : (Finset.range (q * L)).filter (· ∈ S) ⊆ (Finset.range N).filter (· ∈ S) :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hlow : q * c ≤ ((Finset.range N).filter (· ∈ S)).card := by
      rw [← hblocks_card q]
      exact Finset.card_le_card hsub
    have hsup : (Finset.range N).filter (· ∈ S) ⊆
        (Finset.range (q * L)).filter (· ∈ S) ∪ Finset.Ico (q * L) N := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      by_cases hlt : x < q * L
      · exact Or.inl ⟨hlt, hx.2⟩
      · exact Or.inr ⟨by omega, hx.1⟩
    have hhi : ((Finset.range N).filter (· ∈ S)).card ≤ q * c + L := by
      calc ((Finset.range N).filter (· ∈ S)).card
          ≤ ((Finset.range (q * L)).filter (· ∈ S) ∪ Finset.Ico (q * L) N).card :=
            Finset.card_le_card hsup
        _ ≤ ((Finset.range (q * L)).filter (· ∈ S)).card + (Finset.Ico (q * L) N).card :=
            Finset.card_union_le _ _
        _ = q * c + (N - q * L) := by rw [hblocks_card q, Nat.card_Ico]
        _ ≤ q * c + L := by have := Nat.mod_lt N hL; omega
    exact ⟨hlow, hhi⟩
  -- Squeeze `partialDensity` between `c / L - c / N` and `c / L + L / N`.
  have hzero_c : Tendsto (fun N : ℕ => (c : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzero_L : Tendsto (fun N : ℕ => (L : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlower_tendsto :
      Tendsto (fun N : ℕ => (c : ℝ) / (L : ℝ) - (c : ℝ) / (N : ℝ)) atTop (𝓝 ((c : ℝ) / (L : ℝ))) := by
    simpa using tendsto_const_nhds.sub hzero_c
  have hupper_tendsto :
      Tendsto (fun N : ℕ => (c : ℝ) / (L : ℝ) + (L : ℝ) / (N : ℝ)) atTop (𝓝 ((c : ℝ) / (L : ℝ))) := by
    simpa using tendsto_const_nhds.add hzero_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    rw [partialDensity_eq_filter_card]
    have hlow : ((N / L : ℕ) : ℝ) * (c : ℝ) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := by
      exact_mod_cast (hcount N).1
    have hdiv_ge : (N : ℝ) / (L : ℝ) - 1 ≤ ((N / L : ℕ) : ℝ) := by
      have hrem : N < (N / L + 1) * L := by
        have := Nat.div_add_mod N L
        have := Nat.mod_lt N hL
        nlinarith
      have hremR : (N : ℝ) < (((N / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hrem
      have := (div_lt_iff₀ hL_pos).mpr hremR
      linarith
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hnum : ((N : ℝ) / (L : ℝ) - 1) * (c : ℝ) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hdiv_ge hc_nn).trans hlow
    rw [le_div_iff₀ hN_pos]
    have hrewrite : ((c : ℝ) / (L : ℝ) - (c : ℝ) / (N : ℝ)) * (N : ℝ) =
        ((N : ℝ) / (L : ℝ) - 1) * (c : ℝ) := by
      field_simp [hN_pos.ne', hL_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    rw [partialDensity_eq_filter_card]
    have hhi : (((Finset.range N).filter (· ∈ S)).card : ℝ) ≤ ((N / L : ℕ) : ℝ) * (c : ℝ) + (L : ℝ) := by
      exact_mod_cast (hcount N).2
    have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]
      exact_mod_cast Nat.div_mul_le_self N L
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hmul_le : ((N / L : ℕ) : ℝ) * (c : ℝ) ≤ (N : ℝ) / (L : ℝ) * (c : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le hc_nn
    rw [div_le_iff₀ hN_pos]
    have hrewrite : ((c : ℝ) / (L : ℝ) + (L : ℝ) / (N : ℝ)) * (N : ℝ) =
        (N : ℝ) / (L : ℝ) * (c : ℝ) + (L : ℝ) := by
      field_simp [hN_pos.ne', hL_pos.ne']
    linarith

/-- For each `m` and `α`, the density of integers divisible by some `d ≡ 1 (mod m)`
with `1 < d < exp (m ^ α)` exists. -/
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  let L : ℕ := ∏ d ∈ validDivisors m α, d
  have hL : 0 < L :=
    Finset.prod_pos fun d hd => Nat.zero_lt_of_lt (validDivisors_gt_one hd)
  refine ⟨_, hasDensity_of_periodic hL fun n => ?_⟩
  change n + L ∈ divSet m α ↔ n ∈ divSet m α
  simp only [divSet_eq_exists_validDivisors]
  constructor
  · rintro ⟨d, hd, hdvd⟩
    refine ⟨d, hd, ?_⟩
    have hdL : d ∣ L := Finset.dvd_prod_of_mem _ hd
    exact (Nat.dvd_add_left hdL).mp hdvd
  · rintro ⟨d, hd, hdvd⟩
    refine ⟨d, hd, ?_⟩
    have hdL : d ∣ L := Finset.dvd_prod_of_mem _ hd
    exact Nat.dvd_add hdvd hdL

/-- Natural density `δ(m, α)` chosen by `Classical.epsilon` (matching `FormalConjectures`). -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ :=
  Classical.epsilon fun δ ↦ HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ

theorem hasDensity_δ (m : ℕ) (α : ℝ) : HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} (δ m α) :=
  Classical.epsilon_spec (density_exists m α)

/-- Union bound: the natural density of `divSet m α` is at most `∑_{d ∈ validDivisors} 1 / d`. -/
private lemma delta_le_sum_inv (m : ℕ) (α : ℝ) :
    δ m α ≤ ∑ d ∈ validDivisors m α, (1 : ℝ) / (d : ℝ) := by
  classical
  set D := validDivisors m α
  set B : ℝ := ∑ d ∈ D, (1 : ℝ) / (d : ℝ)
  have hzero_D : Tendsto (fun N : ℕ => (D.card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => B + (D.card : ℝ) / (N : ℝ)) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add hzero_D
  refine le_of_tendsto_of_tendsto (hasDensity_δ m α) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  change (divSet m α).partialDensity Set.univ N ≤ B + (D.card : ℝ) / (N : ℝ)
  rw [partialDensity_eq_filter_card, div_le_iff₀ hN_pos]
  -- Cover `divSet m α ∩ range N` by `{n < N | d ∣ n}` for `d ∈ D`.
  have hcover : (Finset.range N).filter (· ∈ divSet m α) ⊆
      D.biUnion fun d => (Finset.range N).filter (d ∣ ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at hn ⊢
    rcases (divSet_eq_exists_validDivisors m α n).mp hn.2 with ⟨d, hd, hdvd⟩
    exact ⟨d, hd, hn.1, hdvd⟩
  have hmult_card : ∀ d ∈ D, (((Finset.range N).filter (d ∣ ·)).card : ℝ) ≤
      (N : ℝ) / (d : ℝ) + 1 := by
    intro d hd
    have hd_pos : 0 < d := Nat.zero_lt_of_lt (validDivisors_gt_one hd)
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hinj : ((Finset.range N).filter (d ∣ ·)).card ≤ (Finset.range (N / d + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
      · intro n hn
        have hn' : n < N ∧ d ∣ n := by
          simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] using hn
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hn'.1.le)
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : d ∣ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' : d ∣ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have ha_eq := Nat.mul_div_cancel' ha'
        have hb_eq := Nat.mul_div_cancel' hb'
        rw [← ha_eq, ← hb_eq, hab]
    have hnat : ((Finset.range N).filter (d ∣ ·)).card ≤ N / d + 1 := by
      simpa using hinj
    have hcast : (((Finset.range N).filter (d ∣ ·)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnat
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_posR]
      exact_mod_cast Nat.div_mul_le_self N d
    linarith
  have hcard_nat : ((Finset.range N).filter (· ∈ divSet m α)).card ≤
      ∑ d ∈ D, ((Finset.range N).filter (d ∣ ·)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard_real : (((Finset.range N).filter (· ∈ divSet m α)).card : ℝ) ≤
      ∑ d ∈ D, ((N : ℝ) / (d : ℝ) + 1) := by
    calc (((Finset.range N).filter (· ∈ divSet m α)).card : ℝ)
        ≤ ∑ d ∈ D, (((Finset.range N).filter (d ∣ ·)).card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ d ∈ D, ((N : ℝ) / (d : ℝ) + 1) := Finset.sum_le_sum hmult_card
  have hrhs : ∑ d ∈ D, ((N : ℝ) / (d : ℝ) + 1) = (B + (D.card : ℝ) / (N : ℝ)) * (N : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      add_mul, div_mul_cancel₀ _ hN_pos.ne']
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  linarith

/-- Elementary telescoping harmonic bound: `∑_{k=1}^K 1/k ≤ 1 + log K` for all `K ≥ 1`. -/
private lemma harmonic_le_one_add_log : ∀ K : ℕ, 1 ≤ K →
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ K hK ih =>
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
    have hsplit : ∑ k ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) + 1 / ((K : ℝ) + 1) := by
      have : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
      push_cast; rfl
    have hstep : 1 / ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 1) - Real.log (K : ℝ) := by
      have hexp : (K : ℝ) / ((K : ℝ) + 1) ≤ Real.exp (-(1 / ((K : ℝ) + 1))) := by
        have h1 := Real.add_one_le_exp (-(1 / ((K : ℝ) + 1)))
        have heq : -(1 / ((K : ℝ) + 1)) + 1 = (K : ℝ) / ((K : ℝ) + 1) := by
          field_simp [hK1_pos.ne']; ring
        linarith
      have hlog := Real.log_le_log (div_pos hK_pos hK1_pos) hexp
      rw [Real.log_div hK_pos.ne' hK1_pos.ne', Real.log_exp] at hlog
      linarith
    rw [hsplit]
    push_cast
    linarith

/-- Erdős Problem 697 (`variants.delta_lt`): for every `m > 0` and `α : ℝ`,
`δ(m, α) < (m ^ α + 1) / m`. -/
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    δ m α < (m ^ α + 1) / m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
  by_cases hD : (validDivisors m α).Nonempty
  · -- Nonempty divisor set: map each `d ∈ validDivisors m α` to `k = (d - 1) / m ∈ [1, K]`.
    set D := validDivisors m α
    set dmax := D.max' hD
    set K := (dmax - 1) / m
    have hd_form : ∀ d ∈ D, 1 ≤ (d - 1) / m ∧ ((d - 1) / m) * m + 1 = d := by
      intro d hd
      have hgt := validDivisors_gt_one hd
      have hmod : d ≡ 1 [MOD m] := (mem_validDivisors.mp hd).1
      have hdvd : m ∣ (d - 1) := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      have hmul : ((d - 1) / m) * m = d - 1 := Nat.div_mul_cancel hdvd
      have hk1 : 1 ≤ (d - 1) / m :=
        Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hmul
          omega
      exact ⟨hk1, by omega⟩
    have hK_ge1 : 1 ≤ K := (hd_form dmax (D.max'_mem hD)).1
    have hK_eq : K * m + 1 = dmax := (hd_form dmax (D.max'_mem hD)).2
    have hD_sub : D ⊆ (Finset.Icc 1 K).image (fun k => k * m + 1) := by
      intro d hd
      have hle : d ≤ dmax := D.le_max' d hd
      have ⟨hk1, hkeq⟩ := hd_form d hd
      refine Finset.mem_image.mpr ⟨(d - 1) / m, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, hkeq⟩
      exact Nat.div_le_div_right (by omega)
    have hinj : Set.InjOn (fun k => k * m + 1) ↑(Finset.Icc 1 K) := by
      intro a _ b _ hab
      dsimp only at hab
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.succ.inj hab)
    have hsum_le : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
      calc ∑ d ∈ D, (1 : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ (Finset.Icc 1 K).image (fun k => k * m + 1), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => by positivity
        _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) :=
            Finset.sum_image (fun a ha b hb h => hinj ha hb h)
    have hstrict : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) <
        ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m : ℕ) : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK_ge1⟩⟩ fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hm
      have hkm_lt : ((k * m : ℕ) : ℝ) < ((k * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (k * m)
      exact one_div_lt_one_div_of_lt hkm_pos hkm_lt
    have hfactor : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m : ℕ) : ℝ) =
        (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hlogK : Real.log (K : ℝ) < (m : ℝ) ^ α := by
      have hdmax_lt : (dmax : ℝ) < Real.exp ((m : ℝ) ^ α) :=
        (mem_validDivisors.mp (D.max'_mem hD)).2.2
      have hK_lt_dmax : (K : ℝ) < (dmax : ℝ) := by
        have : K < dmax := by nlinarith
        exact_mod_cast this
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
      calc Real.log (K : ℝ)
          < Real.log (Real.exp ((m : ℝ) ^ α)) :=
            Real.log_lt_log hK_pos (hK_lt_dmax.trans hdmax_lt)
        _ = (m : ℝ) ^ α := Real.log_exp _
    have hharm := harmonic_le_one_add_log K hK_ge1
    calc δ m α
        ≤ ∑ d ∈ D, (1 : ℝ) / (d : ℝ) := delta_le_sum_inv m α
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := hsum_le
      _ < ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m : ℕ) : ℝ) := hstrict
      _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := hfactor
      _ ≤ (1 / (m : ℝ)) * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ ≤ (1 / (m : ℝ)) * (1 + (m : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((m : ℝ) ^ α + 1) / (m : ℝ) := by ring
  · -- Empty divisor set: `δ(m, α) ≤ 0 < (m ^ α + 1) / m`.
    have hEmpty : validDivisors m α = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    have hle0 : δ m α ≤ 0 := by
      simpa [hEmpty] using delta_le_sum_inv m α
    have hpos : (0 : ℝ) < ((m : ℝ) ^ α + 1) / (m : ℝ) := by positivity
    linarith

end Erdos697
