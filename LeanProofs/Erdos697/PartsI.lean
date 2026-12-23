/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import LeanProofs.Erdos697DeltaLt
public import LeanProofs.Erdos697.Mertens
public import LeanProofs.Erdos697.ProbCRT
public import LeanProofs.Erdos697.APBounds

/-!
# Erdős Problem 697 (`parts.i`: `α < 1 / log 2 → δ(m, α) → 0`)

Elementary, zero-PNT proof of R. R. Hall's theorem (1992), lower half:
for every `α < 1 / log 2`, `Tendsto (δ · α) atTop (𝓝 0)`.

## Proof outline
* **Case `α < 1`:** Direct consequence of `erdos_697.variants.delta_lt`:
  `0 ≤ δ(m, α) < (m ^ α + 1) / m → 0`.
* **Case `1 ≤ α < 1 / log 2`:** Set `η = 1 - α * log 2 > 0`, `x = ⌊exp(m^α)⌋`,
  `P = (Icc 1 x).filter Prime`, `K = ⌊(α + δ₀) * log m⌋` with `δ₀ = η / (4 * log 2)`.
  1. By Chebyshev (`ProbCRT.card_omegaIn_dev_le`) and Mertens' 2nd theorem (`Mertens`),
     `dens {n | K < ω_P(n)} ≤ μ / ((δ₀/2) log m)² → 0`.
  2. For each divisor `d ∈ [2, x]` with `d ≡ 1 (mod m)`, the conditioned CRT identity
     (`ProbCRT.sum_prod_dvd_of_dvd_eq` at `u = 1/2`) bounds
     `dens {n | d ∣ n ∧ ω_P(n) ≤ K} ≤ 2^K * (∏_{p ∈ P} (1 - 1/(2p))) * w(d) / d`,
     where `w(d) = ∏_{p ∣ d} p / (2p - 1)`.
  3. Splitting `d ≤ exp(m^{1/3})` (harmonic bound `O(m^{-2/3})`) vs dyadic blocks `T = 2^k`
     with `z`-smooth / `z`-rough factorization `d = a * b` (`z = 2^{⌊k / (40 log₂ m + 40)⌋}`):
     - Smooth tail `a > 2^{k/2}`: Rankin's trick at `θ = 1 / (2 log z)` gives `O(m^{-5})`.
     - Main term `a ≤ 2^{k/2}`: Selberg sieve (`APBounds.card_ap_coprime_le_bt`) +
       `∑_{P⁺(a) ≤ z} w(a)/a ≪ (log z)^{1/2}` + `m / φ(m) ≪ log m` (`Mertens.div_totient_le`)
       gives `O((log m)^{3/2} / (m * √k))` per dyadic block, summing to
       `O((log m)^{3/2} * m^{α/2 - 1})`.
     Multiplying by `2^K * m^{-α/2} ≪ m^{1 - 3η/4 - α/2}` gives `O((log m)^{3/2} * m^{-3η/4}) → 0`.
-/

@[expose] public section

open Filter Set Real Finset Nat
open scoped Topology BigOperators

namespace Erdos697.PartsI

/-- `0 ≤ δ m α` for every `m` and `α`. -/
lemma delta_nonneg (m : ℕ) (α : ℝ) : 0 ≤ δ m α := by
  refine ge_of_tendsto (hasDensity_δ m α) ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  change (0 : ℝ) ≤ ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity
    Set.univ N
  simp only [Set.partialDensity]
  positivity

/-- Periodic upper bound on `δ m α`: if `divSet m α ⊆ S₀ ∪ ⋃_{d ∈ D} S_d` where `S₀` has period `Q₀ > 0`
    and each `S_d` has period `M d > 0`, then
    `δ m α ≤ |S₀ ∩ range Q₀| / Q₀ + ∑ d ∈ D, |S_d ∩ range (M d)| / (M d)`. -/
lemma delta_le_periodic_union {m Q₀ : ℕ} {α : ℝ} (hQ₀ : 0 < Q₀)
    (S₀ : Set ℕ) [DecidablePred (· ∈ S₀)]
    (hper₀ : ∀ n, n + Q₀ ∈ S₀ ↔ n ∈ S₀)
    (D : Finset ℕ) (M : ℕ → ℕ) (hM : ∀ d ∈ D, 0 < M d)
    (S : ℕ → Set ℕ) [∀ d, DecidablePred (· ∈ S d)]
    (hper : ∀ d ∈ D, ∀ n, n + M d ∈ S d ↔ n ∈ S d)
    (hcover : ∀ n, (∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n) →
      n ∈ S₀ ∨ ∃ d ∈ D, n ∈ S d) :
    δ m α ≤ (((Finset.range Q₀).filter (· ∈ S₀)).card : ℝ) / (Q₀ : ℝ) +
      ∑ d ∈ D, (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) / (M d : ℝ) := by
  classical
  -- Auxiliary upper bound on `(range N).filter (· ∈ T)` for any `L`-periodic set `T`.
  have hper_card : ∀ (T : Set ℕ) [DecidablePred (· ∈ T)] {L : ℕ} (hL : 0 < L)
      (_hT : ∀ n, n + L ∈ T ↔ n ∈ T) (N : ℕ),
      (((Finset.range N).filter (· ∈ T)).card : ℝ) ≤
        ((N : ℝ) / (L : ℝ)) * (((Finset.range L).filter (· ∈ T)).card : ℝ) + (L : ℝ) := by
    intro T _ L hL hT N
    have hmul : ∀ k r, k * L + r ∈ T ↔ r ∈ T := by
      intro k r
      induction k with
      | zero => simp
      | succ k ih => rw [show (k + 1) * L + r = (k * L + r) + L by ring, hT, ih]
    set c := ((Finset.range L).filter (· ∈ T)).card
    have hsub : (Finset.range N).filter (· ∈ T) ⊆
        ((Finset.range (N / L)).biUnion fun k =>
          ((Finset.range L).filter (· ∈ T)).image (fun r => k * L + r)) ∪
        ((Finset.range L).image (fun r => (N / L) * L + r)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hx ⊢
      have hdiv_eq : (x / L) * L + x % L = x := by simpa [mul_comm] using Nat.div_add_mod x L
      have hmod_lt : x % L < L := Nat.mod_lt x hL
      have hx_div : x / L ≤ N / L := Nat.div_le_div_right hx.1.le
      rcases lt_or_eq_of_le hx_div with hlt | heq
      · left
        refine ⟨x / L, hlt, x % L, ⟨hmod_lt, (hmul (x / L) (x % L)).mp (hdiv_eq.symm ▸ hx.2)⟩, hdiv_eq⟩
      · right
        exact ⟨x % L, hmod_lt, heq ▸ hdiv_eq⟩
    have hcard_nat : ((Finset.range N).filter (· ∈ T)).card ≤ (N / L) * c + L := by
      calc ((Finset.range N).filter (· ∈ T)).card
          ≤ (((Finset.range (N / L)).biUnion fun k =>
              ((Finset.range L).filter (· ∈ T)).image (fun r => k * L + r)) ∪
            ((Finset.range L).image (fun r => (N / L) * L + r))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (N / L)).biUnion fun k =>
              ((Finset.range L).filter (· ∈ T)).image (fun r => k * L + r)).card +
            ((Finset.range L).image (fun r => (N / L) * L + r)).card := Finset.card_union_le _ _
        _ ≤ (∑ k ∈ Finset.range (N / L), (((Finset.range L).filter (· ∈ T)).image (fun r => k * L + r)).card) +
            (Finset.range L).card := Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
        _ ≤ (∑ _k ∈ Finset.range (N / L), c) + L := by
            refine Nat.add_le_add ?_ (by simp)
            exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (N / L) * c + L := by simp
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]; exact_mod_cast Nat.div_mul_le_self N L
    have hcast : (((Finset.range N).filter (· ∈ T)).card : ℝ) ≤ ((N / L : ℕ) : ℝ) * (c : ℝ) + (L : ℝ) := by
      exact_mod_cast hcard_nat
    have hmul_le : ((N / L : ℕ) : ℝ) * (c : ℝ) ≤ ((N : ℝ) / (L : ℝ)) * (c : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg c)
    linarith
  set B : ℝ := (((Finset.range Q₀).filter (· ∈ S₀)).card : ℝ) / (Q₀ : ℝ) +
      ∑ d ∈ D, (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) / (M d : ℝ)
  set E : ℝ := (Q₀ : ℝ) + ∑ d ∈ D, (M d : ℝ)
  have hlim : Tendsto (fun N : ℕ => B + E / (N : ℝ)) atTop (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).add ((tendsto_const_nhds (x := E)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine le_of_tendsto_of_tendsto (hasDensity_δ m α) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  change ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity
    Set.univ N ≤ B + E / (N : ℝ)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]; simp
  rw [hIio, div_le_iff₀ hN_pos]
  have hncard : ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n => ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n)).card := by
    rw [show ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N) =
      ↑((Finset.range N).filter (fun n => ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n)) by
        ext x; simp [Set.mem_Iio, and_comm], Set.ncard_coe_finset]
  rw [hncard]
  have hsubN : (Finset.range N).filter (fun n => ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n) ⊆
      ((Finset.range N).filter (· ∈ S₀)) ∪ D.biUnion (fun d => (Finset.range N).filter (· ∈ S d)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion] at hn ⊢
    rcases hcover n hn.2 with h0 | ⟨d, hd, hSd⟩
    · exact Or.inl ⟨hn.1, h0⟩
    · exact Or.inr ⟨d, hd, hn.1, hSd⟩
  have hcard_le : (((Finset.range N).filter (fun n => ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n)).card : ℝ) ≤
      (((Finset.range N).filter (· ∈ S₀)).card : ℝ) + ∑ d ∈ D, (((Finset.range N).filter (· ∈ S d)).card : ℝ) := by
    have hnat : ((Finset.range N).filter (fun n => ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n)).card ≤
        ((Finset.range N).filter (· ∈ S₀)).card + ∑ d ∈ D, ((Finset.range N).filter (· ∈ S d)).card :=
      (Finset.card_le_card hsubN).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have h0 := hper_card S₀ hQ₀ hper₀ N
  have hD : ∑ d ∈ D, (((Finset.range N).filter (· ∈ S d)).card : ℝ) ≤
      ∑ d ∈ D, (((N : ℝ) / (M d : ℝ)) * (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) + (M d : ℝ)) :=
    Finset.sum_le_sum fun d hd => hper_card (S d) (hM d hd) (hper d hd) N
  have hrhs : (B + E / (N : ℝ)) * (N : ℝ) =
      ((N : ℝ) / (Q₀ : ℝ)) * (((Finset.range Q₀).filter (· ∈ S₀)).card : ℝ) + (Q₀ : ℝ) +
      ∑ d ∈ D, (((N : ℝ) / (M d : ℝ)) * (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) + (M d : ℝ)) := by
    rw [add_mul, div_mul_cancel₀ _ hN_pos.ne', Finset.sum_add_distrib]
    simp only [B, E, add_mul, Finset.sum_mul]
    have hterm : ∑ d ∈ D, (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) / (M d : ℝ) * (N : ℝ) =
        ∑ d ∈ D, ((N : ℝ) / (M d : ℝ)) * (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hterm]; ring
  linarith

/-- Multiplicative divisor weight `w(d) = ∏ p ∈ d.primeFactors, p / (2 * p - 1)`. -/
noncomputable def divWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))

lemma divWeight_nonneg (d : ℕ) : 0 ≤ divWeight d := by
  unfold divWeight
  refine Finset.prod_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by linarith) (by linarith)

lemma prod_le_prod_real (S : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p) (hfg : ∀ p ∈ S, f p ≤ g p) :
    ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs := Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp)
    exact mul_le_mul hga (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      (fun p hp => hfg p (Finset.mem_insert_of_mem hp))) hfs (hfa.trans hga)

lemma divWeight_le_one (d : ℕ) : divWeight d ≤ 1 := by
  unfold divWeight
  calc ∏ p ∈ d.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))
      ≤ ∏ _p ∈ d.primeFactors, (1 : ℝ) := by
        refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by linarith) (by linarith)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [div_le_one (by linarith)]; linarith
    _ = 1 := by simp

lemma divWeight_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    divWeight (a * b) = divWeight a * divWeight b := by
  unfold divWeight
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hpr := Nat.prime_of_mem_primeFactors hpa
  exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))

/-- General smooth-number Euler product upper bound: for any `z, X : ℕ` and any function `g : ℕ → ℝ`
    with `0 ≤ g p < 1` on primes `p ≤ z` and `θ : ℝ` with `0 ≤ θ < 1`:
    `∑ a ∈ (Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z), (∏ p ∈ a.primeFactors, g p) / a^(1 - θ)
       ≤ ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 + g p / (p^(1 - θ) - 1))`
    (assuming `1 < p^(1 - θ)` for all `p ∈ (Icc 1 z).filter Prime`). -/
lemma sum_smooth_mul_rpow_le (z X : ℕ) (g : ℕ → ℝ) (hg : ∀ p, p.Prime → 0 ≤ g p)
    {s : ℝ} (hs : ∀ p : ℕ, p.Prime → (1 : ℝ) < (p : ℝ) ^ s) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
        (∏ p ∈ a.primeFactors, g p) / ((a : ℝ) ^ s) ≤
      ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + g p / ((p : ℝ) ^ s - 1)) := by
  classical
  set Pz := (Finset.Icc 1 z).filter Nat.Prime
  -- Group `a` by its prime-factor set `S = a.primeFactors ⊆ Pz`!
  have hmaps : ∀ a ∈ (Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
      a.primeFactors ∈ Pz.powerset := by
    intro a ha
    rw [Finset.mem_powerset]
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_filter.mp ha).2 p hp⟩, hpr⟩
  -- For any fixed set of primes `S`, prove by induction on `S`:
  -- `∑ a ∈ (Icc 1 X).filter (fun a => a.primeFactors = S), 1 / a^s ≤ ∏ p ∈ S, 1 / (p^s - 1)`!
  have hfiber : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors = S), (1 : ℝ) / ((a : ℝ) ^ s) ≤
        ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ s - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hsub : (Finset.Icc 1 X).filter (fun a => a.primeFactors = ∅) ⊆ {1} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at ha ⊢
        by_contra hne1
        have hmem : a.minFac ∈ a.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd a, by omega⟩
        rw [ha.2] at hmem; exact Finset.notMem_empty _ hmem
      calc _ ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / ((a : ℝ) ^ s) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 1 := by simp
        _ = ∏ p ∈ (∅ : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ s - 1) := by simp
    | @insert p t hpt ih =>
      intro hS
      have hp : p.Prime := hS p (Finset.mem_insert_self p t)
      have ht : ∀ q ∈ t, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hps : (1 : ℝ) < (p : ℝ) ^ s := hs p hp
      let A := (Finset.Icc 1 X).filter (fun a => a.primeFactors = insert p t)
      let B := (Finset.Icc 1 (X + 1)) ×ˢ ((Finset.Icc 1 X).filter (fun u => u.primeFactors = t))
      let f : ℕ → ℕ × ℕ := fun a => (a.factorization p, a / p ^ (a.factorization p))
      have hf_maps : ∀ a ∈ A, f a ∈ B := by
        intro a ha
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with ⟨⟨ha1, haX⟩, hpf⟩
        have ha0 : a ≠ 0 := by omega
        have hp_mem : p ∈ a.primeFactors := hpf ▸ Finset.mem_insert_self p t
        have hk_pos : 1 ≤ a.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          rwa [Nat.support_factorization]))
        have hdvd : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
        have hk_le : a.factorization p ≤ X + 1 := by
          have h1 : a.factorization p < 2 ^ (a.factorization p) := Nat.lt_two_pow_self
          have h2 : 2 ^ (a.factorization p) ≤ p ^ (a.factorization p) := Nat.pow_le_pow_left hp.two_le _
          have h3 : p ^ (a.factorization p) ≤ a := Nat.le_of_dvd (by omega) hdvd
          omega
        set u := a / p ^ (a.factorization p)
        have hu_mul : p ^ (a.factorization p) * u = a := Nat.mul_div_cancel' hdvd
        have hu1 : 1 ≤ u := by
          have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hu_mul; omega
          exact Nat.pos_of_ne_zero hu0
        have huX : u ≤ X := (Nat.div_le_self a _).trans haX
        have hp_ndvd_u : ¬ p ∣ u := Nat.not_dvd_ordCompl hp ha0
        have hu_pf : u.primeFactors = t := by
          have hpf_mul : (p ^ (a.factorization p) * u).primeFactors =
              (p ^ (a.factorization p)).primeFactors ∪ u.primeFactors :=
            Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega)
          rw [hu_mul, hpf, Nat.primeFactors_pow _ (by omega), hp.primeFactors] at hpf_mul
          ext q
          constructor
          · intro hq
            have hq_in : q ∈ insert p t := by rw [hpf_mul]; exact Finset.mem_union_right _ hq
            rcases Finset.mem_insert.mp hq_in with rfl | hqt
            · exfalso; exact hp_ndvd_u (Nat.dvd_of_mem_primeFactors hq)
            · exact hqt
          · intro hqt
            have hq_in : q ∈ ({p} : Finset ℕ) ∪ u.primeFactors := by
              rw [← hpf_mul]; exact Finset.mem_insert_of_mem hqt
            rcases Finset.mem_union.mp hq_in with hqp | hqu
            · exfalso; exact hpt ((Finset.mem_singleton.mp hqp) ▸ hqt)
            · exact hqu
        simp only [B, f, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨hk_pos, hk_le⟩, ⟨⟨hu1, huX⟩, hu_pf⟩⟩
      have hf_inj : Set.InjOn f A := by
        intro a₁ _ a₂ _ heq
        have h1 : p ^ (a₁.factorization p) * (a₁ / p ^ (a₁.factorization p)) = a₁ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd a₁ p)
        have h2 : p ^ (a₂.factorization p) * (a₂ / p ^ (a₂.factorization p)) = a₂ :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd a₂ p)
        simp only [f, Prod.mk.injEq] at heq
        calc a₁ = p ^ (a₁.factorization p) * (a₁ / p ^ (a₁.factorization p)) := h1.symm
          _ = p ^ (a₂.factorization p) * (a₂ / p ^ (a₂.factorization p)) := by rw [heq.2, heq.1]
          _ = a₂ := h2
      have hf_val : ∀ a ∈ A, (1 : ℝ) / ((a : ℝ) ^ s) =
          (1 / ((p : ℝ) ^ s) ^ (f a).1) * (1 / (((f a).2 : ℝ) ^ s)) := by
        intro a _
        have hmul : p ^ (a.factorization p) * (a / p ^ (a.factorization p)) = a :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
        have hcast : (a : ℝ) = ((p : ℝ) ^ (a.factorization p)) * ((a / p ^ (a.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast hmul.symm
        rw [hcast, Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast (p : ℝ),
          ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm ((a.factorization p : ℕ) : ℝ) s,
          Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
        simp only [f]; ring
      have hgeom : ∑ k ∈ Finset.Icc 1 (X + 1), (1 : ℝ) / ((p : ℝ) ^ s) ^ k ≤ 1 / ((p : ℝ) ^ s - 1) := by
        set r : ℝ := 1 / ((p : ℝ) ^ s)
        have hr_pos : 0 < r := by simp only [r]; positivity
        have hr_lt1 : r < 1 := by simp only [r]; rw [div_lt_one (by linarith)]; exact hps
        have hshift : ∑ k ∈ Finset.Icc 1 (X + 1), (1 : ℝ) / ((p : ℝ) ^ s) ^ k =
            r * ∑ j ∈ Finset.range (X + 1), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro j hj; refine ⟨j + 1, ?_, by omega⟩
            simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_eq : ((p : ℝ) ^ s) ^ k = ((p : ℝ) ^ s) * ((p : ℝ) ^ s) ^ (k - 1) := by
              rw [← _root_.pow_succ', show k - 1 + 1 = k by omega]
            simp only [r]
            rw [hk_eq, one_div_pow]
            ring
        rw [hshift, geom_sum_eq hr_lt1.ne]
        have hden : 0 < 1 - r := by linarith
        have hle : (r ^ (X + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
          rw [show (r ^ (X + 1) - 1) / (r - 1) = (1 - r ^ (X + 1)) / (1 - r) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (X + 1)]) hden.le
        calc r * ((r ^ (X + 1) - 1) / (r - 1)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle hr_pos.le
          _ = 1 / ((p : ℝ) ^ s - 1) := by
              simp only [r]
              field_simp [show (p : ℝ) ^ s ≠ 0 by linarith, show (p : ℝ) ^ s - 1 ≠ 0 by linarith]
      calc ∑ a ∈ A, (1 : ℝ) / ((a : ℝ) ^ s)
          = ∑ a ∈ A, (fun x : ℕ × ℕ => (1 / ((p : ℝ) ^ s) ^ x.1) * (1 / ((x.2 : ℝ) ^ s))) (f a) :=
            Finset.sum_congr rfl hf_val
        _ = ∑ x ∈ A.image f, (1 / ((p : ℝ) ^ s) ^ x.1) * (1 / ((x.2 : ℝ) ^ s)) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => (1 / ((p : ℝ) ^ s) ^ x.1) * (1 / ((x.2 : ℝ) ^ s))) hf_inj).symm
        _ ≤ ∑ x ∈ B, (1 / ((p : ℝ) ^ s) ^ x.1) * (1 / ((x.2 : ℝ) ^ s)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) fun _ _ _ => by positivity
        _ = (∑ k ∈ Finset.Icc 1 (X + 1), (1 : ℝ) / ((p : ℝ) ^ s) ^ k) *
            (∑ u ∈ (Finset.Icc 1 X).filter (fun u => u.primeFactors = t), (1 : ℝ) / ((u : ℝ) ^ s)) := by
            simp only [B]
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ (1 / ((p : ℝ) ^ s - 1)) * ∏ q ∈ t, (1 : ℝ) / ((q : ℝ) ^ s - 1) :=
            mul_le_mul hgeom (ih ht) (Finset.sum_nonneg fun _ _ => by positivity)
              (div_nonneg zero_le_one (by linarith))
        _ = ∏ q ∈ insert p t, (1 : ℝ) / ((q : ℝ) ^ s - 1) :=
            (Finset.prod_insert (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) ^ s - 1)) hpt).symm
  -- Sum over `S ∈ Pz.powerset` and apply `Finset.prod_one_add`!
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ S ∈ Pz.powerset,
        ∑ a ∈ ((Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z)).filter (fun a => a.primeFactors = S),
          (∏ p ∈ a.primeFactors, g p) / ((a : ℝ) ^ s)
      ≤ ∑ S ∈ Pz.powerset, ∏ p ∈ S, (g p / ((p : ℝ) ^ s - 1)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
        have hcongr : ∑ a ∈ ((Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z)).filter (fun a => a.primeFactors = S),
              (∏ p ∈ a.primeFactors, g p) / ((a : ℝ) ^ s) =
            (∏ p ∈ S, g p) *
              ∑ a ∈ ((Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z)).filter (fun a => a.primeFactors = S),
                (1 : ℝ) / ((a : ℝ) ^ s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]; ring
        rw [hcongr]
        have hsub : ((Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z)).filter (fun a => a.primeFactors = S) ⊆
            (Finset.Icc 1 X).filter (fun a => a.primeFactors = S) := fun a ha => by
          simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1.1, ha.2⟩
        have hg_nn : 0 ≤ ∏ p ∈ S, g p := Finset.prod_nonneg fun p hp => hg p (hS_pr p hp)
        calc (∏ p ∈ S, g p) * _
            ≤ (∏ p ∈ S, g p) * ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors = S), (1 : ℝ) / ((a : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hg_nn
          _ ≤ (∏ p ∈ S, g p) * ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) ^ s - 1) :=
              mul_le_mul_of_nonneg_left (hfiber S hS_pr) hg_nn
          _ = ∏ p ∈ S, (g p / ((p : ℝ) ^ s - 1)) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun _ _ => by ring
    _ = ∏ p ∈ Pz, (1 + g p / ((p : ℝ) ^ s - 1)) := (Finset.prod_one_add _).symm

/-- Elementary `∑_{k=1}^N 1 / √k ≤ 2 * √N`. -/
lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 1 / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) := by
      have hs1 : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
      have hdiff : (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) = 1 := by
        have hsq1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (j + 1 : ℕ) by positivity)
        have hsq0 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (j : ℕ) by positivity)
        push_cast at hsq1 ⊢; nlinarith
      have hle_sum : Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
        linarith
      rw [div_le_iff₀ hs1]
      nlinarith [show 0 ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ) by
        have : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
        linarith]
    linarith

/-- Smooth-part / rough-part factorization of any `d ≥ 1` at threshold `z`:
    `smoothPart z d * roughPart z d = d`, every prime factor of `smoothPart z d` is `≤ z`,
    every prime factor of `roughPart z d` is `> z`, and they are coprime. -/
def smoothPart (z d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (· ≤ z), p ^ (d.factorization p)

def roughPart (z d : ℕ) : ℕ := d / smoothPart z d

lemma smoothPart_dvd (z d : ℕ) : smoothPart z d ∣ d := by
  by_cases hd : d = 0
  · subst hd; simp [smoothPart]
  · unfold smoothPart
    have hfull : (∏ p ∈ d.primeFactors, p ^ (d.factorization p)) = d :=
      (Nat.prod_primeFactors_pow_factorization hd).symm
    conv_rhs => rw [← hfull]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma smoothPart_mul_roughPart (z d : ℕ) : smoothPart z d * roughPart z d = d :=
  Nat.mul_div_cancel' (smoothPart_dvd z d)

lemma smoothPart_primeFactors_le (z : ℕ) {d : ℕ} (_hd : d ≠ 0) :
    ∀ p ∈ (smoothPart z d).primeFactors, p ≤ z := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ q ∈ d.primeFactors.filter (· ≤ z), q ^ (d.factorization q) :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdvd
  have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqp' : p ∣ q := hpr.dvd_of_dvd_pow hqp
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hqp'
  exact heq ▸ (Finset.mem_filter.mp hq).2

lemma roughPart_coprime_sieveProd (m z : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (APBounds.sieveProd m z).Coprime (roughPart z d) := by
  have hrough_eq : roughPart z d = ∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q) := by
    have hfull : (∏ q ∈ d.primeFactors, q ^ (d.factorization q)) = d :=
      (Nat.prod_primeFactors_pow_factorization hd).symm
    have hsplit : smoothPart z d * (∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q)) = d := by
      unfold smoothPart
      rw [Finset.prod_filter_mul_prod_filter_not, hfull]
    have hsp_pos : 0 < smoothPart z d := by
      unfold smoothPart
      exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    exact Nat.eq_of_mul_eq_mul_left hsp_pos ((smoothPart_mul_roughPart z d).trans hsplit.symm)
  rw [hrough_eq]
  unfold APBounds.sieveProd
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hpz : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqz : ¬ q ≤ z := (Finset.mem_filter.mp hq).2
  exact ((Nat.coprime_primes hpr hqpr).mpr (by omega)).pow_right _

lemma smoothPart_coprime_roughPart (z : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (smoothPart z d).Coprime (roughPart z d) := by
  have hrough_eq : roughPart z d = ∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q) := by
    have hfull : (∏ q ∈ d.primeFactors, q ^ (d.factorization q)) = d :=
      (Nat.prod_primeFactors_pow_factorization hd).symm
    have hsplit : smoothPart z d * (∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q)) = d := by
      unfold smoothPart
      rw [Finset.prod_filter_mul_prod_filter_not, hfull]
    have hsp_pos : 0 < smoothPart z d := by
      unfold smoothPart
      exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    exact Nat.eq_of_mul_eq_mul_left hsp_pos ((smoothPart_mul_roughPart z d).trans hsplit.symm)
  rw [hrough_eq]
  unfold smoothPart
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hpz : p ≤ z := (Finset.mem_filter.mp hp).2
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqz : ¬ q ≤ z := (Finset.mem_filter.mp hq).2
  exact (((Nat.coprime_primes hpr hqpr).mpr (by omega)).pow_left _).pow_right _

set_option maxHeartbeats 400000 in
private lemma sum_divWeight_smoothBad_le {m k L : ℕ}
    (hm16 : 16 ≤ m) (hlog2_lo : (2 / 3 : ℝ) < Real.log 2) (hlog2_lt1 : Real.log 2 < 1)
    (hL40 : 40 * Real.log (m : ℝ) ≤ (L : ℝ))
    (hk_lo : 40 ≤ k) (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (he_ge : 2 * (Nat.log 2 m + 1) ≤ k / L)
    (hz_ge_m2 : m ^ 2 ≤ 2 ^ (k / L)) :
    let e := k / L
    let z := 2 ^ e
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let SmoothBad := Bk.filter (fun d => 2 ^ (k / 2) < smoothPart z d)
    ∑ d ∈ SmoothBad, divWeight d / (d : ℝ) ≤ Real.exp 52 / ((m : ℝ) * Real.sqrt k) := by
  classical
  intro e z Bk SmoothBad
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hz_ge3 : 3 ≤ z := by change m ^ 2 ≤ z at hz_ge_m2; nlinarith
  let As := (Finset.Icc 1 (2 ^ (k + 1))).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ 2 ^ (k / 2) < a)
  have hmaps_a : ∀ d ∈ SmoothBad, smoothPart z d ∈ As := by
    intro d hd
    simp only [SmoothBad, Bk, Finset.mem_filter, Finset.mem_Ioc] at hd
    have hd0 : d ≠ 0 := by omega
    have hsp_pos : 0 < smoothPart z d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 (smoothPart_dvd z d))
    have hsp_le : smoothPart z d ≤ 2 ^ (k + 1) := (Nat.le_of_dvd (by omega) (smoothPart_dvd z d)).trans hd.1.1.2
    simp only [As, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hsp_pos, hsp_le⟩, smoothPart_primeFactors_le z hd0, hd.2⟩
  have hsum_a : ∑ d ∈ SmoothBad, divWeight d / (d : ℝ) ≤ ∑ a ∈ As, (2 : ℝ) / (a : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_a]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hcard_f : (SmoothBad.filter (fun d => smoothPart z d = a)).card ≤ 2 ^ (k + 1) / a := by
      have hinj : (SmoothBad.filter (fun d => smoothPart z d = a)).card ≤ (Finset.Icc 1 (2 ^ (k + 1) / a)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d / a) ?_ ?_
        · intro d hd
          have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
          have hd_hi : d ≤ 2 ^ (k + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).2
          have had : a ∣ d := hd'.2 ▸ smoothPart_dvd z d
          have hd_pos : 0 < d :=
            lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).1
          have hq_pos : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd_pos had) (by omega)
          rw [Finset.mem_coe, Finset.mem_Icc]
          exact ⟨hq_pos, Nat.div_le_div_right hd_hi⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 : a ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2 ▸ smoothPart_dvd z d₁
          have h2 : a ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2 ▸ smoothPart_dvd z d₂
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      simpa using hinj
    calc ∑ d ∈ SmoothBad.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ)
        ≤ ∑ _d ∈ SmoothBad.filter (fun d => smoothPart z d = a), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hlo : 2 ^ k < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1).1
          calc divWeight d / (d : ℝ) ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right (divWeight_le_one d) (Nat.cast_nonneg d)
            _ ≤ 1 / ((2 ^ k : ℕ) : ℝ) := one_div_le_one_div_of_le h2k_pos (by exact_mod_cast hlo.le)
      _ = ((SmoothBad.filter (fun d => smoothPart z d = a)).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((2 ^ (k + 1) / a : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_f) h2k_pos.le
      _ ≤ (((2 ^ (k + 1) : ℕ) : ℝ) / (a : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ h2k_pos.le
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (2 ^ (k + 1)) a
      _ = 2 / (a : ℝ) := by
          rw [pow_succ]; push_cast; field_simp [ha_pos.ne', h2k_pos.ne']
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  set θ : ℝ := 1 / (2 * Real.log (z : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 / 4 := by
    have hlogz_ge4 : (4 : ℝ) ≤ Real.log (z : ℝ) := by
      have hz_ge : Real.exp 4 ≤ (z : ℝ) := by
        have h1 : Real.exp 4 ≤ 16 ^ 2 := by
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          have : (Real.exp 1) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
          linarith
        have h2 : (16 : ℝ) ^ 2 ≤ (z : ℝ) := by
          have : 16 ^ 2 ≤ z := (Nat.pow_le_pow_left hm16 2).trans hz_ge_m2
          exact_mod_cast this
        linarith
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 4) hz_ge
    simp only [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_gt1 : ∀ p : ℕ, p.Prime → (1 : ℝ) < (p : ℝ) ^ (1 - θ) := fun p hp =>
    Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
  have hrank : ∑ a ∈ As, (2 : ℝ) / (a : ℝ) ≤
      2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) *
        ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) := by
    have h1 : ∑ a ∈ As, (2 : ℝ) / (a : ℝ) ≤
        2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) *
          ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ (k + 1))).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
            (∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ)) := by
      rw [Finset.mul_sum]
      have hsub_As : As ⊆ (Finset.Icc 1 (2 ^ (k + 1))).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z) := by
        intro a ha; simp only [As, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
      calc ∑ a ∈ As, (2 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ As, (2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ)) * ((∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_gt : 2 ^ (k / 2) < a := (Finset.mem_filter.mp ha).2.2
            have ha_pos : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            have h2k2_pos : (0 : ℝ) < (2 ^ (k / 2) : ℕ) := by positivity
            simp only [Finset.prod_const_one]
            have hrpow_ge : ((2 ^ (k / 2) : ℕ) : ℝ) ^ θ ≤ (a : ℝ) ^ θ :=
              Real.rpow_le_rpow h2k2_pos.le (by exact_mod_cast ha_gt.le) hθ_pos.le
            have hmul1 : (1 : ℝ) ≤ ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) * (a : ℝ) ^ θ := by
              rw [Real.rpow_neg h2k2_pos.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos h2k2_pos θ)]
              exact hrpow_ge
            have hsplit : (a : ℝ) ^ (1 - θ) = (a : ℝ) / (a : ℝ) ^ θ := by
              rw [Real.rpow_sub ha_pos, Real.rpow_one]
            rw [hsplit]
            have hrew : 2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) * (1 / ((a : ℝ) / (a : ℝ) ^ θ)) =
                (2 / (a : ℝ)) * (((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) * (a : ℝ) ^ θ) := by
              field_simp [ha_pos.ne', (Real.rpow_pos_of_pos ha_pos θ).ne']
            rw [hrew]
            nlinarith [show (0 : ℝ) ≤ 2 / (a : ℝ) by positivity]
        _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ (k + 1))).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
              (2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ)) * ((∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_As fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_smooth_mul_rpow_le z (2 ^ (k + 1)) (fun _ => 1) (fun _ _ => zero_le_one) hs_gt1) (by positivity))
  have hprod_z : ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) ≤
      Real.exp 52 * (Real.log (z : ℝ)) ^ 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hterm_le : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
        1 + 1 / ((p : ℝ) ^ (1 - θ) - 1) ≤
          Real.exp (2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hpz : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hpθ_le : (p : ℝ) ^ θ ≤ 7 / 4 := by
        have h1 : θ * Real.log (p : ℝ) ≤ 1 / 2 := by
          have hlp : Real.log (p : ℝ) ≤ Real.log (z : ℝ) := Real.log_le_log hp_pos (by exact_mod_cast hpz)
          simp only [θ]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        calc (p : ℝ) ^ θ = Real.exp (Real.log (p : ℝ) * θ) := Real.rpow_def_of_pos hp_pos θ
          _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 7 / 4 := hexp_half
      have hsplit_p : (p : ℝ) ^ (1 - θ) = (p : ℝ) / (p : ℝ) ^ θ := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      have hstep : 1 / ((p : ℝ) ^ (1 - θ) - 1) ≤ 2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rcases eq_or_lt_of_le hpr.two_le with rfl | hp3
        · have hsplit2 : (2 : ℝ) ^ (1 - θ) = (2 : ℝ) / (2 : ℝ) ^ θ := by simpa using hsplit_p
          have hpθ2 : (2 : ℝ) ^ θ ≤ 7 / 4 := by simpa using hpθ_le
          have h2ge : (8 / 7 : ℝ) ≤ (2 : ℝ) ^ (1 - θ) := by
            rw [hsplit2, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) θ)]
            linarith
          have hinv : 1 / ((2 : ℝ) ^ (1 - θ) - 1) ≤ 7 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          rw [one_div] at hinv
          norm_num; linarith
        · have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          have hpθ_pos : (0 : ℝ) < (p : ℝ) ^ θ := Real.rpow_pos_of_pos hp_pos θ
          have hden_pos : (0 : ℝ) < (p : ℝ) - (p : ℝ) ^ θ := by linarith
          have heq1 : 1 / ((p : ℝ) ^ (1 - θ) - 1) = (p : ℝ) ^ θ / ((p : ℝ) - (p : ℝ) ^ θ) := by
            rw [hsplit_p]; field_simp [hpθ_pos.ne', hden_pos.ne']
          rw [heq1]
          have hstep1 : (p : ℝ) ^ θ / ((p : ℝ) - (p : ℝ) ^ θ) ≤ (7 / 4 : ℝ) / ((p : ℝ) - 7 / 4) := by
            rw [div_le_div_iff₀ hden_pos (by linarith)]
            nlinarith
          have hstep2 : (7 / 4 : ℝ) / ((p : ℝ) - 7 / 4) ≤ 2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hcomb : 2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)) = (2 * (p : ℝ) + 10) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
            rw [hcomb, div_le_div_iff₀ (by linarith) (by nlinarith)]
            nlinarith
          exact hstep1.trans hstep2
      linarith [Real.add_one_le_exp (2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)))]
    have hprod_exp : ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) ≤
        Real.exp (∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      rw [Real.exp_sum]
      refine prod_le_prod_real _ _ _ (fun p hp => ?_) hterm_le
      have h1 : (1 : ℝ) < (p : ℝ) ^ (1 - θ) := hs_gt1 p (Finset.mem_filter.mp hp).2
      have : 0 ≤ 1 / ((p : ℝ) ^ (1 - θ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    rw [Finset.sum_add_distrib] at hprod_exp
    have hsum1 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (2 / (p : ℝ)) ≤ 2 * Real.log (Real.log (z : ℝ)) + 40 := by
      have hmert := (abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le z hz_ge3)).2
      have h2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (2 / (p : ℝ)) =
          2 * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hsum2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (12 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 12 := by
      have h12 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (12 / ((p : ℝ) * ((p : ℝ) - 1))) =
          12 * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h12]; linarith [Mertens.sum_inv_mul_pred_le z (by omega)]
    calc ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1))
        ≤ Real.exp (2 * Real.log (Real.log (z : ℝ)) + 52) := hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp 52 * (Real.log (z : ℝ)) ^ 2 := by
          rw [Real.exp_add, mul_comm, show (2 : ℝ) * Real.log (Real.log (z : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.log (z : ℝ)) by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos hlogz_pos 2)]
  have hdecay : ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) ≤ (m : ℝ) ^ (-9 : ℝ) := by
    have h2k2_pos : (0 : ℝ) < (2 ^ (k / 2) : ℕ) := by positivity
    have hlog_num : 9 * Real.log (m : ℝ) ≤ θ * Real.log ((2 ^ (k / 2) : ℕ) : ℝ) := by
      have hlog2k2 : Real.log ((2 ^ (k / 2) : ℕ) : ℝ) = ((k / 2 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      have hlogz_eq : Real.log (z : ℝ) = (e : ℝ) * Real.log 2 := by
        simp only [z, Nat.cast_pow, Real.log_pow]; norm_num
      rw [hlog2k2, show θ = 1 / (2 * Real.log (z : ℝ)) by rfl, hlogz_eq]
      have he_pos : (0 : ℝ) < e := by
        have : 1 ≤ e := by omega
        exact_mod_cast this
      have hcancel : (1 / (2 * ((e : ℝ) * Real.log 2))) * (((k / 2 : ℕ) : ℝ) * Real.log 2) =
          ((k / 2 : ℕ) : ℝ) / (2 * (e : ℝ)) := by
        field_simp [he_pos.ne', show Real.log 2 ≠ 0 by linarith]
      rw [hcancel, le_div_iff₀ (by positivity)]
      have heL : (e : ℝ) * (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k L
      have hk2 : (k : ℝ) - 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
        have : k ≤ 2 * (k / 2) + 1 := by omega
        have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hk40 : (40 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      nlinarith
    calc ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ)
        = Real.exp (-(θ * Real.log ((2 ^ (k / 2) : ℕ) : ℝ))) := by
          rw [Real.rpow_def_of_pos h2k2_pos]; congr 1; ring
      _ ≤ Real.exp (-(9 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (m : ℝ) ^ (-9 : ℝ) := by rw [Real.rpow_def_of_pos hm_pos]; congr 1; ring
  have hlogz_le : Real.log (z : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have h1 : Real.log (z : ℝ) ≤ (k : ℝ) := by
      have hz_le : z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k L)
      calc Real.log (z : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hz_le)
        _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
        _ ≤ (k : ℝ) := by nlinarith
    linarith
  have hsqrtk_le : Real.sqrt (k : ℝ) ≤ 2 * (m : ℝ) := by
    have hk_le_4m2 : (k : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
    calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hk_le_4m2
      _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
  have hm9_big : 2 * (Real.log (z : ℝ)) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤ (m : ℝ) ^ (9 : ℝ) := by
    have hpow9 : (m : ℝ) ^ (9 : ℝ) = (m : ℝ) ^ 9 := by norm_cast
    rw [hpow9]
    have hm16r : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    have hlogz_sq : (Real.log (z : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 4 := by nlinarith
    have h1 : 2 * (Real.log (z : ℝ)) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 * (4 * (m : ℝ) ^ 4) * ((m : ℝ) * (2 * (m : ℝ))) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsqrtk_le hm_pos.le) (by positivity) (by positivity)
    have h2 : 16 * (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 9 := by
      have : (16 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
      have : (m : ℝ) ^ 9 = (m : ℝ) ^ 3 * (m : ℝ) ^ 6 := by ring
      nlinarith [pow_nonneg hm_pos.le 6]
    linarith
  calc ∑ d ∈ SmoothBad, divWeight d / (d : ℝ)
      ≤ ∑ a ∈ As, (2 : ℝ) / (a : ℝ) := hsum_a
    _ ≤ 2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) *
          ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) := hrank
    _ ≤ 2 * (m : ℝ) ^ (-9 : ℝ) * (Real.exp 52 * (Real.log (z : ℝ)) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdecay (by norm_num)) hprod_z ?_ (by positivity)
        exact Finset.prod_nonneg fun p hp => by
          have : (1 : ℝ) < (p : ℝ) ^ (1 - θ) := hs_gt1 p (Finset.mem_filter.mp hp).2
          have : 0 ≤ 1 / ((p : ℝ) ^ (1 - θ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith
    _ = Real.exp 52 * ((2 * (Real.log (z : ℝ)) ^ 2) / (m : ℝ) ^ (9 : ℝ)) := by
        rw [Real.rpow_neg hm_pos.le]; ring
    _ ≤ Real.exp 52 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos 9) (by positivity)]
        have : Real.exp 52 * (2 * (Real.log (z : ℝ)) ^ 2) * ((m : ℝ) * Real.sqrt (k : ℝ)) =
            Real.exp 52 * (2 * (Real.log (z : ℝ)) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ))) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hm9_big (Real.exp_pos 52).le

private lemma sum_divWeight_smooth_le (m z M : ℕ) (hz3 : 3 ≤ z) :
    let Am := (Finset.Icc 1 M).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
    ∑ a ∈ Am, divWeight a / (a : ℝ) ≤ Real.exp 13 * Real.sqrt (Real.log (z : ℝ)) := by
  classical
  intro Am
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hsub_Am : Am ⊆ (Finset.Icc 1 M).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z) := by
    intro a ha; simp only [Am, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  have h1 : ∑ a ∈ Am, divWeight a / (a : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) ^ (1 : ℝ) - 1)) := by
    calc _ = ∑ a ∈ Am, (∏ p ∈ a.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))) / ((a : ℝ) ^ (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun a _ => by simp only [divWeight, Real.rpow_one]
      _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
            (∏ p ∈ a.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))) / ((a : ℝ) ^ (1 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_Am fun a _ _ => by
            simp only [Real.rpow_one]; exact div_nonneg (divWeight_nonneg a) (Nat.cast_nonneg a)
      _ ≤ _ := sum_smooth_mul_rpow_le z M (fun p => (p : ℝ) / (2 * (p : ℝ) - 1))
          (fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            exact div_nonneg (by linarith) (by linarith))
          (fun p hp => by rw [Real.rpow_one]; exact_mod_cast hp.one_lt)
  have hprod_le : ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) ^ (1 : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (2 * (p : ℝ)) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [Real.rpow_one]
      exact add_nonneg zero_le_one (div_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [Real.rpow_one]
      have hterm : ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) - 1) ≤
          1 / (2 * (p : ℝ)) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hcomb : 1 / (2 * (p : ℝ)) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) =
            ((p : ℝ) + 3) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hcomb, div_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith [Real.add_one_le_exp (1 / (2 * (p : ℝ)) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))]
  rw [Finset.sum_add_distrib] at hprod_le
  have hs1 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (2 * (p : ℝ))) ≤ Real.log (Real.log (z : ℝ)) / 2 + 10 := by
    have hmert := (abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le z hz3)).2
    have : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (2 * (p : ℝ))) =
        (1 / 2) * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hs2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    have h2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (2 / ((p : ℝ) * ((p : ℝ) - 1))) =
        2 * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; linarith [Mertens.sum_inv_mul_pred_le z (by omega)]
  calc ∑ a ∈ Am, divWeight a / (a : ℝ)
      ≤ Real.exp (Real.log (Real.log (z : ℝ)) / 2 + 12) :=
        (h1.trans hprod_le).trans (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp 12 * Real.sqrt (Real.log (z : ℝ)) := by
        rw [Real.exp_add, mul_comm, ← Real.log_sqrt hlogz_pos.le, Real.exp_log (Real.sqrt_pos.mpr hlogz_pos)]
    _ ≤ Real.exp 13 * Real.sqrt (Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 400000 in
private lemma sum_divWeight_main_le {m k L : ℕ}
    (hm16 : 16 ≤ m) (hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ))
    (hlog2_lo : (2 / 3 : ℝ) < Real.log 2)
    (hL40 : 40 ≤ L) (hL_le : (L : ℝ) ≤ 80 * Real.log (m : ℝ))
    (hk_lo : 40 ≤ k) (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (he_ge : 2 * (Nat.log 2 m + 1) ≤ k / L)
    (hz_ge_m2 : m ^ 2 ≤ 2 ^ (k / L)) :
    let e := k / L
    let z := 2 ^ e
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let Main := Bk.filter (fun d => smoothPart z d ≤ 2 ^ (k / 2))
    ∑ d ∈ Main, divWeight d / (d : ℝ) ≤ Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
  classical
  intro e z Bk Main
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hL_pos : 0 < L := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hz_ge_2m : 2 * m ≤ z := by change m ^ 2 ≤ z at hz_ge_m2; nlinarith
  have hz_ge3 : 3 ≤ z := by nlinarith
  let Am := (Finset.Icc 1 (2 ^ (k / 2))).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
  have hmaps_m : ∀ d ∈ Main, smoothPart z d ∈ Am := by
    intro d hd
    simp only [Main, Bk, Finset.mem_filter, Finset.mem_Ioc] at hd
    have hd0 : d ≠ 0 := by omega
    have hsp_pos : 0 < smoothPart z d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 (smoothPart_dvd z d))
    have hd_cop : d.Coprime m := by
      have hmod : d % m = 1 % m := hd.1.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      simp
    simp only [Am, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hsp_pos, hd.2⟩, smoothPart_primeFactors_le z hd0, hd_cop.coprime_dvd_left (smoothPart_dvd z d)⟩
  have : NeZero m := ⟨by omega⟩
  have hfiber_m : ∀ a ∈ Am,
      ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ) ≤
        (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
          (((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have ha_cop : a.Coprime m := (Finset.mem_filter.mp ha).2.2
    let r := (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m).val
    have hcard_b : (Main.filter (fun d => smoothPart z d = a)).card ≤
        ((Finset.Icc 1 (2 ^ (k + 1) / a)).filter (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b)).card := by
      refine Finset.card_le_card_of_injOn (fun d => roughPart z d) ?_ ?_
      · intro d hd
        have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
        have hd_in := Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1
        have hd_lo : 2 ^ k < d := (Finset.mem_Ioc.mp hd_in.1).1
        have hd_hi : d ≤ 2 ^ (k + 1) := (Finset.mem_Ioc.mp hd_in.1).2
        have hd_mod : d ≡ 1 [MOD m] := hd_in.2
        have hd0 : d ≠ 0 := by omega
        have hab : a * roughPart z d = d := hd'.2 ▸ smoothPart_mul_roughPart z d
        have hb1 : 1 ≤ roughPart z d :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hab; omega
        have hb_hi : roughPart z d ≤ 2 ^ (k + 1) / a :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab.le.trans hd_hi)
        have hb_mod : roughPart z d ≡ r [MOD m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          have hr_cast : (r : ZMod m) = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) :=
            ZMod.natCast_zmod_val _
          rw [hr_cast]
          have hprod1 : (a : ZMod m) * (roughPart z d : ZMod m) = 1 := by
            rw [← Nat.cast_mul, hab, (ZMod.natCast_eq_natCast_iff d 1 m).mpr hd_mod, Nat.cast_one]
          have hua : (a : ZMod m) = (ZMod.unitOfCoprime a ha_cop : ZMod m) :=
            (ZMod.coe_unitOfCoprime a ha_cop).symm
          calc (roughPart z d : ZMod m)
              = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((a : ZMod m) * (roughPart z d : ZMod m)) := by
                rw [hua, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            _ = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hprod1, mul_one]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hb1, hb_hi⟩, hb_mod, roughPart_coprime_sieveProd m z hd0⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : a * roughPart z d₁ = d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2 ▸ smoothPart_mul_roughPart z d₁
        have h2 : a * roughPart z d₂ = d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2 ▸ smoothPart_mul_roughPart z d₂
        rw [← h1, ← h2, heq]
    have hcard_b_r : ((Main.filter (fun d => smoothPart z d = a)).card : ℝ) ≤
        (((Finset.Icc 1 (2 ^ (k + 1) / a)).filter (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b)).card : ℝ) := by
      exact_mod_cast hcard_b
    have hcard_bt : ((Main.filter (fun d => smoothPart z d = a)).card : ℝ) ≤
        ((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2 :=
      hcard_b_r.trans (APBounds.card_ap_coprime_le_bt hm1 r (2 ^ (k + 1) / a) hz_ge_2m)
    calc ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ)
        ≤ ∑ _d ∈ Main.filter (fun d => smoothPart z d = a), (divWeight a / ((2 ^ k : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_filter.mp hd
          have hd_lo : 2 ^ k < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).1
          have hd0 : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hd_lo).ne'
          have hsp_ne : smoothPart z d ≠ 0 := ne_zero_of_dvd_ne_zero hd0 (smoothPart_dvd z d)
          have hrp_ne : roughPart z d ≠ 0 := by
            intro h0; have := smoothPart_mul_roughPart z d; rw [h0, mul_zero] at this; exact hd0 this.symm
          have hw_le : divWeight d ≤ divWeight a := by
            rw [← smoothPart_mul_roughPart z d, divWeight_mul_of_coprime hsp_ne hrp_ne (smoothPart_coprime_roughPart z hd0),
              hd'.2]
            exact mul_le_of_le_one_right (divWeight_nonneg a) (divWeight_le_one _)
          calc divWeight d / (d : ℝ) ≤ divWeight a / (d : ℝ) := div_le_div_of_nonneg_right hw_le (Nat.cast_nonneg d)
            _ ≤ divWeight a / ((2 ^ k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (divWeight_nonneg a) h2k_pos (by exact_mod_cast hd_lo.le)
      _ = (divWeight a / ((2 ^ k : ℕ) : ℝ)) * ((Main.filter (fun d => smoothPart z d = a)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
            (((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcard_bt (div_nonneg (divWeight_nonneg a) h2k_pos.le)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogzm_ge : Real.log (z : ℝ) / 2 ≤ Real.log ((z : ℝ) / (m : ℝ)) := by
    have h1 : (m : ℝ) ≤ Real.sqrt (z : ℝ) := by
      rw [← Real.sqrt_sq hm_pos.le]; exact Real.sqrt_le_sqrt (by exact_mod_cast hz_ge_m2)
    have h2 : Real.log (m : ℝ) ≤ Real.log (z : ℝ) / 2 := by
      calc Real.log (m : ℝ) ≤ Real.log (Real.sqrt (z : ℝ)) := Real.log_le_log hm_pos h1
        _ = Real.log (z : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg z)
    rw [Real.log_div (by positivity) hm_pos.ne']; linarith
  have hsum_wa : ∑ a ∈ Am, divWeight a / (a : ℝ) ≤ Real.exp 13 * Real.sqrt (Real.log (z : ℝ)) :=
    sum_divWeight_smooth_le m z (2 ^ (k / 2)) hz_ge3
  have hlogz_ge : (k : ℝ) / (240 * Real.log (m : ℝ)) ≤ Real.log (z : ℝ) := by
    have hlogz_eq : Real.log (z : ℝ) = (e : ℝ) * Real.log 2 := by
      simp only [z, Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlogz_eq, div_le_iff₀ (by positivity)]
    have he1 : 1 ≤ e := by omega
    have hk_lt : k < (e + 1) * L := by
      have hdiv : L * e + k % L = k := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k hL_pos
      have hmul : L * e = e * L := Nat.mul_comm L e
      have hstep : (e + 1) * L = e * L + L := by ring
      omega
    have h2e : e + 1 ≤ 2 * e := by omega
    have hk_le' : (k : ℝ) ≤ 2 * (e : ℝ) * (L : ℝ) := by
      have hnat : k ≤ 2 * e * L := hk_lt.le.trans (Nat.mul_le_mul_right L h2e)
      exact_mod_cast hnat
    have hprod_le : 2 * (e : ℝ) * (L : ℝ) ≤ 160 * Real.log (m : ℝ) * (e : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hL_le (show (0 : ℝ) ≤ 2 * (e : ℝ) by positivity)
      linarith
    have h240 : 160 * Real.log (m : ℝ) * (e : ℝ) ≤ (e : ℝ) * Real.log 2 * (240 * Real.log (m : ℝ)) := by
      have h1 : (160 : ℝ) ≤ 240 * Real.log 2 := by linarith [hlog2_lo]
      have hnn : 0 ≤ (e : ℝ) * Real.log (m : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hnn
      linarith
    linarith
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
  have hm_div_phi := Mertens.div_totient_le hm3
  have hmain_part : (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * ∑ a ∈ Am, divWeight a / (a : ℝ) ≤
      Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
    have hsqrt_lz : Real.sqrt (k : ℝ) / (16 * Real.sqrt (Real.log (m : ℝ))) ≤ Real.sqrt (Real.log (z : ℝ)) := by
      have h1 : (k : ℝ) / (256 * Real.log (m : ℝ)) ≤ Real.log (z : ℝ) := by
        have : (k : ℝ) / (256 * Real.log (m : ℝ)) ≤ (k : ℝ) / (240 * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul (by norm_num), show Real.sqrt 256 = 16 by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hinv_sqrt : 1 / Real.sqrt (Real.log (z : ℝ)) ≤ 16 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogz_pos) (Real.sqrt_pos.mpr hk_pos)]
      have := (div_le_iff₀ (show 0 < 16 * Real.sqrt (Real.log (m : ℝ)) by
        have := Real.sqrt_pos.mpr (show 0 < Real.log (m : ℝ) by linarith); positivity)).mp hsqrt_lz
      linarith
    have hsqrt_lm : Real.sqrt (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) := by
      calc Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt ((Real.log (m : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log (m : ℝ) := Real.sqrt_sq (by linarith)
    have hphi_inv : 1 / (Nat.totient m : ℝ) ≤ Real.exp 21 * Real.log (m : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hphi_pos hm_pos]
      have := (div_le_iff₀ hphi_pos).mp hm_div_phi
      linarith
    calc (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * ∑ a ∈ Am, divWeight a / (a : ℝ)
        ≤ (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (Real.exp 13 * Real.sqrt (Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_wa (by positivity)
      _ = 4 * Real.exp 13 * (1 / (Nat.totient m : ℝ)) * (1 / Real.sqrt (Real.log (z : ℝ))) := by
          have hsne : Real.sqrt (Real.log (z : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogz_pos).ne'
          have hdiv : Real.sqrt (Real.log (z : ℝ)) / Real.log (z : ℝ) = 1 / Real.sqrt (Real.log (z : ℝ)) := by
            rw [div_eq_div_iff hlogz_pos.ne' hsne, one_mul, Real.mul_self_sqrt hlogz_pos.le]
          calc (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (Real.exp 13 * Real.sqrt (Real.log (z : ℝ)))
              = 4 * Real.exp 13 * (1 / (Nat.totient m : ℝ)) * (Real.sqrt (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by ring
            _ = 4 * Real.exp 13 * (1 / (Nat.totient m : ℝ)) * (1 / Real.sqrt (Real.log (z : ℝ))) := by rw [hdiv]
      _ ≤ 4 * Real.exp 13 * (Real.exp 21 * Real.log (m : ℝ) / (m : ℝ)) *
            (16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ)) := by
          have hinv' : 1 / Real.sqrt (Real.log (z : ℝ)) ≤ 16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ) :=
            hinv_sqrt.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hphi_inv (by positivity)) hinv' (by positivity) (by positivity)
      _ = (64 * Real.exp 34) * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
          have : Real.exp 13 * Real.exp 21 = Real.exp 34 := by rw [← Real.exp_add]; norm_num
          calc 4 * Real.exp 13 * (Real.exp 21 * Real.log (m : ℝ) / (m : ℝ)) * (16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ))
              = 64 * (Real.exp 13 * Real.exp 21) * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by ring
            _ = (64 * Real.exp 34) * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by rw [this]
      _ ≤ Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h64 : (64 : ℝ) ≤ Real.exp 8 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h8]
            have : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
            linarith
          have he42 : Real.exp 8 * Real.exp 34 = Real.exp 42 := by rw [← Real.exp_add]; norm_num
          have hcoef : 64 * Real.exp 34 ≤ Real.exp 42 := by nlinarith [Real.exp_pos 34]
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have herr_part : ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2 ≤
      1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
    have hAm_card : Am.card ≤ 2 ^ (k / 2) := by
      have hsub : Am ⊆ Finset.Icc 1 (2 ^ (k / 2)) := Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by simp)
    have hz2_le : z ^ 2 * (m * (2 * m)) ≤ 2 ^ (k - k / 2) := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hexp_gap1 : 2 * e + 2 * (Nat.log 2 m + 1) + 1 ≤ k - k / 2 := by
        have h40e : 40 * e ≤ k := (Nat.mul_le_mul_right e hL40).trans (by rw [mul_comm]; exact Nat.div_mul_le_self k L)
        have he10 : 10 ≤ e := by
          have : 4 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ m)
          omega
        omega
      have h1 : z ^ 2 * (m * (2 * m)) < 2 ^ (2 * e + 2 * (Nat.log 2 m + 1) + 1) := by
        have hsq : m ^ 2 < 2 ^ (2 * (Nat.log 2 m + 1)) := by
          have := Nat.pow_lt_pow_left hm_lt (by norm_num : 2 ≠ 0)
          rwa [← pow_mul, mul_comm] at this
        have h2m2' : m * (2 * m) < 2 ^ (2 * (Nat.log 2 m + 1) + 1) := by
          rw [pow_succ]; nlinarith
        have hz2eq : z ^ 2 = 2 ^ (2 * e) := by simp only [z, ← pow_mul]; ring_nf
        rw [hz2eq, add_assoc, pow_add]
        exact Nat.mul_lt_mul_of_pos_left h2m2' (by positivity)
      exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) hexp_gap1)
    have hsqrtk_le : Real.sqrt (k : ℝ) ≤ 2 * (m : ℝ) := by
      have hk_le_4m2 : (k : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
      calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hk_le_4m2
        _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
    calc ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2
        ≤ ∑ _a ∈ Am, ((z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have : divWeight a * (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (divWeight_le_one a)
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this h2k_pos.le
      _ = (Am.card : ℝ) * ((z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ (k / 2) : ℕ) : ℝ) * ((z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAm_card) (by positivity)
      _ = (z : ℝ) ^ 2 / ((2 ^ (k - k / 2) : ℕ) : ℝ) := by
          have hpow_split : ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k / 2) : ℕ) : ℝ) * ((2 ^ (k - k / 2) : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ^ k = 2 ^ (k / 2) * 2 ^ (k - k / 2) by
              rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)])
          rw [hpow_split]; field_simp [show ((2 ^ (k / 2) : ℕ) : ℝ) ≠ 0 by positivity,
            show ((2 ^ (k - k / 2) : ℕ) : ℝ) ≠ 0 by positivity]
      _ ≤ 1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h1 : (z : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤ (z : ℝ) ^ 2 * ((m : ℝ) * (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtk_le hm_pos.le) (sq_nonneg _)
          have h2 : (z : ℝ) ^ 2 * ((m : ℝ) * (2 * (m : ℝ))) ≤ ((2 ^ (k - k / 2) : ℕ) : ℝ) := by exact_mod_cast hz2_le
          linarith
  calc ∑ d ∈ Main, divWeight d / (d : ℝ)
      = ∑ a ∈ Am, ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps_m _).symm
    _ ≤ ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
          (((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2) :=
        Finset.sum_le_sum hfiber_m
    _ = (∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
          (((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))))) +
        (∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (∑ a ∈ Am, divWeight a / (a : ℝ)) +
        1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
        refine add_le_add ?_ herr_part
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hdiv_le : ((2 ^ (k + 1) / a : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (2 ^ (k + 1)) a
        have h2eq : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          rw [pow_succ]; push_cast; ring
        have hstep1 : ((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) ≤
            (2 * ((2 ^ k : ℕ) : ℝ) / (a : ℝ)) / ((Nat.totient m : ℝ) * (Real.log (z : ℝ) / 2)) := by
          refine div_le_div₀ (by positivity) (hdiv_le.trans_eq (by rw [h2eq])) (by positivity)
            (mul_le_mul_of_nonneg_left hlogzm_ge hphi_pos.le)
        calc (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
              (((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))))
            ≤ (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
              ((2 * ((2 ^ k : ℕ) : ℝ) / (a : ℝ)) / ((Nat.totient m : ℝ) * (Real.log (z : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hstep1 (div_nonneg (divWeight_nonneg a) h2k_pos.le)
          _ = (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (divWeight a / (a : ℝ)) := by
              field_simp [h2k_pos.ne', ha_pos.ne', hphi_pos.ne', hlogz_pos.ne']; ring
    _ ≤ Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) +
        1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := add_le_add hmain_part le_rfl
    _ ≤ Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
        have : Real.exp 42 + 1 ≤ Real.exp 52 := by
          have h1 : Real.exp 42 * 2 ≤ Real.exp 52 := by
            have h2 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
            have he : Real.exp 42 * Real.exp 10 = Real.exp 52 := by rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos 42]
          have : (1 : ℝ) ≤ Real.exp 42 := Real.one_le_exp (by norm_num)
          linarith
        nlinarith

set_option maxHeartbeats 400000 in
/-- **Main Weighted Divisor Sum Bound** for `1 ≤ α < 1 / log 2`:
    For all sufficiently large `m` (with `x = ⌊exp(m^α)⌋`),
    `∑ d ∈ (Icc 2 x).filter (· ≡ 1 [MOD m]), divWeight d / d ≤ exp 60 * (log m)^2 * m^(α/2 - 1)`. -/
theorem sum_divWeight_div_le {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∀ᶠ m : ℕ in atTop,
      let x := Nat.floor (Real.exp ((m : ℝ) ^ α))
      ∑ d ∈ (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
        Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
  classical
  have htend_log_div_rpow : ∀ {r : ℝ}, 0 < r →
      Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ r) atTop (𝓝 0) := fun hr =>
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ m : ℕ in atTop, 16 ≤ m := eventually_ge_atTop 16
  have hev2 : ∀ᶠ m : ℕ in atTop, 800 * (Real.log (m : ℝ)) ^ 2 + 100 ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := htend_log_div_rpow (show (0 : ℝ) < 1 / 6 by norm_num)
    have h2 := h1.mul h1
    simp only [mul_zero] at h2
    have h3 : Tendsto (fun m : ℕ => 800 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (1 / 3 : ℝ)) + 100 / (m : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        calc Real.log (m : ℝ) / (m : ℝ) ^ (1 / 6 : ℝ) * (Real.log (m : ℝ) / (m : ℝ) ^ (1 / 6 : ℝ))
            = (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ (1 / 6 : ℝ)) := by ring
          _ = (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      have hc : Tendsto (fun m : ℕ => (100 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      simpa using (hsq.const_mul 800).add hc
    filter_upwards [h3.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with m hm hm1
    have hp : (0 : ℝ) < (m : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm1) _
    have : (800 * (Real.log (m : ℝ)) ^ 2 + 100) / (m : ℝ) ^ (1 / 3 : ℝ) < 1 := by
      convert hm using 1; ring
    exact ((div_lt_one hp).mp this).le
  have hev3 : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (1 / 3 : ℝ) + 2 ≤ (m : ℝ) ^ α := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 3 : ℝ) / (m : ℝ) ^ α + 2 / (m : ℝ) ^ α) atTop (𝓝 0) := by
      have ha : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 3 : ℝ) / (m : ℝ) ^ α) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (α - 1 / 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [← Real.rpow_sub hm_pos, one_div, ← Real.rpow_neg hm_pos.le]; congr 1; ring
      have hb : Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ) ^ α) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
      simpa using ha.add hb
    filter_upwards [h1.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with m hm hm1
    have hp : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hm1) _
    have : ((m : ℝ) ^ (1 / 3 : ℝ) + 2) / (m : ℝ) ^ α < 1 := by convert hm using 1; ring
    exact ((div_lt_one hp).mp this).le
  filter_upwards [hev1, hev2, hev3] with m hm16 h400 hm_comp
  intro x
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have : Real.exp 1 ≤ (m : ℝ) := by
      have : (16 : ℝ) ≤ m := by exact_mod_cast hm16
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hlog2_lo : (2 / 3 : ℝ) < Real.log 2 := Mertens.log2_gt_two_thirds
  have hlog2_lt1 : Real.log 2 < 1 := Mertens.log2_lt_one
  set y : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))
  have hy_le_x : y ≤ x := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hy_ge2 : 2 ≤ y := by
    have : (3 : ℝ) ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      calc (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        _ ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr h1
    have : 2 < y + 1 := by
      have hlt : (3 : ℝ) < (y : ℝ) + 1 := this.trans_lt (Nat.lt_floor_add_one _)
      exact_mod_cast (by linarith : (2 : ℝ) < (y : ℝ) + 1)
    omega
  have hpart : (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m]) =
      ((Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m])) ∪
      ((Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m])) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h2, hx⟩, hmod⟩
      rcases le_or_gt d y with hle | hgt
      · exact Or.inl ⟨⟨h2, hle⟩, hmod⟩
      · exact Or.inr ⟨⟨hgt, hx⟩, hmod⟩
    · rintro (⟨⟨h2, hle⟩, hmod⟩ | ⟨⟨hgt, hx⟩, hmod⟩)
      · exact ⟨⟨h2, hle.trans hy_le_x⟩, hmod⟩
      · exact ⟨⟨by omega, hx⟩, hmod⟩
  have hdisj : Disjoint ((Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]))
      ((Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m])) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hsmall : ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      2 * (m : ℝ) ^ (α / 2 - 1) := by
    have hle1 : ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
        ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), (1 : ℝ) / (d : ℝ) :=
      Finset.sum_le_sum fun d _ => div_le_div_of_nonneg_right (divWeight_le_one d) (Nat.cast_nonneg d)
    have hsub_img : (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]) ⊆
        (Finset.Icc 1 (y / m)).image (fun k => k * m + 1) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hd ⊢
      rcases hd with ⟨⟨hd2, hdy⟩, hmod⟩
      have hdvd : m ∣ d - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      have hmul : (d - 1) / m * m = d - 1 := Nat.div_mul_cancel hdvd
      have hk1 : 1 ≤ (d - 1) / m := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
      exact ⟨(d - 1) / m, ⟨hk1, Nat.div_le_div_right (by omega)⟩, by omega⟩
    have hinj : Set.InjOn (fun k => k * m + 1) ↑(Finset.Icc 1 (y / m)) := by
      intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.succ.inj hab)
    have hharm : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (max K 1 : ℕ) + 1 := by
      intro K
      rcases eq_or_ne K 0 with rfl | hK
      · simp
      · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
        rw [max_eq_left hK1]
        induction K, hK1 using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          have ih' := ih (by omega)
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hj_pos : (0 : ℝ) < j := by positivity
          have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
          have h1 := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
          rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at h1
          have : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / ((j + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
          linarith
    have hlog_ym : Real.log ((max (y / m) 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      have hle_y : (max (y / m) 1 : ℕ) ≤ y := max_le (Nat.div_le_self y m) (by omega)
      calc Real.log ((max (y / m) 1 : ℕ) : ℝ) ≤ Real.log (y : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hle_y)
        _ ≤ Real.log (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ))) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) (Nat.floor_le (Real.exp_pos _).le)
        _ = (m : ℝ) ^ (1 / 3 : ℝ) := Real.log_exp _
    have hsum_bd : ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), (1 : ℝ) / (d : ℝ) ≤
        ((m : ℝ) ^ (1 / 3 : ℝ) + 1) / (m : ℝ) := by
      calc _ ≤ ∑ d ∈ (Finset.Icc 1 (y / m)).image (fun k => k * m + 1), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
        _ = ∑ k ∈ Finset.Icc 1 (y / m), (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) :=
            Finset.sum_image (fun a ha b hb h => hinj ha hb h)
        _ ≤ ∑ k ∈ Finset.Icc 1 (y / m), (1 : ℝ) / ((k * m : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hk1 (by omega : 0 < m))
              (by exact_mod_cast Nat.le_succ (k * m))
        _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 (y / m), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        _ ≤ (1 / (m : ℝ)) * ((m : ℝ) ^ (1 / 3 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left ((hharm (y / m)).trans (by linarith)) (by positivity)
        _ = ((m : ℝ) ^ (1 / 3 : ℝ) + 1) / (m : ℝ) := by ring
    have hpow_cmp : ((m : ℝ) ^ (1 / 3 : ℝ) + 1) / (m : ℝ) ≤ 2 * (m : ℝ) ^ (α / 2 - 1) := by
      have h13 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (α / 2) :=
        Real.one_le_rpow (by exact_mod_cast hm1) (by linarith)
      have hrew : (m : ℝ) ^ (α / 2 - 1) = (m : ℝ) ^ (α / 2) / (m : ℝ) := by
        rw [Real.rpow_sub hm_pos, Real.rpow_one]
      rw [hrew]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    exact (hle1.trans hsum_bd).trans hpow_cmp
  set k₁ := Nat.log 2 y
  set k₂ := Nat.log 2 x
  have hk1_le : k₁ ≤ k₂ := Nat.log_mono_right hy_le_x
  have hk1_ge : 600 * (Real.log (m : ℝ)) ^ 2 + 40 ≤ (k₁ : ℝ) := by
    have hy_gt : Real.exp ((m : ℝ) ^ (1 / 3 : ℝ) - 1) ≤ (y : ℝ) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hbig : (2 : ℝ) ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
        exact he1.trans (Real.exp_le_exp.mpr h1)
      have h1 : Real.exp ((m : ℝ) ^ (1 / 3 : ℝ) - 1) + 1 ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Real.exp_sub]
        have := div_le_div_of_nonneg_left (Real.exp_pos ((m : ℝ) ^ (1 / 3 : ℝ))).le (by norm_num) he1
        linarith
      linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))]
    have hlog_y : (m : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ Real.log (y : ℝ) := by
      calc (m : ℝ) ^ (1 / 3 : ℝ) - 1 = Real.log (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ) - 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (y : ℝ) := Real.log_le_log (Real.exp_pos _) hy_gt
    have h2k1 : (y : ℝ) < ((2 ^ (k₁ + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) y
    have hlog2k1 : Real.log (y : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (y : ℝ) ≤ Real.log ((2 ^ (k₁ + 1) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) h2k1.le
        _ = ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    push_cast at hlog2k1
    nlinarith
  have hk2_le : (k₂ : ℝ) ≤ 2 * (m : ℝ) ^ α := by
    have h2k2 : ((2 ^ k₂ : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have hlog2k2 : (k₂ : ℝ) * Real.log 2 ≤ (m : ℝ) ^ α := by
      calc (k₂ : ℝ) * Real.log 2 = Real.log ((2 ^ k₂ : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow]; norm_num
        _ ≤ Real.log (x : ℝ) := Real.log_le_log (by positivity) h2k2
        _ ≤ Real.log (Real.exp ((m : ℝ) ^ α)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (Nat.floor_le (Real.exp_pos _).le)
        _ = (m : ℝ) ^ α := Real.log_exp _
    nlinarith
  have hcover_dyad : (Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m]) ⊆
      (Finset.Icc k₁ k₂).biUnion fun k =>
        (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc] at hd ⊢
    rcases hd with ⟨⟨hdy, hdx⟩, hmod⟩
    let k := Nat.log 2 (d - 1)
    have hlo : 2 ^ k ≤ d - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : d - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d - 1)
    have hk_lo : k₁ ≤ k := Nat.log_mono_right (by omega : y ≤ d - 1)
    have hk_hi : k ≤ k₂ := Nat.log_mono_right (by omega : d - 1 ≤ x)
    exact ⟨k, ⟨hk_lo, hk_hi⟩, ⟨by omega, by omega⟩, hmod⟩
  set L : ℕ := 40 * (Nat.log 2 m + 1)
  have hL_pos : 0 < L := by positivity
  have hL40_nat : 40 ≤ L := by simp only [L]; omega
  have hL_le : (L : ℝ) ≤ 80 * Real.log (m : ℝ) := by
    have hlogm_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ) := by
      have he2 : Real.exp 2 ≤ (m : ℝ) := by
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2 : (16 : ℝ) ≤ m := by exact_mod_cast hm16
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 2) he2
    have hlog2m : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have h1 : ((2 ^ (Nat.log 2 m) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 ^ (Nat.log 2 m) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]; norm_num
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) h1
    have hL_cast : (L : ℝ) = 40 * ((Nat.log 2 m : ℝ) + 1) := by simp only [L]; push_cast; ring
    nlinarith
  have hL_ge : 40 * Real.log (m : ℝ) ≤ (L : ℝ) * Real.log 2 := by
    have h2 : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have hlog2m : Real.log (m : ℝ) ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log (m : ℝ) ≤ Real.log ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := Real.log_le_log hm_pos h2.le
        _ = ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hL_cast : (L : ℝ) = 40 * ((Nat.log 2 m + 1 : ℕ) : ℝ) := by simp only [L]; push_cast; ring
    rw [hL_cast]; linarith
  have hL40_real : 40 * Real.log (m : ℝ) ≤ (L : ℝ) := by nlinarith
  have hblock : ∀ k ∈ Finset.Icc k₁ k₂,
      ∑ d ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
        Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
    intro k hk
    have hk_ge : k₁ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ k₂ := (Finset.mem_Icc.mp hk).2
    have hk_lo_nat : 40 ≤ k := by
      have : (40 : ℝ) ≤ (k : ℝ) := by
        have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        nlinarith [sq_nonneg (Real.log (m : ℝ))]
      exact_mod_cast this
    have hk_hi_m2 : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have h2 : (m : ℝ) ^ α ≤ (m : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) hα2.le
      rw [show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 by norm_cast] at h2
      have hkk2 : (k : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk_le
      linarith
    set e := k / L
    set z := 2 ^ e
    have he_ge : 2 * (Nat.log 2 m + 1) ≤ e := by
      have h1 : ((2 * (Nat.log 2 m + 1) * L : ℕ) : ℝ) ≤ (k : ℝ) := by
        have h2 : ((2 * (Nat.log 2 m + 1) : ℕ) : ℝ) ≤ 5 * Real.log (m : ℝ) := by
          have hlog2m : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
            have h' : ((2 ^ (Nat.log 2 m) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
            calc (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 ^ (Nat.log 2 m) : ℕ) : ℝ) := by
                  rw [Nat.cast_pow, Real.log_pow]; norm_num
              _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) h'
          push_cast; nlinarith
        have hk_real : 600 * (Real.log (m : ℝ)) ^ 2 + 40 ≤ (k : ℝ) := by
          have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        rw [Nat.cast_mul]
        have hprod : ((2 * (Nat.log 2 m + 1) : ℕ) : ℝ) * (L : ℝ) ≤ (5 * Real.log (m : ℝ)) * (80 * Real.log (m : ℝ)) :=
          mul_le_mul h2 hL_le (Nat.cast_nonneg _) (by positivity)
        nlinarith
      exact (Nat.le_div_iff_mul_le hL_pos).mpr (by exact_mod_cast h1)
    have hz_ge_m2 : m ^ 2 ≤ z := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hm2_lt : m ^ 2 < (2 ^ (Nat.log 2 m + 1)) ^ 2 := Nat.pow_lt_pow_left hm_lt (by norm_num)
      have hpow_eq : (2 ^ (Nat.log 2 m + 1)) ^ 2 = 2 ^ (2 * (Nat.log 2 m + 1)) := by
        rw [← pow_mul]; ring_nf
      have hle_z : 2 ^ (2 * (Nat.log 2 m + 1)) ≤ z := Nat.pow_le_pow_right (by norm_num) he_ge
      omega
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let SmoothBad := Bk.filter (fun d => 2 ^ (k / 2) < smoothPart z d)
    let Main := Bk.filter (fun d => smoothPart z d ≤ 2 ^ (k / 2))
    have hBk_split : ∑ d ∈ Bk, divWeight d / (d : ℝ) =
        (∑ d ∈ SmoothBad, divWeight d / (d : ℝ)) + (∑ d ∈ Main, divWeight d / (d : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Bk (fun d => 2 ^ (k / 2) < smoothPart z d)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Main, Finset.mem_filter, not_lt]
    rw [hBk_split]
    have hsmooth_bd : ∑ d ∈ SmoothBad, divWeight d / (d : ℝ) ≤ Real.exp 52 / ((m : ℝ) * Real.sqrt k) :=
      sum_divWeight_smoothBad_le hm16 hlog2_lo hlog2_lt1 hL40_real hk_lo_nat hk_hi_m2 he_ge hz_ge_m2
    have hmain_bd : ∑ d ∈ Main, divWeight d / (d : ℝ) ≤
        Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) :=
      sum_divWeight_main_le hm16 hlogm_ge1 hlog2_lo hL40_nat hL_le hk_lo_nat hk_hi_m2 he_ge hz_ge_m2
    have hcomb : Real.exp 52 / ((m : ℝ) * Real.sqrt k) + Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) ≤
        Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
      have he54 : 2 * Real.exp 52 ≤ Real.exp 54 := by
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he : Real.exp 2 * Real.exp 52 = Real.exp 54 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 52]
      nlinarith [Real.exp_pos 52]
    linarith
  -- Sum `hblock` over `k ∈ Icc k₁ k₂` using `sum_inv_sqrt_le`!
  have hlarge : ∑ d ∈ (Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
    have hsum_k : ∑ k ∈ Finset.Icc k₁ k₂, (1 : ℝ) / Real.sqrt k ≤ 3 * (m : ℝ) ^ (α / 2) := by
      have hsub : Finset.Icc k₁ k₂ ⊆ Finset.Icc 1 k₂ := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢
        have hk1_pos : 1 ≤ k₁ := by
          have : (40 : ℝ) ≤ (k₁ : ℝ) := by nlinarith [sq_nonneg (Real.log (m : ℝ))]
          have : 1 < k₁ + 1 := by exact_mod_cast (by linarith : (1 : ℝ) < (k₁ : ℝ) + 1)
          omega
        exact ⟨by omega, hk.2⟩
      have hsqrt_k2 : 2 * Real.sqrt (k₂ : ℝ) ≤ 3 * (m : ℝ) ^ (α / 2) := by
        have h1 : Real.sqrt (k₂ : ℝ) ≤ Real.sqrt (2 * (m : ℝ) ^ α) := Real.sqrt_le_sqrt hk2_le
        have h2 : Real.sqrt (2 * (m : ℝ) ^ α) = Real.sqrt 2 * (m : ℝ) ^ (α / 2) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt ((m : ℝ) ^ α) = (m : ℝ) ^ (α / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; congr 1; ring]
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [h2] at h1
        nlinarith [Real.rpow_pos_of_pos hm_pos (α / 2)]
      calc ∑ k ∈ Finset.Icc k₁ k₂, (1 : ℝ) / Real.sqrt k
          ≤ ∑ k ∈ Finset.Icc 1 k₂, (1 : ℝ) / Real.sqrt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 * Real.sqrt (k₂ : ℝ) := sum_inv_sqrt_le k₂
        _ ≤ 3 * (m : ℝ) ^ (α / 2) := hsqrt_k2
    calc ∑ d ∈ (Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ)
        ≤ ∑ d ∈ (Finset.Icc k₁ k₂).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])),
            divWeight d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover_dyad fun d _ _ => div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
      _ ≤ ∑ k ∈ Finset.Icc k₁ k₂,
            ∑ d ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) :=
          Mertens.sum_biUnion_le _ _ _ fun d => div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
      _ ≤ ∑ k ∈ Finset.Icc k₁ k₂, Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) :=
          Finset.sum_le_sum hblock
      _ = (Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) * ∑ k ∈ Finset.Icc k₁ k₂, (1 : ℝ) / Real.sqrt k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) * (3 * (m : ℝ) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (3 * Real.exp 54) * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
          rw [Real.rpow_sub hm_pos, Real.rpow_one]; ring
      _ ≤ Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
          have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have he : Real.exp 2 * Real.exp 54 = Real.exp 56 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 54]
  -- Combine `hsmall` and `hlarge` into `Real.exp 60 * (log m)^2 * m^(α/2 - 1)`!
  have h1 : 2 * (m : ℝ) ^ (α / 2 - 1) + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) ≤
      Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
    have : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have he60 : 2 + Real.exp 56 ≤ Real.exp 60 := by
      have h2 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have he : Real.exp 4 * Real.exp 56 = Real.exp 60 := by rw [← Real.exp_add]; norm_num
      have : (2 : ℝ) ≤ Real.exp 56 := by linarith [Real.add_one_le_exp (56 : ℝ)]
      nlinarith [Real.exp_pos 56]
    have hpow_nn : 0 ≤ (m : ℝ) ^ (α / 2 - 1) := Real.rpow_nonneg hm_pos.le _
    have hcoef : 2 + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 ≤ Real.exp 60 * (Real.log (m : ℝ)) ^ 2 := by nlinarith
    calc 2 * (m : ℝ) ^ (α / 2 - 1) + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1)
        = (2 + Real.exp 56 * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (α / 2 - 1) := by ring
      _ ≤ (Real.exp 60 * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (α / 2 - 1) :=
          mul_le_mul_of_nonneg_right hcoef hpow_nn
      _ = Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by ring
  linarith

/-- **Erdős Problem 697 (`parts.i`)**: for every `α < 1 / log 2`, `δ(m, α) → 0` as `m → ∞`. -/
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / Real.log (2 : ℝ)) :
    Tendsto (δ · α) atTop (𝓝 0) := by
  by_cases hα1 : α < 1
  · -- Case 1: `α < 1` follows immediately from `erdos_697.variants.delta_lt`!
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun m : ℕ => ((m : ℝ) ^ α + 1) / (m : ℝ)) atTop (𝓝 0) from ?_)
      (Eventually.of_forall fun m => delta_nonneg m α)
      (by filter_upwards [eventually_ge_atTop 1] with m hm; exact (erdos_697.variants.delta_lt m α hm).le)
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (by simpa using h1.add h2 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ (1 - α) + 1 / (m : ℝ)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [add_div, Real.rpow_sub hm_pos, Real.rpow_one, one_div_div]
  · -- Case 2: `1 ≤ α < 1 / log 2`!
    push Not at hα1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2_lo : (2 / 3 : ℝ) < Real.log 2 := Mertens.log2_gt_two_thirds
    have hα2 : α < 2 := by
      have : 1 / Real.log 2 < 3 / 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      linarith
    set η : ℝ := 1 - α * Real.log 2
    have hη_pos : 0 < η := by
      have := (lt_div_iff₀ hlog2_pos).mp hα; simp only [η]; linarith
    set δ₀ : ℝ := η / (4 * Real.log 2)
    have hδ₀_pos : 0 < δ₀ := by positivity
    -- Squeeze `0 ≤ δ m α ≤ cheb_tail + rankin_prefactor * sum_divWeight_div_le → 0`!
    have hdiv_ev := sum_divWeight_div_le hα1 hα2
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend_log_div_rpow : ∀ {r : ℝ}, 0 < r →
        Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ r) atTop (𝓝 0) := fun hr =>
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have htend_logsq_div_rpow : ∀ {r : ℝ}, 0 < r →
        Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ r) atTop (𝓝 0) := by
      intro r hr
      have h1 := htend_log_div_rpow (show 0 < r / 2 by linarith)
      have h2 := h1.mul h1; simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      calc Real.log (m : ℝ) / (m : ℝ) ^ (r / 2) * (Real.log (m : ℝ) / (m : ℝ) ^ (r / 2))
          = (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) ^ (r / 2) * (m : ℝ) ^ (r / 2)) := by ring
        _ = (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ r := by rw [← Real.rpow_add hm_pos, add_halves]
    have hev_cheb : ∀ᶠ m : ℕ in atTop, (α * Real.log (m : ℝ) + 22) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 < ε / 2 := by
      have h1 : Tendsto (fun m : ℕ => (α / (δ₀ / 2) ^ 2) / Real.log (m : ℝ) +
          (22 / (δ₀ / 2) ^ 2) / (Real.log (m : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop htend_logm).add
          (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_logm))
      filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith)), eventually_ge_atTop 3] with m hm hm3
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      convert hm using 1; field_simp [hlogm_pos.ne', show δ₀ / 2 ≠ 0 by linarith]
    have hev_main : ∀ᶠ m : ℕ in atTop,
        Real.exp 72 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) < ε / 2 := by
      have h1 := (htend_logsq_div_rpow (show 0 < 3 * η / 4 by linarith)).const_mul (Real.exp 72)
      simp only [mul_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))] with m hm
      convert hm using 1; ring
    have hev_aux : ∀ᶠ m : ℕ in atTop, 4 ≤ (m : ℝ) ^ α ∧ 44 ≤ δ₀ * Real.log (m : ℝ) := by
      have h1 := ((tendsto_rpow_atTop (by linarith : 0 < α)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
      have h2 := (htend_logm.const_mul_atTop hδ₀_pos).eventually (eventually_ge_atTop (44 : ℝ))
      exact h1.and h2
    have hall := (eventually_ge_atTop 3).and (hdiv_ev.and (hev_cheb.and (hev_main.and hev_aux)))
    rw [Filter.eventually_atTop] at hall
    obtain ⟨M, hM⟩ := hall
    refine ⟨M, fun m hm => ?_⟩
    rcases hM m hm with ⟨hm3, hdivW, hcheb, hmain, h4ma, h44⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    set x := Nat.floor (Real.exp ((m : ℝ) ^ α))
    have hx3 : 3 ≤ x := by
      have : (4 : ℝ) ≤ Real.exp ((m : ℝ) ^ α) := by linarith [Real.add_one_le_exp ((m : ℝ) ^ α)]
      have : 3 < x + 1 := by
        have hlt : (4 : ℝ) < (x : ℝ) + 1 := this.trans_lt (Nat.lt_floor_add_one _)
        exact_mod_cast (by linarith : (3 : ℝ) < (x : ℝ) + 1)
      omega
    set P := (Finset.Icc 1 x).filter Nat.Prime
    have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    set Q := ProbCRT.primeProd P
    set μ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    set K := Nat.floor ((α + δ₀) * Real.log (m : ℝ))
    set D := (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m])
    -- Mertens' 2nd bounds on `μ`: `α * log m - 21 ≤ μ ≤ α * log m + 20`.
    have hμ_bounds : α * Real.log (m : ℝ) - 21 ≤ μ ∧ μ ≤ α * Real.log (m : ℝ) + 20 := by
      have hmert := abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le x hx3)
      have hlogx_hi : Real.log (x : ℝ) ≤ (m : ℝ) ^ α := by
        calc Real.log (x : ℝ) ≤ Real.log (Real.exp ((m : ℝ) ^ α)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (Nat.floor_le (Real.exp_pos _).le)
          _ = (m : ℝ) ^ α := Real.log_exp _
      have hlogx_lo : (m : ℝ) ^ α / 2 ≤ Real.log (x : ℝ) := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hexp_ge : Real.exp ((m : ℝ) ^ α - 1) ≤ (x : ℝ) := by
          have hbig : (2 : ℝ) ≤ Real.exp ((m : ℝ) ^ α) := he1.trans (Real.exp_le_exp.mpr (by linarith))
          have h1 : Real.exp ((m : ℝ) ^ α - 1) + 1 ≤ Real.exp ((m : ℝ) ^ α) := by
            rw [Real.exp_sub]
            have := div_le_div_of_nonneg_left (Real.exp_pos ((m : ℝ) ^ α)).le (by norm_num) he1
            linarith
          linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ α))]
        have h1 : (m : ℝ) ^ α - 1 ≤ Real.log (x : ℝ) := by
          calc (m : ℝ) ^ α - 1 = Real.log (Real.exp ((m : ℝ) ^ α - 1)) := (Real.log_exp _).symm
            _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_ge
        linarith
      have hllx_hi : Real.log (Real.log (x : ℝ)) ≤ α * Real.log (m : ℝ) := by
        calc Real.log (Real.log (x : ℝ)) ≤ Real.log ((m : ℝ) ^ α) :=
              Real.log_le_log (by linarith) hlogx_hi
          _ = α * Real.log (m : ℝ) := Real.log_rpow hm_pos α
      have hllx_lo : α * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) hlogx_lo
        rw [Real.log_div (Real.rpow_pos_of_pos hm_pos α).ne' (by norm_num), Real.log_rpow hm_pos] at h1
        have hlog2_lt1 : Real.log 2 < 1 := by
          calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
            _ = 1 := Real.log_exp 1
        linarith
      constructor <;> linarith
    -- Apply `delta_le_periodic_union` with `S₀ = {n | K < omegaIn P n}` and `S d = {n | d ∣ n ∧ omegaIn P n ≤ K}`!
    let S₀ : Set ℕ := {n : ℕ | K < ProbCRT.omegaIn P n}
    let Mf : ℕ → ℕ := fun d => d * ProbCRT.primeProd (P \ d.primeFactors)
    let Sf : ℕ → Set ℕ := fun d => {n : ℕ | d ∣ n ∧ ProbCRT.omegaIn P n ≤ K}
    have hδ_le := delta_le_periodic_union (m := m) (α := α) (ProbCRT.primeProd_pos hP) S₀
      (fun n => by
        have hmod : n + Q ≡ n [MOD Q] := by rw [Nat.ModEq, Nat.add_mod_right]
        have heq : P.filter (· ∣ n + Q) = P.filter (· ∣ n) := by
          ext p; simp only [Finset.mem_filter, and_congr_right_iff]
          intro hp; exact Nat.ModEq.dvd_iff hmod (Finset.dvd_prod_of_mem id hp)
        simp only [S₀, Set.mem_ofPred_eq, ProbCRT.omegaIn]
        rw [show ProbCRT.primeProd P = Q from rfl, heq])
      D Mf
      (fun d hd => Nat.mul_pos (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
        (ProbCRT.primeProd_pos fun p hp => hP p (Finset.sdiff_subset hp)))
      Sf
      (fun d hd n => by
        have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
        have hdP : d.primeFactors ⊆ P := fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdx : d ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)).trans hdx⟩, hpr⟩
        have hmod : n + Mf d ≡ n [MOD Mf d] := by rw [Nat.ModEq, Nat.add_mod_right]
        have hd_iff : d ∣ n + Mf d ↔ d ∣ n := Nat.ModEq.dvd_iff hmod (dvd_mul_right d _)
        have hP_eq : P.filter (· ∣ n + Mf d) = P.filter (· ∣ n) := by
          ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro hp
          by_cases hpd : p ∈ d.primeFactors
          · exact Nat.ModEq.dvd_iff hmod ((Nat.dvd_of_mem_primeFactors hpd).trans (dvd_mul_right d _))
          · have hp' : p ∈ P \ d.primeFactors := Finset.mem_sdiff.mpr ⟨hp, hpd⟩
            exact Nat.ModEq.dvd_iff hmod ((Finset.dvd_prod_of_mem id hp').trans (dvd_mul_left _ d))
        simp only [Sf, Set.mem_ofPred_eq, hd_iff, ProbCRT.omegaIn, hP_eq])
      (fun n ⟨d, hmod, ⟨h1d, hdx⟩, hdn⟩ => by
        by_cases hK : K < ProbCRT.omegaIn P n
        · exact Or.inl hK
        · right
          refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmod⟩, hdn, by omega⟩
          · have : 1 < d := by exact_mod_cast h1d
            omega
          · exact Nat.le_floor hdx.le)
    -- Bound Term 1 (Chebyshev) `< ε / 2`!
    have hterm1 : (((Finset.range Q).filter (· ∈ S₀)).card : ℝ) / (Q : ℝ) < ε / 2 := by
      have hsub : (Finset.range Q).filter (· ∈ S₀) ⊆
          (Finset.range Q).filter (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P n : ℝ) - μ|) := by
        intro n hn
        simp only [Finset.mem_filter, S₀, Set.mem_ofPred_eq] at hn ⊢
        refine ⟨hn.1, ?_⟩
        have hK_ge : (α + δ₀) * Real.log (m : ℝ) - 1 ≤ (K : ℝ) := by
          linarith [Nat.lt_floor_add_one ((α + δ₀) * Real.log (m : ℝ))]
        have hlt : (K : ℝ) < (ProbCRT.omegaIn P n : ℝ) := by exact_mod_cast hn.2
        have : (δ₀ / 2) * Real.log (m : ℝ) ≤ (ProbCRT.omegaIn P n : ℝ) - μ := by linarith
        exact this.trans (le_abs_self _)
      have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast ProbCRT.primeProd_pos hP
      have hcard_le_r : (((Finset.range Q).filter (· ∈ S₀)).card : ℝ) ≤
          (((Finset.range Q).filter (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P n : ℝ) - μ|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h1 : (((Finset.range Q).filter (· ∈ S₀)).card : ℝ) ≤
          (Q : ℝ) * μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 :=
        hcard_le_r.trans
          (ProbCRT.card_omegaIn_dev_le hP (show 0 < (δ₀ / 2) * Real.log (m : ℝ) by positivity))
      calc (((Finset.range Q).filter (· ∈ S₀)).card : ℝ) / (Q : ℝ)
          ≤ ((Q : ℝ) * μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) / (Q : ℝ) :=
            div_le_div_of_nonneg_right h1 hQ_pos.le
        _ = μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 := by
            rw [mul_div_assoc, mul_div_cancel_left₀ _ hQ_pos.ne']
        _ ≤ (α * Real.log (m : ℝ) + 22) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ < ε / 2 := hcheb
    -- Bound Term 2 (Rankin tilt + `hdivW`) `< ε / 2`!
    have hterm2 : ∑ d ∈ D, (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) / (Mf d : ℝ) < ε / 2 := by
      have hper_d : ∀ d ∈ D,
          (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) / (Mf d : ℝ) ≤
            (2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * (divWeight d / (d : ℝ)) := by
        intro d hd
        have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
        have hdP : d.primeFactors ⊆ P := fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdx : d ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)).trans hdx⟩, hpr⟩
        have hM_pos : (0 : ℝ) < Mf d := by
          exact_mod_cast Nat.mul_pos hd_pos (ProbCRT.primeProd_pos fun p hp => hP p (Finset.sdiff_subset hp))
        -- For every `n ∈ range (Mf d)` with `d ∣ n ∧ ω_P(n) ≤ K`, `1 ≤ 2^K * (1/2)^{ω_P(n)}`.
        have hsum_le : (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) ≤
            (2 : ℝ) ^ K * ∑ n ∈ Finset.range (Mf d),
              (if d ∣ n then ∏ p ∈ P, (if p ∣ n then (1 / 2 : ℝ) else 1) else 0) := by
          rw [← Finset.sum_boole, Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hn : n ∈ Sf d
          · have hnd : d ∣ n := hn.1
            simp only [hn, hnd, ↓reduceIte]
            have hprod_eq : ∏ p ∈ P, (if p ∣ n then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ (ProbCRT.omegaIn P n) := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
            rw [hprod_eq]
            have hpow : (2 : ℝ) ^ (ProbCRT.omegaIn P n) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hn.2
            have hinv : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (ProbCRT.omegaIn P n) =
                (2 : ℝ) ^ K / (2 : ℝ) ^ (ProbCRT.omegaIn P n) := by rw [one_div_pow, mul_one_div]
            rw [hinv, one_le_div (by positivity)]
            exact hpow
          · simp only [hn, ↓reduceIte]
            refine mul_nonneg (by positivity) ?_
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
            · exact le_rfl
        have hcrt := ProbCRT.sum_prod_dvd_of_dvd_eq hP hd_pos hdP (fun _ => (1 / 2 : ℝ))
        rw [hcrt] at hsum_le
        have hdiv_step : (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) / (Mf d : ℝ) ≤
            (2 : ℝ) ^ K * (((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
              ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) := by
          rw [div_le_iff₀ hM_pos]
          linarith [show (2 : ℝ) ^ K * ((Mf d : ℝ) * ((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
              ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) =
            (2 : ℝ) ^ K * (((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
              ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) * (Mf d : ℝ) by ring]
        refine hdiv_step.trans_eq ?_
        -- Algebra: `(∏_{p ∣ d} 1/2) * (∏_{p ∈ P \ pf(d)} (1 - 1/(2p))) = (∏_{p ∈ P} (1 - 1/(2p))) * divWeight d`!
        have hP_split : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) =
            (∏ p ∈ d.primeFactors, (1 - 1 / (2 * (p : ℝ)))) *
            ∏ p ∈ P \ d.primeFactors, (1 - 1 / (2 * (p : ℝ))) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hdP]
        have hcongr_sdiff : ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ)) =
            ∏ p ∈ P \ d.primeFactors, (1 - 1 / (2 * (p : ℝ))) :=
          Finset.prod_congr rfl fun p _ => by ring
        have hfactor_d : ∏ p ∈ d.primeFactors, (1 / 2 : ℝ) =
            (∏ p ∈ d.primeFactors, (1 - 1 / (2 * (p : ℝ)))) * divWeight d := by
          unfold divWeight
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          field_simp [show (p : ℝ) ≠ 0 by linarith, show 2 * (p : ℝ) - 1 ≠ 0 by linarith]
        rw [hcongr_sdiff, hP_split, hfactor_d]
        ring
      have h2K_le : (2 : ℝ) ^ K ≤ (m : ℝ) ^ (1 - 3 * η / 4) := by
        have hK_le : (K : ℝ) ≤ (α + δ₀) * Real.log (m : ℝ) := Nat.floor_le (by positivity)
        have hcoef : (α + δ₀) * Real.log 2 = 1 - 3 * η / 4 := by
          simp only [δ₀, η]; field_simp [hlog2_pos.ne']; ring
        calc (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
              rw [← Real.log_pow, Real.exp_log (by positivity)]
          _ ≤ Real.exp ((1 - 3 * η / 4) * Real.log (m : ℝ)) := by
              apply Real.exp_le_exp.mpr; rw [← hcoef]; nlinarith
          _ = (m : ℝ) ^ (1 - 3 * η / 4) := by rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      have hprod_le : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp 11 * (m : ℝ) ^ (-(α / 2)) := by
        have h1 : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp (-(μ / 2)) := by
          rw [show -(μ / 2) = ∑ p ∈ P, -(1 / (2 * (p : ℝ))) by
            simp only [μ]; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring]
          rw [Real.exp_sum]
          refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p _ => ?_)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
            have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith
          · linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))]
        calc ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp (-(μ / 2)) := h1
          _ ≤ Real.exp (11 - (α / 2) * Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp 11 * (m : ℝ) ^ (-(α / 2)) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hm_pos]
              congr 2; ring
      calc ∑ d ∈ D, (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) / (Mf d : ℝ)
          ≤ ∑ d ∈ D, ((2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * (divWeight d / (d : ℝ))) :=
            Finset.sum_le_sum hper_d
        _ = (2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * ∑ d ∈ D, divWeight d / (d : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((m : ℝ) ^ (1 - 3 * η / 4) * (Real.exp 11 * (m : ℝ) ^ (-(α / 2)))) *
            (Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1)) := by
            have hprod_nn : 0 ≤ ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) :=
              Finset.prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
                have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
            have hW_nn : 0 ≤ ∑ d ∈ D, divWeight d / (d : ℝ) :=
              Finset.sum_nonneg fun d _ => div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
            exact mul_le_mul (mul_le_mul h2K_le hprod_le hprod_nn (by positivity)) hdivW hW_nn (by positivity)
        _ = Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
            have he71 : Real.exp 11 * Real.exp 60 = Real.exp 71 := by rw [← Real.exp_add]; norm_num
            have hpow_comb : (m : ℝ) ^ (1 - 3 * η / 4) * (m : ℝ) ^ (-(α / 2)) * (m : ℝ) ^ (α / 2 - 1) =
                ((m : ℝ) ^ (3 * η / 4))⁻¹ := by
              rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
              congr 1; ring
            calc ((m : ℝ) ^ (1 - 3 * η / 4) * (Real.exp 11 * (m : ℝ) ^ (-(α / 2)))) *
                  (Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1))
                = (Real.exp 11 * Real.exp 60) * (Real.log (m : ℝ)) ^ 2 *
                  ((m : ℝ) ^ (1 - 3 * η / 4) * (m : ℝ) ^ (-(α / 2)) * (m : ℝ) ^ (α / 2 - 1)) := by ring
              _ = Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
                  rw [he71, hpow_comb, ← div_eq_mul_inv]
        _ ≤ Real.exp 72 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (sq_nonneg _)
        _ < ε / 2 := hmain
    have hδ_nn : 0 ≤ δ m α := delta_nonneg m α
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_nn]
    linarith

end Erdos697.PartsI
