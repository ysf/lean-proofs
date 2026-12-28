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
  let A : Set ℕ := {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}
  -- Auxiliary upper bound on `(range N).filter (· ∈ T)` for any `L`-periodic set `T`.
  have hper_card : ∀ (T : Set ℕ) [DecidablePred (· ∈ T)] {L : ℕ} (hL : 0 < L)
      (hT : ∀ n, n + L ∈ T ↔ n ∈ T) (N : ℕ),
      (((Finset.range N).filter (· ∈ T)).card : ℝ) ≤
        ((N : ℝ) / (L : ℝ)) * (((Finset.range L).filter (· ∈ T)).card : ℝ) + (L : ℝ) := by
    intro T _ L hL hT N
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]; exact_mod_cast Nat.div_mul_le_self N L
    have hcast : (((Finset.range N).filter (· ∈ T)).card : ℝ) ≤
        ((N / L : ℕ) : ℝ) * (((Finset.range L).filter (· ∈ T)).card : ℝ) + (L : ℝ) := by
      exact_mod_cast (Mertens.periodic_card_bounds T hL hT N).2
    have hmul_le : ((N / L : ℕ) : ℝ) * (((Finset.range L).filter (· ∈ T)).card : ℝ) ≤
        ((N : ℝ) / (L : ℝ)) * (((Finset.range L).filter (· ∈ T)).card : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
    linarith
  set B : ℝ := (((Finset.range Q₀).filter (· ∈ S₀)).card : ℝ) / (Q₀ : ℝ) +
      ∑ d ∈ D, (((Finset.range (M d)).filter (· ∈ S d)).card : ℝ) / (M d : ℝ)
  set E : ℝ := (Q₀ : ℝ) + ∑ d ∈ D, (M d : ℝ)
  have hlim : Tendsto (fun N : ℕ => B + E / (N : ℝ)) atTop (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).add ((tendsto_const_nhds (x := E)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine le_of_tendsto_of_tendsto (hasDensity_δ m α) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  change A.partialDensity Set.univ N ≤ B + E / (N : ℝ)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]; simp
  rw [hIio, div_le_iff₀ hN_pos]
  have hncard : (A ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ A)).card := by
    rw [show A ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ A)) by
      ext x; simp [Set.mem_Iio, and_comm], Set.ncard_coe_finset]
  rw [hncard]
  have hsubN : (Finset.range N).filter (· ∈ A) ⊆
      ((Finset.range N).filter (· ∈ S₀)) ∪ D.biUnion (fun d => (Finset.range N).filter (· ∈ S d)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion] at hn ⊢
    rcases hcover n hn.2 with h0 | ⟨d, hd, hSd⟩
    · exact Or.inl ⟨hn.1, h0⟩
    · exact Or.inr ⟨d, hd, hn.1, hSd⟩
  have hcard_le : (((Finset.range N).filter (· ∈ A)).card : ℝ) ≤
      (((Finset.range N).filter (· ∈ S₀)).card : ℝ) + ∑ d ∈ D, (((Finset.range N).filter (· ∈ S d)).card : ℝ) := by
    have hnat :=
      (Finset.card_le_card hsubN).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have h0 := hper_card S₀ hQ₀ hper₀ N
  have hD := Finset.sum_le_sum fun d hd => hper_card (S d) (hM d hd) (hper d hd) N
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
    ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p :=
  Mertens.prod_le_prod_real S f g hf hfg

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

/-- Finite geometric tail bound: for `r > 1` and `N ≥ 1`,
    `∑ k ∈ Icc 1 N, 1 / r ^ k ≤ 1 / (r - 1)`. -/
lemma sum_inv_pow_Icc_le {r : ℝ} (hr : 1 < r) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / r ^ k ≤ 1 / (r - 1) := by
  set q : ℝ := 1 / r
  have hq_nn : 0 ≤ q := div_nonneg zero_le_one (by linarith)
  have h1q : 0 < 1 - q := by
    simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; exact hr
  have htel : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / r ^ k =
      q ^ 1 / (1 - q) - q ^ (N + 1) / (1 - q) := by
    rw [← Mertens.sum_Icc_telescope_sub (fun k => q ^ k / (1 - q)) hN]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← one_div_pow]; change q ^ k = q ^ k / (1 - q) - q ^ (k + 1) / (1 - q)
    rw [_root_.pow_succ]; field_simp [h1q.ne']
  have hqq : q ^ 1 / (1 - q) = 1 / (r - 1) := by
    simp only [q, pow_one]
    field_simp [show r ≠ 0 by linarith, show r - 1 ≠ 0 by linarith]
  linarith [div_nonneg (pow_nonneg hq_nn (N + 1)) h1q.le]

/-- Factoring out the `p`-part of a `(insert p t)`-smooth multiple of `p` yields an exponent
    in `Icc 1 (X + 1)` and a `t`-smooth cofactor in `Icc 1 X`. -/
lemma smooth_dvd_ordProj_bounds {X p a : ℕ} {t : Finset ℕ} (hp : p.Prime)
    (ha1 : 1 ≤ a) (haX : a ≤ X) (hsub : a.primeFactors ⊆ insert p t) (hpa : p ∣ a) :
    (1 ≤ a.factorization p ∧ a.factorization p ≤ X + 1) ∧
      ((1 ≤ a / p ^ (a.factorization p) ∧ a / p ^ (a.factorization p) ≤ X) ∧
        (a / p ^ (a.factorization p)).primeFactors ⊆ t) := by
  have ha0 : a ≠ 0 := by omega
  have hp_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
  have hk_pos : 1 ≤ a.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hdvd : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
  have hk_le : a.factorization p ≤ X + 1 := by
    have h1 : a.factorization p < 2 ^ (a.factorization p) := Nat.lt_two_pow_self
    have h2 : 2 ^ (a.factorization p) ≤ p ^ (a.factorization p) := Nat.pow_le_pow_left hp.two_le _
    have h3 : p ^ (a.factorization p) ≤ a := Nat.le_of_dvd (by omega) hdvd
    omega
  set u := a / p ^ (a.factorization p)
  have hu_mul : p ^ (a.factorization p) * u = a := Nat.mul_div_cancel' hdvd
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu_mul; omega
  have huX : u ≤ X := (Nat.div_le_self a _).trans haX
  have hu_sub : u.primeFactors ⊆ t := by
    intro q hq
    have hqa : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd), ha0⟩
    rcases Finset.mem_insert.mp (hsub hqa) with rfl | hqt
    · exact absurd (Nat.dvd_of_mem_primeFactors hq) (Nat.not_dvd_ordCompl hp ha0)
    · exact hqt
  exact ⟨⟨hk_pos, hk_le⟩, ⟨hu1, huX⟩, hu_sub⟩

/-- Multiplicative split of `(∏ q ∈ a.primeFactors, g q) / a ^ s` along the `p`-part of `a`. -/
lemma smooth_mul_rpow_ordProj_eq {p a : ℕ} (hp : p.Prime) (ha0 : a ≠ 0) (hpa : p ∣ a)
    (g : ℕ → ℝ) (s : ℝ) :
    (∏ q ∈ a.primeFactors, g q) / ((a : ℝ) ^ s) =
      (g p / ((p : ℝ) ^ s) ^ (a.factorization p)) *
        ((∏ q ∈ (a / p ^ (a.factorization p)).primeFactors, g q) /
          (((a / p ^ (a.factorization p) : ℕ) : ℝ) ^ s)) := by
  have hp_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
  have hk_ne : a.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  have hdvd : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
  set u := a / p ^ (a.factorization p)
  have hu_mul : p ^ (a.factorization p) * u = a := Nat.mul_div_cancel' hdvd
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_mul; exact ha0 hu_mul.symm
  have hp_not_u : p ∉ u.primeFactors := fun h =>
    Nat.not_dvd_ordCompl hp ha0 (Nat.dvd_of_mem_primeFactors h)
  have hpf_a : a.primeFactors = insert p u.primeFactors := by
    rw [← hu_mul, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu0,
      Nat.primeFactors_pow _ hk_ne, hp.primeFactors, ← Finset.insert_eq]
  have hcast : (a : ℝ) = ((p : ℝ) ^ (a.factorization p)) * (u : ℝ) := by
    exact_mod_cast hu_mul.symm
  rw [hpf_a, Finset.prod_insert hp_not_u, hcast,
    Real.mul_rpow (by positivity) (Nat.cast_nonneg u), ← Real.rpow_natCast (p : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm ((a.factorization p : ℕ) : ℝ) s,
    Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, _root_.div_mul_div_comm]

/-- Single-prime Euler-product step: inserting `p ∉ t` multiplies the `t`-smooth sum bound
    by `1 + g p / (p ^ s - 1)`. -/
lemma sum_smooth_subset_insert_le (X : ℕ) (g : ℕ → ℝ) {p : ℕ} {t : Finset ℕ}
    (hp : p.Prime) (hpt : p ∉ t) (hg : ∀ q, q.Prime → 0 ≤ g q)
    {s : ℝ} (hps : (1 : ℝ) < (p : ℝ) ^ s) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ insert p t),
        (∏ q ∈ a.primeFactors, g q) / ((a : ℝ) ^ s) ≤
      (1 + g p / ((p : ℝ) ^ s - 1)) *
        ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ t),
          (∏ q ∈ a.primeFactors, g q) / ((a : ℝ) ^ s) := by
  classical
  let w : ℕ → ℝ := fun a => (∏ q ∈ a.primeFactors, g q) / ((a : ℝ) ^ s)
  have hw_nn : ∀ a : ℕ, 0 ≤ w a := fun a =>
    div_nonneg (Finset.prod_nonneg fun q hq => hg q (Nat.prime_of_mem_primeFactors hq)) (by positivity)
  let A := (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ insert p t)
  let A₀ := (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ t)
  let A₁ := A.filter (p ∣ ·)
  let B := Finset.Icc 1 (X + 1) ×ˢ A₀
  let f : ℕ → ℕ × ℕ := fun a => (a.factorization p, a / p ^ (a.factorization p))
  have hA₀ : A.filter (fun a => ¬ p ∣ a) = A₀ := by
    ext a
    simp only [A, A₀, Finset.mem_filter, Finset.mem_Icc, Finset.subset_iff]
    constructor
    · rintro ⟨⟨⟨ha1, haX⟩, hsub⟩, hndvd⟩
      refine ⟨⟨ha1, haX⟩, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp (hsub hq) with rfl | hqt
      · exact absurd (Nat.dvd_of_mem_primeFactors hq) hndvd
      · exact hqt
    · rintro ⟨⟨ha1, haX⟩, hsub⟩
      refine ⟨⟨⟨ha1, haX⟩, fun q hq => Finset.mem_insert_of_mem (hsub hq)⟩, fun hdvd => ?_⟩
      exact hpt (hsub (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
  have hf_maps : ∀ a ∈ A₁, f a ∈ B := by
    intro a ha
    simp only [A₁, A, Finset.mem_filter, Finset.mem_Icc] at ha
    rcases ha with ⟨⟨⟨ha1, haX⟩, hsub⟩, hpa⟩
    simp only [B, A₀, f, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
    exact smooth_dvd_ordProj_bounds hp ha1 haX hsub hpa
  have hf_inj : Set.InjOn f A₁ := by
    intro a₁ _ a₂ _ heq
    have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd a₁ p)
    have h2 := Nat.mul_div_cancel' (Nat.ordProj_dvd a₂ p)
    simp only [f, Prod.mk.injEq] at heq
    rw [← h1, ← h2, heq.2, heq.1]
  have hf_val : ∀ a ∈ A₁, w a = (g p / ((p : ℝ) ^ s) ^ (f a).1) * w (f a).2 := by
    intro a ha
    simp only [A₁, A, Finset.mem_filter, Finset.mem_Icc] at ha
    exact smooth_mul_rpow_ordProj_eq hp (by omega) ha.2 g s
  have hgeom : ∑ k ∈ Finset.Icc 1 (X + 1), (1 : ℝ) / ((p : ℝ) ^ s) ^ k ≤ 1 / ((p : ℝ) ^ s - 1) :=
    sum_inv_pow_Icc_le hps (by omega)
  have hA₁ : ∑ a ∈ A₁, w a ≤ (g p / ((p : ℝ) ^ s - 1)) * ∑ u ∈ A₀, w u := by
    calc ∑ a ∈ A₁, w a
        = ∑ a ∈ A₁, (fun x : ℕ × ℕ => (g p / ((p : ℝ) ^ s) ^ x.1) * w x.2) (f a) :=
          Finset.sum_congr rfl hf_val
      _ = ∑ x ∈ A₁.image f, (g p / ((p : ℝ) ^ s) ^ x.1) * w x.2 :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => (g p / ((p : ℝ) ^ s) ^ x.1) * w x.2) hf_inj).symm
      _ ≤ ∑ x ∈ B, (g p / ((p : ℝ) ^ s) ^ x.1) * w x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) fun x _ _ =>
            mul_nonneg (div_nonneg (hg p hp) (by positivity)) (hw_nn x.2)
      _ = (g p * ∑ k ∈ Finset.Icc 1 (X + 1), (1 : ℝ) / ((p : ℝ) ^ s) ^ k) * ∑ u ∈ A₀, w u := by
          simp only [B, Finset.sum_product]
          rw [← Finset.sum_mul_sum]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (g p * (1 / ((p : ℝ) ^ s - 1))) * ∑ u ∈ A₀, w u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (hg p hp))
            (Finset.sum_nonneg fun u _ => hw_nn u)
      _ = (g p / ((p : ℝ) ^ s - 1)) * ∑ u ∈ A₀, w u := by ring
  calc ∑ a ∈ A, w a
      = ∑ a ∈ A₁, w a + ∑ a ∈ A₀, w a := by
        rw [← Finset.sum_filter_add_sum_filter_not A (p ∣ ·), hA₀]
    _ ≤ (g p / ((p : ℝ) ^ s - 1)) * ∑ u ∈ A₀, w u + ∑ u ∈ A₀, w u := add_le_add hA₁ le_rfl
    _ = (1 + g p / ((p : ℝ) ^ s - 1)) * ∑ u ∈ A₀, w u := by ring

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
  let w : ℕ → ℝ := fun a => (∏ q ∈ a.primeFactors, g q) / ((a : ℝ) ^ s)
  have hw_nn : ∀ a : ℕ, 0 ≤ w a := fun a =>
    div_nonneg (Finset.prod_nonneg fun q hq => hg q (Nat.prime_of_mem_primeFactors hq)) (by positivity)
  have hgen : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ P), w a ≤
        ∏ p ∈ P, (1 + g p / ((p : ℝ) ^ s - 1)) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      have hsub : (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ ∅) ⊆ {1} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at ha ⊢
        by_contra hne1
        have hmem : a.minFac ∈ a.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd a, by omega⟩
        exact Finset.notMem_empty _ (ha.2 hmem)
      calc ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ ∅), w a
          ≤ ∑ a ∈ ({1} : Finset ℕ), w a :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hw_nn a
        _ = 1 := by simp [w]
        _ = ∏ p ∈ (∅ : Finset ℕ), (1 + g p / ((p : ℝ) ^ s - 1)) := by simp
    | @insert p t hpt ih =>
      intro hP
      have hp : p.Prime := hP p (Finset.mem_insert_self p t)
      have ht : ∀ q ∈ t, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
      have hps : (1 : ℝ) < (p : ℝ) ^ s := hs p hp
      calc ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ insert p t), w a
          ≤ (1 + g p / ((p : ℝ) ^ s - 1)) *
              ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ t), w a :=
            sum_smooth_subset_insert_le X g hp hpt hg hps
        _ ≤ (1 + g p / ((p : ℝ) ^ s - 1)) * ∏ q ∈ t, (1 + g q / ((q : ℝ) ^ s - 1)) :=
            mul_le_mul_of_nonneg_left (ih ht)
              (add_nonneg zero_le_one (div_nonneg (hg p hp) (by linarith)))
        _ = ∏ q ∈ insert p t, (1 + g q / ((q : ℝ) ^ s - 1)) :=
            (Finset.prod_insert (f := fun q => 1 + g q / ((q : ℝ) ^ s - 1)) hpt).symm
  have hfilt : (Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z) =
      (Finset.Icc 1 X).filter (fun a => a.primeFactors ⊆ (Finset.Icc 1 z).filter Nat.Prime) := by
    ext a
    simp only [Finset.mem_filter, Finset.subset_iff, Finset.mem_Icc, and_congr_right_iff]
    intro _
    exact ⟨fun h p hp => ⟨⟨(Nat.prime_of_mem_primeFactors hp).one_le, h p hp⟩,
        Nat.prime_of_mem_primeFactors hp⟩,
      fun h p hp => (h hp).1.2⟩
  simpa only [hfilt] using hgen _ fun _ hp => (Finset.mem_filter.mp hp).2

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

lemma smoothPart_primeFactors_le (z d : ℕ) :
    ∀ p ∈ (smoothPart z d).primeFactors, p ≤ z := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdvd
  have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqp' : p ∣ q := hpr.dvd_of_dvd_pow hqp
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hqp'
  exact heq ▸ (Finset.mem_filter.mp hq).2

lemma smoothPart_pos (z d : ℕ) : 0 < smoothPart z d :=
  Finset.prod_pos fun _q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _

lemma roughPart_eq_prod (z : ℕ) {d : ℕ} (hd : d ≠ 0) :
    roughPart z d = ∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q) := by
  have hsplit : smoothPart z d *
      ∏ q ∈ d.primeFactors.filter (fun q => ¬ q ≤ z), q ^ (d.factorization q) = d := by
    rw [smoothPart, Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization hd]
  exact Nat.eq_of_mul_eq_mul_left (smoothPart_pos z d) ((smoothPart_mul_roughPart z d).trans hsplit.symm)

lemma coprime_roughPart_of_dvd_le {a z d : ℕ} (hd : d ≠ 0)
    (ha : ∀ p, p.Prime → p ∣ a → p ≤ z) : a.Coprime (roughPart z d) := by
  rw [roughPart_eq_prod z hd]
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqz : ¬ q ≤ z := (Finset.mem_filter.mp hq).2
  exact ((hqpr.coprime_iff_not_dvd.mpr fun hqa => hqz (ha q hqpr hqa)).symm).pow_right _

lemma roughPart_coprime_sieveProd (m z : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (APBounds.sieveProd m z).Coprime (roughPart z d) :=
  coprime_roughPart_of_dvd_le hd fun p hp hpd => by
    unfold APBounds.sieveProd at hpd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    have hq' := Finset.mem_filter.mp hq
    exact (Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hpq ▸ (Finset.mem_Icc.mp hq'.1).2

lemma smoothPart_coprime_roughPart (z : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (smoothPart z d).Coprime (roughPart z d) :=
  coprime_roughPart_of_dvd_le hd fun p hp hpd =>
    smoothPart_primeFactors_le z d p (Nat.mem_primeFactors.mpr ⟨hp, hpd, (smoothPart_pos z d).ne'⟩)

/-- Two-sided log bound for `Nat.log 2 n`: for every `n ≥ 1`,
    `(Nat.log 2 n : ℝ) * log 2 ≤ log n ≤ (Nat.log 2 n + 1 : ℝ) * log 2`. -/
lemma natLog2_mul_log2_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · calc (Nat.log 2 n : ℝ) * Real.log 2 = Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  · calc Real.log (n : ℝ) ≤ Real.log ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) :=
          Real.log_le_log hn_pos (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le)
      _ = ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

/-- Absorb a multiplicative constant into an exponential: `c ≤ exp d → a + d ≤ b → c * exp a ≤ exp b`. -/
lemma mul_exp_le_exp {c a d b : ℝ} (hc : c ≤ Real.exp d) (hab : a + d ≤ b) :
    c * Real.exp a ≤ Real.exp b :=
  calc c * Real.exp a ≤ Real.exp d * Real.exp a := mul_le_mul_of_nonneg_right hc (Real.exp_pos a).le
    _ = Real.exp (a + d) := by rw [mul_comm, ← Real.exp_add]
    _ ≤ Real.exp b := Real.exp_le_exp.mpr hab

lemma sqrt_le_two_mul {m k : ℕ} (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2) :
    Real.sqrt (k : ℝ) ≤ 2 * (m : ℝ) :=
  (Real.sqrt_le_sqrt (by nlinarith : (k : ℝ) ≤ (2 * (m : ℝ)) ^ 2)).trans_eq
    (Real.sqrt_sq (by positivity))

/-- Unified Mertens Euler-product bound: if `0 ≤ f p ≤ c₁ / p + c₂ / (p * (p - 1))` on all
    primes `p ≤ z` (`z ≥ 3`, `c₁, c₂ ≥ 0`), then
    `∏ p ∈ (Icc 1 z).filter Prime, (1 + f p) ≤ exp (20 * c₁ + c₂) * (log z) ^ c₁`. -/
lemma prod_one_add_primesLE_le {z : ℕ} (hz3 : 3 ≤ z) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {f : ℕ → ℝ}
    (hf_nn : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime, 0 ≤ f p)
    (hf_le : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
      f p ≤ c₁ / (p : ℝ) + c₂ / ((p : ℝ) * ((p : ℝ) - 1))) :
    ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + f p) ≤
      Real.exp (20 * c₁ + c₂) * (Real.log (z : ℝ)) ^ c₁ := by
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hprod_exp : ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + f p) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
        (c₁ / (p : ℝ) + c₂ / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    refine prod_le_prod_real _ _ _ (fun p hp => by linarith [hf_nn p hp]) (fun p hp => ?_)
    linarith [hf_le p hp, Real.add_one_le_exp (c₁ / (p : ℝ) + c₂ / ((p : ℝ) * ((p : ℝ) - 1)))]
  rw [Finset.sum_add_distrib] at hprod_exp
  have hsum1 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (c₁ / (p : ℝ)) ≤
      c₁ * (Real.log (Real.log (z : ℝ)) + 20) := by
    have hmert := (abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le z hz3)).2
    have hrew : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (c₁ / (p : ℝ)) =
        c₁ * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by linarith) hc₁
  have hsum2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (c₂ / ((p : ℝ) * ((p : ℝ) - 1))) ≤ c₂ := by
    have hrew : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (c₂ / ((p : ℝ) * ((p : ℝ) - 1))) =
        c₂ * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (Mertens.sum_inv_mul_pred_le z (by omega)) hc₂).trans_eq (mul_one c₂)
  calc ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + f p)
      ≤ Real.exp (20 * c₁ + c₂ + c₁ * Real.log (Real.log (z : ℝ))) :=
        hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp (20 * c₁ + c₂) * (Real.log (z : ℝ)) ^ c₁ := by
        rw [Real.exp_add, Real.rpow_def_of_pos hlogz_pos, mul_comm c₁]

/-- Fiber reduction for the smooth-bad part of a dyadic block:
    bounding `divWeight d / d` by `1 / 2^k` on each `smoothPart z d = a` fiber yields `≤ ∑ a, 2 / a`. -/
lemma sum_divWeight_smoothBad_le_sum_smooth (m k z : ℕ) :
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let SmoothBad := Bk.filter (fun d => 2 ^ (k / 2) < smoothPart z d)
    let As := (Finset.Icc (1 : ℕ) (2 ^ (k + 1))).filter
      (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ 2 ^ (k / 2) < a)
    ∑ d ∈ SmoothBad, divWeight d / (d : ℝ) ≤ ∑ a ∈ As, (2 : ℝ) / (a : ℝ) := by
  classical
  intro Bk SmoothBad As
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hmaps_a : ∀ d ∈ SmoothBad, smoothPart z d ∈ As := by
    intro d hd
    simp only [SmoothBad, Bk, Finset.mem_filter, Finset.mem_Ioc] at hd
    have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd.1.1.1
    have hsp_le : smoothPart z d ≤ 2 ^ (k + 1) :=
      (Nat.le_of_dvd hd_pos (smoothPart_dvd z d)).trans hd.1.1.2
    simp only [As, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨smoothPart_pos z d, hsp_le⟩, smoothPart_primeFactors_le z d, hd.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_a]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hcard_f : (SmoothBad.filter (fun d => smoothPart z d = a)).card ≤ 2 ^ (k + 1) / a := by
    have hinj : (SmoothBad.filter (fun d => smoothPart z d = a)).card ≤
        (Finset.Icc 1 (2 ^ (k + 1) / a)).card := by
      refine Finset.card_le_card_of_injOn (fun d => d / a) ?_ ?_
      · intro d hd
        have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
        have hd_hi : d ≤ 2 ^ (k + 1) :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).2
        have had : a ∣ d := hd'.2 ▸ smoothPart_dvd z d
        have hd_pos : 0 < d :=
          lt_of_le_of_lt (Nat.zero_le _)
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).1
        have hq_pos : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd hd_pos had) (by omega)
        simpa [Finset.mem_coe, Finset.mem_Icc] using ⟨hq_pos, Nat.div_le_div_right hd_hi⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : a ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2 ▸ smoothPart_dvd z d₁
        have h2 : a ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2 ▸ smoothPart_dvd z d₂
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    simpa using hinj
  calc ∑ d ∈ SmoothBad.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ)
      ≤ ∑ _d ∈ SmoothBad.filter (fun d => smoothPart z d = a), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hlo : 2 ^ k < d :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1).1
        calc divWeight d / (d : ℝ) ≤ 1 / (d : ℝ) :=
              div_le_div_of_nonneg_right (divWeight_le_one d) (Nat.cast_nonneg d)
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

/-- Rankin's trick for reciprocal sums over `z`-smooth integers exceeding `Y`. -/
lemma sum_inv_smooth_gt_le_rankin (z X : ℕ) {Y : ℕ} (hY : 0 < Y) {θ : ℝ}
    (hθ_pos : 0 < θ) (hs_gt1 : ∀ p : ℕ, p.Prime → (1 : ℝ) < (p : ℝ) ^ (1 - θ)) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ Y < a),
        (2 : ℝ) / (a : ℝ) ≤
      2 * (Y : ℝ) ^ (-θ) *
        ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) := by
  classical
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
  let As := (Finset.Icc 1 X).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ Y < a)
  have h1 : ∑ a ∈ As, (2 : ℝ) / (a : ℝ) ≤
      2 * (Y : ℝ) ^ (-θ) *
        ∑ a ∈ (Finset.Icc (1 : ℕ) X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
          (∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ)) := by
    rw [Finset.mul_sum]
    have hsub_As : As ⊆ (Finset.Icc 1 X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z) := by
      intro a ha; simp only [As, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
    calc ∑ a ∈ As, (2 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ As, (2 * (Y : ℝ) ^ (-θ)) *
            ((∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_gt : Y < a := (Finset.mem_filter.mp ha).2.2
          have ha_pos : (0 : ℝ) < a := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
          simp only [Finset.prod_const_one]
          have hrpow_ge : (Y : ℝ) ^ θ ≤ (a : ℝ) ^ θ :=
            Real.rpow_le_rpow hY_pos.le (by exact_mod_cast ha_gt.le) hθ_pos.le
          have hmul1 : (1 : ℝ) ≤ (Y : ℝ) ^ (-θ) * (a : ℝ) ^ θ := by
            rwa [Real.rpow_neg hY_pos.le, ← div_eq_inv_mul,
              one_le_div (Real.rpow_pos_of_pos hY_pos θ)]
          have hsplit : (a : ℝ) ^ (1 - θ) = (a : ℝ) / (a : ℝ) ^ θ := by
            rw [Real.rpow_sub ha_pos, Real.rpow_one]
          rw [hsplit]
          have hrew : 2 * (Y : ℝ) ^ (-θ) * (1 / ((a : ℝ) / (a : ℝ) ^ θ)) =
              (2 / (a : ℝ)) * ((Y : ℝ) ^ (-θ) * (a : ℝ) ^ θ) := by
            field_simp [ha_pos.ne', (Real.rpow_pos_of_pos ha_pos θ).ne']
          rw [hrew]
          nlinarith [show (0 : ℝ) ≤ 2 / (a : ℝ) by positivity]
      _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) X).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
            (2 * (Y : ℝ) ^ (-θ)) * ((∏ _p ∈ a.primeFactors, (1 : ℝ)) / ((a : ℝ) ^ (1 - θ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_As fun _ _ _ => by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_smooth_mul_rpow_le z X (fun _ => 1) (fun _ _ => zero_le_one) hs_gt1) (by positivity))

/-- Euler-product upper bound for Rankin's trick at `θ = 1 / (2 * log z)` when `log z ≥ 4`. -/
lemma prod_rankin_smooth_le {z : ℕ} (hz3 : 3 ≤ z) (hlogz4 : (4 : ℝ) ≤ Real.log (z : ℝ)) :
    let θ : ℝ := 1 / (2 * Real.log (z : ℝ))
    ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) ≤
      Real.exp 52 * (Real.log (z : ℝ)) ^ 2 := by
  intro θ
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hθ_lt : θ < 1 / 4 := by
    simp only [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_gt1 : ∀ p : ℕ, p.Prime → (1 : ℝ) < (p : ℝ) ^ (1 - θ) := fun p hp =>
    Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h := prod_one_add_primesLE_le hz3 (c₁ := 2) (c₂ := 12) (by norm_num) (by norm_num)
    (f := fun p => 1 / ((p : ℝ) ^ (1 - θ) - 1))
    (fun p hp => div_nonneg zero_le_one (by linarith [hs_gt1 p (Finset.mem_filter.mp hp).2]))
    (fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hpz : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hpθ_pos : (0 : ℝ) < (p : ℝ) ^ θ := Real.rpow_pos_of_pos hp_pos θ
      have hpθ_le : (p : ℝ) ^ θ ≤ 7 / 4 := by
        have h1 : θ * Real.log (p : ℝ) ≤ 1 / 2 := by
          have hlp : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
            Real.log_le_log hp_pos (by exact_mod_cast hpz)
          simp only [θ]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        calc (p : ℝ) ^ θ = Real.exp (Real.log (p : ℝ) * θ) := Real.rpow_def_of_pos hp_pos θ
          _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 7 / 4 := hexp_half
      have hden_pos : (0 : ℝ) < (p : ℝ) - (p : ℝ) ^ θ := by linarith
      have heq1 : 1 / ((p : ℝ) ^ (1 - θ) - 1) = (p : ℝ) ^ θ / ((p : ℝ) - (p : ℝ) ^ θ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]; field_simp [hpθ_pos.ne', hden_pos.ne']
      rw [heq1]
      have hstep1 : (p : ℝ) ^ θ / ((p : ℝ) - (p : ℝ) ^ θ) ≤ (7 / 4 : ℝ) / ((p : ℝ) - 7 / 4) := by
        rw [div_le_div_iff₀ hden_pos (by linarith)]; nlinarith
      have hstep2 : (7 / 4 : ℝ) / ((p : ℝ) - 7 / 4) ≤ 2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hcomb : 2 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) - 1)) =
            (2 * (p : ℝ) + 10) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hcomb, div_le_div_iff₀ (by linarith) (by nlinarith)]
        nlinarith [show (0 : ℝ) ≤ ((p : ℝ) - 2) * ((p : ℝ) + 35) by nlinarith]
      exact hstep1.trans hstep2)
  rw [show (20 : ℝ) * 2 + 12 = 52 by norm_num,
    show (Real.log (z : ℝ)) ^ (2 : ℝ) = (Real.log (z : ℝ)) ^ 2 by norm_cast] at h
  exact h

/-- Rankin decay bound: `(2 ^ (k / 2)) ^ (-1 / (2 * log (2 ^ (k / L)))) ≤ m ^ (-9)` when `L ≥ 40 log m`. -/
lemma two_pow_half_rpow_neg_rankin_le {m k L : ℕ} (hm_pos : 0 < m)
    (hL40 : 40 * Real.log (m : ℝ) ≤ (L : ℝ)) (hk_lo : 40 ≤ k) (he1 : 1 ≤ k / L) :
    let z : ℕ := 2 ^ (k / L)
    let θ : ℝ := 1 / (2 * Real.log (z : ℝ))
    ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) ≤ (m : ℝ) ^ (-9 : ℝ) := by
  intro z θ
  have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have h2k2_pos : (0 : ℝ) < (2 ^ (k / 2) : ℕ) := by positivity
  have hlog_num : 9 * Real.log (m : ℝ) ≤ θ * Real.log ((2 ^ (k / 2) : ℕ) : ℝ) := by
    have hlog2k2 : Real.log ((2 ^ (k / 2) : ℕ) : ℝ) = ((k / 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hlogz_eq : Real.log (z : ℝ) = ((k / L : ℕ) : ℝ) * Real.log 2 := by
      simp only [z, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    rw [hlog2k2, show θ = 1 / (2 * Real.log (z : ℝ)) by rfl, hlogz_eq]
    have he_pos : (0 : ℝ) < (k / L : ℕ) := by exact_mod_cast he1
    have hcancel : (1 / (2 * (((k / L : ℕ) : ℝ) * Real.log 2))) * (((k / 2 : ℕ) : ℝ) * Real.log 2) =
        ((k / 2 : ℕ) : ℝ) / (2 * ((k / L : ℕ) : ℝ)) := by
      field_simp [he_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hcancel, le_div_iff₀ (by positivity)]
    have heL : ((k / L : ℕ) : ℝ) * (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k L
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
    _ = (m : ℝ) ^ (-9 : ℝ) := by rw [Real.rpow_def_of_pos hm_pos']; congr 1; ring

/-- If `16 ≤ m` and `m ^ 2 ≤ z`, then `4 ≤ log z`. -/
lemma four_le_log_of_sq_ge {m z : ℕ} (hm16 : 16 ≤ m) (hz_ge_m2 : m ^ 2 ≤ z) :
    (4 : ℝ) ≤ Real.log (z : ℝ) := by
  have hz_ge : Real.exp 4 ≤ (z : ℝ) := by
    have h1 : Real.exp 4 ≤ 16 ^ 2 := by
      have he1' : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have : (Real.exp 1) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he1' (Real.exp_pos 1).le (by norm_num)
      linarith
    have h2 : (16 : ℝ) ^ 2 ≤ (z : ℝ) := by
      have : 16 ^ 2 ≤ z := (Nat.pow_le_pow_left hm16 2).trans hz_ge_m2
      exact_mod_cast this
    linarith
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 4) hz_ge

/-- Smooth-bad part of a dyadic block: integers with `z`-smooth part `> 2^(k/2)` contribute
    at most `exp 52 / (m * √k)`. -/
lemma sum_divWeight_smoothBad_le {m k L : ℕ}
    (hm16 : 16 ≤ m) (hL40 : 40 * Real.log (m : ℝ) ≤ (L : ℝ))
    (hk_lo : 40 ≤ k) (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (hz_ge_m2 : m ^ 2 ≤ 2 ^ (k / L)) :
    let e := k / L
    let z := 2 ^ e
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let SmoothBad := Bk.filter (fun d => 2 ^ (k / 2) < smoothPart z d)
    ∑ d ∈ SmoothBad, divWeight d / (d : ℝ) ≤ Real.exp 52 / ((m : ℝ) * Real.sqrt k) := by
  intro e z Bk SmoothBad
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
    change m ^ 2 ≤ 2 ^ e at hz_ge_m2; rw [h0] at hz_ge_m2; nlinarith
  have hz_ge3 : 3 ≤ z := by change m ^ 2 ≤ z at hz_ge_m2; nlinarith
  have hlogz_ge4 : (4 : ℝ) ≤ Real.log (z : ℝ) := four_le_log_of_sq_ge hm16 hz_ge_m2
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  set θ : ℝ := 1 / (2 * Real.log (z : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 / 4 := by
    simp only [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_gt1 : ∀ p : ℕ, p.Prime → (1 : ℝ) < (p : ℝ) ^ (1 - θ) := fun p hp =>
    Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
  have hlogz_le : Real.log (z : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have hz_le : z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k L)
    have h1 : Real.log (z : ℝ) ≤ (k : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hz_le)
        _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        _ ≤ (k : ℝ) := by nlinarith [Mertens.log2_lt_one]
    linarith
  have hm9_big : 2 * (Real.log (z : ℝ)) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤ (m : ℝ) ^ (9 : ℝ) := by
    rw [show (m : ℝ) ^ (9 : ℝ) = (m : ℝ) ^ 9 by norm_cast]
    have hm16r : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    have hlogz_sq : (Real.log (z : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 4 := by nlinarith
    have h1 : 2 * (Real.log (z : ℝ)) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 * (4 * (m : ℝ) ^ 4) * ((m : ℝ) * (2 * (m : ℝ))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (sqrt_le_two_mul hk_hi) hm_pos.le)
        (by positivity) (by positivity)
    have h2 : 16 * (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 9 := by
      have : (16 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
      have : (m : ℝ) ^ 9 = (m : ℝ) ^ 3 * (m : ℝ) ^ 6 := by ring
      nlinarith [pow_nonneg hm_pos.le 6]
    linarith
  calc ∑ d ∈ SmoothBad, divWeight d / (d : ℝ)
      ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ (k + 1))).filter
            (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ 2 ^ (k / 2) < a), (2 : ℝ) / (a : ℝ) :=
        sum_divWeight_smoothBad_le_sum_smooth m k z
    _ ≤ 2 * ((2 ^ (k / 2) : ℕ) : ℝ) ^ (-θ) *
          ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + 1 / ((p : ℝ) ^ (1 - θ) - 1)) :=
        sum_inv_smooth_gt_le_rankin z (2 ^ (k + 1)) (pow_pos (by norm_num : 0 < 2) (k / 2)) hθ_pos hs_gt1
    _ ≤ 2 * (m : ℝ) ^ (-9 : ℝ) * (Real.exp 52 * (Real.log (z : ℝ)) ^ 2) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left
            (two_pow_half_rpow_neg_rankin_le (by omega) hL40 hk_lo he1) (by norm_num))
          (prod_rankin_smooth_le hz_ge3 hlogz_ge4) ?_ (by positivity)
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
        simpa [this] using mul_le_mul_of_nonneg_left hm9_big (Real.exp_pos 52).le

lemma sum_divWeight_smooth_le (m z M : ℕ) (hz3 : 3 ≤ z) :
    let Am := (Finset.Icc 1 M).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
    ∑ a ∈ Am, divWeight a / (a : ℝ) ≤ Real.exp 13 * Real.sqrt (Real.log (z : ℝ)) := by
  classical
  intro Am
  have hsub_Am : Am ⊆ (Finset.Icc 1 M).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z) := by
    intro a ha; simp only [Am, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  have h1 : ∑ a ∈ Am, divWeight a / (a : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 + ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) ^ (1 : ℝ) - 1)) := by
    calc _ = ∑ a ∈ Am, (∏ p ∈ a.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))) / ((a : ℝ) ^ (1 : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by simp only [divWeight, Real.rpow_one]
      _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, p ≤ z),
            (∏ p ∈ a.primeFactors, ((p : ℝ) / (2 * (p : ℝ) - 1))) / ((a : ℝ) ^ (1 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Am fun a _ _ => by
            simp only [Real.rpow_one]; exact div_nonneg (divWeight_nonneg a) (Nat.cast_nonneg a)
      _ ≤ _ := sum_smooth_mul_rpow_le z M (fun p => (p : ℝ) / (2 * (p : ℝ) - 1))
          (fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            exact div_nonneg (by linarith) (by linarith))
          (fun p hp => by rw [Real.rpow_one]; exact_mod_cast hp.one_lt)
  have hprod : ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
        (1 + ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) ^ (1 : ℝ) - 1)) ≤
      Real.exp 12 * Real.sqrt (Real.log (z : ℝ)) := by
    have h := prod_one_add_primesLE_le hz3 (c₁ := 1 / 2) (c₂ := 2) (by norm_num) (by norm_num)
      (f := fun p => ((p : ℝ) / (2 * (p : ℝ) - 1)) / ((p : ℝ) ^ (1 : ℝ) - 1))
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        rw [Real.rpow_one]; exact div_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        rw [Real.rpow_one]
        have hcomb : (1 / 2 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) =
            ((p : ℝ) + 3) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hcomb, div_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith)
    rw [show (20 : ℝ) * (1 / 2) + 2 = 12 by norm_num,
      show (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (Real.log (z : ℝ)) by
        rw [Real.sqrt_eq_rpow]] at h
    exact h
  exact (h1.trans hprod).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.sqrt_nonneg _))

/-- Injecting a smooth-part fiber of the dyadic main set into `z`-rough integers in an AP. -/
lemma card_dyadic_smoothPart_fiber_le {m k z a r : ℕ} (ha1 : 1 ≤ a)
    (hr : ∀ b : ℕ, a * b ≡ 1 [MOD m] → b ≡ r [MOD m]) :
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let Main := Bk.filter (fun d => smoothPart z d ≤ 2 ^ (k / 2))
    (Main.filter (fun d => smoothPart z d = a)).card ≤
      ((Finset.Icc 1 (2 ^ (k + 1) / a)).filter
        (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b)).card := by
  intro Bk Main
  refine Finset.card_le_card_of_injOn (fun d => roughPart z d) ?_ ?_
  · intro d hd
    have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    have hd_in := Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1
    have hd_lo : 2 ^ k < d := (Finset.mem_Ioc.mp hd_in.1).1
    have hd_hi : d ≤ 2 ^ (k + 1) := (Finset.mem_Ioc.mp hd_in.1).2
    have hd_mod : d ≡ 1 [MOD m] := hd_in.2
    have hd0 : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hd_lo).ne'
    have hab : a * roughPart z d = d := hd'.2 ▸ smoothPart_mul_roughPart z d
    have hb1 : 1 ≤ roughPart z d :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hab; exact hd0 hab.symm
    have hb_hi : roughPart z d ≤ 2 ^ (k + 1) / a :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab.le.trans hd_hi)
    have hb_mod : roughPart z d ≡ r [MOD m] := hr _ (by rw [hab]; exact hd_mod)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb1, hb_hi⟩, hb_mod, roughPart_coprime_sieveProd m z hd0⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    have h1 : a * roughPart z d₁ = d₁ :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2 ▸ smoothPart_mul_roughPart z d₁
    have h2 : a * roughPart z d₂ = d₂ :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2 ▸ smoothPart_mul_roughPart z d₂
    rw [← h1, ← h2, heq]

/-- Per-fiber sieve bound for the dyadic main set at fixed smooth part `a` coprime to `m`. -/
lemma sum_divWeight_main_fiber_le {m k z a : ℕ} (hm1 : 1 ≤ m)
    (hz_ge_2m : 2 * m ≤ z) (hz_ge3 : 3 ≤ z)
    (hlogzm_ge : Real.log (z : ℝ) / 2 ≤ Real.log ((z : ℝ) / (m : ℝ)))
    (ha1 : 1 ≤ a) (ha_cop : a.Coprime m) :
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let Main := Bk.filter (fun d => smoothPart z d ≤ 2 ^ (k / 2))
    ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ) ≤
      (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (divWeight a / (a : ℝ)) +
      (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2 := by
  intro Bk Main
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have : NeZero m := ⟨by omega⟩
  let r := (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hr : ∀ b : ℕ, a * b ≡ 1 [MOD m] → b ≡ r [MOD m] := by
    intro b hmod
    rw [← ZMod.natCast_eq_natCast_iff]
    have hr_cast : (r : ZMod m) = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) :=
      ZMod.natCast_zmod_val _
    rw [hr_cast]
    have hprod1 : (a : ZMod m) * (b : ZMod m) = 1 := by
      rw [← Nat.cast_mul, (ZMod.natCast_eq_natCast_iff (a * b) 1 m).mpr hmod, Nat.cast_one]
    have hua : (a : ZMod m) = (ZMod.unitOfCoprime a ha_cop : ZMod m) :=
      (ZMod.coe_unitOfCoprime a ha_cop).symm
    calc (b : ZMod m)
        = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((a : ZMod m) * (b : ZMod m)) := by
          rw [hua, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (((ZMod.unitOfCoprime a ha_cop)⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hprod1, mul_one]
  have hcard_b_r : ((Main.filter (fun d => smoothPart z d = a)).card : ℝ) ≤
      (((Finset.Icc 1 (2 ^ (k + 1) / a)).filter
        (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b)).card : ℝ) := by
    exact_mod_cast card_dyadic_smoothPart_fiber_le ha1 hr
  have hcard_bt := hcard_b_r.trans (APBounds.card_ap_coprime_le_bt hm1 r (2 ^ (k + 1) / a) hz_ge_2m)
  have hbt_simp : ((2 ^ (k + 1) / a : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) ≤
      (2 * ((2 ^ k : ℕ) : ℝ) / (a : ℝ)) / ((Nat.totient m : ℝ) * (Real.log (z : ℝ) / 2)) := by
    have hdiv_le : ((2 ^ (k + 1) / a : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) / (a : ℝ) := by
      have h1 : ((2 ^ (k + 1) / a : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (2 ^ (k + 1)) a
      have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
      rwa [h2] at h1
    exact div_le_div₀ (by positivity) hdiv_le (by positivity)
      (mul_le_mul_of_nonneg_left hlogzm_ge hphi_pos.le)
  calc ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ)
      ≤ ∑ _d ∈ Main.filter (fun d => smoothPart z d = a), (divWeight a / ((2 ^ k : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd' := Finset.mem_filter.mp hd
        have hd_lo : 2 ^ k < d :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'.1).1).1).1
        have hd0 : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hd_lo).ne'
        have hrp_ne : roughPart z d ≠ 0 := by
          intro h0; have := smoothPart_mul_roughPart z d; rw [h0, mul_zero] at this; exact hd0 this.symm
        have hw_le : divWeight d ≤ divWeight a := by
          rw [← smoothPart_mul_roughPart z d,
            divWeight_mul_of_coprime (smoothPart_pos z d).ne' hrp_ne (smoothPart_coprime_roughPart z hd0),
            hd'.2]
          exact mul_le_of_le_one_right (divWeight_nonneg a) (divWeight_le_one _)
        calc divWeight d / (d : ℝ) ≤ divWeight a / (d : ℝ) :=
              div_le_div_of_nonneg_right hw_le (Nat.cast_nonneg d)
          _ ≤ divWeight a / ((2 ^ k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (divWeight_nonneg a) h2k_pos (by exact_mod_cast hd_lo.le)
    _ = (divWeight a / ((2 ^ k : ℕ) : ℝ)) * ((Main.filter (fun d => smoothPart z d = a)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (divWeight a / ((2 ^ k : ℕ) : ℝ)) *
          ((2 * ((2 ^ k : ℕ) : ℝ) / (a : ℝ)) / ((Nat.totient m : ℝ) * (Real.log (z : ℝ) / 2)) +
            (z : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hcard_bt.trans (add_le_add hbt_simp le_rfl))
          (div_nonneg (divWeight_nonneg a) h2k_pos.le)
    _ = (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (divWeight a / (a : ℝ)) +
        (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2 := by
        rw [mul_add]; congr 1; field_simp [h2k_pos.ne', ha_pos.ne', hphi_pos.ne', hlogz_pos.ne']; ring

/-- Lower bound `k / (240 log m) ≤ log (2 ^ (k / L))` when `1 ≤ k / L` and `L ≤ 80 log m`. -/
lemma log_two_pow_div_ge {m k L : ℕ} (hL_pos : 0 < L) (he1 : 1 ≤ k / L)
    (hlogm_pos : 0 < Real.log (m : ℝ)) (hL_le : (L : ℝ) ≤ 80 * Real.log (m : ℝ)) :
    (k : ℝ) / (240 * Real.log (m : ℝ)) ≤ Real.log ((2 ^ (k / L) : ℕ) : ℝ) := by
  set e := k / L
  have hlogz_eq : Real.log ((2 ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  rw [hlogz_eq, div_le_iff₀ (by positivity)]
  have hk_lt : k < (e + 1) * L := by
    have hdiv : L * e + k % L = k := Nat.div_add_mod k L
    have hmod := Nat.mod_lt k hL_pos
    have hmul : L * e = e * L := Nat.mul_comm L e
    have hstep : (e + 1) * L = e * L + L := by ring
    omega
  have hk_le' : (k : ℝ) ≤ 2 * (e : ℝ) * (L : ℝ) := by
    have hnat : k ≤ 2 * e * L := hk_lt.le.trans (Nat.mul_le_mul_right L (by omega : e + 1 ≤ 2 * e))
    exact_mod_cast hnat
  have hprod_le : 2 * (e : ℝ) * (L : ℝ) ≤ 160 * Real.log (m : ℝ) * (e : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hL_le (show (0 : ℝ) ≤ 2 * (e : ℝ) by positivity)
    linarith
  have h240 : 160 * Real.log (m : ℝ) * (e : ℝ) ≤ (e : ℝ) * Real.log 2 * (240 * Real.log (m : ℝ)) := by
    have h1 : (160 : ℝ) ≤ 240 * Real.log 2 := by linarith [Mertens.log2_gt_two_thirds]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (e : ℝ) * Real.log (m : ℝ) by positivity)
    linarith
  linarith

/-- Main-term sieve assembly: combines `sum_divWeight_smooth_le`, `Mertens.div_totient_le`,
    and `k / (240 log m) ≤ log z` into `exp 42 * (log m)^2 / (m * √k)`. -/
lemma main_term_totient_log_le {m k z M : ℕ} (hm3 : 3 ≤ m)
    (hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ)) (hk_pos : 0 < k) (hz3 : 3 ≤ z)
    (hlogz_ge : (k : ℝ) / (240 * Real.log (m : ℝ)) ≤ Real.log (z : ℝ)) :
    let Am := (Finset.Icc 1 M).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
    (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * ∑ a ∈ Am, divWeight a / (a : ℝ) ≤
      Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
  intro Am
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk_pos' : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hsum_wa := sum_divWeight_smooth_le m z M hz3
  have hm_div_phi := Mertens.div_totient_le hm3
  have hsqrt_lz : Real.sqrt (k : ℝ) / (16 * Real.sqrt (Real.log (m : ℝ))) ≤ Real.sqrt (Real.log (z : ℝ)) := by
    have h1 : (k : ℝ) / (256 * Real.log (m : ℝ)) ≤ Real.log (z : ℝ) := by
      have : (k : ℝ) / (256 * Real.log (m : ℝ)) ≤ (k : ℝ) / (240 * Real.log (m : ℝ)) :=
        div_le_div_of_nonneg_left hk_pos'.le (by linarith) (by linarith)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div hk_pos'.le, Real.sqrt_mul (by norm_num), show Real.sqrt 256 = 16 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  have hinv_sqrt : 1 / Real.sqrt (Real.log (z : ℝ)) ≤ 16 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlogz_pos) (Real.sqrt_pos.mpr hk_pos')]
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
            = 4 * Real.exp 13 * (1 / (Nat.totient m : ℝ)) *
                (Real.sqrt (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by ring
          _ = 4 * Real.exp 13 * (1 / (Nat.totient m : ℝ)) * (1 / Real.sqrt (Real.log (z : ℝ))) := by rw [hdiv]
    _ ≤ 4 * Real.exp 13 * (Real.exp 21 * Real.log (m : ℝ) / (m : ℝ)) *
          (16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ)) := by
        have hinv' : 1 / Real.sqrt (Real.log (z : ℝ)) ≤ 16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ) :=
          hinv_sqrt.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hphi_inv (by positivity)) hinv' (by positivity) (by positivity)
    _ = (64 * Real.exp 34) * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
        have : Real.exp 13 * Real.exp 21 = Real.exp 34 := by rw [← Real.exp_add]; norm_num
        calc 4 * Real.exp 13 * (Real.exp 21 * Real.log (m : ℝ) / (m : ℝ)) *
              (16 * Real.log (m : ℝ) / Real.sqrt (k : ℝ))
            = 64 * (Real.exp 13 * Real.exp 21) * (Real.log (m : ℝ)) ^ 2 /
                ((m : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ = (64 * Real.exp 34) * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by rw [this]
    _ ≤ Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h64 : (64 : ℝ) ≤ Real.exp 8 := by
          have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h8]
          have : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
          linarith
        exact mul_le_mul_of_nonneg_right (mul_exp_le_exp h64 (by norm_num)) (sq_nonneg _)

/-- Sieve error-term bound for the dyadic main set: `∑ a ∈ Am, (divWeight a / 2^k) * z^2 ≤ 1 / (m * √k)`. -/
lemma sum_divWeight_main_err_le {m k e : ℕ} (hm_pos : 0 < m) (he1 : 1 ≤ e) (h40e : 40 * e ≤ k)
    (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hz_ge_m2 : m ^ 2 ≤ 2 ^ e) :
    let z : ℕ := 2 ^ e
    let Am := (Finset.Icc 1 (2 ^ (k / 2))).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
    ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2 ≤
      1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
  intro z Am
  have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hAm_card : Am.card ≤ 2 ^ (k / 2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hz2_le : z ^ 2 * (m * (2 * m)) ≤ 2 ^ (k - k / 2) := by
    calc z ^ 2 * (m * (2 * m)) = 2 * z ^ 2 * m ^ 2 := by ring
      _ ≤ 2 * z ^ 2 * z := Nat.mul_le_mul_left _ hz_ge_m2
      _ = 2 ^ (3 * e + 1) := by
        simp only [z]
        rw [show (2 ^ e) ^ 2 = 2 ^ (2 * e) by rw [← pow_mul, mul_comm],
          mul_assoc, ← pow_add, mul_comm 2, ← pow_succ, show 2 * e + e = 3 * e by ring]
      _ ≤ 2 ^ (k - k / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2
      ≤ ∑ _a ∈ Am, ((z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have : divWeight a * (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (divWeight_le_one a)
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
        have h1 : (z : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (k : ℝ)) ≤
            (z : ℝ) ^ 2 * ((m : ℝ) * (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_two_mul hk_hi) hm_pos'.le)
            (sq_nonneg _)
        have h2 : (z : ℝ) ^ 2 * ((m : ℝ) * (2 * (m : ℝ))) ≤ ((2 ^ (k - k / 2) : ℕ) : ℝ) := by
          exact_mod_cast hz2_le
        linarith

/-- Main part of a dyadic block (`smoothPart z d ≤ 2^(k/2)`): bounded by
    `exp 52 * (log m)^2 / (m * √k)` via Selberg's sieve on rough cofactors. -/
lemma sum_divWeight_main_le {m k L : ℕ}
    (hm16 : 16 ≤ m) (hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ))
    (hL40 : 40 ≤ L) (hL_le : (L : ℝ) ≤ 80 * Real.log (m : ℝ))
    (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    (hz_ge_m2 : m ^ 2 ≤ 2 ^ (k / L)) :
    let e := k / L
    let z := 2 ^ e
    let Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])
    let Main := Bk.filter (fun d => smoothPart z d ≤ 2 ^ (k / 2))
    ∑ d ∈ Main, divWeight d / (d : ℝ) ≤ Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
  classical
  intro e z Bk Main
  have hm_pos : (0 : ℝ) < m := by positivity
  have hL_pos : 0 < L := by omega
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
    change m ^ 2 ≤ 2 ^ e at hz_ge_m2; rw [h0] at hz_ge_m2; nlinarith
  have h40e : 40 * e ≤ k :=
    (Nat.mul_le_mul_right e hL40).trans (by rw [mul_comm]; exact Nat.div_mul_le_self k L)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hz_ge_2m : 2 * m ≤ z := by change m ^ 2 ≤ z at hz_ge_m2; nlinarith
  have hz_ge3 : 3 ≤ z := by nlinarith
  have hlogzm_ge : Real.log (z : ℝ) / 2 ≤ Real.log ((z : ℝ) / (m : ℝ)) := by
    have h1 : (m : ℝ) ≤ Real.sqrt (z : ℝ) := by
      rw [← Real.sqrt_sq hm_pos.le]; exact Real.sqrt_le_sqrt (by exact_mod_cast hz_ge_m2)
    have h2 : Real.log (m : ℝ) ≤ Real.log (z : ℝ) / 2 := by
      calc Real.log (m : ℝ) ≤ Real.log (Real.sqrt (z : ℝ)) := Real.log_le_log hm_pos h1
        _ = Real.log (z : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg z)
    rw [Real.log_div (by positivity) hm_pos.ne']; linarith
  let Am := (Finset.Icc 1 (2 ^ (k / 2))).filter (fun a => (∀ p ∈ a.primeFactors, p ≤ z) ∧ a.Coprime m)
  have hmaps_m : ∀ d ∈ Main, smoothPart z d ∈ Am := by
    intro d hd
    simp only [Main, Bk, Finset.mem_filter, Finset.mem_Ioc] at hd
    have hd_cop : d.Coprime m := by
      have hmod : d % m = 1 % m := hd.1.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]; simp
    simp only [Am, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨smoothPart_pos z d, hd.2⟩, smoothPart_primeFactors_le z d,
      hd_cop.coprime_dvd_left (smoothPart_dvd z d)⟩
  have hlogz_ge : (k : ℝ) / (240 * Real.log (m : ℝ)) ≤ Real.log (z : ℝ) :=
    log_two_pow_div_ge hL_pos he1 (by linarith) hL_le
  have hmain_part := main_term_totient_log_le (M := 2 ^ (k / 2)) (by omega) hlogm_ge1 (by omega) hz_ge3 hlogz_ge
  have herr_part := sum_divWeight_main_err_le (by omega) he1 h40e hk_hi hz_ge_m2
  calc ∑ d ∈ Main, divWeight d / (d : ℝ)
      = ∑ a ∈ Am, ∑ d ∈ Main.filter (fun d => smoothPart z d = a), divWeight d / (d : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps_m _).symm
    _ ≤ ∑ a ∈ Am, ((4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (divWeight a / (a : ℝ)) +
          (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2) :=
        Finset.sum_le_sum fun a ha =>
          sum_divWeight_main_fiber_le (by omega) hz_ge_2m hz_ge3 hlogzm_ge
            (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp ha).2.2
    _ = (4 / ((Nat.totient m : ℝ) * Real.log (z : ℝ))) * (∑ a ∈ Am, divWeight a / (a : ℝ)) +
        ∑ a ∈ Am, (divWeight a / ((2 ^ k : ℕ) : ℝ)) * (z : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Real.exp 42 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) +
        1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := add_le_add hmain_part herr_part
    _ ≤ Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsq : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
        have he52 : Real.exp 42 + 1 ≤ Real.exp 52 := by
          have := mul_exp_le_exp (c := 2) (a := 42) (d := 10) (b := 52)
            (by linarith [Real.add_one_le_exp (10 : ℝ)]) (by norm_num)
          linarith [Real.one_le_exp (show (0 : ℝ) ≤ 42 by norm_num)]
        nlinarith

/-- Elementary harmonic upper bound: `∑ k ∈ Icc 1 K, 1 / k ≤ log K + 1` for `K ≥ 1`. -/
lemma sum_inv_Icc_le_log_add_one {K : ℕ} (hK1 : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  induction K, hK1 using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hj_pos : (0 : ℝ) < j := by positivity
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
    rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at h1
    have : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / ((j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

/-- Eventually `800 * (log m)^2 + 100 ≤ m^(1/3)`. -/
lemma eventually_logsq_le_rpow_one_third :
    ∀ᶠ m : ℕ in atTop, 800 * (Real.log (m : ℝ)) ^ 2 + 100 ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hsq := (Mertens.tendsto_logsq_div_rpow (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul 1600
  simp only [mul_zero] at hsq
  filter_upwards [hsq.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop (200 ^ 3)] with m hm hm200
  have hp : (0 : ℝ) < (m : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _
  have h1 : 800 * (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ (1 / 3 : ℝ) / 2 := by
    have hdiv : 1600 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (1 / 3 : ℝ) < 1 := by
      convert hm using 1; ring
    linarith [(div_lt_one hp).mp hdiv]
  have h2 : (100 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) / 2 := by
    have hm_ge : (200 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
      calc (200 : ℝ) = ((200 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
        _ ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm200) (by norm_num)
    linarith
  linarith

/-- Harmonic upper bound for small divisors `d ≤ ⌊exp(m^(1/3))⌋` with `d ≡ 1 [MOD m]`. -/
lemma sum_divWeight_small_ap_le {α : ℝ} (hα1 : 1 ≤ α) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le_y : m ≤ Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))) :
    let y := Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))
    ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      2 * (m : ℝ) ^ (α / 2 - 1) := by
  classical
  intro y
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hym1 : 1 ≤ y / m := Nat.div_pos hm_le_y hm1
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
  have hlog_ym : Real.log ((y / m : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
    calc Real.log ((y / m : ℕ) : ℝ) ≤ Real.log (y : ℝ) :=
          Real.log_le_log (by exact_mod_cast hym1) (by exact_mod_cast Nat.div_le_self y m)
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
          exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hk1 hm1)
            (by exact_mod_cast Nat.le_succ (k * m))
      _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 (y / m), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      _ ≤ (1 / (m : ℝ)) * ((m : ℝ) ^ (1 / 3 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ((sum_inv_Icc_le_log_add_one hym1).trans (by linarith)) (by positivity)
      _ = ((m : ℝ) ^ (1 / 3 : ℝ) + 1) / (m : ℝ) := by ring
  have hpow_cmp : ((m : ℝ) ^ (1 / 3 : ℝ) + 1) / (m : ℝ) ≤ 2 * (m : ℝ) ^ (α / 2 - 1) := by
    have h13 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (α / 2) :=
      Real.one_le_rpow (by exact_mod_cast hm1) (by linarith)
    have hrew : (m : ℝ) ^ (α / 2 - 1) = (m : ℝ) ^ (α / 2) / (m : ℝ) := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one]
    rw [hrew, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  exact (hle1.trans hsum_bd).trans hpow_cmp

/-- Single dyadic block bound: for `600 (log m)^2 + 40 ≤ k ≤ 2 m^2` and `m ≥ 16`,
    `∑ d ∈ (Ioc (2^k) (2^(k+1))).filter (· ≡ 1 [MOD m]), divWeight d / d ≤ exp 54 * (log m)^2 / (m * √k)`. -/
lemma sum_divWeight_dyadic_block_le {m k : ℕ}
    (hm16 : 16 ≤ m) (hlogm_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ))
    (hk_ge : 600 * (Real.log (m : ℝ)) ^ 2 + 40 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ 2 * (m : ℝ) ^ 2) :
    ∑ d ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by linarith
  have hk_lo_nat : 40 ≤ k := by
    have : (40 : ℝ) ≤ (k : ℝ) := by nlinarith [sq_nonneg (Real.log (m : ℝ))]
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set L : ℕ := 40 * (Nat.log 2 m + 1)
  have hL_pos : 0 < L := by positivity
  have hL40_nat : 40 ≤ L := by simp only [L]; omega
  have hlog2m := natLog2_mul_log2_bounds hm1
  have hL_cast : (L : ℝ) = 40 * ((Nat.log 2 m : ℝ) + 1) := by simp only [L]; push_cast; ring
  have hL_le : (L : ℝ) ≤ 80 * Real.log (m : ℝ) := by
    nlinarith [hlog2m.1, Mertens.log2_gt_two_thirds]
  have hL40_real : 40 * Real.log (m : ℝ) ≤ (L : ℝ) := by
    nlinarith [hlog2m.2, Mertens.log2_lt_one]
  set e := k / L
  set z := 2 ^ e
  have he_ge : 2 * (Nat.log 2 m + 1) ≤ e := by
    have h1 : ((2 * (Nat.log 2 m + 1) * L : ℕ) : ℝ) ≤ (k : ℝ) := by
      have h2 : ((2 * (Nat.log 2 m + 1) : ℕ) : ℝ) ≤ 5 * Real.log (m : ℝ) := by
        push_cast; nlinarith [hlog2m.1, Mertens.log2_gt_two_thirds]
      rw [Nat.cast_mul]
      have hprod : ((2 * (Nat.log 2 m + 1) : ℕ) : ℝ) * (L : ℝ) ≤
          (5 * Real.log (m : ℝ)) * (80 * Real.log (m : ℝ)) :=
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
    sum_divWeight_smoothBad_le hm16 hL40_real hk_lo_nat hk_hi hz_ge_m2
  have hmain_bd : ∑ d ∈ Main, divWeight d / (d : ℝ) ≤
      Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) :=
    sum_divWeight_main_le hm16 hlogm_ge1 hL40_nat hL_le hk_hi hz_ge_m2
  have hcomb : Real.exp 52 / ((m : ℝ) * Real.sqrt k) +
      Real.exp 52 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) ≤
      Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsq : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have he54 : 2 * Real.exp 52 ≤ Real.exp 54 :=
      mul_exp_le_exp (d := 2) (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by norm_num)
    nlinarith [Real.exp_pos 52]
  linarith

/-- Dyadic covering of `(Ioc y x).filter P` by dyadic blocks `(2^k, 2^(k+1)]` for
    `k ∈ [Nat.log 2 y, Nat.log 2 x]`. -/
lemma filter_Ioc_subset_dyadic_biUnion {y x : ℕ} (hy_pos : 0 < y)
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.Ioc y x).filter P ⊆
      (Finset.Icc (Nat.log 2 y) (Nat.log 2 x)).biUnion fun k =>
        (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter P := by
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc] at hd ⊢
  rcases hd with ⟨⟨hdy, hdx⟩, hP⟩
  let k := Nat.log 2 (d - 1)
  have hlo : 2 ^ k ≤ d - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : d - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d - 1)
  have hk_lo : Nat.log 2 y ≤ k := Nat.log_mono_right (by omega : y ≤ d - 1)
  have hk_hi : k ≤ Nat.log 2 x := Nat.log_mono_right (by omega : d - 1 ≤ x)
  exact ⟨k, ⟨hk_lo, hk_hi⟩, ⟨by omega, by omega⟩, hP⟩

/-- Dyadic-covering bound for large divisors `d ∈ (y, x]` with `d ≡ 1 [MOD m]`. -/
lemma sum_divWeight_large_ap_le {α : ℝ} (hα2 : α < 2) {m y x : ℕ}
    (hm16 : 16 ≤ m) (hlogm_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ)) (hy_pos : 0 < y)
    (hk1_ge : 600 * (Real.log (m : ℝ)) ^ 2 + 40 ≤ (Nat.log 2 y : ℝ))
    (hk2_le : (Nat.log 2 x : ℝ) ≤ 2 * (m : ℝ) ^ α) :
    ∑ d ∈ (Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  set k₁ := Nat.log 2 y
  set k₂ := Nat.log 2 x
  have hcover_dyad := filter_Ioc_subset_dyadic_biUnion (x := x) hy_pos (fun d => d ≡ 1 [MOD m])
  have hblock : ∀ k ∈ Finset.Icc k₁ k₂,
      ∑ d ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
        Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) := by
    intro k hk
    have hk_ge_r : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_le_r : (k : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have h2 : (m : ℝ) ^ α ≤ (m : ℝ) ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ)) hα2.le
      rwa [show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 by norm_cast] at this
    exact sum_divWeight_dyadic_block_le hm16 hlogm_ge2 (by linarith) (by linarith)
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
      ≤ ∑ d ∈ (Finset.Icc k₁ k₂).biUnion
            (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m])),
          divWeight d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_dyad fun d _ _ =>
          div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂,
          ∑ d ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun d => d ≡ 1 [MOD m]),
            divWeight d / (d : ℝ) :=
        Mertens.sum_biUnion_le _ _ _ fun d => div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂, Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) * Real.sqrt k) :=
        Finset.sum_le_sum hblock
    _ = (Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) *
          ∑ k ∈ Finset.Icc k₁ k₂, (1 : ℝ) / Real.sqrt k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (Real.exp 54 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) * (3 * (m : ℝ) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ = (3 * Real.exp 54) * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
        rw [Real.rpow_sub hm_pos, Real.rpow_one]; ring
    _ ≤ Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_exp_le_exp (d := 2) (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by norm_num))
          (sq_nonneg _)) (by positivity)

/-- Lower bound `m ≤ ⌊exp(m^(1/3))⌋` once `log m ≥ 2` and `800 (log m)^2 + 100 ≤ m^(1/3)`. -/
lemma le_floor_exp_rpow_one_third {m : ℕ} (hm1 : 1 ≤ m)
    (hlogm_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ))
    (h400 : 800 * (Real.log (m : ℝ)) ^ 2 + 100 ≤ (m : ℝ) ^ (1 / 3 : ℝ)) :
    m ≤ Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hle : ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := by
    have h1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      have h2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
      have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (m : ℝ) := by
        rw [← Real.log_mul (by norm_num) hm_pos.ne']
        exact Real.log_le_log (by positivity) h2m
      nlinarith [Mertens.log2_lt_one]
    calc ((m + 1 : ℕ) : ℝ) = Real.exp (Real.log ((m + 1 : ℕ) : ℝ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr h1
  have hlt : (m : ℝ) < (Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ))) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))
    push_cast at hle; linarith
  exact (Nat.cast_lt.mp hlt).le

/-- **Main Weighted Divisor Sum Bound** for `1 ≤ α < 1 / log 2`:
    For all sufficiently large `m` (with `x = ⌊exp(m^α)⌋`),
    `∑ d ∈ (Icc 2 x).filter (· ≡ 1 [MOD m]), divWeight d / d ≤ exp 60 * (log m)^2 * m^(α/2 - 1)`. -/
theorem sum_divWeight_div_le {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∀ᶠ m : ℕ in atTop,
      let x := Nat.floor (Real.exp ((m : ℝ) ^ α))
      ∑ d ∈ (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
        Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
  classical
  filter_upwards [eventually_ge_atTop 16, eventually_logsq_le_rpow_one_third] with m hm16 h400
  intro x
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_ge2 : (2 : ℝ) ≤ Real.log (m : ℝ) := by
    have he2 : Real.exp 2 ≤ (m : ℝ) := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2 : (16 : ℝ) ≤ m := by exact_mod_cast hm16
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 2) he2
  set y : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ (1 / 3 : ℝ)))
  have hy_le_x : y ≤ x := Nat.floor_mono (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)))
  have hm_le_y : m ≤ y := le_floor_exp_rpow_one_third hm1 hlogm_ge2 h400
  have hpart : (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m]) =
      ((Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m])) ∪
      ((Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m])) := by
    rw [← Finset.filter_union]; congr 1
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]))
      ((Finset.Ioc y x).filter (fun d => d ≡ 1 [MOD m])) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hsmall : ∑ d ∈ (Finset.Icc 2 y).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      2 * (m : ℝ) ^ (α / 2 - 1) := sum_divWeight_small_ap_le hα1 hm1 hm_le_y
  have hk1_ge : 600 * (Real.log (m : ℝ)) ^ 2 + 40 ≤ (Nat.log 2 y : ℝ) := by
    have hlog_y : (m : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ Real.log (y : ℝ) :=
      (Mertens.log_floor_exp_bounds (by nlinarith : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ))).1
    have hlog2k1 : Real.log (y : ℝ) ≤ ((Nat.log 2 y : ℝ) + 1) * Real.log 2 :=
      (natLog2_mul_log2_bounds (by omega : 0 < y)).2
    nlinarith [Mertens.log2_lt_one]
  have hk2_le : (Nat.log 2 x : ℝ) ≤ 2 * (m : ℝ) ^ α := by
    have hlog2k2 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ (m : ℝ) ^ α :=
      (natLog2_mul_log2_bounds (by omega : 0 < x)).1.trans
        (Mertens.log_floor_exp_bounds
          (Real.one_le_rpow (by exact_mod_cast hm1) (by linarith))).2
    nlinarith [Mertens.log2_gt_two_thirds]
  have hlarge := sum_divWeight_large_ap_le hα2 hm16 hlogm_ge2 (by omega) hk1_ge hk2_le
  have h1 : 2 * (m : ℝ) ^ (α / 2 - 1) + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) ≤
      Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by
    have hsq : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have he60 : 2 + Real.exp 56 ≤ Real.exp 60 := by
      have := mul_exp_le_exp (c := 2) (a := 56) (d := 4) (b := 60)
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) (by norm_num)
      linarith [Real.add_one_le_exp (56 : ℝ)]
    have hpow_nn : 0 ≤ (m : ℝ) ^ (α / 2 - 1) := Real.rpow_nonneg hm_pos.le _
    have hcoef : 2 + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 ≤ Real.exp 60 * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith
    calc 2 * (m : ℝ) ^ (α / 2 - 1) + Real.exp 56 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1)
        = (2 + Real.exp 56 * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (α / 2 - 1) := by ring
      _ ≤ (Real.exp 60 * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (α / 2 - 1) :=
          mul_le_mul_of_nonneg_right hcoef hpow_nn
      _ = Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1) := by ring
  exact (add_le_add hsmall hlarge).trans h1

/-- If every `p ∈ P` divides `M`, then `ω_P(n + M) = ω_P(n)`. -/
lemma omegaIn_add_eq {P : Finset ℕ} {M : ℕ} (hM : ∀ p ∈ P, p ∣ M) (n : ℕ) :
    ProbCRT.omegaIn P (n + M) = ProbCRT.omegaIn P n := by
  unfold ProbCRT.omegaIn
  congr 1
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun hp => Nat.dvd_add_left (hM p hp)

/-- Conditioned Rankin-tilt bound for a single divisor `d`:
    for a prime set `P` containing `d.primeFactors` (`d > 0`) and `M = d * ∏_{p ∈ P \ pf(d)} p`,
    the density of `{n | d ∣ n ∧ ω_P(n) ≤ K}` over `[0, M)` is at most
    `2 ^ K * (∏ p ∈ P, (1 - 1 / (2 * p))) * (divWeight d / d)`. -/
lemma card_filter_dvd_omegaIn_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {d K : ℕ} (hd_pos : 0 < d) (hdP : d.primeFactors ⊆ P) :
    let M := d * ProbCRT.primeProd (P \ d.primeFactors)
    (((Finset.range M).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) / (M : ℝ) ≤
      (2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * (divWeight d / (d : ℝ)) := by
  intro M
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast Nat.mul_pos hd_pos (ProbCRT.primeProd_pos fun p hp => hP p (Finset.sdiff_subset hp))
  have hsum_le : (((Finset.range M).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) ≤
      (2 : ℝ) ^ K * ∑ n ∈ Finset.range M,
        (if d ∣ n then ∏ p ∈ P, (if p ∣ n then (1 / 2 : ℝ) else 1) else 0) := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hn : d ∣ n ∧ ProbCRT.omegaIn P n ≤ K
    · simp only [hn.1, hn.2, and_self, ↓reduceIte]
      have hprod_eq : ∏ p ∈ P, (if p ∣ n then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ (ProbCRT.omegaIn P n) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
      rw [hprod_eq, one_div_pow, mul_one_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hn.2
    · simp only [hn, ↓reduceIte]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
      · exact le_rfl
  rw [ProbCRT.sum_prod_dvd_of_dvd_eq hP hd_pos hdP (fun _ => (1 / 2 : ℝ))] at hsum_le
  have hdiv_step : (((Finset.range M).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) / (M : ℝ) ≤
      (2 : ℝ) ^ K * (((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
        ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) := by
    rw [div_le_iff₀ hM_pos]
    linarith [show (2 : ℝ) ^ K * ((M : ℝ) * ((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
        ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) =
      (2 : ℝ) ^ K * (((∏ _p ∈ d.primeFactors, (1 / 2 : ℝ)) / (d : ℝ)) *
        ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ))) * (M : ℝ) by ring]
  refine hdiv_step.trans_eq ?_
  have hP_split : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) =
      (∏ p ∈ d.primeFactors, (1 - 1 / (2 * (p : ℝ)))) *
      ∏ p ∈ P \ d.primeFactors, (1 - 1 / (2 * (p : ℝ))) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hdP]
  have hcongr_sdiff : ∏ p ∈ P \ d.primeFactors, (1 + ((1 / 2 : ℝ) - 1) / (p : ℝ)) =
      ∏ p ∈ P \ d.primeFactors, (1 - 1 / (2 * (p : ℝ))) :=
    Finset.prod_congr rfl fun _ _ => by ring
  have hfactor_d : ∏ _p ∈ d.primeFactors, (1 / 2 : ℝ) =
      (∏ p ∈ d.primeFactors, (1 - 1 / (2 * (p : ℝ)))) * divWeight d := by
    unfold divWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show 2 * (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hcongr_sdiff, hP_split, hfactor_d]
  ring

/-- Trivial regime `α < 1`: `δ(m, α) → 0` directly from `erdos_697.variants.delta_lt`. -/
lemma tendsto_delta_of_lt_one {α : ℝ} (hα1 : α < 1) :
    Tendsto (δ · α) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun m : ℕ => ((m : ℝ) ^ α + 1) / (m : ℝ)) atTop (𝓝 0) from ?_)
    (Eventually.of_forall fun m => delta_nonneg m α)
    (by filter_upwards [eventually_ge_atTop 1] with m hm; exact (erdos_697.variants.delta_lt m α hm).le)
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (by simpa using h1.add h2 :
    Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ (1 - α) + 1 / (m : ℝ)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [add_div, Real.rpow_sub hm_pos, Real.rpow_one, one_div_div]

/-- Vanishing of the Chebyshev tail bound `(α * log m + 22) / ((δ₀ / 2) * log m)^2 → 0`. -/
lemma tendsto_cheb_tail_zero (α : ℝ) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) :
    Tendsto (fun m : ℕ => (α * Real.log (m : ℝ) + 22) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2)
      atTop (𝓝 0) := by
  have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => (α / (δ₀ / 2) ^ 2) / Real.log (m : ℝ) +
      (22 / (δ₀ / 2) ^ 2) / (Real.log (m : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop htend_logm).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_logm))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm3
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  field_simp [hlogm_pos.ne', show δ₀ / 2 ≠ 0 by linarith]

/-- Mertens' 2nd bounds on `∑_{p ≤ ⌊exp(m^α)⌋} 1/p`:
    `α * log m - 21 ≤ μ ≤ α * log m + 20` whenever `m^α ≥ 4` and `⌊exp(m^α)⌋ ≥ 3`. -/
lemma sum_primesLE_floor_exp_bounds {α : ℝ} {m : ℕ} (hm_pos : 0 < m)
    (h4ma : (4 : ℝ) ≤ (m : ℝ) ^ α) (hx3 : 3 ≤ Nat.floor (Real.exp ((m : ℝ) ^ α))) :
    α * Real.log (m : ℝ) - 21 ≤
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (Real.exp ((m : ℝ) ^ α)))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ (Finset.Icc 1 (Nat.floor (Real.exp ((m : ℝ) ^ α)))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      α * Real.log (m : ℝ) + 20 := by
  set x := Nat.floor (Real.exp ((m : ℝ) ^ α))
  set μ := ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hmert := abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le x hx3)
  have hlogx := Mertens.log_floor_exp_bounds (by linarith : (1 : ℝ) ≤ (m : ℝ) ^ α)
  have hlogx_hi : Real.log (x : ℝ) ≤ (m : ℝ) ^ α := hlogx.2
  have hlogx_lo : (m : ℝ) ^ α / 2 ≤ Real.log (x : ℝ) := by linarith [hlogx.1]
  have hllx_hi : Real.log (Real.log (x : ℝ)) ≤ α * Real.log (m : ℝ) := by
    calc Real.log (Real.log (x : ℝ)) ≤ Real.log ((m : ℝ) ^ α) :=
          Real.log_le_log (by linarith) hlogx_hi
      _ = α * Real.log (m : ℝ) := Real.log_rpow hm_pos' α
  have hllx_lo : α * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlogx_lo
    rw [Real.log_div (Real.rpow_pos_of_pos hm_pos' α).ne' (by norm_num), Real.log_rpow hm_pos'] at h1
    linarith [Mertens.log2_lt_one]
  constructor <;> linarith

/-- Periodic-union bound splitting `δ(m, α)` into `{n | K < ω_P(n)}` and `{n | d ∣ n ∧ ω_P(n) ≤ K}`
    over all `d ∈ [2, ⌊exp(m^α)⌋]` with `d ≡ 1 [MOD m]`. -/
lemma delta_le_omegaIn_union (m K : ℕ) (α : ℝ) :
    let x := Nat.floor (Real.exp ((m : ℝ) ^ α))
    let P := (Finset.Icc 1 x).filter Nat.Prime
    let Q := ProbCRT.primeProd P
    let D := (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m])
    let Mf : ℕ → ℕ := fun d => d * ProbCRT.primeProd (P \ d.primeFactors)
    δ m α ≤
      (((Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n)).card : ℝ) / (Q : ℝ) +
      ∑ d ∈ D, (((Finset.range (Mf d)).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) /
        (Mf d : ℝ) := by
  intro x P Q D Mf
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let S₀ : Set ℕ := {n : ℕ | K < ProbCRT.omegaIn P n}
  let Sf : ℕ → Set ℕ := fun d => {n : ℕ | d ∣ n ∧ ProbCRT.omegaIn P n ≤ K}
  have hδ_le := delta_le_periodic_union (m := m) (Q₀ := Q) (α := α) (ProbCRT.primeProd_pos hP) S₀
    (fun n => by
      have hQ_dvd : ∀ p ∈ P, p ∣ ProbCRT.primeProd P := fun p hp => Finset.dvd_prod_of_mem id hp
      simp only [S₀, Set.mem_ofPred_eq, Q, omegaIn_add_eq hQ_dvd])
    D Mf
    (fun d hd => Nat.mul_pos (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
      (ProbCRT.primeProd_pos fun p hp => hP p (Finset.sdiff_subset hp)))
    Sf
    (fun d _ n => by
      have hd_dvd : d ∣ Mf d := dvd_mul_right d _
      have hM_dvd : ∀ p ∈ P, p ∣ Mf d := fun p hp => by
        by_cases hpd : p ∈ d.primeFactors
        · exact (Nat.dvd_of_mem_primeFactors hpd).trans hd_dvd
        · exact (Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hp, hpd⟩)).trans (dvd_mul_left _ d)
      simp only [Sf, Set.mem_ofPred_eq, Nat.dvd_add_left hd_dvd, omegaIn_add_eq hM_dvd])
    (fun n ⟨d, hmod, ⟨h1d, hdx⟩, hdn⟩ => by
      by_cases hK : K < ProbCRT.omegaIn P n
      · exact Or.inl hK
      · right
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmod⟩, hdn, by omega⟩
        · have : 1 < d := by exact_mod_cast h1d
          omega
        · exact Nat.le_floor hdx.le)
  have hS₀_eq : (Finset.range Q).filter (· ∈ S₀) =
      (Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n) := by
    ext n; simp only [Finset.mem_filter, S₀, Set.mem_ofPred_eq]
  have hSf_eq : ∀ d ∈ D, (Finset.range (Mf d)).filter (· ∈ Sf d) =
      (Finset.range (Mf d)).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K) := by
    intro d _; ext n; simp only [Finset.mem_filter, Sf, Set.mem_ofPred_eq]
  have hsum_eq : ∑ d ∈ D, (((Finset.range (Mf d)).filter (· ∈ Sf d)).card : ℝ) / (Mf d : ℝ) =
      ∑ d ∈ D, (((Finset.range (Mf d)).filter
        (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) / (Mf d : ℝ) :=
    Finset.sum_congr rfl fun d hd => by rw [hSf_eq d hd]
  rwa [hS₀_eq, hsum_eq] at hδ_le

/-- Chebyshev upper bound on the density of `{n | K < ω_P(n)}` over one period `Q = ∏_{p ∈ P} p`. -/
lemma chebyshev_omegaIn_gt_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {α δ₀ : ℝ} {m : ℕ} (hδ₀_pos : 0 < δ₀) (hlogm_pos : 0 < Real.log (m : ℝ))
    (h44 : 44 ≤ δ₀ * Real.log (m : ℝ))
    (hμ_hi : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ α * Real.log (m : ℝ) + 20) :
    let Q := ProbCRT.primeProd P
    let K := Nat.floor ((α + δ₀) * Real.log (m : ℝ))
    (((Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n)).card : ℝ) / (Q : ℝ) ≤
      (α * Real.log (m : ℝ) + 22) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 := by
  intro Q K
  set μ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hsub : (Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n) ⊆
      (Finset.range Q).filter (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P n : ℝ) - μ|) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hK_ge : (α + δ₀) * Real.log (m : ℝ) - 1 ≤ (K : ℝ) := by
      linarith [Nat.lt_floor_add_one ((α + δ₀) * Real.log (m : ℝ))]
    have hlt : (K : ℝ) < (ProbCRT.omegaIn P n : ℝ) := by exact_mod_cast hn.2
    have : (δ₀ / 2) * Real.log (m : ℝ) ≤ (ProbCRT.omegaIn P n : ℝ) - μ := by linarith
    exact this.trans (le_abs_self _)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast ProbCRT.primeProd_pos hP
  have hcard_le_r : (((Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n)).card : ℝ) ≤
      (((Finset.range Q).filter
        (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P n : ℝ) - μ|)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h1 : (((Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n)).card : ℝ) ≤
      (Q : ℝ) * μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 :=
    hcard_le_r.trans
      (ProbCRT.card_omegaIn_dev_le hP (show 0 < (δ₀ / 2) * Real.log (m : ℝ) by positivity))
  calc (((Finset.range Q).filter (fun n => K < ProbCRT.omegaIn P n)).card : ℝ) / (Q : ℝ)
      ≤ ((Q : ℝ) * μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) / (Q : ℝ) :=
        div_le_div_of_nonneg_right h1 hQ_pos.le
    _ = μ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 := by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hQ_pos.ne']
    _ ≤ (α * Real.log (m : ℝ) + 22) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Elementary product bound: `∏ p ∈ P, (1 - 1 / (2 * p)) ≤ exp (-(∑ p ∈ P, 1 / p) / 2)` for prime sets `P`. -/
lemma prod_one_sub_inv_two_mul_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp (-((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) / 2)) := by
  rw [show -((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) / 2) = ∑ p ∈ P, -(1 / (2 * (p : ℝ))) by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring]
  rw [Real.exp_sum]
  refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p _ => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))]

/-- Power-of-two cutoff bound `2 ^ ⌊(α + δ₀) * log m⌋ ≤ m ^ (1 - 3η / 4)` for `δ₀ = η / (4 log 2)`. -/
lemma two_pow_floor_cutoff_le {α : ℝ} {m : ℕ} (hm_pos : 0 < m)
    (hα1 : 1 ≤ α) (hα : α < 1 / Real.log (2 : ℝ)) (hlogm_pos : 0 < Real.log (m : ℝ)) :
    let η := 1 - α * Real.log 2
    let δ₀ := η / (4 * Real.log 2)
    (2 : ℝ) ^ Nat.floor ((α + δ₀) * Real.log (m : ℝ)) ≤ (m : ℝ) ^ (1 - 3 * η / 4) := by
  intro η δ₀
  have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hη_pos : 0 < η := by
    have := (lt_div_iff₀ hlog2_pos).mp hα; simp only [η]; linarith
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hK_le : (Nat.floor ((α + δ₀) * Real.log (m : ℝ)) : ℝ) ≤ (α + δ₀) * Real.log (m : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) hlogm_pos.le)
  have hcoef : (α + δ₀) * Real.log 2 = 1 - 3 * η / 4 := by
    simp only [δ₀, η]; field_simp [hlog2_pos.ne']; ring
  calc (2 : ℝ) ^ Nat.floor ((α + δ₀) * Real.log (m : ℝ))
      = Real.exp ((Nat.floor ((α + δ₀) * Real.log (m : ℝ)) : ℝ) * Real.log 2) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp ((1 - 3 * η / 4) * Real.log (m : ℝ)) := by
        apply Real.exp_le_exp.mpr; rw [← hcoef]; nlinarith
    _ = (m : ℝ) ^ (1 - 3 * η / 4) := by rw [Real.rpow_def_of_pos hm_pos', mul_comm]

/-- Rankin-tilt assembly: combines `card_filter_dvd_omegaIn_le`, `prod_one_sub_inv_two_mul_le`,
    and the weighted divisor sum bound `hdivW` into `exp 71 * (log m)^2 / m^(3η/4)`. -/
lemma rankin_divisor_sum_le {α : ℝ} {m x : ℕ} (hm_pos : 0 < m)
    (hα1 : 1 ≤ α) (hα : α < 1 / Real.log (2 : ℝ))
    (hlogm_pos : 0 < Real.log (m : ℝ))
    (hμ_lo : α * Real.log (m : ℝ) - 21 ≤
      ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hdivW : ∑ d ∈ (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m]), divWeight d / (d : ℝ) ≤
      Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1)) :
    let η := 1 - α * Real.log 2
    let δ₀ := η / (4 * Real.log 2)
    let P := (Finset.Icc 1 x).filter Nat.Prime
    let K := Nat.floor ((α + δ₀) * Real.log (m : ℝ))
    let D := (Finset.Icc 2 x).filter (fun d => d ≡ 1 [MOD m])
    let Mf : ℕ → ℕ := fun d => d * ProbCRT.primeProd (P \ d.primeFactors)
    ∑ d ∈ D, (((Finset.range (Mf d)).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) /
        (Mf d : ℝ) ≤
      Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
  intro η δ₀ P K D Mf
  have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hdP : ∀ d ∈ D, d.primeFactors ⊆ P := fun d hd p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpr.one_le, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hd_mem.2⟩, hpr⟩
  have h2K_le := two_pow_floor_cutoff_le hm_pos hα1 hα hlogm_pos
  have hprod_le : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp 11 * (m : ℝ) ^ (-(α / 2)) := by
    calc ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))
        ≤ Real.exp (-((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) / 2)) := prod_one_sub_inv_two_mul_le hP
      _ ≤ Real.exp (11 - (α / 2) * Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 11 * (m : ℝ) ^ (-(α / 2)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hm_pos']
          congr 2; ring
  have hprod_nn : 0 ≤ ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hW_nn : 0 ≤ ∑ d ∈ D, divWeight d / (d : ℝ) :=
    Finset.sum_nonneg fun d _ => div_nonneg (divWeight_nonneg d) (Nat.cast_nonneg d)
  calc ∑ d ∈ D, (((Finset.range (Mf d)).filter (fun n => d ∣ n ∧ ProbCRT.omegaIn P n ≤ K)).card : ℝ) /
          (Mf d : ℝ)
      ≤ ∑ d ∈ D, ((2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * (divWeight d / (d : ℝ))) :=
        Finset.sum_le_sum fun d hd =>
          card_filter_dvd_omegaIn_le hP
            (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega) (hdP d hd)
    _ = (2 : ℝ) ^ K * (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) * ∑ d ∈ D, divWeight d / (d : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) ^ (1 - 3 * η / 4) * (Real.exp 11 * (m : ℝ) ^ (-(α / 2)))) *
        (Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1)) :=
        mul_le_mul (mul_le_mul h2K_le hprod_le hprod_nn (by positivity)) hdivW hW_nn (by positivity)
    _ = Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
        have he71 : Real.exp 11 * Real.exp 60 = Real.exp 71 := by rw [← Real.exp_add]; norm_num
        have hpow_comb : (m : ℝ) ^ (1 - 3 * η / 4) * (m : ℝ) ^ (-(α / 2)) * (m : ℝ) ^ (α / 2 - 1) =
            ((m : ℝ) ^ (3 * η / 4))⁻¹ := by
          rw [← Real.rpow_add hm_pos', ← Real.rpow_add hm_pos', ← Real.rpow_neg hm_pos'.le]
          congr 1; ring
        calc ((m : ℝ) ^ (1 - 3 * η / 4) * (Real.exp 11 * (m : ℝ) ^ (-(α / 2)))) *
              (Real.exp 60 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (α / 2 - 1))
            = (Real.exp 11 * Real.exp 60) * (Real.log (m : ℝ)) ^ 2 *
              ((m : ℝ) ^ (1 - 3 * η / 4) * (m : ℝ) ^ (-(α / 2)) * (m : ℝ) ^ (α / 2 - 1)) := by ring
          _ = Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4) := by
              rw [he71, hpow_comb, ← div_eq_mul_inv]

/-- **Erdős Problem 697 (`parts.i`)**: for every `α < 1 / log 2`, `δ(m, α) → 0` as `m → ∞`. -/
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / Real.log (2 : ℝ)) :
    Tendsto (δ · α) atTop (𝓝 0) := by
  by_cases hα1 : α < 1
  · exact tendsto_delta_of_lt_one hα1
  · push Not at hα1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hα2 : α < 2 := by
      have : 1 / Real.log 2 < 3 / 2 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith [Mertens.log2_gt_two_thirds]
      linarith
    set η : ℝ := 1 - α * Real.log 2
    have hη_pos : 0 < η := by
      have := (lt_div_iff₀ hlog2_pos).mp hα; simp only [η]; linarith
    set δ₀ : ℝ := η / (4 * Real.log 2)
    have hδ₀_pos : 0 < δ₀ := by positivity
    have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend_main : Tendsto (fun m : ℕ => Real.exp 71 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (3 * η / 4))
        atTop (𝓝 0) := by
      have h1 := (Mertens.tendsto_logsq_div_rpow (show 0 < 3 * η / 4 by linarith)).const_mul (Real.exp 71)
      simp only [mul_zero] at h1
      exact h1.congr fun _ => by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_cheb_tail_zero α hδ₀_pos).add htend_main)
      (Eventually.of_forall fun m => delta_nonneg m α) ?_
    filter_upwards [eventually_ge_atTop 3, sum_divWeight_div_le hα1 hα2,
      ((tendsto_rpow_atTop (by linarith : 0 < α)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 : ℝ)),
      (htend_logm.const_mul_atTop hδ₀_pos).eventually (eventually_ge_atTop (44 : ℝ))] with
        m hm3 hdivW h4ma h44
    change (4 : ℝ) ≤ (m : ℝ) ^ α at h4ma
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
    set K := Nat.floor ((α + δ₀) * Real.log (m : ℝ))
    have hμ_bounds := sum_primesLE_floor_exp_bounds (by omega : 0 < m) h4ma hx3
    have hδ_le := delta_le_omegaIn_union m K α
    have hterm1 := chebyshev_omegaIn_gt_le hP hδ₀_pos hlogm_pos h44 hμ_bounds.2
    have hterm2 := rankin_divisor_sum_le (by omega) hα1 hα hlogm_pos hμ_bounds.1 hdivW
    exact hδ_le.trans (add_le_add hterm1 hterm2)

end Erdos697.PartsI
