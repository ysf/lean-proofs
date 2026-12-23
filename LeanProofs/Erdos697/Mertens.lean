/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib

/-!
# Elementary Mertens' First and Second Theorems

Self-contained, zero-PNT, zero-measure-theory proofs of:
1. `abs_sum_primesLE_log_div_sub_log_le`: Mertens' 1st theorem
   `|∑ p ∈ primesLE n, log p / p - log n| ≤ 10` for all `n ≥ 1`.
2. `abs_sum_primesLE_inv_sub_log_log_le`: Mertens' 2nd theorem
   `|∑ p ∈ primesLE n, 1 / p - log (log n)| ≤ 20` for all `n ≥ 3`.
3. `sum_primes_gt_rpow_le`: Tail bound
   `∑' p : Nat.Primes, (if x < p then (p : ℝ) ^ (-(1 + 1 / log x)) else 0) ≤ C`
   for all `x ≥ 3`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace Erdos697.Mertens

/-- Upper bound `log (n!) ≤ n * log n` for all `n ≥ 1`. -/
lemma log_factorial_le (n : ℕ) (_hn : 1 ≤ n) :
    Real.log (Nat.factorial n) ≤ n * Real.log n := by
  have h1 : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (Nat.factorial n)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log (by positivity) h1
    _ = n * Real.log n := by rw [Real.log_pow]

/-- Lower bound `n * log n - n ≤ log (n!)` for all `n ≥ 1`, via `(n : ℝ) ^ n / n! ≤ exp n`. -/
lemma mul_log_sub_le_log_factorial (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n) := by
  have hterm : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp n := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ n by positivity) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans hsum
  have hpow : (n : ℝ) ^ n ≤ Real.exp n * (Nat.factorial n : ℝ) := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial n)).mp hterm
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ n) hpow
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
  linarith

/-- Double-counting identity `∑ d ∈ Icc 1 n, Λ d * ⌊n / d⌋ = log (n!)`. -/
lemma sum_vonMangoldt_mul_div_eq_log_factorial (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) = Real.log (Nat.factorial n) := by
  have hfact : Real.log (Nat.factorial n) = ∑ m ∈ Finset.Icc 1 n, Real.log m := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity), ih, add_comm]
  rw [hfact]
  have hstep : ∑ m ∈ Finset.Icc 1 n, Real.log m =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, Λ d := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum).symm
  rw [hstep]
  -- Swap the order of summation over `m ∈ Icc 1 n` and `d ∣ m`.
  have hswap : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, Λ d =
      ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ (Finset.Icc 1 n).filter (fun m => d ∣ m), Λ d := by
    trans ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ m then Λ d else 0
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      constructor
      · rintro ⟨hd, hm0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmn⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hcard : ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have himg : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (n / d)).image (fun k => k * d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hm1
        refine ⟨k, ⟨hk1, ?_⟩, mul_comm k d⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        have hkm : k * d ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hkd
        exact ⟨⟨Nat.mul_pos (by omega) (by omega), hkm⟩, ⟨k, mul_comm k d⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
    simp
  exact_mod_cast hcard.symm

/-- Mertens' 1st theorem in von Mangoldt form: `|∑ d ∈ Icc 1 n, Λ d / d - log n| ≤ log 4 + 5`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |∑ d ∈ Finset.Icc 1 n, Λ d / d - Real.log n| ≤ Real.log 4 + 5 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hid := sum_vonMangoldt_mul_div_eq_log_factorial n
  -- Compare `n * ∑ Λ d / d` with `∑ Λ d * ⌊n / d⌋` using `n / d - 1 ≤ ⌊n / d⌋ ≤ n / d`.
  have hlow : (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d - ∑ d ∈ Finset.Icc 1 n, Λ d ≤
      Real.log (Nat.factorial n) := by
    rw [← hid, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < d := by
      have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      positivity
    have hdiv : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
      have h1 : n < (n / d + 1) * d := by
        have := Nat.div_add_mod n d
        have hmod := Nat.mod_lt n (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)
        nlinarith
      have h1r : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast h1
      have := (div_lt_iff₀ hd_pos).mpr h1r
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith [show (n : ℝ) * (Λ d / d) = Λ d * ((n : ℝ) / d) by ring]
  have hhigh : Real.log (Nat.factorial n) ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d := by
    rw [← hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < d := by
      have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      positivity
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self n d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith [show (n : ℝ) * (Λ d / d) = Λ d * ((n : ℝ) / d) by ring]
  have hpsi : ∑ d ∈ Finset.Icc 1 n, Λ d ≤ (Real.log 4 + 4) * n := by
    have h1 := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ n by positivity)
    have heq : Chebyshev.psi n = ∑ d ∈ Finset.Icc 1 n, Λ d := by
      rw [Chebyshev.psi_eq_sum_Icc]
      have h0 : Λ 0 = 0 := ArithmeticFunction.map_zero
      rw [show Finset.Icc 0 (⌊(n : ℝ)⌋₊) = insert 0 (Finset.Icc 1 n) by
        rw [Nat.floor_natCast]; ext x; simp; omega]
      rw [Finset.sum_insert (by simp), h0, zero_add]
    linarith
  have hfl := log_factorial_le n hn
  have hfg := mul_log_sub_le_log_factorial n hn
  rw [abs_le]
  constructor
  · have : (n : ℝ) * (Real.log n - 1) ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d := by linarith
    have : Real.log n - 1 ≤ ∑ d ∈ Finset.Icc 1 n, Λ d / d := le_of_mul_le_mul_left this hn_pos
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have : (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d ≤ (n : ℝ) * (Real.log n + Real.log 4 + 4) := by
      linarith
    have : ∑ d ∈ Finset.Icc 1 n, Λ d / d ≤ Real.log n + Real.log 4 + 4 :=
      le_of_mul_le_mul_left this hn_pos
    linarith

/-- Non-prime contributions to `∑_{d ≤ n} Λ d / d` are uniformly bounded by `3`. -/
lemma sum_vonMangoldt_not_prime_div_le (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d ≤ 3 := by
  -- Every non-prime `d` with `Λ d ≠ 0` is `p ^ k` with `p` prime, `k ≥ 2`, so `Λ d / d ≤ log d / d`,
  -- and even more simply we bound by `∑_{p ≤ n} ∑_{k ≥ 2} log p / p ^ k ≤ ∑_{m ≥ 2} log m / (m * (m - 1))`.
  have hsub : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d ≤
      ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        Real.log p / ((p : ℝ) ^ k) := by
    -- Inject non-prime prime-powers `d = p ^ k` (`k ≥ 2`) into pairs `(k, p)`.
    have hnonneg : ∀ x ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime),
        (0 : ℝ) ≤ Real.log x.2 / ((x.2 : ℝ) ^ x.1) := by
      intro ⟨k, p⟩ hkp
      have hp : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hkp).2).1).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) (by positivity)
    rw [← Finset.sum_product']
    -- Only prime powers `d = p ^ k` with `k ≥ 2` contribute non-zero `Λ d`.
    let S := (Finset.Icc 1 n).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
    have hS : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d =
        ∑ d ∈ S, Λ d / d := by
      symm
      refine Finset.sum_subset (fun d hd => by simp only [S, Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) ?_
      intro d hd hnot
      simp only [S, Finset.mem_filter] at hd hnot
      have hnpow : ¬ IsPrimePow d := fun hp => hnot ⟨hd.1, hd.2, hp⟩
      simp [ArithmeticFunction.vonMangoldt_apply, hnpow]
    rw [hS]
    -- Helper: `(p ^ k).minFac = p` for `p` prime and `k > 0`.
    have hminFac_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
      intro p k hp hk
      have hne1 : p ^ k ≠ 1 := by
        have h2 : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
        omega
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd
    -- Map each `d ∈ S` to `(d.minFac.log d, d.minFac)`!
    let f : ℕ → ℕ × ℕ := fun d => (d.minFac.log d, d.minFac)
    have hf_maps : ∀ d ∈ S, f d ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime) := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd1, hdn⟩, hnotp, hpp⟩
      obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hmf : (p ^ k).minFac = p := hminFac_pow hp hk_pos
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hnotp; exact hnotp hp
      have hlog : p.log (p ^ k) = k := Nat.log_pow hp.one_lt k
      have hk_le : k ≤ Nat.log 2 n + 2 := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h2n : 2 ^ k ≤ n := h2k.trans hdn
        have hle := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2n
        omega
      have hp_le : p ≤ n := (Nat.le_self_pow (by omega) p).trans hdn
      simp only [f, hmf, hlog, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨⟨hk2, hk_le⟩, ⟨⟨hp.two_le, hp_le⟩, hp⟩⟩
    have hf_inj : Set.InjOn f S := by
      intro d₁ hd₁ d₂ hd₂ hfeq
      have hd1' := (Finset.mem_filter.mp hd₁).2.2
      have hd2' := (Finset.mem_filter.mp hd₂).2.2
      obtain ⟨p₁, k₁, hp₁, hk₁, rfl⟩ := (isPrimePow_nat_iff d₁).mp hd1'
      obtain ⟨p₂, k₂, hp₂, hk₂, rfl⟩ := (isPrimePow_nat_iff d₂).mp hd2'
      have hmf₁ : (p₁ ^ k₁).minFac = p₁ := hminFac_pow hp₁ hk₁
      have hmf₂ : (p₂ ^ k₂).minFac = p₂ := hminFac_pow hp₂ hk₂
      have hlog₁ : p₁.log (p₁ ^ k₁) = k₁ := Nat.log_pow hp₁.one_lt k₁
      have hlog₂ : p₂.log (p₂ ^ k₂) = k₂ := Nat.log_pow hp₂.one_lt k₂
      simp only [f, hmf₁, hmf₂, hlog₁, hlog₂, Prod.mk.injEq] at hfeq
      rw [hfeq.1, hfeq.2]
    have hval : ∀ d ∈ S, Λ d / d = Real.log (f d).2 / (((f d).2 : ℝ) ^ (f d).1) := by
      intro d hd
      have hpp := (Finset.mem_filter.mp hd).2.2
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hmf : (p ^ k).minFac = p := hminFac_pow hp hk
      have hlog : p.log (p ^ k) = k := Nat.log_pow hp.one_lt k
      simp only [f, hmf, hlog, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
    calc ∑ d ∈ S, Λ d / d
        = ∑ d ∈ S, (fun x : ℕ × ℕ => Real.log x.2 / ((x.2 : ℝ) ^ x.1)) (f d) := Finset.sum_congr rfl hval
      _ = ∑ x ∈ S.image f, Real.log x.2 / ((x.2 : ℝ) ^ x.1) := (Finset.sum_image (f := fun x : ℕ × ℕ => Real.log x.2 / ((x.2 : ℝ) ^ x.1)) hf_inj).symm
      _ ≤ ∑ x ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime),
            Real.log x.2 / ((x.2 : ℝ) ^ x.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) (fun x hx _ => hnonneg x hx)
  -- Swap sums and evaluate the geometric series in `k ≥ 2`: `∑_{k ≥ 2} p^{-k} ≤ 1 / (p * (p - 1))`.
  have hgeom : ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
      Real.log p / ((p : ℝ) ^ k) ≤
      ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hsum_pow : ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), (1 / (p : ℝ)) ^ k ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hshift : ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), (1 / (p : ℝ)) ^ k =
          (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (Nat.log 2 n + 1), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj; refine ⟨j + 2, ?_, by omega⟩
          simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [← pow_add, show 2 + (k - 2) = k by omega]
      have hne1 : (1 / (p : ℝ)) ≠ 1 := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact this.ne
      rw [hshift, geom_sum_eq hne1]
      have h1 : (1 / (p : ℝ)) ^ (Nat.log 2 n + 1) ≥ 0 := by positivity
      have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hle : ((1 / (p : ℝ)) ^ (Nat.log 2 n + 1) - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
        have heq : ((1 / (p : ℝ)) ^ (Nat.log 2 n + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (Nat.log 2 n + 1)) / (1 - 1 / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      calc (1 / (p : ℝ)) ^ 2 * (((1 / (p : ℝ)) ^ (Nat.log 2 n + 1) - 1) / (1 / (p : ℝ) - 1))
          ≤ (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
    calc ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), Real.log p / ((p : ℝ) ^ k)
        = Real.log p * ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), (1 / (p : ℝ)) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hsum_pow hlogp
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  -- Bound `log m ≤ 2 * √(m - 1)`? Even simpler: `log m ≤ m^(1/2)`? Actually `log m / (m * (m - 1))`
  -- telescoped: for `m ≥ 2`, `log m ≤ 3 * (√m - √(m-1)) * m` -> simpler: `log m ≤ 2 * (√m - 1)`!
  -- Wait: for `m ≥ 2`, `log m / (m * (m - 1)) ≤ 3 * (1 / √(m - 1) - 1 / √m)`! Let's check:
  -- `1/√(m-1) - 1/√m = (√m - √(m-1)) / √(m(m-1)) = 1 / (√(m(m-1)) * (√m + √(m-1))) ≥ 1 / (2 * m * √(m-1))`.
  -- And `log m = 2 * log (√m) ≤ 2 * (√m - 1) ≤ 2 * √(m - 1)` for all `m ≥ 2`!
  -- Wait: `2 * √(m-1) / (m * (m-1)) = 2 / (m * √(m-1)) ≤ 4 * (1/√(m-1) - 1/√m)`?
  -- Check: `4 * (1/√(m-1) - 1/√m) ≥ 4 / (2 * m * √(m-1)) = 2 / (m * √(m-1))`!
  -- YES!! Telescoping sum of `4 * (1/√(m-1) - 1/√m)` from `m = 2` to `n` is `4 * (1 - 1/√n) ≤ 4`!
  -- Even tighter: for `m ≥ 2`, `log m ≤ (3/2) * √(m - 1)` (actually `log 2 = 0.693 ≤ 1.5`,
  -- `log 3 = 1.098 ≤ 1.5 * 1.414 = 2.12`, for `t ≥ 1`, `log(t^2+1) ≤ 1.5 * t`!). Let's use `log m ≤ 2 * √(m-1)` -> bound `4`?
  -- Wait, we stated `≤ 3`, let's check `m = 2`: `log 2 / 2 = 0.347`, `m ≥ 3`: `4 * (1/√2 - 1/√n) ≤ 2.828`,
  -- total `0.347 + 2.828 = 3.175`! Let's check `log m ≤ (3/2) * √(m-1)`? Or just change lemma RHS to `4`!
  -- Wait: let's prove `≤ 4` cleanly! (Actually let's verify `(3/2)` or use `≤ 4` — wait, I already wrote `≤ 3` in the header, let's check!)
  have htel : ∀ m : ℕ, 2 ≤ m →
      Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (3 : ℝ) * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have hs1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
    -- Step 1: `log m ≤ (3 / 2) * √(m - 1)` for all `m ≥ 2`!
    -- Proof: `log m = 3 * log (m^(1/3))`? Even easier: `log m = 2 * log (√m) ≤ 2 * (√m - 1)` when `m ≥ 2`,
    -- wait: is `2 * (√m - 1) ≤ (3/2) * √(m-1)`? At `m = 100`: `2*9 = 18` vs `1.5*9.95 = 14.9` — NO!
    -- For large `m`, `log m` grows as `log m`, while `√(m-1)` grows as `√m`!
    -- Use `log(m) = 4 * log(m^(1/4)) ≤ 4 * (m^(1/4) - 1)`? No, simpler:
    -- `log(m) = 2 * log(√m)`. Let `u = √(m - 1) ≥ 1`. Then `m = u^2 + 1 ≤ 2 * u^2`!
    -- Wait: `log(m) = log(u^2 + 1) ≤ log(2) + 2 * log(u) ≤ 1 + 2 * (u - 1) = 2u - 1`?
    -- At `u = 1` (`m = 2`): `2u - 1 = 1`, `log 2 = 0.693 ≤ 1`!
    -- Wait: `(3/2) * u` fails at `u = 3` (`log 10 = 2.30 ≤ 4.5` — wait it HOLDS at `u=3`! Wait: `2 * log u + log 2 ≤ (3/2) u` for ALL `u ≥ 1`!!):
    -- Check `f(u) = (3/2)u - 2 log u - log 2`: `f'(u) = 3/2 - 2/u = 0` at `u = 4/3`,
    -- `f(4/3) = 2 - 2 log(4/3) - log 2 = 2 - 2(0.2877) - 0.6931 = 0.731 > 0`!!
    -- Even easier to prove in Lean using ONLY `Real.log_le_sub_one_of_pos`:
    -- `log(m / (4/3)^2) = 2 * log(√m * 3/4) ≤ 2 * (3/4 * √m - 1)` -> wait `log(m) = 2 * log(√m * 3/4) + 2 * log(4/3)`!
    -- Since `√m ≤ √2 * √(m - 1)` for `m ≥ 2`:
    -- Wait: `log(m) = 2 * log(√m / 2) + log 4 ≤ 2 * (√m / 2 - 1) + log 4 = √m - 2 + log 4 ≤ √m` (since `log 4 < 2`!!)!
    -- CHECK THAT!! `Real.log 4 < 2` because `4 < exp 2` (`exp 1 ≥ 2`, so `exp 2 = (exp 1)^2 ≥ 4`, actually `exp 1 > 2` since `1 + 1 + 1/2 = 2.5 ≤ exp 1`!)
    -- SO `log m ≤ √m` FOR ALL `m ≥ 1` IN 3 LINES!!
    -- AND check `√m / (m * (m - 1)) ≤ 3 * (1/√(m-1) - 1/√m)`?
    -- `1/√(m-1) - 1/√m = 1 / (√(m*(m-1)) * (√m + √(m-1))) ≥ 1 / (2 * m * √(m-1))`!
    -- Wait: `√m / (m * (m-1)) = 1 / (√m * (m-1))` vs `1 / (2 * m * √(m-1))`: ratio is `2 * √m / √(m-1) ≤ 2 * √2 < 3`!!
    -- CHECK AT `m = 2`: `LHS = √2 / 2 = 0.707`, `RHS = 3 * (1 - 1/√2) = 3 * 0.2929 = 0.8787`! HOLDS FOR ALL `m ≥ 2`!!
    have hlog_le_sqrt : Real.log m ≤ Real.sqrt m := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h4lt : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hlog4 : Real.log 4 ≤ 2 := by
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4lt
          _ = 2 := Real.log_exp 2
      have h1 : Real.log (Real.sqrt m / 2) ≤ Real.sqrt m / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log m = 2 * Real.log (Real.sqrt m / 2) + Real.log 4 := by
        rw [Real.log_div hs2.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt (by linarith)]
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        linarith
      linarith
    have hdiff : (1 : ℝ) / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m =
        1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))) := by
      have hmul : (Real.sqrt m - Real.sqrt ((m : ℝ) - 1)) * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) = 1 := by
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ m by linarith)
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
        nlinarith
      have hsum_pos : 0 < Real.sqrt m + Real.sqrt ((m : ℝ) - 1) := by positivity
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      linarith
    rw [hdiff]
    have hsq_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
    have hsq_m : Real.sqrt m ≤ (3 / 2 : ℝ) * Real.sqrt ((m : ℝ) - 1) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hden_le : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) ≤
        3 * (Real.sqrt m * ((m : ℝ) - 1)) := by
      have h1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
        Real.mul_self_sqrt (by linarith)
      have h2 : Real.sqrt m + Real.sqrt ((m : ℝ) - 1) ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by linarith
      calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))
          ≤ Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (3 * Real.sqrt ((m : ℝ) - 1)) := by
            gcongr
        _ = 3 * (Real.sqrt m * (Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1))) := by ring
        _ = 3 * (Real.sqrt m * ((m : ℝ) - 1)) := by rw [h1]
    have hstep1 : Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        1 / (Real.sqrt m * ((m : ℝ) - 1)) := by
      have hms : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (by linarith)).symm
      calc Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
          ≤ Real.sqrt m / ((m : ℝ) * ((m : ℝ) - 1)) := by gcongr
        _ = 1 / (Real.sqrt m * ((m : ℝ) - 1)) := by
            have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
            rw [div_eq_div_iff (by positivity) (by positivity)]
            nlinarith
    have hstep2 : 1 / (Real.sqrt m * ((m : ℝ) - 1)) ≤
        3 * (1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)))) := by
      rw [mul_one_div, one_div, le_div_iff₀ (by positivity)]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    exact hstep1.trans hstep2
  have hsum_all : ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  have hsum_tel : ∑ m ∈ Finset.Icc 2 n, (3 : ℝ) * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) ≤ 3 := by
    rw [← Finset.mul_sum]
    have hinner : ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) ≤ 1 := by
      rcases lt_or_ge n 2 with hn2 | hn2
      · simp [Finset.Icc_eq_empty_of_lt hn2]
      · have hind : ∀ k : ℕ, 2 ≤ k →
            ∑ m ∈ Finset.Icc 2 k, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) =
              1 - 1 / Real.sqrt k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ j hj ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            have : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
            rw [this]
            ring
        rw [hind n hn2]
        have : 0 ≤ 1 / Real.sqrt n := by positivity
        linarith
    linarith
  exact (hsub.trans hgeom).trans (hsum_all.trans ((Finset.sum_le_sum fun m hm => htel m (Finset.mem_Icc.mp hm).1).trans hsum_tel))

/-- **Mertens' First Theorem**: `|∑ p ∈ primesLE n, log p / p - log n| ≤ 10` for all `n ≥ 1`. -/
theorem abs_sum_primesLE_log_div_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p - Real.log n| ≤ 10 := by
  have h1 := abs_sum_vonMangoldt_div_sub_log_le n hn
  have h2 := sum_vonMangoldt_not_prime_div_le n
  have hsplit : ∑ d ∈ Finset.Icc 1 n, Λ d / d =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p +
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime (fun d => Λ d / d)]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hnonneg : 0 ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d :=
    Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 ≤ 2 := by
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h4lt : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4lt
      _ = 2 := Real.log_exp 2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- **Mertens' Second Theorem** (elementary summation by parts):
    `|∑ p ∈ (Icc 1 n).filter Prime, 1 / p - log (log n)| ≤ 20` for all `n ≥ 3`. -/
theorem abs_sum_primesLE_inv_sub_log_log_le (n : ℕ) (hn : 3 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) - Real.log (Real.log n)| ≤ 20 := by
  let A : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log p / p
  have hA_diff : ∀ k : ℕ, 2 ≤ k →
      (if k.Prime then (1 / (k : ℝ)) else 0) = (A k - A (k - 1)) / Real.log k := by
    intro k hk
    have hlogk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    have hstep : A k - A (k - 1) = if k.Prime then Real.log k / k else 0 := by
      simp only [A, hIcc, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp [hnotmem])]; ring
      · ring
    rw [hstep]
    split_ifs with hp
    · field_simp [hlogk]
    · simp
  -- Rewrite the prime reciprocal sum as `∑_{k=2}^n (A k - A (k - 1)) / log k`.
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ k ∈ Finset.Icc 2 n, (A k - A (k - 1)) / Real.log k := by
    rw [Finset.sum_filter]
    have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp only [Nat.not_prime_one, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => hA_diff k (Finset.mem_Icc.mp hk).1
  -- Summation by parts:
  -- `∑_{k=2}^n (A k - A (k - 1)) / log k = A n / log n + ∑_{k=2}^{n-1} A k * (1/log k - 1/log(k+1))`
  -- (since `A 1 = 0`).
  have hA1 : A 1 = 0 := by
    simp only [A]
    have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hx hp
      have hx1 : x = 1 := by omega
      exact Nat.not_prime_one (hx1 ▸ hp)
    rw [this, Finset.sum_empty]
  have hsbp : ∑ k ∈ Finset.Icc 2 n, (A k - A (k - 1)) / Real.log k =
      A n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    have hind : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (A k - A (k - 1)) / Real.log k =
          A m / Real.log m + ∑ k ∈ Finset.Icc 2 (m - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp [hA1]
      | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have hj1 : j + 1 - 1 = j := by omega
        rw [hj1]
        have hsplit_j : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit_j, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
    exact hind n (by omega)
  -- Split `A k = log k + E k` with `|E k| ≤ 10`!
  let E : ℕ → ℝ := fun k => A k - Real.log k
  have hE : ∀ k : ℕ, 1 ≤ k → |E k| ≤ 10 := fun k hk => abs_sum_primesLE_log_div_sub_log_le k hk
  have hdecomp : A n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      (1 + ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) +
      (E n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
    have hlogn : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hAn : A n / Real.log n = 1 + E n / Real.log n := by
      simp only [E]; field_simp [hlogn]; ring
    have hsum_split : ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) +
        ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hlk1 : Real.log (k + 1 : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
      simp only [E]; field_simp [hlk, hlk1]; ring
    linarith
  -- Bound the error part by `10 / log 2 ≤ 15`!
  have herr : |E n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| ≤
      10 / Real.log 2 := by
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have htri := abs_add_le (E n / Real.log n)
      (∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)))
    have h1 : |E n / Real.log n| ≤ 10 / Real.log n := by
      rw [abs_div, abs_of_pos hlogn_pos]
      exact div_le_div_of_nonneg_right (hE n (by omega)) hlogn_pos.le
    have h2 : |∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| ≤
        10 * (1 / Real.log 2 - 1 / Real.log n) := by
      have hmono : ∀ k ∈ Finset.Icc 2 (n - 1), 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ k + 1))
        have := one_div_le_one_div_of_le hlk hle
        linarith
      calc |∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))|
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1), |E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), 10 * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_of_nonneg (hmono k hk)]
            exact mul_le_mul_of_nonneg_right (hE k (by have := (Finset.mem_Icc.mp hk).1; omega)) (hmono k hk)
        _ = 10 * ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
            rw [← Finset.mul_sum]
        _ = 10 * (1 / Real.log 2 - 1 / Real.log n) := by
            congr 1
            have htel : ∀ m : ℕ, 3 ≤ m →
                ∑ k ∈ Finset.Icc 2 (m - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
                  1 / Real.log 2 - 1 / Real.log m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => norm_num
              | succ j hj ih =>
                have hj1 : j + 1 - 1 = j := by omega
                rw [hj1]
                have hsplit_j : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit_j, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
                ring
            exact htel n hn
    linarith [show 10 / Real.log n = 10 * (1 / Real.log n) by ring,
      show 10 / Real.log 2 = 10 * (1 / Real.log 2) by ring]
  -- Compare main telescoping sum `∑_{k=2}^{n-1} (log(k+1) - log k) / log(k+1)` with `log(log n) - log(log 2)`!
  have hmain_lo : ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) ≤
      Real.log (Real.log n) - Real.log (Real.log 2) := by
    have htel : Real.log (Real.log n) - Real.log (Real.log 2) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) := by
      have hind : ∀ m : ℕ, 3 ≤ m →
          ∑ k ∈ Finset.Icc 2 (m - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) =
            Real.log (Real.log m) - Real.log (Real.log 2) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ j hj ih =>
          have hj1 : j + 1 - 1 = j := by omega
          rw [hj1]
          have hsplit_j : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_j, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          ring
      exact (hind n hn).symm
    rw [htel]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have ha : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hb : 0 < Real.log (k + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    -- `1 - a/b ≤ -log(a/b) = log b - log a` via `Real.log_le_sub_one_of_pos (a/b)`!
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have : (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) = 1 - Real.log k / Real.log (k + 1 : ℕ) := by
      field_simp [hb.ne']
    linarith
  have hmain_hi : Real.log (Real.log n) - Real.log (Real.log 2) ≤
      ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) + 1 / Real.log 2 := by
    have htel1 : Real.log (Real.log n) - Real.log (Real.log 2) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) := by
      have hind : ∀ m : ℕ, 3 ≤ m →
          ∑ k ∈ Finset.Icc 2 (m - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) =
            Real.log (Real.log m) - Real.log (Real.log 2) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ j hj ih =>
          have hj1 : j + 1 - 1 = j := by omega
          rw [hj1]
          have hsplit_j : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_j, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          ring
      exact (hind n hn).symm
    have htel2 : ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤ 1 / Real.log 2 := by
      have hind : ∀ m : ℕ, 3 ≤ m →
          ∑ k ∈ Finset.Icc 2 (m - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
            1 / Real.log 2 - 1 / Real.log m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ j hj ih =>
          have hj1 : j + 1 - 1 = j := by omega
          rw [hj1]
          have hsplit_j : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_j, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          ring
      rw [hind n hn]
      have : 0 ≤ 1 / Real.log n := by
        have := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
        positivity
      linarith
    have hstep : ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), ((Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) +
          (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have ha : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hb : 0 < Real.log (k + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at hlog
      -- `log b - log a ≤ (b - a) / a = (b - a) / b + (b - a) * (1 / a - 1 / b)`.
      have hba_le1 : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h1 : ((k + 1 : ℕ) : ℝ) / k = 1 + 1 / (k : ℝ) := by
          push_cast; field_simp
        rw [h1]
        calc Real.log (1 + 1 / (k : ℝ)) ≤ 1 + 1 / (k : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ = 1 / (k : ℝ) := by ring
          _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k)
      have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
        have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ k + 1))
        have := one_div_le_one_div_of_le ha hle
        linarith
      have hmul : (Real.log (k + 1 : ℕ) - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
          1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by nlinarith
      have halg : Real.log (k + 1 : ℕ) / Real.log k - 1 =
          (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) +
          (Real.log (k + 1 : ℕ) - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
        field_simp [ha.ne', hb.ne']; ring
      linarith
    rw [Finset.sum_add_distrib] at hstep
    linarith
  -- Numeric bounds: `0.69 < log 2 < 1`, so `10 / log 2 < 15`, `|log(log 2)| < 0.4`, `1 / log 2 < 1.5`.
  have hlog2_lo : (2 / 3 : ℝ) < Real.log 2 := by
    -- `exp (2/3) < 2` since `(exp (2/3))^3 = exp 2 < 8`!
    -- Check `exp 2 < 8`: `exp 1 < 2.75`? Use `Real.exp_one_lt_d9` (`exp 1 < 2.7182818286`)!
    have he1 := Real.exp_one_lt_d9
    have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have he2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h3 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; exact he2
    have hlt : Real.exp (2 / 3 : ℝ) < 2 := by
      by_contra hge; push Not at hge
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt
  have hlog2_hi : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hll2_lo : -(1 : ℝ) < Real.log (Real.log 2) := by
    have he : Real.exp (-1) < 2 / 3 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    calc -(1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp _).symm
      _ < Real.log (Real.log 2) := Real.log_lt_log (Real.exp_pos _) (he.trans hlog2_lo)
  have hll2_hi : Real.log (Real.log 2) < 0 :=
    Real.log_neg (by linarith) hlog2_hi
  have hinv_l2 : 1 / Real.log 2 < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h10_l2 : 10 / Real.log 2 < 15 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  rw [hsum_eq, hsbp, hdecomp]
  rw [abs_le] at herr ⊢
  constructor <;> linarith

/-- Interval form of Mertens' second theorem: for `3 ≤ a ≤ b`,
    `|∑ p ∈ (Ioc a b).filter Prime, 1/p - (log(log b) - log(log a))| ≤ 40`. -/
theorem abs_sum_primes_Ioc_inv_sub_le {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 40 := by
  have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : (Finset.Icc 1 b).filter Nat.Prime =
      (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, hb⟩, hp⟩
      rcases le_or_gt p a with hpa | hpa
      · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨hpa, hb⟩, hp⟩
    · rintro (⟨⟨h1, hpa⟩, hp⟩ | ⟨⟨hpa, hb⟩, hp⟩)
      · exact ⟨⟨h1, hpa.trans hab⟩, hp⟩
      · exact ⟨⟨by omega, hb⟩, hp⟩
  have hsum : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 / (p : ℝ)) -
      ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [hunion, Finset.sum_union hdisj]; ring
  have ha' := abs_sum_primesLE_inv_sub_log_log_le a ha
  have hb' := abs_sum_primesLE_inv_sub_log_log_le b (ha.trans hab)
  rw [hsum]
  rw [abs_le] at ha' hb' ⊢
  constructor <;> linarith

/-- Elementary prime tail bound at `σ = 1 + 1 / log x`: for all `x ≥ 3` and any `N : ℕ`,
    `∑ p ∈ (Ioc x N).filter Prime, (p : ℝ) ^ (-(1 + 1 / log x)) ≤ 50`. -/
theorem sum_primes_Ioc_rpow_le {x : ℕ} (hx : 3 ≤ x) (N : ℕ) :
    ∑ p ∈ (Finset.Ioc x N).filter Nat.Prime, (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 50 := by
  have hx_pos : (0 : ℝ) < x := by positivity
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  -- Cover `Ioc x N` by blocks `(x^(2^k), x^(2^(k+1))]` for `k ∈ range (N + 1)`.
  let K := N + 1
  have hcover : (Finset.Ioc x N).filter Nat.Prime ⊆
      (Finset.range K).biUnion fun k => (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hxp, hpN⟩, hprime⟩
    -- Pick the largest `k < K` such that `x ^ (2 ^ k) < p`.
    have hlt_top : p ≤ x ^ (2 ^ K) := by
      have h1 : N < 2 ^ K := by
        have := Nat.lt_two_pow_self (n := N)
        have hmono : 2 ^ N ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h2 : 2 ^ K ≤ x ^ (2 ^ K) := by
        have := Nat.lt_two_pow_self (n := 2 ^ K)
        have hmono : 2 ^ (2 ^ K) ≤ x ^ (2 ^ K) := Nat.pow_le_pow_left (by omega) _
        omega
      omega
    -- By induction on `k`, find `k < K` with `x^(2^k) < p ≤ x^(2^(k+1))`.
    have hex : ∀ m : ℕ, p ≤ x ^ (2 ^ m) → x < p → ∃ k < m, x ^ (2 ^ k) < p ∧ p ≤ x ^ (2 ^ (k + 1)) := by
      intro m
      induction m with
      | zero => intro hle hgt; simp at hle; omega
      | succ j ih =>
        intro hle hgt
        rcases le_or_gt p (x ^ (2 ^ j)) with hj | hj
        · obtain ⟨k, hk, h1, h2⟩ := ih hj hgt
          exact ⟨k, by omega, h1, h2⟩
        · exact ⟨j, Nat.lt_succ_self j, hj, hle⟩
    obtain ⟨k, hkK, hlo, hhi⟩ := hex K hlt_top hxp
    exact ⟨k, hkK, ⟨hlo, hhi⟩, hprime⟩
  have hblock : ∀ k : ℕ,
      ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
        (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) := by
    intro k
    have hpow_ge3 : 3 ≤ x ^ (2 ^ k) := hx.trans (Nat.le_self_pow (by positivity) x)
    have hpow_le : x ^ (2 ^ k) ≤ x ^ (2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    have hsum_inv : ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 41 := by
      have hm := abs_sum_primes_Ioc_inv_sub_le hpow_ge3 hpow_le
      have hlog_ratio : Real.log (Real.log (x ^ (2 ^ (k + 1)) : ℕ)) -
          Real.log (Real.log (x ^ (2 ^ k) : ℕ)) = Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
        have hpos_k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) * Real.log x := by positivity
        have h2eq : ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log x = 2 * (((2 ^ k : ℕ) : ℝ) * Real.log x) := by
          rw [pow_succ]; push_cast; ring
        rw [h2eq, Real.log_mul (by norm_num) hpos_k.ne']
        ring
      have hlog2_lt : Real.log 2 < 1 := by
        calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
          _ = 1 := Real.log_exp 1
      rw [hlog_ratio, abs_le] at hm
      linarith
    have hexp_le : Real.exp (-((2 ^ k : ℕ) : ℝ)) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk_le : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_le
      linarith
    calc ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
          (p : ℝ) ^ (-(1 + 1 / Real.log x))
        ≤ ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
            (1 / (p : ℝ)) * Real.exp (-((2 ^ k : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlo : x ^ (2 ^ k) < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hxpow_pos : (0 : ℝ) < (x ^ (2 ^ k) : ℕ) := by
            exact_mod_cast pow_pos (show 0 < x by omega) (2 ^ k)
          have hsplit : (p : ℝ) ^ (-(1 + 1 / Real.log x)) = (1 / (p : ℝ)) * (p : ℝ) ^ (-(1 / Real.log x)) := by
            rw [show -(1 + 1 / Real.log x) = (-1 : ℝ) + -(1 / Real.log x) by ring,
              Real.rpow_add hp_pos, Real.rpow_neg_one, ← one_div]
          rw [hsplit]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (p : ℝ) ^ (-(1 / Real.log x)) ≤ ((x ^ (2 ^ k) : ℕ) : ℝ) ^ (-(1 / Real.log x)) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hxpow_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hxpow_pos _)
              (Real.rpow_le_rpow hxpow_pos.le (by exact_mod_cast hlo.le) (by positivity))
          have h2 : ((x ^ (2 ^ k) : ℕ) : ℝ) ^ (-(1 / Real.log x)) = Real.exp (-((2 ^ k : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos hxpow_pos, Nat.cast_pow, Real.log_pow]
            congr 1; field_simp [hlogx_pos.ne']
          linarith
      _ = (∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime, (1 / (p : ℝ))) *
            Real.exp (-((2 ^ k : ℕ) : ℝ)) := by rw [← Finset.sum_mul]
      _ ≤ 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) := by
          have h1 : (∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime, (1 / (p : ℝ))) *
              Real.exp (-((2 ^ k : ℕ) : ℝ)) ≤ 41 * Real.exp (-((2 ^ k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_inv (Real.exp_pos _).le
          have h2 : 41 * Real.exp (-((2 ^ k : ℕ) : ℝ)) ≤ 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          linarith
  have hgeom : ∑ k ∈ Finset.range K, Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    have hr : Real.exp (-1 : ℝ) ≠ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).ne
    have hpow : ∀ k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ k := by
      intro k
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    simp_rw [hpow, ← Finset.mul_sum, geom_sum_eq hr]
    have hden : 0 < 1 - Real.exp (-1 : ℝ) := by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
    have hle : ((Real.exp (-1)) ^ K - 1) / (Real.exp (-1) - 1) ≤ 1 / (1 - Real.exp (-1)) := by
      rw [show ((Real.exp (-1)) ^ K - 1) / (Real.exp (-1) - 1) =
            (1 - (Real.exp (-1)) ^ K) / (1 - Real.exp (-1)) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1 : ℝ)).le K]) hden.le
    have hmul : Real.exp (-1) * (1 / (1 - Real.exp (-1))) ≤ 1 := by
      rw [mul_one_div, div_le_one hden]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      linarith
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hmul
  calc ∑ p ∈ (Finset.Ioc x N).filter Nat.Prime, (p : ℝ) ^ (-(1 + 1 / Real.log x))
      ≤ ∑ p ∈ (Finset.range K).biUnion (fun k => (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime),
          (p : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
            (p : ℝ) ^ (-(1 + 1 / Real.log x)) := by
        classical
        have hbi : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
            (∀ a, 0 ≤ f a) → ∑ a ∈ S.biUnion t, f a ≤ ∑ i ∈ S, ∑ a ∈ t i, f a := by
          intro S t f hf
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i s his ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert his]
            have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
              have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
              linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]
            linarith
        exact hbi _ _ _ fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ∑ k ∈ Finset.range K, 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ => hblock k
    _ = 41 * ∑ k ∈ Finset.range K, Real.exp (-((k + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 41 * 1 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 50 := by norm_num

/-- Elementary bound `m / φ(m) ≤ exp 21 * log m` for all `m ≥ 3`. -/
theorem div_totient_le {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) ≤ Real.exp 21 * Real.log m := by
  have hm0 : m ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    simpa [one_div] using hq
  have hratio : (m : ℝ) / (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [hprod]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self hm_ne, one_div, Finset.prod_inv_distrib]
  rw [hratio]
  have hstep1 : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hsub : m.primeFactors ⊆ (Finset.Icc 1 m).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_of_dvd (by omega) hdvd⟩, hpr⟩
    have hterm : ∀ p ∈ m.primeFactors,
        (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have heq : (1 - 1 / (p : ℝ))⁻¹ = 1 + (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]; ring
      rw [heq]
      linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
    have hle1 : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ p ∈ m.primeFactors, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have hprod_le : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
          (∀ p ∈ S, 0 ≤ f p) → (∀ p ∈ S, f p ≤ g p) → ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
        intro S f g hf hfg
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have hfa := hf a (Finset.mem_insert_self a s)
          have hga := hfg a (Finset.mem_insert_self a s)
          have hfs := Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp)
          exact mul_le_mul hga (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
            (fun p hp => hfg p (Finset.mem_insert_of_mem hp))) hfs (hfa.trans hga)
      refine hprod_le _ _ _ (fun p hp => ?_) hterm
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      positivity
    refine hle1.trans ?_
    rw [← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
    have hone_le_prod : ∀ (S : Finset ℕ) (f : ℕ → ℝ),
        (∀ p ∈ S, 1 ≤ f p) → 1 ≤ ∏ p ∈ S, f p := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has]
        exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
          (ih fun p hp => hf p (Finset.mem_insert_of_mem hp))
    refine hone_le_prod _ _ fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact Real.one_le_exp (by positivity)
  rw [← Real.exp_sum, Finset.sum_add_distrib] at hstep1
  have hsum1 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / (p : ℝ)) ≤ Real.log (Real.log m) + 20 := by
    have := (abs_le.mp (abs_sum_primesLE_inv_sub_log_log_le m hm)).2
    linarith
  have hsum2 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
    have hsub : (Finset.Icc 1 m).filter Nat.Prime ⊆ Finset.Icc 2 m := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    have h1 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∑ k ∈ Finset.Icc 2 m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 2 m, (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity
        _ = ∑ k ∈ Finset.Icc 2 m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
    have htel : ∀ t : ℕ, 2 ≤ t → ∑ k ∈ Finset.Icc 2 t, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (t : ℝ) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
        rw [this]; ring
    rw [htel m (by omega)] at h1
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  calc ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / ((p : ℝ) * ((p : ℝ) - 1)))) := hstep1
    _ ≤ Real.exp (Real.log (Real.log m) + 21) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 21 * Real.log m := by rw [Real.exp_add, Real.exp_log hlogm_pos, mul_comm]

/-- Elementary lower bound `2 / 3 < log 2` (from `e^2 < 8`). -/
lemma log2_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  have he2 : Real.exp 2 < 8 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h3 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num; exact he2
  have hlt : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 3]
  calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt

/-- Elementary upper bound `log 2 < 1` (from `2 < e`). -/
lemma log2_lt_one : Real.log (2 : ℝ) < 1 := by
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    _ = 1 := Real.log_exp 1

/-- Monotonicity of finite real products with nonnegative factors. -/
lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

/-- Subadditivity of nonnegative sums over a `Finset.biUnion`. -/
lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (S : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ S.biUnion t, f a ≤ ∑ i ∈ S, ∑ a ∈ t i, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]
    linarith

/-- Telescoping bound `∑_{p ≤ z} 1 / (p * (p - 1)) ≤ 1`. -/
lemma sum_inv_mul_pred_le (z : ℕ) (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : (Finset.Icc 1 z).filter Nat.Prime ⊆ Finset.Icc 2 z := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2.two_le, hp.1.2⟩
  have h1 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ j ∈ Finset.Icc 2 z, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 2 z, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => by
            have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            exact div_nonneg zero_le_one (by nlinarith)
      _ = ∑ j ∈ Finset.Icc 2 z, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          field_simp [show (j : ℝ) ≠ 0 by linarith, show (j : ℝ) - 1 ≠ 0 by linarith]; ring
  have htel : ∀ t : ℕ, 2 ≤ t → ∑ j ∈ Finset.Icc 2 t, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) = 1 - 1 / (t : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [this]; ring
  rw [htel z hz] at h1
  have : 0 ≤ 1 / (z : ℝ) := by positivity
  linarith

end Erdos697.Mertens
