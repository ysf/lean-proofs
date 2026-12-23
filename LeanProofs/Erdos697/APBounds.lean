/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib
public import LeanProofs.Erdos697.SelbergAP

/-!
# Concrete Arithmetic-Progression Selberg Sieve & Brun–Titchmarsh Bounds

Instantiates `SelbergAP.selberg_upper_bound` for the arithmetic progression
`{b ∈ Icc 1 X | b ≡ r [MOD m]}` (`r.Coprime m`) sifted by all primes `p ≤ z` not dividing `m`:

1. `card_ap_coprime_le`:
   `#({b ∈ Icc 1 X | b ≡ r [MOD m] ∧ b.Coprime P(m, z)}) ≤ (X : ℝ) / (m * G(m, z)) + z ^ 2`.
2. `selberg_denom_ge_sum_inv_coprime`:
   `G(m, z) ≥ ∑ n ∈ (Icc 1 z).filter (·.Coprime m), (1 / (n : ℝ))`.
3. `sum_inv_coprime_ge`:
   `∑ n ∈ (Icc 1 z).filter (·.Coprime m), (1 / (n : ℝ)) ≥ (φ(m) / m) * log (z / m)` for `2 * m ≤ z`.
4. `card_ap_coprime_le_bt`: Clean Brun–Titchmarsh bound
   `#({b ∈ Icc 1 X | b ≡ r [MOD m] ∧ b.Coprime P(m, z)}) ≤ (X : ℝ) / (φ(m) * log (z / m)) + z ^ 2`
   for `2 * m ≤ z`.
-/

@[expose] public section

open Finset Real Nat ArithmeticFunction
open scoped BigOperators

namespace Erdos697.APBounds

/-- Product of all primes `p ≤ z` not dividing `m`. -/
def sieveProd (m z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 z).filter (fun p => p.Prime ∧ ¬ p ∣ m), p

lemma sieveProd_squarefree (m z : ℕ) : Squarefree (sieveProd m z) := by
  unfold sieveProd
  have h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hS
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps]
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hps (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd) ▸ hq)
      exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩
  exact h _ fun p hp => (Finset.mem_filter.mp hp).2.1

lemma sieveProd_coprime (m z : ℕ) : (sieveProd m z).Coprime m := by
  unfold sieveProd
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hndvd : ¬ p ∣ m := (Finset.mem_filter.mp hp).2.2
  exact hpr.coprime_iff_not_dvd.mpr hndvd

/-- The multiplicative density function `ν(d) = 1 / d` (with `ν(0) = 0`). -/
noncomputable def invNu : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (1 : ℝ) / (d : ℝ)
  map_zero' := by simp

lemma invNu_isMultiplicative : invNu.IsMultiplicative := by
  constructor
  · simp [invNu]
  · intro a b _
    by_cases ha : a = 0
    · simp [invNu, ha]
    · by_cases hb : b = 0
      · simp [invNu, hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp [invNu, ha, hb, hab, Nat.cast_mul]; ring

/-- `BoundingSieve` instance for `{b ∈ Icc 1 X | b ≡ r [MOD m]}` sifted by `sieveProd m z`. -/
noncomputable def apSieve (m r X z : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 X).filter (fun b => b ≡ r [MOD m])
  prodPrimes := sieveProd m z
  prodPrimes_squarefree := sieveProd_squarefree m z
  weights := fun _ => (1 : ℝ)
  weights_nonneg := fun _ => zero_le_one
  totalMass := (X : ℝ) / (m : ℝ)
  nu := invNu
  nu_mult := invNu_isMultiplicative
  nu_pos_of_prime := by
    intro p hp _
    simp only [invNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp _
    simp only [invNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt

/-- Exact count of integers in `Icc 1 X` in a single residue class modulo `M > 0` differs from
    `X / M` by at most `1`. -/
lemma abs_card_Icc_modEq_sub_div_le_one {M : ℕ} (hM : 0 < M) (c X : ℕ) :
    |(((Finset.Icc 1 X).filter (fun b => b ≡ c [MOD M])).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  let a := c % M
  have ha_lt : a < M := Nat.mod_lt c hM
  -- Count `k ≥ 0` with `1 ≤ k * M + a ≤ X`.
  have hcard : ((Finset.Icc 1 X).filter (fun b => b ≡ c [MOD M])).card =
      if a = 0 then X / M else if X < a then 0 else (X - a) / M + 1 := by
    split_ifs with ha0 hXa
    · have himg : (Finset.Icc 1 X).filter (fun b => b ≡ c [MOD M]) =
          (Finset.Icc 1 (X / M)).image (fun k => k * M) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hb1, hbX⟩, hmod⟩
          have hdvd : M ∣ b := by
            rw [Nat.ModEq] at hmod
            exact Nat.dvd_of_mod_eq_zero (hmod.trans ha0)
          obtain ⟨k, rfl⟩ := hdvd
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'; omega
          exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hM).mpr (by linarith)⟩, mul_comm k M⟩
        · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
          have hkm : k * M ≤ X := (Nat.le_div_iff_mul_le hM).mp hkX
          refine ⟨⟨Nat.mul_pos (by omega) hM, hkm⟩, ?_⟩
          rw [Nat.ModEq, Nat.mul_mod_left]
          exact ha0.symm
      rw [himg, Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_right hM hxy)]
      simp
    · refine Finset.card_eq_zero.mpr ?_
      rw [Finset.filter_eq_empty_iff]
      intro b hb hmod
      have hbX : b ≤ X := (Finset.mem_Icc.mp hb).2
      rw [Nat.ModEq] at hmod
      have hba : a ≤ b := by
        have := Nat.mod_le b M
        have : b % M = a := hmod
        omega
      omega
    · have himg : (Finset.Icc 1 X).filter (fun b => b ≡ c [MOD M]) =
          (Finset.range ((X - a) / M + 1)).image (fun k => k * M + a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hb1, hbX⟩, hmod⟩
          rw [Nat.ModEq] at hmod
          have hba : b = (b / M) * M + a := by
            have := Nat.div_add_mod b M
            have hbm : b % M = a := hmod
            linarith
          have hle : (b / M) * M ≤ X - a := by omega
          have hdiv : b / M ≤ (X - a) / M := (Nat.le_div_iff_mul_le hM).mpr hle
          exact ⟨b / M, Nat.lt_succ_of_le hdiv, hba.symm⟩
        · rintro ⟨k, hk, rfl⟩
          have hk' : k ≤ (X - a) / M := Nat.lt_succ_iff.mp hk
          have hkm : k * M ≤ X - a := (Nat.le_div_iff_mul_le hM).mp hk'
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.ModEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha_lt]
      rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by
        have : x * M = y * M := Nat.add_right_cancel hxy
        exact Nat.eq_of_mul_eq_mul_right hM this), Finset.card_range]
  rw [hcard]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  split_ifs with ha0 hXa
  · have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMr]; exact_mod_cast Nat.div_mul_le_self X M
    have hdiv_ge : (X : ℝ) / (M : ℝ) - 1 ≤ ((X / M : ℕ) : ℝ) := by
      have h1 : X < (X / M + 1) * M := by
        have := Nat.div_add_mod X M; have := Nat.mod_lt X hM; nlinarith
      have h1r : (X : ℝ) < (((X / M : ℕ) : ℝ) + 1) * M := by exact_mod_cast h1
      have := (div_lt_iff₀ hMr).mpr h1r
      linarith
    rw [abs_le]; constructor <;> linarith
  · have hXlt : (X : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans hXa ha_lt)
    have hlt1 : (X : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr hXlt
    have hnn : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hnn]
    exact hlt1.le
  · push Not at hXa
    have hle1 : (((X - a) / M : ℕ) : ℝ) ≤ ((X - a : ℕ) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMr]; exact_mod_cast Nat.div_mul_le_self (X - a) M
    have hge1 : ((X - a : ℕ) : ℝ) / (M : ℝ) - 1 ≤ (((X - a) / M : ℕ) : ℝ) := by
      have h1 : X - a < ((X - a) / M + 1) * M := by
        have := Nat.div_add_mod (X - a) M; have := Nat.mod_lt (X - a) hM; nlinarith
      have h1r : ((X - a : ℕ) : ℝ) < ((((X - a) / M : ℕ) : ℝ) + 1) * M := by exact_mod_cast h1
      have := (div_lt_iff₀ hMr).mpr h1r
      linarith
    have hsub : ((X - a : ℕ) : ℝ) = (X : ℝ) - (a : ℝ) := Nat.cast_sub hXa
    have ha_div : (a : ℝ) / (M : ℝ) < 1 := (div_lt_one hMr).mpr (by exact_mod_cast ha_lt)
    have ha_nn : 0 ≤ (a : ℝ) / (M : ℝ) := by positivity
    rw [hsub, sub_div] at hle1 hge1
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- Every remainder term of `apSieve m r X z` satisfies `|rem d| ≤ 1` for all `d ∣ sieveProd m z`. -/
lemma abs_apSieve_rem_le_one {m : ℕ} (hm : 0 < m) (r X z : ℕ)
    {d : ℕ} (hd : d ∣ sieveProd m z) :
    |(apSieve m r X z).rem d| ≤ 1 := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (apSieve m r X z).prodPrimes_ne_zero hd)
  have hcop : d.Coprime m := (sieveProd_coprime m z).coprime_dvd_left hd
  -- Combine `b ≡ r [MOD m]` and `d ∣ b` (i.e. `b ≡ 0 [MOD d]`) into a single congruence mod `d * m` via CRT!
  obtain ⟨c, hcd, hcm⟩ := Nat.chineseRemainder hcop 0 r
  have hmult : (apSieve m r X z).multSum d =
      (((Finset.Icc 1 X).filter (fun b => b ≡ c [MOD (d * m)])).card : ℝ) := by
    unfold BoundingSieve.multSum apSieve
    simp only [Finset.sum_boole]
    congr 2
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, hbm⟩, hbd⟩
      refine ⟨hb, ?_⟩
      have hbd' : b ≡ c [MOD d] := (Nat.modEq_zero_iff_dvd.mpr hbd).trans hcd.symm
      have hbm' : b ≡ c [MOD m] := hbm.trans hcm.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbd', hbm'⟩
    · rintro ⟨hb, hbdm⟩
      have ⟨hbd', hbm'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hbdm
      exact ⟨⟨hb, hbm'.trans hcm⟩, Nat.modEq_zero_iff_dvd.mp (hbd'.trans hcd)⟩
  unfold BoundingSieve.rem
  rw [hmult]
  have hmain : (apSieve m r X z).nu d * (apSieve m r X z).totalMass = (X : ℝ) / ((d * m : ℕ) : ℝ) := by
    simp only [apSieve, invNu, ArithmeticFunction.coe_mk, hd_pos.ne', ↓reduceIte, Nat.cast_mul]
    ring
  rw [hmain]
  exact abs_card_Icc_modEq_sub_div_le_one (Nat.mul_pos hd_pos hm) c X

/-- **Concrete Arithmetic-Progression Selberg Upper-Bound Sieve**:
    for `m > 0`, `z ≥ 1`, and any `r, X : ℕ`,
    `#({b ∈ Icc 1 X | b ≡ r [MOD m] ∧ b.Coprime (sieveProd m z)}) ≤ (X / m) / G(m, z) + z ^ 2`. -/
theorem card_ap_coprime_le {m : ℕ} (hm : 0 < m) (r X : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (((Finset.Icc 1 X).filter (fun b => b ≡ r [MOD m] ∧ (sieveProd m z).Coprime b)).card : ℝ) ≤
      ((X : ℝ) / (m : ℝ)) / SelbergAP.selbergDenom (apSieve m r X z) z + (z : ℝ) ^ 2 := by
  have hbound := SelbergAP.selberg_upper_bound (apSieve m r X z) hz (by simp [apSieve]; positivity)
    (fun d hd => abs_apSieve_rem_le_one hm r X z hd)
  have hsift : (apSieve m r X z).siftedSum =
      (((Finset.Icc 1 X).filter (fun b => b ≡ r [MOD m] ∧ (sieveProd m z).Coprime b)).card : ℝ) := by
    unfold BoundingSieve.siftedSum apSieve
    simp only [Finset.sum_boole, Finset.filter_filter]
  rw [hsift] at hbound
  exact hbound

/-- Auxiliary prime-factor induction: for any finite set of primes `S`,
    `∑ n ∈ (Icc 1 z).filter (fun n => n.primeFactors = S), 1 / n ≤ ∏ p ∈ S, 1 / (p - 1)`. -/
lemma sum_inv_primeFactors_eq_le (z : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ) ≤
        ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have hsub : (Finset.Icc 1 z).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hn ⊢
      rcases hn with ⟨⟨hn1, _⟩, hpf⟩
      by_contra hne1
      have hmin : n.minFac.Prime := Nat.minFac_prime hne1
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin, Nat.minFac_dvd n, by omega⟩
      rw [hpf] at hmem
      exact Finset.notMem_empty _ hmem
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 : ℝ) / ((p : ℝ) - 1) := by simp
  | @insert p s hps ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    -- Map each `n ∈ Icc 1 z` with `n.primeFactors = insert p s` to `(n.factorization p, n / p ^ (n.factorization p))`.
    let A := (Finset.Icc 1 z).filter (fun n => n.primeFactors = insert p s)
    let B := (Finset.Icc 1 (z + 1)) ×ˢ ((Finset.Icc 1 z).filter (fun u => u.primeFactors = s))
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hf_maps : ∀ n ∈ A, f n ∈ B := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnz⟩, hpf⟩
      have hn0 : n ≠ 0 := by omega
      have hp_mem : p ∈ n.primeFactors := hpf ▸ Finset.mem_insert_self p s
      have hk_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rwa [Nat.support_factorization]))
      have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hk_le : n.factorization p ≤ z + 1 := by
        have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp.two_le _
        have h3 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hdvd
        omega
      set u := n / p ^ (n.factorization p)
      have hu_mul : p ^ (n.factorization p) * u = n := Nat.mul_div_cancel' hdvd
      have hu1 : 1 ≤ u := by
        have hu0 : u ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu_mul
          omega
        exact Nat.pos_of_ne_zero hu0
      have huz : u ≤ z := (Nat.div_le_self n _).trans hnz
      have hp_ndvd_u : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn0
      have hcop_u : (p ^ (n.factorization p)).Coprime u :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_u).pow_left _
      have hu_pf : u.primeFactors = s := by
        have hpf_mul : (p ^ (n.factorization p) * u).primeFactors =
            (p ^ (n.factorization p)).primeFactors ∪ u.primeFactors :=
          Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega)
        rw [hu_mul, hpf, Nat.primeFactors_pow _ (by omega), hp.primeFactors] at hpf_mul
        ext q
        constructor
        · intro hq
          have hq_in : q ∈ insert p s := by rw [hpf_mul]; exact Finset.mem_union_right _ hq
          rcases Finset.mem_insert.mp hq_in with rfl | hqs
          · exfalso; exact hp_ndvd_u (Nat.dvd_of_mem_primeFactors hq)
          · exact hqs
        · intro hqs
          have hq_in : q ∈ ({p} : Finset ℕ) ∪ u.primeFactors := by
            rw [← hpf_mul]; exact Finset.mem_insert_of_mem hqs
          rcases Finset.mem_union.mp hq_in with hqp | hqu
          · exfalso; exact hps ((Finset.mem_singleton.mp hqp) ▸ hqs)
          · exact hqu
      simp only [B, f, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨⟨hk_pos, hk_le⟩, ⟨⟨hu1, huz⟩, hu_pf⟩⟩
    have hf_inj : Set.InjOn f A := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : p ^ (n₁.factorization p) * (n₁ / p ^ (n₁.factorization p)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)
      have h2 : p ^ (n₂.factorization p) * (n₂ / p ^ (n₂.factorization p)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
      simp only [f, Prod.mk.injEq] at heq
      calc n₁ = p ^ (n₁.factorization p) * (n₁ / p ^ (n₁.factorization p)) := h1.symm
        _ = p ^ (n₂.factorization p) * (n₂ / p ^ (n₂.factorization p)) := by rw [heq.2, heq.1]
        _ = n₂ := h2
    have hf_val : ∀ n ∈ A, (1 : ℝ) / (n : ℝ) = (1 / (p : ℝ) ^ (f n).1) * (1 / ((f n).2 : ℝ)) := by
      intro n _
      have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcast : (n : ℝ) = (p : ℝ) ^ (n.factorization p) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hmul.symm
      rw [hcast]; simp only [f]; ring
    have hgeom : ∑ k ∈ Finset.Icc 1 (z + 1), (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) - 1) := by
      have hshift : ∑ k ∈ Finset.Icc 1 (z + 1), (1 : ℝ) / (p : ℝ) ^ k =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_eq : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
            rw [← _root_.pow_succ', show k - 1 + 1 = k by omega]
          rw [hk_eq, one_div_pow]
          ring
      have hne1 : (1 / (p : ℝ)) ≠ 1 := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact this.ne
      rw [hshift, geom_sum_eq hne1]
      have hden : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hle : ((1 / (p : ℝ)) ^ (z + 1) - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
        rw [show ((1 / (p : ℝ)) ^ (z + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (z + 1)) / (1 - 1 / (p : ℝ)) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / p by positivity) (z + 1)]) hden.le
      calc (1 / (p : ℝ)) * (((1 / (p : ℝ)) ^ (z + 1) - 1) / (1 / (p : ℝ) - 1))
          ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / ((p : ℝ) - 1) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    calc ∑ n ∈ A, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ A, (fun x : ℕ × ℕ => (1 / (p : ℝ) ^ x.1) * (1 / (x.2 : ℝ))) (f n) := Finset.sum_congr rfl hf_val
      _ = ∑ x ∈ A.image f, (1 / (p : ℝ) ^ x.1) * (1 / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => (1 / (p : ℝ) ^ x.1) * (1 / (x.2 : ℝ))) hf_inj).symm
      _ ≤ ∑ x ∈ B, (1 / (p : ℝ) ^ x.1) * (1 / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.Icc 1 (z + 1), (1 : ℝ) / (p : ℝ) ^ k) *
          (∑ u ∈ (Finset.Icc 1 z).filter (fun u => u.primeFactors = s), (1 : ℝ) / (u : ℝ)) := by
          simp only [B]
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 / ((p : ℝ) - 1)) * ∏ q ∈ s, (1 : ℝ) / ((q : ℝ) - 1) :=
          mul_le_mul hgeom (ih hs) (Finset.sum_nonneg fun _ _ => by positivity)
            (div_nonneg zero_le_one (by linarith))
      _ = ∏ q ∈ insert p s, (1 : ℝ) / ((q : ℝ) - 1) :=
          (Finset.prod_insert (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 1)) hps).symm

/-- **Selberg Denominator Lower Bound**:
    `G(m, z) ≥ ∑ n ∈ (Icc 1 z).filter (·.Coprime m), 1 / n`. -/
theorem selbergDenom_ge_sum_inv_coprime (m r X z : ℕ) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime m), (1 : ℝ) / (n : ℝ) ≤
      SelbergAP.selbergDenom (apSieve m r X z) z := by
  -- Group `n ∈ (Icc 1 z).filter (·.Coprime m)` by its squarefree radical `l = ∏ p ∈ n.primeFactors, p`.
  let L := (sieveProd m z).divisors.filter (· ≤ z)
  have hmaps : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime m),
      (∏ p ∈ n.primeFactors, p) ∈ L := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnz⟩, hcop⟩
    have hrad_dvd_n : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_le : (∏ p ∈ n.primeFactors, p) ≤ z := (Nat.le_of_dvd (by omega) hrad_dvd_n).trans hnz
    have hrad_dvd_P : (∏ p ∈ n.primeFactors, p) ∣ sieveProd m z := by
      unfold sieveProd
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hndvd : ¬ p ∣ m := fun hpm =>
        hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_of_dvd (by omega) hpn).trans hnz⟩,
        hpr, hndvd⟩
    simp only [L, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hrad_dvd_P, (apSieve m r X z).prodPrimes_ne_zero⟩, hrad_le⟩
  have hgroup : ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime m), (1 : ℝ) / (n : ℝ) =
      ∑ l ∈ L, ∑ n ∈ ((Finset.Icc 1 z).filter (fun n => n.Coprime m)).filter
          (fun n => (∏ p ∈ n.primeFactors, p) = l), (1 : ℝ) / (n : ℝ) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hgroup]
  unfold SelbergAP.selbergDenom
  refine Finset.sum_le_sum fun l hl => ?_
  have hlP : l ∣ sieveProd m z := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  have hlsq : Squarefree l := (apSieve m r X z).squarefree_of_dvd_prodPrimes hlP
  have hl_ne0 : l ≠ 0 := hlsq.ne_zero
  -- Every `n` with `rad n = l` has `n.primeFactors = l.primeFactors`!
  have hsub : ((Finset.Icc 1 z).filter (fun n => n.Coprime m)).filter
      (fun n => (∏ p ∈ n.primeFactors, p) = l) ⊆
      (Finset.Icc 1 z).filter (fun n => n.primeFactors = l.primeFactors) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    rw [← hn.2]
    have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).primeFactors = S := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hS
        have hp : p.Prime := hS p (Finset.mem_insert_self p s)
        have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
        have hs0 : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq => (hs q hq).pos).ne'
        rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs0, hp.primeFactors, ih hs]
        ext q; simp
    exact (hpf n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  -- Compute `(apSieve m r X z).selbergTerms l = ∏ p ∈ l.primeFactors, 1 / (p - 1)`.
  have hselb : (apSieve m r X z).selbergTerms l = ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [BoundingSieve.selbergTerms_apply]
    have hl_prod : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hlsq]
    have hnu : (apSieve m r X z).nu l = ∏ p ∈ l.primeFactors, (1 : ℝ) / (p : ℝ) := by
      simp only [apSieve, invNu, ArithmeticFunction.coe_mk, hl_ne0, ↓reduceIte, hl_prod,
        Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hnu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    simp only [apSieve, invNu, ArithmeticFunction.coe_mk, hpr.ne_zero, ↓reduceIte]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hselb]
  calc ∑ n ∈ ((Finset.Icc 1 z).filter (fun n => n.Coprime m)).filter
          (fun n => (∏ p ∈ n.primeFactors, p) = l), (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = l.primeFactors), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) :=
        sum_inv_primeFactors_eq_le z l.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

/-- **5-line block-partition lower bound** on `∑_{n ≤ z, (n, m) = 1} 1 / n`:
    for `m ≥ 1` and `z ≥ 2 * m`,
    `(φ(m) / m) * log (z / m) ≤ ∑ n ∈ (Icc 1 z).filter (·.Coprime m), 1 / n`. -/
theorem sum_inv_coprime_ge {m z : ℕ} (hm : 1 ≤ m) (hz : 2 * m ≤ z) :
    ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((z : ℝ) / (m : ℝ)) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime m), (1 : ℝ) / (n : ℝ) := by
  set K := z / m
  have hK1 : 1 ≤ K := by
    have : 2 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  -- Partition `Icc 1 (K * m)` into `K` disjoint blocks `B k = (Icc (k * m + 1) ((k + 1) * m)).filter (·.Coprime m)`.
  let B : ℕ → Finset ℕ := fun k => (Finset.Icc (k * m + 1) ((k + 1) * m)).filter (fun n => n.Coprime m)
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
    intro a _ b _ hab
    change Disjoint (B a) (B b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m hlt
      omega
    · have : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m hgt
      omega
  have hsub : (Finset.range K).biUnion B ⊆ (Finset.Icc 1 z).filter (fun n => n.Coprime m) := by
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨k, hkK, ⟨hlo, hhi⟩, hcop⟩
    have hkm : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hkK
    have hKz : K * m ≤ z := Nat.div_mul_le_self z m
    exact ⟨⟨by omega, by omega⟩, hcop⟩
  -- Every block `B k` has cardinality `Nat.totient m`!
  have hcardB : ∀ k : ℕ, (B k).card = Nat.totient m := by
    intro k
    have hbij : (B k).card = ((Finset.range m).filter (fun r => r.Coprime m)).card := by
      refine Finset.card_bij (fun n _ => n % m) ?_ ?_ ?_
      · intro n hn
        have hcop : n.Coprime m := (Finset.mem_filter.mp hn).2
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt n (by omega), by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]⟩
      · intro a ha b hb hab
        simp only [B, Finset.mem_filter, Finset.mem_Icc] at ha hb
        -- Both `a` and `b` lie in `[k * m + 1, (k + 1) * m]`, so `a % m = b % m` implies `a = b`!
        have ha_eq := Nat.div_add_mod a m
        have hb_eq := Nat.div_add_mod b m
        have ha_lt := Nat.mod_lt a (by omega : 0 < m)
        have hb_lt := Nat.mod_lt b (by omega : 0 < m)
        have hq : a / m = b / m := by
          rcases eq_or_ne (a % m) 0 with ha0 | ha0
          · have hb0 : b % m = 0 := hab ▸ ha0
            have ha_div : a / m = k + 1 := by nlinarith
            have hb_div : b / m = k + 1 := by nlinarith
            omega
          · have hb0 : b % m ≠ 0 := hab ▸ ha0
            have ha_pos : 1 ≤ a % m := Nat.pos_of_ne_zero ha0
            have hb_pos : 1 ≤ b % m := Nat.pos_of_ne_zero hb0
            have ha_div : a / m = k := by nlinarith
            have hb_div : b / m = k := by nlinarith
            omega
        nlinarith
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        rcases eq_or_ne r 0 with rfl | hr0
        · refine ⟨(k + 1) * m, ?_, Nat.mul_mod_left _ _⟩
          simp only [B, Finset.mem_filter, Finset.mem_Icc]
          have hm1 : m = 1 := by simpa [Nat.Coprime] using hr.2
          subst hm1
          exact ⟨⟨by omega, by omega⟩, Nat.coprime_one_right _⟩
        · refine ⟨k * m + r, ?_, ?_⟩
          · simp only [B, Finset.mem_filter, Finset.mem_Icc]
            have hrm : r < m := hr.1
            have hkm1 : k * m + r ≤ (k + 1) * m := by nlinarith
            refine ⟨⟨by omega, hkm1⟩, ?_⟩
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hr.1]
            exact hr.2.gcd_eq_one
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
    rw [hbij, Nat.totient_eq_card_coprime]
    congr 1; ext r; simp [Nat.coprime_comm]
  -- Lower bound each block `B k` by `φ(m) / ((k + 1) * m)`.
  have hblock : ∀ k : ℕ, ((Nat.totient m : ℝ) / (m : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ B k, (1 : ℝ) / (n : ℝ) := by
    intro k
    calc ((Nat.totient m : ℝ) / (m : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ))
        = ∑ _n ∈ B k, (1 : ℝ) / (((k + 1) * m : ℕ) : ℝ) := by
          rw [Finset.sum_const, hcardB k, nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ ∑ n ∈ B k, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hlo : 1 ≤ n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
          have hhi : n ≤ (k + 1) * m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
          exact one_div_le_one_div_of_le (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  -- Harmonic lower bound: `log (K + 1) ≤ ∑_{k=0}^{K-1} 1 / (k + 1)`.
  have hharm : Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    induction K with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hstep : Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
        have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
        have hj2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hj2 hj1)
        rw [Real.log_div hj2.ne' hj1.ne'] at h1
        have heq : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = 1 / ((j + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hlog_le : Real.log ((z : ℝ) / (m : ℝ)) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hz_pos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    refine Real.log_le_log (div_pos hz_pos hm_pos) ?_
    rw [div_le_iff₀ hm_pos]
    have hlt : z < (K + 1) * m := by
      have h1 := Nat.div_add_mod z m
      have h2 := Nat.mod_lt z (by omega : 0 < m)
      have hK_eq : K = z / m := rfl
      nlinarith
    exact_mod_cast hlt.le
  calc ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((z : ℝ) / (m : ℝ))
      ≤ ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((K + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ ((Nat.totient m : ℝ) / (m : ℝ)) * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ k ∈ Finset.range K, ((Nat.totient m : ℝ) / (m : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ B k, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum fun k _ => hblock k
    _ = ∑ n ∈ (Finset.range K).biUnion B, (1 : ℝ) / (n : ℝ) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime m), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- **Clean Brun–Titchmarsh Sieve Bound**:
    for `m ≥ 1`, `z ≥ 2 * m`, and any `r, X : ℕ`:
    `#({b ∈ Icc 1 X | b ≡ r [MOD m] ∧ b.Coprime (sieveProd m z)}) ≤
      (X : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2`. -/
theorem card_ap_coprime_le_bt {m : ℕ} (hm : 1 ≤ m) (r X : ℕ) {z : ℕ} (hz : 2 * m ≤ z) :
    (((Finset.Icc 1 X).filter (fun b => b ≡ r [MOD m] ∧ (sieveProd m z).Coprime b)).card : ℝ) ≤
      (X : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2 := by
  have hz1 : 1 ≤ z := by omega
  have h1 := card_ap_coprime_le hm r X hz1
  have hG := (sum_inv_coprime_ge hm hz).trans (selbergDenom_ge_sum_inv_coprime m r X z)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  have hlog_pos : 0 < Real.log ((z : ℝ) / (m : ℝ)) := by
    refine Real.log_pos ?_
    rw [one_lt_div hm_pos]
    exact_mod_cast (show m < z by omega)
  have hden_pos : 0 < ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((z : ℝ) / (m : ℝ)) := by positivity
  have hdiv_le : ((X : ℝ) / (m : ℝ)) / SelbergAP.selbergDenom (apSieve m r X z) z ≤
      (X : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) := by
    calc ((X : ℝ) / (m : ℝ)) / SelbergAP.selbergDenom (apSieve m r X z) z
        ≤ ((X : ℝ) / (m : ℝ)) / (((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((z : ℝ) / (m : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hG
      _ = (X : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) := by
          field_simp [hm_pos.ne', hphi_pos.ne', hlog_pos.ne']
  linarith

end Erdos697.APBounds
