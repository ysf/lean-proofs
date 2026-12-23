/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib

/-!
# Exact CRT Independence & Moments on `Finset.range Q`

For a finite set `P` of primes with product `Q = ∏ p ∈ P, p`, the events `{p ∣ n}` (`p ∈ P`)
are **exact independent** Bernoulli(`1 / p`) indicators on the finite uniform space `Finset.range Q`.

This file provides:
1. `avg_prod_dvd`: Exact multiplicative expectation
   `(1 / Q) * ∑ n ∈ range Q, ∏ p ∈ P, (if p ∣ n then f p else 1) = ∏ p ∈ P, (1 + (f p - 1) / p)`
   for ANY function `f : ℕ → ℝ` (used directly for BOTH the `u = 1/2` Rankin tilt in `parts.i`
   and the `u = 1/2` Parseval identity in `parts.ii`!).
2. `avg_omega` and `avg_omega_sub_mean_sq`: Exact mean `∑ p ∈ P, 1 / p` and variance
   `∑ p ∈ P, (1 / p) * (1 - 1 / p) ≤ ∑ p ∈ P, 1 / p` of `ω_P(n) = #{p ∈ P | p ∣ n}`.
3. `card_omega_dev_le`: Chebyshev tail bound on `|ω_P(n) - ∑ p ∈ P, 1 / p| ≥ Δ`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos697.ProbCRT

/-- Product of all primes in a finite set `P`. -/
def primeProd (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

lemma primeProd_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < primeProd P :=
  Finset.prod_pos fun p hp => (hP p hp).pos

/-- Number of primes in `P` dividing `n`. -/
def omegaIn (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter fun p => p ∣ n).card

/-- Auxiliary periodicity sum lemma: if `g` is `M`-periodic, summing `g` over `range (p * M)`
    splits into residue classes modulo `p` and `M` when `Nat.Coprime p M`. -/
lemma sum_range_mul_of_coprime {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (hcop : p.Coprime M)
    (f₁ f₂ : ℕ → ℝ) (hf₁ : ∀ a b, a ≡ b [MOD p] → f₁ a = f₁ b)
    (hf₂ : ∀ a b, a ≡ b [MOD M] → f₂ a = f₂ b) :
    ∑ n ∈ Finset.range (p * M), f₁ n * f₂ n =
      (∑ a ∈ Finset.range p, f₁ a) * (∑ b ∈ Finset.range M, f₂ b) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp hM).ne'⟩
  -- Transfer sums from `Finset.range` to `ZMod` and apply `ZMod.chineseRemainder`.
  have h1 : ∀ {k : ℕ} [NeZero k] (g : ℕ → ℝ), (∀ a b, a ≡ b [MOD k] → g a = g b) →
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
  have hf12 : ∀ a b, a ≡ b [MOD p * M] → f₁ a * f₂ a = f₁ b * f₂ b := by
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

/-- **Exact CRT Multiplicative Expectation**: for any finite set of primes `P` and any `f : ℕ → ℝ`,
    `∑ n ∈ range (primeProd P), ∏ p ∈ P, (if p ∣ n then f p else 1)
       = primeProd P * ∏ p ∈ P, (1 + (f p - 1) / p)`. -/
theorem sum_prod_dvd_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range (primeProd P), (∏ p ∈ P, if p ∣ n then f p else 1) =
      (primeProd P : ℝ) * ∏ p ∈ P, (1 + (f p - 1) / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [primeProd]
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (primeProd s) := by
      unfold primeProd
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hps (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd) ▸ hq)
    have hprod_eq : primeProd (insert p s) = p * primeProd s := by
      simp [primeProd, Finset.prod_insert hps]
    rw [hprod_eq]
    have hfun : ∀ n, (∏ q ∈ insert p s, if q ∣ n then f q else 1) =
        (if p ∣ n then f p else 1) * (∏ q ∈ s, if q ∣ n then f q else 1) :=
      fun n => Finset.prod_insert hps
    simp_rw [hfun]
    have hf1 : ∀ a b, a ≡ b [MOD p] → (if p ∣ a then f p else 1) = (if p ∣ b then f p else 1) := by
      intro a b hab
      have hiff : p ∣ a ↔ p ∣ b := Nat.ModEq.dvd_iff hab dvd_rfl
      simp [hiff]
    have hf2 : ∀ a b, a ≡ b [MOD primeProd s] →
        (∏ q ∈ s, if q ∣ a then f q else 1) = (∏ q ∈ s, if q ∣ b then f q else 1) := by
      intro a b hab
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_dvd : q ∣ primeProd s := Finset.dvd_prod_of_mem id hq
      have hiff : q ∣ a ↔ q ∣ b := Nat.ModEq.dvd_iff hab hq_dvd
      simp [hiff]
    rw [sum_range_mul_of_coprime hp.pos (primeProd_pos hs) hcop _ _ hf1 hf2, ih hs]
    have hsum_p : ∑ a ∈ Finset.range p, (if p ∣ a then f p else 1) = (p : ℝ) * (1 + (f p - 1) / (p : ℝ)) := by
      have h0 : Finset.range p = insert 0 ((Finset.range p).erase 0) :=
        (Finset.insert_erase (Finset.mem_range.mpr hp.pos)).symm
      rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _)]
      simp only [dvd_zero, ↓reduceIte]
      have hrest : ∑ a ∈ (Finset.range p).erase 0, (if p ∣ a then f p else 1) = ((p - 1 : ℕ) : ℝ) := by
        have : ∑ a ∈ (Finset.range p).erase 0, (if p ∣ a then f p else 1) =
            ∑ _a ∈ (Finset.range p).erase 0, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hap : a < p := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
          have hndvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) hap
          simp only [hndvd, ↓reduceIte]
        rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos),
          Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hrest]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le]; simp
      rw [hsub1]
      field_simp [hp_pos.ne']; ring
    rw [hsum_p, Finset.prod_insert hps, Nat.cast_mul]
    ring

/-- Exact mean of `omegaIn P` over `Finset.range (primeProd P)`. -/
theorem sum_omegaIn_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Finset.range (primeProd P), (omegaIn P n : ℝ) =
      (primeProd P : ℝ) * ∑ p ∈ P, (1 / (p : ℝ)) := by
  have hexp : ∀ n, (omegaIn P n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
    intro n
    simp [omegaIn, Finset.sum_boole]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hQ_pos : 0 < primeProd P := primeProd_pos hP
  have hp_dvd : p ∣ primeProd P := Finset.dvd_prod_of_mem id hp
  have hp_pos : 0 < p := (hP p hp).pos
  have hcard : ((Finset.range (primeProd P)).filter (fun n => p ∣ n)).card = primeProd P / p := by
    have himg : (Finset.range (primeProd P)).filter (fun n => p ∣ n) =
        (Finset.range (primeProd P / p)).image (fun k => k * p) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hn, ⟨k, rfl⟩⟩
        refine ⟨k, ?_, mul_comm k p⟩
        exact (Nat.lt_div_iff_mul_lt' hp_dvd _).mpr hn
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by rw [mul_comm]; exact (Nat.lt_div_iff_mul_lt' hp_dvd _).mp hk, ⟨k, mul_comm k p⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hp_pos hab),
      Finset.card_range]
  rw [Finset.sum_boole, hcard]
  have hmul : ((primeProd P / p : ℕ) : ℝ) * (p : ℝ) = (primeProd P : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hp_dvd
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp_pos
  field_simp [hpr.ne']
  linarith

/-- Exact variance upper bound: `∑_{n < Q} (ω_P(n) - μ)^2 ≤ Q * μ`, where `μ = ∑_{p ∈ P} 1/p`. -/
theorem sum_omegaIn_sub_mean_sq_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    let μ := ∑ p ∈ P, (1 / (p : ℝ))
    ∑ n ∈ Finset.range (primeProd P), ((omegaIn P n : ℝ) - μ) ^ 2 ≤ (primeProd P : ℝ) * μ := by
  intro μ
  have hQ_pos : 0 < primeProd P := primeProd_pos hP
  -- Expand `(∑_{p ∈ P} (X_p(n) - 1/p))^2` into diagonal and off-diagonal terms!
  let X : ℕ → ℕ → ℝ := fun p n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)
  have hdiff : ∀ n, (omegaIn P n : ℝ) - μ = ∑ p ∈ P, X p n := by
    intro n
    simp only [omegaIn, Finset.sum_boole, μ, X, Finset.sum_sub_distrib]
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcomm2 : ∑ p ∈ P, ∑ n ∈ Finset.range (primeProd P), ∑ q ∈ P, X p n * X q n =
      ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.range (primeProd P), X p n * X q n :=
    Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hcomm2]
  have hpair : ∀ p ∈ P, ∀ q ∈ P,
      ∑ n ∈ Finset.range (primeProd P), X p n * X q n =
        if p = q then (primeProd P : ℝ) * (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) else 0 := by
    intro p hp q hq
    have hcnt : ∀ d : ℕ, 0 < d → d ∣ primeProd P →
        ∑ n ∈ Finset.range (primeProd P), (if d ∣ n then (1 : ℝ) else 0) = (primeProd P : ℝ) / d := by
      intro d hd hdvd
      have hcard : ((Finset.range (primeProd P)).filter (fun n => d ∣ n)).card = primeProd P / d := by
        have himg : (Finset.range (primeProd P)).filter (fun n => d ∣ n) =
            (Finset.range (primeProd P / d)).image (fun k => k * d) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hn, ⟨k, rfl⟩⟩; exact ⟨k, (Nat.lt_div_iff_mul_lt' hdvd _).mpr hn, mul_comm k d⟩
          · rintro ⟨k, hk, rfl⟩; exact ⟨by rw [mul_comm]; exact (Nat.lt_div_iff_mul_lt' hdvd _).mp hk, ⟨k, mul_comm k d⟩⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab),
          Finset.card_range]
      rw [Finset.sum_boole, hcard]
      have hmul : ((primeProd P / d : ℕ) : ℝ) * (d : ℝ) = (primeProd P : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd
      field_simp [hdr.ne']; linarith
    have hp_dvd : p ∣ primeProd P := Finset.dvd_prod_of_mem id hp
    have hq_dvd : q ∣ primeProd P := Finset.dvd_prod_of_mem id hq
    have hp_pos : 0 < p := (hP p hp).pos
    have hq_pos : 0 < q := (hP q hq).pos
    have hexpand : ∀ n, X p n * X q n =
        (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) -
        (1 / (q : ℝ)) * (if p ∣ n then (1 : ℝ) else 0) -
        (1 / (p : ℝ)) * (if q ∣ n then (1 : ℝ) else 0) +
        (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
      intro n; simp only [X]
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [hpn, hqn] <;> ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcnt p hp_pos hp_dvd, hcnt q hq_pos hq_dvd]
    split_ifs with heq
    · subst heq
      have : ∀ n, (if p ∣ n ∧ p ∣ n then (1 : ℝ) else 0) = if p ∣ n then 1 else 0 := fun n => by simp
      simp_rw [this, hcnt p hp_pos hp_dvd]
      ring
    · have hcop : p.Coprime q := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr heq
      have hpq_dvd : p * q ∣ primeProd P := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      have hiff_pq : ∀ n, (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n := fun n =>
        ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
         fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
      have : ∀ n, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) = if p * q ∣ n then 1 else 0 := by
        intro n; simp [hiff_pq n]
      simp_rw [this, hcnt (p * q) (Nat.mul_pos hp_pos hq_pos) hpq_dvd, Nat.cast_mul]
      have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp [hpr, hqr]; ring
  calc ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.range (primeProd P), X p n * X q n
      = ∑ p ∈ P, ∑ q ∈ P, (if p = q then (primeProd P : ℝ) * (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) else 0) :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hpair p hp q hq
    _ = ∑ p ∈ P, (primeProd P : ℝ) * (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => by simp [hp]
    _ ≤ ∑ p ∈ P, (primeProd P : ℝ) * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 : (0 : ℝ) ≤ (primeProd P : ℝ) * (1 / (p : ℝ)) := by positivity
        have hinv : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        have h2 : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
        nlinarith
    _ = (primeProd P : ℝ) * μ := by rw [← Finset.mul_sum]

/-- **Chebyshev tail bound on `omegaIn P`**: for `Δ > 0`,
    `#{n < Q | |ω_P(n) - μ| ≥ Δ} ≤ Q * μ / Δ^2`. -/
theorem card_omegaIn_dev_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ := ∑ p ∈ P, (1 / (p : ℝ))
    (((Finset.range (primeProd P)).filter fun n => Δ ≤ |(omegaIn P n : ℝ) - μ|).card : ℝ) ≤
      (primeProd P : ℝ) * μ / Δ ^ 2 := by
  intro μ
  rw [le_div_iff₀ (by positivity)]
  calc (((Finset.range (primeProd P)).filter fun n => Δ ≤ |(omegaIn P n : ℝ) - μ|).card : ℝ) * Δ ^ 2
      = ∑ _n ∈ (Finset.range (primeProd P)).filter (fun n => Δ ≤ |(omegaIn P n : ℝ) - μ|), Δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Finset.range (primeProd P)).filter (fun n => Δ ≤ |(omegaIn P n : ℝ) - μ|),
          ((omegaIn P n : ℝ) - μ) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hle : Δ ≤ |(omegaIn P n : ℝ) - μ| := (Finset.mem_filter.mp hn).2
        have hsq : Δ ^ 2 ≤ |(omegaIn P n : ℝ) - μ| ^ 2 := pow_le_pow_left₀ hΔ.le hle 2
        simpa [sq_abs] using hsq
    _ ≤ ∑ n ∈ Finset.range (primeProd P), ((omegaIn P n : ℝ) - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ (primeProd P : ℝ) * μ := sum_omegaIn_sub_mean_sq_le hP

/-- **Conditioned CRT Multiplicative Expectation** (valid for arbitrary, possibly non-squarefree `d ≥ 1`):
    given a finite set of primes `P` containing every prime factor of `d`, let
    `M = d * primeProd (P \ d.primeFactors)`. Then `d ∣ M`, every `p ∈ P` divides `M`, and
    `∑ n ∈ range M, (if d ∣ n then ∏ p ∈ P, (if p ∣ n then f p else 1) else 0)
       = M * ((∏ p ∈ d.primeFactors, f p) / d) * ∏ p ∈ P \ d.primeFactors, (1 + (f p - 1) / p)`. -/
theorem sum_prod_dvd_of_dvd_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : 0 < d) (hdP : d.primeFactors ⊆ P) (f : ℕ → ℝ) :
    let P' := P \ d.primeFactors
    let M := d * primeProd P'
    ∑ n ∈ Finset.range M, (if d ∣ n then ∏ p ∈ P, (if p ∣ n then f p else 1) else 0) =
      (M : ℝ) * ((∏ p ∈ d.primeFactors, f p) / (d : ℝ)) *
        ∏ p ∈ P', (1 + (f p - 1) / (p : ℝ)) := by
  classical
  intro P' M
  have hP' : ∀ p ∈ P', p.Prime := fun p hp => hP p (Finset.sdiff_subset hp)
  have hcop : d.Coprime (primeProd P') := by
    unfold primeProd
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hprime : p.Prime := hP' p hp
    have hnot : p ∉ d.primeFactors := (Finset.mem_sdiff.mp hp).2
    have hndvd : ¬ p ∣ d := fun hdvd =>
      hnot (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hd.ne'⟩)
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  have hpart : P = d.primeFactors ∪ P' := (Finset.union_sdiff_of_subset hdP).symm
  have hdisj : Disjoint d.primeFactors P' := Finset.disjoint_sdiff
  have hsplit_n : ∀ n,
      (if d ∣ n then ∏ p ∈ P, (if p ∣ n then f p else 1) else 0) =
        (if d ∣ n then ∏ p ∈ d.primeFactors, f p else 0) *
          (∏ p ∈ P', if p ∣ n then f p else 1) := by
    intro n
    by_cases hdn : d ∣ n
    · simp only [hdn, ↓reduceIte]
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpn : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans hdn
      simp [hpn]
    · simp [hdn]
  simp_rw [hsplit_n]
  have hf1 : ∀ a b, a ≡ b [MOD d] →
      (if d ∣ a then ∏ p ∈ d.primeFactors, f p else 0) =
      (if d ∣ b then ∏ p ∈ d.primeFactors, f p else 0) := by
    intro a b hab
    have hiff : d ∣ a ↔ d ∣ b := Nat.ModEq.dvd_iff hab dvd_rfl
    simp [hiff]
  have hf2 : ∀ a b, a ≡ b [MOD primeProd P'] →
      (∏ p ∈ P', if p ∣ a then f p else 1) = (∏ p ∈ P', if p ∣ b then f p else 1) := by
    intro a b hab
    refine Finset.prod_congr rfl fun p hp => ?_
    have hiff : p ∣ a ↔ p ∣ b := Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id hp)
    simp [hiff]
  rw [sum_range_mul_of_coprime hd (primeProd_pos hP') hcop _ _ hf1 hf2, sum_prod_dvd_eq hP' f]
  have hsum_d : ∑ a ∈ Finset.range d, (if d ∣ a then ∏ p ∈ d.primeFactors, f p else 0) =
      ∏ p ∈ d.primeFactors, f p := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a ha ha0
      have had : a < d := Finset.mem_range.mp ha
      simp [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) had]
    · intro h0; exact absurd (Finset.mem_range.mpr hd) h0
  rw [hsum_d]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [M, Nat.cast_mul]
  field_simp [hd_pos.ne']

end Erdos697.ProbCRT
