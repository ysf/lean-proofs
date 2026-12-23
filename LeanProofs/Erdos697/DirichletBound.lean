/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib
public import LeanProofs.Erdos697.Mertens

/-!
# Elementary Upper Bound on `∑_{p ∈ (m², x]} Re(χ(p)) / p`

Zero-PNT, zero-Siegel-Walfisz proof that for every modulus `m ≥ 2`, every non-principal
Dirichlet character `χ : DirichletCharacter ℂ m` (`χ ≠ 1`), and every `x ≥ 3`:

1. `norm_partialSum_le`: `‖∑ n ∈ Icc 1 N, χ n‖ ≤ m` (full period sums vanish).
2. `norm_LSeries_le_log_add`: `‖LSeries ↗χ (σ : ℂ)‖ ≤ Real.log m + 4` for all real `σ > 1`
   (pure finite Abel summation, zero integrals!).
3. `sum_re_chi_div_prime_le`: combining `DirichletCharacter.LSeries_eulerProduct_exp_log` with
   `σ = 1 + 1 / log x` yields
   `∑ p ∈ (Ioc (m ^ 2) x).filter Nat.Prime, (χ p).re / p ≤ 2 * Real.log (Real.log m) + 40`.
-/

@[expose] public section

open Finset Real Complex
open scoped BigOperators

namespace Erdos697.DirichletBound

/-- For any non-principal Dirichlet character `χ : DirichletCharacter ℂ m` (`m ≥ 1`),
    every full period sum vanishes: `∑ k ∈ range m, χ (a + k) = 0`. -/
lemma sum_period_eq_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ Finset.range m, χ ((a + k : ℕ) : ZMod m) = 0 := by
  have hbij : ∑ k ∈ Finset.range m, χ ((a + k : ℕ) : ZMod m) = ∑ x : ZMod m, χ x := by
    refine Finset.sum_bij (fun k _ => ((a + k : ℕ) : ZMod m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < m := Finset.mem_range.mp hk₁
      have h2 : k₂ < m := Finset.mem_range.mp hk₂
      have hcast : ((k₁ : ℕ) : ZMod m) = ((k₂ : ℕ) : ZMod m) := by
        push_cast at heq
        exact add_left_cancel heq
      have hmod := (ZMod.natCast_eq_natCast_iff k₁ k₂ m).mp hcast
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hmod
    · intro x _
      let k := (x - (a : ZMod m)).val
      refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · intro _ _; rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- Every partial sum of a non-principal Dirichlet character modulo `m` has norm `≤ m`. -/
theorem norm_partialSum_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m)‖ ≤ (m : ℝ) := by
  have hm_pos : 0 < m := NeZero.pos m
  set q := N / m
  set r := N % m
  have hN : q * m + r = N := by simpa [mul_comm] using Nat.div_add_mod N m
  have hsplit : ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) =
      (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range m, χ ((1 + j * m + k : ℕ) : ZMod m)) +
      ∑ k ∈ Finset.range r, χ ((1 + q * m + k : ℕ) : ZMod m) := by
    have hind : ∀ t : ℕ,
        ∑ n ∈ Finset.Icc 1 (t * m), χ (n : ZMod m) =
          ∑ j ∈ Finset.range t, ∑ k ∈ Finset.range m, χ ((1 + j * m + k : ℕ) : ZMod m) := by
      intro t
      induction t with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsm : (s + 1) * m = s * m + m := by ring
        have hpart : Finset.Icc 1 ((s + 1) * m) =
            Finset.Icc 1 (s * m) ∪ Finset.Icc (s * m + 1) ((s + 1) * m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (s * m)) (Finset.Icc (s * m + 1) ((s + 1) * m)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun n _ => n - (s * m + 1)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk
          refine ⟨1 + s * m + k, ?_, by omega⟩
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          congr 2; omega
    have hpart : Finset.Icc 1 N =
        Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) (q * m + r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) (q * m + r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hpart, Finset.sum_union hdisj, hind q]
    congr 1
    refine Finset.sum_bij (fun n _ => n - (q * m + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk
      refine ⟨1 + q * m + k, ?_, by omega⟩
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      congr 2; omega
  rw [hsplit]
  have hzero : ∑ j ∈ Finset.range q, ∑ k ∈ Finset.range m, χ ((1 + j * m + k : ℕ) : ZMod m) = 0 :=
    Finset.sum_eq_zero fun j _ => sum_period_eq_zero hχ (1 + j * m)
  rw [hzero, zero_add]
  calc ‖∑ k ∈ Finset.range r, χ ((1 + q * m + k : ℕ) : ZMod m)‖
      ≤ ∑ k ∈ Finset.range r, ‖χ ((1 + q * m + k : ℕ) : ZMod m)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = (r : ℝ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le

/-- Elementary harmonic bound: `∑ n ∈ Icc 1 m, 1 / (n : ℝ) ≤ Real.log m + 1` for `m ≥ 1`. -/
lemma sum_inv_Icc_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (1 / (n : ℝ)) ≤ Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Elementary upper bound `‖LSeries ↗χ (σ : ℂ)‖ ≤ Real.log m + 4` for every non-principal
    Dirichlet character `χ ≠ 1` modulo `m ≥ 1` and every real `σ > 1`. -/
theorem norm_LSeries_le_log_add {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ‖LSeries (fun n => χ n) (σ : ℂ)‖ ≤ Real.log m + 4 := by
  have hm1 : 1 ≤ m := NeZero.pos m
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum : Summable (fun n : ℕ => LSeries.term (fun n => χ n) (σ : ℂ) n) := by
    have hrpow : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
    refine Summable.of_norm_bounded hrpow fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero, norm_zero]
      positivity
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Complex.norm_natCast_cpow_of_pos hn_pos, Complex.ofReal_re]
      calc ‖χ (n : ZMod m)‖ / (n : ℝ) ^ σ ≤ 1 / (n : ℝ) ^ σ :=
            div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = ((n : ℝ) ^ σ)⁻¹ := one_div _
  have htend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), LSeries.term (fun n => χ n) (σ : ℂ) n)
      Filter.atTop (nhds (LSeries (fun n => χ n) (σ : ℂ))) := by
    have := hsum.hasSum.tendsto_sum_nat
    exact this.comp (Filter.tendsto_add_atTop_nat 1)
  have hbound : ∀ N : ℕ, m ≤ N →
      ‖∑ n ∈ Finset.range (N + 1), LSeries.term (fun n => χ n) (σ : ℂ) n‖ ≤ Real.log m + 4 := by
    intro N hN
    -- Split `range (N + 1)` into `0`, `Icc 1 m`, and `Icc (m + 1) N`.
    have hsplit : ∑ n ∈ Finset.range (N + 1), LSeries.term (fun n => χ n) (σ : ℂ) n =
        (∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))) +
        (∑ n ∈ Finset.Icc (m + 1) N, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))) := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      have hpart : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      congr 1 <;> refine Finset.sum_congr rfl fun n hn => ?_
      · have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp only [LSeries.term, hn0, ↓reduceIte, div_eq_mul_inv]
        congr 1
        rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      · have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp only [LSeries.term, hn0, ↓reduceIte, div_eq_mul_inv]
        congr 1
        rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hsplit]
    have h1 : ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ Real.log m + 1 := by
      calc ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))‖
          ≤ ∑ n ∈ Finset.Icc 1 m, ‖χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 m, (1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            have hchi := DirichletCharacter.norm_le_one χ (n : ZMod m)
            have hrp : (n : ℝ) ^ (-σ) ≤ 1 / (n : ℝ) := by
              rw [one_div, ← Real.rpow_neg_one (n : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
            nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ n) (-σ)]
        _ ≤ Real.log m + 1 := sum_inv_Icc_le_log_add_one m hm1
    -- Tail `Icc (m + 1) N` via Abel summation with `S(k) = ∑_{j=1}^k χ(j)`, `‖S(k)‖ ≤ m`!
    let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Icc 1 k, χ (j : ZMod m)
    have hS_norm : ∀ k, ‖S k‖ ≤ (m : ℝ) := fun k => norm_partialSum_le hχ k
    have h2 : ‖∑ n ∈ Finset.Icc (m + 1) N, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ 3 := by
      rcases eq_or_lt_of_le hN with rfl | hlt
      · simp
      · have hsbp : ∑ n ∈ Finset.Icc (m + 1) N, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ)) =
            S N * Complex.ofReal ((N : ℝ) ^ (-σ)) - S m * Complex.ofReal (((m + 1 : ℕ) : ℝ) ^ (-σ)) +
            ∑ k ∈ Finset.Icc (m + 1) (N - 1),
              S k * Complex.ofReal ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
          have hind : ∀ t : ℕ, m + 1 ≤ t →
              ∑ n ∈ Finset.Icc (m + 1) t, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ)) =
                S t * Complex.ofReal ((t : ℝ) ^ (-σ)) - S m * Complex.ofReal (((m + 1 : ℕ) : ℝ) ^ (-σ)) +
                ∑ k ∈ Finset.Icc (m + 1) (t - 1),
                  S k * Complex.ofReal ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base =>
              have hSstep : S (m + 1) - S m = χ ((m + 1 : ℕ) : ZMod m) := by
                simp only [S, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]; ring
              simp only [Finset.Icc_self, Finset.sum_singleton]
              have hemp : Finset.Icc (m + 1) (m + 1 - 1) = ∅ := by
                ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, add_zero, ← sub_mul, hSstep]
            | succ j hj ih =>
              rw [Finset.sum_Icc_succ_top (by omega), ih]
              have hj1 : j + 1 - 1 = j := by omega
              have hjsplit : Finset.Icc (m + 1) j = insert j (Finset.Icc (m + 1) (j - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hjnot : j ∉ Finset.Icc (m + 1) (j - 1) := by
                simp only [Finset.mem_Icc]; omega
              rw [hj1, hjsplit, Finset.sum_insert hjnot]
              have hSstep : S (j + 1) - S j = χ ((j + 1 : ℕ) : ZMod m) := by
                simp only [S, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]; ring
              simp only [Complex.ofReal_sub]
              linear_combination -hSstep * Complex.ofReal (((j + 1 : ℕ) : ℝ) ^ (-σ))
          exact hind N (by omega)
        rw [hsbp]
        have hm_rpow : (m : ℝ) * ((m : ℝ) ^ (-σ)) ≤ 1 := by
          have h1 : (m : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
          rw [Real.rpow_neg_one] at h1
          have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
          calc (m : ℝ) * (m : ℝ) ^ (-σ) ≤ (m : ℝ) * (m : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left h1 hmp.le
            _ = 1 := mul_inv_cancel₀ hmp.ne'
        have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (b : ℝ) ^ (-σ) ≤ (a : ℝ) ^ (-σ) := by
          intro a b ha hab
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
          have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
          rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos σ)
            (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hab) (by linarith))
        have hN_le : (N : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-σ) := hmono m N hm1 hN
        have hm1_le : ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-σ) := hmono m (m + 1) hm1 (by omega)
        have ht1 : ‖S N * Complex.ofReal ((N : ℝ) ^ (-σ))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
          calc ‖S N‖ * (N : ℝ) ^ (-σ) ≤ (m : ℝ) * (m : ℝ) ^ (-σ) :=
                mul_le_mul (hS_norm N) hN_le (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg m)
            _ ≤ 1 := hm_rpow
        have ht2 : ‖S m * Complex.ofReal (((m + 1 : ℕ) : ℝ) ^ (-σ))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          calc ‖S m‖ * ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ (m : ℝ) * (m : ℝ) ^ (-σ) :=
                mul_le_mul (hS_norm m) hm1_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg m)
            _ ≤ 1 := hm_rpow
        have ht3 : ‖∑ k ∈ Finset.Icc (m + 1) (N - 1),
            S k * Complex.ofReal ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ))‖ ≤ 1 := by
          calc _ ≤ ∑ k ∈ Finset.Icc (m + 1) (N - 1),
                ‖S k * Complex.ofReal ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ))‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Icc (m + 1) (N - 1),
                (m : ℝ) * ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
                have hdiff_nn : 0 ≤ (k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ) :=
                  sub_nonneg.mpr (hmono k (k + 1) hk1 (by omega))
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
                exact mul_le_mul_of_nonneg_right (hS_norm k) hdiff_nn
            _ = (m : ℝ) * ∑ k ∈ Finset.Icc (m + 1) (N - 1),
                ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by rw [← Finset.mul_sum]
            _ ≤ (m : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (-σ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
                rcases lt_or_ge (N - 1) (m + 1) with hlt' | hge'
                · rw [Finset.Icc_eq_empty_of_lt hlt', Finset.sum_empty]
                  exact Real.rpow_nonneg (Nat.cast_nonneg _) _
                · have htel : ∀ t : ℕ, m + 1 ≤ t →
                      ∑ k ∈ Finset.Icc (m + 1) t, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) =
                        ((m + 1 : ℕ) : ℝ) ^ (-σ) - ((t + 1 : ℕ) : ℝ) ^ (-σ) := by
                    intro t ht
                    induction t, ht using Nat.le_induction with
                    | base => simp
                    | succ j hj ih =>
                      rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
                  rw [htel (N - 1) hge']
                  have : 0 ≤ ((N - 1 + 1 : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
                  linarith
            _ ≤ (m : ℝ) * (m : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_left hm1_le (Nat.cast_nonneg m)
            _ ≤ 1 := hm_rpow
        have htri1 := norm_add_le (S N * Complex.ofReal ((N : ℝ) ^ (-σ)) - S m * Complex.ofReal (((m + 1 : ℕ) : ℝ) ^ (-σ)))
          (∑ k ∈ Finset.Icc (m + 1) (N - 1),
            S k * Complex.ofReal ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)))
        have htri2 := norm_sub_le (S N * Complex.ofReal ((N : ℝ) ^ (-σ))) (S m * Complex.ofReal (((m + 1 : ℕ) : ℝ) ^ (-σ)))
        linarith
    have htri := norm_add_le
      (∑ n ∈ Finset.Icc 1 m, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ)))
      (∑ n ∈ Finset.Icc (m + 1) N, χ (n : ZMod m) * Complex.ofReal ((n : ℝ) ^ (-σ)))
    linarith
  exact le_of_tendsto htend.norm (Filter.eventually_atTop.mpr ⟨m, hbound⟩)

end Erdos697.DirichletBound
