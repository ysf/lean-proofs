/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib
public import LeanProofs.Erdos697.Mertens
public import LeanProofs.Erdos697.DirichletBound

/-!
# Elementary Upper Bound on `∑_{p ∈ (m², x]} Re(χ(p)) / p` via Euler Product

Combines `DirichletCharacter.LSeries_eulerProduct` (taking norms of finite Euler products,
requiring ZERO complex logarithms and ZERO non-vanishing theorems!) with
`DirichletBound.norm_LSeries_le_log_add` and `Mertens` to prove:

For every `m ≥ 3`, every non-principal `χ : DirichletCharacter ℂ m` (`χ ≠ 1`), and every `x ≥ m ^ 2`:
  `∑ p ∈ (Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / p ≤ 2 * log (log m) + 90`.
-/

@[expose] public section

open Finset Real Complex
open scoped BigOperators

namespace Erdos697.EulerPrimeSum

/-- Elementary complex inequality: for any `z : ℂ` with `‖z‖ < 1`,
    `Real.exp (z.re - ‖z‖ ^ 2 / 2) ≤ ‖(1 - z)⁻¹‖`. -/
lemma exp_re_sub_norm_sq_div_two_le_norm_inv_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    Real.exp (z.re - ‖z‖ ^ 2 / 2) ≤ ‖(1 - z)⁻¹‖ := by
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have hzeq : z = 1 := sub_eq_zero.mp h0 |>.symm
    rw [hzeq, norm_one] at hz
    linarith
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr h1z_ne
  -- Compute `‖1 - z‖^2 = 1 - 2 * z.re + ‖z‖^2 ≤ exp (-2 * z.re + ‖z‖^2)`.
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hexp_sq : ‖(1 : ℂ) - z‖ ^ 2 ≤ (Real.exp (-z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (-z.re + ‖z‖ ^ 2 / 2) = -2 * z.re + ‖z‖ ^ 2 := by push_cast; ring
    rw [h2, hsq]
    linarith [Real.add_one_le_exp (-2 * z.re + ‖z‖ ^ 2)]
  have hnorm_le : ‖(1 : ℂ) - z‖ ≤ Real.exp (-z.re + ‖z‖ ^ 2 / 2) := by
    nlinarith [Real.exp_pos (-z.re + ‖z‖ ^ 2 / 2)]
  rw [norm_inv]
  have hinv := inv_anti₀ hnorm_pos hnorm_le
  rw [← Real.exp_neg] at hinv
  have hneg : -(-z.re + ‖z‖ ^ 2 / 2) = z.re - ‖z‖ ^ 2 / 2 := by ring
  rwa [hneg] at hinv

/-- Finite prime-square reciprocal sum bound: `∑ p ∈ primesBelow N, 1 / (2 * p^2) ≤ 1`. -/
lemma sum_primesBelow_inv_two_sq_le (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / (2 * (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : Nat.primesBelow N ⊆ Finset.Icc 2 (max N 2) := by
    intro p hp
    have hlt : p < N := (Nat.mem_primesBelow.mp hp).1
    have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, le_trans hlt.le (le_max_left N 2)⟩
  have h1 : ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / (2 * (p : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 2 (max N 2), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 : ℝ) / (2 * (k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
            field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htel : ∀ t : ℕ, 2 ≤ t →
      ∑ k ∈ Finset.Icc 2 t, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (t : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [this]; ring
  rw [htel (max N 2) (le_max_right N 2)] at h1
  have : 0 ≤ 1 / ((max N 2 : ℕ) : ℝ) := by positivity
  linarith

/-- **Main Elementary Character Prime-Sum Bound**:
    For every modulus `m ≥ 3`, every non-principal `χ : DirichletCharacter ℂ m` (`χ ≠ 1`),
    and every `x ≥ m ^ 2`:
    `∑ p ∈ (Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ≤ 2 * Real.log (Real.log m) + 90`. -/
theorem sum_re_chi_div_prime_le {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {x : ℕ} (hx : m ^ 2 ≤ x) :
    ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ) ≤
      2 * Real.log (Real.log m) + 90 := by
  have hm2_ge3 : 3 ≤ m ^ 2 := by nlinarith
  have hx3 : 3 ≤ x := hm2_ge3.trans hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  set σ : ℝ := 1 + 1 / Real.log x
  have hσ : 1 < σ := by simp only [σ]; linarith [div_pos one_pos hlogx_pos]
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
  -- Step 1: Take norms in Mathlib's finite Euler product theorem at `s = (σ : ℂ)`.
  have heuler := (DirichletCharacter.LSeries_eulerProduct χ hs_re).norm
  have hLbound : ‖LSeries (fun n => χ n) (σ : ℂ)‖ ≤ Real.log m + 4 :=
    DirichletBound.norm_LSeries_le_log_add hχ hσ
  -- Note `L ↗χ (σ : ℂ) = LSeries (fun n => χ n) (σ : ℂ)` definitionally.
  have hterm_eq : ∀ p : ℕ, p.Prime →
      (χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))).re = (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) ∧
      ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ (p : ℝ) ^ (-σ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hcpow : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
    rw [hcpow]
    constructor
    · simp [Complex.mul_re]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (DirichletCharacter.norm_le_one χ _)
  -- Step 2: Uniform lower bound on `‖∏ p ∈ primesBelow N, (1 - χ p * p^{-σ})⁻¹‖` for all `N > x`.
  have hprod_ge : ∀ N : ℕ, x + 1 ≤ N →
      Real.exp ((∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) -
        (Real.log (Real.log m) + 84)) ≤
      ‖∏ p ∈ Nat.primesBelow N, (1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
    intro N hN
    have hprod_norm : ‖∏ p ∈ Nat.primesBelow N, (1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ =
        ∏ p ∈ Nat.primesBelow N, ‖(1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
      rw [norm_prod]
    rw [hprod_norm]
    -- Each Euler factor satisfies `exp (Re(χ p) * p^{-σ} - 1 / (2 p^2)) ≤ ‖(1 - χ p * p^{-σ})⁻¹‖`.
    have hstep_p : ∀ p ∈ Nat.primesBelow N,
        Real.exp ((χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) - 1 / (2 * (p : ℝ) ^ 2)) ≤
          ‖(1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
      intro p hp
      have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hte := hterm_eq p hpr
      have hz_le_inv : (p : ℝ) ^ (-σ) ≤ 1 / (p : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hz_lt1 : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith [hte.2]
      have h1 := exp_re_sub_norm_sq_div_two_le_norm_inv_one_sub hz_lt1
      have hsq_le : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ^ 2 / 2 ≤ 1 / (2 * (p : ℝ) ^ 2) := by
        have hle1 : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / (p : ℝ) := hte.2.trans hz_le_inv
        have hle2 : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤ (1 / (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle1 2
        have heq : (1 / (p : ℝ)) ^ 2 / 2 = 1 / (2 * (p : ℝ) ^ 2) := by ring
        linarith
      refine le_trans (Real.exp_le_exp.mpr ?_) h1
      rw [hte.1]; linarith
    have hprod_exp : Real.exp (∑ p ∈ Nat.primesBelow N,
          ((χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) - 1 / (2 * (p : ℝ) ^ 2))) ≤
        ∏ p ∈ Nat.primesBelow N, ‖(1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
      rw [Real.exp_sum]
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
      exact hprod_le _ _ _ (fun _ _ => (Real.exp_pos _).le) hstep_p
    refine le_trans (Real.exp_le_exp.mpr ?_) hprod_exp
    rw [Finset.sum_sub_distrib]
    have hsq_sum := sum_primesBelow_inv_two_sq_le N
    -- Partition `primesBelow N` into `p ≤ m²`, `m² < p ≤ x`, and `x < p < N`.
    have hpb_eq : Nat.primesBelow N =
        ((Finset.Icc 1 (m ^ 2)).filter Nat.Prime) ∪
        ((Finset.Ioc (m ^ 2) x).filter Nat.Prime) ∪
        ((Finset.Ioc x (N - 1)).filter Nat.Prime) := by
      ext p
      simp only [Nat.mem_primesBelow, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨hpN, hpr⟩
        have hp1 : 1 ≤ p := hpr.one_le
        by_cases h1 : p ≤ m ^ 2
        · exact Or.inl (Or.inl ⟨⟨hp1, h1⟩, hpr⟩)
        · by_cases h2 : p ≤ x
          · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, hpr⟩)
          · exact Or.inr ⟨⟨by omega, by omega⟩, hpr⟩
      · rintro ((⟨⟨_, h1⟩, hpr⟩ | ⟨⟨_, h2⟩, hpr⟩) | ⟨⟨_, h3⟩, hpr⟩)
        · exact ⟨by omega, hpr⟩
        · exact ⟨by omega, hpr⟩
        · exact ⟨by omega, hpr⟩
    have hd12 : Disjoint ((Finset.Icc 1 (m ^ 2)).filter Nat.Prime) ((Finset.Ioc (m ^ 2) x).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hd123 : Disjoint (((Finset.Icc 1 (m ^ 2)).filter Nat.Prime) ∪ ((Finset.Ioc (m ^ 2) x).filter Nat.Prime))
        ((Finset.Ioc x (N - 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    rw [hpb_eq, Finset.sum_union hd123, Finset.sum_union hd12]
    -- Bound part 1 (`p ≤ m²`): `|∑ Re(χ p) p^{-σ}| ≤ ∑_{p ≤ m²} 1/p ≤ log(log m) + 21`.
    have hpart1 : -(Real.log (Real.log m) + 21) ≤
        ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hle : |∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| ≤
          ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (1 / (p : ℝ)) := by
        calc _ ≤ ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, |(χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (1 / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
              have hre : |(χ (p : ZMod m)).re| ≤ 1 :=
                (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
              have hrp : (p : ℝ) ^ (-σ) ≤ 1 / (p : ℝ) := by
                rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
              nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ p) (-σ)]
      have hmert := (abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le (m ^ 2) hm2_ge3)).2
      have hll : Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) ≤ Real.log (Real.log m) + 1 := by
        rw [Nat.cast_pow, Real.log_pow]
        have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        rw [show ((2 : ℕ) : ℝ) * Real.log m = 2 * Real.log m by norm_num,
          Real.log_mul (by norm_num) hlogm_pos.ne']
        have hlog2 : Real.log 2 < 1 := by
          calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
            _ = 1 := Real.log_exp 1
        linarith
      linarith [(abs_le.mp hle).1]
    -- Bound part 3 (`x < p < N`): `|∑ Re(χ p) p^{-σ}| ≤ ∑_{p ∈ (x, N-1]} p^{-σ} ≤ 50`.
    have hpart3 : -(50 : ℝ) ≤
        ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hle : |∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| ≤
          ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
        calc _ ≤ ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, |(χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hp0 _)]
              have hre : |(χ (p : ZMod m)).re| ≤ 1 :=
                (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
              nlinarith [Real.rpow_nonneg hp0 (-σ)]
      have htail := Mertens.sum_primes_Ioc_rpow_le hx3 (N - 1)
      linarith [(abs_le.mp hle).1]
    -- Compare part 2 (`m² < p ≤ x`): `p^{-σ}` vs `1/p` differs by at most `log p / (p * log x)`,
    -- summing to `≤ (log x + 10) / log x ≤ 12`.
    have hpart2 : (∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) - 12 ≤
        ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hdiff : ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime,
            ((χ (p : ZMod m)).re / (p : ℝ) - (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)) ≤ 12 := by
        calc _ ≤ ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (Real.log p / (p : ℝ)) / Real.log x := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
              have hp_pos : (0 : ℝ) < p := by linarith
              have hfactor : (χ (p : ZMod m)).re / (p : ℝ) - (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) =
                  (χ (p : ZMod m)).re * (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) := by ring
              rw [hfactor]
              have hnonneg : 0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-σ) := by
                have : (p : ℝ) ^ (-σ) ≤ 1 / (p : ℝ) := by
                  rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
                linarith
              have hre : (χ (p : ZMod m)).re ≤ 1 :=
                (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
              have hstep1 : (χ (p : ZMod m)).re * (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) ≤
                  1 / (p : ℝ) - (p : ℝ) ^ (-σ) := by nlinarith
              have hstep2 : 1 / (p : ℝ) - (p : ℝ) ^ (-σ) ≤ (Real.log p / (p : ℝ)) / Real.log x := by
                have hrp : (p : ℝ) ^ (-σ) = (1 / (p : ℝ)) * Real.exp (-(Real.log p / Real.log x)) := by
                  have hexp : Real.log (p : ℝ) * -(1 / Real.log (x : ℝ)) = -(Real.log (p : ℝ) / Real.log (x : ℝ)) := by ring
                  rw [show -σ = (-1 : ℝ) + -(1 / Real.log x) by simp [σ]; ring,
                    Real.rpow_add hp_pos, Real.rpow_neg_one, Real.rpow_def_of_pos hp_pos, hexp, one_div]
                rw [hrp]
                have hexp := Real.add_one_le_exp (-(Real.log p / Real.log x))
                have h1m : 1 - Real.exp (-(Real.log p / Real.log x)) ≤ Real.log p / Real.log x := by linarith
                calc 1 / (p : ℝ) - 1 / (p : ℝ) * Real.exp (-(Real.log p / Real.log x))
                    = (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log p / Real.log x))) := by ring
                  _ ≤ (1 / (p : ℝ)) * (Real.log p / Real.log x) :=
                      mul_le_mul_of_nonneg_left h1m (by positivity)
                  _ = (Real.log p / (p : ℝ)) / Real.log x := by ring
              linarith
          _ = (∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log x := by
              rw [← Finset.sum_div]
          _ ≤ (∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log x := by
              refine div_le_div_of_nonneg_right ?_ hlogx_pos.le
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
                exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
              · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
                exact div_nonneg (Real.log_nonneg hp1) (by positivity)
          _ ≤ (Real.log x + 10) / Real.log x := by
              have hm1 := (abs_le.mp (Mertens.abs_sum_primesLE_log_div_sub_log_le x (by omega))).2
              exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
          _ ≤ 12 := by
              rw [div_le_iff₀ hlogx_pos]
              have hlog3 : (1 : ℝ) ≤ Real.log x := by
                have h3e : Real.exp 1 ≤ (x : ℝ) := by
                  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
                  have h2 : (3 : ℝ) ≤ x := by exact_mod_cast hx3
                  linarith
                calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                  _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) h3e
              linarith
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    rw [hpb_eq] at hsq_sum
    linarith
  -- Step 3: Pass to the limit `N → ∞` and apply `Real.log`!
  have hexp_bound : Real.exp ((∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) -
        (Real.log (Real.log m) + 84)) ≤ Real.log m + 4 := by
    have hlim : Real.exp ((∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) -
          (Real.log (Real.log m) + 84)) ≤ ‖LSeries (fun n => χ n) (σ : ℂ)‖ :=
      ge_of_tendsto heuler (Filter.eventually_atTop.mpr ⟨x + 1, hprod_ge⟩)
    exact hlim.trans hLbound
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log m := by
    have h3e : Real.exp 1 ≤ (m : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 1) h3e
  have hlog_add4 : Real.log (Real.log m + 4) ≤ Real.log (Real.log m) + 6 := by
    have h1 : Real.log m + 4 ≤ 5 * Real.log m := by linarith
    have h2 : Real.log (Real.log m + 4) ≤ Real.log (5 * Real.log m) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    have hlog5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
    linarith
  have hfinal := Real.log_le_log (Real.exp_pos _) hexp_bound
  rw [Real.log_exp] at hfinal
  linarith

end Erdos697.EulerPrimeSum
