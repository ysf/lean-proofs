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

private lemma rpow_neg_le_one_div {p : ℕ} {σ : ℝ} (hp : (1 : ℝ) ≤ p) (hσ : 1 < σ) :
    (p : ℝ) ^ (-σ) ≤ 1 / (p : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

private lemma one_le_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : (1 : ℝ) ≤ Real.log k := by
  have h3e : Real.exp 1 ≤ (k : ℝ) := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3e

/-- Elementary complex inequality: for any `z : ℂ` with `‖z‖ < 1`,
    `Real.exp (z.re - ‖z‖ ^ 2 / 2) ≤ ‖(1 - z)⁻¹‖`. -/
lemma exp_re_sub_norm_sq_div_two_le_norm_inv_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    Real.exp (z.re - ‖z‖ ^ 2 / 2) ≤ ‖(1 - z)⁻¹‖ := by
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr fun h0 => by
    have : z = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hz; linarith
  -- `‖1 - z‖^2 = 1 - 2 * z.re + ‖z‖^2 ≤ exp (-2 * z.re + ‖z‖^2)`.
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hexp_sq : ‖(1 : ℂ) - z‖ ^ 2 ≤ (Real.exp (-z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-z.re + ‖z‖ ^ 2 / 2) = -2 * z.re + ‖z‖ ^ 2 by
      push_cast; ring, hsq]
    linarith [Real.add_one_le_exp (-2 * z.re + ‖z‖ ^ 2)]
  have hnorm_le : ‖(1 : ℂ) - z‖ ≤ Real.exp (-z.re + ‖z‖ ^ 2 / 2) := by
    nlinarith [Real.exp_pos (-z.re + ‖z‖ ^ 2 / 2)]
  rw [norm_inv, show z.re - ‖z‖ ^ 2 / 2 = -(-z.re + ‖z‖ ^ 2 / 2) by ring, Real.exp_neg]
  exact inv_anti₀ hnorm_pos hnorm_le

/-- Finite prime-square reciprocal sum bound: `∑ p ∈ primesBelow N, 1 / (2 * p^2) ≤ 1`. -/
lemma sum_primesBelow_inv_two_sq_le (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / (2 * (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : Nat.primesBelow N ⊆ Finset.Icc 2 (max N 2) := fun p hp => by
    have ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, hlt.le.trans (le_max_left N 2)⟩
  have htel : ∀ t : ℕ, 2 ≤ t →
      ∑ k ∈ Finset.Icc 2 t, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (t : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih,
        show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) by push_cast; ring]
      ring
  calc ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / (2 * (p : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 : ℝ) / (2 * (k : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc 2 (max N 2), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) by
          field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    _ = 1 - 1 / ((max N 2 : ℕ) : ℝ) := htel (max N 2) (le_max_right N 2)
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((max N 2 : ℕ) : ℝ) by positivity]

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
  have abs_re_chi_le_one : ∀ p : ℕ, |(χ (p : ZMod m)).re| ≤ 1 := fun p =>
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  -- Step 1: Take norms in Mathlib's finite Euler product theorem at `s = (σ : ℂ)`.
  have heuler := (DirichletCharacter.LSeries_eulerProduct χ hs_re).norm
  have hLbound : ‖LSeries (fun n => χ n) (σ : ℂ)‖ ≤ Real.log m + 4 :=
    DirichletBound.norm_LSeries_le_log_add hχ hσ
  have hterm_eq : ∀ p : ℕ, p.Prime →
      (χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))).re = (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) ∧
      ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ (p : ℝ) ^ (-σ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hcpow : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
    rw [hcpow]
    refine ⟨by simp [Complex.mul_re], ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (DirichletCharacter.norm_le_one χ _)
  -- Step 2: Uniform lower bound on `‖∏ p ∈ primesBelow N, (1 - χ p * p^{-σ})⁻¹‖` for all `N > x`.
  have hprod_ge : ∀ N : ℕ, x + 1 ≤ N →
      Real.exp ((∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) -
        (Real.log (Real.log m) + 84)) ≤
      ‖∏ p ∈ Nat.primesBelow N, (1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
    intro N hN
    rw [norm_prod]
    -- Each Euler factor satisfies `exp (Re(χ p) * p^{-σ} - 1 / (2 p^2)) ≤ ‖(1 - χ p * p^{-σ})⁻¹‖`.
    have hstep_p : ∀ p ∈ Nat.primesBelow N,
        Real.exp ((χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) - 1 / (2 * (p : ℝ) ^ 2)) ≤
          ‖(1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
      intro p hp
      have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hte := hterm_eq p hpr
      have hle1 : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / (p : ℝ) :=
        hte.2.trans (rpow_neg_le_one_div (by linarith) hσ)
      have hz_lt1 : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hsq_le : ‖χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))‖ ^ 2 / 2 ≤ 1 / (2 * (p : ℝ) ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle1 2
        have : (1 / (p : ℝ)) ^ 2 / 2 = 1 / (2 * (p : ℝ) ^ 2) := by ring
        linarith
      refine le_trans (Real.exp_le_exp.mpr ?_)
        (exp_re_sub_norm_sq_div_two_le_norm_inv_one_sub hz_lt1)
      rw [hte.1]; linarith
    have hprod_exp : Real.exp (∑ p ∈ Nat.primesBelow N,
          ((χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) - 1 / (2 * (p : ℝ) ^ 2))) ≤
        ∏ p ∈ Nat.primesBelow N, ‖(1 - χ p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
      rw [Real.exp_sum]
      exact Mertens.prod_le_prod_real _ _ _ (fun _ _ => (Real.exp_pos _).le) hstep_p
    refine le_trans (Real.exp_le_exp.mpr ?_) hprod_exp
    rw [Finset.sum_sub_distrib]
    have hsq_sum := sum_primesBelow_inv_two_sq_le N
    -- Partition `primesBelow N` into `p ≤ m²`, `m² < p ≤ x`, and `x < p < N`.
    have hpb_eq : Nat.primesBelow N =
        ((Finset.Icc 1 (m ^ 2)).filter Nat.Prime) ∪
        ((Finset.Ioc (m ^ 2) x).filter Nat.Prime) ∪
        ((Finset.Ioc x (N - 1)).filter Nat.Prime) := by
      ext p
      simp only [Nat.mem_primesBelow, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨hpN, hpr⟩
        have := hpr.one_le
        by_cases h1 : p ≤ m ^ 2
        · exact Or.inl (Or.inl ⟨⟨by omega, h1⟩, hpr⟩)
        · by_cases h2 : p ≤ x
          · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, hpr⟩)
          · exact Or.inr ⟨⟨by omega, by omega⟩, hpr⟩
      · rintro ((⟨⟨_, _⟩, hpr⟩ | ⟨⟨_, _⟩, hpr⟩) | ⟨⟨_, _⟩, hpr⟩) <;> exact ⟨by omega, hpr⟩
    have hd12 : Disjoint ((Finset.Icc 1 (m ^ 2)).filter Nat.Prime)
        ((Finset.Ioc (m ^ 2) x).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hd123 : Disjoint (((Finset.Icc 1 (m ^ 2)).filter Nat.Prime) ∪
        ((Finset.Ioc (m ^ 2) x).filter Nat.Prime))
        ((Finset.Ioc x (N - 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hsplit : ∑ p ∈ Nat.primesBelow N, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) =
        (∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)) +
        (∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)) +
        (∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)) := by
      rw [hpb_eq, Finset.sum_union hd123, Finset.sum_union hd12]
    -- Part 1 (`p ≤ m²`): `|∑ Re(χ p) p^{-σ}| ≤ ∑_{p ≤ m²} 1/p ≤ log(log m) + 21`.
    have hpart1 : -(Real.log (Real.log m) + 21) ≤
        ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hle : |∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| ≤
          ∑ p ∈ (Finset.Icc 1 (m ^ 2)).filter Nat.Prime, (1 / (p : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p hp => by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (abs_re_chi_le_one p)).trans
            (rpow_neg_le_one_div hp1 hσ)
      have hmert := (abs_le.mp (Mertens.abs_sum_primesLE_inv_sub_log_log_le (m ^ 2) hm2_ge3)).2
      have hll : Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) ≤ Real.log (Real.log m) + 1 := by
        have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        rw [Nat.cast_pow, Real.log_pow, show ((2 : ℕ) : ℝ) * Real.log m = 2 * Real.log m by norm_num,
          Real.log_mul (by norm_num) hlogm_pos.ne']
        linarith [Mertens.log2_lt_one]
      linarith [(abs_le.mp hle).1]
    -- Part 3 (`x < p < N`): `|∑ Re(χ p) p^{-σ}| ≤ ∑_{p ∈ (x, N-1]} p^{-σ} ≤ 50`.
    have hpart3 : -(50 : ℝ) ≤
        ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hle : |∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)| ≤
          ∑ p ∈ (Finset.Ioc x (N - 1)).filter Nat.Prime, (p : ℝ) ^ (-σ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p _ => by
          have hrp_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
          rw [abs_mul, abs_of_nonneg hrp_nn]
          exact mul_le_of_le_one_left hrp_nn (abs_re_chi_le_one p)
      linarith [(abs_le.mp hle).1, Mertens.sum_primes_Ioc_rpow_le hx3 (N - 1)]
    -- Part 2 (`m² < p ≤ x`): `1/p - p^{-σ} ≤ log p / (p * log x)`, summing to `≤ (log x + 10) / log x ≤ 12`.
    have hpart2 : (∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) - 12 ≤
        ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ) := by
      have hdiff : ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime,
            ((χ (p : ZMod m)).re / (p : ℝ) - (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)) ≤ 12 := by
        calc _ ≤ ∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (Real.log p / (p : ℝ)) / Real.log x := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
              have hp_pos : (0 : ℝ) < p := by linarith
              have hnonneg : 0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-σ) :=
                sub_nonneg.mpr (rpow_neg_le_one_div hp1 hσ)
              have hre : (χ (p : ZMod m)).re ≤ 1 := (abs_le.mp (abs_re_chi_le_one p)).2
              have hrp : (p : ℝ) ^ (-σ) = (1 / (p : ℝ)) * Real.exp (-(Real.log p / Real.log x)) := by
                rw [show -σ = (-1 : ℝ) + -(1 / Real.log x) by simp [σ]; ring,
                  Real.rpow_add hp_pos, Real.rpow_neg_one, Real.rpow_def_of_pos hp_pos,
                  show Real.log (p : ℝ) * -(1 / Real.log (x : ℝ)) =
                    -(Real.log (p : ℝ) / Real.log (x : ℝ)) by ring, one_div]
              have h1m : 1 - Real.exp (-(Real.log p / Real.log x)) ≤ Real.log p / Real.log x := by
                linarith [Real.add_one_le_exp (-(Real.log p / Real.log x))]
              calc (χ (p : ZMod m)).re / (p : ℝ) - (χ (p : ZMod m)).re * (p : ℝ) ^ (-σ)
                  = (χ (p : ZMod m)).re * (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) := by ring
                _ ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-σ) := mul_le_of_le_one_left hnonneg hre
                _ = (1 / (p : ℝ)) * (1 - Real.exp (-(Real.log p / Real.log x))) := by rw [hrp]; ring
                _ ≤ (1 / (p : ℝ)) * (Real.log p / Real.log x) :=
                    mul_le_mul_of_nonneg_left h1m (by positivity)
                _ = (Real.log p / (p : ℝ)) / Real.log x := by ring
          _ = (∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log x := by
              rw [← Finset.sum_div]
          _ ≤ (∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log p / (p : ℝ)) / Real.log x := by
              refine div_le_div_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_) hlogx_pos.le
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
                exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
              · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
                exact div_nonneg (Real.log_nonneg hp1) (by positivity)
          _ ≤ (Real.log x + 10) / Real.log x := by
              have hm1 := (abs_le.mp (Mertens.abs_sum_primesLE_log_div_sub_log_le x (by omega))).2
              exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
          _ ≤ 12 := by
              rw [div_le_iff₀ hlogx_pos]
              linarith [one_le_log_of_three_le hx3]
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    linarith [hsplit, hpart1, hpart2, hpart3, hsq_sum]
  -- Step 3: Pass to the limit `N → ∞` and apply `Real.log`.
  have hexp_bound : Real.exp ((∑ p ∈ (Finset.Ioc (m ^ 2) x).filter Nat.Prime, (χ (p : ZMod m)).re / (p : ℝ)) -
        (Real.log (Real.log m) + 84)) ≤ Real.log m + 4 :=
    (ge_of_tendsto heuler (Filter.eventually_atTop.mpr ⟨x + 1, hprod_ge⟩)).trans hLbound
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log m := one_le_log_of_three_le hm
  have hlog_add4 : Real.log (Real.log m + 4) ≤ Real.log (Real.log m) + 6 := by
    have h2 : Real.log (Real.log m + 4) ≤ Real.log (5 * Real.log m) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
  have hfinal := Real.log_le_log (Real.exp_pos _) hexp_bound
  rw [Real.log_exp] at hfinal
  linarith

end Erdos697.EulerPrimeSum
