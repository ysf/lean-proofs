/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.

Notice on reused statement:
The theorem statement `Erdos1038.erdos_1038.variants.inf_upperBound` is taken verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1038.lean`,
Copyright 2025 The Formal Conjectures Authors), licensed under the Apache License, Version 2.0:
    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib

/-!
# Erdős Problem 1038: Upper Bound on the Infimum (`< 1.835`)

Kernel-verified proof of `Erdos1038.erdos_1038.variants.inf_upperBound`:
the infimum of `volume {x : ℝ | |f.eval x| < 1}` over all non-constant monic real polynomials `f`
whose roots (counted with multiplicity) all lie in `[-1, 1]` is strictly less than `1.835`.

Proof outline (zero-integral, zero-limit explicit 9-Chebyshev construction):
1. **Elementary calculus & certified `Real.log` helpers:** MVT monotonicity/concavity criteria
   and rational Padé-type lower/upper bounds `logLo3`, `logHi3` around `1` combined with
   `2 = (4 / 3) ^ 2 * (9 / 8)`.
2. **Monic shifted Chebyshev polynomials `monicCheb c d`:** Defined directly as the product over
   their `d` explicit Chebyshev roots in `[-1, c] ⊆ [-1, 1]` (making monicity, degree, and root
   localization immediate) and identified via degree/root counting with the 2-step recurrence
   `recCheb c d`. This yields exact evaluation bounds outside `[-1, c]` (via `w + w⁻¹`) and inside
   `[-1, c]` outside an explicit `badSet c d ε` of Lebesgue measure `≤ π * ((c + 1) / 2) * ε`.
3. **Logarithmic potential `U_int`:** A positive integer combination
   `41313 * log |x - 1| + ∑_{j=0}^8 m_j * chebPot c_j x` with 9 nested right endpoints
   `c_0 < ⋯ < c_8` in `(-1, -161 / 200]`. It is antitone on `(-∞, -1]`, concave on each of the
   10 subintervals between `-1, c_0, …, c_8, a` (`a = -1 / 40`), and monotone on `[b, ∞)`
   (`b = 18099 / 10000`).
4. **Rational endpoint certification:** Checking `U_int x ≥ 1 / 2` at the 12 rational breakpoints
   `{-1, c_0, …, c_8, a, b}` certifies `U_int x ≥ 1 / 2` on all of `ℝ \ (a, b)`.
5. **Explicit polynomial witness (`N = 230`, `ε = 1 / 100000`):** The monic degree-`11,500,000`
   polynomial `(X - 1) ^ (41313 * 230) * ∏ j, monicCheb (c_j) (m_j * 230)` satisfies
   `|f.eval x| ≥ (2 / 100000) ^ 9 * exp 115 > 1` outside `(a, b) ∪ ⋃ j, badSet c_j (m_j * 230) ε`,
   giving `volume {x | |f.eval x| < 1} ≤ ENNReal.ofReal (183495 / 100000) < 1.835`.
-/

@[expose] public section

open scoped Real NNReal ENNReal
open MeasureTheory Set

namespace Erdos1038

/-! ### Section 1: Elementary Calculus, Trigonometry, and Certified `Real.log` Helpers -/

private lemma le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hc : ContinuousOn F (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 ≤ F' x) : F p ≤ F q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hlt hc hd
    have h0 : 0 ≤ (F q - F p) / (q - p) := hc_eq ▸ hpos c hc_mem
    have hsub : 0 ≤ F q - F p := (div_nonneg_iff.mp h0).elim
      (fun h => h.1) (fun h => by linarith)
    linarith

private lemma le_max_of_hasDerivAt_second_nonneg {F F' F'' : ℝ → ℝ} {p q : ℝ}
    (hc : ContinuousOn F (Icc p q))
    (hd1 : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hd2 : ∀ x ∈ Ioo p q, HasDerivAt F' (F'' x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 ≤ F'' x)
    {x : ℝ} (hx : x ∈ Icc p q) : F x ≤ max (F p) (F q) := by
  by_contra hlt
  push Not at hlt
  have hFp : F p < F x := lt_of_le_of_lt (le_max_left _ _) hlt
  have hFq : F q < F x := lt_of_le_of_lt (le_max_right _ _) hlt
  have hpx : p < x := lt_of_le_of_ne hx.1 (fun h => by subst h; linarith)
  have hxq : x < q := lt_of_le_of_ne hx.2 (fun h => by subst h; linarith)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope F F' hpx
    (hc.mono (Icc_subset_Icc_right hx.2))
    (fun y hy => hd1 y ⟨hy.1, hy.2.trans hxq⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope F F' hxq
    (hc.mono (Icc_subset_Icc_left hx.1))
    (fun y hy => hd1 y ⟨hpx.trans hy.1, hy.2⟩)
  have hc₁_pos : 0 < F' c₁ := by rw [hslope₁]; exact div_pos (by linarith) (by linarith)
  have hc₂_neg : F' c₂ < 0 := by rw [hslope₂]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hsub : Icc c₁ c₂ ⊆ Ioo p q := fun y hy => ⟨hc₁.1.trans_le hy.1, hy.2.trans_lt hc₂.2⟩
  have hF'c : ContinuousOn F' (Icc c₁ c₂) :=
    fun y hy => (hd2 y (hsub hy)).continuousAt.continuousWithinAt
  obtain ⟨c₃, hc₃, hslope₃⟩ := exists_hasDerivAt_eq_slope F' F'' hc₁₂ hF'c
    (fun y hy => hd2 y (hsub ⟨hy.1.le, hy.2.le⟩))
  have hF''_neg : F'' c₃ < 0 := by
    rw [hslope₃]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact not_lt_of_ge (hpos c₃ (hsub ⟨hc₃.1.le, hc₃.2.le⟩)) hF''_neg

private lemma min_le_of_hasDerivAt_second_nonpos {F F' F'' : ℝ → ℝ} {p q : ℝ}
    (hc : ContinuousOn F (Icc p q))
    (hd1 : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hd2 : ∀ x ∈ Ioo p q, HasDerivAt F' (F'' x) x)
    (hneg : ∀ x ∈ Ioo p q, F'' x ≤ 0)
    {x : ℝ} (hx : x ∈ Icc p q) : min (F p) (F q) ≤ F x := by
  have h := le_max_of_hasDerivAt_second_nonneg hc.neg
    (fun y hy => (hd1 y hy).neg)
    (fun y hy => (hd2 y hy).neg)
    (fun y hy => neg_nonneg.mpr (hneg y hy)) hx
  simp only [Pi.neg_apply] at h
  rcases le_max_iff.mp h with h1 | h2
  · exact le_trans (min_le_left _ _) (neg_le_neg_iff.mp h1)
  · exact le_trans (min_le_right _ _) (neg_le_neg_iff.mp h2)

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    have heq : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_cons ha
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a s ha ih =>
    have heq : (fun y => ∑ i ∈ Finset.cons a s ha, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_cons ha
    rw [heq, Finset.sum_cons ha]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hlt : ∀ u v : ℝ, u < v → |Real.cos v - Real.cos u| ≤ v - u := by
    intro u v huv
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) huv
      Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
    have hdiff : Real.cos v - Real.cos u = (-Real.sin c) * (v - u) := by
      have hpos : v - u ≠ 0 := (sub_pos.mpr huv).ne'
      exact (div_eq_iff hpos).mp hslope.symm
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr huv)]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one c) (sub_pos.mpr huv).le).trans_eq
      (one_mul _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm (Real.cos a), abs_sub_comm a, abs_of_pos (sub_pos.mpr hab)]
    exact hlt a b hab
  · simp
  · rw [abs_of_pos (sub_pos.mpr hba)]
    exact hlt b a hba

private lemma jordan_sin_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    (2 / Real.pi) * u ≤ Real.sin u := by
  let F : ℝ → ℝ := fun t => Real.sin t - (2 / Real.pi) * t
  let F' : ℝ → ℝ := fun t => Real.cos t - 2 / Real.pi
  let F'' : ℝ → ℝ := fun t => -Real.sin t
  have hcont : ContinuousOn F (Icc 0 (Real.pi / 2)) :=
    (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
  have hd1 : ∀ t ∈ Ioo 0 (Real.pi / 2), HasDerivAt F (F' t) t := fun t _ => by
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => (2 / Real.pi) * s) (2 / Real.pi) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 / Real.pi)
    exact h1.sub h2
  have hd2 : ∀ t ∈ Ioo 0 (Real.pi / 2), HasDerivAt F' (F'' t) t := fun t _ =>
    (Real.hasDerivAt_cos t).sub_const (2 / Real.pi)
  have hneg : ∀ t ∈ Ioo 0 (Real.pi / 2), F'' t ≤ 0 := fun t ht => by
    dsimp only [F'']
    have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
    linarith only [hsin]
  have hmin := min_le_of_hasDerivAt_second_nonpos hcont hd1 hd2 hneg ⟨hu0, hu1⟩
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by
    dsimp only [F]
    rw [Real.sin_pi_div_two, div_mul_div_comm, mul_comm 2 Real.pi,
      div_self (mul_ne_zero Real.pi_pos.ne' two_ne_zero), sub_self]
  rw [hF0, hFpi, min_self] at hmin
  dsimp only [F] at hmin
  linarith only [hmin]

private lemma jordan_abs_sin {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    (2 / Real.pi) * |u| ≤ |Real.sin u| := by
  have hnonneg : (2 / Real.pi) * |u| ≤ Real.sin |u| :=
    jordan_sin_nonneg (abs_nonneg u) hu
  have hsin_eq : Real.sin |u| = |Real.sin u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_of_nonneg h, hu, Real.pi_pos]))]
    · have hpos : 0 ≤ Real.sin (-u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
          (by linarith [abs_of_nonpos h, hu, Real.pi_pos])
      rw [abs_of_nonpos h, Real.sin_neg]
      rw [Real.sin_neg] at hpos
      rw [abs_of_nonpos (by linarith only [hpos])]
  exact hsin_eq ▸ hnonneg

private lemma sin_cos_nat_mul_pi (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi) = 0 ∧ |Real.cos ((n : ℝ) * Real.pi)| = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℝ) * Real.pi) = (k : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi, ih.1]
    constructor
    · ring
    · rw [show Real.cos ((k : ℝ) * Real.pi) * (-1) - 0 * 0 = -Real.cos ((k : ℝ) * Real.pi) by ring,
        abs_neg, ih.2]

private noncomputable def logLo3Poly (y : ℝ) : ℝ :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5)

private noncomputable def logHi3Poly (y : ℝ) : ℝ :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2)))

private noncomputable def logLo3 (z : ℝ) : ℝ :=
  logLo3Poly ((z - 1) / (z + 1))

private noncomputable def logHi3 (z : ℝ) : ℝ :=
  logHi3Poly ((z - 1) / (z + 1))

private lemma hasDerivAt_log_one_add_div_one_sub {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - y ^ 2)) y := by
  have h1p : 1 + y ≠ 0 := by linarith
  have h1m : 1 - y ≠ 0 := by linarith
  have h1m2 : 1 - y ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - y) ^ 2) y := by
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id' y).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id' y).const_sub 1
    rw [show (2 : ℝ) / (1 - y) ^ 2 = (1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2 by ring]
    exact hd1.div hd2 h1m
  have hq_ne : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1p h1m
  rw [show (2 : ℝ) / (1 - y ^ 2) = (2 / (1 - y) ^ 2) / ((1 + y) / (1 - y)) by
    field_simp [h1p, h1m, h1m2]; ring]
  exact hdiv.log hq_ne

private lemma logLo3Poly_le_log {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    logLo3Poly y ≤ Real.log ((1 + y) / (1 - y)) := by
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logLo3Poly t
  let F' : ℝ → ℝ := fun t => 2 * t ^ 6 / (1 - t ^ 2)
  have hhd : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt F (F' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
    have ht0 : -1 < t := by linarith [ht.1]
    have h1 := hasDerivAt_log_one_add_div_one_sub ht0 ht1
    have h2 : HasDerivAt logLo3Poly (2 * (1 + t ^ 2 + t ^ 4)) t := by
      unfold logLo3Poly
      have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
      have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        convert ((hasDerivAt_pow 5 t).div_const (5 : ℝ)) using 1; ring
      exact ((hp1.add hp3).add hp5).const_mul 2
    dsimp only [F, F']
    rw [show 2 * t ^ 6 / (1 - t ^ 2) = 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) by
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hden]; ring]
    exact h1.sub h2
  have hF0 : F 0 = 0 := by simp [F, logLo3Poly]
  have hle : F 0 ≤ F y := le_of_hasDerivAt_nonneg hy0
    (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hhd t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht => by
      dsimp only [F']
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2.trans hy1]
      exact div_nonneg (by positivity) hden.le)
  linarith

private lemma log_le_logHi3Poly {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤ logHi3Poly y := by
  let F : ℝ → ℝ := fun t => logHi3Poly t - Real.log ((1 + t) / (1 - t))
  let F' : ℝ → ℝ := fun t => 4 * t ^ 8 / (7 * (1 - t ^ 2) ^ 2)
  have hhd : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt F (F' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
    have ht0 : -1 < t := by linarith [ht.1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    have h1 := hasDerivAt_log_one_add_div_one_sub ht0 ht1
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
      convert ((hasDerivAt_pow 5 t).div_const (5 : ℝ)) using 1; ring
    have hden_d : HasDerivAt (fun s : ℝ => 7 * (1 - s ^ 2)) (-14 * t) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul 7) using 1
      ring
    have hp7 : HasDerivAt (fun s : ℝ => s ^ 7 / (7 * (1 - s ^ 2)))
        ((7 * t ^ 6 * (7 * (1 - t ^ 2)) - t ^ 7 * (-14 * t)) / (7 * (1 - t ^ 2)) ^ 2) t :=
      (hasDerivAt_pow 7 t).div hden_d (mul_ne_zero (by norm_num) hden)
    have h2 : HasDerivAt logHi3Poly
        (2 * (1 + t ^ 2 + t ^ 4 +
          (7 * t ^ 6 * (7 * (1 - t ^ 2)) - t ^ 7 * (-14 * t)) / (7 * (1 - t ^ 2)) ^ 2)) t := by
      unfold logHi3Poly
      have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      exact (((hp1.add hp3).add hp5).add hp7).const_mul 2
    dsimp only [F, F']
    rw [show 4 * t ^ 8 / (7 * (1 - t ^ 2) ^ 2) =
        2 * (1 + t ^ 2 + t ^ 4 +
          (7 * t ^ 6 * (7 * (1 - t ^ 2)) - t ^ 7 * (-14 * t)) / (7 * (1 - t ^ 2)) ^ 2) -
        2 / (1 - t ^ 2) by
      field_simp [hden]; ring]
    exact h2.sub h1
  have hF0 : F 0 = 0 := by simp [F, logHi3Poly]
  have hle : F 0 ≤ F y := le_of_hasDerivAt_nonneg hy0
    (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hhd t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht => by
      dsimp only [F']
      positivity)
  linarith

private lemma logLo3_le_log {z : ℝ} (hz : 1 ≤ z) : logLo3 z ≤ Real.log z := by
  have hpos : 0 < z + 1 := by linarith
  have hy0 : 0 ≤ (z - 1) / (z + 1) := div_nonneg (by linarith) hpos.le
  have hy1 : (z - 1) / (z + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hfrac : (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
    field_simp [hpos.ne']
    ring
  simpa [logLo3, hfrac] using logLo3Poly_le_log hy0 hy1

private lemma log_le_logHi3 {z : ℝ} (hz : 1 ≤ z) : Real.log z ≤ logHi3 z := by
  have hpos : 0 < z + 1 := by linarith
  have hy0 : 0 ≤ (z - 1) / (z + 1) := div_nonneg (by linarith) hpos.le
  have hy1 : (z - 1) / (z + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hfrac : (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
    field_simp [hpos.ne']
    ring
  simpa [logHi3, hfrac] using log_le_logHi3Poly hy0 hy1

private lemma log_two_eq_decomp :
    Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
  rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

private lemma log_two_lo : (693146 / 1000000 : ℝ) ≤ Real.log 2 := by
  rw [log_two_eq_decomp]
  have h1 := logLo3_le_log (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  have h2 := logLo3_le_log (show (1 : ℝ) ≤ 9 / 8 by norm_num)
  simp only [logLo3, logLo3Poly] at h1 h2
  norm_num at h1 h2
  linarith only [h1, h2]

private lemma log_two_hi : Real.log 2 ≤ (693148 / 1000000 : ℝ) := by
  rw [log_two_eq_decomp]
  have h1 := log_le_logHi3 (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  have h2 := log_le_logHi3 (show (1 : ℝ) ≤ 9 / 8 by norm_num)
  simp only [logHi3, logHi3Poly] at h1 h2
  norm_num at h1 h2
  linarith only [h1, h2]

private lemma log_ge_div_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x / (2 : ℝ) ^ k)
    (hb : b ≤ logLo3 (x / (2 : ℝ) ^ k) + (k : ℝ) * (693146 / 1000000)) :
    b ≤ Real.log x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < x := by
    have h1 : 1 * (2 : ℝ) ^ k ≤ x := (le_div_iff₀ h2k).mp hz
    linarith
  have hlog : Real.log x = Real.log (x / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := logLo3_le_log hz
  have h2 : (k : ℝ) * (693146 / 1000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  linarith only [hlog, h1, h2, hb]

private lemma log_ge_mul_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x * (2 : ℝ) ^ k)
    (hb : b ≤ logLo3 (x * (2 : ℝ) ^ k) - (k : ℝ) * (693148 / 1000000)) :
    b ≤ Real.log x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < x := by
    by_contra hle
    push Not at hle
    have : x * (2 : ℝ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h2k.le
    linarith
  have hlog : Real.log x = Real.log (x * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := logLo3_le_log hz
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693148 / 1000000) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  linarith only [hlog, h1, h2, hb]

private lemma log_ge_sub_div_two_pow {x b : ℝ} (k : ℕ) (hx : 0 < x)
    (hz : 1 ≤ (2 : ℝ) ^ k / x)
    (hb : b ≤ (k : ℝ) * (693146 / 1000000) - logHi3 ((2 : ℝ) ^ k / x)) :
    b ≤ Real.log x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log x = (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k / x) := by
    rw [Real.log_div h2k.ne' hx.ne', Real.log_pow]
    ring
  have h1 := log_le_logHi3 hz
  have h2 : (k : ℝ) * (693146 / 1000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  linarith only [hlog, h1, h2, hb]

private lemma log_ge_neg_mul_two_pow {x b : ℝ} (k : ℕ) (hx : 0 < x)
    (hz : 1 ≤ 1 / (x * (2 : ℝ) ^ k))
    (hb : b ≤ -(k : ℝ) * (693148 / 1000000) - logHi3 (1 / (x * (2 : ℝ) ^ k))) :
    b ≤ Real.log x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log x = -(k : ℝ) * Real.log 2 - Real.log (1 / (x * (2 : ℝ) ^ k)) := by
    rw [Real.log_div one_ne_zero (mul_ne_zero hx.ne' h2k.ne'), Real.log_one,
      Real.log_mul hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := log_le_logHi3 hz
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693148 / 1000000) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  linarith only [hlog, h1, h2, hb]

/-! ### Section 2: Monic Shifted Chebyshev Polynomials and Exact Bounds -/

private noncomputable def chebRoot (c : ℝ) (d i : ℕ) : ℝ :=
  (c - 1) / 2 + (c + 1) / 2 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))

private noncomputable def monicCheb (c : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (chebRoot c d i))

private noncomputable def recCheb (c : ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X - Polynomial.C ((c - 1) / 2)
  | n + 2 => (Polynomial.X - Polynomial.C ((c - 1) / 2)) * recCheb c (n + 1) -
      Polynomial.C (((c + 1) / 4) ^ 2) * recCheb c n

private noncomputable def chebPot (c x : ℝ) : ℝ :=
  if |x - (c - 1) / 2| ≤ (c + 1) / 2 then
    Real.log ((c + 1) / 4)
  else
    Real.log ((|x - (c - 1) / 2| + Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2)

private noncomputable def badSet (c : ℝ) (d : ℕ) (ε : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range d,
    Ioo (chebRoot c d i - Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))
        (chebRoot c d i + Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))

private lemma prod_X_sub_C_monic {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic := by
  induction s using Finset.cons_induction with
  | empty => simp [Polynomial.monic_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons ha]
    exact (Polynomial.monic_X_sub_C (r a)).mul ih

private lemma prod_X_sub_C_natDegree {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree = s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons ha, Finset.card_cons]
    have h1 : (Polynomial.X - Polynomial.C (r a)).Monic := Polynomial.monic_X_sub_C (r a)
    have h2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic := prod_X_sub_C_monic s r
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma prod_X_sub_C_roots_card_Icc {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, r i ∈ Icc (-1 : ℝ) 1) :
    ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).roots.filter
      fun x => x ∈ Icc (-1 : ℝ) 1).card = s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons ha, Finset.card_cons]
    have h1 : (Polynomial.X - Polynomial.C (r a)).Monic := Polynomial.monic_X_sub_C (r a)
    have h2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic := prod_X_sub_C_monic s r
    have hra : r a ∈ Icc (-1 : ℝ) 1 := hr a (Finset.mem_cons_self a s)
    rw [Polynomial.roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero),
      Multiset.filter_add, Multiset.card_add, Polynomial.roots_X_sub_C,
      Multiset.filter_singleton]
    simp only [hra, ↓reduceIte, Multiset.card_singleton]
    rw [ih fun i hi => hr i (Finset.mem_cons_of_mem hi)]
    omega

private lemma chebRoot_mem_Icc {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) (d i : ℕ) :
    chebRoot c d i ∈ Icc (-1 : ℝ) 1 := by
  unfold chebRoot
  have hcos := Real.neg_one_le_cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))
  have hcos' := Real.cos_le_one ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))
  have hR : 0 < (c + 1) / 2 := by linarith
  constructor <;> nlinarith

private lemma monicCheb_monic (c : ℝ) (d : ℕ) : (monicCheb c d).Monic :=
  prod_X_sub_C_monic (Finset.range d) (chebRoot c d)

private lemma monicCheb_natDegree (c : ℝ) (d : ℕ) : (monicCheb c d).natDegree = d := by
  unfold monicCheb
  rw [prod_X_sub_C_natDegree, Finset.card_range]

private lemma monicCheb_roots_card_Icc {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) (d : ℕ) :
    ((monicCheb c d).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = (monicCheb c d).natDegree := by
  rw [monicCheb_natDegree]
  unfold monicCheb
  rw [prod_X_sub_C_roots_card_Icc _ _ (fun i _ => chebRoot_mem_Icc hc1 hc2 d i), Finset.card_range]

private lemma recCheb_coeff_gt (c : ℝ) :
    ∀ d k : ℕ, d < k → (recCheb c d).coeff k = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 =>
      intro k hk
      simp only [recCheb, Polynomial.coeff_C, show k ≠ 0 by omega, ↓reduceIte]
    | 1 =>
      intro k hk
      simp only [recCheb, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
        show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega, ↓reduceIte, sub_zero]
    | n + 2 =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        change ((Polynomial.X - Polynomial.C ((c - 1) / 2)) * recCheb c (n + 1) -
          Polynomial.C (((c + 1) / 4) ^ 2) * recCheb c n).coeff (k + 1) = 0
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          ih (n + 1) (by omega) k (by omega),
          ih (n + 1) (by omega) (k + 1) (by omega),
          ih n (by omega) (k + 1) (by omega)]
        ring

private lemma recCheb_coeff_self (c : ℝ) :
    ∀ d : ℕ, 1 ≤ d → (recCheb c d).coeff d = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => intro h; omega
    | 1 =>
      intro _
      simp [recCheb, Polynomial.coeff_X]
    | n + 2 =>
      intro _
      change ((Polynomial.X - Polynomial.C ((c - 1) / 2)) * recCheb c (n + 1) -
        Polynomial.C (((c + 1) / 4) ^ 2) * recCheb c n).coeff (n + 2) = 1
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        ih (n + 1) (by omega) (by omega),
        recCheb_coeff_gt c (n + 1) (n + 2) (by omega),
        recCheb_coeff_gt c n (n + 2) (by omega)]
      ring

private lemma recCheb_eval_cos (c : ℝ) :
    ∀ (d : ℕ) (θ : ℝ),
      (recCheb c d).eval ((c - 1) / 2 + (c + 1) / 2 * Real.cos θ) =
        ((c + 1) / 4) ^ d * (2 * Real.cos ((d : ℝ) * θ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro θ
    match d with
    | 0 => simp only [recCheb, Polynomial.eval_C, pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero]; norm_num
    | 1 =>
      simp only [recCheb, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        pow_one, Nat.cast_one, one_mul]
      ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega) θ
      have ih0 := ih n (by omega) θ
      simp only [recCheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, ih1, ih0]
      have htrig : 2 * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) -
          Real.cos ((n : ℝ) * θ) = Real.cos (((n + 2 : ℕ) : ℝ) * θ) := by
        have h1 : (((n + 2 : ℕ) : ℝ) * θ) = (((n + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
        have h2 : ((n : ℝ) * θ) = (((n + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      calc ((c - 1) / 2 + (c + 1) / 2 * Real.cos θ - (c - 1) / 2) *
            (((c + 1) / 4) ^ (n + 1) * (2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ))) -
            ((c + 1) / 4) ^ 2 * (((c + 1) / 4) ^ n * (2 * Real.cos ((n : ℝ) * θ)))
          = ((c + 1) / 4) ^ (n + 2) * (2 * (2 * Real.cos θ *
              Real.cos (((n + 1 : ℕ) : ℝ) * θ) - Real.cos ((n : ℝ) * θ))) := by ring
        _ = ((c + 1) / 4) ^ (n + 2) * (2 * Real.cos (((n + 2 : ℕ) : ℝ) * θ)) := by rw [htrig]

private lemma recCheb_eval_cosh (c : ℝ) :
    ∀ (d : ℕ) {w : ℝ}, w ≠ 0 →
      (recCheb c d).eval ((c - 1) / 2 + (c + 1) / 2 * ((w + w⁻¹) / 2)) =
        ((c + 1) / 4) ^ d * (w ^ d + (w⁻¹) ^ d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w hw
    match d with
    | 0 => simp only [recCheb, Polynomial.eval_C, pow_zero]; norm_num
    | 1 =>
      simp only [recCheb, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_one]
      ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega) hw
      have ih0 := ih n (by omega) hw
      simp only [recCheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, ih1, ih0]
      have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      have halg : (w + w⁻¹) * (w ^ (n + 1) + (w⁻¹) ^ (n + 1)) - (w ^ n + (w⁻¹) ^ n) =
          w ^ (n + 2) + (w⁻¹) ^ (n + 2) := by
        calc (w + w⁻¹) * (w ^ (n + 1) + (w⁻¹) ^ (n + 1)) - (w ^ n + (w⁻¹) ^ n)
            = w ^ (n + 2) + (w⁻¹) ^ (n + 2) + (w * w⁻¹ - 1) * (w ^ n + (w⁻¹) ^ n) := by ring
          _ = w ^ (n + 2) + (w⁻¹) ^ (n + 2) := by rw [hww]; ring
      calc ((c - 1) / 2 + (c + 1) / 2 * ((w + w⁻¹) / 2) - (c - 1) / 2) *
            (((c + 1) / 4) ^ (n + 1) * (w ^ (n + 1) + (w⁻¹) ^ (n + 1))) -
            ((c + 1) / 4) ^ 2 * (((c + 1) / 4) ^ n * (w ^ n + (w⁻¹) ^ n))
          = ((c + 1) / 4) ^ (n + 2) * ((w + w⁻¹) * (w ^ (n + 1) + (w⁻¹) ^ (n + 1)) -
              (w ^ n + (w⁻¹) ^ n)) := by ring
        _ = ((c + 1) / 4) ^ (n + 2) * (w ^ (n + 2) + (w⁻¹) ^ (n + 2)) := by rw [halg]

private lemma monicCheb_eq_recCheb {c : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d) :
    monicCheb c d = recCheb c d := by
  let D : Polynomial ℝ := monicCheb c d - recCheb c d
  have hD_coeff : ∀ k : ℕ, d ≤ k → D.coeff k = 0 := by
    intro k hk
    dsimp only [D]
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hm : (monicCheb c d).coeff d = 1 := by
        have h := (monicCheb_monic c d).coeff_natDegree
        rwa [monicCheb_natDegree] at h
      rw [hm, recCheb_coeff_self c d hd, sub_self]
    · have hm : (monicCheb c d).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [monicCheb_natDegree]; exact hlt)
      rw [hm, recCheb_coeff_gt c d k hlt, sub_self]
  by_contra hne
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg : D.natDegree < d := by
    by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne (hD_coeff D.natDegree hge)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < (c + 1) / 2 := by linarith
  have hinj : Set.InjOn (chebRoot c d) (Finset.range d : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    unfold chebRoot at hij
    have hcos_eq : Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) =
        Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) := by
      have hmul : (c + 1) / 2 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) =
          (c + 1) / 2 * Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) := by
        linarith only [hij]
      exact mul_left_cancel₀ hR_pos.ne' hmul
    have hθ_mem : ∀ k : ℕ, k < d →
        (2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) ∈ Icc 0 Real.pi := by
      intro k hk
      have hk_le : (2 * (k : ℝ) + 1) ≤ 2 * (d : ℝ) := by
        have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk
        linarith
      constructor
      · exact div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (by positivity)
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        nlinarith [Real.pi_pos]
    have hθ_eq := Real.strictAntiOn_cos.injOn (hθ_mem i hi) (hθ_mem j hj) hcos_eq
    have hnum : (2 * (i : ℝ) + 1) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi :=
      (div_left_inj' (mul_ne_zero two_ne_zero hd_pos.ne')).mp hθ_eq
    have hlin : (2 * (i : ℝ) + 1) = (2 * (j : ℝ) + 1) := mul_right_cancel₀ Real.pi_pos.ne' hnum
    have hcast : (i : ℝ) = (j : ℝ) := by linarith only [hlin]
    exact Nat.cast_injective hcast
  have hD_root : ∀ i ∈ Finset.range d, D.eval (chebRoot c d i) = 0 := by
    intro i hi
    dsimp only [D]
    rw [Polynomial.eval_sub]
    have hm0 : (monicCheb c d).eval (chebRoot c d i) = 0 := by
      unfold monicCheb
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    have hr0 : (recCheb c d).eval (chebRoot c d i) = 0 := by
      unfold chebRoot
      rw [recCheb_eval_cos]
      have harg : (d : ℝ) * ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) =
          (i : ℝ) * Real.pi + Real.pi / 2 := by
        rw [← mul_div_assoc, mul_comm (d : ℝ), mul_div_mul_right _ _ hd_pos.ne']
        ring
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        (sin_cos_nat_mul_pi i).1]
      ring
    rw [hm0, hr0, sub_self]
  let S : Finset ℝ := (Finset.range d).image (chebRoot c d)
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hS_sub : S ⊆ D.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne]
    exact hD_root i hi
  have hle1 : d ≤ D.roots.toFinset.card := hS_card ▸ Finset.card_le_card hS_sub
  have hle2 : D.roots.toFinset.card ≤ D.roots.card := Multiset.toFinset_card_le D.roots
  have hle3 : D.roots.card ≤ D.natDegree := D.card_roots'
  omega

private lemma abs_eval_monicCheb_ge_outside {c x : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d)
    (hx : (c + 1) / 2 ≤ |x - (c - 1) / 2|) :
    Real.exp ((d : ℝ) * chebPot c x) ≤ |(monicCheb c d).eval x| := by
  set m : ℝ := (c - 1) / 2
  set R : ℝ := (c + 1) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hR2 : 0 < (c + 1) / 4 := by linarith
  set y : ℝ := |x - m| / R
  have hy1 : 1 ≤ y := (one_le_div hR).mpr hx
  have hy2 : 0 ≤ y ^ 2 - 1 := by nlinarith
  set s : ℝ := Real.sqrt (y ^ 2 - 1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hy2
  set w : ℝ := y + s
  have hw1 : 1 ≤ w := by dsimp only [w]; linarith
  have hw_pos : 0 < w := by linarith
  have hwinv : w⁻¹ = y - s := by
    apply inv_eq_of_mul_eq_one_right
    calc w * (y - s) = y ^ 2 - s ^ 2 := by dsimp only [w]; ring
      _ = y ^ 2 - (y ^ 2 - 1) := by rw [hsq]
      _ = 1 := by ring
  have hcosh : (w + w⁻¹) / 2 = y := by
    rw [hwinv]; dsimp only [w]; ring
  have heval_abs : |(monicCheb c d).eval x| = ((c + 1) / 4) ^ d * (w ^ d + (w⁻¹) ^ d) := by
    rw [monicCheb_eq_recCheb hc hd]
    have hpos_val : 0 ≤ ((c + 1) / 4) ^ d * (w ^ d + (w⁻¹) ^ d) :=
      mul_nonneg (pow_nonneg hR2.le d)
        (add_nonneg (pow_nonneg hw_pos.le d) (pow_nonneg (inv_nonneg.mpr hw_pos.le) d))
    rcases le_total 0 (x - m) with hxm | hxm
    · have hx_eq : x = m + R * ((w + w⁻¹) / 2) := by
        rw [hcosh]
        dsimp only [y]
        rw [abs_of_nonneg hxm, mul_div_cancel₀ _ hR.ne']
        ring
      conv_lhs => rw [hx_eq]
      rw [recCheb_eval_cosh c d hw_pos.ne', abs_of_nonneg hpos_val]
    · have hx_eq : x = m + R * (((-w) + (-w)⁻¹) / 2) := by
        have hneg_cosh : ((-w) + (-w)⁻¹) / 2 = -y := by
          rw [inv_neg, ← hcosh]; ring
        rw [hneg_cosh]
        dsimp only [y]
        rw [abs_of_nonpos hxm, mul_neg, mul_div_cancel₀ _ hR.ne']
        ring
      conv_lhs => rw [hx_eq]
      rw [recCheb_eval_cosh c d (neg_ne_zero.mpr hw_pos.ne')]
      have hpow_neg : (-w) ^ d + ((-w)⁻¹) ^ d = (-1 : ℝ) ^ d * (w ^ d + (w⁻¹) ^ d) := by
        rw [inv_neg, show -w = (-1 : ℝ) * w by ring, show -w⁻¹ = (-1 : ℝ) * w⁻¹ by ring,
          mul_pow, mul_pow]
        ring
      rw [hpow_neg, show ((c + 1) / 4) ^ d * ((-1 : ℝ) ^ d * (w ^ d + (w⁻¹) ^ d)) =
          (-1 : ℝ) ^ d * (((c + 1) / 4) ^ d * (w ^ d + (w⁻¹) ^ d)) by ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos_val]
  have hge_pow : (((c + 1) / 4) * w) ^ d ≤ |(monicCheb c d).eval x| := by
    rw [heval_abs, mul_pow]
    have h1 : w ^ d ≤ w ^ d + (w⁻¹) ^ d := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hR2.le d)
  have hRw : ((c + 1) / 4) * w = (|x - m| + Real.sqrt ((x - m) ^ 2 - R ^ 2)) / 2 := by
    have hRy : R * y = |x - m| := mul_div_cancel₀ _ hR.ne'
    have hRs : R * s = Real.sqrt ((x - m) ^ 2 - R ^ 2) := by
      calc R * s = Real.sqrt (R ^ 2) * Real.sqrt (y ^ 2 - 1) := by rw [Real.sqrt_sq hR.le]
        _ = Real.sqrt (R ^ 2 * (y ^ 2 - 1)) := (Real.sqrt_mul (sq_nonneg R) _).symm
        _ = Real.sqrt ((x - m) ^ 2 - R ^ 2) := by
            congr 1
            have hRy2 : R ^ 2 * y ^ 2 = (x - m) ^ 2 := by rw [← mul_pow, hRy, sq_abs]
            rw [mul_sub, mul_one, hRy2]
    calc ((c + 1) / 4) * w = (R * y + R * s) / 2 := by dsimp only [w, R]; ring
      _ = (|x - m| + Real.sqrt ((x - m) ^ 2 - R ^ 2)) / 2 := by rw [hRy, hRs]
  have hpot_eq : chebPot c x = Real.log (((c + 1) / 4) * w) := by
    rw [hRw]
    unfold chebPot
    rcases eq_or_lt_of_le hx with heq | hlt
    · have hle : |x - (c - 1) / 2| ≤ (c + 1) / 2 := le_of_eq heq.symm
      rw [ite_eq_left hle]
      have hrad : (x - m) ^ 2 - R ^ 2 = 0 := by
        rw [← sq_abs (x - m), ← heq]; ring
      rw [← heq, hrad, Real.sqrt_zero, add_zero]
      dsimp only [R]
      congr 1; ring
    · exact ite_eq_right (not_le.mpr hlt)
  have hpos_arg : 0 < ((c + 1) / 4) * w := mul_pos hR2 hw_pos
  rw [hpot_eq, Real.exp_nat_mul, Real.exp_log hpos_arg]
  exact hge_pow

private lemma volume_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ) :
    volume (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, volume (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons ha]
    have hsub : (⋃ i ∈ Finset.cons a s ha, f i) ⊆ f a ∪ ⋃ i ∈ s, f i := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_cons] at hx
      rcases hx with ⟨i, rfl | hi, hxi⟩
      · exact Or.inl hxi
      · exact Or.inr (Set.mem_biUnion hi hxi)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ih))

private lemma volume_badSet_le {c : ℝ} (_hc : -1 < c) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (_hε : 0 ≤ ε) :
    volume (badSet c d ε) ≤ ENNReal.ofReal (Real.pi * ((c + 1) / 2) * ε) := by
  unfold badSet
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  calc volume (⋃ i ∈ Finset.range d,
        Ioo (chebRoot c d i - Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))
            (chebRoot c d i + Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ))))
      ≤ ∑ i ∈ Finset.range d,
          volume (Ioo (chebRoot c d i - Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))
                      (chebRoot c d i + Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))) :=
        volume_biUnion_finset_le _ _
    _ = ∑ _i ∈ Finset.range d, ENNReal.ofReal (Real.pi * ((c + 1) / 2) * ε / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = (d : ℝ≥0∞) * ENNReal.ofReal (Real.pi * ((c + 1) / 2) * ε / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((d : ℝ) * (Real.pi * ((c + 1) / 2) * ε / (d : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    _ = ENNReal.ofReal (Real.pi * ((c + 1) / 2) * ε) := by
        rw [mul_div_cancel₀ _ hd_pos.ne']

private lemma abs_eval_monicCheb_ge_inside {c x ε : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d)
    (_hε : 0 < ε) (hx : |x - (c - 1) / 2| ≤ (c + 1) / 2) (hnot : x ∉ badSet c d ε) :
    2 * ε * Real.exp ((d : ℝ) * chebPot c x) ≤ |(monicCheb c d).eval x| := by
  set m : ℝ := (c - 1) / 2
  set R : ℝ := (c + 1) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := (x - m) / R
  have ht_abs : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos hR]
    exact (div_le_one hR).mpr hx
  have ht_mem : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht_abs
  set θ : ℝ := Real.arccos t
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg t
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi t
  have hcos_θ : Real.cos θ = t := Real.cos_arccos ht_mem.1 ht_mem.2
  have hx_eq : x = m + R * Real.cos θ := by
    rw [hcos_θ]
    dsimp only [t]
    rw [mul_div_cancel₀ _ hR.ne']
    ring
  have heval : (monicCheb c d).eval x = ((c + 1) / 4) ^ d * (2 * Real.cos ((d : ℝ) * θ)) := by
    rw [monicCheb_eq_recCheb hc hd]
    conv_lhs => rw [hx_eq]
    exact recCheb_eval_cos c d θ
  set u : ℝ := (d : ℝ) * θ / Real.pi
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hd_pos.le hθ0) Real.pi_pos.le
  have hud : u ≤ (d : ℝ) := by
    dsimp only [u]
    rw [div_le_iff₀ Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hθpi hd_pos.le
  have hex_i : ∃ i : ℕ, i < d ∧ (i : ℝ) * Real.pi ≤ (d : ℝ) * θ ∧
      (d : ℝ) * θ ≤ ((i : ℝ) + 1) * Real.pi := by
    by_cases hfl : ⌊u⌋₊ < d
    · refine ⟨⌊u⌋₊, hfl, ?_, ?_⟩
      · have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
        exact (le_div_iff₀ Real.pi_pos).mp h1
      · have h2 : u ≤ (⌊u⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one u).le
        exact (div_le_iff₀ Real.pi_pos).mp h2
    · refine ⟨d - 1, by omega, ?_⟩
      have hge : d ≤ ⌊u⌋₊ := Nat.le_of_not_lt hfl
      have hcast_d : (d : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hge
      have hu_ge_d : (d : ℝ) ≤ u := hcast_d.trans (Nat.floor_le hu0)
      have hsub_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd, Nat.cast_one]; ring
      constructor
      · have h1 : ((d - 1 : ℕ) : ℝ) ≤ u := by linarith only [hsub_cast, hu_ge_d]
        exact (le_div_iff₀ Real.pi_pos).mp h1
      · rw [hsub_cast]
        exact (div_le_iff₀ Real.pi_pos).mp hud
  obtain ⟨i, hi_lt, hi_lo, hi_hi⟩ := hex_i
  set δ : ℝ := (d : ℝ) * θ - (2 * (i : ℝ) + 1) * Real.pi / 2
  have hδ_le : |δ| ≤ Real.pi / 2 := abs_le.mpr ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
  have hcos_eq_sin : |Real.cos ((d : ℝ) * θ)| = |Real.sin δ| := by
    have hsplit : (d : ℝ) * θ = (δ + (i : ℝ) * Real.pi) + Real.pi / 2 := by
      dsimp only [δ]; ring
    rw [hsplit, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_sub, mul_one, abs_neg, Real.sin_add,
      (sin_cos_nat_mul_pi i).1, mul_zero, add_zero, abs_mul,
      (sin_cos_nat_mul_pi i).2, mul_one]
  set Δ : ℝ := Real.pi * R * ε / (2 * (d : ℝ))
  have hnot_i : x ∉ Ioo (chebRoot c d i - Δ) (chebRoot c d i + Δ) := by
    intro hx_in
    apply hnot
    unfold badSet
    exact Set.mem_biUnion (Finset.mem_range.mpr hi_lt) hx_in
  have hdist : Δ ≤ |x - chebRoot c d i| := by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    exact hnot_i ⟨by linarith only [h1], by linarith only [h2]⟩
  set θi : ℝ := (2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ))
  have hdiff_cos : |x - chebRoot c d i| = R * |Real.cos θ - Real.cos θi| := by
    have heq : x - chebRoot c d i = R * (Real.cos θ - Real.cos θi) := by
      rw [hx_eq]; unfold chebRoot; dsimp only [m, R, θi]; ring
    rw [heq, abs_mul, abs_of_pos hR]
  have hθ_dist : Real.pi * ε / (2 * (d : ℝ)) ≤ |θ - θi| := by
    have h1 : Δ ≤ R * |θ - θi| :=
      hdist.trans (hdiff_cos ▸ mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le θ θi) hR.le)
    have hΔ_eq : Δ = R * (Real.pi * ε / (2 * (d : ℝ))) := by dsimp only [Δ]; ring
    rw [hΔ_eq] at h1
    exact le_of_mul_le_mul_left h1 hR
  have hδ_ge : Real.pi * ε / 2 ≤ |δ| := by
    have hδ_eq : δ = (d : ℝ) * (θ - θi) := by
      dsimp only [δ, θi]
      rw [mul_sub, ← mul_div_assoc, mul_comm (d : ℝ) ((2 * (i : ℝ) + 1) * Real.pi),
        mul_div_mul_right _ _ hd_pos.ne']
    rw [hδ_eq, abs_mul, abs_of_pos hd_pos]
    have hmul := mul_le_mul_of_nonneg_left hθ_dist hd_pos.le
    calc Real.pi * ε / 2 = (d : ℝ) * (Real.pi * ε / (2 * (d : ℝ))) := by
          rw [← mul_div_assoc, mul_comm (d : ℝ), mul_div_mul_right _ _ hd_pos.ne']
      _ ≤ (d : ℝ) * |θ - θi| := hmul
  have hsin_ge : ε ≤ |Real.cos ((d : ℝ) * θ)| := by
    rw [hcos_eq_sin]
    calc ε = (2 / Real.pi) * (Real.pi * ε / 2) := by
          rw [div_mul_div_comm, show (2 : ℝ) * (Real.pi * ε) = ε * (Real.pi * 2) by ring,
            mul_div_cancel_right₀ _ (mul_ne_zero Real.pi_pos.ne' two_ne_zero)]
      _ ≤ (2 / Real.pi) * |δ| := mul_le_mul_of_nonneg_left hδ_ge (by positivity)
      _ ≤ |Real.sin δ| := jordan_abs_sin hδ_le
  have hpot_in : chebPot c x = Real.log ((c + 1) / 4) := by
    unfold chebPot
    exact ite_eq_left hx
  have hpos_R2 : 0 < (c + 1) / 4 := by linarith
  rw [hpot_in, Real.exp_nat_mul, Real.exp_log hpos_R2, heval, abs_mul, abs_mul,
    abs_of_pos (pow_pos hpos_R2 d), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_le_mul_of_nonneg_left hsin_ge (by positivity : 0 ≤ ((c + 1) / 4) ^ d * 2)
  linarith only [hmul]

private lemma abs_eval_monicCheb_ge {c x ε : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hnot : x ∉ badSet c d ε) :
    2 * ε * Real.exp ((d : ℝ) * chebPot c x) ≤ |(monicCheb c d).eval x| := by
  by_cases hx : |x - (c - 1) / 2| ≤ (c + 1) / 2
  · exact abs_eval_monicCheb_ge_inside hc hd hε0 hx hnot
  · have hge : (c + 1) / 2 ≤ |x - (c - 1) / 2| := le_of_not_ge hx
    have hout := abs_eval_monicCheb_ge_outside hc hd hge
    have hmul : 2 * ε * Real.exp ((d : ℝ) * chebPot c x) ≤ 1 * Real.exp ((d : ℝ) * chebPot c x) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε1]) (Real.exp_pos _).le
    linarith only [hmul, hout]

/-! ### Section 3: Potential `U_int`, Monotonicity, and Subinterval Concavity -/

private noncomputable def cs (j : Fin 9) : ℝ :=
  match j.val with
  | 0 => -199 / 200
  | 1 => -197 / 200
  | 2 => -97 / 100
  | 3 => -19 / 20
  | 4 => -37 / 40
  | 5 => -179 / 200
  | 6 => -43 / 50
  | 7 => -33 / 40
  | _ => -161 / 200

private def ms (j : Fin 9) : ℕ :=
  match j.val with
  | 0 => 91
  | 1 => 137
  | 2 => 189
  | 3 => 245
  | 4 => 304
  | 5 => 367
  | 6 => 395
  | 7 => 2459
  | _ => 4500

private lemma cs_bounds (j : Fin 9) : -1 < cs j ∧ cs j ≤ -161 / 200 := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> dsimp only [cs] <;> norm_num

private lemma ms_pos (j : Fin 9) : 1 ≤ ms j := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> dsimp only [ms] <;> norm_num

private noncomputable def U_int (x : ℝ) : ℝ :=
  41313 * Real.log |x - 1| + ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) x

private lemma U_int_eq (x : ℝ) :
    U_int x = 41313 * Real.log |x - 1| +
      91 * chebPot (-199 / 200) x +
      137 * chebPot (-197 / 200) x +
      189 * chebPot (-97 / 100) x +
      245 * chebPot (-19 / 20) x +
      304 * chebPot (-37 / 40) x +
      367 * chebPot (-179 / 200) x +
      395 * chebPot (-43 / 50) x +
      2459 * chebPot (-33 / 40) x +
      4500 * chebPot (-161 / 200) x := by
  unfold U_int
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  simp only [ms, cs, Fin.val_zero, Fin.val_succ, Nat.cast_ofNat]
  ring

private lemma chebPot_eq_inside {c x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ c) :
    chebPot c x = Real.log ((c + 1) / 4) := by
  unfold chebPot
  have habs : |x - (c - 1) / 2| ≤ (c + 1) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [habs, ↓reduceIte]

private lemma chebPot_eq_right {c x : ℝ} (hc : -1 < c) (hx : c ≤ x) :
    chebPot c x = Real.log ((x - (c - 1) / 2 +
      Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2) := by
  unfold chebPot
  have hxm : (c + 1) / 2 ≤ x - (c - 1) / 2 := by linarith
  have hxm_pos : 0 < x - (c - 1) / 2 := by linarith
  have habs : |x - (c - 1) / 2| = x - (c - 1) / 2 := abs_of_pos hxm_pos
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hle : |c - (c - 1) / 2| ≤ (c + 1) / 2 := by rw [habs]; linarith
    simp only [hle, ↓reduceIte]
    have hrad : (c - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2 = 0 := by ring
    rw [hrad, Real.sqrt_zero]
    congr 1; ring
  · have hnot : ¬ |x - (c - 1) / 2| ≤ (c + 1) / 2 := by rw [habs]; linarith
    rw [ite_eq_right hnot, habs]

private lemma chebPot_eq_left {c x : ℝ} (hc : -1 < c) (hx : x ≤ -1) :
    chebPot c x = Real.log (((c - 1) / 2 - x +
      Real.sqrt (((c - 1) / 2 - x) ^ 2 - ((c + 1) / 2) ^ 2)) / 2) := by
  unfold chebPot
  have hxm : (c + 1) / 2 ≤ (c - 1) / 2 - x := by linarith
  have hxm_neg : x - (c - 1) / 2 < 0 := by linarith
  have habs : |x - (c - 1) / 2| = (c - 1) / 2 - x := by
    rw [abs_of_neg hxm_neg]; ring
  have hsq_eq : (x - (c - 1) / 2) ^ 2 = ((c - 1) / 2 - x) ^ 2 := by ring
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hle : |-1 - (c - 1) / 2| ≤ (c + 1) / 2 := by rw [habs]; linarith
    simp only [hle, ↓reduceIte]
    have hrad : ((c - 1) / 2 - -1) ^ 2 - ((c + 1) / 2) ^ 2 = 0 := by ring
    rw [hrad, Real.sqrt_zero]
    congr 1; ring
  · have hnot : ¬ |x - (c - 1) / 2| ≤ (c + 1) / 2 := by rw [habs]; linarith
    rw [ite_eq_right hnot, habs, hsq_eq]

private lemma chebPot_antitone_left {c x₁ x₂ : ℝ} (hc : -1 < c) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ -1) :
    chebPot c x₂ ≤ chebPot c x₁ := by
  rw [chebPot_eq_left hc h2, chebPot_eq_left hc (h12.trans h2)]
  have hR : 0 < (c + 1) / 2 := by linarith
  have hd2 : (c + 1) / 2 ≤ (c - 1) / 2 - x₂ := by linarith
  have hd12 : (c - 1) / 2 - x₂ ≤ (c - 1) / 2 - x₁ := by linarith
  have hsq : ((c - 1) / 2 - x₂) ^ 2 - ((c + 1) / 2) ^ 2 ≤
      ((c - 1) / 2 - x₁) ^ 2 - ((c + 1) / 2) ^ 2 := by nlinarith
  have hrt := Real.sqrt_le_sqrt hsq
  have hpos : 0 < ((c - 1) / 2 - x₂ +
      Real.sqrt (((c - 1) / 2 - x₂) ^ 2 - ((c + 1) / 2) ^ 2)) / 2 := by
    have : 0 ≤ Real.sqrt (((c - 1) / 2 - x₂) ^ 2 - ((c + 1) / 2) ^ 2) := Real.sqrt_nonneg _
    linarith
  exact Real.log_le_log hpos (by linarith only [hd12, hrt])

private lemma chebPot_monotone_right {c x₁ x₂ : ℝ} (hc : -1 < c) (h1 : c ≤ x₁) (h12 : x₁ ≤ x₂) :
    chebPot c x₁ ≤ chebPot c x₂ := by
  rw [chebPot_eq_right hc h1, chebPot_eq_right hc (h1.trans h12)]
  have hR : 0 < (c + 1) / 2 := by linarith
  have hd1 : (c + 1) / 2 ≤ x₁ - (c - 1) / 2 := by linarith
  have hd12 : x₁ - (c - 1) / 2 ≤ x₂ - (c - 1) / 2 := by linarith
  have hsq : (x₁ - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2 ≤
      (x₂ - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2 := by nlinarith
  have hrt := Real.sqrt_le_sqrt hsq
  have hpos : 0 < (x₁ - (c - 1) / 2 +
      Real.sqrt ((x₁ - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2 := by
    have : 0 ≤ Real.sqrt ((x₁ - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2) := Real.sqrt_nonneg _
    linarith
  exact Real.log_le_log hpos (by linarith only [hd12, hrt])

private lemma U_int_ge_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : U_int (-1) ≤ U_int x := by
  unfold U_int
  have h1 : Real.log |(-1 : ℝ) - 1| ≤ Real.log |x - 1| := by
    rw [abs_of_neg (by norm_num : (-1 : ℝ) - 1 < 0), abs_of_neg (by linarith : x - 1 < 0)]
    exact Real.log_le_log (by norm_num) (by linarith)
  have h2 : ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) (-1) ≤
      ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) x :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (chebPot_antitone_left (cs_bounds j).1 hx le_rfl)
        (Nat.cast_nonneg _)
  linarith only [h1, h2]

private lemma U_int_ge_of_ge_b {x : ℝ} (hx : 18099 / 10000 ≤ x) :
    U_int (18099 / 10000) ≤ U_int x := by
  unfold U_int
  have h1 : Real.log |(18099 / 10000 : ℝ) - 1| ≤ Real.log |x - 1| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 18099 / 10000 - 1),
      abs_of_pos (by linarith : (0 : ℝ) < x - 1)]
    exact Real.log_le_log (by norm_num) (by linarith)
  have h2 : ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) (18099 / 10000) ≤
      ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) x :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (chebPot_monotone_right (cs_bounds j).1 (by linarith [(cs_bounds j).2]) hx)
        (Nat.cast_nonneg _)
  linarith only [h1, h2]

private noncomputable def chebPotDeriv (c x : ℝ) : ℝ :=
  if x ≤ c then 0
  else 1 / Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)

private noncomputable def chebPotDeriv2 (c x : ℝ) : ℝ :=
  if x ≤ c then 0
  else -(x - (c - 1) / 2) /
    (((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2) *
      Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2))

private lemma continuousOn_chebPot_Icc {c u v : ℝ} (hc : -1 < c) (hu : -1 ≤ u)
    (hsplit : v ≤ c ∨ c ≤ u) : ContinuousOn (chebPot c) (Icc u v) := by
  rcases hsplit with hle | hge
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ => Real.log ((c + 1) / 4)) (Icc u v)).congr
      fun x hx => chebPot_eq_inside (hu.trans hx.1) (hx.2.trans hle)
  · have hcont_arg : ContinuousOn
        (fun x : ℝ => (x - (c - 1) / 2 +
          Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2) (Icc u v) :=
      (((continuous_id.sub continuous_const).add
        (Real.continuous_sqrt.comp
          (((continuous_id.sub continuous_const).pow 2).sub continuous_const))).div_const 2).continuousOn
    have hne : ∀ x ∈ Icc u v,
        (x - (c - 1) / 2 + Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2 ≠ 0 := by
      intro x hx
      have hxm : 0 < x - (c - 1) / 2 := by linarith [hx.1, hge, hc]
      have hs : 0 ≤ Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2) := Real.sqrt_nonneg _
      linarith
    exact (hcont_arg.log hne).congr fun x hx => chebPot_eq_right hc (hge.trans hx.1)

private lemma chebPot_derivs_on_Ioo {c u v : ℝ} (hc : -1 < c) (hu : -1 ≤ u)
    (hsplit : v ≤ c ∨ c ≤ u) {x : ℝ} (hx : x ∈ Ioo u v) :
    HasDerivAt (chebPot c) (chebPotDeriv c x) x ∧
      HasDerivAt (chebPotDeriv c) (chebPotDeriv2 c x) x ∧
      chebPotDeriv2 c x ≤ 0 := by
  rcases hsplit with hle | hge
  · have hxc : x < c := lt_of_lt_of_le hx.2 hle
    have hx_gt : -1 < x := lt_of_le_of_lt hu hx.1
    have hd1 : chebPotDeriv c x = 0 := by
      unfold chebPotDeriv; simp only [hxc.le, ↓reduceIte]
    have hd2 : chebPotDeriv2 c x = 0 := by
      unfold chebPotDeriv2; simp only [hxc.le, ↓reduceIte]
    refine ⟨?_, ?_, by rw [hd2]⟩
    · rw [hd1]
      have heq : chebPot c =ᶠ[nhds x] fun _ => Real.log ((c + 1) / 4) :=
        Filter.mem_of_superset (Ioo_mem_nhds hx_gt hxc) fun t ht =>
          chebPot_eq_inside ht.1.le ht.2.le
      exact (hasDerivAt_const x (Real.log ((c + 1) / 4))).congr_of_eventuallyEq heq
    · rw [hd2]
      have heq : chebPotDeriv c =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds hxc) fun t (ht : t < c) => by
          show chebPotDeriv c t = 0
          unfold chebPotDeriv
          exact ite_eq_left ht.le
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hcx : c < x := lt_of_le_of_lt hge hx.1
    set m : ℝ := (c - 1) / 2
    set R : ℝ := (c + 1) / 2
    have hR : 0 < R := by dsimp only [R]; linarith
    have hxm : R < x - m := by dsimp only [m, R]; linarith
    have hxm_pos : 0 < x - m := by linarith
    have hq_pos : 0 < (x - m) ^ 2 - R ^ 2 := by nlinarith
    have hs_pos : 0 < Real.sqrt ((x - m) ^ 2 - R ^ 2) := Real.sqrt_pos.mpr hq_pos
    have hsq : Real.sqrt ((x - m) ^ 2 - R ^ 2) ^ 2 = (x - m) ^ 2 - R ^ 2 := Real.sq_sqrt hq_pos.le
    have hsum_pos : 0 < x - m + Real.sqrt ((x - m) ^ 2 - R ^ 2) := by linarith
    have hd_lin : HasDerivAt (fun t : ℝ => t - m) 1 x := (hasDerivAt_id' x).sub_const m
    have hd_sq : HasDerivAt (fun t : ℝ => (t - m) ^ 2 - R ^ 2) (2 * (x - m)) x := by
      have hmul := (hd_lin.mul hd_lin).sub_const (R ^ 2)
      convert hmul using 1
      · ext t; rw [Pi.mul_apply]; ring
      · ring
    have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt ((t - m) ^ 2 - R ^ 2))
        ((x - m) / Real.sqrt ((x - m) ^ 2 - R ^ 2)) x := by
      convert hd_sq.sqrt hq_pos.ne' using 1
      rw [mul_div_mul_left (x - m) (Real.sqrt ((x - m) ^ 2 - R ^ 2)) two_ne_zero]
    have hd_arg : HasDerivAt (fun t : ℝ => (t - m + Real.sqrt ((t - m) ^ 2 - R ^ 2)) / 2)
        ((1 + (x - m) / Real.sqrt ((x - m) ^ 2 - R ^ 2)) / 2) x :=
      (hd_lin.add hd_sqrt).div_const 2
    have hd_log : HasDerivAt
        (fun t : ℝ => Real.log ((t - m + Real.sqrt ((t - m) ^ 2 - R ^ 2)) / 2))
        (1 / Real.sqrt ((x - m) ^ 2 - R ^ 2)) x := by
      have harg_ne : (x - m + Real.sqrt ((x - m) ^ 2 - R ^ 2)) / 2 ≠ 0 := by positivity
      convert hd_arg.log harg_ne using 1
      set s := Real.sqrt ((x - m) ^ 2 - R ^ 2)
      rw [eq_div_iff (div_ne_zero hsum_pos.ne' two_ne_zero),
        one_div, inv_mul_eq_div, div_div, mul_comm 2 s, ← div_div,
        add_div, div_self hs_pos.ne', add_comm ((x - m) / s) 1]
    have hd_inv : HasDerivAt (fun t : ℝ => 1 / Real.sqrt ((t - m) ^ 2 - R ^ 2))
        (-(x - m) / (((x - m) ^ 2 - R ^ 2) * Real.sqrt ((x - m) ^ 2 - R ^ 2))) x := by
      convert (hasDerivAt_const x (1 : ℝ)).div hd_sqrt hs_pos.ne' using 1
      set s := Real.sqrt ((x - m) ^ 2 - R ^ 2)
      rw [← hsq, zero_mul, one_mul, zero_sub, ← neg_div, div_div, mul_comm s (s ^ 2)]
    have hd1_val : chebPotDeriv c x = 1 / Real.sqrt ((x - m) ^ 2 - R ^ 2) := by
      unfold chebPotDeriv; exact ite_eq_right (not_le.mpr hcx)
    have hd2_val : chebPotDeriv2 c x =
        -(x - m) / (((x - m) ^ 2 - R ^ 2) * Real.sqrt ((x - m) ^ 2 - R ^ 2)) := by
      unfold chebPotDeriv2; exact ite_eq_right (not_le.mpr hcx)
    refine ⟨?_, ?_, ?_⟩
    · rw [hd1_val]
      have heq : chebPot c =ᶠ[nhds x] fun t =>
          Real.log ((t - m + Real.sqrt ((t - m) ^ 2 - R ^ 2)) / 2) :=
        Filter.mem_of_superset (Ioi_mem_nhds hcx) fun t (ht : c < t) =>
          chebPot_eq_right hc ht.le
      exact hd_log.congr_of_eventuallyEq heq
    · rw [hd2_val]
      have heq : chebPotDeriv c =ᶠ[nhds x] fun t =>
          1 / Real.sqrt ((t - m) ^ 2 - R ^ 2) :=
        Filter.mem_of_superset (Ioi_mem_nhds hcx) fun t (ht : c < t) => by
          show chebPotDeriv c t = 1 / Real.sqrt ((t - m) ^ 2 - R ^ 2)
          unfold chebPotDeriv
          exact ite_eq_right (not_le.mpr ht)
      exact hd_inv.congr_of_eventuallyEq heq
    · rw [hd2_val]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hxm_pos]) (by positivity)

private lemma U_int_ge_min_on_Icc {u v : ℝ} (hu : -1 ≤ u) (hv : v < 1)
    (hsplit : ∀ j : Fin 9, v ≤ cs j ∨ cs j ≤ u)
    {x : ℝ} (hx : x ∈ Icc u v) : min (U_int u) (U_int v) ≤ U_int x := by
  let F' : ℝ → ℝ := fun t =>
    41313 * (-1 / (1 - t)) + ∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv (cs j) t
  let F'' : ℝ → ℝ := fun t =>
    41313 * (-1 / (1 - t) ^ 2) + ∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv2 (cs j) t
  have hcont : ContinuousOn U_int (Icc u v) := by
    unfold U_int
    have hlog1 : ContinuousOn (fun t : ℝ => 41313 * Real.log |t - 1|) (Icc u v) := by
      have hne : ∀ t ∈ Icc u v, |t - 1| ≠ 0 := fun t ht =>
        abs_ne_zero.mpr (by linarith [ht.2, hv])
      exact continuousOn_const.mul ((continuous_id.sub continuous_const).abs.continuousOn.log hne)
    have hsum : ContinuousOn (fun t : ℝ => ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) t) (Icc u v) :=
      continuousOn_finset_sum Finset.univ fun j _ =>
        continuousOn_const.mul (continuousOn_chebPot_Icc (cs_bounds j).1 hu (hsplit j))
    exact hlog1.add hsum
  have hd1 : ∀ t ∈ Ioo u v, HasDerivAt U_int (F' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hv.le
    have h1m : 1 - t ≠ 0 := by linarith
    have hd_log1 : HasDerivAt (fun s : ℝ => Real.log |s - 1|) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1m
      have heq : (fun s : ℝ => Real.log |s - 1|) =ᶠ[nhds t] fun s => Real.log (1 - s) :=
        Filter.mem_of_superset (Iio_mem_nhds ht1) fun s (hs : s < 1) => by
          show Real.log |s - 1| = Real.log (1 - s)
          rw [abs_of_neg (by linarith : s - 1 < 0)]
          congr 1; ring
      exact h.congr_of_eventuallyEq heq
    have hd_sum : HasDerivAt (fun s : ℝ => ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) s)
        (∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv (cs j) t) t :=
      hasDerivAt_finset_sum (f := fun j s => (ms j : ℝ) * chebPot (cs j) s)
        (f' := fun j => (ms j : ℝ) * chebPotDeriv (cs j) t) Finset.univ fun j _ =>
        (chebPot_derivs_on_Ioo (cs_bounds j).1 hu (hsplit j) ht).1.const_mul (ms j : ℝ)
    exact (hd_log1.const_mul 41313).add hd_sum
  have hd2 : ∀ t ∈ Ioo u v, HasDerivAt F' (F'' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hv.le
    have h1m : 1 - t ≠ 0 := by linarith
    have hd_inv1 : HasDerivAt (fun s : ℝ => -1 / (1 - s)) (-1 / (1 - t) ^ 2) t := by
      have hc : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 t := hasDerivAt_const t (-1)
      have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      convert hc.div hden h1m using 1
      ring
    have hd_sum : HasDerivAt (fun s : ℝ => ∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv (cs j) s)
        (∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv2 (cs j) t) t :=
      hasDerivAt_finset_sum (f := fun j s => (ms j : ℝ) * chebPotDeriv (cs j) s)
        (f' := fun j => (ms j : ℝ) * chebPotDeriv2 (cs j) t) Finset.univ fun j _ =>
        (chebPot_derivs_on_Ioo (cs_bounds j).1 hu (hsplit j) ht).2.1.const_mul (ms j : ℝ)
    exact (hd_inv1.const_mul 41313).add hd_sum
  have hneg : ∀ t ∈ Ioo u v, F'' t ≤ 0 := by
    intro t ht
    dsimp only [F'']
    have h1 : 41313 * (-1 / (1 - t) ^ 2) ≤ 0 := by
      have : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
      have : -1 / (1 - t) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) this
      linarith only [this]
    have h2 : ∑ j : Fin 9, (ms j : ℝ) * chebPotDeriv2 (cs j) t ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (chebPot_derivs_on_Ioo (cs_bounds j).1 hu (hsplit j) ht).2.2
    linarith only [h1, h2]
  exact min_le_of_hasDerivAt_second_nonpos hcont hd1 hd2 hneg hx

private lemma chebPot_ge_of_sq_le (s q : ℝ) {c x b : ℝ}
    (hc : -1 < c) (hx : c ≤ x) (hs : 0 ≤ s)
    (hsq : s ^ 2 ≤ (x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)
    (hq : q ≤ (x - (c - 1) / 2 + s) / 2)
    (hq_pos : 0 < q) (hb : b ≤ Real.log q) :
    b ≤ chebPot c x := by
  rw [chebPot_eq_right hc hx]
  have hs_le : s ≤ Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2) := by
    rw [← Real.sqrt_sq hs]
    exact Real.sqrt_le_sqrt hsq
  have hle : q ≤ (x - (c - 1) / 2 + Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2 := by
    linarith only [hq, hs_le]
  exact hb.trans (Real.log_le_log hq_pos hle)

/-! ### Section 4: Certified Rational Lower Bounds at the 12 Breakpoints -/

private lemma log_R_lo_0 : (-6684621 / 1000000 : ℝ) ≤ Real.log (1 / 800) :=
  log_ge_mul_two_pow 10 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)

private lemma log_R_lo_1 : (-2793003 / 500000 : ℝ) ≤ Real.log (3 / 800) :=
  log_ge_neg_mul_two_pow 8 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)

private lemma log_R_lo_2 : (-2446429 / 500000 : ℝ) ≤ Real.log (3 / 400) :=
  log_ge_neg_mul_two_pow 7 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)

private lemma log_R_lo_3 : (-273877 / 62500 : ℝ) ≤ Real.log (1 / 80) :=
  log_ge_neg_mul_two_pow 6 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)

private lemma log_R_lo_4 : (-3976567 / 1000000 : ℝ) ≤ Real.log (3 / 160) :=
  log_ge_mul_two_pow 6 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)

private lemma log_R_lo_5 : (-1820047 / 500000 : ℝ) ≤ Real.log (21 / 800) :=
  log_ge_neg_mul_two_pow 5 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)

private lemma log_R_lo_6 : (-838103 / 250000 : ℝ) ≤ Real.log (7 / 200) :=
  log_ge_mul_two_pow 5 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)

private lemma log_R_lo_7 : (-3129269 / 1000000 : ℝ) ≤ Real.log (7 / 160) :=
  log_ge_mul_two_pow 5 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)

private lemma log_R_lo_8 : (-1510527 / 500000 : ℝ) ≤ Real.log (39 / 800) :=
  log_ge_neg_mul_two_pow 4 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)

private lemma U_int_ge_half_m1 : (1 / 2 : ℝ) ≤ U_int (-1) := by
  have h_eq := U_int_eq (-1)
  have h_one : (346573 / 500000 : ℝ) ≤ Real.log |(-1 : ℝ) - 1| := by
    rw [show |(-1 : ℝ) - 1| = 2 by norm_num]
    exact log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have h0 : (-6684621 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-199 / 200 : ℝ) + 1) / 4 = 1 / 800 by norm_num]
    exact log_R_lo_0
  have h1 : (-2793003 / 500000 : ℝ) ≤ chebPot (-197 / 200) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-197 / 200 : ℝ) + 1) / 4 = 3 / 800 by norm_num]
    exact log_R_lo_1
  have h2 : (-2446429 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-97 / 100 : ℝ) + 1) / 4 = 3 / 400 by norm_num]
    exact log_R_lo_2
  have h3 : (-273877 / 62500 : ℝ) ≤ chebPot (-19 / 20) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-19 / 20 : ℝ) + 1) / 4 = 1 / 80 by norm_num]
    exact log_R_lo_3
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-1) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c0 : (1 / 2 : ℝ) ≤ U_int (-199 / 200) := by
  have h_eq := U_int_eq (-199 / 200)
  have h_one : (345321 / 500000 : ℝ) ≤ Real.log |(-199 / 200 : ℝ) - 1| := by
    rw [show |(-199 / 200 : ℝ) - 1| = 399 / 200 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-6684621 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-199 / 200 : ℝ) + 1) / 4 = 1 / 800 by norm_num]
    exact log_R_lo_0
  have h1 : (-2793003 / 500000 : ℝ) ≤ chebPot (-197 / 200) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-197 / 200 : ℝ) + 1) / 4 = 3 / 800 by norm_num]
    exact log_R_lo_1
  have h2 : (-2446429 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-97 / 100 : ℝ) + 1) / 4 = 3 / 400 by norm_num]
    exact log_R_lo_2
  have h3 : (-273877 / 62500 : ℝ) ≤ chebPot (-19 / 20) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-19 / 20 : ℝ) + 1) / 4 = 1 / 80 by norm_num]
    exact log_R_lo_3
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-199 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c1 : (1 / 2 : ℝ) ≤ U_int (-197 / 200) := by
  have h_eq := U_int_eq (-197 / 200)
  have h_one : (685617 / 1000000 : ℝ) ≤ Real.log |(-197 / 200 : ℝ) - 1| := by
    rw [show |(-197 / 200 : ℝ) - 1| = 397 / 200 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-4392487 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-197 / 200) :=
    chebPot_ge_of_sq_le (153 / 12500) (1237 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 6 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-2793003 / 500000 : ℝ) ≤ chebPot (-197 / 200) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-197 / 200 : ℝ) + 1) / 4 = 3 / 800 by norm_num]
    exact log_R_lo_1
  have h2 : (-2446429 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-97 / 100 : ℝ) + 1) / 4 = 3 / 400 by norm_num]
    exact log_R_lo_2
  have h3 : (-273877 / 62500 : ℝ) ≤ chebPot (-19 / 20) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-19 / 20 : ℝ) + 1) / 4 = 1 / 80 by norm_num]
    exact log_R_lo_3
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-197 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c2 : (1 / 2 : ℝ) ≤ U_int (-97 / 100) := by
  have h_eq := U_int_eq (-97 / 100)
  have h_one : (42377 / 62500 : ℝ) ≤ Real.log |(-97 / 100 : ℝ) - 1| := by
    rw [show |(-97 / 100 : ℝ) - 1| = 197 / 100 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-1797879 / 500000 : ℝ) ≤ chebPot (-199 / 200) (-97 / 100) :=
    chebPot_ge_of_sq_le (1369 / 50000) (343 / 12500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 5 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-955833 / 250000 : ℝ) ≤ chebPot (-197 / 200) (-97 / 100) :=
    chebPot_ge_of_sq_le (2121 / 100000) (4371 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 6 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (-2446429 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-97 / 100 : ℝ) + 1) / 4 = 3 / 400 by norm_num]
    exact log_R_lo_2
  have h3 : (-273877 / 62500 : ℝ) ≤ chebPot (-19 / 20) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-19 / 20 : ℝ) + 1) / 4 = 1 / 80 by norm_num]
    exact log_R_lo_3
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-97 / 100) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c3 : (1 / 2 : ℝ) ≤ U_int (-19 / 20) := by
  have h_eq := U_int_eq (-19 / 20)
  have h_one : (166957 / 250000 : ℝ) ≤ Real.log |(-19 / 20 : ℝ) - 1| := by
    rw [show |(-19 / 20 : ℝ) - 1| = 39 / 20 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-1523883 / 500000 : ℝ) ≤ chebPot (-199 / 200) (-19 / 20) :=
    chebPot_ge_of_sq_le (4743 / 100000) (9493 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 4 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-316617 / 100000 : ℝ) ≤ chebPot (-197 / 200) (-19 / 20) :=
    chebPot_ge_of_sq_le (4183 / 100000) (8433 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 5 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (-1700951 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-19 / 20) :=
    chebPot_ge_of_sq_le (1581 / 50000) (3331 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 5 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h3 : (-273877 / 62500 : ℝ) ≤ chebPot (-19 / 20) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-19 / 20 : ℝ) + 1) / 4 = 1 / 80 by norm_num]
    exact log_R_lo_3
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-19 / 20) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c4 : (1 / 2 : ℝ) ≤ U_int (-37 / 40) := by
  have h_eq := U_int_eq (-37 / 40)
  have h_one : (163731 / 250000 : ℝ) ≤ Real.log |(-37 / 40 : ℝ) - 1| := by
    rw [show |(-37 / 40 : ℝ) - 1| = 77 / 40 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-2624517 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-37 / 40) :=
    chebPot_ge_of_sq_le (1449 / 20000) (2899 / 40000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 4 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h1 : (-2698747 / 1000000 : ℝ) ≤ chebPot (-197 / 200) (-37 / 40) :=
    chebPot_ge_of_sq_le (1677 / 25000) (6729 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 4 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (-2829459 / 1000000 : ℝ) ≤ chebPot (-97 / 100) (-37 / 40) :=
    chebPot_ge_of_sq_le (5809 / 100000) (11809 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 4 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h3 : (-1532543 / 500000 : ℝ) ≤ chebPot (-19 / 20) (-37 / 40) :=
    chebPot_ge_of_sq_le (433 / 10000) (933 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 4 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h4 : (-3976567 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-37 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-37 / 40 : ℝ) + 1) / 4 = 3 / 160 by norm_num]
    exact log_R_lo_4
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-37 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-37 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-37 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-37 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c5 : (1 / 2 : ℝ) ≤ U_int (-179 / 200) := by
  have h_eq := U_int_eq (-179 / 200)
  have h_one : (639217 / 1000000 : ℝ) ≤ Real.log |(-179 / 200 : ℝ) - 1| := by
    rw [show |(-179 / 200 : ℝ) - 1| = 379 / 200 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-2278091 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-179 / 200) :=
    chebPot_ge_of_sq_le (5123 / 50000) (1281 / 12500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-1164697 / 500000 : ℝ) ≤ chebPot (-197 / 200) (-179 / 200) :=
    chebPot_ge_of_sq_le (9721 / 100000) (19471 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h2 : (-2414973 / 1000000 : ℝ) ≤ chebPot (-97 / 100) (-179 / 200) :=
    chebPot_ge_of_sq_le (4437 / 50000) (8937 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h3 : (-1275557 / 500000 : ℝ) ≤ chebPot (-19 / 20) (-179 / 200) :=
    chebPot_ge_of_sq_le (7599 / 100000) (15599 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 4 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h4 : (-1391847 / 500000 : ℝ) ≤ chebPot (-37 / 40) (-179 / 200) :=
    chebPot_ge_of_sq_le (1403 / 25000) (6181 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 4 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h5 : (-1820047 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-179 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-179 / 200 : ℝ) + 1) / 4 = 21 / 800 by norm_num]
    exact log_R_lo_5
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-179 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-179 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-179 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c6 : (1 / 2 : ℝ) ≤ U_int (-43 / 50) := by
  have h_eq := U_int_eq (-43 / 50)
  have h_one : (24823 / 40000 : ℝ) ≤ Real.log |(-43 / 50 : ℝ) - 1| := by
    rw [show |(-43 / 50 : ℝ) - 1| = 93 / 50 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-1984243 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-43 / 50) :=
    chebPot_ge_of_sq_le (13747 / 100000) (27497 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h1 : (-1011003 / 500000 : ℝ) ≤ chebPot (-197 / 200) (-43 / 50) :=
    chebPot_ge_of_sq_le (3307 / 25000) (13239 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (-2083091 / 1000000 : ℝ) ≤ chebPot (-97 / 100) (-43 / 50) :=
    chebPot_ge_of_sq_le (12409 / 100000) (24909 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h3 : (-2174899 / 1000000 : ℝ) ≤ chebPot (-19 / 20) (-43 / 50) :=
    chebPot_ge_of_sq_le (1403 / 12500) (5681 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h4 : (-1156597 / 500000 : ℝ) ≤ chebPot (-37 / 40) (-43 / 50) :=
    chebPot_ge_of_sq_le (9539 / 100000) (19789 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h5 : (-2541481 / 1000000 : ℝ) ≤ chebPot (-179 / 200) (-43 / 50) :=
    chebPot_ge_of_sq_le (7 / 100) (63 / 800)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 4 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h6 : (-838103 / 250000 : ℝ) ≤ chebPot (-43 / 50) (-43 / 50) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-43 / 50 : ℝ) + 1) / 4 = 7 / 200 by norm_num]
    exact log_R_lo_6
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-43 / 50) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-43 / 50) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c7 : (1 / 2 : ℝ) ≤ U_int (-33 / 40) := by
  have h_eq := U_int_eq (-33 / 40)
  have h_one : (300789 / 500000 : ℝ) ≤ Real.log |(-33 / 40 : ℝ) - 1| := by
    rw [show |(-33 / 40 : ℝ) - 1| = 73 / 40 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-87871 / 50000 : ℝ) ≤ chebPot (-199 / 200) (-33 / 40) :=
    chebPot_ge_of_sq_le (539 / 3125) (17249 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h1 : (-1787283 / 1000000 : ℝ) ≤ chebPot (-197 / 200) (-33 / 40) :=
    chebPot_ge_of_sq_le (16733 / 100000) (33483 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (-917403 / 500000 : ℝ) ≤ chebPot (-97 / 100) (-33 / 40) :=
    chebPot_ge_of_sq_le (15929 / 100000) (31929 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h3 : (-476037 / 250000 : ℝ) ≤ chebPot (-19 / 20) (-33 / 40) :=
    chebPot_ge_of_sq_le (1479 / 10000) (2979 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h4 : (-2003299 / 1000000 : ℝ) ≤ chebPot (-37 / 40) (-33 / 40) :=
    chebPot_ge_of_sq_le (3307 / 25000) (13489 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h5 : (-1074569 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-33 / 40) :=
    chebPot_ge_of_sq_le (11067 / 100000) (23317 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h6 : (-239 / 100 : ℝ) ≤ chebPot (-43 / 50) (-33 / 40) :=
    chebPot_ge_of_sq_le (3913 / 50000) (9163 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h7 : (-3129269 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-33 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-33 / 40 : ℝ) + 1) / 4 = 7 / 160 by norm_num]
    exact log_R_lo_7
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-33 / 40) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_c8 : (1 / 2 : ℝ) ≤ U_int (-161 / 200) := by
  have h_eq := U_int_eq (-161 / 200)
  have h_one : (590559 / 1000000 : ℝ) ≤ Real.log |(-161 / 200 : ℝ) - 1| := by
    rw [show |(-161 / 200 : ℝ) - 1| = 361 / 200 by norm_num]
    exact log_ge_sub_div_two_pow 1 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (-1647713 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-161 / 200) :=
    chebPot_ge_of_sq_le (1203 / 6250) (19249 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 2 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-334881 / 200000 : ℝ) ≤ chebPot (-197 / 200) (-161 / 200) :=
    chebPot_ge_of_sq_le (9367 / 50000) (9371 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 2 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h2 : (-214569 / 125000 : ℝ) ≤ chebPot (-97 / 100) (-161 / 200) :=
    chebPot_ge_of_sq_le (17937 / 100000) (35937 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 2 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h3 : (-222177 / 125000 : ℝ) ≤ chebPot (-19 / 20) (-161 / 200) :=
    chebPot_ge_of_sq_le (3363 / 20000) (6763 / 40000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h4 : (-931409 / 500000 : ℝ) ≤ chebPot (-37 / 40) (-161 / 200) :=
    chebPot_ge_of_sq_le (15297 / 100000) (31047 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h5 : (-1984243 / 1000000 : ℝ) ≤ chebPot (-179 / 200) (-161 / 200) :=
    chebPot_ge_of_sq_le (13247 / 100000) (27497 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h6 : (-2169107 / 1000000 : ℝ) ≤ chebPot (-43 / 50) (-161 / 200) :=
    chebPot_ge_of_sq_le (2589 / 25000) (2857 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_neg_mul_two_pow 3 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h7 : (-2465461 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (-161 / 200) :=
    chebPot_ge_of_sq_le (1561 / 25000) (8497 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_mul_two_pow 4 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h8 : (-1510527 / 500000 : ℝ) ≤ chebPot (-161 / 200) (-161 / 200) := by
    rw [chebPot_eq_inside (by norm_num) (by norm_num)]
    rw [show ((-161 / 200 : ℝ) + 1) / 4 = 39 / 800 by norm_num]
    exact log_R_lo_8
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_a : (1 / 2 : ℝ) ≤ U_int (-1 / 40) := by
  have h_eq := U_int_eq (-1 / 40)
  have h_one : (6173 / 250000 : ℝ) ≤ Real.log |(-1 / 40 : ℝ) - 1| := by
    rw [show |(-1 / 40 : ℝ) - 1| = 41 / 40 by norm_num]
    exact log_ge_div_two_pow 0 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have h0 : (-27891 / 1000000 : ℝ) ≤ chebPot (-199 / 200) (-1 / 40) :=
    chebPot_ge_of_sq_le (97249 / 100000) (194499 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h1 : (-1033 / 31250 : ℝ) ≤ chebPot (-197 / 200) (-1 / 40) :=
    chebPot_ge_of_sq_le (96747 / 100000) (193497 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h2 : (-8177 / 200000 : ℝ) ≤ chebPot (-97 / 100) (-1 / 40) :=
    chebPot_ge_of_sq_le (23997 / 25000) (47997 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h3 : (-51467 / 1000000 : ℝ) ≤ chebPot (-19 / 20) (-1 / 40) :=
    chebPot_ge_of_sq_le (94967 / 100000) (189967 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h4 : (-4059 / 62500 : ℝ) ≤ chebPot (-37 / 40) (-1 / 40) :=
    chebPot_ge_of_sq_le (46837 / 50000) (5857 / 6250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h5 : (-40741 / 500000 : ℝ) ≤ chebPot (-179 / 200) (-1 / 40) :=
    chebPot_ge_of_sq_le (921 / 1000) (3687 / 4000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h6 : (-4053 / 40000 : ℝ) ≤ chebPot (-43 / 50) (-1 / 40) :=
    chebPot_ge_of_sq_le (22557 / 25000) (22591 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h7 : (-12179 / 100000 : ℝ) ≤ chebPot (-33 / 40) (-1 / 40) :=
    chebPot_ge_of_sq_le (88317 / 100000) (177067 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have h8 : (-133783 / 1000000 : ℝ) ≤ chebPot (-161 / 200) (-1 / 40) :=
    chebPot_ge_of_sq_le (43603 / 50000) (43739 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma U_int_ge_half_b : (1 / 2 : ℝ) ≤ U_int (18099 / 10000) := by
  have h_eq := U_int_eq (18099 / 10000)
  have h_one : (-42169 / 200000 : ℝ) ≤ Real.log |(18099 / 10000 : ℝ) - 1| := by
    rw [show |(18099 / 10000 : ℝ) - 1| = 8099 / 10000 by norm_num]
    exact log_ge_sub_div_two_pow 0 (by norm_num) (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have h0 : (516127 / 500000 : ℝ) ≤ chebPot (-199 / 200) (18099 / 10000) :=
    chebPot_ge_of_sq_le (280739 / 100000) (561479 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h1 : (103047 / 100000 : ℝ) ≤ chebPot (-197 / 200) (18099 / 10000) :=
    chebPot_ge_of_sq_le (140119 / 50000) (280239 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h2 : (205557 / 200000 : ℝ) ≤ chebPot (-97 / 100) (18099 / 10000) :=
    chebPot_ge_of_sq_le (55897 / 20000) (22359 / 8000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h3 : (256047 / 250000 : ℝ) ≤ chebPot (-19 / 20) (18099 / 10000) :=
    chebPot_ge_of_sq_le (139239 / 50000) (69621 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h4 : (63729 / 62500 : ℝ) ≤ chebPot (-37 / 40) (18099 / 10000) :=
    chebPot_ge_of_sq_le (138607 / 50000) (277227 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h5 : (202839 / 200000 : ℝ) ≤ chebPot (-179 / 200) (18099 / 10000) :=
    chebPot_ge_of_sq_le (27569 / 10000) (55143 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h6 : (201551 / 200000 : ℝ) ≤ chebPot (-43 / 50) (18099 / 10000) :=
    chebPot_ge_of_sq_le (2739 / 1000) (54789 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h7 : (1001253 / 1000000 : ℝ) ≤ chebPot (-33 / 40) (18099 / 10000) :=
    chebPot_ge_of_sq_le (272099 / 100000) (544339 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  have h8 : (997507 / 1000000 : ℝ) ≤ chebPot (-161 / 200) (18099 / 10000) :=
    chebPot_ge_of_sq_le (33883 / 12500) (16947 / 6250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num))
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]
/-! ### Section 5: Global Potential Bound, Explicit Witness, and Main Theorem -/

private lemma U_int_ge_half_Icc {u v x : ℝ} (hu : -1 ≤ u) (hv : v < 1)
    (hsplit : ∀ j : Fin 9, v ≤ cs j ∨ cs j ≤ u)
    (hUu : (1 / 2 : ℝ) ≤ U_int u) (hUv : (1 / 2 : ℝ) ≤ U_int v)
    (hx : x ∈ Icc u v) : (1 / 2 : ℝ) ≤ U_int x :=
  (le_min hUu hUv).trans (U_int_ge_min_on_Icc hu hv hsplit hx)

private lemma U_int_ge_half {x : ℝ} (hx : x ∉ Ioo (-1 / 40 : ℝ) (18099 / 10000)) :
    (1 / 2 : ℝ) ≤ U_int x := by
  have hcases : x ≤ -1 / 40 ∨ 18099 / 10000 ≤ x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  rcases hcases with hle_a | hge_b
  · by_cases h0 : x ≤ -1
    · exact U_int_ge_half_m1.trans (U_int_ge_of_le_neg_one h0)
    · have h0' : -1 ≤ x := le_of_not_ge h0
      by_cases h1 : x ≤ -199 / 200
      · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
          (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
          U_int_ge_half_m1 U_int_ge_half_c0 ⟨h0', h1⟩
      · have h1' : -199 / 200 ≤ x := le_of_not_ge h1
        by_cases h2 : x ≤ -197 / 200
        · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
            (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
            U_int_ge_half_c0 U_int_ge_half_c1 ⟨h1', h2⟩
        · have h2' : -197 / 200 ≤ x := le_of_not_ge h2
          by_cases h3 : x ≤ -97 / 100
          · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
              (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
              U_int_ge_half_c1 U_int_ge_half_c2 ⟨h2', h3⟩
          · have h3' : -97 / 100 ≤ x := le_of_not_ge h3
            by_cases h4 : x ≤ -19 / 20
            · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                U_int_ge_half_c2 U_int_ge_half_c3 ⟨h3', h4⟩
            · have h4' : -19 / 20 ≤ x := le_of_not_ge h4
              by_cases h5 : x ≤ -37 / 40
              · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                  (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                  U_int_ge_half_c3 U_int_ge_half_c4 ⟨h4', h5⟩
              · have h5' : -37 / 40 ≤ x := le_of_not_ge h5
                by_cases h6 : x ≤ -179 / 200
                · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                    (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                    U_int_ge_half_c4 U_int_ge_half_c5 ⟨h5', h6⟩
                · have h6' : -179 / 200 ≤ x := le_of_not_ge h6
                  by_cases h7 : x ≤ -43 / 50
                  · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                      (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                      U_int_ge_half_c5 U_int_ge_half_c6 ⟨h6', h7⟩
                  · have h7' : -43 / 50 ≤ x := le_of_not_ge h7
                    by_cases h8 : x ≤ -33 / 40
                    · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                        (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                        U_int_ge_half_c6 U_int_ge_half_c7 ⟨h7', h8⟩
                    · have h8' : -33 / 40 ≤ x := le_of_not_ge h8
                      by_cases h9 : x ≤ -161 / 200
                      · exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                          (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                          U_int_ge_half_c7 U_int_ge_half_c8 ⟨h8', h9⟩
                      · have h9' : -161 / 200 ≤ x := le_of_not_ge h9
                        exact U_int_ge_half_Icc (by norm_num) (by norm_num)
                          (fun j => by rcases j with ⟨j, hj⟩; interval_cases j <;> dsimp only [cs] <;> norm_num)
                          U_int_ge_half_c8 U_int_ge_half_a ⟨h9', hle_a⟩
  · exact U_int_ge_half_b.trans (U_int_ge_of_ge_b hge_b)

private lemma exp_115_gt : (50000 : ℝ) ^ 9 < Real.exp 115 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith only [h]
  have h49 : (5 / 4 : ℝ) ^ 49 ≤ Real.exp (49 / 4) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) h1 49
    rwa [← Real.exp_nat_mul, show ((49 : ℕ) : ℝ) * (1 / 4 : ℝ) = 49 / 4 by norm_num] at hp
  have h50k : (50001 : ℝ) ≤ Real.exp (49 / 4) :=
    le_trans (by norm_num : (50001 : ℝ) ≤ (5 / 4 : ℝ) ^ 49) h49
  have h9 : (50001 : ℝ) ^ 9 ≤ Real.exp (441 / 4) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 50001) h50k 9
    rwa [← Real.exp_nat_mul, show ((9 : ℕ) : ℝ) * (49 / 4 : ℝ) = 441 / 4 by norm_num] at hp
  have hlt : (50000 : ℝ) ^ 9 < (50001 : ℝ) ^ 9 := by norm_num
  exact lt_of_lt_of_le hlt (h9.trans (Real.exp_le_exp.mpr (by norm_num)))

private lemma admissible_mul {p q : Polynomial ℝ}
    (hp : p.Monic) (hq : q.Monic)
    (hpr : (p.roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = p.natDegree)
    (hqr : (q.roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = q.natDegree) :
    (p * q).Monic ∧
      ((p * q).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = (p * q).natDegree := by
  refine ⟨hp.mul hq, ?_⟩
  rw [Polynomial.roots_mul (mul_ne_zero hp.ne_zero hq.ne_zero),
    Multiset.filter_add, Multiset.card_add, hpr, hqr,
    Polynomial.natDegree_mul hp.ne_zero hq.ne_zero]

private lemma admissible_finset_prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ)
    (hm : ∀ i ∈ s, (p i).Monic)
    (hr : ∀ i ∈ s, ((p i).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = (p i).natDegree) :
    (∏ i ∈ s, p i).Monic ∧
      ((∏ i ∈ s, p i).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card =
        (∏ i ∈ s, p i).natDegree := by
  induction s using Finset.cons_induction with
  | empty => simp [Polynomial.monic_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons ha]
    have ih' := ih (fun i hi => hm i (Finset.mem_cons_of_mem hi))
      (fun i hi => hr i (Finset.mem_cons_of_mem hi))
    exact admissible_mul (hm a (Finset.mem_cons_self a s)) ih'.1
      (hr a (Finset.mem_cons_self a s)) ih'.2

private noncomputable def witnessPoly : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) ^ (41313 * 230) *
    ∏ j : Fin 9, monicCheb (cs j) (ms j * 230)

private lemma witnessPoly_admissible :
    witnessPoly.Monic ∧
      (witnessPoly.roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = witnessPoly.natDegree := by
  unfold witnessPoly
  have hpow_eq : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230) =
      ∏ _i ∈ Finset.range (41313 * 230), (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have h1m : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).Monic := by
    rw [hpow_eq]; exact prod_X_sub_C_monic _ _
  have h1r : (((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).roots.filter
      fun x => x ∈ Icc (-1 : ℝ) 1).card =
      ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).natDegree := by
    rw [hpow_eq, prod_X_sub_C_natDegree]
    exact prod_X_sub_C_roots_card_Icc _ _ (fun _ _ => ⟨by norm_num, le_rfl⟩)
  have h2 := admissible_finset_prod Finset.univ (fun j : Fin 9 => monicCheb (cs j) (ms j * 230))
    (fun j _ => monicCheb_monic (cs j) (ms j * 230))
    (fun j _ => monicCheb_roots_card_Icc (cs_bounds j).1 (by linarith [(cs_bounds j).2]) (ms j * 230))
  exact admissible_mul h1m h2.1 h1r h2.2

private lemma witnessPoly_ne_one : witnessPoly ≠ 1 := by
  have hpow_eq : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230) =
      ∏ _i ∈ Finset.range (41313 * 230), (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have h1m : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).Monic := by
    rw [hpow_eq]; exact prod_X_sub_C_monic _ _
  have h2m : (∏ j : Fin 9, monicCheb (cs j) (ms j * 230)).Monic :=
    (admissible_finset_prod Finset.univ (fun j : Fin 9 => monicCheb (cs j) (ms j * 230))
      (fun j _ => monicCheb_monic (cs j) (ms j * 230))
      (fun j _ => monicCheb_roots_card_Icc (cs_bounds j).1
        (by linarith [(cs_bounds j).2]) (ms j * 230))).1
  have hdeg_pos : 0 < witnessPoly.natDegree := by
    unfold witnessPoly
    rw [Polynomial.natDegree_mul h1m.ne_zero h2m.ne_zero, hpow_eq,
      prod_X_sub_C_natDegree, Finset.card_range]
    omega
  intro h
  rw [h, Polynomial.natDegree_one] at hdeg_pos
  omega

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  have h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons ha, Finset.prod_cons ha]
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
      have hag : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
      have ih' := ih (fun i hi => hf0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
      exact ⟨mul_nonneg ha0 ih'.1, mul_le_mul hag ih'.2 ih'.1 (ha0.trans hag)⟩
  exact h.2

private noncomputable def totalBad : Set ℝ :=
  Ioo (-1 / 40 : ℝ) (18099 / 10000) ∪
    ⋃ j : Fin 9, badSet (cs j) (ms j * 230) (1 / 100000)

private lemma sublevel_subset_totalBad :
    {x : ℝ | |witnessPoly.eval x| < 1} ⊆ totalBad := by
  intro x hx
  by_contra hnot
  have hx_out : x ∉ Ioo (-1 / 40 : ℝ) (18099 / 10000) := fun h => hnot (Or.inl h)
  have hx_bad : ∀ j : Fin 9, x ∉ badSet (cs j) (ms j * 230) (1 / 100000) :=
    fun j h => hnot (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
  have hU : (1 / 2 : ℝ) ≤ U_int x := U_int_ge_half hx_out
  have hx_ne1 : x ≠ 1 := by
    intro h1
    apply hx_out
    rw [h1]
    constructor <;> norm_num
  have habs1_pos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx_ne1)
  have hfac1 : |((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).eval x| =
      Real.exp (((41313 * 230 : ℕ) : ℝ) * Real.log |x - 1|) := by
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      abs_pow, Real.exp_nat_mul, Real.exp_log habs1_pos]
  have hfac2 : (2 / 100000 : ℝ) ^ 9 *
      Real.exp (∑ j : Fin 9, ((ms j * 230 : ℕ) : ℝ) * chebPot (cs j) x) ≤
      |(∏ j : Fin 9, monicCheb (cs j) (ms j * 230)).eval x| := by
    rw [Polynomial.eval_prod, Finset.abs_prod]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 9)),
        2 * (1 / 100000 : ℝ) * Real.exp (((ms j * 230 : ℕ) : ℝ) * chebPot (cs j) x) ≤
          |(monicCheb (cs j) (ms j * 230)).eval x| := fun j _ =>
      abs_eval_monicCheb_ge (cs_bounds j).1 (by have := ms_pos j; omega)
        (by norm_num) (by norm_num) (hx_bad j)
    have hprod := finset_prod_le_prod Finset.univ
      (fun j _ => mul_nonneg (by norm_num) (Real.exp_pos _).le) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum] at hprod
    simpa only [show (2 : ℝ) * (1 / 100000 : ℝ) = 2 / 100000 by norm_num] using hprod
  have hprod_eval : |witnessPoly.eval x| =
      |((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * 230)).eval x| *
        |(∏ j : Fin 9, monicCheb (cs j) (ms j * 230)).eval x| := by
    unfold witnessPoly
    rw [Polynomial.eval_mul, abs_mul]
  have hexp_eq : ((41313 * 230 : ℕ) : ℝ) * Real.log |x - 1| +
      ∑ j : Fin 9, ((ms j * 230 : ℕ) : ℝ) * chebPot (cs j) x = 230 * U_int x := by
    unfold U_int
    rw [mul_add, Finset.mul_sum]
    have hsum_eq : ∑ j : Fin 9, ((ms j * 230 : ℕ) : ℝ) * chebPot (cs j) x =
        ∑ j : Fin 9, 230 * ((ms j : ℝ) * chebPot (cs j) x) :=
      Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsum_eq]
    push_cast
    ring
  have hge : (2 / 100000 : ℝ) ^ 9 * Real.exp 115 ≤ |witnessPoly.eval x| := by
    rw [hprod_eval, hfac1]
    calc (2 / 100000 : ℝ) ^ 9 * Real.exp 115
        ≤ (2 / 100000 : ℝ) ^ 9 * Real.exp (230 * U_int x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hU])) (by positivity)
      _ = Real.exp (((41313 * 230 : ℕ) : ℝ) * Real.log |x - 1|) *
          ((2 / 100000 : ℝ) ^ 9 *
            Real.exp (∑ j : Fin 9, ((ms j * 230 : ℕ) : ℝ) * chebPot (cs j) x)) := by
          rw [← hexp_eq, Real.exp_add]; ring
      _ ≤ Real.exp (((41313 * 230 : ℕ) : ℝ) * Real.log |x - 1|) *
          |(∏ j : Fin 9, monicCheb (cs j) (ms j * 230)).eval x| :=
          mul_le_mul_of_nonneg_left hfac2 (Real.exp_pos _).le
  have hgt1 : (1 : ℝ) < (2 / 100000 : ℝ) ^ 9 * Real.exp 115 := by
    calc (1 : ℝ) = (2 / 100000 : ℝ) ^ 9 * (50000 : ℝ) ^ 9 := by norm_num
      _ < (2 / 100000 : ℝ) ^ 9 * Real.exp 115 :=
          mul_lt_mul_of_pos_left exp_115_gt (by positivity)
  have hx' : |witnessPoly.eval x| < 1 := hx
  linarith only [hge, hgt1, hx']

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, Finset.sum_cons ha,
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ENNReal.ofReal_add (hf a (Finset.mem_cons_self a s))
        (Finset.sum_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))]

private lemma sum_R_eq : ∑ j : Fin 9, (cs j + 1) / 2 = (395 / 1000 : ℝ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  simp only [cs, Fin.val_zero, Fin.val_succ]
  norm_num

private lemma ofReal_lt_1835 :
    ENNReal.ofReal (183495 / 100000 : ℝ) < (1.835 : ℝ≥0∞) := by
  have h1 : ENNReal.ofReal (183495 / 100000 : ℝ) = ((183495 / 100000 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  have h2 : ((1.835 : ℝ≥0) : ℝ≥0∞) = (1.835 : ℝ≥0∞) := rfl
  have h3 : (1.835 : ℝ≥0) = (1835 / 1000 : ℝ≥0) := by norm_num
  rw [h1, ← h2, ENNReal.coe_lt_coe, h3, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

private lemma volume_witnessPoly_lt :
    volume {x : ℝ | |witnessPoly.eval x| < 1} < (1.835 : ℝ≥0∞) := by
  have hunion : (⋃ j : Fin 9, badSet (cs j) (ms j * 230) (1 / 100000)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin 9)), badSet (cs j) (ms j * 230) (1 / 100000) := by
    ext x; simp
  have hbad_le : volume (⋃ j : Fin 9, badSet (cs j) (ms j * 230) (1 / 100000)) ≤
      ENNReal.ofReal (∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000)) := by
    rw [hunion]
    calc volume (⋃ j ∈ (Finset.univ : Finset (Fin 9)),
            badSet (cs j) (ms j * 230) (1 / 100000))
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin 9)),
            volume (badSet (cs j) (ms j * 230) (1 / 100000)) :=
          volume_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 9)),
            ENNReal.ofReal (Real.pi * ((cs j + 1) / 2) * (1 / 100000)) :=
          Finset.sum_le_sum fun j _ =>
            volume_badSet_le (cs_bounds j).1 (by have := ms_pos j; omega) (by norm_num)
      _ = ENNReal.ofReal (∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000)) :=
          ofReal_finset_sum Finset.univ fun j _ => by
            have hR : 0 < (cs j + 1) / 2 := by linarith [(cs_bounds j).1]
            positivity
  have hsum_bound : (18349 / 10000 : ℝ) +
      ∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000) ≤ 183495 / 100000 := by
    have hfac : ∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000) =
        Real.pi * (1 / 100000) * ∑ j : Fin 9, (cs j + 1) / 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, sum_R_eq]
    linarith [Real.pi_lt_four]
  have hIoo : volume (Ioo (-1 / 40 : ℝ) (18099 / 10000)) = ENNReal.ofReal (18349 / 10000) := by
    rw [Real.volume_Ioo]
    congr 1; norm_num
  have hsum_nonneg : 0 ≤ ∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000) :=
    Finset.sum_nonneg fun j _ => by
      have hR : 0 < (cs j + 1) / 2 := by linarith [(cs_bounds j).1]
      positivity
  calc volume {x : ℝ | |witnessPoly.eval x| < 1}
      ≤ volume totalBad := measure_mono sublevel_subset_totalBad
    _ ≤ volume (Ioo (-1 / 40 : ℝ) (18099 / 10000)) +
        volume (⋃ j : Fin 9, badSet (cs j) (ms j * 230) (1 / 100000)) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (18349 / 10000) +
        ENNReal.ofReal (∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000)) := by
        rw [hIoo]; exact add_le_add le_rfl hbad_le
    _ = ENNReal.ofReal ((18349 / 10000 : ℝ) +
        ∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000)) :=
        (ENNReal.ofReal_add (by norm_num) hsum_nonneg).symm
    _ ≤ ENNReal.ofReal (183495 / 100000 : ℝ) := ENNReal.ofReal_le_ofReal hsum_bound
    _ < (1.835 : ℝ≥0∞) := ofReal_lt_1835

/-- The infimum of `volume {x | |f.eval x| < 1}` over all non-constant monic real polynomials `f`
whose roots all lie in `[-1, 1]` is strictly less than `1.835`. -/
theorem erdos_1038.variants.inf_upperBound :
    ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
      (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
      volume {x | |f.1.eval x| < 1} < 1.835 :=
  lt_of_le_of_lt
    (iInf_le (fun f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
      (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree} =>
        volume {x | |f.1.eval x| < 1})
      ⟨witnessPoly, witnessPoly_admissible.1, witnessPoly_ne_one, witnessPoly_admissible.2⟩)
    volume_witnessPoly_lt

end Erdos1038
