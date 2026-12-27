/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.

Notice on reused statement:
The theorem statement `Green82.green_82_upper_bound` is taken verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/82.lean`,
Copyright 2026 The Formal Conjectures Authors), licensed under the Apache License, Version 2.0:
    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib

/-!
# Ben Green's Open Problem 82 — Upper Bound

Kernel-verified proof of `Green82.green_82_upper_bound` (Littlewood's 1968 cosine-polynomial
zero problem; upper bound due to Juškevičius and Sahasrabudhe, 2020, `arXiv:2005.01695`,
Theorem 1.1):
there exists `C > 0` such that for every `n ≥ 1`, there is a set `A : Finset ℤ` of cardinality `n`
whose cosine polynomial `θ ↦ ∑ a ∈ A, cos (2 * π * a * θ)` has at most
`⌊C * (n * log n) ^ (2 / 3)⌋₊` zeros in `[0, 1)`.

## Proof Overview (Elementary Real-Analytic Formalization)
1. **Small `n` (`1 ≤ n < 2^120`):**
   - For `n = 1`, `A = {0}` has no zeros.
   - For `2 ≤ n < 2^120`, `A = {0, 1, ..., n - 1}` yields a degree-`(n - 1)` cosine polynomial
     with at most `2 * (n - 1)` zeros in `[0, 1)` via a complex polynomial root bound.
2. **Large `n ≥ 2^120`:**
   - Set `m = ⌊(n * log n)^(2 / 3)⌋₊`. For each `ε : Fin (m + 1) → Bool`, define
     `g_ε(x) = ∑_{k=0}^m ε_k cos(k x)` and `E(m, ε) = {x ∈ (0, π] | |g_ε(x) - 1/2| < 1 / (2 sin(x/2))}`.
   - **1D Esseen anti-concentration (purely real):** using the triangle kernel
     `∫_{-1}^1 (1 - |t|) cos(t u) dt = 2 (1 - cos u) / u^2`, Rademacher product averaging,
     `|cos u| ≤ exp(-u^2 / 2)`, and an elementary `1 / (a t^2)` Gaussian tail bound, we find
     a deterministic `ε` with `volume(E(m, ε)) ≤ 100 * log m / √m`.
   - Choose `M = n + #{k | ε_k = true} - 1` so `A = {0, ..., M} \ {k ≤ m | ε_k = true}` has
     exact cardinality `n` and `f(x) = ∑_{a ∈ A} cos(a x) = D_M(x) - g_ε(x)`.
   - **Zeros near `0` (`[0, C_0 / M]`):** elementary iterated Rolle with a monic polynomial
     interpolant yields at most `3 * C_0 = O(1)` zeros (no Jensen formula or Erdős–Turán).
   - **Short-interval bound on `[C_0 / M, π]`:** recursive polynomial representation of all
     derivatives of `1 / sin(x / 2)` (no Cauchy integral formula), Leibniz rule on `D_M`,
     midpoint square-sum lower bound for `sin`, and iterated Rolle with `t = 4` (`r ≤ 6`) show
     every interval of length `δ / M` (`δ = 1 / 512`) has at most `5` zeros of `f`.
   - **Decomposition by boundary points:** `|g_ε(x) - 1/2| = 1 / (2 sin(x/2))` has at most
     `8 m + 4` solutions in `(0, π]`. Sorting them splits `[C_0 / M, π]` into open intervals
     either zero-free for `f` or contained in `E(m, ε)`, yielding
     `Z_{[0, π]}(f) ≤ O(M * volume(E(m, ε)) + m) = O((n * log n)^(2/3))`.
-/

@[expose] public section

open Filter Real Set MeasureTheory
open scoped Finset ENNReal

namespace Green82

/-! ### Section 1: Elementary Real & Trigonometric Inequalities -/

lemma le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hc : ContinuousOn F (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 ≤ F' x) : F p ≤ F q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hlt hc hd
    have h0 : 0 ≤ (F q - F p) / (q - p) := hc_eq ▸ hpos c hc_mem
    have hsub : 0 ≤ F q - F p :=
      (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by linarith)
    linarith

lemma le_of_hasDerivAt_nonpos {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hc : ContinuousOn F (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hneg : ∀ x ∈ Ioo p q, F' x ≤ 0) : F q ≤ F p := by
  have h := le_of_hasDerivAt_nonneg hpq hc.neg (fun x hx => (hd x hx).neg)
    (fun x hx => neg_nonneg.mpr (hneg x hx))
  simpa only [Pi.neg_apply, neg_le_neg_iff] using h

lemma ge_zero_of_concave {F F' F'' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hc : ContinuousOn F (Icc p q))
    (hd1 : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hd2 : ∀ x ∈ Ioo p q, HasDerivAt F' (F'' x) x)
    (hconc : ∀ x ∈ Ioo p q, F'' x ≤ 0)
    (hp : 0 ≤ F p) (hq : 0 ≤ F q) : ∀ x ∈ Icc p q, 0 ≤ F x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpx
  · exact hp
  rcases eq_or_lt_of_le hx.2 with rfl | hxq
  · exact hq
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope F F' hpx
    (hc.mono (Icc_subset_Icc_right hx.2))
    (fun t ht => hd1 t ⟨ht.1, ht.2.trans hxq⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope F F' hxq
    (hc.mono (Icc_subset_Icc_left hx.1))
    (fun t ht => hd1 t ⟨hpx.trans ht.1, ht.2⟩)
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hF'c : ContinuousOn F' (Icc c₁ c₂) := fun t ht =>
    (hd2 t ⟨hc₁.1.trans_le ht.1, ht.2.trans_lt hc₂.2⟩).continuousAt.continuousWithinAt
  have hF'le : F' c₂ ≤ F' c₁ := le_of_hasDerivAt_nonpos hc₁₂.le hF'c
    (fun t ht => hd2 t ⟨hc₁.1.trans ht.1, ht.2.trans hc₂.2⟩)
    (fun t ht => hconc t ⟨hc₁.1.trans ht.1, ht.2.trans hc₂.2⟩)
  rw [hslope₁, hslope₂] at hF'le
  have h1 : 0 < x - p := sub_pos.mpr hpx
  have h2 : 0 < q - x := sub_pos.mpr hxq
  have hcross : (F q - F x) * (x - p) ≤ (F x - F p) * (q - x) := by
    have hmul := mul_le_mul_of_nonneg_right hF'le (mul_pos h1 h2).le
    have hL : (F q - F x) / (q - x) * ((x - p) * (q - x)) = (F q - F x) * (x - p) := by
      field_simp [h2.ne']
    have hR : (F x - F p) / (x - p) * ((x - p) * (q - x)) = (F x - F p) * (q - x) := by
      field_simp [h1.ne']
    linarith
  have hqp : 0 < q - p := sub_pos.mpr (hpx.trans hxq)
  have hFx : F q * (x - p) + F p * (q - x) ≤ F x * (q - p) := by linarith
  have hnonneg : 0 ≤ F q * (x - p) + F p * (q - x) :=
    add_nonneg (mul_nonneg hq h1.le) (mul_nonneg hp h2.le)
  nlinarith

lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := le_of_hasDerivAt_nonneg (F := fun u => u - Real.sin u)
    (F' := fun u => 1 - Real.cos u) ht
    (continuous_id.sub Real.continuous_sin).continuousOn
    (fun u _ => (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))
    (fun u _ => by linarith [Real.cos_le_one u])
  simp only [sub_zero, Real.sin_zero] at h
  linarith

lemma one_sub_sq_div_two_le_cos (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have h1 := h (-t) (neg_nonneg.mpr ht)
      simpa [Real.cos_neg] using h1
  intro u hu
  have hmono := le_of_hasDerivAt_nonneg (F := fun s => Real.cos s - (1 - s ^ 2 / 2))
    (F' := fun s => s - Real.sin s) hu
    (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    (fun s _ => by
      have h1 := Real.hasDerivAt_cos s
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-s) s := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1
          norm_num
        simpa using hp.const_sub 1
      convert h1.sub h2 using 1; ring)
    (fun s hs => by linarith [sin_le_self_of_nonneg hs.1.le])
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, sub_self] at hmono
  linarith

lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono := le_of_hasDerivAt_nonneg (F := fun s => Real.sin s - (s - s ^ 3 / 6))
    (F' := fun s => Real.cos s - (1 - s ^ 2 / 2)) ht
    (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    (fun s _ => by
      have h1 := Real.hasDerivAt_sin s
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (s ^ 2 / 2) s := by
          have := (hasDerivAt_pow 3 s).div_const 6
          convert this using 1; ring
        exact (hasDerivAt_id' s).sub hp
      exact h1.sub h2)
    (fun s _ => by linarith [one_sub_sq_div_two_le_cos s])
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at hmono
  linarith

lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have h1 := h (-t) (neg_nonneg.mpr ht)
      rw [Real.cos_neg] at h1
      have h2 : (-t) ^ 2 = t ^ 2 := by ring
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      rwa [h2, h4] at h1
  intro u hu
  have hmono := le_of_hasDerivAt_nonneg
    (F := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
    (F' := fun s => Real.sin s - (s - s ^ 3 / 6)) hu
    (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
      ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    (fun s _ => by
      have hp2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-s) s := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1
          norm_num
        simpa using hp.const_sub 1
      have hp4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (s ^ 3 / 6) s := by
        have := (hasDerivAt_pow 4 s).div_const 24
        convert this using 1; ring
      have h1 := (hp2.add hp4).sub (Real.hasDerivAt_cos s)
      convert h1 using 1; ring)
    (fun s hs => by linarith [sub_cube_div_six_le_sin hs.1.le])
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hmono
  linarith

lemma half_mul_le_sin_of_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) :
    t / 2 ≤ Real.sin t := by
  have h := ge_zero_of_concave
    (F := fun u => Real.sin u - u / 2)
    (F' := fun u => Real.cos u - 1 / 2)
    (F'' := fun u => -Real.sin u)
    (by linarith [Real.pi_pos])
    (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
    (fun u _ => by
      have := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).div_const 2)
      exact this)
    (fun u _ => by
      have h := (Real.hasDerivAt_cos u).sub (hasDerivAt_const u (1 / 2 : ℝ))
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.sub_apply]))
    (fun u hu => by
      have hpos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      linarith)
    (by simp)
    (by rw [Real.sin_pi_div_two]; linarith [Real.pi_lt_four])
    t ht
  linarith

lemma quarter_le_sin_half {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π) :
    x / 4 ≤ Real.sin (x / 2) := by
  have h := half_mul_le_sin_of_Icc (t := x / 2) ⟨by linarith, by linarith⟩
  linarith

lemma abs_cos_le_exp_neg_sq_div_two {u : ℝ} (hu : |u| ≤ 1) :
    |Real.cos u| ≤ Real.exp (-(u ^ 2 / 2)) := by
  have hcos_pos : 0 ≤ Real.cos u := by
    have h1 := one_sub_sq_div_two_le_cos u
    have hsq : u ^ 2 ≤ 1 := by
      have : |u| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg u]
      simpa [sq_abs] using this
    linarith
  rw [abs_of_nonneg hcos_pos]
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) by
    rcases le_total 0 u with hu0 | hu0
    · exact h u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    · have h1 := h (-u) (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)
      simpa [Real.cos_neg] using h1
  intro t ht0 ht1
  have hk_nonpos : ∀ s ∈ Icc (0 : ℝ) 1, s * Real.cos s - Real.sin s ≤ 0 := by
    intro s hs
    have hmono := le_of_hasDerivAt_nonpos
      (F := fun y => y * Real.cos y - Real.sin y)
      (F' := fun y => -(y * Real.sin y))
      hs.1
      ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn
      (fun y _ => by
        have h1 := (hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)
        have h2 := h1.sub (Real.hasDerivAt_sin y)
        convert h2 using 1; ring)
      (fun y hy => by
        have hsin : 0 < Real.sin y :=
          Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, hs.2, Real.pi_gt_three])
        nlinarith [hy.1])
    simp only [zero_mul, Real.sin_zero, sub_self] at hmono
    exact hmono
  have hprod : Real.exp (t ^ 2 / 2) * Real.cos t ≤ 1 := by
    have hmono := le_of_hasDerivAt_nonpos
      (F := fun y => Real.exp (y ^ 2 / 2) * Real.cos y)
      (F' := fun y => Real.exp (y ^ 2 / 2) * (y * Real.cos y - Real.sin y))
      ht0
      ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).mul
        Real.continuous_cos).continuousOn
      (fun y _ => by
        have hp : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1
          norm_num
        have hexp : HasDerivAt (fun z : ℝ => Real.exp (z ^ 2 / 2))
            (Real.exp (y ^ 2 / 2) * y) y := hp.exp
        have h1 := hexp.mul (Real.hasDerivAt_cos y)
        convert h1 using 1; ring)
      (fun y hy =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hk_nonpos y ⟨hy.1.le, hy.2.le.trans ht1⟩))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, Real.cos_zero, mul_one] at hmono
    exact hmono
  have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hprod hexp_pos.le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    exact hexp1
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt

lemma pow_lt_factorial_of_three_mul {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ (3 * K) < ((3 * K).factorial : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
  have hterm : (2 * (K : ℝ)) ^ (3 * K) / ((3 * K).factorial : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hnonneg (3 * K + 1)
    have hmem : 3 * K ∈ Finset.range (3 * K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hle : (2 * (K : ℝ)) ^ (3 * K) / ((3 * K).factorial : ℝ) ≤
        ∑ i ∈ Finset.range (3 * K + 1), (2 * (K : ℝ)) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (2 * (K : ℝ)) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hexp_lt : Real.exp (2 * (K : ℝ)) < (2 : ℝ) ^ (3 * K) := by
    have he2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have heq1 : Real.exp (2 * (K : ℝ)) = (Real.exp 2) ^ K := by
      rw [← Real.exp_nat_mul]; ring_nf
    have heq2 : (2 : ℝ) ^ (3 * K) = (8 : ℝ) ^ K := by
      rw [pow_mul]; norm_num
    rw [heq1, heq2]
    exact pow_lt_pow_left₀ he2 (Real.exp_pos 2).le (by omega)
  have hfact_pos : (0 : ℝ) < ((3 * K).factorial : ℝ) := by positivity
  have hlt : (2 * (K : ℝ)) ^ (3 * K) / ((3 * K).factorial : ℝ) < (2 : ℝ) ^ (3 * K) :=
    lt_of_le_of_lt hterm hexp_lt
  rw [mul_pow, mul_div_assoc] at hlt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 * K) := by positivity
  have hdiv : (K : ℝ) ^ (3 * K) / ((3 * K).factorial : ℝ) < 1 := by
    nlinarith
  rwa [div_lt_one hfact_pos] at hdiv

lemma log_le_ten_mul_rpow_tenth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 10 : ℝ)) ≤ x ^ (1 / 10 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-! ### Section 2: `HasDerivSeq`, Iterated Rolle, Lemma 2.2, and Leibniz Rule -/

def HasDerivSeq (F : ℕ → ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ U, HasDerivAt (F k) (F (k + 1) x) x

lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma hasDerivAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : HasDerivAt (fun y => f a y + ∑ i ∈ s, f i y) (f' a + ∑ i ∈ s, f' i) x :=
      (h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply])
    rw [Finset.sum_insert (f := f') ha]
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Finset.sum_insert (f := fun i => f i y) ha)

lemma hasDerivSeq_unique {F G : ℕ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hF : HasDerivSeq F U) (hG : HasDerivSeq G U)
    (h0 : ∀ x ∈ U, F 0 x = G 0 x) : ∀ k : ℕ, ∀ x ∈ U, F k x = G k x := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro x hx
    have hev : F k =ᶠ[nhds x] G k :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy => ih y hy⟩
    have h1 : HasDerivAt (G k) (F (k + 1) x) x := (hF k x hx).congr_of_eventuallyEq hev.symm
    exact h1.unique (hG k x hx)

lemma hasDerivSeq_const_mul {F : ℕ → ℝ → ℝ} {U : Set ℝ} (c : ℝ)
    (hF : HasDerivSeq F U) : HasDerivSeq (fun k x => c * F k x) U :=
  fun k x hx => (hF k x hx).const_mul c

lemma hasDerivSeq_sub {F G : ℕ → ℝ → ℝ} {U : Set ℝ}
    (hF : HasDerivSeq F U) (hG : HasDerivSeq G U) :
    HasDerivSeq (fun k x => F k x - G k x) U :=
  fun k x hx => (hF k x hx).sub (hG k x hx)

lemma hasDerivSeq_sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ → ℝ} {U : Set ℝ}
    (hF : ∀ i ∈ s, HasDerivSeq (F i) U) :
    HasDerivSeq (fun k x => ∑ i ∈ s, F i k x) U :=
  fun k x hx => hasDerivAt_finset_sum (fun i hi => hF i hi k x hx)

lemma hasDerivSeq_shift {F : ℕ → ℝ → ℝ} {U : Set ℝ} (m : ℕ)
    (hF : HasDerivSeq F U) : HasDerivSeq (fun k x => F (k + m) x) U :=
  fun k x hx => by
    simpa [Nat.succ_add] using hF (k + m) x hx

lemma hasDerivSeq_leibniz {A B : ℕ → ℝ → ℝ} {U : Set ℝ}
    (hA : HasDerivSeq A U) (hB : HasDerivSeq B U) :
    HasDerivSeq (fun k x => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * A (k - i) x * B i x) U := by
  intro k x hx
  have hterm : ∀ i ∈ Finset.range (k + 1),
      HasDerivAt (fun y => (k.choose i : ℝ) * A (k - i) y * B i y)
        ((k.choose i : ℝ) * A (k + 1 - i) x * B i x +
         (k.choose i : ℝ) * A (k - i) x * B (i + 1) x) x := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := ((hA (k - i) x hx).const_mul (k.choose i : ℝ)).mul (hB i x hx)
    have hsub : k - i + 1 = k + 1 - i := (Nat.sub_add_comm hik).symm
    rw [hsub] at h1
    convert h1 using 1
  have hsum := hasDerivAt_finset_sum hterm
  convert hsum using 1
  dsimp only
  rw [Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]
  have hpascal :
      ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) * A (k - i) x * B (i + 1) x =
      (∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : ℝ) * A (k - i) x * B (i + 1) x) +
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A (k - i) x * B (i + 1) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((k + 1).choose (i + 1) : ℝ) = (k.choose i : ℝ) + (k.choose (i + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ k i
    rw [hc]; ring
  rw [hpascal]
  have hshift :
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A (k + 1 - i) x * B i x =
      (∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : ℝ) * A (k - i) x * B (i + 1) x) +
      A (k + 1) x * B 0 x := by
    rw [Finset.sum_range_succ' (fun i => (k.choose i : ℝ) * A (k + 1 - i) x * B i x) k]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    congr 1
    rw [Finset.sum_range_succ (fun i => (k.choose (i + 1) : ℝ) * A (k - i) x * B (i + 1) x) k,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  linarith

noncomputable def cosSeq (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  a ^ k * Real.cos (a * x + (k : ℝ) * (π / 2))

lemma hasDerivSeq_cos (a : ℝ) : HasDerivSeq (cosSeq a) Set.univ := by
  intro k x _
  unfold cosSeq
  have hlin : HasDerivAt (fun y : ℝ => a * y + (k : ℝ) * (π / 2)) a x := by
    have h := ((hasDerivAt_id' x).const_mul a).add (hasDerivAt_const x ((k : ℝ) * (π / 2)))
    rw [mul_one, add_zero] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply])
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (a * y + (k : ℝ) * (π / 2)))
      (-Real.sin (a * x + (k : ℝ) * (π / 2)) * a) x := hlin.cos
  have hmul := hcos.const_mul (a ^ k)
  convert hmul using 1
  have hshift : a * x + ((k + 1 : ℕ) : ℝ) * (π / 2) = (a * x + (k : ℝ) * (π / 2)) + π / 2 := by
    push_cast; ring
  rw [hshift, Real.cos_add_pi_div_two, pow_succ]
  ring

noncomputable def sinSeq (T : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  T ^ k * Real.sin (T * x + (k : ℝ) * (π / 2))

lemma hasDerivSeq_sin (T : ℝ) : HasDerivSeq (sinSeq T) Set.univ := by
  intro k x _
  unfold sinSeq
  have hlin : HasDerivAt (fun y : ℝ => T * y + (k : ℝ) * (π / 2)) T x := by
    have h := ((hasDerivAt_id' x).const_mul T).add (hasDerivAt_const x ((k : ℝ) * (π / 2)))
    rw [mul_one, add_zero] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply])
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (T * y + (k : ℝ) * (π / 2)))
      (Real.cos (T * x + (k : ℝ) * (π / 2)) * T) x := hlin.sin
  have hmul := hsin.const_mul (T ^ k)
  convert hmul using 1
  have hshift : T * x + ((k + 1 : ℕ) : ℝ) * (π / 2) = (T * x + (k : ℝ) * (π / 2)) + π / 2 := by
    push_cast; ring
  rw [hshift, Real.sin_add_pi_div_two, pow_succ]
  ring

lemma hasDerivAt_polynomial_eval (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => P.eval y) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.derivative_add, Polynomial.eval_add]
    exact (ihp.add ihq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Polynomial.eval_add])
  | monomial n a =>
    cases n with
    | zero =>
      simpa [Polynomial.monomial_zero_left, Polynomial.derivative_C] using hasDerivAt_const x a
    | succ n =>
      have hp : HasDerivAt (fun y : ℝ => a * y ^ (n + 1))
          (a * (((n + 1 : ℕ) : ℝ) * x ^ n)) x := by
        convert (hasDerivAt_pow (n + 1) x).const_mul a using 1
        rw [Nat.add_sub_cancel]
      convert hp using 1
      · ext y; simp [Polynomial.eval_monomial]
      · simp [Polynomial.eval_monomial]; ring

noncomputable def polySeq (P : Polynomial ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.derivative^[k] P).eval x

lemma hasDerivSeq_poly (P : Polynomial ℝ) : HasDerivSeq (polySeq P) Set.univ := by
  intro k x _
  unfold polySeq
  simpa [Function.iterate_succ_apply'] using hasDerivAt_polynomial_eval (Polynomial.derivative^[k] P) x

lemma exists_strictMono_zeros_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    {z : Fin (m + 1) → ℝ} (hz_mono : StrictMono z)
    (hz_mem : ∀ i, z i ∈ Icc a b) (hz_zero : ∀ i, f (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧ (∀ i, w i ∈ Icc a b) ∧ (∀ i, f' (w i) = 0) := by
  have hstep : ∀ i : Fin m, ∃ c ∈ Ioo (z i.castSucc) (z i.succ), f' c = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hz_mono (Fin.castSucc_lt_succ (i := i))
    have hsub : Icc (z i.castSucc) (z i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hz_mem i.castSucc).1 (hz_mem i.succ).2
    have hsub_oo : Ioo (z i.castSucc) (z i.succ) ⊆ Ioo a b := fun t ht =>
      ⟨(hz_mem i.castSucc).1.trans_lt ht.1, ht.2.trans_le (hz_mem i.succ).2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt (hc.mono hsub)
      (fun t ht => hd t (hsub_oo ht))
    refine ⟨c, hc_mem, ?_⟩
    rw [hc_eq, hz_zero i.succ, hz_zero i.castSucc, sub_self, zero_div]
  choose w hw_mem hw_zero using hstep
  refine ⟨w, ?_, ?_, hw_zero⟩
  · intro i j hij
    have hle : z i.succ ≤ z j.castSucc := hz_mono.monotone (by
      change (i.val + 1 : ℕ) ≤ j.val; exact Nat.succ_le_of_lt hij)
    exact (hw_mem i).2.trans_le (hle.trans (hw_mem j).1.le)
  · intro i
    exact ⟨(hz_mem i.castSucc).1.trans (hw_mem i).1.le,
           (hw_mem i).2.le.trans (hz_mem i.succ).2⟩

lemma hasDerivSeq_exists_strictMono_zeros {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF : HasDerivSeq F (Icc a b)) :
    ∀ k : ℕ, ∀ {m n : ℕ}, m + k = n →
      ∀ z : Fin n → ℝ, StrictMono z →
        (∀ i, z i ∈ Icc a b) → (∀ i, F 0 (z i) = 0) →
        ∃ w : Fin m → ℝ, StrictMono w ∧ (∀ i, w i ∈ Icc a b) ∧ (∀ i, F k (w i) = 0) := by
  intro k
  induction k with
  | zero =>
    intro m n hn z hz_mono hz_mem hz_zero
    subst hn
    exact ⟨z, hz_mono, hz_mem, hz_zero⟩
  | succ k ih =>
    intro m n hn z hz_mono hz_mem hz_zero
    obtain ⟨w, hw_mono, hw_mem, hw_zero⟩ := ih (m := m + 1) (by omega) z hz_mono hz_mem hz_zero
    have hc : ContinuousOn (F k) (Icc a b) := fun x hx =>
      (hF k x hx).continuousAt.continuousWithinAt
    exact exists_strictMono_zeros_of_hasDerivAt hc
      (fun x hx => hF k x ⟨hx.1.le, hx.2.le⟩) hw_mono hw_mem hw_zero

lemma hasDerivSeq_abs_le_of_zeros {a b : ℝ} (hab : a ≤ b) :
    ∀ ℓ : ℕ, ∀ F : ℕ → ℝ → ℝ, HasDerivSeq F (Icc a b) →
      (∃ z : Fin ℓ → ℝ, StrictMono z ∧ (∀ i, z i ∈ Icc a b) ∧ (∀ i, F 0 (z i) = 0)) →
      ∀ x ∈ Icc a b, ∃ y ∈ Icc a b, |F 0 x| ≤ (b - a) ^ ℓ * |F ℓ y| := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro F _ _ x hx
    exact ⟨x, hx, by simp⟩
  | succ ℓ ih =>
    intro F hF ⟨z, hz_mono, hz_mem, hz_zero⟩ x hx
    have ht0_mem : z 0 ∈ Icc a b := hz_mem 0
    have ht0_zero : F 0 (z 0) = 0 := hz_zero 0
    have hc : ContinuousOn (F 0) (Icc a b) := fun t ht =>
      (hF 0 t ht).continuousAt.continuousWithinAt
    have hstep1 : ∃ s₁ ∈ Icc a b, |F 0 x| ≤ (b - a) * |F 1 s₁| := by
      rcases lt_trichotomy x (z 0) with hlt | heq | hgt
      · have hsub : Icc x (z 0) ⊆ Icc a b := Icc_subset_Icc hx.1 ht0_mem.2
        obtain ⟨s₁, hs₁, hslope⟩ := exists_hasDerivAt_eq_slope (F 0) (F 1) hlt (hc.mono hsub)
          (fun t ht => hF 0 t (hsub ⟨ht.1.le, ht.2.le⟩))
        have hs₁_mem : s₁ ∈ Icc a b := hsub ⟨hs₁.1.le, hs₁.2.le⟩
        have hF0x : F 0 x = -(F 1 s₁ * (z 0 - x)) := by
          rw [ht0_zero, zero_sub] at hslope
          have hne : z 0 - x ≠ 0 := (sub_pos.mpr hlt).ne'
          have := congrArg (fun v => v * (z 0 - x)) hslope
          field_simp [hne] at this
          linarith
        refine ⟨s₁, hs₁_mem, ?_⟩
        rw [hF0x, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        have hlen : z 0 - x ≤ b - a := by linarith [hx.1, ht0_mem.2]
        nlinarith [abs_nonneg (F 1 s₁)]
      · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
        rw [heq, ht0_zero, abs_zero]
        exact mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg _)
      · have hsub : Icc (z 0) x ⊆ Icc a b := Icc_subset_Icc ht0_mem.1 hx.2
        obtain ⟨s₁, hs₁, hslope⟩ := exists_hasDerivAt_eq_slope (F 0) (F 1) hgt (hc.mono hsub)
          (fun t ht => hF 0 t (hsub ⟨ht.1.le, ht.2.le⟩))
        have hs₁_mem : s₁ ∈ Icc a b := hsub ⟨hs₁.1.le, hs₁.2.le⟩
        have hF0x : F 0 x = F 1 s₁ * (x - z 0) := by
          rw [ht0_zero, sub_zero] at hslope
          have hne : x - z 0 ≠ 0 := (sub_pos.mpr hgt).ne'
          have := congrArg (fun v => v * (x - z 0)) hslope
          field_simp [hne] at this
          linarith
        refine ⟨s₁, hs₁_mem, ?_⟩
        rw [hF0x, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
        have hlen : x - z 0 ≤ b - a := by linarith [ht0_mem.1, hx.2]
        nlinarith [abs_nonneg (F 1 s₁)]
    obtain ⟨s₁, hs₁_mem, hbound1⟩ := hstep1
    obtain ⟨w, hw_mono, hw_mem, hw_zero⟩ := exists_strictMono_zeros_of_hasDerivAt hc
      (fun t ht => hF 0 t ⟨ht.1.le, ht.2.le⟩) hz_mono hz_mem hz_zero
    obtain ⟨y, hy_mem, hbound2⟩ := ih (fun k t => F (k + 1) t) (hasDerivSeq_shift 1 hF)
      ⟨w, hw_mono, hw_mem, hw_zero⟩ s₁ hs₁_mem
    refine ⟨y, hy_mem, ?_⟩
    have hmul : (b - a) * |F 1 s₁| ≤ (b - a) * ((b - a) ^ ℓ * |F (ℓ + 1) y|) :=
      mul_le_mul_of_nonneg_left hbound2 (sub_nonneg.mpr hab)
    calc |F 0 x| ≤ (b - a) * |F 1 s₁| := hbound1
      _ ≤ (b - a) * ((b - a) ^ ℓ * |F (ℓ + 1) y|) := hmul
      _ = (b - a) ^ (ℓ + 1) * |F (ℓ + 1) y| := by rw [pow_succ']; ring

lemma exists_finset_card_of_infinite {S : Set ℝ} (hS : S.Infinite) :
    ∀ k : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧ F.card = k := by
  classical
  intro k
  induction k with
  | zero => exact ⟨∅, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨F, hFS, hcard⟩ := ih
    have hne : (S \ (F : Set ℝ)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hS (F.finite_toSet.subset hempty)
    obtain ⟨x, hxS, hxF⟩ := hne
    have hxF' : x ∉ F := by simpa using hxF
    refine ⟨insert x F, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact hxS
      · exact hFS hyF
    · rw [Finset.card_insert_of_notMem hxF', hcard]

lemma ncard_le_of_no_strictMono {S : Set ℝ} {K : ℕ}
    (hno : ∀ z : Fin (K + 1) → ℝ, StrictMono z → (∀ i, z i ∈ S) → False) :
    S.Finite ∧ S.ncard ≤ K := by
  classical
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hcard⟩ := exists_finset_card_of_infinite hinf (K + 1)
    let e := F.orderEmbOfFin hcard
    exact hno e e.strictMono (fun i => hFS (Finset.orderEmbOfFin_mem F hcard i))
  refine ⟨hfin, ?_⟩
  by_contra hgt
  have hle : K + 1 ≤ hfin.toFinset.card := by
    have hnc : S.ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    omega
  obtain ⟨F, hFsub, hcard⟩ := Finset.exists_subset_card_eq hle
  let e := F.orderEmbOfFin hcard
  refine hno e e.strictMono (fun i => ?_)
  have hmem : e i ∈ hfin.toFinset := hFsub (Finset.orderEmbOfFin_mem F hcard i)
  exact hfin.mem_toFinset.mp hmem

/-! ### Section 3: Elementary Rolle Zero Bound Near `0` (on `[0, C₀ / M]`) -/

lemma iterated_derivative_add (p q : Polynomial ℝ) :
    ∀ k : ℕ, Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]

lemma iterated_derivative_C_mul (a : ℝ) (p : Polynomial ℝ) :
    ∀ k : ℕ, Polynomial.derivative^[k] (Polynomial.C a * p) =
      Polynomial.C a * Polynomial.derivative^[k] p := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

lemma iterated_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iterated_derivative_add, ih]

lemma iterated_derivative_X_pow_lt :
    ∀ k d : ℕ, d < k → Polynomial.derivative^[k] (Polynomial.X ^ d : Polynomial ℝ) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    rw [Function.iterate_succ_apply]
    cases d with
    | zero =>
      simp only [pow_zero, Polynomial.derivative_one]
      clear ih hd
      induction k with
      | zero => rfl
      | succ k ih0 => rw [Function.iterate_succ_apply', ih0, Polynomial.derivative_zero]
    | succ d =>
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, iterated_derivative_C_mul,
        ih d (by omega), mul_zero]

lemma iterated_derivative_X_pow_eq :
    ∀ k : ℕ, Polynomial.derivative^[k] (Polynomial.X ^ k : Polynomial ℝ) =
      Polynomial.C (k.factorial : ℝ) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      iterated_derivative_C_mul, ih, ← Polynomial.C_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]

lemma iterated_derivative_monic_prod {ℓ : ℕ} (r : Fin ℓ → ℝ) (x : ℝ) :
    polySeq (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (r i))) ℓ x = (ℓ.factorial : ℝ) := by
  set P : Polynomial ℝ := ∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (r i))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hdeg : P.natDegree = ℓ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  have hPsum : P = ∑ d ∈ Finset.range (ℓ + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, hdeg]
  unfold polySeq
  rw [hPsum, iterated_derivative_sum, Finset.sum_range_succ]
  have hlow : ∑ d ∈ Finset.range ℓ,
      Polynomial.derivative^[ℓ] (Polynomial.C (P.coeff d) * Polynomial.X ^ d) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [iterated_derivative_C_mul, iterated_derivative_X_pow_lt ℓ d (Finset.mem_range.mp hd),
      mul_zero]
  rw [hlow, zero_add, iterated_derivative_C_mul, iterated_derivative_X_pow_eq]
  have hlead : P.coeff ℓ = 1 := by
    rw [← hdeg]; exact hmonic.leadingCoeff
  rw [hlead, map_one, one_mul, Polynomial.eval_C]

/-- Prepending a value strictly smaller than all entries of a strictly increasing `Fin ℓ → ℝ`
produces a strictly increasing `Fin (ℓ + 1) → ℝ`. -/
lemma strictMono_fin_cons {ℓ : ℕ} {a : ℝ} {r : Fin ℓ → ℝ}
    (hr : StrictMono r) (ha : ∀ i : Fin ℓ, a < r i) :
    StrictMono (Fin.cons a r) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => exact ha j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j => exact hr (Fin.succ_lt_succ_iff.mp hij)

/-- If every root `r i` satisfies `|r i| ≤ R`, then the monic polynomial
`∏ i, (X - C (r i))` evaluated at `0` satisfies `|P.eval 0| ≤ R ^ ℓ`. -/
lemma abs_eval_zero_monic_prod_le {ℓ : ℕ} {R : ℝ} (r : Fin ℓ → ℝ)
    (hr : ∀ i : Fin ℓ, |r i| ≤ R) :
    |(∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (r i))).eval 0| ≤ R ^ ℓ := by
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub, Finset.abs_prod, abs_neg]
  calc ∏ i : Fin ℓ, |r i|
      ≤ ∏ _i : Fin ℓ, R := finset_prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hr i)
    _ = R ^ ℓ := by simp

/-- Uniform bound on the `ℓ`-th derivative of a finite cosine sum with frequencies `a ≤ M`:
`|∑ a ∈ A, cosSeq a ℓ x| ≤ A.card * M ^ ℓ`. -/
lemma abs_sum_cosSeq_le {A : Finset ℕ} {M : ℕ} (hA_sub : ∀ a ∈ A, a ≤ M) (ℓ : ℕ) (x : ℝ) :
    |∑ a ∈ A, cosSeq (a : ℝ) ℓ x| ≤ (A.card : ℝ) * (M : ℝ) ^ ℓ := by
  unfold cosSeq
  calc |∑ a ∈ A, (a : ℝ) ^ ℓ * Real.cos ((a : ℝ) * x + (ℓ : ℝ) * (π / 2))|
      ≤ ∑ a ∈ A, |(a : ℝ) ^ ℓ * Real.cos ((a : ℝ) * x + (ℓ : ℝ) * (π / 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A, (M : ℝ) ^ ℓ := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have haM : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA_sub a ha
        calc (a : ℝ) ^ ℓ * |Real.cos _| ≤ (a : ℝ) ^ ℓ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = (a : ℝ) ^ ℓ := mul_one _
          _ ≤ (M : ℝ) ^ ℓ := pow_le_pow_left₀ (by positivity) haM ℓ
    _ = (A.card : ℝ) * (M : ℝ) ^ ℓ := by simp

lemma cosine_sum_zeros_near_zero_bound {A : Finset ℕ} {M C₀ : ℕ}
    (hA_pos : 1 ≤ A.card) (hA_sub : ∀ a ∈ A, a ≤ M) (hM : 1 ≤ M) (hC₀ : 1 ≤ C₀) :
    ({x : ℝ | x ∈ Icc 0 ((C₀ : ℝ) / (M : ℝ)) ∧ ∑ a ∈ A, Real.cos ((a : ℝ) * x) = 0} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ Icc 0 ((C₀ : ℝ) / (M : ℝ)) ∧ ∑ a ∈ A, Real.cos ((a : ℝ) * x) = 0} : Set ℝ).ncard ≤ 3 * C₀ := by
  set R : ℝ := (C₀ : ℝ) / (M : ℝ)
  set ℓ : ℕ := 3 * C₀
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_nonneg : 0 ≤ R := div_nonneg (by positivity) hMpos.le
  refine ncard_le_of_no_strictMono (K := ℓ) ?_
  intro z hz_mono hz_mem
  let fSeq : ℕ → ℝ → ℝ := fun k x => ∑ a ∈ A, cosSeq (a : ℝ) k x
  have hfSeq : HasDerivSeq fSeq (Icc 0 R) :=
    hasDerivSeq_sum A (fun a _ => fun k x _ => hasDerivSeq_cos (a : ℝ) k x (Set.mem_univ _))
  have hf0 : fSeq 0 0 = (A.card : ℝ) := by
    simp [fSeq, cosSeq]
  have hf0_pos : (0 : ℝ) < fSeq 0 0 := by
    rw [hf0]; exact Nat.cast_pos.mpr (by omega)
  have hz_pos : ∀ i : Fin (ℓ + 1), 0 < z i := by
    intro i
    rcases eq_or_lt_of_le (hz_mem i).1.1 with h0 | hlt
    · exfalso
      have hzi : fSeq 0 (z i) = 0 := by
        simpa [fSeq, cosSeq] using (hz_mem i).2
      rw [← h0] at hzi
      linarith
    · exact hlt
  -- Use the first ℓ roots r_0 < ... < r_{ℓ-1} in (0, R]
  let r : Fin ℓ → ℝ := fun i => z i.castSucc
  let P : Polynomial ℝ := ∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (r i))
  let H : ℕ → ℝ → ℝ := fun k x => (P.eval 0) * fSeq k x - (fSeq 0 0) * polySeq P k x
  have hH : HasDerivSeq H (Icc 0 R) :=
    hasDerivSeq_sub (hasDerivSeq_const_mul (P.eval 0) hfSeq)
      (hasDerivSeq_const_mul (fSeq 0 0) (fun k x _ => hasDerivSeq_poly P k x (Set.mem_univ _)))
  -- Build ℓ + 1 strictly increasing zeros of H 0: 0 < r 0 < r 1 < ... < r (ℓ - 1)
  let w : Fin (ℓ + 1) → ℝ := Fin.cons 0 r
  have hw_mono : StrictMono w :=
    strictMono_fin_cons (fun _ _ hij => hz_mono (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i => hz_pos i.castSucc)
  have hw_mem : ∀ i : Fin (ℓ + 1), w i ∈ Icc 0 R := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨le_rfl, hR_nonneg⟩
    | succ i => exact (hz_mem i.castSucc).1
  have hw_zero : ∀ i : Fin (ℓ + 1), H 0 (w i) = 0 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp [H, w, polySeq]; ring
    | succ i =>
      have hfz : fSeq 0 (r i) = 0 := by
        simpa [fSeq, cosSeq, r] using (hz_mem i.castSucc).2
      have hPz : P.eval (r i) = 0 := by
        simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [H, w, polySeq, hfz, hPz]
  obtain ⟨ξs, _, _, hξ_zero⟩ :=
    hasDerivSeq_exists_strictMono_zeros hH ℓ (m := 1) (by omega) w hw_mono hw_mem hw_zero
  set ξ := ξs 0
  have hPℓ : polySeq P ℓ ξ = (ℓ.factorial : ℝ) := iterated_derivative_monic_prod r ξ
  have heq : (fSeq 0 0) * (ℓ.factorial : ℝ) = (P.eval 0) * fSeq ℓ ξ := by
    have h0 : (P.eval 0) * fSeq ℓ ξ - (fSeq 0 0) * polySeq P ℓ ξ = 0 := hξ_zero 0
    have h1 : (P.eval 0) * fSeq ℓ ξ - (fSeq 0 0) * (ℓ.factorial : ℝ) = 0 := by
      rwa [hPℓ] at h0
    linarith
  have hP0_abs : |P.eval 0| ≤ R ^ ℓ :=
    abs_eval_zero_monic_prod_le r fun i => by
      dsimp only [r]
      rw [abs_of_pos (hz_pos i.castSucc)]
      exact (hz_mem i.castSucc).1.2
  have hfℓ_abs : |fSeq ℓ ξ| ≤ (A.card : ℝ) * (M : ℝ) ^ ℓ := abs_sum_cosSeq_le hA_sub ℓ ξ
  have hprod_le : (A.card : ℝ) * (ℓ.factorial : ℝ) ≤ (A.card : ℝ) * (C₀ : ℝ) ^ ℓ := by
    have habs : (A.card : ℝ) * (ℓ.factorial : ℝ) = |P.eval 0| * |fSeq ℓ ξ| := by
      have hpos : (0 : ℝ) ≤ (A.card : ℝ) * (ℓ.factorial : ℝ) := by positivity
      rw [← abs_of_nonneg hpos, ← hf0, heq, abs_mul]
    calc (A.card : ℝ) * (ℓ.factorial : ℝ)
        = |P.eval 0| * |fSeq ℓ ξ| := habs
      _ ≤ R ^ ℓ * ((A.card : ℝ) * (M : ℝ) ^ ℓ) :=
          mul_le_mul hP0_abs hfℓ_abs (abs_nonneg _) (pow_nonneg hR_nonneg _)
      _ = (A.card : ℝ) * (R * (M : ℝ)) ^ ℓ := by rw [mul_pow]; ring
      _ = (A.card : ℝ) * (C₀ : ℝ) ^ ℓ := by
          congr 2; simp only [R]; field_simp [hMpos.ne']
  have hfact_le : (ℓ.factorial : ℝ) ≤ (C₀ : ℝ) ^ ℓ :=
    le_of_mul_le_mul_left hprod_le (Nat.cast_pos.mpr (by omega))
  exact not_lt.mpr hfact_le (pow_lt_factorial_of_three_mul hC₀)

/-! ### Section 4: Complex-Polynomial Zero Bounds (Small `n` and Lemma 3.2) -/

lemma complex_exp_mul_I_pow (y : ℝ) (k : ℕ) :
    (Complex.exp ((y : ℂ) * Complex.I)) ^ k = Complex.exp ((((k : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma complex_exp_mul_I_injOn_Ico :
    Set.InjOn (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) (Ico 0 (2 * π)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hre : Real.cos y₁ = Real.cos y₂ := by
    have := congrArg Complex.re heq
    simpa [Complex.exp_ofReal_mul_I_re] using this
  have him : Real.sin y₁ = Real.sin y₂ := by
    have := congrArg Complex.im heq
    simpa [Complex.exp_ofReal_mul_I_im] using this
  rcases le_or_gt y₁ π with h1 | h1 <;> rcases le_or_gt y₂ π with h2 | h2
  · exact Real.injOn_cos ⟨hy₁.1, h1⟩ ⟨hy₂.1, h2⟩ hre
  · exfalso
    have hs1 : 0 ≤ Real.sin y₁ := Real.sin_nonneg_of_nonneg_of_le_pi hy₁.1 h1
    have hs2 : Real.sin y₂ < 0 := by
      have hpos : 0 < Real.sin (2 * π - y₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hy₂.2]) (by linarith)
      rw [Real.sin_two_pi_sub] at hpos
      linarith
    linarith
  · exfalso
    have hs2 : 0 ≤ Real.sin y₂ := Real.sin_nonneg_of_nonneg_of_le_pi hy₂.1 h2
    have hs1 : Real.sin y₁ < 0 := by
      have hpos : 0 < Real.sin (2 * π - y₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hy₁.2]) (by linarith)
      rw [Real.sin_two_pi_sub] at hpos
      linarith
    linarith
  · have hcos' : Real.cos (2 * π - y₁) = Real.cos (2 * π - y₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hre]
    have hsub := Real.injOn_cos ⟨by linarith [hy₁.2], by linarith⟩
      ⟨by linarith [hy₂.2], by linarith⟩ hcos'
    linarith

lemma ncard_le_of_complex_poly {S : Set ℝ} {P : Polynomial ℂ} {d : ℕ}
    (hS_sub : S ⊆ Ico 0 (2 * π)) (hP_ne : P ≠ 0) (hP_deg : P.natDegree ≤ d)
    (hroot : ∀ y ∈ S, P.eval (Complex.exp ((y : ℂ) * Complex.I)) = 0) :
    S.Finite ∧ S.ncard ≤ d := by
  classical
  let f : ℝ → ℂ := fun y => Complex.exp ((y : ℂ) * Complex.I)
  let R : Finset ℂ := P.roots.toFinset
  have hmaps : Set.MapsTo f S (R : Set ℂ) := by
    intro y hy
    simp only [Finset.mem_coe, R, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP_ne).mpr (hroot y hy)
  have hinj : Set.InjOn f S := complex_exp_mul_I_injOn_Ico.mono hS_sub
  have hfin_card : S.Finite ∧ S.ncard ≤ R.card := by
    refine ncard_le_of_no_strictMono (K := R.card) ?_
    intro z hz_mono hz_mem
    let g : Fin (R.card + 1) → ℂ := fun i => f (z i)
    have hg_inj : Function.Injective g := fun i j hij =>
      hz_mono.injective (hinj (hz_mem i) (hz_mem j) hij)
    have hsub : Finset.univ.image g ⊆ R := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_coe.mp (hmaps (hz_mem i))
    have hle : (Finset.univ.image g).card ≤ R.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] at hle
    omega
  refine ⟨hfin_card.1, ?_⟩
  calc S.ncard ≤ R.card := hfin_card.2
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := P.card_roots'
    _ ≤ d := hP_deg

lemma poly_X_pow_add_sub_eval_exp (a b : ℕ) (hba : b ≤ a) (y : ℝ) :
    (Complex.exp ((y : ℂ) * Complex.I)) ^ (a + b) +
      (Complex.exp ((y : ℂ) * Complex.I)) ^ (a - b) =
    2 * (Complex.exp ((y : ℂ) * Complex.I)) ^ a * ((Real.cos ((b : ℝ) * y) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp ((y : ℂ) * Complex.I)
  have h1 : z ^ (a + b) = z ^ a * z ^ b := pow_add z a b
  have h2 : z ^ (a - b) * z ^ b = z ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  have hzb : z ^ b = Complex.exp ((((b : ℝ) * y : ℝ) : ℂ) * Complex.I) :=
    complex_exp_mul_I_pow y b
  have hzb_inv : (z ^ b)⁻¹ = Complex.exp (-((((b : ℝ) * y : ℝ) : ℂ) * Complex.I)) := by
    rw [hzb, ← Complex.exp_neg]
  have hsum : z ^ b + (z ^ b)⁻¹ = 2 * ((Real.cos ((b : ℝ) * y) : ℝ) : ℂ) := by
    rw [hzb_inv, hzb, Complex.exp_mul_I]
    have hneg : Complex.exp (-((((b : ℝ) * y : ℝ) : ℂ) * Complex.I)) =
        Complex.cos (((b : ℝ) * y : ℝ) : ℂ) - Complex.sin (((b : ℝ) * y : ℝ) : ℂ) * Complex.I := by
      rw [show -((((b : ℝ) * y : ℝ) : ℂ) * Complex.I) = (-(((b : ℝ) * y : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hneg, Complex.ofReal_cos]
    ring
  have hzb_ne : z ^ b ≠ 0 := by rw [hzb]; exact Complex.exp_ne_zero _
  have hsub : z ^ (a - b) = z ^ a * (z ^ b)⁻¹ := by
    calc z ^ (a - b) = z ^ (a - b) * (z ^ b * (z ^ b)⁻¹) := by rw [mul_inv_cancel₀ hzb_ne, mul_one]
      _ = (z ^ (a - b) * z ^ b) * (z ^ b)⁻¹ := by ring
      _ = z ^ a * (z ^ b)⁻¹ := by rw [h2]
  rw [h1, hsub, ← mul_add, hsum]
  ring

lemma dirichlet_zeros_Ico_bound {n : ℕ} (hn : 1 ≤ n) :
    ({x : ℝ | x ∈ Ico 0 (2 * π) ∧ ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * x) = 0} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ Ico 0 (2 * π) ∧ ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * x) = 0} : Set ℝ).ncard ≤
      2 * (n - 1) := by
  let d : ℕ := n - 1
  let P : Polynomial ℂ := ∑ k ∈ Finset.range n, (Polynomial.X ^ (d + k) + Polynomial.X ^ (d - k))
  have hP_eval1 : P.eval 1 = 2 * (n : ℂ) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP_eval1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : (2 : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hn0
    exact this hP_eval1.symm
  have hP_deg : P.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkd : k ≤ d := by
      have := Finset.mem_range.mp hk; omega
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]; omega
    · rw [Polynomial.natDegree_X_pow]; omega
  refine ncard_le_of_complex_poly (P := P) (d := 2 * d) (fun _ hx => hx.1) hP_ne hP_deg ?_
  intro y hy
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hterm : ∀ k ∈ Finset.range n,
      (Complex.exp ((y : ℂ) * Complex.I)) ^ (d + k) +
      (Complex.exp ((y : ℂ) * Complex.I)) ^ (d - k) =
      2 * (Complex.exp ((y : ℂ) * Complex.I)) ^ d * ((Real.cos ((k : ℝ) * y) : ℝ) : ℂ) := by
    intro k hk
    have hkd : k ≤ d := by
      have := Finset.mem_range.mp hk; omega
    exact poly_X_pow_add_sub_eval_exp d k hkd y
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hzero : (∑ k ∈ Finset.range n, ((Real.cos ((k : ℝ) * y) : ℝ) : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, hy.2, Complex.ofReal_zero]
  rw [hzero, mul_zero]

/-- Binary-coefficient cosine polynomial `g_ε(x) = ∑_{k=0}^m ε_k cos(k x)`. -/
noncomputable def gPoly (m : ℕ) (ε : Fin (m + 1) → Bool) (x : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), (if ε k then (1 : ℝ) else 0) * Real.cos ((k.val : ℝ) * x)

/-- Dirichlet sine envelope `x ↦ 1 / (2 sin(x / 2))`. -/
noncomputable def sinEnv (x : ℝ) : ℝ :=
  1 / (2 * Real.sin (x / 2))

/-- Euler identity in polynomial form: for `z = exp (i y)`, `z ^ 2 - 1 = 2 i z sin y`. -/
lemma complex_exp_mul_I_sq_sub_one (y : ℝ) :
    (Complex.exp ((y : ℂ) * Complex.I)) ^ 2 - 1 =
      2 * Complex.I * Complex.exp ((y : ℂ) * Complex.I) * ((Real.sin y : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp ((y : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp (-((y : ℂ) * Complex.I)) := by
    simp only [z, ← Complex.exp_neg]
  have hdiff : z - z⁻¹ = 2 * Complex.I * ((Real.sin y : ℝ) : ℂ) := by
    rw [hz_inv]
    simp only [z]
    rw [Complex.exp_mul_I]
    have hneg : Complex.exp (-((y : ℂ) * Complex.I)) =
        Complex.cos (y : ℂ) - Complex.sin (y : ℂ) * Complex.I := by
      rw [show -((y : ℂ) * Complex.I) = (-(y : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hneg, Complex.ofReal_sin]
    ring
  calc z ^ 2 - 1 = z * (z - z⁻¹) := by field_simp [hz_ne]
    _ = z * (2 * Complex.I * ((Real.sin y : ℝ) : ℂ)) := by rw [hdiff]
    _ = 2 * Complex.I * z * ((Real.sin y : ℝ) : ℂ) := by ring

/-- Degree bound for the complex Laurent polynomial representing `2 * gPoly m ε (2 * y) - 1`. -/
lemma gPoly_complex_poly_natDegree_le (m : ℕ) (ε : Fin (m + 1) → Bool) :
    ((∑ k : Fin (m + 1), Polynomial.C (if ε k then (1 : ℂ) else 0) *
        (Polynomial.X ^ (2 * m + 2 * k.val) + Polynomial.X ^ (2 * m - 2 * k.val))) -
      Polynomial.X ^ (2 * m)).natDegree ≤ 4 * m := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]; omega
    · rw [Polynomial.natDegree_X_pow]; omega
  · rw [Polynomial.natDegree_X_pow]; omega

/-- Evaluation of the complex Laurent polynomial for `2 * gPoly m ε (2 * y) - 1` on the unit
circle `z = exp (i y)`. -/
lemma gPoly_complex_poly_eval_exp (m : ℕ) (ε : Fin (m + 1) → Bool) (y : ℝ) :
    ((∑ k : Fin (m + 1), Polynomial.C (if ε k then (1 : ℂ) else 0) *
        (Polynomial.X ^ (2 * m + 2 * k.val) + Polynomial.X ^ (2 * m - 2 * k.val))) -
      Polynomial.X ^ (2 * m)).eval (Complex.exp ((y : ℂ) * Complex.I)) =
    (Complex.exp ((y : ℂ) * Complex.I)) ^ (2 * m) * ((2 * gPoly m ε (2 * y) - 1 : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp ((y : ℂ) * Complex.I)
  let c : Fin (m + 1) → ℂ := fun k => if ε k then (1 : ℂ) else 0
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  have hterm : ∀ k : Fin (m + 1),
      c k * (z ^ (2 * m + 2 * k.val) + z ^ (2 * m - 2 * k.val)) =
      z ^ (2 * m) * (2 * (c k * ((Real.cos ((k.val : ℝ) * (2 * y)) : ℝ) : ℂ))) := by
    intro k
    have hk : 2 * k.val ≤ 2 * m := by omega
    have h1 := poly_X_pow_add_sub_eval_exp (2 * m) (2 * k.val) hk y
    change c k * (z ^ (2 * m + 2 * k.val) + z ^ (2 * m - 2 * k.val)) = _
    rw [h1]
    have harg : ((2 * k.val : ℕ) : ℝ) * y = (k.val : ℝ) * (2 * y) := by push_cast; ring
    rw [harg]
    ring
  change (∑ k : Fin (m + 1), c k * (z ^ (2 * m + 2 * k.val) + z ^ (2 * m - 2 * k.val))) -
    z ^ (2 * m) = _
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  have hg : (∑ k : Fin (m + 1), c k * ((Real.cos ((k.val : ℝ) * (2 * y)) : ℝ) : ℂ)) =
      ((gPoly m ε (2 * y) : ℝ) : ℂ) := by
    unfold gPoly
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    split_ifs <;> simp
  rw [← Finset.mul_sum, hg]
  push_cast
  ring

/-- Complex-polynomial zero bound for the signed envelope equation
`sin y * (2 * gPoly m ε (2 * y) - 1) = ±1` on `(0, π / 2]`. -/
lemma boundary_zeros_half_bound (m : ℕ) (ε : Fin (m + 1) → Bool) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ({y : ℝ | y ∈ Ioc 0 (π / 2) ∧ Real.sin y * (2 * gPoly m ε (2 * y) - 1) - sgn = 0} : Set ℝ).Finite ∧
    ({y : ℝ | y ∈ Ioc 0 (π / 2) ∧ Real.sin y * (2 * gPoly m ε (2 * y) - 1) - sgn = 0} : Set ℝ).ncard ≤
      4 * m + 2 := by
  let S := {y : ℝ | y ∈ Ioc 0 (π / 2) ∧ Real.sin y * (2 * gPoly m ε (2 * y) - 1) - sgn = 0}
  change S.Finite ∧ S.ncard ≤ 4 * m + 2
  let G : Polynomial ℂ :=
    (∑ k : Fin (m + 1), Polynomial.C (if ε k then (1 : ℂ) else 0) *
      (Polynomial.X ^ (2 * m + 2 * k.val) + Polynomial.X ^ (2 * m - 2 * k.val))) -
    Polynomial.X ^ (2 * m)
  let P : Polynomial ℂ :=
    (Polynomial.X ^ 2 - 1) * G - Polynomial.C (2 * Complex.I * (sgn : ℂ)) * Polynomial.X ^ (2 * m + 1)
  have hP_eval1 : P.eval 1 = -(2 * Complex.I * (sgn : ℂ)) := by
    simp [P]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP_eval1
    have hsgn_ne : (sgn : ℂ) ≠ 0 := by
      rcases hsgn with rfl | rfl <;> norm_num
    have hne : -(2 * Complex.I * (sgn : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, hsgn_ne]
    exact hne hP_eval1.symm
  have hG_deg : G.natDegree ≤ 4 * m := gPoly_complex_poly_natDegree_le m ε
  have hP_deg : P.natDegree ≤ 4 * m + 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have hX2 : (Polynomial.X ^ 2 - (1 : Polynomial ℂ)).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]
        · simp
      omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]; omega
  have hS_sub : S ⊆ Ico 0 (2 * π) := fun y hy => ⟨hy.1.1.le, by linarith [hy.1.2, Real.pi_pos]⟩
  refine ncard_le_of_complex_poly (P := P) (d := 4 * m + 2) hS_sub hP_ne hP_deg ?_
  intro y hy
  set z : ℂ := Complex.exp ((y : ℂ) * Complex.I)
  have hG_eval : G.eval z = z ^ (2 * m) * ((2 * gPoly m ε (2 * y) - 1 : ℝ) : ℂ) :=
    gPoly_complex_poly_eval_exp m ε y
  have hsin_eq : z ^ 2 - 1 = 2 * Complex.I * z * ((Real.sin y : ℝ) : ℂ) :=
    complex_exp_mul_I_sq_sub_one y
  have hP_eval : P.eval z =
      2 * Complex.I * z ^ (2 * m + 1) *
        ((Real.sin y * (2 * gPoly m ε (2 * y) - 1) - sgn : ℝ) : ℂ) := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    rw [hG_eval, hsin_eq, pow_succ]
    push_cast
    ring
  rw [hP_eval, hy.2, Complex.ofReal_zero, mul_zero]

/-- At most `8 * m + 4` boundary points in `(0, π]` satisfy `|gPoly m ε x - 1 / 2| = sinEnv x`. -/
lemma boundary_zeros_bound (m : ℕ) (ε : Fin (m + 1) → Bool) :
    ({x : ℝ | x ∈ Ioc 0 π ∧ |gPoly m ε x - 1 / 2| = sinEnv x} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ Ioc 0 π ∧ |gPoly m ε x - 1 / 2| = sinEnv x} : Set ℝ).ncard ≤ 8 * m + 4 := by
  let B := {x : ℝ | x ∈ Ioc 0 π ∧ |gPoly m ε x - 1 / 2| = sinEnv x}
  change B.Finite ∧ B.ncard ≤ 8 * m + 4
  let S₁ := {y : ℝ | y ∈ Ioc 0 (π / 2) ∧ Real.sin y * (2 * gPoly m ε (2 * y) - 1) - 1 = 0}
  let S₂ := {y : ℝ | y ∈ Ioc 0 (π / 2) ∧ Real.sin y * (2 * gPoly m ε (2 * y) - 1) - (-1) = 0}
  obtain ⟨hfin1, hcard1⟩ := boundary_zeros_half_bound m ε 1 (Or.inl rfl)
  obtain ⟨hfin2, hcard2⟩ := boundary_zeros_half_bound m ε (-1) (Or.inr rfl)
  have hsub : B ⊆ (fun y : ℝ => 2 * y) '' (S₁ ∪ S₂) := by
    intro x hx
    refine ⟨x / 2, ?_, by ring⟩
    have hy_mem : x / 2 ∈ Ioc 0 (π / 2) := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hy_mem.1 (by linarith [hy_mem.2, Real.pi_pos])
    have heq : |gPoly m ε x - 1 / 2| = 1 / (2 * Real.sin (x / 2)) := hx.2
    have h2 : 2 * (x / 2) = x := by ring
    rcases abs_cases (gPoly m ε x - 1 / 2) with ⟨hval, _⟩ | ⟨hval, _⟩
    · left
      refine ⟨hy_mem, ?_⟩
      rw [hval] at heq
      rw [h2]
      have hmul := congrArg (fun t => t * (2 * Real.sin (x / 2))) heq
      field_simp [hsin_pos.ne'] at hmul
      linarith
    · right
      refine ⟨hy_mem, ?_⟩
      rw [hval] at heq
      rw [h2]
      have hmul := congrArg (fun t => t * (2 * Real.sin (x / 2))) heq
      field_simp [hsin_pos.ne'] at hmul
      linarith
  have hunion_fin : ((fun y : ℝ => 2 * y) '' (S₁ ∪ S₂)).Finite := (hfin1.union hfin2).image _
  refine ⟨hunion_fin.subset hsub, ?_⟩
  calc B.ncard ≤ ((fun y : ℝ => 2 * y) '' (S₁ ∪ S₂)).ncard := Set.ncard_le_ncard hsub hunion_fin
    _ ≤ (S₁ ∪ S₂).ncard := Set.ncard_image_le (hfin1.union hfin2)
    _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    _ ≤ (4 * m + 2) + (4 * m + 2) := Nat.add_le_add hcard1 hcard2
    _ = 8 * m + 4 := by omega

/-! ### Section 5: Dirichlet Kernel Derivatives (`Fact 2.3`, `Fact 2.4`, `Lemma 2.5`) and Short-Interval Bound (`Lemma 2.1`) -/

noncomputable def dirichletSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), Real.cos ((k : ℝ) * x)

lemma dirichlet_eq_half_add_div (M : ℕ) {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    dirichletSum M x = 1 / 2 + Real.sin (((M : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
  have htel : 2 * Real.sin (x / 2) * dirichletSum M x =
      Real.sin (((M : ℝ) + 1 / 2) * x) + Real.sin (x / 2) := by
    unfold dirichletSum
    rw [Finset.mul_sum]
    have hstep : ∀ k : ℕ, 2 * Real.sin (x / 2) * Real.cos ((k : ℝ) * x) =
        Real.sin (((k : ℝ) + 1 / 2) * x) - Real.sin (((k : ℝ) - 1 / 2) * x) := by
      intro k
      have ha : ((k : ℝ) + 1 / 2) * x = (k : ℝ) * x + x / 2 := by ring
      have hb : ((k : ℝ) - 1 / 2) * x = (k : ℝ) * x - x / 2 := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hstep]
    have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1),
          (Real.sin (((k : ℝ) + 1 / 2) * x) - Real.sin (((k : ℝ) - 1 / 2) * x)) =
        Real.sin (((N : ℝ) + 1 / 2) * x) - Real.sin (-(x / 2)) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, zero_sub]
        congr 2; ring
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (((N + 1 : ℕ) : ℝ) - 1 / 2) * x = ((N : ℝ) + 1 / 2) * x := by push_cast; ring
        rw [h1]; ring
    rw [hsum M, Real.sin_neg]
    ring
  have h2sin : 2 * Real.sin (x / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin
  apply mul_left_cancel₀ h2sin
  rw [htel, mul_add, mul_div_cancel₀ _ h2sin]
  ring

noncomputable def invSinPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | r + 1 =>
    Polynomial.C (-(1 / 2 : ℝ)) * (invSinPoly r).derivative * (1 - Polynomial.X ^ 2) -
    Polynomial.C (((r + 1 : ℕ) : ℝ) / 2) * Polynomial.X * invSinPoly r

noncomputable def coeffNorm (d : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), |P.coeff i|

lemma coeffNorm_nonneg (d : ℕ) (P : Polynomial ℝ) : 0 ≤ coeffNorm d P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma coeffNorm_add_le (d : ℕ) (P Q : Polynomial ℝ) :
    coeffNorm d (P + Q) ≤ coeffNorm d P + coeffNorm d Q := by
  unfold coeffNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

lemma coeffNorm_C_mul (d : ℕ) (a : ℝ) (P : Polynomial ℝ) :
    coeffNorm d (Polynomial.C a * P) = |a| * coeffNorm d P := by
  unfold coeffNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

lemma coeffNorm_X_mul (d : ℕ) (P : Polynomial ℝ) :
    coeffNorm (d + 1) (Polynomial.X * P) = coeffNorm d P := by
  unfold coeffNorm
  rw [Finset.sum_range_succ']
  simp [Polynomial.coeff_X_mul]

lemma coeffNorm_X_sq_mul (d : ℕ) (P : Polynomial ℝ) :
    coeffNorm (d + 2) (Polynomial.X ^ 2 * P) = coeffNorm d P := by
  have h : Polynomial.X ^ 2 * P = Polynomial.X * (Polynomial.X * P) := by ring
  rw [h, coeffNorm_X_mul, coeffNorm_X_mul]

lemma coeffNorm_mono_of_natDegree_le {d₁ d₂ : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d₁) (hd : d₁ ≤ d₂) :
    coeffNorm d₂ P = coeffNorm d₁ P := by
  unfold coeffNorm
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun i _ hi => ?_
  have hgt : P.natDegree < i := by
    have : ¬ i < d₁ + 1 := by simpa [Finset.mem_range] using hi
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, abs_zero]

lemma natDegree_derivative_le_pred {r : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ r) :
    P.derivative.natDegree ≤ r - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [Polynomial.coeff_derivative]
  have hgt : P.natDegree < n + 1 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

lemma coeffNorm_derivative_le {r : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ r) :
    coeffNorm r P.derivative ≤ (r : ℝ) * coeffNorm r P := by
  unfold coeffNorm
  rw [Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range (r + 1), |P.derivative.coeff i| =
      ∑ i ∈ Finset.range r, |P.coeff (i + 1) * ((i + 1 : ℕ) : ℝ)| := by
    rw [Finset.sum_range_succ]
    have hlast : P.derivative.coeff r = 0 := by
      rw [Polynomial.coeff_derivative]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < r + 1), zero_mul]
    rw [hlast, abs_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_derivative]
    push_cast
    rfl
  rw [h1]
  have h2 : ∑ i ∈ Finset.range r, |P.coeff (i + 1) * ((i + 1 : ℕ) : ℝ)| ≤
      ∑ i ∈ Finset.range r, (r : ℝ) * |P.coeff (i + 1)| := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_nn : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by positivity
    rw [abs_mul, mul_comm, abs_of_nonneg hi_nn]
    have hir : ((i + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i + 1 ≤ r)
    exact mul_le_mul_of_nonneg_right hir (abs_nonneg _)
  have h3 : ∑ i ∈ Finset.range r, (r : ℝ) * |P.coeff (i + 1)| ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) * |P.coeff i| := by
    rw [Finset.sum_range_succ']
    linarith [mul_nonneg (Nat.cast_nonneg r) (abs_nonneg (P.coeff 0))]
  exact h2.trans h3

lemma invSinPoly_natDegree_le : ∀ r : ℕ, (invSinPoly r).natDegree ≤ r := by
  intro r
  induction r with
  | zero => simp [invSinPoly]
  | succ r ih =>
    have heq : invSinPoly (r + 1) =
        Polynomial.C (-(1 / 2 : ℝ)) * (invSinPoly r).derivative +
        Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 * (invSinPoly r).derivative) +
        Polynomial.C (-(((r + 1 : ℕ) : ℝ) / 2)) * (Polynomial.X * invSinPoly r) := by
      simp only [invSinPoly, Polynomial.C_neg]
      ring
    rw [heq]
    have hderiv_deg : (invSinPoly r).derivative.natDegree ≤ r - 1 :=
      natDegree_derivative_le_pred ih
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        cases r with
        | zero =>
          have h0 : (invSinPoly 0).derivative = 0 := by simp [invSinPoly]
          rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
        | succ r' =>
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X_pow]; omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]; omega

lemma invSinPoly_coeffNorm_le :
    ∀ r : ℕ, coeffNorm r (invSinPoly r) ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) := by
  intro r
  induction r with
  | zero => simp [invSinPoly, coeffNorm]
  | succ r ih =>
    have heq : invSinPoly (r + 1) =
        Polynomial.C (-(1 / 2 : ℝ)) * (invSinPoly r).derivative +
        Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 * (invSinPoly r).derivative) +
        Polynomial.C (-(((r + 1 : ℕ) : ℝ) / 2)) * (Polynomial.X * invSinPoly r) := by
      simp only [invSinPoly, Polynomial.C_neg]
      ring
    have hdeg : (invSinPoly r).natDegree ≤ r := invSinPoly_natDegree_le r
    have hddeg : (invSinPoly r).derivative.natDegree ≤ r - 1 := natDegree_derivative_le_pred hdeg
    have hstep1 : coeffNorm (r + 1) (invSinPoly (r + 1)) ≤
        (1 / 2 : ℝ) * coeffNorm (r + 1) (invSinPoly r).derivative +
        (1 / 2 : ℝ) * coeffNorm (r + 1) (Polynomial.X ^ 2 * (invSinPoly r).derivative) +
        (((r + 1 : ℕ) : ℝ) / 2) * coeffNorm (r + 1) (Polynomial.X * invSinPoly r) := by
      rw [heq]
      have h1 := coeffNorm_add_le (r + 1)
        (Polynomial.C (-(1 / 2 : ℝ)) * (invSinPoly r).derivative +
         Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 * (invSinPoly r).derivative))
        (Polynomial.C (-(((r + 1 : ℕ) : ℝ) / 2)) * (Polynomial.X * invSinPoly r))
      have h2 := coeffNorm_add_le (r + 1)
        (Polynomial.C (-(1 / 2 : ℝ)) * (invSinPoly r).derivative)
        (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 * (invSinPoly r).derivative))
      rw [coeffNorm_C_mul] at h1
      rw [coeffNorm_C_mul, coeffNorm_C_mul] at h2
      have ha1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have ha2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have ha3 : |-(((r + 1 : ℕ) : ℝ) / 2)| = ((r + 1 : ℕ) : ℝ) / 2 := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
      rw [ha1, ha2] at h2; rw [ha3] at h1
      linarith
    have hterm1 : coeffNorm (r + 1) (invSinPoly r).derivative ≤
        (r : ℝ) * coeffNorm r (invSinPoly r) := by
      rw [coeffNorm_mono_of_natDegree_le (hddeg.trans (Nat.sub_le r 1)) (Nat.le_succ r)]
      exact coeffNorm_derivative_le hdeg
    have hterm2 : coeffNorm (r + 1) (Polynomial.X ^ 2 * (invSinPoly r).derivative) ≤
        (r : ℝ) * coeffNorm r (invSinPoly r) := by
      cases r with
      | zero =>
        have h0 : (invSinPoly 0).derivative = 0 := by simp [invSinPoly]
        simp [h0, coeffNorm]
      | succ r' =>
        have h1 : coeffNorm (r' + 2) (Polynomial.X ^ 2 * (invSinPoly (r' + 1)).derivative) =
            coeffNorm r' (invSinPoly (r' + 1)).derivative := coeffNorm_X_sq_mul r' _
        have hddeg' : (invSinPoly (r' + 1)).derivative.natDegree ≤ r' := by omega
        rw [h1, ← coeffNorm_mono_of_natDegree_le hddeg' (Nat.le_succ r')]
        exact coeffNorm_derivative_le hdeg
    have hterm3 : coeffNorm (r + 1) (Polynomial.X * invSinPoly r) =
        coeffNorm r (invSinPoly r) := coeffNorm_X_mul r _
    have hcomb : coeffNorm (r + 1) (invSinPoly (r + 1)) ≤
        2 * ((r + 1 : ℕ) : ℝ) * coeffNorm r (invSinPoly r) := by
      have hnn := coeffNorm_nonneg r (invSinPoly r)
      rw [hterm3] at hstep1
      have hr : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
      nlinarith
    calc coeffNorm (r + 1) (invSinPoly (r + 1))
        ≤ 2 * ((r + 1 : ℕ) : ℝ) * coeffNorm r (invSinPoly r) := hcomb
      _ ≤ 2 * ((r + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

lemma abs_eval_le_coeffNorm {d : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ d)
    {c : ℝ} (hc : |c| ≤ 1) : |P.eval c| ≤ coeffNorm d P := by
  have heq : P.eval c = ∑ i ∈ Finset.range (d + 1), P.coeff i * c ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) c
  rw [heq]
  unfold coeffNorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  have hcpow : |c| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
  nlinarith [abs_nonneg (P.coeff i)]

noncomputable def invSinHalfSeq (r : ℕ) (x : ℝ) : ℝ :=
  (invSinPoly r).eval (Real.cos (x / 2)) / (Real.sin (x / 2)) ^ (r + 1)

lemma hasDerivSeq_invSinHalf : HasDerivSeq invSinHalfSeq (Ioo 0 (2 * π)) := by
  intro r x hx
  unfold invSinHalfSeq
  have hsin_pos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hsin_ne : Real.sin (x / 2) ≠ 0 := hsin_pos.ne'
  have hpow_ne : (Real.sin (x / 2)) ^ (r + 1) ≠ 0 := pow_ne_zero _ hsin_ne
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id' x).div_const 2
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (x / 2) / 2) x := by
    have := hhalf.cos
    convert this using 1; ring
  have hnum : HasDerivAt (fun t : ℝ => (invSinPoly r).eval (Real.cos (t / 2)))
      ((invSinPoly r).derivative.eval (Real.cos (x / 2)) * (-Real.sin (x / 2) / 2)) x := by
    have h := (hasDerivAt_polynomial_eval (invSinPoly r) (Real.cos (x / 2))).comp x hcos
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (x / 2) / 2) x := by
    have := hhalf.sin
    convert this using 1; ring
  have hden : HasDerivAt (fun t : ℝ => (Real.sin (t / 2)) ^ (r + 1))
      (((r + 1 : ℕ) : ℝ) * (Real.sin (x / 2)) ^ r * (Real.cos (x / 2) / 2)) x := by
    have := hsin.pow (r + 1)
    convert this using 1
    rw [Nat.add_sub_cancel]
  have hdiv := hnum.div hden hpow_ne
  convert hdiv using 1
  simp only [invSinPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  have hs2 : 1 - Real.cos (x / 2) ^ 2 = Real.sin (x / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hs2]
  field_simp [hsin_ne]
  ring

lemma invSinHalfSeq_abs_le (r : ℕ) {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π) :
    |invSinHalfSeq r x| ≤ 4 * (8 : ℝ) ^ r * (r.factorial : ℝ) / x ^ (r + 1) := by
  unfold invSinHalfSeq
  have hsin_ge : x / 4 ≤ Real.sin (x / 2) := quarter_le_sin_half hx0.le hxpi
  have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by linarith) hsin_ge
  rw [abs_div, abs_of_pos (pow_pos hsin_pos (r + 1))]
  have hnum : |(invSinPoly r).eval (Real.cos (x / 2))| ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) :=
    (abs_eval_le_coeffNorm (invSinPoly_natDegree_le r) (Real.abs_cos_le_one _)).trans
      (invSinPoly_coeffNorm_le r)
  have hden : (x / 4) ^ (r + 1) ≤ (Real.sin (x / 2)) ^ (r + 1) :=
    pow_le_pow_left₀ (by linarith) hsin_ge (r + 1)
  have hdiv : |(invSinPoly r).eval (Real.cos (x / 2))| / (Real.sin (x / 2)) ^ (r + 1) ≤
      ((2 : ℝ) ^ r * (r.factorial : ℝ)) / (x / 4) ^ (r + 1) :=
    div_le_div₀ (by positivity) hnum (pow_pos (by linarith) (r + 1)) hden
  refine hdiv.trans_eq ?_
  rw [div_pow, div_div_eq_mul_div, pow_succ]
  have hpow : (2 : ℝ) ^ r * (4 : ℝ) ^ r = (8 : ℝ) ^ r := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ r * (r.factorial : ℝ) * ((4 : ℝ) ^ r * 4) / x ^ (r + 1)
      = 4 * ((2 : ℝ) ^ r * (4 : ℝ) ^ r) * (r.factorial : ℝ) / x ^ (r + 1) := by ring
    _ = 4 * (8 : ℝ) ^ r * (r.factorial : ℝ) / x ^ (r + 1) := by rw [hpow]

noncomputable def dirichletSeq (M : ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), cosSeq (j : ℝ) k x

lemma hasDerivSeq_dirichlet (M : ℕ) : HasDerivSeq (dirichletSeq M) Set.univ :=
  hasDerivSeq_sum (Finset.range (M + 1)) (fun j _ => hasDerivSeq_cos (j : ℝ))

lemma dirichletSeq_eq_leibniz (M : ℕ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Ioo 0 (2 * π)) :
    dirichletSeq M r x = ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ((1 / 2 : ℝ) * sinSeq ((M : ℝ) + 1 / 2) (r - i) x) * invSinHalfSeq i x := by
  let T : ℝ := (M : ℝ) + 1 / 2
  let L : ℕ → ℝ → ℝ := fun k y =>
    (if k = 0 then (1 / 2 : ℝ) else 0) +
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((1 / 2 : ℝ) * sinSeq T (k - i) y) * invSinHalfSeq i y
  have hL : HasDerivSeq L (Ioo 0 (2 * π)) := by
    have hprod := hasDerivSeq_leibniz
      (hasDerivSeq_const_mul (1 / 2 : ℝ) (fun k y _ => hasDerivSeq_sin T k y (Set.mem_univ _)))
      hasDerivSeq_invSinHalf
    intro k y hy
    cases k with
    | zero =>
      have h1 := (hasDerivAt_const y (1 / 2 : ℝ)).add (hprod 0 y hy)
      have hL1 : L (0 + 1) y = 0 + ∑ i ∈ Finset.range (0 + 1 + 1),
          ((0 + 1).choose i : ℝ) * ((1 / 2 : ℝ) * sinSeq T (0 + 1 - i) y) * invSinHalfSeq i y := by
        dsimp only [L]
        rw [ite_eq_right (by norm_num)]
      rw [hL1]
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
        simp only [L, ite_true, Pi.add_apply])
    | succ k =>
      simpa [L] using hprod (k + 1) y hy
  have h0 : ∀ y ∈ Ioo 0 (2 * π), dirichletSeq M 0 y = L 0 y := by
    intro y hy
    have hsin : Real.sin (y / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
    have h1 := dirichlet_eq_half_add_div M hsin
    have hD0 : dirichletSeq M 0 y = dirichletSum M y := by
      simp only [dirichletSeq, dirichletSum, cosSeq, pow_zero, one_mul, Nat.cast_zero, zero_mul,
        add_zero]
    have hL0 : L 0 y = 1 / 2 + Real.sin (T * y) / (2 * Real.sin (y / 2)) := by
      simp only [L, ite_true, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, sinSeq, pow_zero, Nat.cast_zero,
        zero_mul, add_zero, invSinHalfSeq, invSinPoly, Polynomial.eval_one, pow_one]
      ring
    rw [hD0, hL0, h1]
  have heq := hasDerivSeq_unique isOpen_Ioo (fun k y _ => hasDerivSeq_dirichlet M k y (Set.mem_univ _))
    hL h0 r x hx
  have hr0 : r ≠ 0 := by omega
  have hLr : L r x = ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ((1 / 2 : ℝ) * sinSeq ((M : ℝ) + 1 / 2) (r - i) x) * invSinHalfSeq i x := by
    simp only [L, T, hr0, ite_false, zero_add]
  rw [← hLr]
  exact heq

lemma choose_mul_factorial_le_pow (r i : ℕ) (hi : i ≤ r) :
    (r.choose i : ℝ) * (i.factorial : ℝ) ≤ (r : ℝ) ^ i := by
  have hnat : r.choose i * i.factorial ≤ r ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : r.choose (i + 1) * (i + 1).factorial = r.choose i * i.factorial * (r - i) := by
        calc r.choose (i + 1) * (i + 1).factorial
            = (r.choose (i + 1) * (i + 1)) * i.factorial := by
                rw [Nat.factorial_succ]; ring
          _ = ((r - i) * r.choose i) * i.factorial := by
                have h2 : r.choose (i + 1) * (i + 1) = r.choose i * (r - i) := by
                  have hcf := Nat.choose_mul_factorial_mul_factorial hi
                  have hcf' := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hi)
                  have hsub : (r - i).factorial = (r - i) * (r - (i + 1)).factorial := by
                    have heq : r - i = (r - (i + 1)) + 1 := by omega
                    rw [heq, Nat.factorial_succ]
                  have hmul : r.choose (i + 1) * (i + 1) * i.factorial * (r - (i + 1)).factorial =
                      r.choose i * (r - i) * i.factorial * (r - (i + 1)).factorial := by
                    calc r.choose (i + 1) * (i + 1) * i.factorial * (r - (i + 1)).factorial
                        = r.choose (i + 1) * (i + 1).factorial * (r - (i + 1)).factorial := by
                            rw [Nat.factorial_succ]; ring
                      _ = r.factorial := hcf
                      _ = r.choose i * i.factorial * (r - i).factorial := hcf'.symm
                      _ = r.choose i * i.factorial * ((r - i) * (r - (i + 1)).factorial) := by
                            rw [hsub]
                      _ = r.choose i * (r - i) * i.factorial * (r - (i + 1)).factorial := by ring
                  have hpos : 0 < i.factorial * (r - (i + 1)).factorial := by positivity
                  have hmul' : r.choose (i + 1) * (i + 1) * (i.factorial * (r - (i + 1)).factorial) =
                      r.choose i * (r - i) * (i.factorial * (r - (i + 1)).factorial) := by
                    linarith
                  exact Nat.eq_of_mul_eq_mul_right hpos hmul'
                rw [h2]; ring
          _ = r.choose i * i.factorial * (r - i) := by ring
      rw [h1, pow_succ]
      exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hi)) (Nat.sub_le r i)
  exact_mod_cast hnat

/-- Uniform bound on the `k`-th derivative of `sin (T * x)`: for `0 ≤ T`,
`|sinSeq T k x| ≤ T ^ k`. -/
lemma abs_sinSeq_le {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (x : ℝ) :
    |sinSeq T k x| ≤ T ^ k := by
  unfold sinSeq
  rw [abs_mul, abs_of_nonneg (pow_nonneg hT _)]
  calc T ^ k * |Real.sin _| ≤ T ^ k * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hT _)
    _ = T ^ k := mul_one _

/-- Finite geometric series bound: for `0 ≤ q ≤ 1 / 2`, `∑_{i=0}^{r-1} q^(i+1) ≤ 2 * q`. -/
lemma sum_pow_succ_le_two_mul_of_le_half {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (r : ℕ) :
    ∑ i ∈ Finset.range r, q ^ (i + 1) ≤ 2 * q := by
  have hpow : ∀ i : ℕ, q ^ (i + 1) ≤ q * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq i) hq0
  have hhalf_sum : ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hgeom_eq := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) r
    rw [hgeom_eq]
    have hsimp : ((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ r := by ring
    rw [hsimp]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
    linarith
  calc ∑ i ∈ Finset.range r, q ^ (i + 1)
      ≤ ∑ i ∈ Finset.range r, q * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ => hpow i
    _ = q * ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left hhalf_sum hq0
    _ = 2 * q := by ring

lemma dirichletDeriv_approx (M : ℕ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx0 : 0 < x) (hxpi : x ≤ π) (hTx : 16 * (r : ℝ) ≤ ((M : ℝ) + 1 / 2) * x) :
    |dirichletSeq M r x -
      ((M : ℝ) + 1 / 2) ^ r * Real.sin (((M : ℝ) + 1 / 2) * x + (r : ℝ) * (π / 2)) /
        (2 * Real.sin (x / 2))| ≤
      32 * (r : ℝ) * ((M : ℝ) + 1 / 2) ^ (r - 1) / x ^ 2 := by
  set T : ℝ := (M : ℝ) + 1 / 2
  have hx_oo : x ∈ Ioo 0 (2 * π) := ⟨hx0, by linarith [Real.pi_pos]⟩
  rw [dirichletSeq_eq_leibniz M hr hx_oo, Finset.sum_range_succ']
  have hzero_term :
      (r.choose 0 : ℝ) * ((1 / 2 : ℝ) * sinSeq ((M : ℝ) + 1 / 2) (r - 0) x) * invSinHalfSeq 0 x =
      T ^ r * Real.sin (T * x + (r : ℝ) * (π / 2)) / (2 * Real.sin (x / 2)) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, sinSeq,
      invSinHalfSeq, invSinPoly, Polynomial.eval_one, Nat.zero_add, pow_one, T]
    ring
  rw [hzero_term, add_sub_cancel_right]
  have hT_pos : 0 < T := by positivity
  set q : ℝ := 8 * (r : ℝ) / (T * x)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 2 := by
    simp only [q]
    rw [div_le_div_iff₀ (mul_pos hT_pos hx0) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_abs :
      |∑ i ∈ Finset.range r,
        (r.choose (i + 1) : ℝ) * ((1 / 2 : ℝ) * sinSeq T (r - (i + 1)) x) *
          invSinHalfSeq (i + 1) x| ≤
      (2 * T ^ r / x) * ∑ i ∈ Finset.range r, q ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hir : i + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, abs_mul]
    have hch : |(r.choose (i + 1) : ℝ)| = (r.choose (i + 1) : ℝ) := abs_of_nonneg (by positivity)
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have hsin : |sinSeq T (r - (i + 1)) x| ≤ T ^ (r - (i + 1)) :=
      abs_sinSeq_le hT_pos.le (r - (i + 1)) x
    have hB := invSinHalfSeq_abs_le (i + 1) hx0 hxpi
    rw [hch, hhalf]
    have h1 : (r.choose (i + 1) : ℝ) * (1 / 2 * |sinSeq T (r - (i + 1)) x|) *
          |invSinHalfSeq (i + 1) x| ≤
        (r.choose (i + 1) : ℝ) * (1 / 2 * T ^ (r - (i + 1))) *
          (4 * (8 : ℝ) ^ (i + 1) * ((i + 1).factorial : ℝ) / x ^ (i + 1 + 1)) := by
      have hmid : (r.choose (i + 1) : ℝ) * (1 / 2 * |sinSeq T (r - (i + 1)) x|) ≤
          (r.choose (i + 1) : ℝ) * (1 / 2 * T ^ (r - (i + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin (by norm_num)) (by positivity)
      exact mul_le_mul hmid hB (abs_nonneg _) (by positivity)
    have hcf := choose_mul_factorial_le_pow r (i + 1) hir
    have hTsplit : T ^ r = T ^ (r - (i + 1)) * T ^ (i + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hir]
    refine h1.trans ?_
    have h2 : (r.choose (i + 1) : ℝ) * (1 / 2 * T ^ (r - (i + 1))) *
          (4 * (8 : ℝ) ^ (i + 1) * ((i + 1).factorial : ℝ) / x ^ (i + 1 + 1)) =
        (2 * T ^ (r - (i + 1)) * (8 : ℝ) ^ (i + 1) / x ^ (i + 1 + 1)) *
          ((r.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ)) := by ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left hcf (by positivity)).trans_eq ?_
    simp only [q, div_pow, mul_pow]
    rw [hTsplit, pow_succ x (i + 1)]
    field_simp [hT_pos.ne', hx0.ne']
  have hgeom : ∑ i ∈ Finset.range r, q ^ (i + 1) ≤ 2 * q :=
    sum_pow_succ_le_two_mul_of_le_half hq_nonneg hq_le r
  refine hsum_abs.trans ?_
  calc (2 * T ^ r / x) * ∑ i ∈ Finset.range r, q ^ (i + 1)
      ≤ (2 * T ^ r / x) * (2 * q) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 32 * (r : ℝ) * T ^ (r - 1) / x ^ 2 := by
        simp only [q]
        have hTr : T ^ r = T ^ (r - 1) * T := by
          conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
        rw [hTr]
        field_simp [hT_pos.ne', hx0.ne']
        ring

lemma fact_2_4 {M : ℕ} (hM : 1 ≤ M) (r : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (a : ℝ) :
    ∃ x₀ ∈ Icc a (a + δ / (M : ℝ)),
      δ / 4 ≤ |Real.sin (((M : ℝ) + 1 / 2) * x₀ + (r : ℝ) * (π / 2))| := by
  let T : ℝ := (M : ℝ) + 1 / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℝ := T * (δ / (M : ℝ))
  let h : ℝ := L / 2
  let u : ℝ := T * a + (r : ℝ) * (π / 2)
  let v : ℝ := u + h
  have hL_ge : δ ≤ L := by
    have hTM : (M : ℝ) ≤ T := by simp only [T]; linarith
    have : (M : ℝ) * (δ / (M : ℝ)) ≤ T * (δ / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hTM (div_nonneg hδ0.le hMpos.le)
    have hcancel : (M : ℝ) * (δ / (M : ℝ)) = δ := by field_simp [hMpos.ne']
    linarith
  have hL_le : L ≤ 3 / 2 * δ := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hTM : T ≤ 3 / 2 * (M : ℝ) := by simp only [T]; linarith
    have : T * (δ / (M : ℝ)) ≤ 3 / 2 * (M : ℝ) * (δ / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hTM (div_nonneg hδ0.le hMpos.le)
    have hcancel : 3 / 2 * (M : ℝ) * (δ / (M : ℝ)) = 3 / 2 * δ := by field_simp [hMpos.ne']
    linarith
  have hh0 : 0 < h := by simp only [h]; linarith
  have hh1 : h ≤ 1 := by simp only [h]; linarith
  have hcos_ge : h / 2 ≤ Real.cos h := by
    have h1 := one_sub_sq_div_two_le_cos h
    nlinarith
  have hsin_ge : h / 2 ≤ Real.sin h := by
    have h1 := sub_cube_div_six_le_sin hh0.le
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    have h3 : h ^ 3 ≤ h := by nlinarith
    linarith
  have hsum_sq : h ^ 2 / 2 ≤ Real.sin u ^ 2 + Real.sin (u + L) ^ 2 := by
    have hu_eq : u = v - h := by simp only [v]; ring
    have huL_eq : u + L = v + h := by simp only [v, h]; ring
    rw [huL_eq, hu_eq, Real.sin_sub v h, Real.sin_add v h]
    have hident :
        (Real.sin v * Real.cos h - Real.cos v * Real.sin h) ^ 2 +
        (Real.sin v * Real.cos h + Real.cos v * Real.sin h) ^ 2 =
        2 * Real.sin v ^ 2 * Real.cos h ^ 2 + 2 * Real.cos v ^ 2 * Real.sin h ^ 2 := by ring
    rw [hident]
    have hc2 : (h / 2) ^ 2 ≤ Real.cos h ^ 2 := by nlinarith
    have hs2 : (h / 2) ^ 2 ≤ Real.sin h ^ 2 := by nlinarith
    have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
    have hterm1 : 2 * Real.sin v ^ 2 * (h / 2) ^ 2 ≤ 2 * Real.sin v ^ 2 * Real.cos h ^ 2 :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have hterm2 : 2 * Real.cos v ^ 2 * (h / 2) ^ 2 ≤ 2 * Real.cos v ^ 2 * Real.sin h ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hsum_eq : 2 * Real.sin v ^ 2 * (h / 2) ^ 2 + 2 * Real.cos v ^ 2 * (h / 2) ^ 2 =
        h ^ 2 / 2 := by
      calc 2 * Real.sin v ^ 2 * (h / 2) ^ 2 + 2 * Real.cos v ^ 2 * (h / 2) ^ 2
          = 2 * (Real.sin v ^ 2 + Real.cos v ^ 2) * (h / 2) ^ 2 := by ring
        _ = 2 * 1 * (h / 2) ^ 2 := by rw [hsc]
        _ = h ^ 2 / 2 := by ring
    linarith
  have hlen_nonneg : 0 ≤ δ / (M : ℝ) := div_nonneg hδ0.le hMpos.le
  rcases le_total (Real.sin u ^ 2) (Real.sin (u + L) ^ 2) with hle | hle
  · refine ⟨a + δ / (M : ℝ), ⟨by linarith, le_rfl⟩, ?_⟩
    have hsq : (h / 2) ^ 2 ≤ Real.sin (u + L) ^ 2 := by linarith
    have habs : h / 2 ≤ |Real.sin (u + L)| := by
      have hsq' : (h / 2) ^ 2 ≤ |Real.sin (u + L)| ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (Real.sin (u + L))]
    have harg : T * (a + δ / (M : ℝ)) + (r : ℝ) * (π / 2) = u + L := by
      simp only [u, L]; ring
    rw [harg]
    linarith [show δ / 4 ≤ h / 2 by simp only [h]; linarith]
  · refine ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩
    have hsq : (h / 2) ^ 2 ≤ Real.sin u ^ 2 := by linarith
    have habs : h / 2 ≤ |Real.sin u| := by
      have hsq' : (h / 2) ^ 2 ≤ |Real.sin u| ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (Real.sin u)]
    have harg : T * a + (r : ℝ) * (π / 2) = u := rfl
    rw [harg]
    linarith [show δ / 4 ≤ h / 2 by simp only [h]; linarith]

/-- Upper bound on the `r`-th derivative of the Dirichlet kernel:
`|dirichletSeq M r x| ≤ 4 * (M + 1 / 2) ^ r / x` for `16 * r ≤ (M + 1 / 2) * x` and `x ∈ (0, π]`. -/
lemma lemma_2_5_upper (M : ℕ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx0 : 0 < x) (hxpi : x ≤ π) (hTx : 16 * (r : ℝ) ≤ ((M : ℝ) + 1 / 2) * x) :
    |dirichletSeq M r x| ≤ 4 * ((M : ℝ) + 1 / 2) ^ r / x := by
  set T : ℝ := (M : ℝ) + 1 / 2
  have hT_pos : 0 < T := by positivity
  have happrox := dirichletDeriv_approx M hr hx0 hxpi hTx
  change |dirichletSeq M r x - T ^ r * Real.sin (T * x + (r : ℝ) * (π / 2)) / (2 * Real.sin (x / 2))| ≤
    32 * (r : ℝ) * T ^ (r - 1) / x ^ 2 at happrox
  have hsin_ge : x / 4 ≤ Real.sin (x / 2) := quarter_le_sin_half hx0.le hxpi
  have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by linarith) hsin_ge
  have hmain : |T ^ r * Real.sin (T * x + (r : ℝ) * (π / 2)) / (2 * Real.sin (x / 2))| ≤
      2 * T ^ r / x := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hT_pos.le _),
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin_pos)]
    have hnum : T ^ r * |Real.sin (T * x + (r : ℝ) * (π / 2))| ≤ T ^ r := by
      calc T ^ r * |Real.sin _| ≤ T ^ r * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hT_pos.le _)
        _ = T ^ r := mul_one _
    have hden : x / 2 ≤ 2 * Real.sin (x / 2) := by linarith
    calc T ^ r * |Real.sin (T * x + (r : ℝ) * (π / 2))| / (2 * Real.sin (x / 2))
        ≤ T ^ r / (x / 2) := div_le_div₀ (pow_nonneg hT_pos.le _) hnum (by linarith) hden
      _ = 2 * T ^ r / x := by ring
  have herr : 32 * (r : ℝ) * T ^ (r - 1) / x ^ 2 ≤ 2 * T ^ r / x := by
    have hTr : T ^ r = T ^ (r - 1) * T := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hTr, div_le_div_iff₀ (sq_pos_of_pos hx0) hx0]
    have : 32 * (r : ℝ) * T ^ (r - 1) ≤ 2 * T ^ (r - 1) * (T * x) := by
      nlinarith [pow_nonneg hT_pos.le (r - 1)]
    nlinarith
  have htri := abs_sub_abs_le_abs_sub (dirichletSeq M r x)
    (T ^ r * Real.sin (T * x + (r : ℝ) * (π / 2)) / (2 * Real.sin (x / 2)))
  have h4 : 2 * T ^ r / x + 2 * T ^ r / x = 4 * T ^ r / x := by ring
  linarith

/-- Lower bound on the `r`-th derivative of the Dirichlet kernel on `[a, a + δ / M]`:
there exists `x₀ ∈ [a, a + δ / M]` with `δ / 8 * (M + 1 / 2) ^ r / x₀ ≤ |dirichletSeq M r x₀|`. -/
lemma lemma_2_5_lower {M : ℕ} (hM : 1 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ha_lo : 256 * (r : ℝ) / (δ * (M : ℝ)) ≤ a) (ha_hi : a + δ / (M : ℝ) ≤ π) :
    ∃ x₀ ∈ Icc a (a + δ / (M : ℝ)), δ / 8 * ((M : ℝ) + 1 / 2) ^ r / x₀ ≤ |dirichletSeq M r x₀| := by
  set T : ℝ := (M : ℝ) + 1 / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < T := by positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  obtain ⟨x₀, hx₀_mem, hsin_ge⟩ := fact_2_4 hM r hδ0 hδ1 a
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀_mem.1
  have hx₀_pi : x₀ ≤ π := hx₀_mem.2.trans ha_hi
  have hTx₀_big : 256 * (r : ℝ) / δ ≤ T * x₀ := by
    have hTM : (M : ℝ) ≤ T := by simp only [T]; linarith
    have h1 : 256 * (r : ℝ) / δ ≤ (M : ℝ) * a := by
      have := mul_le_mul_of_nonneg_left ha_lo hMpos.le
      have hcancel : (M : ℝ) * (256 * (r : ℝ) / (δ * (M : ℝ))) = 256 * (r : ℝ) / δ := by
        field_simp [hδ0.ne', hMpos.ne']
      linarith
    exact h1.trans (mul_le_mul hTM hx₀_mem.1 ha_pos.le hT_pos.le)
  have hTx₀_16 : 16 * (r : ℝ) ≤ T * x₀ := by
    have h1 : 16 * (r : ℝ) ≤ 256 * (r : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    exact h1.trans hTx₀_big
  have happrox := dirichletDeriv_approx M hr hx₀_pos hx₀_pi hTx₀_16
  change |dirichletSeq M r x₀ - T ^ r * Real.sin (T * x₀ + (r : ℝ) * (π / 2)) / (2 * Real.sin (x₀ / 2))| ≤
    32 * (r : ℝ) * T ^ (r - 1) / x₀ ^ 2 at happrox
  have hsin_half_pos : 0 < Real.sin (x₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_half_le : Real.sin (x₀ / 2) ≤ x₀ / 2 := sin_le_self_of_nonneg (by linarith)
  have hmain_ge : δ / 4 * T ^ r / x₀ ≤
      |T ^ r * Real.sin (T * x₀ + (r : ℝ) * (π / 2)) / (2 * Real.sin (x₀ / 2))| := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hT_pos.le _),
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin_half_pos)]
    have hnum : δ / 4 * T ^ r ≤ T ^ r * |Real.sin (T * x₀ + (r : ℝ) * (π / 2))| := by
      nlinarith [pow_nonneg hT_pos.le r]
    have hden : 2 * Real.sin (x₀ / 2) ≤ x₀ := by linarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  have herr_le : 32 * (r : ℝ) * T ^ (r - 1) / x₀ ^ 2 ≤ δ / 8 * T ^ r / x₀ := by
    have hTr : T ^ r = T ^ (r - 1) * T := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hTr, div_le_div_iff₀ (sq_pos_of_pos hx₀_pos) hx₀_pos]
    have hmul : 256 * (r : ℝ) ≤ δ * (T * x₀) := by
      rw [div_le_iff₀ hδ0] at hTx₀_big
      linarith
    have hpos : 0 ≤ T ^ (r - 1) * x₀ := mul_nonneg (pow_nonneg hT_pos.le (r - 1)) hx₀_pos.le
    have hmul' : (256 * (r : ℝ)) * (T ^ (r - 1) * x₀) ≤ (δ * (T * x₀)) * (T ^ (r - 1) * x₀) :=
      mul_le_mul_of_nonneg_right hmul hpos
    linarith
  have htri := abs_sub_abs_le_abs_sub
    (T ^ r * Real.sin (T * x₀ + (r : ℝ) * (π / 2)) / (2 * Real.sin (x₀ / 2)))
    (dirichletSeq M r x₀)
  rw [abs_sub_comm] at htri
  refine ⟨x₀, hx₀_mem, ?_⟩
  have hsub : δ / 4 * T ^ r / x₀ - δ / 8 * T ^ r / x₀ = δ / 8 * T ^ r / x₀ := by ring
  linarith

/-- Sequence of iterated derivatives of `gPoly m ε`. -/
noncomputable def gPolySeq (m : ℕ) (ε : Fin (m + 1) → Bool) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (m + 1), (if ε j then (1 : ℝ) else 0) * cosSeq (j.val : ℝ) k x

/-- `gPolySeq m ε` is a valid derivative sequence on `ℝ`. -/
lemma hasDerivSeq_gPoly (m : ℕ) (ε : Fin (m + 1) → Bool) :
    HasDerivSeq (gPolySeq m ε) Set.univ :=
  hasDerivSeq_sum Finset.univ (fun j _ =>
    hasDerivSeq_const_mul (if ε j then (1 : ℝ) else 0) (hasDerivSeq_cos (j.val : ℝ)))

/-- Uniform bound on the `r`-th derivative of `gPoly m ε`:
`|gPolySeq m ε r x| ≤ (m + 1) ^ (r + 1)`. -/
lemma gPolySeq_abs_le (m : ℕ) (ε : Fin (m + 1) → Bool) (r : ℕ) (x : ℝ) :
    |gPolySeq m ε r x| ≤ ((m : ℝ) + 1) ^ (r + 1) := by
  unfold gPolySeq cosSeq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin (m + 1), |(if ε j then (1 : ℝ) else 0) *
        ((j.val : ℝ) ^ r * Real.cos ((j.val : ℝ) * x + (r : ℝ) * (π / 2)))|
      ≤ ∑ _j : Fin (m + 1), ((m : ℝ) + 1) ^ r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hc : |(if ε j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hj : (j.val : ℝ) ≤ (m : ℝ) + 1 := by
          have := j.isLt; exact_mod_cast (by omega : j.val ≤ m + 1)
        have hjp : |(j.val : ℝ) ^ r| ≤ ((m : ℝ) + 1) ^ r := by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (by positivity) hj r
        have hcos : |Real.cos ((j.val : ℝ) * x + (r : ℝ) * (π / 2))| ≤ 1 :=
          Real.abs_cos_le_one _
        have h1 : |(j.val : ℝ) ^ r| * |Real.cos ((j.val : ℝ) * x + (r : ℝ) * (π / 2))| ≤
            ((m : ℝ) + 1) ^ r * 1 :=
          mul_le_mul hjp hcos (abs_nonneg _) (by positivity)
        have h2 : |(if ε j then (1 : ℝ) else 0)| *
            (|(j.val : ℝ) ^ r| * |Real.cos ((j.val : ℝ) * x + (r : ℝ) * (π / 2))|) ≤
            1 * (((m : ℝ) + 1) ^ r * 1) :=
          mul_le_mul hc h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        linarith
    _ = ((m : ℝ) + 1) ^ (r + 1) := by
        simp [pow_succ']

/-- If `x₀, y ∈ [u, u + s]` with `0 < u` and `s ≤ u`, then `1 / y ≤ 2 / x₀`. -/
lemma one_div_le_two_div_of_mem_Icc {u s x₀ y : ℝ} (hu : 0 < u) (hs : s ≤ u)
    (hx₀ : x₀ ∈ Icc u (u + s)) (hy : y ∈ Icc u (u + s)) :
    1 / y ≤ 2 / x₀ := by
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hu hx₀.1
  have hy_pos : 0 < y := lt_of_lt_of_le hu hy.1
  rw [div_le_div_iff₀ hy_pos hx₀_pos]
  linarith only [hx₀.2, hy.1, hs]

/-- Scaled 6th-derivative Dirichlet bound: if `1 ≤ M`, `1 / y ≤ 2 / x₀`, and
`|dirichletSeq M 6 y| ≤ 4 * (M + 1 / 2) ^ 6 / y`, then
`(δ / M) ^ 2 * |dirichletSeq M 6 y| ≤ 24 * δ ^ 2 * (M + 1 / 2) ^ 4 / x₀`. -/
lemma scaled_dirichletSeq_six_le {M : ℕ} (hM : 1 ≤ M) {δ x₀ y : ℝ}
    (hx₀ : 0 < x₀) (hinv : 1 / y ≤ 2 / x₀)
    (hD6 : |dirichletSeq M 6 y| ≤ 4 * ((M : ℝ) + 1 / 2) ^ 6 / y) :
    (δ / (M : ℝ)) ^ 2 * |dirichletSeq M 6 y| ≤
      24 * δ ^ 2 * ((M : ℝ) + 1 / 2) ^ 4 / x₀ := by
  set T : ℝ := (M : ℝ) + 1 / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : 0 < T := by positivity
  have hTM_sq : T ^ 2 ≤ 3 * (M : ℝ) ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hTM : T ≤ 3 / 2 * (M : ℝ) := by simp only [T]; linarith only [hM1]
    nlinarith only [hTM, hMpos, hTpos]
  have h1 : (δ / (M : ℝ)) ^ 2 * |dirichletSeq M 6 y| ≤ (δ / (M : ℝ)) ^ 2 * (4 * T ^ 6 / y) :=
    mul_le_mul_of_nonneg_left hD6 (sq_nonneg _)
  have h2 : (δ / (M : ℝ)) ^ 2 * (4 * T ^ 6 / y) = (4 * δ ^ 2 * T ^ 6 / (M : ℝ) ^ 2) * (1 / y) := by
    ring
  have h3 : (4 * δ ^ 2 * T ^ 6 / (M : ℝ) ^ 2) * (1 / y) ≤
      (4 * δ ^ 2 * T ^ 6 / (M : ℝ) ^ 2) * (2 / x₀) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  have h4 : (4 * δ ^ 2 * T ^ 6 / (M : ℝ) ^ 2) * (2 / x₀) ≤ 24 * δ ^ 2 * T ^ 4 / x₀ := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hMpos) hx₀) hx₀]
    have hT6 : T ^ 6 = T ^ 4 * T ^ 2 := by ring
    rw [hT6]
    have hcoeff : 0 ≤ 8 * δ ^ 2 * T ^ 4 * x₀ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hTM_sq hcoeff
    linarith only [hmul]
  exact h1.trans (h2 ▸ h3.trans h4)

/-- Scaled 6th-derivative bound for `gPoly`: if `0 < M`, `m + 1 ≤ M`, and `0 ≤ δ ≤ 1`, then
`(δ / M) ^ 2 * |gPolySeq m ε 6 y| ≤ (m + 1) ^ 5`. -/
lemma scaled_gPolySeq_six_le {M m : ℕ} (ε : Fin (m + 1) → Bool)
    (hM : 0 < (M : ℝ)) (hmM : (m : ℝ) + 1 ≤ (M : ℝ)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (y : ℝ) :
    (δ / (M : ℝ)) ^ 2 * |gPolySeq m ε 6 y| ≤ ((m : ℝ) + 1) ^ 5 := by
  have h6 := gPolySeq_abs_le m ε 6 y
  have hδM : (δ / (M : ℝ)) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
    refine pow_le_pow_left₀ (div_nonneg hδ0 hM.le) ?_ 2
    exact div_le_div_of_nonneg_right hδ1 hM.le
  have h1 : (δ / (M : ℝ)) ^ 2 * |gPolySeq m ε 6 y| ≤ (1 / (M : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 7 :=
    mul_le_mul hδM h6 (abs_nonneg _) (by positivity)
  have h2 : (1 / (M : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 7 ≤ ((m : ℝ) + 1) ^ 5 := by
    rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (sq_pos_of_pos hM)]
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmM 2
    have h7 : ((m : ℝ) + 1) ^ 7 = ((m : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 2 := by ring
    rw [h7]
    calc ((m : ℝ) + 1) ^ 5 * ((m : ℝ) + 1) ^ 2
        ≤ ((m : ℝ) + 1) ^ 5 * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 5 := mul_comm _ _
  exact h1.trans h2

/-- Lower bound on the scaled 4th-derivative Dirichlet amplitude on `(0, π]`:
for `1 ≤ M` and `0 < x₀ ≤ π`, `(M : ℝ) ^ 4 / 32768 < (1 / 512) / 16 * (M + 1 / 2) ^ 4 / x₀`. -/
lemma dirichlet_fourth_amp_lower {M : ℕ} (hM : 1 ≤ M) {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_pi : x₀ ≤ π) :
    (M : ℝ) ^ 4 / 32768 < ((1 / 512 : ℝ) / 16) * ((M : ℝ) + 1 / 2) ^ 4 / x₀ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMT : (M : ℝ) ^ 4 ≤ ((M : ℝ) + 1 / 2) ^ 4 :=
    pow_le_pow_left₀ hMpos.le (by linarith only []) 4
  have hpi4 : x₀ < 4 := lt_of_le_of_lt hx₀_pi Real.pi_lt_four
  calc (M : ℝ) ^ 4 / 32768 = ((1 / 512 : ℝ) / 16 * (M : ℝ) ^ 4) / 4 := by ring
    _ < ((1 / 512 : ℝ) / 16 * (M : ℝ) ^ 4) / x₀ :=
        div_lt_div_of_pos_left (by positivity) hx₀ hpi4
    _ ≤ ((1 / 512 : ℝ) / 16 * ((M : ℝ) + 1 / 2) ^ 4) / x₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMT (by positivity)) hx₀.le

/-- Short-interval zero bound (`Lemma 2.1`): `dirichletSum M - gPoly m ε` has at most `5` zeros
in any closed interval `[u, u + 1 / (512 * M)] ⊆ [786432 / M, π]`. -/
lemma short_interval_zeros_le_five {M m : ℕ} (ε : Fin (m + 1) → Bool)
    (hM : 2 ≤ M) (hmM : (m : ℝ) + 1 ≤ (M : ℝ))
    (hm_small : 65536 * ((m : ℝ) + 1) ^ 5 ≤ (M : ℝ) ^ 4)
    {u : ℝ} (hu_lo : (786432 : ℝ) / (M : ℝ) ≤ u) (hu_hi : u + (1 / 512 : ℝ) / (M : ℝ) ≤ π) :
    ({x : ℝ | x ∈ Icc u (u + (1 / 512 : ℝ) / (M : ℝ)) ∧
        dirichletSum M x - gPoly m ε x = 0} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ Icc u (u + (1 / 512 : ℝ) / (M : ℝ)) ∧
        dirichletSum M x - gPoly m ε x = 0} : Set ℝ).ncard ≤ 5 := by
  set δ : ℝ := 1 / 512
  let I := Icc u (u + δ / (M : ℝ))
  set T : ℝ := (M : ℝ) + 1 / 2
  change ({x : ℝ | x ∈ I ∧ dirichletSum M x - gPoly m ε x = 0} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ I ∧ dirichletSum M x - gPoly m ε x = 0} : Set ℝ).ncard ≤ 5
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : 0 < T := by positivity
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  have hI_le : u ≤ u + δ / (M : ℝ) := by linarith [div_nonneg hδ0.le hMpos.le]
  refine ncard_le_of_no_strictMono (K := 5) ?_
  intro z hz_mono hz_mem
  let fSeq : ℕ → ℝ → ℝ := fun k x => dirichletSeq M k x - gPolySeq m ε k x
  have hfSeq : HasDerivSeq fSeq I :=
    hasDerivSeq_sub (fun k x _ => hasDerivSeq_dirichlet M k x (Set.mem_univ _))
      (fun k x _ => hasDerivSeq_gPoly m ε k x (Set.mem_univ _))
  have hz_f : ∀ i : Fin 6, fSeq 0 (z i) = 0 := fun i => by
    simpa [fSeq, dirichletSeq, dirichletSum, gPolySeq, gPoly, cosSeq] using (hz_mem i).2
  obtain ⟨w, hw_mono, hw_mem, hw_zero⟩ :=
    hasDerivSeq_exists_strictMono_zeros hfSeq 4 (m := 2) rfl z hz_mono (fun i => (hz_mem i).1) hz_f
  have hu_lo4 : 256 * (4 : ℝ) / (δ * (M : ℝ)) ≤ u := by
    have : 256 * (4 : ℝ) / (δ * (M : ℝ)) ≤ (786432 : ℝ) / (M : ℝ) := by
      simp only [δ]
      rw [div_le_div_iff₀ (by positivity) hMpos]
      linarith only [hMpos]
    exact this.trans hu_lo
  obtain ⟨x₀, hx₀_mem, hD4_ge⟩ := lemma_2_5_lower (by omega : 1 ≤ M) (by omega : 1 ≤ 4)
    hδ0 hδ1 hu_lo4 hu_hi
  change δ / 8 * T ^ 4 / x₀ ≤ |dirichletSeq M 4 x₀| at hD4_ge
  obtain ⟨y, hy_mem, hf4_le⟩ := hasDerivSeq_abs_le_of_zeros hI_le 2 (fun k t => fSeq (k + 4) t)
    (hasDerivSeq_shift 4 hfSeq) ⟨w, hw_mono, hw_mem, hw_zero⟩ x₀ hx₀_mem
  have hlen : u + δ / (M : ℝ) - u = δ / (M : ℝ) := by ring
  rw [hlen] at hf4_le
  change |fSeq 4 x₀| ≤ (δ / (M : ℝ)) ^ 2 * |fSeq 6 y| at hf4_le
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hy_pos : 0 < y := lt_of_lt_of_le hu_pos hy_mem.1
  have hy_pi : y ≤ π := hy_mem.2.trans hu_hi
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hu_pos hx₀_mem.1
  have hx₀_pi : x₀ ≤ π := hx₀_mem.2.trans hu_hi
  have hTy : 16 * (6 : ℝ) ≤ T * y := by
    have hTM : (M : ℝ) ≤ T := by simp only [T]; linarith only []
    have h1 : 16 * (6 : ℝ) ≤ (M : ℝ) * u := by
      have hmul := mul_le_mul_of_nonneg_left hu_lo hMpos.le
      have hcancel : (M : ℝ) * ((786432 : ℝ) / (M : ℝ)) = 786432 := by field_simp [hMpos.ne']
      linarith only [hmul, hcancel]
    exact h1.trans (mul_le_mul hTM hy_mem.1 hu_pos.le hTpos.le)
  have hD6_le := lemma_2_5_upper M (r := 6) (by omega) hy_pos hy_pi hTy
  have hstep : δ / (M : ℝ) ≤ u :=
    (div_le_div_of_nonneg_right (by norm_num [δ]) hMpos.le).trans hu_lo
  have hinv_le : 1 / y ≤ 2 / x₀ := one_div_le_two_div_of_mem_Icc hu_pos hstep hx₀_mem hy_mem
  have hD6_term : (δ / (M : ℝ)) ^ 2 * |dirichletSeq M 6 y| ≤ 24 * δ ^ 2 * T ^ 4 / x₀ :=
    scaled_dirichletSeq_six_le (by omega) hx₀_pos hinv_le hD6_le
  have hf4_ge : |dirichletSeq M 4 x₀| - |gPolySeq m ε 4 x₀| ≤ |fSeq 4 x₀| :=
    abs_sub_abs_le_abs_sub (dirichletSeq M 4 x₀) (gPolySeq m ε 4 x₀)
  have hf6_le : |fSeq 6 y| ≤ |dirichletSeq M 6 y| + |gPolySeq m ε 6 y| :=
    abs_sub (dirichletSeq M 6 y) (gPolySeq m ε 6 y)
  have hg_comb : δ / 16 * T ^ 4 / x₀ ≤
      |gPolySeq m ε 4 x₀| + (δ / (M : ℝ)) ^ 2 * |gPolySeq m ε 6 y| := by
    have h24 : 24 * δ ^ 2 * T ^ 4 / x₀ ≤ δ / 16 * T ^ 4 / x₀ := by
      refine div_le_div_of_nonneg_right ?_ hx₀_pos.le
      have hcoeff : 24 * δ ^ 2 ≤ δ / 16 := by norm_num [δ]
      exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hTpos.le 4)
    have hmul6 : (δ / (M : ℝ)) ^ 2 * |fSeq 6 y| ≤
        (δ / (M : ℝ)) ^ 2 * |dirichletSeq M 6 y| + (δ / (M : ℝ)) ^ 2 * |gPolySeq m ε 6 y| := by
      have h := mul_le_mul_of_nonneg_left hf6_le (sq_nonneg (δ / (M : ℝ)))
      linarith only [h]
    have hhalf : δ / 8 * T ^ 4 / x₀ - δ / 16 * T ^ 4 / x₀ = δ / 16 * T ^ 4 / x₀ := by ring
    linarith only [hD4_ge, hf4_ge, hf4_le, hmul6, hD6_term, h24, hhalf]
  have hg4_ub : |gPolySeq m ε 4 x₀| ≤ ((m : ℝ) + 1) ^ 5 := gPolySeq_abs_le m ε 4 x₀
  have hg6_ub : (δ / (M : ℝ)) ^ 2 * |gPolySeq m ε 6 y| ≤ ((m : ℝ) + 1) ^ 5 :=
    scaled_gPolySeq_six_le ε hMpos hmM hδ0.le hδ1 y
  have hLHS_gt : (M : ℝ) ^ 4 / 32768 < δ / 16 * T ^ 4 / x₀ :=
    dirichlet_fourth_amp_lower (by omega) hx₀_pos hx₀_pi
  linarith only [hm_small, hg_comb, hg4_ub, hg6_ub, hLHS_gt]

/-- Finite union subadditivity for `Set.ncard`. -/
lemma ncard_biUnion_finset_le_sum {ι α : Type*} (s : Finset ι) (Z : ι → Set α) :
    (⋃ j ∈ s, Z j).ncard ≤ ∑ j ∈ s, (Z j).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ j ∈ insert a s, Z j) = Z a ∪ ⋃ j ∈ s, Z j := by
      ext x; simp [Finset.mem_insert]
    rw [hEq]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Covering an open interval `(u, v)` (`v ≤ R`) by `k = ⌊(v - u) / h⌋₊` contiguous closed
blocks of width `h > 0` plus one tail block of width `h` ending at most at `R`. -/
lemma Ioo_subset_tile_union {u v h R : ℝ} (hh : 0 < h) (hvR : v ≤ R) :
    Ioo u v ⊆
      Icc (if u + (⌊(v - u) / h⌋₊ : ℝ) * h + h ≤ R
           then u + (⌊(v - u) / h⌋₊ : ℝ) * h else R - h)
          ((if u + (⌊(v - u) / h⌋₊ : ℝ) * h + h ≤ R
            then u + (⌊(v - u) / h⌋₊ : ℝ) * h else R - h) + h) ∪
      ⋃ j : Fin ⌊(v - u) / h⌋₊, Icc (u + (j.val : ℝ) * h) (u + ((j.val : ℝ) + 1) * h) := by
  set k : ℕ := ⌊(v - u) / h⌋₊
  let tailStart : ℝ := if u + (k : ℝ) * h + h ≤ R then u + (k : ℝ) * h else R - h
  change Ioo u v ⊆ Icc tailStart (tailStart + h) ∪
    ⋃ j : Fin k, Icc (u + (j.val : ℝ) * h) (u + ((j.val : ℝ) + 1) * h)
  intro x hx
  rcases le_or_gt (u + (k : ℝ) * h) x with hge | hlt
  · left
    dsimp only [tailStart]
    split_ifs with hle
    · refine ⟨hge, ?_⟩
      have hfl : (v - u) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hh] at hfl
      linarith [hx.2]
    · have hgt : R < u + (k : ℝ) * h + h := not_le.mp hle
      refine ⟨by linarith, by linarith [hx.2, hvR]⟩
  · right
    have hidx_nonneg : 0 ≤ (x - u) / h := div_nonneg (by linarith [hx.1]) hh.le
    let jnat : ℕ := ⌊(x - u) / h⌋₊
    have hj_lt_k : jnat < k := by
      have hlt1 : (x - u) / h < (k : ℝ) := by
        rw [div_lt_iff₀ hh]; linarith
      exact (Nat.floor_lt hidx_nonneg).mpr hlt1
    refine Set.mem_iUnion.mpr ⟨⟨jnat, hj_lt_k⟩, ⟨?_, ?_⟩⟩
    · have hfl : (jnat : ℝ) ≤ (x - u) / h := Nat.floor_le hidx_nonneg
      rw [le_div_iff₀ hh] at hfl
      linarith
    · have hfl : (x - u) / h < (jnat : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hh] at hfl
      linarith

/-- Open-interval zero bound by tiling `(u, v) ⊆ [786432 / M, π]` with short intervals of width
`1 / (512 * M)`. -/
lemma open_interval_zeros_bound {M m : ℕ} (ε : Fin (m + 1) → Bool)
    (hM : 2 ^ 20 ≤ M) (hmM : (m : ℝ) + 1 ≤ (M : ℝ))
    (hm_small : 65536 * ((m : ℝ) + 1) ^ 5 ≤ (M : ℝ) ^ 4)
    {u v : ℝ} (huv : u < v) (hu_lo : (786432 : ℝ) / (M : ℝ) ≤ u) (hv_hi : v ≤ π) :
    ({x : ℝ | x ∈ Ioo u v ∧ dirichletSum M x - gPoly m ε x = 0} : Set ℝ).Finite ∧
    (({x : ℝ | x ∈ Ioo u v ∧ dirichletSum M x - gPoly m ε x = 0} : Set ℝ).ncard : ℝ) ≤
      2560 * (M : ℝ) * (v - u) + 5 := by
  classical
  let S := {x : ℝ | x ∈ Ioo u v ∧ dirichletSum M x - gPoly m ε x = 0}
  change S.Finite ∧ (S.ncard : ℝ) ≤ 2560 * (M : ℝ) * (v - u) + 5
  set h : ℝ := (1 / 512 : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by positivity
  have ha0_plus_h : (786432 : ℝ) / (M : ℝ) + h ≤ π := by
    have hMbig : (1048576 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : (786432 : ℝ) / (M : ℝ) + h ≤ 1 := by
      simp only [h]
      rw [← add_div, div_le_one hMpos]
      linarith
    linarith [Real.pi_gt_three]
  set k : ℕ := ⌊(v - u) / h⌋₊
  let J : Fin k → Set ℝ := fun j => Icc (u + (j.val : ℝ) * h) (u + ((j.val : ℝ) + 1) * h)
  let tailStart : ℝ := if u + (k : ℝ) * h + h ≤ π then u + (k : ℝ) * h else π - h
  let Jtail : Set ℝ := Icc tailStart (tailStart + h)
  let Z : Set ℝ → Set ℝ := fun A => {x : ℝ | x ∈ A ∧ dirichletSum M x - gPoly m ε x = 0}
  have hJ_bound : ∀ j : Fin k, (Z (J j)).Finite ∧ (Z (J j)).ncard ≤ 5 := by
    intro j
    have hstart : (786432 : ℝ) / (M : ℝ) ≤ u + (j.val : ℝ) * h := by
      linarith [mul_nonneg (Nat.cast_nonneg j.val) hh_pos.le]
    have hend : u + (j.val : ℝ) * h + h ≤ π := by
      have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.isLt
      have hk_le : (k : ℝ) * h ≤ v - u := by
        have hfl : (k : ℝ) ≤ (v - u) / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
        rwa [le_div_iff₀ hh_pos] at hfl
      have hmul : ((j.val : ℝ) + 1) * h ≤ (k : ℝ) * h := by
        push_cast at hj1
        exact mul_le_mul_of_nonneg_right hj1 hh_pos.le
      linarith
    have hreq : J j = Icc (u + (j.val : ℝ) * h) (u + (j.val : ℝ) * h + (1 / 512 : ℝ) / (M : ℝ)) := by
      simp only [J, h]; congr 1; ring
    rw [hreq]
    exact short_interval_zeros_le_five ε (by omega) hmM hm_small hstart hend
  have htail_bound : (Z Jtail).Finite ∧ (Z Jtail).ncard ≤ 5 := by
    have hstart : (786432 : ℝ) / (M : ℝ) ≤ tailStart := by
      dsimp only [tailStart]
      split_ifs with hle
      · linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
      · linarith
    have hend : tailStart + h ≤ π := by
      dsimp only [tailStart]
      split_ifs with hle
      · exact hle
      · linarith
    exact short_interval_zeros_le_five ε (by omega) hmM hm_small hstart hend
  have hcov : S ⊆ Z Jtail ∪ ⋃ j : Fin k, Z (J j) := by
    intro x hx
    rcases Ioo_subset_tile_union hh_pos hv_hi hx.1 with htail | hblk
    · exact Or.inl ⟨htail, hx.2⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hblk
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj, hx.2⟩)
  have hunion_fin : (Z Jtail ∪ ⋃ j : Fin k, Z (J j)).Finite :=
    htail_bound.1.union (Set.finite_iUnion fun j => (hJ_bound j).1)
  have hS_fin : S.Finite := hunion_fin.subset hcov
  have hbi_ncard : (⋃ j : Fin k, Z (J j)).ncard ≤ ∑ j : Fin k, (Z (J j)).ncard := by
    have hall : (⋃ j : Fin k, Z (J j)) = ⋃ j ∈ (Finset.univ : Finset (Fin k)), Z (J j) := by
      ext x; simp
    rw [hall]
    exact ncard_biUnion_finset_le_sum Finset.univ (fun j => Z (J j))
  have hcard_nat : S.ncard ≤ 5 * k + 5 := by
    calc S.ncard ≤ (Z Jtail ∪ ⋃ j : Fin k, Z (J j)).ncard := Set.ncard_le_ncard hcov hunion_fin
      _ ≤ (Z Jtail).ncard + (⋃ j : Fin k, Z (J j)).ncard := Set.ncard_union_le _ _
      _ ≤ 5 + ∑ _j : Fin k, 5 :=
          Nat.add_le_add htail_bound.2 (hbi_ncard.trans (Finset.sum_le_sum fun j _ => (hJ_bound j).2))
      _ = 5 * k + 5 := by simp [Nat.mul_comm, Nat.add_comm]
  refine ⟨hS_fin, ?_⟩
  have hcard_real : (S.ncard : ℝ) ≤ 5 * (k : ℝ) + 5 := by exact_mod_cast hcard_nat
  have hk_le : (k : ℝ) ≤ (v - u) / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
  have h5k : 5 * (k : ℝ) ≤ 2560 * (M : ℝ) * (v - u) := by
    have h1 : 5 * (k : ℝ) ≤ 5 * ((v - u) / h) := by linarith
    refine h1.trans_eq ?_
    simp only [h]
    field_simp [hMpos.ne']
    ring
  linarith

/-! ### Section 6: Deterministic Zero Bound in Terms of `volume (E m ε)` (`Lemma 3.1`) -/

/-- Set of `x ∈ (0, π]` where `|gPoly m ε x - 1 / 2| < sinEnv x`, on which `dirichletSum M - gPoly m ε`
can vanish. -/
noncomputable def badSet (m : ℕ) (ε : Fin (m + 1) → Bool) : Set ℝ :=
  {x : ℝ | x ∈ Ioc 0 π ∧ |gPoly m ε x - 1 / 2| < sinEnv x}

lemma exists_mem_Ioo_of_sorted {K : ℕ} {u : Fin (K + 1) → ℝ}
    {x : ℝ} (hx_lo : u 0 ≤ x) (hx_hi : x ≤ u (Fin.last K))
    (hnot : ∀ i : Fin (K + 1), x ≠ u i) :
    ∃ j : Fin K, x ∈ Ioo (u j.castSucc) (u j.succ) := by
  classical
  let s : Finset (Fin (K + 1)) := Finset.univ.filter (fun i => u i < x)
  have h0_mem : (0 : Fin (K + 1)) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_ne hx_lo (hnot 0).symm
  have hs_ne : s.Nonempty := ⟨0, h0_mem⟩
  let i₀ : Fin (K + 1) := s.max' hs_ne
  have hi₀_lt : u i₀ < x := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
  have hi₀_ne_last : i₀ ≠ Fin.last K := by
    intro heq
    rw [heq] at hi₀_lt
    linarith
  have hi₀_val : i₀.val < K := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt)
    (fun h => hi₀_ne_last (Fin.ext h))
  let j : Fin K := ⟨i₀.val, hi₀_val⟩
  have hj_cast : j.castSucc = i₀ := Fin.ext rfl
  refine ⟨j, ?_, ?_⟩
  · rwa [hj_cast]
  · have hnot_mem : j.succ ∉ s := by
      intro hmem
      have hle := Finset.le_max' s j.succ hmem
      have hlt : i₀ < j.succ := by
        change i₀.val < i₀.val + 1; exact Nat.lt_succ_self _
      exact not_lt.mpr hle hlt
    have hge : x ≤ u j.succ := by
      by_contra hlt
      exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
    exact lt_of_le_of_ne hge (hnot j.succ)

/-- Continuity of `x ↦ |gPoly m ε x - 1 / 2| - sinEnv x` on any closed subinterval `[a, b] ⊆ (0, π]`. -/
lemma continuousOn_gPoly_sub_sinEnv (m : ℕ) (ε : Fin (m + 1) → Bool)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ π) :
    ContinuousOn (fun x => |gPoly m ε x - 1 / 2| - sinEnv x) (Icc a b) := by
  have hg : Continuous (gPoly m ε) := by
    unfold gPoly
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h1 : ContinuousOn (fun x => |gPoly m ε x - 1 / 2|) (Icc a b) :=
    (hg.sub continuous_const).abs.continuousOn
  have h2 : ContinuousOn sinEnv (Icc a b) := by
    unfold sinEnv
    refine continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn)
      fun x hx => ?_
    have hpos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha, hx.1]) (by linarith [hb, hx.2, Real.pi_pos])
    linarith
  exact h1.sub h2

/-- If `φ` is continuous on `[a, b]` (`a < b`) and never vanishes on `(a, b)`, then `φ` has
constant strict sign on `(a, b)`. -/
lemma continuousOn_sign_dichotomy_Ioo {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn φ (Icc a b)) (hne : ∀ x ∈ Ioo a b, φ x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < φ x) ∨ (∀ x ∈ Ioo a b, φ x < 0) := by
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_Ioo.mpr hab
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · right
    intro x hx
    by_contra hge
    have hpos' : 0 < φ x := lt_of_le_of_ne (not_lt.mp hge) (hne x hx).symm
    rcases le_total x₀ x with hxx | hxx
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hxx
        (hcont.mono (Icc_subset_Icc hx₀.1.le hx.2.le)) ⟨hneg.le, hpos'.le⟩
      exact hne c ⟨hx₀.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx.2⟩ hc0
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hxx
        (hcont.mono (Icc_subset_Icc hx.1.le hx₀.2.le)) ⟨hneg.le, hpos'.le⟩
      exact hne c ⟨hx.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx₀.2⟩ hc0
  · left
    intro x hx
    by_contra hle
    have hneg' : φ x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
    rcases le_total x x₀ with hxx | hxx
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hxx
        (hcont.mono (Icc_subset_Icc hx.1.le hx₀.2.le)) ⟨hneg'.le, hpos.le⟩
      exact hne c ⟨hx.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx₀.2⟩ hc0
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hxx
        (hcont.mono (Icc_subset_Icc hx₀.1.le hx.2.le)) ⟨hneg'.le, hpos.le⟩
      exact hne c ⟨hx₀.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx.2⟩ hc0

/-- For a strictly increasing grid `u : Fin (K + 1) → ℝ`, the sum of lengths of open subintervals
`(u j.castSucc, u j.succ)` indexed by `s ⊆ Fin K` whose union lies inside a finite-measure set `B`
is bounded above by `(volume B).toReal`. -/
lemma sum_sorted_Ioo_lengths_le_volume_toReal {K : ℕ} {u : Fin (K + 1) → ℝ}
    (hu_mono : StrictMono u) (s : Finset (Fin K)) {B : Set ℝ}
    (hB_lt_top : volume B ≠ ⊤)
    (hsub : (⋃ j ∈ s, Ioo (u j.castSucc) (u j.succ)) ⊆ B) :
    ∑ j ∈ s, (u j.succ - u j.castSucc) ≤ (volume B).toReal := by
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin K)) (fun j => Ioo (u j.castSucc) (u j.succ)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : u j₁.succ ≤ u j₂.castSucc := hu_mono.monotone (by
        change j₁.val + 1 ≤ j₂.val; exact Nat.succ_le_of_lt hlt)
      linarith [hx1.2, hx2.1]
    · have hle : u j₂.succ ≤ u j₁.castSucc := hu_mono.monotone (by
        change j₂.val + 1 ≤ j₁.val; exact Nat.succ_le_of_lt hgt)
      linarith [hx2.2, hx1.1]
  have hmeas_sum : (∑ j ∈ s, volume (Ioo (u j.castSucc) (u j.succ))) ≤ volume B := by
    rw [← measure_biUnion_finset hdisj (fun j _ => measurableSet_Ioo)]
    exact measure_mono hsub
  have hsum_eq : ∑ j ∈ s, volume (Ioo (u j.castSucc) (u j.succ)) =
      ENNReal.ofReal (∑ j ∈ s, (u j.succ - u j.castSucc)) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j _ => sub_nonneg.mpr (hu_mono (Fin.castSucc_lt_succ (i := j))).le)]
    refine Finset.sum_congr rfl fun j _ => Real.volume_Ioo
  rw [hsum_eq] at hmeas_sum
  exact (ENNReal.ofReal_le_iff_le_toReal hB_lt_top).mp hmeas_sum

/-- Any finite set `F ⊆ [a, b]` containing both endpoints `a < b` admits a strictly increasing
enumeration `u : Fin (K + 1) → ℝ` with `F.card = K + 1`, `u 0 = a`, `u (Fin.last K) = b`,
image `F`, and no points of `F` in any open subinterval `(u j.castSucc, u j.succ)`. -/
lemma finset_Icc_orderEmb_props {F : Finset ℝ} {a b : ℝ} (hab : a < b)
    (ha : a ∈ F) (hb : b ∈ F) (hF_sub : ∀ x ∈ F, x ∈ Icc a b) :
    ∃ (K : ℕ) (u : Fin (K + 1) → ℝ),
      F.card = K + 1 ∧ StrictMono u ∧ (∀ i, u i ∈ F) ∧
      (∀ y ∈ F, ∃ i, u i = y) ∧ u 0 = a ∧ u (Fin.last K) = b ∧
      (∀ j : Fin K, ∀ x ∈ Ioo (u j.castSucc) (u j.succ), x ∉ F) := by
  classical
  have hF_card_ge2 : 2 ≤ F.card := by
    have hne : a ≠ b := hab.ne
    have hsub : ({a, b} : Finset ℝ) ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha
      · rw [Finset.mem_singleton.mp hx1]; exact hb
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  set K : ℕ := F.card - 1
  have hK_eq : F.card = K + 1 := by omega
  let u : Fin (K + 1) → ℝ := F.orderEmbOfFin hK_eq
  have hu_mono : StrictMono u := (F.orderEmbOfFin hK_eq).strictMono
  have hu_mem : ∀ i, u i ∈ F := fun i => Finset.orderEmbOfFin_mem F hK_eq i
  have hu_surj : ∀ y ∈ F, ∃ i : Fin (K + 1), u i = y := by
    have himg : Finset.univ.image u = F := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact hu_mem i
      · rw [Finset.card_image_of_injective _ hu_mono.injective, Finset.card_univ, Fintype.card_fin]
        omega
    intro y hy
    rw [← himg] at hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi⟩
  have hu_0 : u 0 = a := by
    have hle1 : a ≤ u 0 := (hF_sub (u 0) (hu_mem 0)).1
    have hle2 : u 0 ≤ a := by
      obtain ⟨i, hi⟩ := hu_surj a ha
      rw [← hi]
      exact hu_mono.monotone (Fin.zero_le i)
    exact le_antisymm hle2 hle1
  have hu_last : u (Fin.last K) = b := by
    have hle1 : u (Fin.last K) ≤ b := (hF_sub (u (Fin.last K)) (hu_mem (Fin.last K))).2
    have hle2 : b ≤ u (Fin.last K) := by
      obtain ⟨i, hi⟩ := hu_surj b hb
      rw [← hi]
      exact hu_mono.monotone (Fin.le_last i)
    exact le_antisymm hle1 hle2
  have hno_in : ∀ j : Fin K, ∀ x ∈ Ioo (u j.castSucc) (u j.succ), x ∉ F := by
    intro j x hx hxF
    obtain ⟨i, hi'⟩ := hu_surj x hxF
    have hlt1 : j.castSucc < i := hu_mono.lt_iff_lt.mp (hi'.symm ▸ hx.1)
    have hlt2 : i < j.succ := hu_mono.lt_iff_lt.mp (hi'.symm ▸ hx.2)
    have : j.val < i.val ∧ i.val < j.val + 1 := ⟨hlt1, hlt2⟩
    omega
  exact ⟨K, u, hK_eq, hu_mono, hu_mem, hu_surj, hu_0, hu_last, hno_in⟩

/-- Envelope exclusion: if `x ∈ (0, π]` and `sinEnv x < |gPoly m ε x - 1 / 2|`, then
`dirichletSum M x - gPoly m ε x ≠ 0`. -/
lemma dirichlet_sub_gPoly_ne_zero_of_sinEnv_lt (M m : ℕ) (ε : Fin (m + 1) → Bool)
    {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π) (hgt : sinEnv x < |gPoly m ε x - 1 / 2|) :
    dirichletSum M x - gPoly m ε x ≠ 0 := by
  intro hfz
  have hsin_pos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hD := dirichlet_eq_half_add_div M hsin_pos.ne'
  have hg_eq : gPoly m ε x - 1 / 2 =
      Real.sin (((M : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
    linarith
  have habs_le : |gPoly m ε x - 1 / 2| ≤ sinEnv x := by
    rw [hg_eq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin (x / 2))]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by linarith)
  linarith

/-- The bad set `badSet m ε ⊆ (0, π]` has finite Lebesgue measure. -/
lemma volume_badSet_ne_top (m : ℕ) (ε : Fin (m + 1) → Bool) :
    volume (badSet m ε) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (Ioc (0 : ℝ) π)) ?_ (measure_mono fun _ hx => hx.1)
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

/-- Combining a finite boundary set `F` with per-interval affine zero bounds
`((Zj j).ncard : ℝ) ≤ C * (u j.succ - u j.castSucc) + D` over `j ∈ s ⊆ Fin K`. -/
lemma ncard_le_of_cover_finset_and_intervals {K : ℕ} {u : Fin (K + 1) → ℝ}
    {F : Finset ℝ} {s : Finset (Fin K)} {S : Set ℝ} {Zj : Fin K → Set ℝ}
    {C D V : ℝ} (hC : 0 ≤ C)
    (hcov : S ⊆ (F : Set ℝ) ∪ ⋃ j ∈ s, Zj j)
    (hZj : ∀ j ∈ s, (Zj j).Finite ∧ ((Zj j).ncard : ℝ) ≤ C * (u j.succ - u j.castSucc) + D)
    (hvol : ∑ j ∈ s, (u j.succ - u j.castSucc) ≤ V) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (F.card : ℝ) + C * V + D * (s.card : ℝ) := by
  have hunion_fin : ((F : Set ℝ) ∪ ⋃ j ∈ s, Zj j).Finite :=
    F.finite_toSet.union (s.finite_toSet.biUnion fun j hj => (hZj j hj).1)
  have hS_fin : S.Finite := hunion_fin.subset hcov
  have hbi_ncard : (⋃ j ∈ s, Zj j).ncard ≤ ∑ j ∈ s, (Zj j).ncard :=
    ncard_biUnion_finset_le_sum s Zj
  have hS_ncard : S.ncard ≤ F.card + ∑ j ∈ s, (Zj j).ncard := by
    calc S.ncard ≤ ((F : Set ℝ) ∪ ⋃ j ∈ s, Zj j).ncard := Set.ncard_le_ncard hcov hunion_fin
      _ ≤ (F : Set ℝ).ncard + (⋃ j ∈ s, Zj j).ncard := Set.ncard_union_le _ _
      _ = F.card + (⋃ j ∈ s, Zj j).ncard := by rw [Set.ncard_coe_finset]
      _ ≤ F.card + ∑ j ∈ s, (Zj j).ncard := Nat.add_le_add_left hbi_ncard _
  refine ⟨hS_fin, ?_⟩
  have hreal : (S.ncard : ℝ) ≤ (F.card : ℝ) + ∑ j ∈ s, ((Zj j).ncard : ℝ) := by
    exact_mod_cast hS_ncard
  have hsum_real : ∑ j ∈ s, ((Zj j).ncard : ℝ) ≤
      C * ∑ j ∈ s, (u j.succ - u j.castSucc) + D * (s.card : ℝ) := by
    calc ∑ j ∈ s, ((Zj j).ncard : ℝ)
        ≤ ∑ j ∈ s, (C * (u j.succ - u j.castSucc) + D) :=
          Finset.sum_le_sum fun j hj => (hZj j hj).2
      _ = C * (∑ j ∈ s, (u j.succ - u j.castSucc)) + D * (s.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hmul_vol : C * (∑ j ∈ s, (u j.succ - u j.castSucc)) ≤ C * V :=
    mul_le_mul_of_nonneg_left hvol hC
  linarith

/-- Adjoining endpoints `a < b` to `B ∩ (a, b)` for a finite set `B : Set ℝ` yields a finite set
`F ⊆ [a, b]` containing `a`, `b`, and every point of `B ∩ (a, b)`, with `F.card ≤ B.ncard + 2`. -/
lemma finset_adjoin_endpoints_inter_Ioo {B : Set ℝ} {a b : ℝ} (hab : a < b) (hB : B.Finite) :
    ∃ F : Finset ℝ,
      a ∈ F ∧ b ∈ F ∧ (∀ x ∈ F, x ∈ Icc a b) ∧
      (∀ x ∈ B ∩ Ioo a b, x ∈ F) ∧ F.card ≤ B.ncard + 2 := by
  classical
  let B_in := B ∩ Ioo a b
  have hBin_fin : B_in.Finite := hB.subset Set.inter_subset_left
  let F : Finset ℝ := insert a (insert b hBin_fin.toFinset)
  refine ⟨F, Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b _),
    ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, hab.le⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨hab.le, le_rfl⟩
      · have hmem := (hBin_fin.mem_toFinset.mp hx2).2
        exact ⟨hmem.1.le, hmem.2.le⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hBin_fin.mem_toFinset.mpr hx))
  · have h1 : F.card ≤ hBin_fin.toFinset.card + 2 := by
      have hc1 := Finset.card_insert_le a (insert b hBin_fin.toFinset)
      have hc2 := Finset.card_insert_le b hBin_fin.toFinset
      dsimp only [F]
      omega
    have h2 : hBin_fin.toFinset.card ≤ B.ncard := by
      have hnc : hBin_fin.toFinset.card = B_in.ncard := by
        rw [← Set.ncard_coe_finset, hBin_fin.coe_toFinset]
      rw [hnc]
      exact Set.ncard_le_ncard Set.inter_subset_left hB
    omega

/-- Covering a subset `S ⊆ [a, b]` by a finite grid `F` enumerated by `u : Fin (K + 1) → ℝ`
(`u 0 = a`, `u (Fin.last K) = b`) together with per-interval subsets `Zj j` over `j ∈ s`,
whenever `Zj j = ∅` for all `j ∉ s`. -/
lemma subset_finset_union_biUnion_of_empty {K : ℕ} {u : Fin (K + 1) → ℝ}
    {F : Finset ℝ} {s : Finset (Fin K)} {S : Set ℝ} {Zj : Fin K → Set ℝ} {a b : ℝ}
    (hu_mem : ∀ i, u i ∈ F) (hu_0 : u 0 = a) (hu_last : u (Fin.last K) = b)
    (hS_sub : S ⊆ Icc a b)
    (hmem_Zj : ∀ j x, x ∈ S → x ∈ Ioo (u j.castSucc) (u j.succ) → x ∈ Zj j)
    (hempty : ∀ j : Fin K, j ∉ s → Zj j = ∅) :
    S ⊆ (F : Set ℝ) ∪ ⋃ j ∈ s, Zj j := by
  intro x hx
  by_cases hxF : x ∈ F
  · exact Or.inl hxF
  · right
    have hnot : ∀ i : Fin (K + 1), x ≠ u i := fun i heq => hxF (heq ▸ hu_mem i)
    obtain ⟨j, hj⟩ := exists_mem_Ioo_of_sorted (hu_0.symm ▸ (hS_sub hx).1)
      (hu_last.symm ▸ (hS_sub hx).2) hnot
    have hxZ : x ∈ Zj j := hmem_Zj j x hx hj
    have hj_s : j ∈ s := by
      by_contra hns
      rw [hempty j hns] at hxZ
      exact hxZ
    exact Set.mem_biUnion hj_s hxZ

/-- Deterministic zero bound on `[786432 / M, π]` (`Lemma 3.1`) in terms of `m` and
`(volume (badSet m ε)).toReal`. -/
lemma zeros_Icc_a0_pi_bound {M m : ℕ} (ε : Fin (m + 1) → Bool)
    (hM : 2 ^ 20 ≤ M) (hmM : (m : ℝ) + 1 ≤ (M : ℝ))
    (hm_small : 65536 * ((m : ℝ) + 1) ^ 5 ≤ (M : ℝ) ^ 4) :
    ({x : ℝ | x ∈ Icc ((786432 : ℝ) / (M : ℝ)) π ∧
        dirichletSum M x - gPoly m ε x = 0} : Set ℝ).Finite ∧
    (({x : ℝ | x ∈ Icc ((786432 : ℝ) / (M : ℝ)) π ∧
        dirichletSum M x - gPoly m ε x = 0} : Set ℝ).ncard : ℝ) ≤
      48 * (m : ℝ) + 31 + 2560 * (M : ℝ) * (volume (badSet m ε)).toReal := by
  classical
  set a₀ : ℝ := (786432 : ℝ) / (M : ℝ)
  let S := {x : ℝ | x ∈ Icc a₀ π ∧ dirichletSum M x - gPoly m ε x = 0}
  change S.Finite ∧ (S.ncard : ℝ) ≤ 48 * (m : ℝ) + 31 + 2560 * (M : ℝ) * (volume (badSet m ε)).toReal
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_lt_pi : a₀ < π := by
    have hMbig : (1048576 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : a₀ < 1 := by
      simp only [a₀]
      rw [div_lt_one hMpos]; linarith
    linarith [Real.pi_gt_three]
  let B := {x : ℝ | x ∈ Ioc 0 π ∧ |gPoly m ε x - 1 / 2| = sinEnv x}
  obtain ⟨hB_fin, hB_card⟩ : B.Finite ∧ B.ncard ≤ 8 * m + 4 := boundary_zeros_bound m ε
  obtain ⟨F, ha₀_mem, hpi_mem, hF_sub, hBin_sub, hF_card_B⟩ :=
    finset_adjoin_endpoints_inter_Ioo ha₀_lt_pi hB_fin
  have hF_card_le : F.card ≤ 8 * m + 6 := hF_card_B.trans (Nat.add_le_add_right hB_card 2)
  obtain ⟨K, u, hK_eq, hu_mono, hu_mem, _, hu_0, hu_last, hno_in⟩ :=
    finset_Icc_orderEmb_props ha₀_lt_pi ha₀_mem hpi_mem hF_sub
  have hK_le : K ≤ 8 * m + 5 := by omega
  let I : Fin K → Set ℝ := fun j => Ioo (u j.castSucc) (u j.succ)
  let φ : ℝ → ℝ := fun x => |gPoly m ε x - 1 / 2| - sinEnv x
  have hI_no_bd : ∀ j : Fin K, ∀ x ∈ I j, φ x ≠ 0 := by
    intro j x hx hφ0
    have hx_oo : x ∈ Ioo a₀ π :=
      ⟨(hF_sub _ (hu_mem j.castSucc)).1.trans_lt hx.1,
       hx.2.trans_le (hF_sub _ (hu_mem j.succ)).2⟩
    exact hno_in j x hx (hBin_sub x ⟨⟨⟨ha₀_pos.trans hx_oo.1, hx_oo.2.le⟩, sub_eq_zero.mp hφ0⟩, hx_oo⟩)
  have hI_dichot : ∀ j : Fin K, (∀ x ∈ I j, 0 < φ x) ∨ (∀ x ∈ I j, φ x < 0) := fun j =>
    continuousOn_sign_dichotomy_Ioo (hu_mono (Fin.castSucc_lt_succ (i := j)))
      (continuousOn_gPoly_sub_sinEnv m ε
        (lt_of_lt_of_le ha₀_pos (hF_sub _ (hu_mem j.castSucc)).1)
        (hF_sub _ (hu_mem j.succ)).2)
      (hI_no_bd j)
  let goodIdx : Finset (Fin K) := Finset.univ.filter (fun j => ∀ x ∈ I j, φ x < 0)
  let Zj : Fin K → Set ℝ := fun j => {x : ℝ | x ∈ I j ∧ dirichletSum M x - gPoly m ε x = 0}
  have hZj_empty : ∀ j : Fin K, j ∉ goodIdx → Zj j = ∅ := by
    intro j hj
    have hpos : ∀ x ∈ I j, 0 < φ x := (hI_dichot j).resolve_right (by simpa [goodIdx] using hj)
    ext x
    simp only [Zj, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxI, hfz⟩
    have hx_oo : x ∈ Ioo a₀ π :=
      ⟨(hF_sub _ (hu_mem j.castSucc)).1.trans_lt hxI.1,
       hxI.2.trans_le (hF_sub _ (hu_mem j.succ)).2⟩
    exact dirichlet_sub_gPoly_ne_zero_of_sinEnv_lt M m ε
      (ha₀_pos.trans hx_oo.1) hx_oo.2.le (sub_pos.mp (hpos x hxI)) hfz
  have hcov : S ⊆ (F : Set ℝ) ∪ ⋃ j ∈ goodIdx, Zj j :=
    subset_finset_union_biUnion_of_empty hu_mem hu_0 hu_last (fun _ hx => hx.1)
      (fun _ _ hx hj => ⟨hj, hx.2⟩) hZj_empty
  have hvol_sum : ∑ j ∈ goodIdx, (u j.succ - u j.castSucc) ≤ (volume (badSet m ε)).toReal := by
    have hsub_bad : (⋃ j ∈ goodIdx, I j) ⊆ badSet m ε := by
      intro x hx
      obtain ⟨j, hj, hxI⟩ := Set.mem_iUnion₂.mp hx
      have hφ_neg : φ x < 0 := (Finset.mem_filter.mp hj).2 x hxI
      have hx_lo : a₀ < x := (hF_sub _ (hu_mem j.castSucc)).1.trans_lt hxI.1
      have hx_hi : x ≤ π := hxI.2.le.trans (hF_sub _ (hu_mem j.succ)).2
      exact ⟨⟨ha₀_pos.trans hx_lo, hx_hi⟩, sub_neg.mp hφ_neg⟩
    exact sum_sorted_Ioo_lengths_le_volume_toReal hu_mono goodIdx (volume_badSet_ne_top m ε) hsub_bad
  obtain ⟨hS_fin, hS_bound⟩ :=
    ncard_le_of_cover_finset_and_intervals (C := 2560 * (M : ℝ)) (D := 5)
      (V := (volume (badSet m ε)).toReal) (by positivity) hcov
      (fun j _ => open_interval_zeros_bound ε hM hmM hm_small
        (hu_mono (Fin.castSucc_lt_succ (i := j)))
        (hF_sub _ (hu_mem j.castSucc)).1
        (hF_sub _ (hu_mem j.succ)).2)
      hvol_sum
  have hgood_le : (goodIdx.card : ℝ) ≤ (K : ℝ) := by
    have : goodIdx.card ≤ Fintype.card (Fin K) := Finset.card_le_univ goodIdx
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hF_real : (F.card : ℝ) ≤ 8 * (m : ℝ) + 6 := by exact_mod_cast hF_card_le
  have hK_real : (K : ℝ) ≤ 8 * (m : ℝ) + 5 := by exact_mod_cast hK_le
  exact ⟨hS_fin, by linarith⟩

/-! ### Section 7: Elementary 1D Esseen Anti-Concentration (`Lemma 4.1` Upper Bound) -/

lemma integral_even_symm {f : ℝ → ℝ} (heven : ∀ t : ℝ, f (-t) = f t)
    (hint : IntervalIntegrable f volume (-1) 0) (hint' : IntervalIntegrable f volume 0 1) :
    ∫ t in (-1 : ℝ)..1, f t = 2 * ∫ t in (0 : ℝ)..1, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hint hint']
  have hleft : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    have hcongr : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (-1 : ℝ)..0, f (0 - t) :=
      intervalIntegral.integral_congr fun t _ => by rw [zero_sub, heven]
    rw [hcongr, intervalIntegral.integral_comp_sub_left f 0]
    norm_num
  linarith

lemma triangle_kernel_integral_zero :
    ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * 0) = 1 := by
  have hcont : Continuous (fun t : ℝ => (1 - |t|) * Real.cos (t * 0)) :=
    (continuous_const.sub continuous_abs).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  rw [integral_even_symm (fun t => by simp [abs_neg])
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - |t|) * Real.cos (t * 0) =
      ∫ t in (0 : ℝ)..1, (1 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - t) t := by
    intro t _
    have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      norm_num
    exact (hasDerivAt_id' t).sub hp
  have hint : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (continuous_id.sub ((continuous_pow 2).div_const 2)).continuousOn hd hint]
  norm_num

lemma triangle_kernel_integral_ne_zero {u : ℝ} (hu : u ≠ 0) :
    ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * u) = 2 * (1 - Real.cos u) / u ^ 2 := by
  have hcont : Continuous (fun t : ℝ => (1 - |t|) * Real.cos (t * u)) :=
    (continuous_const.sub continuous_abs).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  rw [integral_even_symm (fun t => by simp [abs_neg, Real.cos_neg])
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - |t|) * Real.cos (t * u) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * u) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [abs_of_nonneg ht.1]
  rw [hcongr]
  let F : ℝ → ℝ := fun t => ((1 - t) * Real.sin (t * u)) / u - Real.cos (t * u) / u ^ 2
  have hF_cont : Continuous F :=
    (((continuous_const.sub continuous_id).mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).div_const u).sub
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).div_const (u ^ 2))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((1 - t) * Real.cos (t * u)) t := by
    intro t _
    have hlin : HasDerivAt (fun y : ℝ => y * u) u t := by
      simpa using (hasDerivAt_id' t).mul_const u
    have h1 : HasDerivAt (fun y : ℝ => (1 - y) * Real.sin (y * u))
        ((-1) * Real.sin (t * u) + (1 - t) * (Real.cos (t * u) * u)) t :=
      ((hasDerivAt_id' t).const_sub 1).mul hlin.sin
    have h2 : HasDerivAt (fun y : ℝ => Real.cos (y * u)) (-Real.sin (t * u) * u) t :=
      hlin.cos
    have h3 := (h1.div_const u).sub (h2.div_const (u ^ 2))
    convert h3 using 1
    field_simp [hu]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.cos (t * u)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hF_cont.continuousOn hF_deriv hint]
  simp only [F, sub_self, zero_mul, zero_div, one_mul, zero_sub, sub_zero, Real.sin_zero,
    Real.cos_zero]
  ring

lemma indicator_abs_le_triangle_kernel {L : ℝ} (hL : 0 < L) (y : ℝ) :
    (Set.indicator {z : ℝ | |z| ≤ L} (fun _ => (1 : ℝ)) y) ≤
      2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * (y / L)) := by
  by_cases h0 : y / L = 0
  · rw [h0, triangle_kernel_integral_zero]
    by_cases hy : |y| ≤ L
    · have hmem : y ∈ {z : ℝ | |z| ≤ L} := hy
      simp only [Set.indicator_of_mem hmem]
      norm_num
    · have hnmem : y ∉ {z : ℝ | |z| ≤ L} := hy
      simp only [Set.indicator_of_notMem hnmem]
      norm_num
  · rw [triangle_kernel_integral_ne_zero h0]
    by_cases hy : |y| ≤ L
    · have hmem : y ∈ {z : ℝ | |z| ≤ L} := hy
      simp only [Set.indicator_of_mem hmem]
      have hu_le : |y / L| ≤ 1 := by
        rw [abs_div, abs_of_pos hL, div_le_one hL]
        exact hy
      have hu2_le : (y / L) ^ 2 ≤ 1 := by
        have : |y / L| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (y / L)]
        simpa [sq_abs] using this
      have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 (y / L)
      have hnum : (y / L) ^ 2 / 4 ≤ 1 - Real.cos (y / L) := by
        have h4 : (y / L) ^ 4 ≤ (y / L) ^ 2 := by nlinarith [sq_nonneg (y / L)]
        linarith [sq_nonneg (y / L)]
      have hu2_pos : 0 < (y / L) ^ 2 := sq_pos_of_ne_zero h0
      have hdiv : 1 / 2 ≤ 2 * (1 - Real.cos (y / L)) / (y / L) ^ 2 := by
        rw [le_div_iff₀ hu2_pos]
        linarith
      linarith
    · have hnmem : y ∉ {z : ℝ | |z| ≤ L} := hy
      simp only [Set.indicator_of_notMem hnmem]
      have h1 : 0 ≤ 1 - Real.cos (y / L) := by linarith [Real.cos_le_one (y / L)]
      have h2 : 0 ≤ 2 * (1 - Real.cos (y / L)) / (y / L) ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      linarith

def finSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; cases i using Fin.cases <;> simp
  right_inv p := by ext <;> simp

lemma sum_bool_cos_eq_prod :
    ∀ (n : ℕ) (φ₀ : ℝ) (α : Fin n → ℝ),
      ∑ ε : Fin n → Bool,
        Real.cos (φ₀ + ∑ k : Fin n, (if ε k then (1 : ℝ) else -1) * α k) =
      (2 : ℝ) ^ n * Real.cos φ₀ * ∏ k : Fin n, Real.cos (α k) := by
  intro n
  induction n with
  | zero =>
    intro φ₀ α
    rw [Fintype.sum_subsingleton _ (fun i => i.elim0)]
    simp
  | succ n ih =>
    intro φ₀ α
    have heq := Fintype.sum_equiv (finSuccBoolEquiv n)
      (fun ε : Fin (n + 1) → Bool =>
        Real.cos (φ₀ + ∑ k : Fin (n + 1), (if ε k then (1 : ℝ) else -1) * α k))
      (fun p : Bool × (Fin n → Bool) =>
        Real.cos ((φ₀ + (if p.1 then (1 : ℝ) else -1) * α 0) +
          ∑ k : Fin n, (if p.2 k then (1 : ℝ) else -1) * α k.succ))
      (fun ε => by
        simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ]
        congr 1
        exact (add_assoc _ _ _).symm)
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    rw [ih (φ₀ + α 0) (fun k => α k.succ), ih (φ₀ + -α 0) (fun k => α k.succ)]
    rw [Fin.prod_univ_succ, pow_succ]
    have hcos_sum : Real.cos (φ₀ + α 0) + Real.cos (φ₀ + -α 0) = 2 * Real.cos φ₀ * Real.cos (α 0) := by
      rw [← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
      ring
    calc (2 : ℝ) ^ n * Real.cos (φ₀ + α 0) * ∏ k : Fin n, Real.cos (α k.succ) +
          (2 : ℝ) ^ n * Real.cos (φ₀ + -α 0) * ∏ k : Fin n, Real.cos (α k.succ)
        = (2 : ℝ) ^ n * (Real.cos (φ₀ + α 0) + Real.cos (φ₀ + -α 0)) *
            ∏ k : Fin n, Real.cos (α k.succ) := by ring
      _ = (2 : ℝ) ^ n * (2 * Real.cos φ₀ * Real.cos (α 0)) *
            ∏ k : Fin n, Real.cos (α k.succ) := by rw [hcos_sum]
      _ = (2 : ℝ) ^ n * 2 * Real.cos φ₀ * (Real.cos (α 0) * ∏ k : Fin n, Real.cos (α k.succ)) := by
          ring

lemma sum_cos_sq_ge {m : ℕ} (hm : 16 ≤ m) {x : ℝ}
    (hx1 : 2 * π / (m : ℝ) ≤ x) (hx2 : x ≤ π - 2 * π / (m : ℝ)) :
    (m : ℝ) / 4 ≤ ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_frac : 0 ≤ 2 * π / (m : ℝ) := by positivity
  have hsin_ge : 3 / (m : ℝ) ≤ Real.sin x := by
    rcases le_total x (π / 2) with hle | hge
    · have h1 := half_mul_le_sin_of_Icc ⟨by linarith, hle⟩
      have h2 : 3 / (m : ℝ) ≤ x / 2 := by
        have hpi3 : 3 / (m : ℝ) ≤ π / (m : ℝ) :=
          div_le_div_of_nonneg_right Real.pi_gt_three.le hmpos.le
        have hmul : 2 * π / (m : ℝ) = 2 * (π / (m : ℝ)) := by ring
        linarith
      exact h2.trans h1
    · have h1 := half_mul_le_sin_of_Icc (t := π - x) ⟨by linarith, by linarith⟩
      rw [Real.sin_pi_sub] at h1
      have h2 : 3 / (m : ℝ) ≤ (π - x) / 2 := by
        have hpi3 : 3 / (m : ℝ) ≤ π / (m : ℝ) :=
          div_le_div_of_nonneg_right Real.pi_gt_three.le hmpos.le
        have hmul : 2 * π / (m : ℝ) = 2 * (π / (m : ℝ)) := by ring
        linarith
      exact h2.trans h1
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_ge
  have hhalf_arg : 2 * x / 2 = x := by ring
  have hD_eq := dirichlet_eq_half_add_div m (x := 2 * x) (by rw [hhalf_arg]; exact hsin_pos.ne')
  rw [hhalf_arg] at hD_eq
  have hD_abs : |dirichletSum m (2 * x)| ≤ 1 / 2 + (m : ℝ) / 6 := by
    rw [hD_eq]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have h2 : |Real.sin (((m : ℝ) + 1 / 2) * (2 * x)) / (2 * Real.sin x)| ≤ (m : ℝ) / 6 := by
      rw [abs_div, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin_pos)]
      have hden : 6 / (m : ℝ) ≤ 2 * Real.sin x := by
        have h6 : 6 / (m : ℝ) = 2 * (3 / (m : ℝ)) := by ring
        linarith
      calc |Real.sin (((m : ℝ) + 1 / 2) * (2 * x))| / (2 * Real.sin x)
          ≤ 1 / (6 / (m : ℝ)) :=
            div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by positivity) hden
        _ = (m : ℝ) / 6 := by field_simp [hmpos.ne']
    linarith
  have hsum_id : ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 =
      ((m : ℝ) + 1) / 2 + dirichletSum m (2 * x) / 2 := by
    have hcos2 : ∀ k : Fin (m + 1),
        Real.cos ((k.val : ℝ) * x) ^ 2 = 1 / 2 + Real.cos ((k.val : ℝ) * (2 * x)) / 2 := by
      intro k
      have h := Real.cos_two_mul ((k.val : ℝ) * x)
      have harg : 2 * ((k.val : ℝ) * x) = (k.val : ℝ) * (2 * x) := by ring
      rw [harg] at h
      linarith
    simp_rw [hcos2, Finset.sum_add_distrib, ← Finset.sum_div]
    have h1 : (∑ _k : Fin (m + 1), (1 : ℝ)) = (m : ℝ) + 1 := by simp
    have h2 : ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * (2 * x)) = dirichletSum m (2 * x) := by
      unfold dirichletSum
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.cos ((k : ℝ) * (2 * x))) (m + 1)]
    rw [h1, h2]
  rw [hsum_id]
  have hD_ge : -(1 / 2 + (m : ℝ) / 6) ≤ dirichletSum m (2 * x) := (abs_le.mp hD_abs).1
  linarith

lemma integral_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, Real.exp (-(a * t ^ 2)) ≤ 4 / Real.sqrt a := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(a * t ^ 2))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg)
  rw [integral_even_symm (fun t => by simp) (hcont.intervalIntegrable (-1) 0)
    (hcont.intervalIntegrable 0 1)]
  suffices h : ∫ t in (0 : ℝ)..1, Real.exp (-(a * t ^ 2)) ≤ 2 / Real.sqrt a by
    have h4 : 2 * (2 / Real.sqrt a) = 4 / Real.sqrt a := by ring
    linarith
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rcases le_or_gt a 1 with ha1 | ha1
  · have h1 : ∫ t in (0 : ℝ)..1, Real.exp (-(a * t ^ 2)) ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
        intervalIntegrable_const fun t _ => ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hconst : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
    have hsq1 : Real.sqrt a ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have hle : 1 ≤ 2 / Real.sqrt a := by
      rw [le_div_iff₀ hsq_pos]; linarith
    linarith
  · set c : ℝ := 1 / Real.sqrt a
    have hc0 : 0 < c := by positivity
    have hc1 : c < 1 := by
      simp only [c]
      rw [div_lt_one hsq_pos]
      have : Real.sqrt 1 < Real.sqrt a := Real.sqrt_lt_sqrt (by norm_num) ha1
      simpa using this
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1)]
    have hpart1 : ∫ t in (0 : ℝ)..c, Real.exp (-(a * t ^ 2)) ≤ c := by
      have h1 : ∫ t in (0 : ℝ)..c, Real.exp (-(a * t ^ 2)) ≤ ∫ _t in (0 : ℝ)..c, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hc0.le (hcont.intervalIntegrable 0 c)
          intervalIntegrable_const fun t _ => ?_
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      simpa using h1
    have hpart2 : ∫ t in c..1, Real.exp (-(a * t ^ 2)) ≤ c := by
      have hcont_inv : ContinuousOn (fun t : ℝ => 1 / (a * t ^ 2)) (Icc c 1) := by
        refine continuousOn_const.div (continuousOn_const.mul (continuous_pow 2).continuousOn) ?_
        intro t ht
        exact (mul_pos ha (sq_pos_of_pos (lt_of_lt_of_le hc0 ht.1))).ne'
      have hint_inv : IntervalIntegrable (fun t : ℝ => 1 / (a * t ^ 2)) volume c 1 :=
        hcont_inv.intervalIntegrable_of_Icc hc1.le
      have hmono : ∫ t in c..1, Real.exp (-(a * t ^ 2)) ≤ ∫ t in c..1, 1 / (a * t ^ 2) := by
        refine intervalIntegral.integral_mono_on hc1.le (hcont.intervalIntegrable c 1) hint_inv ?_
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hc0 ht.1
        have hpos : 0 < a * t ^ 2 := mul_pos ha (sq_pos_of_pos ht_pos)
        have hexp_ge : a * t ^ 2 ≤ Real.exp (a * t ^ 2) := by
          linarith [Real.add_one_le_exp (a * t ^ 2)]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ hpos hexp_ge
      have hanti_cont : ContinuousOn (fun t : ℝ => -1 / (a * t)) (Icc c 1) := by
        refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
        intro t ht
        exact (mul_pos ha (lt_of_lt_of_le hc0 ht.1)).ne'
      have hanti_deriv : ∀ t ∈ Ioo c 1, HasDerivAt (fun y : ℝ => -1 / (a * y)) (1 / (a * t ^ 2)) t := by
        intro t ht
        have ht_ne : t ≠ 0 := (hc0.trans ht.1).ne'
        have h1 : HasDerivAt (fun y : ℝ => a * y) a t := by
          simpa using (hasDerivAt_id' t).const_mul a
        have h2 := (hasDerivAt_const t (-1 : ℝ)).div h1 (mul_ne_zero ha.ne' ht_ne)
        convert h2 using 1
        field_simp [ha.ne', ht_ne]
        ring
      have hval : ∫ t in c..1, 1 / (a * t ^ 2) = -1 / (a * 1) - (-1 / (a * c)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc1.le hanti_cont hanti_deriv hint_inv
      have hsimp : -1 / (a * 1) - (-1 / (a * c)) = c - 1 / a := by
        simp only [c]
        have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
        field_simp [ha.ne', hsq_pos.ne']
        nlinarith [hsq]
      rw [hval, hsimp] at hmono
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) ha.le]
    have h2c : c + c = 2 / Real.sqrt a := by simp only [c]; ring
    linarith

/-- Two-sided envelope bounds on `sinEnv x = 1 / (2 sin(x / 2))` for `x ∈ (0, π]`:
`1 / 2 ≤ sinEnv x` and `sinEnv x ≤ 2 / x`. -/
lemma sinEnv_bounds {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π) :
    1 / 2 ≤ sinEnv x ∧ sinEnv x ≤ 2 / x := by
  have hsin_ge : x / 4 ≤ Real.sin (x / 2) := quarter_le_sin_half hx0.le hxpi
  have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by linarith) hsin_ge
  refine ⟨?_, ?_⟩
  · simp only [sinEnv]
    rw [le_div_iff₀ (by linarith)]
    linarith [Real.sin_le_one (x / 2)]
  · simp only [sinEnv]
    rw [div_le_div_iff₀ (by linarith) hx0]
    linarith

/-- Centered Rademacher representation of `gPoly m ε x - 1 / 2` via `±1` signs. -/
lemma gPoly_sub_half_eq_rademacher (m : ℕ) (ε : Fin (m + 1) → Bool) (x : ℝ) :
    gPoly m ε x - 1 / 2 =
      ((1 / 2 : ℝ) * (∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x)) - 1 / 2) +
      ∑ k : Fin (m + 1), (if ε k then (1 : ℝ) else -1) * (Real.cos ((k.val : ℝ) * x) / 2) := by
  unfold gPoly
  rw [Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- Product cosine Gaussian upper bound: if `|α k| ≤ 1` for all `k ∈ s`, then
`∏ k ∈ s, |Real.cos (α k)| ≤ Real.exp (-(∑ k ∈ s, α k ^ 2) / 2)`. -/
lemma prod_abs_cos_le_exp_neg_half_sum_sq {ι : Type*} (s : Finset ι) {α : ι → ℝ}
    (hα : ∀ k ∈ s, |α k| ≤ 1) :
    ∏ k ∈ s, |Real.cos (α k)| ≤ Real.exp (-(∑ k ∈ s, α k ^ 2) / 2) := by
  calc ∏ k ∈ s, |Real.cos (α k)|
      ≤ ∏ k ∈ s, Real.exp (-(α k ^ 2 / 2)) :=
        finset_prod_le_prod (fun k _ => abs_nonneg _)
          (fun k hk => abs_cos_le_exp_neg_sq_div_two (hα k hk))
    _ = Real.exp (∑ k ∈ s, -(α k ^ 2 / 2)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ k ∈ s, α k ^ 2) / 2) := by
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

/-- Pointwise Rademacher-Fourier Gaussian bound for `gPoly`: for `16 ≤ m`,
`x ∈ [2π / m, π - 2π / m]`, `1 / 2 ≤ L`, and `t ∈ [-1, 1]`,
`(1 - |t|) * ∑ ε, cos (t * ((gPoly m ε x - 1/2) / L)) ≤ 2^(m+1) * exp (-(m / (32 * L^2) * t^2))`. -/
lemma triangle_mul_sum_bool_cos_gPoly_le {m : ℕ} (hm : 16 ≤ m) {x L t : ℝ}
    (hx1 : 2 * π / (m : ℝ) ≤ x) (hx2 : x ≤ π - 2 * π / (m : ℝ))
    (hL : 1 / 2 ≤ L) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (1 - |t|) * ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) ≤
      (2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2)) := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  have h1mt : 0 ≤ 1 - |t| := by linarith
  have h1mt_le : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
  let μ : ℝ := (1 / 2 : ℝ) * (∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x)) - 1 / 2
  let φ₀ : ℝ := t * (μ / L)
  let α : Fin (m + 1) → ℝ := fun k => t * Real.cos ((k.val : ℝ) * x) / (2 * L)
  have hrewrite : ∀ ε : Fin (m + 1) → Bool,
      t * ((gPoly m ε x - 1 / 2) / L) =
        φ₀ + ∑ k : Fin (m + 1), (if ε k then (1 : ℝ) else -1) * α k := by
    intro ε
    rw [gPoly_sub_half_eq_rademacher m ε x, add_div, mul_add]
    simp only [φ₀, μ, α]
    congr 1
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrewrite]
  rw [sum_bool_cos_eq_prod (m + 1) φ₀ α]
  have hα_abs : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), |α k| ≤ 1 := by
    intro k _
    simp only [α]
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * L)]
    have hnum : |t| * |Real.cos ((k.val : ℝ) * x)| ≤ 1 := by
      calc |t| * |Real.cos _| ≤ 1 * 1 :=
            mul_le_mul ht_abs (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    rw [div_le_one (by linarith)]
    linarith
  have hprod_exp : ∏ k : Fin (m + 1), |Real.cos (α k)| ≤
      Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2)) := by
    refine (prod_abs_cos_le_exp_neg_half_sum_sq Finset.univ hα_abs).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hsum_sq := sum_cos_sq_ge hm hx1 hx2
    have hsum_eq : -(∑ k : Fin (m + 1), α k ^ 2) / 2 =
        -(t ^ 2 / (8 * L ^ 2)) * ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 := by
      have hsq : ∑ k : Fin (m + 1), α k ^ 2 =
          (t ^ 2 / (4 * L ^ 2)) * ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [α]; ring
      rw [hsq]; ring
    rw [hsum_eq]
    have hcoeff : 0 ≤ t ^ 2 / (8 * L ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_sq hcoeff
    have heq_rhs : t ^ 2 / (8 * L ^ 2) * ((m : ℝ) / 4) =
        (m : ℝ) / (32 * L ^ 2) * t ^ 2 := by ring
    linarith
  have hprod_le : (2 : ℝ) ^ (m + 1) * Real.cos φ₀ * ∏ k : Fin (m + 1), Real.cos (α k) ≤
      (2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
    have hcosφ : |Real.cos φ₀| ≤ 1 := Real.abs_cos_le_one φ₀
    have h1 : (2 : ℝ) ^ (m + 1) * |Real.cos φ₀| ≤ (2 : ℝ) ^ (m + 1) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m + 1)]
    exact mul_le_mul h1 hprod_exp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hnn_exp : 0 ≤ (2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2)) := by
    positivity
  calc (1 - |t|) * ((2 : ℝ) ^ (m + 1) * Real.cos φ₀ * ∏ k : Fin (m + 1), Real.cos (α k))
      ≤ (1 - |t|) * ((2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod_le h1mt
    _ ≤ 1 * ((2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2))) :=
        mul_le_mul_of_nonneg_right h1mt_le hnn_exp
    _ = (2 : ℝ) ^ (m + 1) * Real.exp (-((m : ℝ) / (32 * L ^ 2) * t ^ 2)) := one_mul _

/-- Elementary Gaussian-width bound: for `0 < m_r`, `0 < x`, `0 < L`, and `L ≤ 2 / x`,
`8 / Real.sqrt (m_r / (32 * L ^ 2)) ≤ 96 / (x * Real.sqrt m_r)`. -/
lemma eight_div_sqrt_gaussian_param_le {m_r x L : ℝ} (hm : 0 < m_r) (hx : 0 < x)
    (hL0 : 0 < L) (hLx : L ≤ 2 / x) :
    8 / Real.sqrt (m_r / (32 * L ^ 2)) ≤ 96 / (x * Real.sqrt m_r) := by
  have hsqa : Real.sqrt m_r / (6 * L) ≤ Real.sqrt (m_r / (32 * L ^ 2)) := by
    rw [Real.sqrt_div hm.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32),
      Real.sqrt_sq hL0.le]
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
    have h32 : Real.sqrt 32 ≤ 6 := by
      have : Real.sqrt 32 ≤ Real.sqrt 36 := Real.sqrt_le_sqrt (by norm_num)
      have h36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    nlinarith
  have h1 : 8 / Real.sqrt (m_r / (32 * L ^ 2)) ≤ 8 / (Real.sqrt m_r / (6 * L)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqa
  have h2 : 8 / (Real.sqrt m_r / (6 * L)) = 48 * L / Real.sqrt m_r := by
    field_simp [hL0.ne', (Real.sqrt_pos.mpr hm).ne']
    ring
  have h3 : 48 * L / Real.sqrt m_r ≤ 96 / (x * Real.sqrt m_r) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm) (mul_pos hx (Real.sqrt_pos.mpr hm))]
    have hLx' : L * x ≤ 2 := by
      rwa [le_div_iff₀ hx] at hLx
    nlinarith [Real.sqrt_pos.mpr hm]
  exact h1.trans (h2 ▸ h3)

/-- Pointwise 1D Esseen anti-concentration bound (`Lemma 4.1`): for `16 ≤ m` and
`x ∈ [2π / m, π - 2π / m]`, the sum of indicators of `badSet m ε` over all `ε : Fin (m + 1) → Bool`
is at most `2^(m + 1) * (96 / (x * √m))`. -/
lemma pointwise_avg_indicator_E_le {m : ℕ} (hm : 16 ≤ m) {x : ℝ}
    (hx1 : 2 * π / (m : ℝ) ≤ x) (hx2 : x ≤ π - 2 * π / (m : ℝ)) :
    ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
      (2 : ℝ) ^ (m + 1) * (96 / (x * Real.sqrt (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hxpi : x ≤ π := by
    have hpos_frac : 0 ≤ 2 * π / (m : ℝ) := by positivity
    linarith
  let L : ℝ := sinEnv x
  obtain ⟨hL_ge, hL_le⟩ : 1 / 2 ≤ L ∧ L ≤ 2 / x := sinEnv_bounds hx0 hxpi
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge
  have hind : ∀ ε : Fin (m + 1) → Bool,
      (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
        2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) := by
    intro ε
    have h1 : (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
        Set.indicator {z : ℝ | |z| ≤ L} (fun _ => (1 : ℝ)) (gPoly m ε x - 1 / 2) := by
      by_cases hxE : x ∈ badSet m ε
      · have hmem : gPoly m ε x - 1 / 2 ∈ {z : ℝ | |z| ≤ L} := hxE.2.le
        rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hxE]
        by_cases hmem : gPoly m ε x - 1 / 2 ∈ {z : ℝ | |z| ≤ L}
        · rw [Set.indicator_of_mem hmem]; norm_num
        · rw [Set.indicator_of_notMem hmem]
    exact h1.trans (indicator_abs_le_triangle_kernel hL_pos (gPoly m ε x - 1 / 2))
  have hcont_t : ∀ ε : Fin (m + 1) → Bool,
      IntervalIntegrable (fun t : ℝ => (1 - |t|) * Real.cos (t * ((gPoly m ε x - 1 / 2) / L)))
        volume (-1) 1 := fun ε =>
    ((continuous_const.sub continuous_abs).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable (-1) 1
  have hsum_le : ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
      2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) *
        ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) := by
    calc ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x
        ≤ ∑ ε : Fin (m + 1) → Bool,
            2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) :=
          Finset.sum_le_sum fun ε _ => hind ε
      _ = 2 * ∑ ε : Fin (m + 1) → Bool,
            ∫ t in (-1 : ℝ)..1, (1 - |t|) * Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ∫ t in (-1 : ℝ)..1,
            ∑ ε : Fin (m + 1) → Bool, (1 - |t|) * Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) := by
          rw [intervalIntegral.integral_finsetSum (fun ε _ => hcont_t ε)]
      _ = 2 * ∫ t in (-1 : ℝ)..1, (1 - |t|) *
            ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) := by
          congr 1; refine intervalIntegral.integral_congr fun t _ => (Finset.mul_sum _ _ _).symm
  set a : ℝ := (m : ℝ) / (32 * L ^ 2)
  have ha_pos : 0 < a := by positivity
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (1 - |t|) *
      ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((gPoly m ε x - 1 / 2) / L))) volume (-1) 1 :=
    ((continuous_const.sub continuous_abs).mul
      (continuous_finsetSum _ fun _ _ =>
        Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable (-1) 1
  have hint_rhs : IntervalIntegrable (fun t : ℝ => (2 : ℝ) ^ (m + 1) * Real.exp (-(a * t ^ 2)))
      volume (-1) 1 :=
    (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))).intervalIntegrable (-1) 1
  have hint_mono :
      ∫ t in (-1 : ℝ)..1, (1 - |t|) *
        ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((gPoly m ε x - 1 / 2) / L)) ≤
      (2 : ℝ) ^ (m + 1) * ∫ t in (-1 : ℝ)..1, Real.exp (-(a * t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs
      (fun t ht => triangle_mul_sum_bool_cos_gPoly_le hm hx1 hx2 hL_ge ht)
  have hgauss := integral_exp_neg_mul_sq_le ha_pos
  have h8_le : 8 / Real.sqrt a ≤ 96 / (x * Real.sqrt (m : ℝ)) :=
    eight_div_sqrt_gaussian_param_le hmpos hx0 hL_pos hL_le
  calc ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x
      ≤ 2 * ((2 : ℝ) ^ (m + 1) * ∫ t in (-1 : ℝ)..1, Real.exp (-(a * t ^ 2))) := by linarith
    _ ≤ 2 * ((2 : ℝ) ^ (m + 1) * (4 / Real.sqrt a)) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m + 1)]
    _ = (2 : ℝ) ^ (m + 1) * (8 / Real.sqrt a) := by ring
    _ ≤ (2 : ℝ) ^ (m + 1) * (96 / (x * Real.sqrt (m : ℝ))) :=
        mul_le_mul_of_nonneg_left h8_le (by positivity)

/-- `badSet m ε` is Lebesgue measurable. -/
lemma measurableSet_badSet (m : ℕ) (ε : Fin (m + 1) → Bool) :
    MeasurableSet (badSet m ε) := by
  have h1 : Measurable (fun x : ℝ => |gPoly m ε x - 1 / 2|) := by
    have hg : Continuous (gPoly m ε) := by
      unfold gPoly
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (hg.sub continuous_const).abs.measurable
  have h2 : Measurable sinEnv := by
    unfold sinEnv
    exact measurable_const.div
      (measurable_const.mul (Real.continuous_sin.measurable.comp (measurable_id.div_const 2)))
  exact measurableSet_Ioc.inter (measurableSet_lt h1 h2)

lemma intervalIntegrable_indicator_one {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (S.indicator (fun _ => (1 : ℝ))) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_const.indicator hS).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.add h2

/-- Edge-trimming upper bound for Lebesgue measure on `(0, π]`: for any measurable `E ⊆ (0, π]`
and `0 ≤ p`, `q ≤ π`,
`(volume E).toReal ≤ p + (π - q) + ∫ x in p..q, E.indicator (fun _ => (1 : ℝ)) x`. -/
lemma volume_toReal_le_edges_add_integral_indicator {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioc 0 π) {p q : ℝ} (hp0 : 0 ≤ p) (hqpi : q ≤ π) :
    (volume E).toReal ≤
      p + (π - q) + ∫ x in p..q, E.indicator (fun _ => (1 : ℝ)) x := by
  have hvol_eq : (volume E).toReal = ∫ x in (0 : ℝ)..π, E.indicator (fun _ => (1 : ℝ)) x := by
    have hIoc : E ∩ Ioc (0 : ℝ) π = E := Set.inter_eq_left.mpr hE_sub
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_indicator hE_meas, Measure.restrict_restrict hE_meas,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hIoc]
  rw [hvol_eq]
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_indicator_one hE_meas 0 p) (intervalIntegrable_indicator_one hE_meas p q)
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_indicator_one hE_meas 0 q) (intervalIntegrable_indicator_one hE_meas q π)
  rw [← h123, ← h12]
  have hleft : ∫ x in (0 : ℝ)..p, E.indicator (fun _ => (1 : ℝ)) x ≤ p := by
    have h := intervalIntegral.integral_mono_on hp0
      (intervalIntegrable_indicator_one hE_meas 0 p) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => by by_cases hx : x ∈ E <;> simp [hx])
    simpa using h
  have hright : ∫ x in q..π, E.indicator (fun _ => (1 : ℝ)) x ≤ π - q := by
    have h := intervalIntegral.integral_mono_on hqpi
      (intervalIntegrable_indicator_one hE_meas q π) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => by by_cases hx : x ∈ E <;> simp [hx])
    simpa using h
  linarith

/-- Fundamental theorem of calculus for `x ↦ x⁻¹` on `[p, q] ⊂ (0, ∞)`. -/
lemma integral_inv_eq_log_sub {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    ∫ x in p..q, x⁻¹ = Real.log q - Real.log p := by
  have hcont_log : ContinuousOn Real.log (Icc p q) :=
    Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le hp0 hx.1).ne'
  have hcont_inv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc p q) :=
    continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hp0 hx.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hcont_log
    (fun x hx => Real.hasDerivAt_log (hp0.trans hx.1).ne')
    (hcont_inv.intervalIntegrable_of_Icc hpq)

/-- Elementary asymptotic comparison: for `m ≥ 16`, `4 * π / m ≤ 4 * log m / √m`. -/
lemma four_pi_div_le_four_log_div_sqrt {m : ℕ} (hm : 16 ≤ m) :
    4 * π / (m : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_ge_one : 1 ≤ Real.log (m : ℝ) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 : Real.log (16 : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm16
    rw [h16, Real.log_pow] at h1
    push_cast at h1
    linarith [half_lt_log_two]
  have hsq_ge : 4 ≤ Real.sqrt (m : ℝ) := by
    have : Real.sqrt 16 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm16
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have h1 : 4 * π / (m : ℝ) ≤ 16 / (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hmpos.le
  have h2 : 16 / (m : ℝ) ≤ 4 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hmpos hsq_pos]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmpos.le
    nlinarith
  have h3 : 4 / Real.sqrt (m : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hsq_pos.le
  exact h1.trans (h2.trans h3)

/-- Integrated 1D Esseen bound on `[2π / m, π - 2π / m]`: for `m ≥ 16`,
`∑ ε, ∫ x in (2π / m)..(π - 2π / m), (badSet m ε).indicator 1 x ≤ 2^(m + 1) * (96 log m / √m)`. -/
lemma sum_integral_indicator_badSet_mid_le {m : ℕ} (hm : 16 ≤ m) :
    ∑ ε : Fin (m + 1) → Bool,
      ∫ x in (2 * π / (m : ℝ))..(π - 2 * π / (m : ℝ)),
        (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
    (2 : ℝ) ^ (m + 1) * (96 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set p : ℝ := 2 * π / (m : ℝ)
  set q : ℝ := π - 2 * π / (m : ℝ)
  have hp0 : 0 < p := by positivity
  have hpq : p ≤ q := by
    simp only [p, q]
    have h1 : 4 * π / (m : ℝ) ≤ π := by
      rw [div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]
    have h2 : 2 * π / (m : ℝ) + 2 * π / (m : ℝ) = 4 * π / (m : ℝ) := by ring
    linarith
  rw [← intervalIntegral.integral_finsetSum (fun ε _ =>
    intervalIntegrable_indicator_one (measurableSet_badSet m ε) p q)]
  have hcont_rhs : ContinuousOn (fun x : ℝ => (2 : ℝ) ^ (m + 1) * (96 / (x * Real.sqrt (m : ℝ))))
      (Icc p q) := by
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_id.mul continuousOn_const) fun x hx => ?_)
    exact (mul_pos (lt_of_lt_of_le hp0 hx.1) (Real.sqrt_pos.mpr hmpos)).ne'
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ => ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x)
      volume p q :=
    intervalIntegrable_finset_sum Finset.univ fun ε _ =>
      intervalIntegrable_indicator_one (measurableSet_badSet m ε) p q
  have hmono := intervalIntegral.integral_mono_on hpq hint_lhs
    (hcont_rhs.intervalIntegrable_of_Icc hpq)
    (fun x hx => pointwise_avg_indicator_E_le hm hx.1 hx.2)
  have hpull : ∫ x in p..q, (2 : ℝ) ^ (m + 1) * (96 / (x * Real.sqrt (m : ℝ))) =
      ((2 : ℝ) ^ (m + 1) * (96 / Real.sqrt (m : ℝ))) * ∫ x in p..q, x⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hlog_int : ∫ x in p..q, x⁻¹ = Real.log q - Real.log p :=
    integral_inv_eq_log_sub hp0 hpq
  have hlog_le : Real.log q - Real.log p ≤ Real.log (m : ℝ) := by
    have hq_pos : 0 < q := lt_of_lt_of_le hp0 hpq
    rw [← Real.log_div hq_pos.ne' hp0.ne']
    refine Real.log_le_log (div_pos hq_pos hp0) ?_
    rw [div_le_iff₀ hp0]
    simp only [p, q]
    have hpm : (m : ℝ) * (2 * π / (m : ℝ)) = 2 * π := by field_simp [hmpos.ne']
    linarith [Real.pi_pos]
  calc ∫ x in p..q, ∑ ε : Fin (m + 1) → Bool, (badSet m ε).indicator (fun _ => (1 : ℝ)) x
      ≤ ((2 : ℝ) ^ (m + 1) * (96 / Real.sqrt (m : ℝ))) * (Real.log q - Real.log p) := by
        rw [← hlog_int, ← hpull]; exact hmono
    _ ≤ ((2 : ℝ) ^ (m + 1) * (96 / Real.sqrt (m : ℝ))) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * (96 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by ring

/-- Existence of a deterministic binary vector `ε : Fin (m + 1) → Bool` whose bad set has
Lebesgue measure at most `100 * log m / √m` (`m ≥ 16`). -/
lemma exists_good_eps {m : ℕ} (hm : 16 ≤ m) :
    ∃ ε : Fin (m + 1) → Bool,
      (volume (badSet m ε)).toReal ≤ 100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := 2 * π / (m : ℝ)
  set q : ℝ := π - 2 * π / (m : ℝ)
  have hp0 : 0 < p := by positivity
  have hqpi : q ≤ π := by simp only [q]; linarith [hp0]
  have hsplit : ∀ ε : Fin (m + 1) → Bool,
      (volume (badSet m ε)).toReal ≤
        4 * π / (m : ℝ) + ∫ x in p..q, (badSet m ε).indicator (fun _ => (1 : ℝ)) x := by
    intro ε
    have h1 := volume_toReal_le_edges_add_integral_indicator
      (measurableSet_badSet m ε) (fun _ hx => hx.1) hp0.le hqpi
    have h2p : p + (π - q) = 4 * π / (m : ℝ) := by simp only [p, q]; ring
    linarith
  have hsum_mid :
      ∑ ε : Fin (m + 1) → Bool, ∫ x in p..q, (badSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
        (2 : ℝ) ^ (m + 1) * (96 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) :=
    sum_integral_indicator_badSet_mid_le hm
  have hcard_omega : (Fintype.card (Fin (m + 1) → Bool) : ℝ) = (2 : ℝ) ^ (m + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have h4pi_le : 4 * π / (m : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) :=
    four_pi_div_le_four_log_div_sqrt hm
  have hsum_total :
      ∑ ε : Fin (m + 1) → Bool, (volume (badSet m ε)).toReal ≤
        ∑ _ε : Fin (m + 1) → Bool, (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by
    have h1 : ∑ ε : Fin (m + 1) → Bool, (volume (badSet m ε)).toReal ≤
        (2 : ℝ) ^ (m + 1) * (4 * π / (m : ℝ)) +
        ∑ ε : Fin (m + 1) → Bool, ∫ x in p..q, (badSet m ε).indicator (fun _ => (1 : ℝ)) x := by
      calc ∑ ε : Fin (m + 1) → Bool, (volume (badSet m ε)).toReal
          ≤ ∑ ε : Fin (m + 1) → Bool,
              (4 * π / (m : ℝ) + ∫ x in p..q, (badSet m ε).indicator (fun _ => (1 : ℝ)) x) :=
            Finset.sum_le_sum fun ε _ => hsplit ε
        _ = (Fintype.card (Fin (m + 1) → Bool) : ℝ) * (4 * π / (m : ℝ)) +
            ∑ ε : Fin (m + 1) → Bool, ∫ x in p..q, (badSet m ε).indicator (fun _ => (1 : ℝ)) x := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ (m + 1) * (4 * π / (m : ℝ)) + _ := by rw [hcard_omega]
    have h2 : ∑ _ε : Fin (m + 1) → Bool, (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) =
        (2 : ℝ) ^ (m + 1) * (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_omega]
    rw [h2]
    have h3 : (2 : ℝ) ^ (m + 1) * (4 * π / (m : ℝ)) ≤
        (2 : ℝ) ^ (m + 1) * (4 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_left h4pi_le (by positivity)
    have h100 : (2 : ℝ) ^ (m + 1) * (4 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) +
        (2 : ℝ) ^ (m + 1) * (96 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) =
        (2 : ℝ) ^ (m + 1) * (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by ring
    linarith
  have hne : (Finset.univ : Finset (Fin (m + 1) → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨ε, _, hε⟩ := Finset.exists_le_of_sum_le hne hsum_total
  exact ⟨ε, hε⟩

/-! ### Section 8: Assembly and Proof of `Green82.green_82_upper_bound` -/

lemma cos_nat_mul_two_pi_sub (a : ℕ) (y : ℝ) :
    Real.cos ((a : ℝ) * (2 * π) - y) = Real.cos y := by
  induction a with
  | zero => simp [Real.cos_neg]
  | succ a ih =>
    have h : ((a + 1 : ℕ) : ℝ) * (2 * π) - y = ((a : ℝ) * (2 * π) - y) + 2 * π := by
      push_cast; ring
    rw [h, Real.cos_add_two_pi, ih]

lemma unit_zeros_le_two_mul_pi_zeros (A_nat : Finset ℕ)
    (hfin : ({x : ℝ | x ∈ Icc 0 π ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0} : Set ℝ).Finite) :
    ({θ : ℝ | θ ∈ Ico 0 1 ∧
        ∑ a ∈ A_nat.map ⟨Int.ofNat, Int.ofNat_injective⟩, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
      2 * ({x : ℝ | x ∈ Icc 0 π ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0} : Set ℝ).ncard := by
  let A_int : Finset ℤ := A_nat.map ⟨Int.ofNat, Int.ofNat_injective⟩
  let Zpi := {x : ℝ | x ∈ Icc 0 π ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0}
  let Zunit := {θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A_int, Real.cos (2 * π * (a : ℝ) * θ) = 0}
  change Zunit.ncard ≤ 2 * Zpi.ncard
  have hsum_eq : ∀ θ : ℝ, ∑ a ∈ A_int, Real.cos (2 * π * (a : ℝ) * θ) =
      ∑ a ∈ A_nat, Real.cos ((a : ℝ) * (2 * π * θ)) := by
    intro θ
    simp only [A_int, Finset.sum_map, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun a _ => by congr 1; ring
  have hsub : Zunit ⊆ (fun x : ℝ => x / (2 * π)) '' Zpi ∪
      (fun x : ℝ => 1 - x / (2 * π)) '' Zpi := by
    intro θ hθ
    have hfz : ∑ a ∈ A_nat, Real.cos ((a : ℝ) * (2 * π * θ)) = 0 := by
      rw [← hsum_eq θ]; exact hθ.2
    rcases le_or_gt θ (1 / 2) with hle | hgt
    · left
      refine ⟨2 * π * θ, ⟨⟨mul_nonneg (by positivity) hθ.1.1, by nlinarith [Real.pi_pos]⟩, hfz⟩, ?_⟩
      field_simp [Real.pi_pos.ne']
    · right
      refine ⟨2 * π * (1 - θ), ⟨⟨by nlinarith [hθ.1.2, Real.pi_pos], by nlinarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
      · have hsym : ∑ a ∈ A_nat, Real.cos ((a : ℝ) * (2 * π * (1 - θ))) =
            ∑ a ∈ A_nat, Real.cos ((a : ℝ) * (2 * π * θ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have harg : (a : ℝ) * (2 * π * (1 - θ)) = (a : ℝ) * (2 * π) - (a : ℝ) * (2 * π * θ) := by
            ring
          rw [harg, cos_nat_mul_two_pi_sub]
        rw [hsym, hfz]
      · field_simp [Real.pi_pos.ne']
        ring
  have hunion_fin : ((fun x : ℝ => x / (2 * π)) '' Zpi ∪
      (fun x : ℝ => 1 - x / (2 * π)) '' Zpi).Finite := (hfin.image _).union (hfin.image _)
  calc Zunit.ncard
      ≤ ((fun x : ℝ => x / (2 * π)) '' Zpi ∪ (fun x : ℝ => 1 - x / (2 * π)) '' Zpi).ncard :=
        Set.ncard_le_ncard hsub hunion_fin
    _ ≤ ((fun x : ℝ => x / (2 * π)) '' Zpi).ncard +
        ((fun x : ℝ => 1 - x / (2 * π)) '' Zpi).ncard := Set.ncard_union_le _ _
    _ ≤ Zpi.ncard + Zpi.ncard := Nat.add_le_add (Set.ncard_image_le hfin) (Set.ncard_image_le hfin)
    _ = 2 * Zpi.ncard := (two_mul _).symm

lemma green_82_upper_bound_small {n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 2 ^ 120) :
    ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
      ⌊(2 : ℝ) ^ 121 * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ)⌋₊ := by
  by_cases hn_eq : n = 1
  · subst hn_eq
    refine ⟨{0}, by simp, ?_⟩
    have hempty : ({θ : ℝ | θ ∈ Ico 0 1 ∧
        ∑ a ∈ ({0} : Finset ℤ), Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ) = ∅ := by
      ext θ
      simp
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by omega
    let A : Finset ℤ := (Finset.range n).map ⟨Int.ofNat, Int.ofNat_injective⟩
    refine ⟨A, by simp [A], ?_⟩
    obtain ⟨hD_fin, hD_card⟩ := dirichlet_zeros_Ico_bound hn1
    let Z2pi := {x : ℝ | x ∈ Ico 0 (2 * π) ∧ ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * x) = 0}
    let Zunit := {θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0}
    have hsub : Zunit ⊆ (fun x : ℝ => x / (2 * π)) '' Z2pi := by
      intro θ hθ
      refine ⟨2 * π * θ, ⟨⟨mul_nonneg (by positivity) hθ.1.1, by nlinarith [hθ.1.2, Real.pi_pos]⟩, ?_⟩, ?_⟩
      · have h1 := hθ.2
        simp only [A, Finset.sum_map, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast,
          Int.cast_natCast] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => by congr 1; ring
      · field_simp [Real.pi_pos.ne']
    have hncard : Zunit.ncard ≤ 2 * (n - 1) := by
      calc Zunit.ncard ≤ ((fun x : ℝ => x / (2 * π)) '' Z2pi).ncard :=
            Set.ncard_le_ncard hsub (hD_fin.image _)
        _ ≤ Z2pi.ncard := Set.ncard_image_le hD_fin
        _ ≤ 2 * (n - 1) := hD_card
    have hlog_ge : 1 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
        half_lt_log_two.le.trans (Real.log_le_log (by norm_num) hn_real)
      nlinarith
    have hrpow_ge : 1 ≤ ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow hlog_ge (by norm_num)
    have hbound : (Zunit.ncard : ℝ) ≤ (2 : ℝ) ^ 121 * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
      have h1 : (Zunit.ncard : ℝ) ≤ (2 : ℝ) ^ 121 := by
        have hnat : Zunit.ncard ≤ 2 ^ 121 := by omega
        exact_mod_cast hnat
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 121]
    exact Nat.le_floor hbound

lemma large_n_params {n : ℕ} (hn : 2 ^ 120 ≤ n) :
    let X : ℝ := (n : ℝ) * Real.log (n : ℝ)
    let m : ℕ := ⌊X ^ (2 / 3 : ℝ)⌋₊
    0 < (n : ℝ) ∧ 0 < X ∧ (2 : ℝ) ^ 80 ≤ X ^ (2 / 3 : ℝ) ∧ 16 ≤ m ∧
      (m : ℝ) ≤ X ^ (2 / 3 : ℝ) ∧ (m : ℝ) + 1 ≤ 2 * X ^ (2 / 3 : ℝ) ∧
      (1 / 2 : ℝ) * X ^ (2 / 3 : ℝ) ≤ (m : ℝ) ∧
      X ≤ 10 * (n : ℝ) ^ (11 / 10 : ℝ) ∧
      (m : ℝ) + 1 ≤ (n : ℝ) / 2 ∧
      Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ 2 ^ 120) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_big : (2 : ℝ) ^ 120 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 120) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hn_big
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [half_lt_log_two]
  set X : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hX_ge : (2 : ℝ) ^ 120 ≤ X := by simp only [X]; nlinarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  have hX23_ge : (2 : ℝ) ^ 80 ≤ X ^ (2 / 3 : ℝ) := by
    have hpow : ((2 : ℝ) ^ 120) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ 80 := by
      rw [← Real.rpow_natCast (2 : ℝ) 120, ← Real.rpow_mul (by norm_num),
        show ((120 : ℕ) : ℝ) * (2 / 3 : ℝ) = (80 : ℕ) by norm_num, Real.rpow_natCast]
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
  set m : ℕ := ⌊X ^ (2 / 3 : ℝ)⌋₊
  have hm_ge : 2 ^ 80 ≤ m := by
    have h1 : ((2 ^ 80 : ℕ) : ℝ) ≤ X ^ (2 / 3 : ℝ) := by exact_mod_cast hX23_ge
    exact Nat.le_floor h1
  have hm_ge16 : 16 ≤ m := le_trans (by norm_num : 16 ≤ 2 ^ 80) hm_ge
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_X23 : (m : ℝ) ≤ X ^ (2 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hm_succ_le : (m : ℝ) + 1 ≤ 2 * X ^ (2 / 3 : ℝ) := by
    have hm1 : (1 : ℝ) ≤ X ^ (2 / 3 : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 80 := by norm_num
      linarith
    linarith
  have hm_ge_half : (1 / 2 : ℝ) * X ^ (2 / 3 : ℝ) ≤ (m : ℝ) := by
    have hlt : X ^ (2 / 3 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hlog_ub : Real.log (n : ℝ) ≤ 10 * (n : ℝ) ^ (1 / 10 : ℝ) :=
    log_le_ten_mul_rpow_tenth hn_pos
  have hX_ub : X ≤ 10 * (n : ℝ) ^ (11 / 10 : ℝ) := by
    simp only [X]
    have hmul : (n : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (11 / 10 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 10) := (Real.rpow_add hn_pos 1 (1 / 10)).symm
        _ = (n : ℝ) ^ (11 / 10 : ℝ) := by norm_num
    calc (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (10 * (n : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ub hn_pos.le
      _ = 10 * ((n : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = 10 * (n : ℝ) ^ (11 / 10 : ℝ) := by rw [hmul]
  have hm_succ_le_half_n : (m : ℝ) + 1 ≤ (n : ℝ) / 2 := by
    have hX23_ub : X ^ (2 / 3 : ℝ) ≤ 10 * (n : ℝ) ^ (11 / 15 : ℝ) := by
      have h1 : X ^ (2 / 3 : ℝ) ≤ (10 * (n : ℝ) ^ (11 / 10 : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hX_pos.le hX_ub (by norm_num)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at h1
      have h10 : (10 : ℝ) ^ (2 / 3 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h10
      have hexp : (11 / 10 : ℝ) * (2 / 3 : ℝ) = 11 / 15 := by norm_num
      rw [hexp] at h1
      nlinarith [Real.rpow_nonneg hn_pos.le (11 / 15 : ℝ)]
    have hn415 : (40 : ℝ) ≤ (n : ℝ) ^ (4 / 15 : ℝ) := by
      have h1 : ((2 : ℝ) ^ 120) ^ (4 / 15 : ℝ) ≤ (n : ℝ) ^ (4 / 15 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn_big (by norm_num)
      have h2 : ((2 : ℝ) ^ 120) ^ (4 / 15 : ℝ) = (2 : ℝ) ^ 32 := by
        rw [← Real.rpow_natCast (2 : ℝ) 120, ← Real.rpow_mul (by norm_num),
          show ((120 : ℕ) : ℝ) * (4 / 15 : ℝ) = (32 : ℕ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      linarith [show (40 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
    have hsplit : (n : ℝ) ^ (11 / 15 : ℝ) * (n : ℝ) ^ (4 / 15 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show (11 / 15 : ℝ) + 4 / 15 = 1 by norm_num, Real.rpow_one]
    have h20 : 20 * (n : ℝ) ^ (11 / 15 : ℝ) ≤ (n : ℝ) / 2 := by
      nlinarith [Real.rpow_nonneg hn_pos.le (11 / 15 : ℝ)]
    linarith
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_m_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hmpos hm_le_n
  exact ⟨hn_pos, hX_pos, hX23_ge, hm_ge16, hm_le_X23, hm_succ_le, hm_ge_half, hX_ub,
    hm_succ_le_half_n, hlog_m_le⟩

lemma large_n_hm_small {n m M : ℕ} (hn : 2 ^ 120 ≤ n)
    (hn_pos : 0 < (n : ℝ)) (hX_pos : 0 < (n : ℝ) * Real.log (n : ℝ))
    (hm_succ_le : (m : ℝ) + 1 ≤ 2 * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ))
    (hX_ub : (n : ℝ) * Real.log (n : ℝ) ≤ 10 * (n : ℝ) ^ (11 / 10 : ℝ))
    (hM_ge_half : (n : ℝ) / 2 ≤ (M : ℝ)) :
    65536 * ((m : ℝ) + 1) ^ 5 ≤ (M : ℝ) ^ 4 := by
  set X : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hn_big : (2 : ℝ) ^ 120 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow5 : ((m : ℝ) + 1) ^ 5 ≤ 32 * X ^ (10 / 3 : ℝ) := by
    have h1 : ((m : ℝ) + 1) ^ 5 ≤ (2 * X ^ (2 / 3 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hm_succ_le 5
    rw [mul_pow, ← Real.rpow_natCast (X ^ (2 / 3 : ℝ)) 5, ← Real.rpow_mul hX_pos.le] at h1
    norm_num at h1
    exact h1
  have hX103 : X ^ (10 / 3 : ℝ) ≤ 10000 * (n : ℝ) ^ (11 / 3 : ℝ) := by
    have h1 : X ^ (10 / 3 : ℝ) ≤ (10 * (n : ℝ) ^ (11 / 10 : ℝ)) ^ (10 / 3 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le hX_ub (by norm_num)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at h1
    have h10 : (10 : ℝ) ^ (10 / 3 : ℝ) ≤ (10 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h10_4 : (10 : ℝ) ^ (4 : ℝ) = 10000 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h10_4] at h10
    have hexp : (11 / 10 : ℝ) * (10 / 3 : ℝ) = 11 / 3 := by norm_num
    rw [hexp] at h1
    nlinarith [Real.rpow_nonneg hn_pos.le (11 / 3 : ℝ)]
  have hn13 : (2 : ℝ) ^ 40 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : ((2 : ℝ) ^ 120) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn_big (by norm_num)
    have h2 : ((2 : ℝ) ^ 120) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ 40 := by
      rw [← Real.rpow_natCast (2 : ℝ) 120, ← Real.rpow_mul (by norm_num),
        show ((120 : ℕ) : ℝ) * (1 / 3 : ℝ) = (40 : ℕ) by norm_num, Real.rpow_natCast]
    rwa [h2] at h1
  have hsplit : (n : ℝ) ^ (11 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ 4 := by
    rw [← Real.rpow_add hn_pos, show (11 / 3 : ℝ) + 1 / 3 = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hM4 : (n : ℝ) ^ 4 / 16 ≤ (M : ℝ) ^ 4 := by
    have h1 : ((n : ℝ) / 2) ^ 4 ≤ (M : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hM_ge_half 4
    linarith [show ((n : ℝ) / 2) ^ 4 = (n : ℝ) ^ 4 / 16 by ring]
  have hconst : (16 : ℝ) * 65536 * 320000 ≤ (2 : ℝ) ^ 40 := by norm_num
  have hcomb : 65536 * ((m : ℝ) + 1) ^ 5 ≤ 65536 * 320000 * (n : ℝ) ^ (11 / 3 : ℝ) := by
    linarith only [hpow5, hX103]
  have hfinal : 65536 * 320000 * (n : ℝ) ^ (11 / 3 : ℝ) ≤ (n : ℝ) ^ 4 / 16 := by
    have h16 : (16 : ℝ) * 65536 * 320000 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := hconst.trans hn13
    have hmul := mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hn_pos.le (11 / 3 : ℝ))
    rw [hsplit] at hmul
    linarith
  linarith only [hcomb, hfinal, hM4]

lemma large_n_vol_bound {n m M : ℕ}
    (hX_pos : 0 < (n : ℝ) * Real.log (n : ℝ)) (hm1 : 1 ≤ m)
    (hm_ge_half : (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ) ≤ (m : ℝ))
    (hlog_m_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ))
    (hM_le_2n : (M : ℝ) ≤ 2 * (n : ℝ))
    {v : ℝ} (hv : v ≤ 100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) :
    (M : ℝ) * v ≤ 400 * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
  set X : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hsqrt_m_ge : (1 / 2 : ℝ) * X ^ (1 / 3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have h1 : Real.sqrt ((1 / 2 : ℝ) * X ^ (2 / 3 : ℝ)) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt hm_ge_half
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X ^ (2 / 3 : ℝ)),
      ← Real.rpow_mul hX_pos.le] at h1
    have hexp : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
    rw [hexp] at h1
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
      have hsq := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num)] at hsq
    nlinarith [Real.rpow_nonneg hX_pos.le (1 / 3 : ℝ)]
  have h1 : (M : ℝ) * v ≤ (M : ℝ) * (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have h2 : (M : ℝ) * (100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) ≤
      (2 * (n : ℝ)) * (100 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ))) := by
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hfrac : 100 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) ≤
        100 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ)) :=
      div_le_div₀ (by linarith) (by linarith)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos _)) hsqrt_m_ge
    exact mul_le_mul hM_le_2n hfrac
      (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
  have h3 : (2 * (n : ℝ)) * (100 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ))) =
      400 * X ^ (2 / 3 : ℝ) := by
    have hX_split : X = X ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hX_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    have hX13_ne : X ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hnum : (2 * (n : ℝ)) * (100 * Real.log (n : ℝ)) = 200 * X := by simp only [X]; ring
    calc (2 * (n : ℝ)) * (100 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ)))
        = ((2 * (n : ℝ)) * (100 * Real.log (n : ℝ))) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ)) := by ring
      _ = (200 * (X ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ))) / ((1 / 2 : ℝ) * X ^ (1 / 3 : ℝ)) := by
          rw [hnum, ← hX_split]
      _ = 400 * X ^ (2 / 3 : ℝ) := by field_simp [hX13_ne]; ring
  exact h1.trans (h2.trans_eq h3)

/-- Support of a binary cosine polynomial `gPoly m ε` as a finite subset of `{0, …, m}`. -/
def gPolySupport (m : ℕ) (ε : Fin (m + 1) → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun k : Fin (m + 1) => ε k = true)).map ⟨Fin.val, Fin.val_injective⟩

/-- The support `gPolySupport m ε` has cardinality at most `m + 1`. -/
lemma gPolySupport_card_le (m : ℕ) (ε : Fin (m + 1) → Bool) :
    (gPolySupport m ε).card ≤ m + 1 := by
  simp only [gPolySupport, Finset.card_map]
  calc (Finset.univ.filter (fun k : Fin (m + 1) => ε k = true)).card
      ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
    _ = m + 1 := by simp

/-- Whenever `m ≤ M`, `gPolySupport m ε ⊆ Finset.range (M + 1)`. -/
lemma gPolySupport_subset_range {m M : ℕ} (ε : Fin (m + 1) → Bool) (hmM : m ≤ M) :
    gPolySupport m ε ⊆ Finset.range (M + 1) := by
  intro a ha
  rw [Finset.mem_range]
  simp only [gPolySupport, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at ha
  obtain ⟨k, _, rfl⟩ := ha
  have hk := k.isLt
  omega

/-- Cardinality of `{0, …, M} \ gPolySupport m ε` when `m ≤ M`. -/
lemma card_range_sdiff_gPolySupport {m M : ℕ} (ε : Fin (m + 1) → Bool) (hmM : m ≤ M) :
    (Finset.range (M + 1) \ gPolySupport m ε).card = M + 1 - (gPolySupport m ε).card := by
  have hsub := gPolySupport_subset_range ε hmM
  have hinter : gPolySupport m ε ∩ Finset.range (M + 1) = gPolySupport m ε := by
    ext a
    simp only [Finset.mem_inter, and_iff_left_iff_imp]
    exact fun ha => hsub ha
  rw [Finset.card_sdiff, hinter, Finset.card_range]

/-- Deleting `gPolySupport m ε` from `{0, …, M}` yields cosine sum `dirichletSum M x - gPoly m ε x`. -/
lemma sum_cos_range_sdiff_gPolySupport {m M : ℕ} (ε : Fin (m + 1) → Bool) (hmM : m ≤ M)
    (x : ℝ) :
    ∑ a ∈ Finset.range (M + 1) \ gPolySupport m ε, Real.cos ((a : ℝ) * x) =
      dirichletSum M x - gPoly m ε x := by
  have hsub := gPolySupport_subset_range ε hmM
  have h1 : ∑ a ∈ Finset.range (M + 1) \ gPolySupport m ε, Real.cos ((a : ℝ) * x) +
      ∑ a ∈ gPolySupport m ε, Real.cos ((a : ℝ) * x) =
      ∑ a ∈ Finset.range (M + 1), Real.cos ((a : ℝ) * x) :=
    Finset.sum_sdiff hsub
  have h2 : ∑ a ∈ gPolySupport m ε, Real.cos ((a : ℝ) * x) = gPoly m ε x := by
    simp only [gPolySupport, gPoly, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  unfold dirichletSum
  linarith only [h1, h2]

/-- Splitting the zero count of `f : ℝ → ℝ` on `[a, c]` at an intermediate point `b`:
the zeros in `[a, c]` are covered by those in `[a, b]` and `[b, c]`. -/
lemma zeros_Icc_split_ncard {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : ({x : ℝ | x ∈ Icc a b ∧ f x = 0} : Set ℝ).Finite)
    (h2 : ({x : ℝ | x ∈ Icc b c ∧ f x = 0} : Set ℝ).Finite) :
    ({x : ℝ | x ∈ Icc a c ∧ f x = 0} : Set ℝ).Finite ∧
    ({x : ℝ | x ∈ Icc a c ∧ f x = 0} : Set ℝ).ncard ≤
      ({x : ℝ | x ∈ Icc a b ∧ f x = 0} : Set ℝ).ncard +
      ({x : ℝ | x ∈ Icc b c ∧ f x = 0} : Set ℝ).ncard := by
  let Z1 := {x : ℝ | x ∈ Icc a b ∧ f x = 0}
  let Z2 := {x : ℝ | x ∈ Icc b c ∧ f x = 0}
  let Z := {x : ℝ | x ∈ Icc a c ∧ f x = 0}
  have hsub : Z ⊆ Z1 ∪ Z2 := by
    intro x hx
    rcases le_total x b with hle | hge
    · left; exact ⟨⟨hx.1.1, hle⟩, hx.2⟩
    · right; exact ⟨⟨hge, hx.1.2⟩, hx.2⟩
  exact ⟨(h1.union h2).subset hsub,
    (Set.ncard_le_ncard hsub (h1.union h2)).trans (Set.ncard_union_le Z1 Z2)⟩

/-- Final zero-count assembly for large `n`: combines the near-zero bound `≤ 2359296`,
the outer bound `≤ 48 * m + 31 + 2560 * M_vol`, and the factor-of-2 symmetry to `[0, 1)`
into `≤ ⌊2^121 * X^(2/3)⌋₊`. -/
lemma large_n_ncard_assembly {X : ℝ} {m z_unit z1 z2 : ℕ} {M_vol : ℝ}
    (hX_pos : 0 < X) (hX23_ge : (2 : ℝ) ^ 80 ≤ X ^ (2 / 3 : ℝ))
    (hm_le : (m : ℝ) ≤ X ^ (2 / 3 : ℝ))
    (hM_vol : M_vol ≤ 400 * X ^ (2 / 3 : ℝ))
    (hunit : z_unit ≤ 2 * (z1 + z2))
    (hz1 : z1 ≤ 2359296)
    (hz2 : (z2 : ℝ) ≤ 48 * (m : ℝ) + 31 + 2560 * M_vol) :
    z_unit ≤ ⌊(2 : ℝ) ^ 121 * X ^ (2 / 3 : ℝ)⌋₊ := by
  have hconst_le : (2359327 : ℝ) ≤ X ^ (2 / 3 : ℝ) :=
    (by norm_num : (2359327 : ℝ) ≤ (2 : ℝ) ^ 80).trans hX23_ge
  have hz1_real : (z1 : ℝ) ≤ 2359296 := by exact_mod_cast hz1
  have hsum_ub : (z1 : ℝ) + (z2 : ℝ) ≤ 1024049 * X ^ (2 / 3 : ℝ) := by
    calc (z1 : ℝ) + (z2 : ℝ)
        ≤ 2359296 + (48 * (m : ℝ) + 31 + 2560 * M_vol) := by linarith only [hz1_real, hz2]
      _ ≤ 2359296 + (48 * X ^ (2 / 3 : ℝ) + 31 + 2560 * (400 * X ^ (2 / 3 : ℝ))) := by
          linarith only [hm_le, hM_vol]
      _ = 2359327 + 1024048 * X ^ (2 / 3 : ℝ) := by ring
      _ ≤ X ^ (2 / 3 : ℝ) + 1024048 * X ^ (2 / 3 : ℝ) := by linarith only [hconst_le]
      _ = 1024049 * X ^ (2 / 3 : ℝ) := by ring
  have hunit_real : (z_unit : ℝ) ≤ (2 : ℝ) ^ 121 * X ^ (2 / 3 : ℝ) := by
    have h1 : (z_unit : ℝ) ≤ 2 * ((z1 : ℝ) + (z2 : ℝ)) := by exact_mod_cast hunit
    have hcoeff : (2048098 : ℝ) ≤ (2 : ℝ) ^ 121 := by norm_num
    calc (z_unit : ℝ) ≤ 2 * ((z1 : ℝ) + (z2 : ℝ)) := h1
      _ ≤ 2 * (1024049 * X ^ (2 / 3 : ℝ)) := by linarith only [hsum_ub]
      _ = 2048098 * X ^ (2 / 3 : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 121 * X ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hX_pos.le (2 / 3 : ℝ))
  exact Nat.le_floor hunit_real

lemma green_82_upper_bound_large {n : ℕ} (hn : 2 ^ 120 ≤ n) :
    ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
      ⌊(2 : ℝ) ^ 121 * ((n : ℝ) * Real.log (n : ℝ)) ^ (2 / 3 : ℝ)⌋₊ := by
  set X : ℝ := (n : ℝ) * Real.log (n : ℝ)
  set m : ℕ := ⌊X ^ (2 / 3 : ℝ)⌋₊
  obtain ⟨hn_pos, hX_pos, hX23_ge, hm_ge16, hm_le_X23, hm_succ_le, hm_ge_half, hX_ub,
    hm_succ_le_half_n, hlog_m_le⟩ := large_n_params hn
  have hn_big21 : 2 ^ 20 + 1 ≤ n := le_trans (by norm_num : 2 ^ 20 + 1 ≤ 2 ^ 120) hn
  have hn_big_real : (2 : ℝ) ^ 20 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ^ 20 ≤ n)
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by linarith only [hm_succ_le_half_n, hn_pos]
  obtain ⟨ε, hε_vol⟩ := exists_good_eps hm_ge16
  let S_ε : Finset ℕ := gPolySupport m ε
  set t_ε : ℕ := S_ε.card
  have ht_le : t_ε ≤ m + 1 := gPolySupport_card_le m ε
  set M : ℕ := n + t_ε - 1
  have hM_ge_half : (n : ℝ) / 2 ≤ (M : ℝ) := by
    have h1 : n - 1 ≤ M := by omega
    have h2 : (n : ℝ) - 1 ≤ (M : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
      exact this
    linarith only [h2, hn_big_real]
  have hM_ge_2_20 : 2 ^ 20 ≤ M := by omega
  have hM_le_2n : (M : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : M ≤ n + m := by omega
    have h2 : (M : ℝ) ≤ (n : ℝ) + (m : ℝ) := by exact_mod_cast h1
    linarith only [h2, hm_le_n]
  have hmM : (m : ℝ) + 1 ≤ (M : ℝ) := hm_succ_le_half_n.trans hM_ge_half
  have hmM_nat : m ≤ M := by exact_mod_cast (by linarith only [hmM] : (m : ℝ) ≤ (M : ℝ))
  let A_nat : Finset ℕ := Finset.range (M + 1) \ S_ε
  have hA_nat_card : A_nat.card = n := by
    change (Finset.range (M + 1) \ gPolySupport m ε).card = n
    rw [card_range_sdiff_gPolySupport ε hmM_nat]
    change M + 1 - t_ε = n
    omega
  have hA_nat_sub : ∀ a ∈ A_nat, a ≤ M := by
    intro a ha
    have h1 := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    omega
  have hf_eq : ∀ x : ℝ, ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = dirichletSum M x - gPoly m ε x :=
    sum_cos_range_sdiff_gPolySupport ε hmM_nat
  have hm_small : 65536 * ((m : ℝ) + 1) ^ 5 ≤ (M : ℝ) ^ 4 :=
    large_n_hm_small hn hn_pos hX_pos hm_succ_le hX_ub hM_ge_half
  set a₀ : ℝ := (786432 : ℝ) / (M : ℝ)
  let Z1 := {x : ℝ | x ∈ Icc 0 a₀ ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0}
  let Z2 := {x : ℝ | x ∈ Icc a₀ π ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0}
  let Zpi := {x : ℝ | x ∈ Icc 0 π ∧ ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0}
  obtain ⟨hZ1_fin, hZ1_card⟩ :=
    cosine_sum_zeros_near_zero_bound (A := A_nat) (M := M) (C₀ := 786432)
      (by omega) hA_nat_sub (by omega) (by omega)
  obtain ⟨hZ2_fin', hZ2_card'⟩ := zeros_Icc_a0_pi_bound ε hM_ge_2_20 hmM hm_small
  have hZ2_eq : Z2 = {x : ℝ | x ∈ Icc a₀ π ∧ dirichletSum M x - gPoly m ε x = 0} := by
    ext x; simp only [Z2, Set.mem_ofPred_eq, hf_eq]
  have hZ2_fin : Z2.Finite := hZ2_eq ▸ hZ2_fin'
  have hZ2_card : (Z2.ncard : ℝ) ≤
      48 * (m : ℝ) + 31 + 2560 * ((M : ℝ) * (volume (badSet m ε)).toReal) := by
    rw [← mul_assoc]
    exact hZ2_eq ▸ hZ2_card'
  obtain ⟨hZpi_fin, hZpi_ncard⟩ := zeros_Icc_split_ncard hZ1_fin hZ2_fin
  have hM_vol_le : (M : ℝ) * (volume (badSet m ε)).toReal ≤ 400 * X ^ (2 / 3 : ℝ) :=
    large_n_vol_bound hX_pos (by omega) hm_ge_half hlog_m_le hM_le_2n hε_vol
  let A_int : Finset ℤ := A_nat.map ⟨Int.ofNat, Int.ofNat_injective⟩
  refine ⟨A_int, by simp [A_int, hA_nat_card], ?_⟩
  have hunit_le :
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A_int, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
        2 * Zpi.ncard := unit_zeros_le_two_mul_pi_zeros A_nat hZpi_fin
  have hunit_sum := hunit_le.trans (Nat.mul_le_mul_left 2 hZpi_ncard)
  have hz1_le : Z1.ncard ≤ 2359296 := hZ1_card
  exact large_n_ncard_assembly hX_pos hX23_ge hm_le_X23 hM_vol_le hunit_sum hz1_le hZ2_card

/-- Upper bound: there exists $A$ with at most $C(n \log n)^{2/3}$ zeros. -/
theorem green_82_upper_bound :
    ∃ C > 0, ∀ n ≥ 1, ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, cos (2 * π * a * θ) = 0} : Set ℝ).ncard ≤
      (⌊C * (n * Real.log n) ^ (2 / 3 : ℝ)⌋₊ : ℕ∞) := by
  refine ⟨(2 : ℝ) ^ 121, by positivity, ?_⟩
  intro n hn
  rcases lt_or_ge n (2 ^ 120) with hlt | hge
  · obtain ⟨A, hcard, hbound⟩ := green_82_upper_bound_small hn hlt
    exact ⟨A, hcard, Nat.cast_le.mpr hbound⟩
  · obtain ⟨A, hcard, hbound⟩ := green_82_upper_bound_large hge
    exact ⟨A, hcard, Nat.cast_le.mpr hbound⟩

end Green82
