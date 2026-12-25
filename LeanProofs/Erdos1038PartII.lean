/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.

Notice on reused statement and lower-bound extremizer:
The theorem statement `Erdos1038.erdos_1038.parts.ii` and the quadratic lower-bound
argument (`x ^ 2 - 1`) are adapted from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1038.lean`,
Copyright 2025 The Formal Conjectures Authors), licensed under the Apache License, Version 2.0:
    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib

/-!
# Erdős Problem 1038, Part (ii)

Kernel-verified proof of `Erdos1038.erdos_1038.parts.ii`:
the supremum of `volume {x : ℝ | |f.eval x| < 1}` over all monic real polynomials `f`
whose roots (counted with multiplicity) all lie in `[-1, 1]` equals `2 * 2 ^ (1 / 2 : ℝ)`.

Proof outline (elementary polynomial specialization of Tao, Dec. 2025):
1. **Lower bound:** `f(x) = x ^ 2 - 1` has roots `-1, 1 ∈ [-1, 1]` and sublevel set
   `(-√2, √2) \ {0}` of Lebesgue measure `2√2`.
2. **Upper bound (contradiction):** Suppose `f` has degree `n ≥ 1`, roots `r_i ∈ [-1, 1]`,
   and `volume E > 2√2` where `E = {x | ∏_i |x - r_i| < 1}`.
   - Pick `M₋ < M₊` in `E` with `volume (E ∩ [M₋, M₊]) > 2√2`. By reflection/translation
     symmetry, normalize to `0 ∈ E`, roots `r_i ∈ [t₀ - 1, t₀ + 1]` with `√2 < t₀ < 2`,
     and `volume (E ∩ [0, ∞)) > 2√2`.
   - Define the cumulative measure `g(y) = volume (E ∩ (t₀ - 1, y])` (1-Lipschitz on `[t₀ - 1, ∞)`)
     and its generalized inverse `φ(s) = sInf {y ≥ t₀ - 1 | g(y) ≥ s - (t₀ - 1)}` on `[t₀ - 1, 2√2]`,
     extended linearly with slope 1 outside `[t₀ - 1, 2√2]` to an expansive map `Φ : ℝ → ℝ`.
   - For every `s ∈ (t₀ - 1, 2√2]`, `∏_i |Φ(s) - r_i| ≤ 1`.
   - For each root `r_i`, `s₀ = sSup {s | Φ(s) ≤ r_i}` satisfies `s₀ ∈ [t₀ - 1, t₀ + 1]` and
     `|s₀ - s| ≤ |r_i - Φ(s)|` for all `s ∈ ℝ`.
   - Integrating / summing `-log |r_i - Φ(s)|` against an explicit dual test measure `ν`
     supported on `{0} ∪ [t₀ - 1, 2√2]` yields `0 < ∑_i U_{Φ_* ν}(r_i) ≤ ∑_i U_ν(s₀(r_i)) < 0`,
     contradiction.
3. **Zero-grid verification of the three dual test measures:**
   - Case 1 (`√2 < t₀ ≤ 7 / 4`): `ν = δ₀ + C δ_{2√2}`, proved via exact third-derivative
     concavity around `t₀ = √2` and a single rational endpoint evaluation.
   - Case 2 (`9 / 5 ≤ t₀ < 2`): `ν = δ₀ + (723/1000) · 1_{[2269/1000, 2√2]} dx`, proved via
     convexity on `[4/5, a]`, concavity tangent at `989/400` on `[a, 2√2]`, and monotonicity
     on `[2√2, ∞)`.
   - Case 3 (`7 / 4 < t₀ < 9 / 5`): `ν = δ₀ + (1/5)·1_{[33/20, 2√2]} dx + (11/50)·1_{[48/25, 2√2]} dx
     + (31/200) δ_{2√2}`, proved via convexity/concavity/monotonicity on 6 subintervals.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set

namespace Erdos1038

/-! ### Section 1: Elementary Calculus Helpers -/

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

private lemma le_of_hasDerivAt_nonpos {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hc : ContinuousOn F (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hneg : ∀ x ∈ Ioo p q, F' x ≤ 0) : F q ≤ F p := by
  have h := le_of_hasDerivAt_nonneg hpq hc.neg (fun x hx => (hd x hx).neg)
    (fun x hx => neg_nonneg.mpr (hneg x hx))
  simpa only [Pi.neg_apply, neg_le_neg_iff] using h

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

private lemma le_tangent_of_hasDerivAt_second_nonpos {F F' F'' : ℝ → ℝ} {p q m : ℝ}
    (hm : m ∈ Ioo p q)
    (hc : ContinuousOn F (Icc p q))
    (hd1 : ∀ x ∈ Ioo p q, HasDerivAt F (F' x) x)
    (hd2 : ∀ x ∈ Ioo p q, HasDerivAt F' (F'' x) x)
    (hneg : ∀ x ∈ Ioo p q, F'' x ≤ 0)
    {x : ℝ} (hx : x ∈ Icc p q) : F x ≤ F m + F' m * (x - m) := by
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope F F' hxm
      (hc.mono (Icc_subset_Icc hx.1 hm.2.le))
      (fun y hy => hd1 y ⟨hx.1.trans_lt hy.1, hy.2.trans hm.2⟩)
    have hcm_sub : Icc c m ⊆ Ioo p q :=
      fun y hy => ⟨(hx.1.trans_lt hc_mem.1).trans_le hy.1, hy.2.trans_lt hm.2⟩
    have hF'm_le : F' m ≤ F' c := le_of_hasDerivAt_nonpos hc_mem.2.le
      (fun y hy => (hd2 y (hcm_sub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd2 y (hcm_sub ⟨hy.1.le, hy.2.le⟩))
      (fun y hy => hneg y (hcm_sub ⟨hy.1.le, hy.2.le⟩))
    have hmul : F' m * (m - x) ≤ F m - F x := by
      have h1 : F' m ≤ (F m - F x) / (m - x) := hslope ▸ hF'm_le
      exact (le_div_iff₀ (by linarith)).mp h1
    linarith
  · linarith
  · obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope F F' hmx
      (hc.mono (Icc_subset_Icc hm.1.le hx.2))
      (fun y hy => hd1 y ⟨hm.1.trans hy.1, hy.2.trans_le hx.2⟩)
    have hmc_sub : Icc m c ⊆ Ioo p q :=
      fun y hy => ⟨hm.1.trans_le hy.1, hy.2.trans_lt (hc_mem.2.trans_le hx.2)⟩
    have hF'c_le : F' c ≤ F' m := le_of_hasDerivAt_nonpos hc_mem.1.le
      (fun y hy => (hd2 y (hmc_sub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd2 y (hmc_sub ⟨hy.1.le, hy.2.le⟩))
      (fun y hy => hneg y (hmc_sub ⟨hy.1.le, hy.2.le⟩))
    have hmul : F x - F m ≤ F' m * (x - m) := by
      have h1 : (F x - F m) / (x - m) ≤ F' m := hslope ▸ hF'c_le
      exact (div_le_iff₀ (by linarith)).mp h1
    linarith

private lemma hasDerivAt_log_const_sub (c : ℝ) {x : ℝ} (h : c - x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log (c - y)) (-1 / (c - x)) x :=
  ((hasDerivAt_id' x).const_sub c).log h

private lemma hasDerivAt_neg_log_const_sub (c : ℝ) {x : ℝ} (h : c - x ≠ 0) :
    HasDerivAt (fun y : ℝ => -Real.log (c - y)) (1 / (c - x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log (c - y)) (-1 / (c - x)) x :=
    hasDerivAt_log_const_sub c h
  rw [show (1 : ℝ) / (c - x) = -(-1 / (c - x)) by ring]
  exact h1.neg

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-c / x ^ 2) x := by
  have hc : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  rw [show -c / x ^ 2 = (0 * x - c * 1) / x ^ 2 by ring]
  exact hc.div hid hx

private lemma hasDerivAt_const_div_const_sub (c d : ℝ) {x : ℝ} (hx : d - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (d - y)) (c / (d - x) ^ 2) x := by
  have hc : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c
  have hd : HasDerivAt (fun y : ℝ => d - y) (-1) x := (hasDerivAt_id' x).const_sub d
  rw [show c / (d - x) ^ 2 = (0 * (d - x) - c * (-1)) / (d - x) ^ 2 by ring]
  exact hc.div hd hx

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    nlinarith only [h1, h2]

private lemma mul_sub_le_sq_div_four (p q y : ℝ) :
    (q - y) * (y - p) ≤ (q - p) ^ 2 / 4 := by
  have h0 : 0 ≤ ((q - y) - (y - p)) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
  have hid : (q - p) ^ 2 / 4 - (q - y) * (y - p) = ((q - y) - (y - p)) ^ 2 / 4 := by ring
  exact sub_nonneg.mp (hid.symm ▸ h0)

private lemma four_mul_div_le_mul_div_mul {c p q y : ℝ}
    (hc : 0 ≤ c) (hpq : 0 < q - p) (hpy : 0 < y - p) (hyq : 0 < q - y) :
    4 * c / (q - p) ≤ c * (q - p) / ((q - y) * (y - p)) := by
  rw [div_le_div_iff₀ hpq (mul_pos hyq hpy)]
  exact (mul_le_mul_of_nonneg_left (mul_sub_le_sq_div_four p q y) (by linarith)).trans_eq (by ring)

/-! ### Section 2: Certified Rational Bounds for `√2`, `Real.log`, and `antideriv` -/

private lemma sqrt_two_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private lemma sqrt_two_hi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private lemma two_sqrt_two_lo : (141421 / 50000 : ℝ) < 2 * Real.sqrt 2 := by
  linarith [sqrt_two_lo]

private lemma two_sqrt_two_hi : 2 * Real.sqrt 2 < (70711 / 25000 : ℝ) := by
  linarith [sqrt_two_hi]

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

private lemma log_two_lo : (6930 / 10000 : ℝ) ≤ Real.log 2 := by
  have h := logLo3_le_log (show (1 : ℝ) ≤ 2 by norm_num)
  simp only [logLo3, logLo3Poly] at h
  linarith

private lemma log_two_hi : Real.log 2 ≤ (6932 / 10000 : ℝ) := by
  have h := log_le_logHi3 (show (1 : ℝ) ≤ 2 by norm_num)
  simp only [logHi3, logHi3Poly] at h
  linarith

private lemma log_ge_div_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x / (2 : ℝ) ^ k)
    (hb : b ≤ logLo3 (x / (2 : ℝ) ^ k) + (k : ℝ) * (6930 / 10000)) :
    b ≤ Real.log x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < x := by
    have h1 : 1 * (2 : ℝ) ^ k ≤ x := (le_div_iff₀ h2k).mp hz
    linarith
  have hlog : Real.log x = Real.log (x / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := logLo3_le_log hz
  have h2 : (k : ℝ) * (6930 / 10000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  linarith

private lemma log_le_div_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x / (2 : ℝ) ^ k)
    (hb : logHi3 (x / (2 : ℝ) ^ k) + (k : ℝ) * (6932 / 10000) ≤ b) :
    Real.log x ≤ b := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < x := by
    have h1 : 1 * (2 : ℝ) ^ k ≤ x := (le_div_iff₀ h2k).mp hz
    linarith
  have hlog : Real.log x = Real.log (x / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := log_le_logHi3 hz
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6932 / 10000) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  linarith

private lemma log_ge_mul_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x * (2 : ℝ) ^ k)
    (hb : b ≤ logLo3 (x * (2 : ℝ) ^ k) - (k : ℝ) * (6932 / 10000)) :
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
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6932 / 10000) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  linarith

private lemma log_le_mul_two_pow {x b : ℝ} (k : ℕ) (hz : 1 ≤ x * (2 : ℝ) ^ k)
    (hb : logHi3 (x * (2 : ℝ) ^ k) - (k : ℝ) * (6930 / 10000) ≤ b) :
    Real.log x ≤ b := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < x := by
    by_contra hle
    push Not at hle
    have : x * (2 : ℝ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h2k.le
    linarith
  have hlog : Real.log x = Real.log (x * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx.ne' h2k.ne', Real.log_pow]
    ring
  have h1 := log_le_logHi3 hz
  have h2 : (k : ℝ) * (6930 / 10000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  linarith

/-- Antiderivative `f(u) = u - u log |u| = u - u log u` of `-log |u|`. -/
private noncomputable def antideriv (u : ℝ) : ℝ := u - u * Real.log u

private lemma continuous_antideriv : Continuous antideriv :=
  continuous_id.sub Real.continuous_mul_log

private lemma hasDerivAt_antideriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt antideriv (-Real.log u) u := by
  unfold antideriv
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id' u
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u :=
    Real.hasDerivAt_mul_log hu
  rw [show -Real.log u = 1 - (Real.log u + 1) by ring]
  exact h1.sub h2

private lemma hasDerivAt_antideriv_sub (c : ℝ) {t : ℝ} (ht : t ≠ c) :
    HasDerivAt (fun x => antideriv (c - x)) (Real.log (c - t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => c - x) (-1) t := (hasDerivAt_id' t).const_sub c
  have h2 : HasDerivAt antideriv (-Real.log (c - t)) (c - t) :=
    hasDerivAt_antideriv (sub_ne_zero.mpr ht.symm)
  rw [show Real.log (c - t) = (-Real.log (c - t)) * (-1) by ring]
  exact h2.comp t h1

private lemma antideriv_mono_Icc {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    antideriv u ≤ antideriv v :=
  le_of_hasDerivAt_nonneg huv continuous_antideriv.continuousOn
    (fun _ hx => hasDerivAt_antideriv (lt_of_le_of_lt hu hx.1).ne')
    (fun _ hx => neg_nonneg.mpr (Real.log_nonpos (le_of_lt (lt_of_le_of_lt hu hx.1))
      (le_of_lt (lt_of_lt_of_le hx.2 hv))))

private lemma antideriv_anti_Ici {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    antideriv v ≤ antideriv u :=
  le_of_hasDerivAt_nonpos huv continuous_antideriv.continuousOn
    (fun x hx => hasDerivAt_antideriv (by linarith [hx.1]))
    (fun x hx => neg_nonpos.mpr (Real.log_nonneg (by linarith [hx.1])))

private lemma intervalIntegrable_neg_log_abs_sub (a d s₀ : ℝ) :
    IntervalIntegrable (fun s => -Real.log |s₀ - s|) volume a d := by
  have h1 : IntervalIntegrable (fun s => Real.log (s - s₀)) volume a d := by
    simpa [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := a - s₀) (b := d - s₀)).comp_sub_right s₀
  have heq : (fun s => -Real.log |s₀ - s|) = (fun s => -Real.log (s - s₀)) := by
    ext s
    rw [Real.log_abs, ← Real.log_neg_eq_log (s₀ - s)]
    ring_nf
  rw [heq]
  exact h1.neg

private lemma integral_neg_log_of_same_sign {p q : ℝ} (hpq : p ≤ q)
    (h0 : 0 ≤ p ∨ q ≤ 0) :
    ∫ x in p..q, (-Real.log x) = antideriv q - antideriv p :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    continuous_antideriv.continuousOn
    (fun _ hx => hasDerivAt_antideriv (by
      rcases h0 with hp | hq
      · exact (lt_of_le_of_lt hp hx.1).ne'
      · exact (lt_of_lt_of_le hx.2 hq).ne))
    (intervalIntegral.intervalIntegrable_log' (a := p) (b := q)).neg

private lemma integral_neg_log_of_le {p q : ℝ} (hpq : p ≤ q) :
    ∫ x in p..q, (-Real.log x) = antideriv q - antideriv p := by
  rcases le_or_gt 0 p with hp | hp
  · exact integral_neg_log_of_same_sign hpq (Or.inl hp)
  · rcases le_or_gt q 0 with hq | hq
    · exact integral_neg_log_of_same_sign hpq (Or.inr hq)
    · have h1 : IntervalIntegrable (fun x => -Real.log x) volume p 0 :=
        (intervalIntegral.intervalIntegrable_log' (a := p) (b := 0)).neg
      have h2 : IntervalIntegrable (fun x => -Real.log x) volume 0 q :=
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := q)).neg
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        integral_neg_log_of_same_sign hp.le (Or.inr le_rfl),
        integral_neg_log_of_same_sign hq.le (Or.inl le_rfl)]
      ring

private lemma integral_neg_log (p q : ℝ) :
    ∫ x in p..q, (-Real.log x) = antideriv q - antideriv p := by
  rcases le_total p q with hpq | hqp
  · exact integral_neg_log_of_le hpq
  · rw [intervalIntegral.integral_symm, integral_neg_log_of_le hqp]
    ring

private lemma integral_neg_log_abs_sub (a d s₀ : ℝ) :
    ∫ s in a..d, (-Real.log |s₀ - s|) = antideriv (d - s₀) - antideriv (a - s₀) := by
  have heq : (fun s => -Real.log |s₀ - s|) = (fun s => -Real.log (s - s₀)) := by
    ext s
    rw [Real.log_abs, ← Real.log_neg_eq_log (s₀ - s)]
    ring_nf
  rw [heq, intervalIntegral.integral_comp_sub_right (fun x => -Real.log x) s₀]
  exact integral_neg_log (a - s₀) (d - s₀)

/-! ### Section 3: The Three Explicit 1D Potential Inequalities -/

/-- Elementary logarithmic upper bound: `-log (1 - x) ≤ x / (1 - x)` for all `x < 1`. -/
private lemma neg_log_one_sub_le_div {x : ℝ} (hx : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
  linarith only [h, hsub]

/-- Derivative of `s ↦ 1 - s ^ 2` is `-2 * t`. -/
private lemma hasDerivAt_one_sub_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t ^ (2 - 1) by simp]
    exact hasDerivAt_pow 2 t
  rw [show (-2 : ℝ) * t = -(2 * t) by ring]
  exact hsq.const_sub 1

/-- Derivative of `s ↦ log (1 - s ^ 2)` is `-2 * t / (1 - t ^ 2)` whenever `1 - t ^ 2 ≠ 0`. -/
private lemma hasDerivAt_log_one_sub_sq {t : ℝ} (h : (1 - t ^ 2 : ℝ) ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t :=
  (hasDerivAt_one_sub_sq t).log h

/-- Triple-MVT positivity criterion: if `g(0) = 0`, `g(U) > 0`, `g'(t) = p(t) / d(t)` with
`d > 0` on `(0, U)`, `p(0) = 0`, and `p'' < 0` on `(0, U)`, then `g(u) > 0` for all `u ∈ (0, U]`. -/
private lemma pos_on_Ioc_of_ratio_deriv_concave
    {U : ℝ} {g p p' p'' d : ℝ → ℝ}
    (hg0 : g 0 = 0) (hp0 : p 0 = 0) (hgU : 0 < g U)
    (hd_pos : ∀ t ∈ Ioo (0 : ℝ) U, 0 < d t)
    (hg_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt g (p t / d t) t)
    (hp_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt p (p' t) t)
    (hp'_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt p' (p'' t) t)
    (hp''_neg : ∀ t ∈ Ioo (0 : ℝ) U, p'' t < 0)
    {u : ℝ} (hu_pos : 0 < u) (hu_hi : u ≤ U) :
    0 < g u := by
  rcases eq_or_lt_of_le hu_hi with rfl | hu_lt
  · exact hgU
  · by_contra hle
    push Not at hle
    obtain ⟨u₁, hu₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g (fun t => p t / d t) hu_pos
      (fun t ht => (hg_deriv t ⟨ht.1, ht.2.trans hu_hi⟩).continuousAt.continuousWithinAt)
      (fun t ht => hg_deriv t ⟨ht.1.le, (ht.2.trans hu_lt).le⟩)
    obtain ⟨u₂, hu₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g (fun t => p t / d t) hu_lt
      (fun t ht => (hg_deriv t ⟨hu_pos.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hg_deriv t ⟨(hu_pos.trans ht.1).le, ht.2.le⟩)
    have hden1 : 0 < d u₁ := hd_pos u₁ ⟨hu₁.1, hu₁.2.trans hu_lt⟩
    have hden2 : 0 < d u₂ := hd_pos u₂ ⟨hu_pos.trans hu₂.1, hu₂.2⟩
    have hpu₁ : p u₁ ≤ 0 := by
      have h1 : p u₁ / d u₁ ≤ 0 := by
        rw [hsl₁, hg0]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by linarith only [hu_pos])
      exact (div_nonpos_iff.mp h1).elim (fun h => by linarith only [h.2, hden1]) (fun h => h.1)
    have hpu₂ : 0 < p u₂ := by
      have h1 : 0 < p u₂ / d u₂ := by
        rw [hsl₂]; exact div_pos (by linarith only [hgU, hle]) (sub_pos.mpr hu_lt)
      exact (div_pos_iff.mp h1).elim (fun h => h.1) (fun h => by linarith only [h.2, hden2])
    have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
    obtain ⟨w₁, hw₁, hwsl₁⟩ := exists_hasDerivAt_eq_slope p p' hu₁.1
      (fun t ht => (hp_deriv t ⟨ht.1, ht.2.trans (hu₁.2.trans hu_lt).le⟩).continuousAt.continuousWithinAt)
      (fun t ht => hp_deriv t ⟨ht.1.le, (ht.2.trans (hu₁.2.trans hu_lt)).le⟩)
    obtain ⟨w₂, hw₂, hwsl₂⟩ := exists_hasDerivAt_eq_slope p p' hu₁₂
      (fun t ht => (hp_deriv t ⟨hu₁.1.le.trans ht.1, ht.2.trans hu₂.2.le⟩).continuousAt.continuousWithinAt)
      (fun t ht => hp_deriv t ⟨(hu₁.1.trans ht.1).le, (ht.2.trans hu₂.2).le⟩)
    have hp'w₁ : p' w₁ ≤ 0 := by
      rw [hwsl₁, hp0]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hpu₁]) (by linarith only [hu₁.1])
    have hp'w₂ : 0 < p' w₂ := by
      rw [hwsl₂]; exact div_pos (by linarith only [hpu₁, hpu₂]) (sub_pos.mpr hu₁₂)
    have hw₁₂ : w₁ < w₂ := hw₁.2.trans hw₂.1
    obtain ⟨w₃, hw₃, hwsl₃⟩ := exists_hasDerivAt_eq_slope p' p'' hw₁₂
      (fun t ht => (hp'_deriv t ⟨hw₁.1.le.trans ht.1, ht.2.trans (hw₂.2.trans hu₂.2).le⟩).continuousAt.continuousWithinAt)
      (fun t ht => hp'_deriv t ⟨(hw₁.1.trans ht.1).le, (ht.2.trans (hw₂.2.trans hu₂.2)).le⟩)
    have hp''_pos : 0 < p'' w₃ := by
      rw [hwsl₃]; exact div_pos (by linarith only [hp'w₁, hp'w₂]) (sub_pos.mpr hw₁₂)
    exact absurd (hp''_neg w₃ ⟨hw₁.1.trans hw₃.1, hw₃.2.trans (hw₂.2.trans hu₂.2)⟩) (not_lt.mpr hp''_pos.le)

/-- Case 1 (`√2 < t₀ ≤ 7 / 4`): single-point dual potential with `ν = δ₀ + C δ_{2√2}`. -/
private lemma case1_endpoint_ineq {t₀ : ℝ} (ht₀_lo : Real.sqrt 2 < t₀) (ht₀_hi : t₀ ≤ 7 / 4) :
    (-Real.log (t₀ - 1)) * (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) <
      Real.log (t₀ + 1) * Real.log (2 * Real.sqrt 2 - t₀ + 1) := by
  let r : ℝ := Real.sqrt 2 - 1
  let R : ℝ := Real.sqrt 2 + 1
  let L : ℝ := Real.log R
  let x : ℝ := t₀ - Real.sqrt 2
  let u : ℝ := x / r
  let v : ℝ := x / R
  have hr_pos : 0 < r := by linarith [sqrt_two_lo]
  have hR_pos : 0 < R := by linarith [sqrt_two_lo]
  have hrR : r * R = 1 := by
    dsimp only [r, R]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog_r : Real.log r = -L := by
    have h := Real.log_mul hr_pos.ne' hR_pos.ne'
    rw [hrR, Real.log_one] at h
    linarith
  have hL_hi : L ≤ 1763 / 2000 := by
    have hR_le : R ≤ 120711 / 50000 := by dsimp only [R]; linarith [sqrt_two_hi]
    exact (Real.log_le_log hR_pos hR_le).trans
      (log_le_div_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num))
  have hx_pos : 0 < x := sub_pos.mpr ht₀_lo
  have hu_pos : 0 < u := div_pos hx_pos hr_pos
  have hu_hi : u ≤ 811 / 1000 := by
    dsimp only [u, x, r]
    rw [div_le_iff₀ hr_pos]
    linarith [sqrt_two_lo]
  have hv_eq : v = (3 - 2 * Real.sqrt 2) * u := by
    dsimp only [v, u]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr_div : r / R = 3 - 2 * Real.sqrt 2 := by
      rw [div_eq_iff hR_pos.ne']
      dsimp only [r, R]
      nlinarith
    calc x / R = (r / R) * (x / r) := by field_simp [hr_pos.ne', hR_pos.ne']
      _ = (3 - 2 * Real.sqrt 2) * (x / r) := by rw [hr_div]
  have hv_pos : 0 < v := div_pos hx_pos hR_pos
  have hv_hi : v < 1 / 7 := by
    rw [hv_eq]
    have h1 : 3 - 2 * Real.sqrt 2 < 8579 / 50000 := by linarith [two_sqrt_two_lo]
    have h2 : 0 < 3 - 2 * Real.sqrt 2 := by linarith [two_sqrt_two_hi]
    nlinarith
  -- Step 1: Express RHS - LHS in terms of u and v
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pv : 0 < 1 + v := by linarith
  have h1mv : 0 < 1 - v := by linarith
  have ht1 : t₀ - 1 = r * (1 + u) := by
    dsimp only [u, x]; field_simp [hr_pos.ne']; dsimp only [r]; ring
  have ht2 : 2 * Real.sqrt 2 - t₀ - 1 = r * (1 - u) := by
    dsimp only [u, x]; field_simp [hr_pos.ne']; dsimp only [r]; ring
  have ht3 : t₀ + 1 = R * (1 + v) := by
    dsimp only [v, x]; field_simp [hR_pos.ne']; dsimp only [R]; ring
  have ht4 : 2 * Real.sqrt 2 - t₀ + 1 = R * (1 - v) := by
    dsimp only [v, x]; field_simp [hR_pos.ne']; dsimp only [R]; ring
  have hl1 : -Real.log (t₀ - 1) = L - Real.log (1 + u) := by
    rw [ht1, Real.log_mul hr_pos.ne' h1pu.ne', hlog_r]; ring
  have hl2 : -Real.log (2 * Real.sqrt 2 - t₀ - 1) = L - Real.log (1 - u) := by
    rw [ht2, Real.log_mul hr_pos.ne' h1mu.ne', hlog_r]; ring
  have hl3 : Real.log (t₀ + 1) = L + Real.log (1 + v) := by
    rw [ht3, Real.log_mul hR_pos.ne' h1pv.ne']
  have hl4 : Real.log (2 * Real.sqrt 2 - t₀ + 1) = L + Real.log (1 - v) := by
    rw [ht4, Real.log_mul hR_pos.ne' h1mv.ne']
  have hlu2 : Real.log (1 + u) + Real.log (1 - u) = Real.log (1 - u ^ 2) := by
    rw [← Real.log_mul h1pu.ne' h1mu.ne']; congr 1; ring
  have hlv2 : Real.log (1 + v) + Real.log (1 - v) = Real.log (1 - v ^ 2) := by
    rw [← Real.log_mul h1pv.ne' h1mv.ne']; congr 1; ring
  have hdiff : Real.log (t₀ + 1) * Real.log (2 * Real.sqrt 2 - t₀ + 1) -
      (-Real.log (t₀ - 1)) * (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) =
      (-Real.log (1 + u) * Real.log (1 - u) + L * Real.log (1 - u ^ 2)) +
      (L * Real.log (1 - v ^ 2) + Real.log (1 + v) * Real.log (1 - v)) := by
    rw [hl1, hl2, hl3, hl4, ← hlu2, ← hlv2]
    ring
  -- Step 2: Bound the v-penalty by (61 / 1000) * u ^ 2
  have hv_pen : -(L * Real.log (1 - v ^ 2) + Real.log (1 + v) * Real.log (1 - v)) ≤
      (61 / 1000 : ℝ) * u ^ 2 := by
    have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith only [hv_pos, hv_hi]
    have hlog_v2 : -Real.log (1 - v ^ 2) ≤ v ^ 2 / (1 - v ^ 2) :=
      neg_log_one_sub_le_div (by nlinarith only [hv_pos, hv_hi])
    have hlog_pv_le : Real.log (1 + v) ≤ v := by
      linarith only [Real.log_le_sub_one_of_pos h1pv]
    have hlog_mv_le : -Real.log (1 - v) ≤ v / (1 - v) :=
      neg_log_one_sub_le_div (by linarith only [hv_hi])
    have hlog_mv_nonneg : 0 ≤ -Real.log (1 - v) :=
      neg_nonneg.mpr (Real.log_nonpos h1mv.le (by linarith only [hv_pos]))
    have hprod_v : -(Real.log (1 + v) * Real.log (1 - v)) ≤ v ^ 2 / (1 - v) := by
      calc -(Real.log (1 + v) * Real.log (1 - v))
          = Real.log (1 + v) * (-Real.log (1 - v)) := by ring
        _ ≤ v * (v / (1 - v)) := mul_le_mul hlog_pv_le hlog_mv_le hlog_mv_nonneg hv_pos.le
        _ = v ^ 2 / (1 - v) := by ring
    have hden1 : (48 / 49 : ℝ) ≤ 1 - v ^ 2 := by nlinarith only [hv_pos, hv_hi]
    have hden2 : (6 / 7 : ℝ) ≤ 1 - v := by linarith only [hv_hi]
    have hv2_div1 : v ^ 2 / (1 - v ^ 2) ≤ (49 / 48 : ℝ) * v ^ 2 := by
      rw [div_le_iff₀ h1mv2]; nlinarith only [hden1, sq_nonneg v]
    have hv2_div2 : v ^ 2 / (1 - v) ≤ (7 / 6 : ℝ) * v ^ 2 := by
      rw [div_le_iff₀ h1mv]; nlinarith only [hden2, sq_nonneg v]
    have hcoeff : 3 - 2 * Real.sqrt 2 ≤ 8579 / 50000 := by linarith only [two_sqrt_two_lo]
    have hcoeff_pos : 0 ≤ 3 - 2 * Real.sqrt 2 := by linarith only [two_sqrt_two_hi]
    have hv2_u2 : v ^ 2 ≤ (8579 / 50000 : ℝ) ^ 2 * u ^ 2 := by
      rw [hv_eq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcoeff_pos hcoeff 2) (sq_nonneg u)
    have hL_term : L * (-Real.log (1 - v ^ 2)) ≤ (1763 / 2000 : ℝ) * ((49 / 48) * v ^ 2) := by
      have h0 : 0 ≤ -Real.log (1 - v ^ 2) :=
        neg_nonneg.mpr (Real.log_nonpos h1mv2.le (by nlinarith only [sq_nonneg v]))
      exact mul_le_mul hL_hi (hlog_v2.trans hv2_div1) h0 (by norm_num)
    have hnum_v : ((1763 * 49) / (2000 * 48) + 7 / 6 : ℝ) * (8579 / 50000 : ℝ) ^ 2 ≤ 61 / 1000 := by
      norm_num
    calc -(L * Real.log (1 - v ^ 2) + Real.log (1 + v) * Real.log (1 - v))
        = L * (-Real.log (1 - v ^ 2)) + (-(Real.log (1 + v) * Real.log (1 - v))) := by ring
      _ ≤ (1763 / 2000 : ℝ) * ((49 / 48) * v ^ 2) + (7 / 6) * v ^ 2 := add_le_add hL_term (hprod_v.trans hv2_div2)
      _ = ((1763 * 49) / (2000 * 48) + 7 / 6 : ℝ) * v ^ 2 := by ring
      _ ≤ ((1763 * 49) / (2000 * 48) + 7 / 6 : ℝ) * ((8579 / 50000 : ℝ) ^ 2 * u ^ 2) :=
        mul_le_mul_of_nonneg_left hv2_u2 (by norm_num)
      _ ≤ (61 / 1000 : ℝ) * u ^ 2 := by nlinarith only [hnum_v, sq_nonneg u]
  -- Step 3: Prove g(u) := -log(1+u)*log(1-u) + L*log(1-u^2) - (61/1000)*u^2 > 0 on (0, 811/1000]
  let c1 : ℝ := 61 / 1000
  let U : ℝ := 811 / 1000
  let g : ℝ → ℝ := fun t => -Real.log (1 + t) * Real.log (1 - t) + L * Real.log (1 - t ^ 2) - c1 * t ^ 2
  let p : ℝ → ℝ := fun t => -(1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) -
    2 * L * t - 2 * c1 * t * (1 - t ^ 2)
  let p' : ℝ → ℝ := fun t => Real.log (1 - t ^ 2) + 2 * (1 - L - c1) + 6 * c1 * t ^ 2
  let p'' : ℝ → ℝ := fun t => -2 * t / (1 - t ^ 2) + 12 * c1 * t
  have hg0 : g 0 = 0 := by simp [g]
  have hp0 : p 0 = 0 := by simp [p]
  have hgU : 0 < g U := by
    have hl1p : (2969 / 5000 : ℝ) ≤ Real.log (1 + U) :=
      log_ge_div_two_pow 0 (by dsimp only [U]; norm_num)
        (by dsimp only [U]; simp only [logLo3, logLo3Poly]; norm_num)
    have hl1m : Real.log (1 - U) ≤ -3331 / 2000 :=
      log_le_mul_two_pow 3 (by dsimp only [U]; norm_num)
        (by dsimp only [U]; simp only [logHi3, logHi3Poly]; norm_num)
    have hl1m2 : (-10723 / 10000 : ℝ) ≤ Real.log (1 - U ^ 2) :=
      log_ge_mul_two_pow 2 (by dsimp only [U]; norm_num)
        (by dsimp only [U]; simp only [logLo3, logLo3Poly]; norm_num)
    have hprod : (2969 / 5000 : ℝ) * (3331 / 2000) ≤ -Real.log (1 + U) * Real.log (1 - U) := by
      have h := mul_le_mul hl1p (show (3331 / 2000 : ℝ) ≤ -Real.log (1 - U) by linarith only [hl1m])
        (by norm_num) ((by norm_num : (0 : ℝ) ≤ 2969 / 5000).trans hl1p)
      linarith only [h]
    have hLterm : (1763 / 2000 : ℝ) * (-10723 / 10000) ≤ L * Real.log (1 - U ^ 2) := by
      have hneg : Real.log (1 - U ^ 2) ≤ 0 :=
        Real.log_nonpos (by dsimp only [U]; norm_num) (by dsimp only [U]; norm_num)
      calc (1763 / 2000 : ℝ) * (-10723 / 10000)
          ≤ (1763 / 2000 : ℝ) * Real.log (1 - U ^ 2) :=
            mul_le_mul_of_nonneg_left hl1m2 (by norm_num)
        _ ≤ L * Real.log (1 - U ^ 2) := mul_le_mul_of_nonpos_right hL_hi hneg
    dsimp only [g, c1, U] at hprod hLterm ⊢
    linarith only [hprod, hLterm]
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt g (p t / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith only [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by dsimp only [U] at ht; linarith only [ht.2]
    have h1m2 : (1 - t ^ 2 : ℝ) ≠ 0 := by dsimp only [U] at ht; nlinarith only [ht.1, ht.2]
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t ^ (2 - 1) by simp]
      exact hasDerivAt_pow 2 t
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add 1).log h1p
    have hd1_neg : HasDerivAt (fun s => -Real.log (1 + s)) (-(1 / (1 + t))) t := hd1.neg
    have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t :=
      hasDerivAt_log_const_sub 1 h1m
    have hd3 : HasDerivAt (fun s => Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t :=
      hasDerivAt_log_one_sub_sq h1m2
    have hd4 : HasDerivAt (fun s => c1 * s ^ 2) (2 * c1 * t) t := by
      rw [show 2 * c1 * t = c1 * (2 * t) by ring]
      exact hsq.const_mul c1
    dsimp only [g, p]
    rw [show (-(1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) -
        2 * L * t - 2 * c1 * t * (1 - t ^ 2)) / (1 - t ^ 2) =
        ((-(1 / (1 + t)) * Real.log (1 - t) + (-Real.log (1 + t)) * (-1 / (1 - t))) +
        L * (-2 * t / (1 - t ^ 2))) - 2 * c1 * t by
      field_simp [h1p, h1m, h1m2]; ring]
    exact ((hd1_neg.mul hd2).add (hd3.const_mul L)).sub hd4
  have hp_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt p (p' t) t := by
    intro t ht
    have h1p : (1 + t : ℝ) > 0 := by linarith only [ht.1]
    have h1m : (1 - t : ℝ) > 0 := by dsimp only [U] at ht; linarith only [ht.2]
    have hd1 : HasDerivAt (fun s => -(1 - s) * Real.log (1 - s)) (Real.log (1 - t) + 1) t := by
      have ha : HasDerivAt (fun s : ℝ => -(1 - s)) 1 t := by
        have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
        have hneg : HasDerivAt (fun s : ℝ => -(1 - s)) (-(-1)) t := h.neg
        rwa [neg_neg] at hneg
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t :=
        hasDerivAt_log_const_sub 1 h1m.ne'
      rw [show Real.log (1 - t) + 1 = 1 * Real.log (1 - t) + -(1 - t) * (-1 / (1 - t)) by
        field_simp [h1m.ne']]
      exact ha.mul hb
    have hd2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
        ((hasDerivAt_id' t).const_add 1).log h1p.ne'
      rw [show Real.log (1 + t) + 1 = 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) by
        field_simp [h1p.ne']]
      exact ha.mul hb
    have hd3 : HasDerivAt (fun s => 2 * L * s) (2 * L) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * L)
    have hd4 : HasDerivAt (fun s => 2 * c1 * s * (1 - s ^ 2)) (2 * c1 - 6 * c1 * t ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * c1 * s) (2 * c1) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * c1)
      rw [show 2 * c1 - 6 * c1 * t ^ 2 = 2 * c1 * (1 - t ^ 2) + 2 * c1 * t * (-2 * t) by ring]
      exact ha.mul (hasDerivAt_one_sub_sq t)
    have hlog_prod : Real.log (1 - t) + Real.log (1 + t) = Real.log (1 - t ^ 2) := by
      rw [← Real.log_mul h1m.ne' h1p.ne']; congr 1; ring
    dsimp only [p, p']
    rw [show Real.log (1 - t ^ 2) + 2 * (1 - L - c1) + 6 * c1 * t ^ 2 =
        ((Real.log (1 - t) + 1) + (Real.log (1 + t) + 1) - 2 * L) - (2 * c1 - 6 * c1 * t ^ 2) by
      linarith only [hlog_prod]]
    exact ((hd1.add hd2).sub hd3).sub hd4
  have hp'_deriv : ∀ t ∈ Icc (0 : ℝ) U, HasDerivAt p' (p'' t) t := by
    intro t ht
    have h1m2 : (1 - t ^ 2 : ℝ) ≠ 0 := by dsimp only [U] at ht; nlinarith only [ht.1, ht.2]
    have hd1 : HasDerivAt (fun s => Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t :=
      hasDerivAt_log_one_sub_sq h1m2
    have hd2 : HasDerivAt (fun s => 6 * c1 * s ^ 2) (12 * c1 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t ^ (2 - 1) by simp]
        exact hasDerivAt_pow 2 t
      rw [show 12 * c1 * t = 6 * c1 * (2 * t) by ring]
      exact hsq.const_mul (6 * c1)
    dsimp only [p', p'']
    exact (hd1.add_const (2 * (1 - L - c1))).add hd2
  have hgu_pos : 0 < g u :=
    pos_on_Ioc_of_ratio_deriv_concave hg0 hp0 hgU
      (fun t ht => by dsimp only [U] at ht; nlinarith only [ht.1, ht.2])
      hg_deriv hp_deriv hp'_deriv
      (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := by dsimp only [U] at ht; nlinarith only [ht.1, ht.2]
        dsimp only [p'', c1]
        have h1 : 12 * (61 / 1000 : ℝ) * t * (1 - t ^ 2) < 2 * t := by
          nlinarith only [ht.1, mul_nonneg ht.1.le (sq_nonneg t)]
        have h2 : 12 * (61 / 1000 : ℝ) * t < 2 * t / (1 - t ^ 2) := (lt_div_iff₀ hden).mpr h1
        rw [show -2 * t / (1 - t ^ 2) = -(2 * t / (1 - t ^ 2)) by ring]
        linarith only [h2])
      hu_pos hu_hi
  dsimp only [g, c1] at hgu_pos
  linarith only [hdiff, hv_pen, hgu_pos]

private lemma case1_potential {t₀ : ℝ} (ht₀_lo : Real.sqrt 2 < t₀) (ht₀_hi : t₀ ≤ 7 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      -Real.log t + C * (-Real.log (2 * Real.sqrt 2 - t)) < 0 := by
  have h1 : 0 < t₀ - 1 := by linarith [sqrt_two_lo]
  have h2 : t₀ - 1 < 1 := by linarith
  have h3 : 1 < t₀ + 1 := by linarith [sqrt_two_lo]
  have h4 : 0 < 2 * Real.sqrt 2 - t₀ - 1 := by linarith [two_sqrt_two_lo]
  have h5 : 2 * Real.sqrt 2 - t₀ - 1 < 1 := by linarith [two_sqrt_two_hi]
  have h6 : 1 < 2 * Real.sqrt 2 - t₀ + 1 := by linarith [two_sqrt_two_lo]
  have ha : 0 < -Real.log (t₀ - 1) := neg_pos.mpr (Real.log_neg h1 h2)
  have hb : 0 < Real.log (2 * Real.sqrt 2 - t₀ + 1) := Real.log_pos h6
  have hc : 0 < Real.log (t₀ + 1) := Real.log_pos h3
  have hd : 0 < -Real.log (2 * Real.sqrt 2 - t₀ - 1) := neg_pos.mpr (Real.log_neg h4 h5)
  have hineq := case1_endpoint_ineq ht₀_lo ht₀_hi
  have hlo_lt_hi : (-Real.log (t₀ - 1)) / Real.log (2 * Real.sqrt 2 - t₀ + 1) <
      Real.log (t₀ + 1) / (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) := by
    rw [div_lt_div_iff₀ hb hd]
    linarith
  let C : ℝ := ((-Real.log (t₀ - 1)) / Real.log (2 * Real.sqrt 2 - t₀ + 1) +
    Real.log (t₀ + 1) / (-Real.log (2 * Real.sqrt 2 - t₀ - 1))) / 2
  have hC_pos : 0 < C := by
    have h1' : 0 < (-Real.log (t₀ - 1)) / Real.log (2 * Real.sqrt 2 - t₀ + 1) := div_pos ha hb
    have h2' : 0 < Real.log (t₀ + 1) / (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) := div_pos hc hd
    dsimp only [C]; linarith
  have hC_gt : (-Real.log (t₀ - 1)) / Real.log (2 * Real.sqrt 2 - t₀ + 1) < C := by
    dsimp only [C]; linarith
  have hC_lt : C < Real.log (t₀ + 1) / (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) := by
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  let F : ℝ → ℝ := fun x => -Real.log x + C * (-Real.log (2 * Real.sqrt 2 - x))
  let F' : ℝ → ℝ := fun x => -1 / x + C / (2 * Real.sqrt 2 - x)
  let F'' : ℝ → ℝ := fun x => 1 / x ^ 2 + C / (2 * Real.sqrt 2 - x) ^ 2
  have hF_left : F (t₀ - 1) < 0 := by
    dsimp only [F]
    have hmul : -Real.log (t₀ - 1) < C * Real.log (2 * Real.sqrt 2 - t₀ + 1) :=
      (div_lt_iff₀ hb).mp hC_gt
    have heq : 2 * Real.sqrt 2 - (t₀ - 1) = 2 * Real.sqrt 2 - t₀ + 1 := by ring
    rw [heq]; linarith
  have hF_right : F (t₀ + 1) < 0 := by
    dsimp only [F]
    have hmul : C * (-Real.log (2 * Real.sqrt 2 - t₀ - 1)) < Real.log (t₀ + 1) :=
      (lt_div_iff₀ hd).mp hC_lt
    have heq : 2 * Real.sqrt 2 - (t₀ + 1) = 2 * Real.sqrt 2 - t₀ - 1 := by ring
    rw [heq]; linarith
  have hhd1 : ∀ x ∈ Icc (t₀ - 1) (t₀ + 1), HasDerivAt F (F' x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le h1 hx.1
    have hsub_pos : 0 < 2 * Real.sqrt 2 - x := by linarith [hx.2, h4]
    have hd_a : HasDerivAt (fun y => -Real.log y) (-1 / x) x := by
      rw [show (-1 : ℝ) / x = -x⁻¹ by ring]
      exact (Real.hasDerivAt_log hx_pos.ne').neg
    have hd_b : HasDerivAt (fun y => -Real.log (2 * Real.sqrt 2 - y)) (1 / (2 * Real.sqrt 2 - x)) x :=
      hasDerivAt_neg_log_const_sub (2 * Real.sqrt 2) hsub_pos.ne'
    dsimp only [F, F']
    rw [show -1 / x + C / (2 * Real.sqrt 2 - x) = -1 / x + C * (1 / (2 * Real.sqrt 2 - x)) by ring]
    exact hd_a.add (hd_b.const_mul C)
  have hhd2 : ∀ x ∈ Ioo (t₀ - 1) (t₀ + 1), HasDerivAt F' (F'' x) x := by
    intro x hx
    have hx_pos : 0 < x := h1.trans hx.1
    have hsub_pos : 0 < 2 * Real.sqrt 2 - x := by linarith [hx.2, h4]
    have hd_a : HasDerivAt (fun y => -1 / y) (1 / x ^ 2) x := by
      rw [show (1 : ℝ) / x ^ 2 = -(-1) / x ^ 2 by ring]
      exact hasDerivAt_const_div (-1) hx_pos.ne'
    have hd_b : HasDerivAt (fun y => C / (2 * Real.sqrt 2 - y)) (C / (2 * Real.sqrt 2 - x) ^ 2) x :=
      hasDerivAt_const_div_const_sub C (2 * Real.sqrt 2) hsub_pos.ne'
    exact hd_a.add hd_b
  have hle := le_max_of_hasDerivAt_second_nonneg
    (fun x hx => (hhd1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => hhd1 x ⟨hx.1.le, hx.2.le⟩)
    hhd2
    (fun x hx => by
      dsimp only [F'']
      positivity)
    ht
  exact lt_of_le_of_lt hle (max_lt hF_left hF_right)

/-- Case 2 (`9 / 5 ≤ t₀`, so `t ≥ 4 / 5`): `ν = δ₀ + (723/1000) · 1_{[2269/1000, 2√2]} dx`. -/
private lemma case2_potential {t : ℝ} (ht : 4 / 5 ≤ t) :
    -Real.log t + (723 / 1000 : ℝ) *
      (antideriv (2 * Real.sqrt 2 - t) - antideriv (2269 / 1000 - t)) < 0 := by
  let A : ℝ := 723 / 1000
  let a : ℝ := 2269 / 1000
  let s2 : ℝ := 2 * Real.sqrt 2
  let G : ℝ → ℝ := fun x => -Real.log x + A * (antideriv (s2 - x) - antideriv (a - x))
  let G' : ℝ → ℝ := fun x => -1 / x + A * (Real.log (s2 - x) - Real.log (a - x))
  let G'' : ℝ → ℝ := fun x => 1 / x ^ 2 + A * (a - s2) / ((x - s2) * (a - x))
  have hs2_lo : (141421 / 50000 : ℝ) < s2 := two_sqrt_two_lo
  have hs2_hi : s2 < 70711 / 25000 := two_sqrt_two_hi
  have hG_cont : ContinuousOn G (Ici (4 / 5 : ℝ)) := by
    intro x hx
    have hx_ne : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : ContinuousAt (fun y => -Real.log y) x := (Real.continuousAt_log hx_ne).neg
    have h2 : ContinuousAt (fun y => antideriv (s2 - y)) x :=
      continuous_antideriv.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    have h3 : ContinuousAt (fun y => antideriv (a - y)) x :=
      continuous_antideriv.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    exact (h1.add (continuousAt_const.mul (h2.sub h3))).continuousWithinAt
  have hG_deriv : ∀ x : ℝ, 0 < x → x ≠ a → x ≠ s2 → HasDerivAt G (G' x) x := by
    intro x hx hxa hxs
    have h1 : HasDerivAt (fun y => -Real.log y) (-1 / x) x := by
      convert (Real.hasDerivAt_log hx.ne').neg using 1; ring
    have h2 := hasDerivAt_antideriv_sub s2 hxs
    have h3 := hasDerivAt_antideriv_sub a hxa
    exact h1.add ((h2.sub h3).const_mul A)
  have hG'_deriv : ∀ x : ℝ, 0 < x → x ≠ a → x ≠ s2 → HasDerivAt G' (G'' x) x := by
    intro x hx hxa hxs
    have h1 : HasDerivAt (fun y => -1 / y) (1 / x ^ 2) x := by
      rw [show (1 : ℝ) / x ^ 2 = -(-1) / x ^ 2 by ring]
      exact hasDerivAt_const_div (-1) hx.ne'
    have h2 : HasDerivAt (fun y => Real.log (s2 - y)) (-1 / (s2 - x)) x :=
      hasDerivAt_log_const_sub s2 (sub_ne_zero.mpr hxs.symm)
    have h3 : HasDerivAt (fun y => Real.log (a - y)) (-1 / (a - x)) x :=
      hasDerivAt_log_const_sub a (sub_ne_zero.mpr hxa.symm)
    dsimp only [G', G'']
    rw [show 1 / x ^ 2 + A * (a - s2) / ((x - s2) * (a - x)) =
        1 / x ^ 2 + A * (-1 / (s2 - x) - -1 / (a - x)) by
      have hsx : s2 - x ≠ 0 := sub_ne_zero.mpr hxs.symm
      have hxs' : x - s2 ≠ 0 := sub_ne_zero.mpr hxs
      have hax : a - x ≠ 0 := sub_ne_zero.mpr hxa.symm
      field_simp [hx.ne', hsx, hxs', hax]; ring]
    exact h1.add ((h2.sub h3).const_mul A)
  -- Point evaluation 1: G(4/5) < 0
  have hG_08 : G (4 / 5) < 0 := by
    have hl1 : (-2233 / 10000 : ℝ) ≤ Real.log (4 / 5) :=
      log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hf_s2 : antideriv (s2 - 4 / 5) ≤ antideriv (101421 / 50000) :=
      antideriv_anti_Ici (by norm_num) (by linarith)
    have hl2 : (7071 / 10000 : ℝ) ≤ Real.log (101421 / 50000) :=
      log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hl3 : Real.log (1469 / 1000) ≤ 1923 / 5000 :=
      log_le_div_two_pow 0 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
    have hf_s2_ub : antideriv (s2 - 4 / 5) ≤ (101421 / 50000) * (1 - 7071 / 10000) := by
      calc antideriv (s2 - 4 / 5) ≤ antideriv (101421 / 50000) := hf_s2
        _ = (101421 / 50000) - (101421 / 50000) * Real.log (101421 / 50000) := rfl
        _ ≤ (101421 / 50000) * (1 - 7071 / 10000) := by nlinarith
    have hf_a_lb : (1469 / 1000) * (1 - 1923 / 5000) ≤ antideriv (a - 4 / 5) := by
      have ha_sub : a - 4 / 5 = 1469 / 1000 := by dsimp only [a]; norm_num
      rw [ha_sub]; unfold antideriv; nlinarith
    dsimp only [G, A]
    nlinarith
  -- Point evaluation 2: G(a) < 0
  have hG_a : G a < 0 := by
    have hl1 : (8191 / 10000 : ℝ) ≤ Real.log a :=
      log_ge_div_two_pow 1 (by dsimp only [a]; norm_num)
        (by dsimp only [a]; simp only [logLo3, logLo3Poly]; norm_num)
    have hf_s2 : antideriv (s2 - a) ≤ antideriv (6993 / 12500) :=
      antideriv_mono_Icc (by dsimp only [a]; linarith) (by dsimp only [a]; linarith) (by norm_num)
    have hl2 : (-5809 / 10000 : ℝ) ≤ Real.log (6993 / 12500) :=
      log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hf_s2_ub : antideriv (s2 - a) ≤ (6993 / 12500) * (1 - (-5809 / 10000)) := by
      calc antideriv (s2 - a) ≤ antideriv (6993 / 12500) := hf_s2
        _ = (6993 / 12500) - (6993 / 12500) * Real.log (6993 / 12500) := rfl
        _ ≤ (6993 / 12500) * (1 - (-5809 / 10000)) := by nlinarith
    have hf0 : antideriv (a - a) = 0 := by simp [antideriv]
    dsimp only [G, A]
    rw [hf0]
    nlinarith
  -- Tangent bound on [a, s2] at m = 989 / 400
  have hG_mid_interval : ∀ x ∈ Icc a s2, G x < 0 := by
    let m : ℝ := 989 / 400
    have hm : m ∈ Ioo a s2 := ⟨by dsimp only [m, a]; norm_num, by dsimp only [m]; linarith⟩
    have htan : ∀ x ∈ Icc a s2, G x ≤ G m + G' m * (x - m) := fun x hx =>
      le_tangent_of_hasDerivAt_second_nonpos hm
        (hG_cont.mono (fun y hy => Set.mem_Ici.mpr (by dsimp only [a] at hy; linarith only [hy.1])))
        (fun y hy => hG_deriv y (by dsimp only [a] at hy; linarith only [hy.1]) hy.1.ne' hy.2.ne)
        (fun y hy => hG'_deriv y (by dsimp only [a] at hy; linarith only [hy.1]) hy.1.ne' hy.2.ne)
        (fun y hy => by
          dsimp only [G'']
          have hsub_pos : 0 < s2 - a := by dsimp only [a]; linarith only [hs2_lo]
          have h1 : 4 * A / (s2 - a) ≤ A * (s2 - a) / ((s2 - y) * (y - a)) :=
            four_mul_div_le_mul_div_mul (by dsimp only [A]; norm_num) hsub_pos
              (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
          have h2 : 1 / y ^ 2 ≤ 1 / a ^ 2 := by
            have ha_pos : 0 < a := by dsimp only [a]; norm_num
            exact one_div_le_one_div_of_le (sq_pos_of_pos ha_pos)
              (pow_le_pow_left₀ ha_pos.le hy.1.le 2)
          have h3 : 1 / a ^ 2 ≤ 4 * A / (s2 - a) := by
            rw [div_le_div_iff₀ (by dsimp only [a]; norm_num) hsub_pos]
            dsimp only [A, a]; linarith only [hs2_hi]
          have heq : A * (a - s2) / ((y - s2) * (a - y)) = -(A * (s2 - a) / ((s2 - y) * (y - a))) := by
            rw [show (y - s2) * (a - y) = (s2 - y) * (y - a) by ring,
              show A * (a - s2) = -(A * (s2 - a)) by ring, neg_div]
          rw [heq]; linarith only [h1, h2, h3])
        hx
    -- Bound G(m) and G'(m)
    have hlm : (22627 / 25000 : ℝ) ≤ Real.log m :=
      log_ge_div_two_pow 1 (by dsimp only [m]; norm_num)
        (by dsimp only [m]; simp only [logLo3, logLo3Poly]; norm_num)
    have hls2hi_lo : (-103311 / 100000 : ℝ) ≤ Real.log (17797 / 50000) :=
      log_ge_mul_two_pow 2 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hls2hi_hi : Real.log (17797 / 50000) ≤ -103269 / 100000 :=
      log_le_mul_two_pow 2 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
    have hls2lo_lo : (-25829 / 25000 : ℝ) ≤ Real.log (4449 / 12500) :=
      log_ge_mul_two_pow 2 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hlma_lo : (-159227 / 100000 : ℝ) ≤ Real.log (407 / 2000) :=
      log_ge_mul_two_pow 3 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
    have hlma_hi : Real.log (407 / 2000) ≤ -39791 / 25000 :=
      log_le_mul_two_pow 3 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
    have hGm_ub : G m ≤ -46 / 100000 := by
      have hf1 : antideriv (s2 - m) ≤ antideriv (17797 / 50000) :=
        antideriv_mono_Icc (by dsimp only [m]; linarith) (by dsimp only [m]; linarith) (by norm_num)
      have hf1' : antideriv (s2 - m) ≤ (17797 / 50000) * (1 - (-103311 / 100000)) := by
        calc antideriv (s2 - m) ≤ antideriv (17797 / 50000) := hf1
          _ = (17797 / 50000) - (17797 / 50000) * Real.log (17797 / 50000) := rfl
          _ ≤ (17797 / 50000) * (1 - (-103311 / 100000)) := by nlinarith
      have hma : a - m = -(407 / 2000 : ℝ) := by dsimp only [a, m]; norm_num
      have hf2' : -(407 / 2000 : ℝ) + (407 / 2000) * (-159227 / 100000) ≤ antideriv (a - m) := by
        rw [hma]; unfold antideriv; rw [Real.log_neg_eq_log]; nlinarith
      dsimp only [G, A]
      nlinarith
    have hG'm_lo : (-67 / 100000 : ℝ) ≤ G' m := by
      have h1 : Real.log (4449 / 12500) ≤ Real.log (s2 - m) :=
        Real.log_le_log (by norm_num) (by dsimp only [m]; linarith)
      have h2 : Real.log (a - m) = Real.log (407 / 2000) := by
        rw [show a - m = -(407 / 2000 : ℝ) by dsimp only [a, m]; norm_num, Real.log_neg_eq_log]
      dsimp only [G']
      rw [h2]
      dsimp only [A, m] at h1 ⊢
      linarith
    have hG'm_hi : G' m ≤ 13 / 100000 := by
      have h1 : Real.log (s2 - m) ≤ Real.log (17797 / 50000) :=
        Real.log_le_log (by dsimp only [m]; linarith) (by dsimp only [m]; linarith)
      have h2 : Real.log (a - m) = Real.log (407 / 2000) := by
        rw [show a - m = -(407 / 2000 : ℝ) by dsimp only [a, m]; norm_num, Real.log_neg_eq_log]
      dsimp only [G']
      rw [h2]
      dsimp only [A, m] at h1 ⊢
      linarith
    intro x hx
    have htx := htan x hx
    rcases le_or_gt x m with hxm | hmx
    · have hmul : G' m * (x - m) ≤ (-67 / 100000 : ℝ) * (x - m) :=
        mul_le_mul_of_nonpos_right hG'm_lo (sub_nonpos.mpr hxm)
      have hlin : (-67 / 100000 : ℝ) * (x - m) ≤ (-67 / 100000 : ℝ) * (a - m) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_right hx.1 m) (by norm_num)
      calc G x ≤ G m + G' m * (x - m) := htx
        _ ≤ -46 / 100000 + (-67 / 100000 : ℝ) * (a - m) := add_le_add hGm_ub (hmul.trans hlin)
        _ < 0 := by dsimp only [a, m]; norm_num
    · have hmul : G' m * (x - m) ≤ (13 / 100000 : ℝ) * (x - m) :=
        mul_le_mul_of_nonneg_right hG'm_hi (sub_nonneg.mpr hmx.le)
      have hlin : (13 / 100000 : ℝ) * (x - m) ≤ (13 / 100000 : ℝ) * (70711 / 25000 - m) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.2.trans hs2_hi.le) m) (by norm_num)
      calc G x ≤ G m + G' m * (x - m) := htx
        _ ≤ -46 / 100000 + (13 / 100000 : ℝ) * (70711 / 25000 - m) :=
          add_le_add hGm_ub (hmul.trans hlin)
        _ < 0 := by dsimp only [m]; norm_num
  -- Combine all 3 regimes: [4/5, a], [a, s2], [s2, ∞)
  change G t < 0
  rcases le_or_gt t a with hta | hat
  · have hle := le_max_of_hasDerivAt_second_nonneg
      (hG_cont.mono (fun y hy => hy.1))
      (fun y hy => hG_deriv y (by linarith [hy.1]) hy.2.ne (by dsimp only [a] at hy; linarith [hy.2]))
      (fun y hy => hG'_deriv y (by linarith [hy.1]) hy.2.ne (by dsimp only [a] at hy; linarith [hy.2]))
      (fun y hy => by
        dsimp only [G'']
        have hnum : a - s2 < 0 := by dsimp only [a]; linarith
        have hden : (y - s2) * (a - y) < 0 :=
          mul_neg_of_neg_of_pos (by dsimp only [a] at hy; linarith [hy.2]) (sub_pos.mpr hy.2)
        have hterm : 0 ≤ A * (a - s2) / ((y - s2) * (a - y)) :=
          div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [A]; norm_num) hnum.le) hden.le
        positivity)
      ⟨ht, hta⟩
    exact lt_of_le_of_lt hle (max_lt hG_08 hG_a)
  · rcases le_or_gt t s2 with hts | hst
    · exact hG_mid_interval t ⟨hat.le, hts⟩
    · have hG_s2 : G s2 < 0 := hG_mid_interval s2 ⟨by dsimp only [a]; linarith, le_rfl⟩
      have hle : G t ≤ G s2 := le_of_hasDerivAt_nonpos hst.le
        (hG_cont.mono (fun y hy => Set.mem_Ici.mpr (by linarith only [hy.1, hs2_lo])))
        (fun y hy => hG_deriv y (by linarith [hy.1]) (by dsimp only [a]; linarith [hy.1]) hy.1.ne')
        (fun y hy => by
          dsimp only [G']
          have h1 : Real.log (s2 - y) = Real.log (y - s2) := by
            rw [← Real.log_neg_eq_log]; congr 1; ring
          have h2 : Real.log (a - y) = Real.log (y - a) := by
            rw [← Real.log_neg_eq_log]; congr 1; ring
          rw [h1, h2]
          have hlog_le : Real.log (y - s2) ≤ Real.log (y - a) :=
            Real.log_le_log (sub_pos.mpr hy.1) (by dsimp only [a]; linarith)
          have hA_nonneg : 0 ≤ A := by dsimp only [A]; norm_num
          have hneg1 : -1 / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hy.1])
          nlinarith)
      exact lt_of_le_of_lt hle hG_s2

/-- Case 3 (`7 / 4 < t₀ < 9 / 5`, so `t ∈ [3 / 4, 14 / 5]`):
`ν = δ₀ + (1/5)·1_{[33/20, 2√2]} dx + (11/50)·1_{[48/25, 2√2]} dx + (31/200) δ_{2√2}`. -/
private noncomputable def case3G (x : ℝ) : ℝ :=
  -Real.log x
    + (1 / 5 : ℝ) * (antideriv (2 * Real.sqrt 2 - x) - antideriv (33 / 20 - x))
    + (11 / 50 : ℝ) * (antideriv (2 * Real.sqrt 2 - x) - antideriv (48 / 25 - x))
    + (31 / 200 : ℝ) * (-Real.log (2 * Real.sqrt 2 - x))

private noncomputable def case3G' (x : ℝ) : ℝ :=
  -1 / x + (31 / 200 : ℝ) / (2 * Real.sqrt 2 - x)
    + (1 / 5 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (33 / 20 - x))
    + (11 / 50 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (48 / 25 - x))

private noncomputable def case3G'' (x : ℝ) : ℝ :=
  1 / x ^ 2 + (31 / 200 : ℝ) / (2 * Real.sqrt 2 - x) ^ 2
    + (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) / ((x - 2 * Real.sqrt 2) * (33 / 20 - x))
    + (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) / ((x - 2 * Real.sqrt 2) * (48 / 25 - x))

private lemma case3G_continuousOn : ContinuousOn case3G (Icc (3 / 4 : ℝ) (14 / 5)) := by
  intro x hx
  have hx_ne : x ≠ 0 := by linarith [hx.1]
  have hxs_ne : 2 * Real.sqrt 2 - x ≠ 0 := by linarith [hx.2, two_sqrt_two_lo]
  have h1 : ContinuousAt (fun y => -Real.log y) x := (Real.continuousAt_log hx_ne).neg
  have h2 : ContinuousAt (fun y => antideriv (2 * Real.sqrt 2 - y)) x :=
    continuous_antideriv.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
  have h3 : ContinuousAt (fun y => antideriv (33 / 20 - y)) x :=
    continuous_antideriv.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
  have h4 : ContinuousAt (fun y => antideriv (48 / 25 - y)) x :=
    continuous_antideriv.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
  have h5 : ContinuousAt (fun y => -Real.log (2 * Real.sqrt 2 - y)) x :=
    ((Real.continuousAt_log hxs_ne).comp (continuous_const.sub continuous_id).continuousAt).neg
  exact (((h1.add (continuousAt_const.mul (h2.sub h3))).add
    (continuousAt_const.mul (h2.sub h4))).add (continuousAt_const.mul h5)).continuousWithinAt

private lemma case3G_hasDerivAt {x : ℝ} (hx : 0 < x) (hxs : x < 2 * Real.sqrt 2)
    (hxa : x ≠ 33 / 20) (hxb : x ≠ 48 / 25) : HasDerivAt case3G (case3G' x) x := by
  have h1 : HasDerivAt (fun y => -Real.log y) (-1 / x) x := by
    rw [show (-1 : ℝ) / x = -x⁻¹ by ring]
    exact (Real.hasDerivAt_log hx.ne').neg
  have h2 := hasDerivAt_antideriv_sub (2 * Real.sqrt 2) hxs.ne
  have h3 := hasDerivAt_antideriv_sub (33 / 20) hxa
  have h4 := hasDerivAt_antideriv_sub (48 / 25) hxb
  have h5 : HasDerivAt (fun y => -Real.log (2 * Real.sqrt 2 - y)) (1 / (2 * Real.sqrt 2 - x)) x :=
    hasDerivAt_neg_log_const_sub (2 * Real.sqrt 2) (sub_ne_zero.mpr hxs.ne')
  unfold case3G case3G'
  rw [show -1 / x + (31 / 200 : ℝ) / (2 * Real.sqrt 2 - x)
      + (1 / 5 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (33 / 20 - x))
      + (11 / 50 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (48 / 25 - x)) =
      ((-1 / x + (1 / 5 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (33 / 20 - x))) +
      (11 / 50 : ℝ) * (Real.log (2 * Real.sqrt 2 - x) - Real.log (48 / 25 - x))) +
      (31 / 200 : ℝ) * (1 / (2 * Real.sqrt 2 - x)) by ring]
  exact ((h1.add ((h2.sub h3).const_mul (1 / 5))).add
    ((h2.sub h4).const_mul (11 / 50))).add (h5.const_mul (31 / 200))

private lemma partial_frac_deriv {c a s x : ℝ} (hsx : s - x ≠ 0) (hax : a - x ≠ 0) :
    c * (a - s) / ((x - s) * (a - x)) = c * (-1 / (s - x) - -1 / (a - x)) := by
  have h1 : c * (a - s) = -(c * (s - x) - c * (a - x)) := by ring
  have h2 : (x - s) * (a - x) = -((s - x) * (a - x)) := by ring
  rw [h1, h2, neg_div_neg_eq, sub_div]
  have h3 : c * (s - x) / ((s - x) * (a - x)) = c / (a - x) := by
    rw [mul_comm c (s - x)]; exact mul_div_mul_left c (a - x) hsx
  have h4 : c * (a - x) / ((s - x) * (a - x)) = c / (s - x) :=
    mul_div_mul_right c (s - x) hax
  rw [h3, h4]; ring

private lemma partial_frac_sub {c a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    -(c * b + c * a) / (a * b) = -c / a - c / b := by
  rw [neg_div, add_div]
  have h1 : c * b / (a * b) = c / a := mul_div_mul_right c a hb
  have h2 : c * a / (a * b) = c / b := by
    rw [mul_comm a b]; exact mul_div_mul_right c b ha
  rw [h1, h2]; ring

private lemma case3G'_hasDerivAt {x : ℝ} (hx : 0 < x) (hxs : x < 2 * Real.sqrt 2)
    (hxa : x ≠ 33 / 20) (hxb : x ≠ 48 / 25) : HasDerivAt case3G' (case3G'' x) x := by
  have h1 : HasDerivAt (fun y => -1 / y) (1 / x ^ 2) x := by
    rw [show (1 : ℝ) / x ^ 2 = -(-1) / x ^ 2 by ring]
    exact hasDerivAt_const_div (-1) hx.ne'
  have h2 : HasDerivAt (fun y => (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y))
      ((31 / 200 : ℝ) / (2 * Real.sqrt 2 - x) ^ 2) x :=
    hasDerivAt_const_div_const_sub (31 / 200) (2 * Real.sqrt 2) (sub_ne_zero.mpr hxs.ne')
  have h3 : HasDerivAt (fun y => Real.log (2 * Real.sqrt 2 - y)) (-1 / (2 * Real.sqrt 2 - x)) x :=
    hasDerivAt_log_const_sub (2 * Real.sqrt 2) (sub_ne_zero.mpr hxs.ne')
  have h4 : HasDerivAt (fun y => Real.log (33 / 20 - y)) (-1 / (33 / 20 - x)) x :=
    hasDerivAt_log_const_sub (33 / 20) (sub_ne_zero.mpr hxa.symm)
  have h5 : HasDerivAt (fun y => Real.log (48 / 25 - y)) (-1 / (48 / 25 - x)) x :=
    hasDerivAt_log_const_sub (48 / 25) (sub_ne_zero.mpr hxb.symm)
  unfold case3G' case3G''
  rw [show 1 / x ^ 2 + (31 / 200 : ℝ) / (2 * Real.sqrt 2 - x) ^ 2
      + (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) / ((x - 2 * Real.sqrt 2) * (33 / 20 - x))
      + (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) / ((x - 2 * Real.sqrt 2) * (48 / 25 - x)) =
      ((1 / x ^ 2 + (31 / 200 : ℝ) / (2 * Real.sqrt 2 - x) ^ 2) +
      (1 / 5 : ℝ) * (-1 / (2 * Real.sqrt 2 - x) - -1 / (33 / 20 - x))) +
      (11 / 50 : ℝ) * (-1 / (2 * Real.sqrt 2 - x) - -1 / (48 / 25 - x)) by
    have hsx : 2 * Real.sqrt 2 - x ≠ 0 := sub_ne_zero.mpr hxs.ne'
    have hax : (33 / 20 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hxa.symm
    have hbx : (48 / 25 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hxb.symm
    rw [partial_frac_deriv hsx hax, partial_frac_deriv hsx hbx]]
  exact ((h1.add h2).add ((h3.sub h4).const_mul (1 / 5))).add ((h3.sub h5).const_mul (11 / 50))

private lemma case3G_val_lo : case3G (3 / 4) < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hl1 : (-1439 / 5000 : ℝ) ≤ Real.log (3 / 4) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2 : (3657 / 5000 : ℝ) ≤ Real.log (103921 / 50000) :=
    log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2_s2 : (3657 / 5000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 3 / 4) :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hf_s2 : antideriv (2 * Real.sqrt 2 - 3 / 4) ≤ (103921 / 50000) * (1 - 3657 / 5000) := by
    calc antideriv (2 * Real.sqrt 2 - 3 / 4) ≤ antideriv (103921 / 50000) :=
          antideriv_anti_Ici (by norm_num) (by linarith)
      _ = (103921 / 50000) - (103921 / 50000) * Real.log (103921 / 50000) := rfl
      _ ≤ (103921 / 50000) * (1 - 3657 / 5000) := by linarith
  have hl3 : Real.log (9 / 10) ≤ -263 / 2500 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hl4 : Real.log (117 / 100) ≤ 1571 / 10000 :=
    log_le_div_two_pow 0 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hf_a : (9 / 10) * (1 - (-263 / 2500)) ≤ antideriv (33 / 20 - 3 / 4) := by
    rw [show (33 / 20 : ℝ) - 3 / 4 = 9 / 10 by norm_num]; unfold antideriv; linarith
  have hf_b : (117 / 100) * (1 - 1571 / 10000) ≤ antideriv (48 / 25 - 3 / 4) := by
    rw [show (48 / 25 : ℝ) - 3 / 4 = 117 / 100 by norm_num]; unfold antideriv; linarith
  unfold case3G
  linarith

private lemma case3G_val_a : case3G (33 / 20) < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hl1 : (5007 / 10000 : ℝ) ≤ Real.log (33 / 20) :=
    log_ge_div_two_pow 0 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2 : (1641 / 10000 : ℝ) ≤ Real.log (58921 / 50000) :=
    log_ge_div_two_pow 0 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2_s2 : (1641 / 10000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 33 / 20) :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hf_s2 : antideriv (2 * Real.sqrt 2 - 33 / 20) ≤ (58921 / 50000) * (1 - 1641 / 10000) := by
    calc antideriv (2 * Real.sqrt 2 - 33 / 20) ≤ antideriv (58921 / 50000) :=
          antideriv_anti_Ici (by norm_num) (by linarith)
      _ = (58921 / 50000) - (58921 / 50000) * Real.log (58921 / 50000) := rfl
      _ ≤ (58921 / 50000) * (1 - 1641 / 10000) := by linarith
  have hl3 : Real.log (27 / 100) ≤ -1309 / 1000 :=
    log_le_mul_two_pow 2 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hf_b : (27 / 100) * (1 - (-1309 / 1000)) ≤ antideriv (48 / 25 - 33 / 20) := by
    rw [show (48 / 25 : ℝ) - 33 / 20 = 27 / 100 by norm_num]; unfold antideriv; linarith
  have hf0 : antideriv ((33 / 20 : ℝ) - 33 / 20) = 0 := by simp [antideriv]
  unfold case3G
  rw [hf0]
  linarith

private lemma case3G_val_b : case3G (48 / 25) < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hl1 : (3261 / 5000 : ℝ) ≤ Real.log (48 / 25) :=
    log_ge_div_two_pow 0 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2 : (-481 / 5000 : ℝ) ≤ Real.log (45421 / 50000) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2_s2 : (-481 / 5000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 48 / 25) :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hl2_hi : (-481 / 5000 : ℝ) ≤ Real.log (22711 / 25000) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hf_s2 : antideriv (2 * Real.sqrt 2 - 48 / 25) ≤ (22711 / 25000) * (1 - (-481 / 5000)) := by
    calc antideriv (2 * Real.sqrt 2 - 48 / 25) ≤ antideriv (22711 / 25000) :=
          antideriv_mono_Icc (by linarith) (by linarith) (by norm_num)
      _ = (22711 / 25000) - (22711 / 25000) * Real.log (22711 / 25000) := rfl
      _ ≤ (22711 / 25000) * (1 - (-481 / 5000)) := by linarith
  have hl3 : (-2619 / 2000 : ℝ) ≤ Real.log (27 / 100) :=
    log_ge_mul_two_pow 2 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hf_a : -(27 / 100 : ℝ) + (27 / 100) * (-2619 / 2000) ≤ antideriv (33 / 20 - 48 / 25) := by
    rw [show (33 / 20 : ℝ) - 48 / 25 = -(27 / 100 : ℝ) by norm_num]
    unfold antideriv; rw [Real.log_neg_eq_log]; linarith
  have hf0 : antideriv ((48 / 25 : ℝ) - 48 / 25) = 0 := by simp [antideriv]
  unfold case3G
  rw [hf0]
  linarith

private lemma case3G_val_hi : case3G (14 / 5) < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hl1 : (5147 / 5000 : ℝ) ≤ Real.log (14 / 5) :=
    log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2 : (-35611 / 10000 : ℝ) ≤ Real.log (1421 / 50000) :=
    log_ge_mul_two_pow 6 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl2_s2 : (-35611 / 10000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 14 / 5) :=
    hl2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hl2_hi : (-8901 / 2500 : ℝ) ≤ Real.log (711 / 25000) :=
    log_ge_mul_two_pow 6 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hf_s2 : antideriv (2 * Real.sqrt 2 - 14 / 5) ≤ (711 / 25000) * (1 - (-8901 / 2500)) := by
    calc antideriv (2 * Real.sqrt 2 - 14 / 5) ≤ antideriv (711 / 25000) :=
          antideriv_mono_Icc (by linarith) (by linarith) (by norm_num)
      _ = (711 / 25000) - (711 / 25000) * Real.log (711 / 25000) := rfl
      _ ≤ (711 / 25000) * (1 - (-8901 / 2500)) := by linarith
  have hl3 : (1397 / 10000 : ℝ) ≤ Real.log (23 / 20) :=
    log_ge_div_two_pow 0 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hl4 : (-16 / 125 : ℝ) ≤ Real.log (22 / 25) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hf_a : -(23 / 20 : ℝ) + (23 / 20) * (1397 / 10000) ≤ antideriv (33 / 20 - 14 / 5) := by
    rw [show (33 / 20 : ℝ) - 14 / 5 = -(23 / 20 : ℝ) by norm_num]
    unfold antideriv; rw [Real.log_neg_eq_log]; linarith
  have hf_b : -(22 / 25 : ℝ) + (22 / 25) * (-16 / 125) ≤ antideriv (48 / 25 - 14 / 5) := by
    rw [show (48 / 25 : ℝ) - 14 / 5 = -(22 / 25 : ℝ) by norm_num]
    unfold antideriv; rw [Real.log_neg_eq_log]; linarith
  unfold case3G
  linarith

private lemma case3G_neg_b_24 {x : ℝ} (hx : x ∈ Icc (48 / 25 : ℝ) (12 / 5)) : case3G x < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hm : (11 / 5 : ℝ) ∈ Ioo (48 / 25 : ℝ) (12 / 5) := ⟨by norm_num, by norm_num⟩
  have htx : case3G x ≤ case3G (11 / 5) + case3G' (11 / 5) * (x - 11 / 5) :=
    le_tangent_of_hasDerivAt_second_nonpos hm
      (case3G_continuousOn.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
        (by linarith [hy.1]) hy.1.ne')
      (fun y hy => case3G'_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
        (by linarith [hy.1]) hy.1.ne')
      (fun y hy => by
        unfold case3G''
        have hya : 0 < y - 33 / 20 := by linarith [hy.1]
        have hyb : 0 < y - 48 / 25 := sub_pos.mpr hy.1
        have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2]
        have hsa : 0 < 2 * Real.sqrt 2 - 33 / 20 := by linarith
        have hsb : 0 < 2 * Real.sqrt 2 - 48 / 25 := by linarith
        have ha_eq : (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) /
            ((y - 2 * Real.sqrt 2) * (33 / 20 - y)) =
            -((1 / 5 : ℝ) * (2 * Real.sqrt 2 - 33 / 20) / ((2 * Real.sqrt 2 - y) * (y - 33 / 20))) := by
          rw [show (y - 2 * Real.sqrt 2) * (33 / 20 - y) = (2 * Real.sqrt 2 - y) * (y - 33 / 20) by ring,
            show (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) = -((1 / 5 : ℝ) * (2 * Real.sqrt 2 - 33 / 20)) by ring,
            neg_div]
        have hb_eq : (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) /
            ((y - 2 * Real.sqrt 2) * (48 / 25 - y)) =
            -((11 / 50 : ℝ) * (2 * Real.sqrt 2 - 48 / 25) / ((2 * Real.sqrt 2 - y) * (y - 48 / 25))) := by
          rw [show (y - 2 * Real.sqrt 2) * (48 / 25 - y) = (2 * Real.sqrt 2 - y) * (y - 48 / 25) by ring,
            show (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) = -((11 / 50 : ℝ) * (2 * Real.sqrt 2 - 48 / 25)) by ring,
            neg_div]
        rw [ha_eq, hb_eq]
        have h1 : 1 / y ^ 2 ≤ 1 / (48 / 25 : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hy.1.le 2)
        have h2 : (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y) ^ 2 ≤
            (31 / 200 : ℝ) / (141421 / 50000 - 12 / 5) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) (by linarith [hy.2]) 2)
        have h3 : 4 * (1 / 5 : ℝ) / (2 * Real.sqrt 2 - 33 / 20) ≤
            (1 / 5 : ℝ) * (2 * Real.sqrt 2 - 33 / 20) / ((2 * Real.sqrt 2 - y) * (y - 33 / 20)) :=
          four_mul_div_le_mul_div_mul (by norm_num) hsa hya hsy
        have h4 : 4 * (11 / 50 : ℝ) / (2 * Real.sqrt 2 - 48 / 25) ≤
            (11 / 50 : ℝ) * (2 * Real.sqrt 2 - 48 / 25) / ((2 * Real.sqrt 2 - y) * (y - 48 / 25)) :=
          four_mul_div_le_mul_div_mul (by norm_num) hsb hyb hsy
        have h3' : 4 * (1 / 5 : ℝ) / (70711 / 25000 - 33 / 20) ≤
            4 * (1 / 5 : ℝ) / (2 * Real.sqrt 2 - 33 / 20) :=
          div_le_div_of_nonneg_left (by norm_num) hsa (by linarith)
        have h4' : 4 * (11 / 50 : ℝ) / (70711 / 25000 - 48 / 25) ≤
            4 * (11 / 50 : ℝ) / (2 * Real.sqrt 2 - 48 / 25) :=
          div_le_div_of_nonneg_left (by norm_num) hsb (by linarith)
        have hnum : 1 / (48 / 25 : ℝ) ^ 2 + (31 / 200 : ℝ) / (141421 / 50000 - 12 / 5) ^ 2 ≤
            4 * (1 / 5 : ℝ) / (70711 / 25000 - 33 / 20) +
            4 * (11 / 50 : ℝ) / (70711 / 25000 - 48 / 25) := by norm_num
        linarith only [h1, h2, h3, h4, h3', h4', hnum])
      hx
  have hlm : (7883 / 10000 : ℝ) ≤ Real.log (11 / 5) :=
    log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hls2lo : (-2323 / 5000 : ℝ) ≤ Real.log (31421 / 50000) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hls2hi_lo : (-2323 / 5000 : ℝ) ≤ Real.log (15711 / 25000) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hls2hi_hi : Real.log (15711 / 25000) ≤ -4643 / 10000 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hlma_lo : (-5979 / 10000 : ℝ) ≤ Real.log (11 / 20) :=
    log_ge_mul_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hlma_hi : Real.log (11 / 20) ≤ -747 / 1250 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hlmb_lo : (-12731 / 10000 : ℝ) ≤ Real.log (7 / 25) :=
    log_ge_mul_two_pow 2 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hlmb_hi : Real.log (7 / 25) ≤ -6363 / 5000 :=
    log_le_mul_two_pow 2 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hGm_ub : case3G (11 / 5) ≤ -13 / 1000 := by
    have hls2 : (-2323 / 5000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 11 / 5) :=
      hls2lo.trans (Real.log_le_log (by norm_num) (by linarith))
    have hf_s2 : antideriv (2 * Real.sqrt 2 - 11 / 5) ≤ (15711 / 25000) * (1 - (-2323 / 5000)) := by
      calc antideriv (2 * Real.sqrt 2 - 11 / 5) ≤ antideriv (15711 / 25000) :=
            antideriv_mono_Icc (by linarith) (by linarith) (by norm_num)
        _ = (15711 / 25000) - (15711 / 25000) * Real.log (15711 / 25000) := rfl
        _ ≤ (15711 / 25000) * (1 - (-2323 / 5000)) := by linarith [hls2hi_lo]
    have hf_a : -(11 / 20 : ℝ) + (11 / 20) * (-5979 / 10000) ≤ antideriv (33 / 20 - 11 / 5) := by
      rw [show (33 / 20 : ℝ) - 11 / 5 = -(11 / 20 : ℝ) by norm_num]
      unfold antideriv; rw [Real.log_neg_eq_log]; linarith [hlma_lo]
    have hf_b : -(7 / 25 : ℝ) + (7 / 25) * (-12731 / 10000) ≤ antideriv (48 / 25 - 11 / 5) := by
      rw [show (48 / 25 : ℝ) - 11 / 5 = -(7 / 25 : ℝ) by norm_num]
      unfold antideriv; rw [Real.log_neg_eq_log]; linarith [hlmb_lo]
    unfold case3G
    linarith only [hlm, hls2, hf_s2, hf_a, hf_b]
  have hG'm_lo : (-4 / 1000 : ℝ) ≤ case3G' (11 / 5) := by
    have h1 : (-2323 / 5000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - 11 / 5) :=
      hls2lo.trans (Real.log_le_log (by norm_num) (by linarith))
    have h2 : Real.log ((33 / 20 : ℝ) - 11 / 5) = Real.log (11 / 20) := by
      rw [show (33 / 20 : ℝ) - 11 / 5 = -(11 / 20 : ℝ) by norm_num, Real.log_neg_eq_log]
    have h3 : Real.log ((48 / 25 : ℝ) - 11 / 5) = Real.log (7 / 25) := by
      rw [show (48 / 25 : ℝ) - 11 / 5 = -(7 / 25 : ℝ) by norm_num, Real.log_neg_eq_log]
    have hC : (31 / 200 : ℝ) / (70711 / 25000 - 11 / 5) ≤ (31 / 200 : ℝ) / (2 * Real.sqrt 2 - 11 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    unfold case3G'
    rw [h2, h3]
    linarith only [h1, hC, hlma_hi, hlmb_hi]
  have hG'm_hi : case3G' (11 / 5) ≤ -2 / 1000 := by
    have h1 : Real.log (2 * Real.sqrt 2 - 11 / 5) ≤ -4643 / 10000 :=
      (Real.log_le_log (by linarith) (by linarith)).trans hls2hi_hi
    have h2 : Real.log ((33 / 20 : ℝ) - 11 / 5) = Real.log (11 / 20) := by
      rw [show (33 / 20 : ℝ) - 11 / 5 = -(11 / 20 : ℝ) by norm_num, Real.log_neg_eq_log]
    have h3 : Real.log ((48 / 25 : ℝ) - 11 / 5) = Real.log (7 / 25) := by
      rw [show (48 / 25 : ℝ) - 11 / 5 = -(7 / 25 : ℝ) by norm_num, Real.log_neg_eq_log]
    have hC : (31 / 200 : ℝ) / (2 * Real.sqrt 2 - 11 / 5) ≤ (31 / 200 : ℝ) / (141421 / 50000 - 11 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    unfold case3G'
    rw [h2, h3]
    linarith only [h1, hC, hlma_lo, hlmb_lo]
  rcases le_or_gt x (11 / 5 : ℝ) with hxm | hmx
  · have h1 : case3G' (11 / 5) * (x - 11 / 5) ≤ (-4 / 1000 : ℝ) * (x - 11 / 5) :=
      mul_le_mul_of_nonpos_right hG'm_lo (sub_nonpos.mpr hxm)
    have h2 : (-4 / 1000 : ℝ) * (x - 11 / 5) ≤ (-4 / 1000 : ℝ) * (48 / 25 - 11 / 5) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hx.1 (11 / 5)) (by norm_num)
    calc case3G x ≤ case3G (11 / 5) + case3G' (11 / 5) * (x - 11 / 5) := htx
      _ ≤ -13 / 1000 + (-4 / 1000 : ℝ) * (48 / 25 - 11 / 5) := add_le_add hGm_ub (h1.trans h2)
      _ < 0 := by norm_num
  · have h1 : case3G' (11 / 5) * (x - 11 / 5) ≤ (-2 / 1000 : ℝ) * (x - 11 / 5) :=
      mul_le_mul_of_nonneg_right hG'm_hi (sub_nonneg.mpr hmx.le)
    have h2 : (-2 / 1000 : ℝ) * (x - 11 / 5) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hmx.le)
    calc case3G x ≤ case3G (11 / 5) + case3G' (11 / 5) * (x - 11 / 5) := htx
      _ ≤ -13 / 1000 + 0 := add_le_add hGm_ub (h1.trans h2)
      _ < 0 := by norm_num

private lemma case3G_anti_24_25 {x : ℝ} (hx : x ∈ Icc (12 / 5 : ℝ) (5 / 2)) :
    case3G x ≤ case3G (12 / 5) := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hla : Real.log (10711 / 18750) ≤ -5597 / 10000 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hlb : Real.log (10711 / 12000) ≤ -567 / 5000 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  refine le_of_hasDerivAt_nonpos hx.1
    (case3G_continuousOn.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩))
    (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2, hx.2])
      (by linarith [hy.1]) (by linarith [hy.1]))
    (fun y hy => ?_)
  unfold case3G'
  have hy1 : -1 / y ≤ -1 / (5 / 2 : ℝ) := by
    have : (1 : ℝ) / (5 / 2) ≤ 1 / y :=
      one_div_le_one_div_of_le (by linarith [hy.1]) (by linarith [hy.2, hx.2])
    rw [neg_div, neg_div]; linarith
  have hy2 : (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y) ≤ (31 / 200 : ℝ) / (141421 / 50000 - 5 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hy.2, hx.2])
  have hy3 : Real.log (2 * Real.sqrt 2 - y) - Real.log (33 / 20 - y) ≤ -5597 / 10000 := by
    have hya : 0 < y - 33 / 20 := by linarith [hy.1]
    have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2, hx.2]
    rw [show Real.log (33 / 20 - y) = Real.log (y - 33 / 20) by rw [← Real.log_neg_eq_log]; congr 1; ring,
      ← Real.log_div hsy.ne' hya.ne']
    have hrat : (2 * Real.sqrt 2 - y) / (y - 33 / 20) ≤ 10711 / 18750 := by
      rw [div_le_iff₀ hya]; linarith [hy.1]
    exact (Real.log_le_log (div_pos hsy hya) hrat).trans hla
  have hy4 : Real.log (2 * Real.sqrt 2 - y) - Real.log (48 / 25 - y) ≤ -567 / 5000 := by
    have hyb : 0 < y - 48 / 25 := by linarith [hy.1]
    have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2, hx.2]
    rw [show Real.log (48 / 25 - y) = Real.log (y - 48 / 25) by rw [← Real.log_neg_eq_log]; congr 1; ring,
      ← Real.log_div hsy.ne' hyb.ne']
    have hrat : (2 * Real.sqrt 2 - y) / (y - 48 / 25) ≤ 10711 / 12000 := by
      rw [div_le_iff₀ hyb]; linarith [hy.1]
    exact (Real.log_le_log (div_pos hsy hyb) hrat).trans hlb
  linarith only [hy1, hy2, hy3, hy4]

private lemma case3G_anti_25_258 {x : ℝ} (hx : x ∈ Icc (5 / 2 : ℝ) (129 / 50)) :
    case3G x ≤ case3G (5 / 2) := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hla : Real.log (483 / 1250) ≤ -1901 / 2000 :=
    log_le_mul_two_pow 2 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  have hlb : Real.log (8211 / 14500) ≤ -1137 / 2000 :=
    log_le_mul_two_pow 1 (by norm_num) (by simp only [logHi3, logHi3Poly]; norm_num)
  refine le_of_hasDerivAt_nonpos hx.1
    (case3G_continuousOn.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩))
    (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2, hx.2])
      (by linarith [hy.1]) (by linarith [hy.1]))
    (fun y hy => ?_)
  unfold case3G'
  have hy1 : -1 / y ≤ -1 / (129 / 50 : ℝ) := by
    have : (1 : ℝ) / (129 / 50) ≤ 1 / y :=
      one_div_le_one_div_of_le (by linarith [hy.1]) (by linarith [hy.2, hx.2])
    rw [neg_div, neg_div]; linarith
  have hy2 : (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y) ≤ (31 / 200 : ℝ) / (141421 / 50000 - 129 / 50) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hy.2, hx.2])
  have hy3 : Real.log (2 * Real.sqrt 2 - y) - Real.log (33 / 20 - y) ≤ -1901 / 2000 := by
    have hya : 0 < y - 33 / 20 := by linarith [hy.1]
    have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2, hx.2]
    rw [show Real.log (33 / 20 - y) = Real.log (y - 33 / 20) by rw [← Real.log_neg_eq_log]; congr 1; ring,
      ← Real.log_div hsy.ne' hya.ne']
    have hrat : (2 * Real.sqrt 2 - y) / (y - 33 / 20) ≤ 483 / 1250 := by
      rw [div_le_iff₀ hya]; linarith [hy.1]
    exact (Real.log_le_log (div_pos hsy hya) hrat).trans hla
  have hy4 : Real.log (2 * Real.sqrt 2 - y) - Real.log (48 / 25 - y) ≤ -1137 / 2000 := by
    have hyb : 0 < y - 48 / 25 := by linarith [hy.1]
    have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2, hx.2]
    rw [show Real.log (48 / 25 - y) = Real.log (y - 48 / 25) by rw [← Real.log_neg_eq_log]; congr 1; ring,
      ← Real.log_div hsy.ne' hyb.ne']
    have hrat : (2 * Real.sqrt 2 - y) / (y - 48 / 25) ≤ 8211 / 14500 := by
      rw [div_le_iff₀ hyb]; linarith [hy.1]
    exact (Real.log_le_log (div_pos hsy hyb) hrat).trans hlb
  linarith only [hy1, hy2, hy3, hy4]

private lemma case3G_neg_lo_a {t : ℝ} (ht_lo : 3 / 4 ≤ t) (hta : t ≤ 33 / 20) : case3G t < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hle := le_max_of_hasDerivAt_second_nonneg
    (case3G_continuousOn.mono (fun y hy => ⟨hy.1, by linarith [hy.2]⟩))
    (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
      hy.2.ne (by linarith [hy.2]))
    (fun y hy => case3G'_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
      hy.2.ne (by linarith [hy.2]))
    (fun y hy => by
      unfold case3G''
      have ha_t : 0 ≤ (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) /
          ((y - 2 * Real.sqrt 2) * (33 / 20 - y)) :=
        div_nonneg_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
          (mul_neg_of_neg_of_pos (by linarith [hy.2]) (sub_pos.mpr hy.2)).le
      have hb_t : 0 ≤ (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) /
          ((y - 2 * Real.sqrt 2) * (48 / 25 - y)) :=
        div_nonneg_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
          (mul_neg_of_neg_of_pos (by linarith [hy.2]) (by linarith [hy.2])).le
      positivity)
    ⟨ht_lo, hta⟩
  exact lt_of_le_of_lt hle (max_lt case3G_val_lo case3G_val_a)

private lemma case3G_neg_a_b {t : ℝ} (hat : 33 / 20 < t) (htb : t ≤ 48 / 25) : case3G t < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hlab : (12131 / 10000 : ℝ) ≤ Real.log (45421 / 13500) :=
    log_ge_div_two_pow 1 (by norm_num) (by simp only [logLo3, logLo3Poly]; norm_num)
  have hle : case3G t ≤ case3G (48 / 25) := le_of_hasDerivAt_nonneg htb
    (case3G_continuousOn.mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.1]) hy.2.ne)
    (fun y hy => by
      unfold case3G'
      have hya : 0 < y - 33 / 20 := by linarith [hy.1]
      have hby : 0 < 48 / 25 - y := sub_pos.mpr hy.2
      have hsy : 0 < 2 * Real.sqrt 2 - y := by linarith [hy.2]
      have h1 : -1 / (33 / 20 : ℝ) ≤ -1 / y := by
        have : 1 / y ≤ 1 / (33 / 20 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [hy.1])
        rw [neg_div, neg_div]; linarith
      have h2 : (31 / 200 : ℝ) / (70711 / 25000 - 33 / 20) ≤
          (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y) :=
        div_le_div_of_nonneg_left (by norm_num) hsy (by linarith [hy.1])
      have h3 : (12131 / 10000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - y) - Real.log (33 / 20 - y) := by
        rw [show Real.log (33 / 20 - y) = Real.log (y - 33 / 20) by rw [← Real.log_neg_eq_log]; congr 1; ring,
          ← Real.log_div hsy.ne' hya.ne']
        have hrat : (45421 / 13500 : ℝ) ≤ (2 * Real.sqrt 2 - y) / (y - 33 / 20) := by
          rw [le_div_iff₀ hya]; linarith [hy.2]
        exact hlab.trans (Real.log_le_log (by norm_num) hrat)
      have h4 : (12131 / 10000 : ℝ) ≤ Real.log (2 * Real.sqrt 2 - y) - Real.log (48 / 25 - y) := by
        rw [← Real.log_div hsy.ne' hby.ne']
        have hrat : (45421 / 13500 : ℝ) ≤ (2 * Real.sqrt 2 - y) / (48 / 25 - y) := by
          rw [le_div_iff₀ hby]; linarith [hy.1, hy.2]
        exact hlab.trans (Real.log_le_log (by norm_num) hrat)
      linarith only [h1, h2, h3, h4])
  exact lt_of_le_of_lt hle case3G_val_b

private lemma case3G_neg_258_hi {t : ℝ} (h258t : 129 / 50 < t) (ht_hi : t ≤ 14 / 5) :
    case3G t < 0 := by
  have hs2_lo := two_sqrt_two_lo
  have hs2_hi := two_sqrt_two_hi
  have hG_24 : case3G (12 / 5) < 0 := case3G_neg_b_24 ⟨by norm_num, le_rfl⟩
  have hG_25 : case3G (5 / 2) < 0 :=
    lt_of_le_of_lt (case3G_anti_24_25 ⟨by norm_num, le_rfl⟩) hG_24
  have hG_258 : case3G (129 / 50) < 0 :=
    lt_of_le_of_lt (case3G_anti_25_258 ⟨by norm_num, le_rfl⟩) hG_25
  have hle := le_max_of_hasDerivAt_second_nonneg
    (case3G_continuousOn.mono (fun y hy => ⟨by linarith [hy.1], hy.2⟩))
    (fun y hy => case3G_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.1]) (by linarith [hy.1]))
    (fun y hy => case3G'_hasDerivAt (by linarith [hy.1]) (by linarith [hy.2])
      (by linarith [hy.1]) (by linarith [hy.1]))
    (fun y hy => by
      let u : ℝ := 2 * Real.sqrt 2 - y
      let u0 : ℝ := 70711 / 25000 - 129 / 50
      have hu_pos : 0 < u := by dsimp only [u]; linarith [hy.2]
      have hu_le : u ≤ u0 := by dsimp only [u, u0]; linarith [hy.1]
      have hu0_pos : 0 < u0 := by dsimp only [u0]; norm_num
      have hya : 0 < y - 33 / 20 := by linarith [hy.1]
      have hyb : 0 < y - 48 / 25 := by linarith [hy.1]
      have hpfa : (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) /
          ((y - 2 * Real.sqrt 2) * (33 / 20 - y)) = -(1 / 5 : ℝ) / u - (1 / 5 : ℝ) / (y - 33 / 20) := by
        rw [show (y - 2 * Real.sqrt 2) * (33 / 20 - y) = u * (y - 33 / 20) by dsimp only [u]; ring,
          show (1 / 5 : ℝ) * (33 / 20 - 2 * Real.sqrt 2) =
            -((1 / 5 : ℝ) * (y - 33 / 20) + (1 / 5 : ℝ) * u) by dsimp only [u]; ring]
        exact partial_frac_sub hu_pos.ne' hya.ne'
      have hpfb : (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) /
          ((y - 2 * Real.sqrt 2) * (48 / 25 - y)) = -(11 / 50 : ℝ) / u - (11 / 50 : ℝ) / (y - 48 / 25) := by
        rw [show (y - 2 * Real.sqrt 2) * (48 / 25 - y) = u * (y - 48 / 25) by dsimp only [u]; ring,
          show (11 / 50 : ℝ) * (48 / 25 - 2 * Real.sqrt 2) =
            -((11 / 50 : ℝ) * (y - 48 / 25) + (11 / 50 : ℝ) * u) by dsimp only [u]; ring]
        exact partial_frac_sub hu_pos.ne' hyb.ne'
      have hcu : (31 / 200 : ℝ) / (2 * Real.sqrt 2 - y) ^ 2 + (-(1 / 5 : ℝ) / u) + (-(11 / 50 : ℝ) / u) =
          ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u) / u ^ 2 := by
        change (31 / 200 : ℝ) / u ^ 2 + (-(1 / 5 : ℝ) / u) + (-(11 / 50 : ℝ) / u) =
          ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u) / u ^ 2
        field_simp [hu_pos.ne']
        ring
      have hrew : case3G'' y = 1 / y ^ 2 + ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u) / u ^ 2 -
          (1 / 5 : ℝ) / (y - 33 / 20) - (11 / 50 : ℝ) / (y - 48 / 25) := by
        unfold case3G''
        linarith only [hpfa, hpfb, hcu]
      have hmono_u : ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u0) / u0 ^ 2 ≤
          ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u) / u ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hu0_pos) (sq_pos_of_pos hu_pos)]
        have hdiff_id : ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u) * u0 ^ 2 -
            ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u0) * u ^ 2 =
            (u0 - u) * ((31 / 200 : ℝ) * (u0 + u) - (1 / 5 + 11 / 50) * u * u0) := by ring
        have hinner : 0 ≤ (31 / 200 : ℝ) * (u0 + u) - (1 / 5 + 11 / 50) * u * u0 := by
          dsimp only [u0]; linarith
        exact sub_nonneg.mp (hdiff_id.symm ▸ mul_nonneg (sub_nonneg.mpr hu_le) hinner)
      have h1 : 1 / (14 / 5 : ℝ) ^ 2 ≤ 1 / y ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (by linarith [hy.1]))
          (pow_le_pow_left₀ (by linarith [hy.1]) hy.2.le 2)
      have h2 : (1 / 5 : ℝ) / (y - 33 / 20) ≤ (1 / 5 : ℝ) / (129 / 50 - 33 / 20) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hy.1])
      have h3 : (11 / 50 : ℝ) / (y - 48 / 25) ≤ (11 / 50 : ℝ) / (129 / 50 - 48 / 25) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hy.1])
      have hnum : 0 ≤ 1 / (14 / 5 : ℝ) ^ 2 + ((31 / 200 : ℝ) - (1 / 5 + 11 / 50) * u0) / u0 ^ 2 -
          (1 / 5 : ℝ) / (129 / 50 - 33 / 20) - (11 / 50 : ℝ) / (129 / 50 - 48 / 25) := by
        dsimp only [u0]; norm_num
      rw [hrew]; linarith only [hmono_u, h1, h2, h3, hnum])
    ⟨h258t.le, ht_hi⟩
  exact lt_of_le_of_lt hle (max_lt hG_258 case3G_val_hi)

private lemma case3_potential {t : ℝ} (ht_lo : 3 / 4 ≤ t) (ht_hi : t ≤ 14 / 5) :
    -Real.log t
      + (1 / 5 : ℝ) * (antideriv (2 * Real.sqrt 2 - t) - antideriv (33 / 20 - t))
      + (11 / 50 : ℝ) * (antideriv (2 * Real.sqrt 2 - t) - antideriv (48 / 25 - t))
      + (31 / 200 : ℝ) * (-Real.log (2 * Real.sqrt 2 - t)) < 0 := by
  change case3G t < 0
  rcases le_or_gt t (33 / 20 : ℝ) with hta | hat
  · exact case3G_neg_lo_a ht_lo hta
  · rcases le_or_gt t (48 / 25 : ℝ) with htb | hbt
    · exact case3G_neg_a_b hat htb
    · rcases le_or_gt t (12 / 5 : ℝ) with ht24 | h24t
      · exact case3G_neg_b_24 ⟨hbt.le, ht24⟩
      · have hG_24 : case3G (12 / 5) < 0 := case3G_neg_b_24 ⟨by norm_num, le_rfl⟩
        rcases le_or_gt t (5 / 2 : ℝ) with ht25 | h25t
        · exact lt_of_le_of_lt (case3G_anti_24_25 ⟨h24t.le, ht25⟩) hG_24
        · have hG_25 : case3G (5 / 2) < 0 :=
            lt_of_le_of_lt (case3G_anti_24_25 ⟨by norm_num, le_rfl⟩) hG_24
          rcases le_or_gt t (129 / 50 : ℝ) with ht258 | h258t
          · exact lt_of_le_of_lt (case3G_anti_25_258 ⟨h25t.le, ht258⟩) hG_25
          · exact case3G_neg_258_hi h258t ht_hi

/-! ### Section 4: Expansive Rearrangement Map and Finite-Root Duality -/

/-- Master finite-root duality contradiction for any test measure
`ν = δ₀ + A·1_{[a, 2√2]} dx + B·1_{[b, 2√2]} dx + C·δ_{2√2}`. -/
private lemma duality_contradiction
    {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} {t₀ : ℝ}
    (ht₀_lo : Real.sqrt 2 < t₀) (ht₀_hi : t₀ < 2)
    (hr : ∀ i, r i ∈ Icc (t₀ - 1) (t₀ + 1))
    (h0 : (∏ i : Fin n, |r i|) < 1)
    {Φ : ℝ → ℝ}
    (hΦ_exp : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ - s₁ ≤ Φ s₂ - Φ s₁)
    (hΦ_c : Φ (t₀ - 1) = t₀ - 1)
    (hΦ_F : ∀ s ∈ Ioc (t₀ - 1) (2 * Real.sqrt 2), (∏ i : Fin n, |Φ s - r i|) ≤ 1)
    (A B C a b : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha_lo : t₀ - 1 < a) (ha_hi : a ≤ 2 * Real.sqrt 2)
    (hb_lo : t₀ - 1 < b) (hb_hi : b ≤ 2 * Real.sqrt 2)
    (hC_sep : C = 0 ∨ t₀ + 1 < 2 * Real.sqrt 2)
    (hpot : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
      -Real.log t
        + A * (antideriv (2 * Real.sqrt 2 - t) - antideriv (a - t))
        + B * (antideriv (2 * Real.sqrt 2 - t) - antideriv (b - t))
        + C * (-Real.log (2 * Real.sqrt 2 - t)) < 0) :
    False := by
  let c : ℝ := t₀ - 1
  let d : ℝ := 2 * Real.sqrt 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith [sqrt_two_lo]
  have hcd : c < d := by dsimp only [c, d]; linarith [two_sqrt_two_lo]
  have hΦ_smono : StrictMono Φ := fun s₁ s₂ hlt => by
    have := hΦ_exp s₁ s₂ hlt.le; linarith
  have hΦ_mono : Monotone Φ := hΦ_smono.monotone
  have hΦ_ge : ∀ s : ℝ, c ≤ s → s ≤ Φ s := fun s hs => by
    have := hΦ_exp c s hs; rw [hΦ_c] at this; linarith
  have hs_le_r : ∀ (i : Fin n) (s : ℝ), Φ s ≤ r i → s ≤ r i := by
    intro i s hs
    rcases le_or_gt c s with hcs | hsc
    · exact (hΦ_ge s hcs).trans hs
    · exact hsc.le.trans (hr i).1
  -- Key point s₀(i) := sSup {s | Φ s ≤ r i}
  let s₀ : Fin n → ℝ := fun i => sSup {s : ℝ | Φ s ≤ r i}
  have hs₀_bdd : ∀ i, BddAbove {s : ℝ | Φ s ≤ r i} := fun i =>
    ⟨r i, fun s hs => hs_le_r i s hs⟩
  have hs₀_ne : ∀ i, ({s : ℝ | Φ s ≤ r i}).Nonempty := fun i =>
    ⟨c, by change Φ (t₀ - 1) ≤ r i; rw [hΦ_c]; exact (hr i).1⟩
  have hs₀_mem : ∀ i, s₀ i ∈ Icc c (t₀ + 1) := fun i =>
    ⟨le_csSup (hs₀_bdd i) (by change Φ (t₀ - 1) ≤ r i; rw [hΦ_c]; exact (hr i).1),
      (csSup_le (hs₀_ne i) (fun s hs => hs_le_r i s hs)).trans (hr i).2⟩
  have hs₀_le_r : ∀ i, s₀ i ≤ r i := fun i =>
    csSup_le (hs₀_ne i) (fun s hs => hs_le_r i s hs)
  have hs₀_dist : ∀ (i : Fin n) (s : ℝ), |s₀ i - s| ≤ |r i - Φ s| := by
    intro i s
    rcases lt_trichotomy s (s₀ i) with hlt | rfl | hgt
    · have hle : s₀ i - s ≤ r i - Φ s := by
        by_contra h
        push Not at h
        let ε : ℝ := (s₀ i - s - (r i - Φ s)) / 2
        have hε : 0 < ε := by dsimp only [ε]; linarith
        have hm : max s (s₀ i - ε) < s₀ i := max_lt hlt (by linarith)
        obtain ⟨u, hu_mem, hmu⟩ := exists_lt_of_lt_csSup (hs₀_ne i) hm
        have hsu : s < u := lt_of_le_of_lt (le_max_left _ _) hmu
        have hu_lo : s₀ i - ε < u := lt_of_le_of_lt (le_max_right _ _) hmu
        have hexp := hΦ_exp s u hsu.le
        have hΦu : Φ u ≤ r i := hu_mem
        dsimp only [ε] at hu_lo
        linarith
      rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (by linarith)]
      exact hle
    · simp
    · have hle : s - s₀ i ≤ Φ s - r i := by
        by_contra h
        push Not at h
        have hrΦs : r i < Φ s := by
          by_contra hle'
          push Not at hle'
          exact not_le_of_gt hgt (le_csSup (hs₀_bdd i) hle')
        let ε : ℝ := (s - s₀ i - (Φ s - r i)) / 2
        have hε : 0 < ε := by dsimp only [ε]; linarith only [h]
        let u : ℝ := s₀ i + ε
        have hu_lt : u < s := by dsimp only [u, ε]; linarith only [hgt, hrΦs]
        have hr_lt : r i < Φ u := by
          by_contra hle'
          push Not at hle'
          have : u ≤ s₀ i := le_csSup (hs₀_bdd i) hle'
          dsimp only [u] at this; linarith only [this, hε]
        have hexp := hΦ_exp u s hu_lt.le
        dsimp only [u, ε] at hexp hr_lt
        linarith only [hexp, hr_lt, h]
      rw [abs_of_neg (sub_neg.mpr hgt), abs_of_neg (by linarith)]
      linarith
  -- Helper: interval integrability, nonnegativity of sum, and upper bound for any u ∈ (c, d]
  have hint_helper : ∀ (u : ℝ), c < u → u ≤ d →
      (∀ i : Fin n, IntervalIntegrable (fun s => -Real.log |r i - Φ s|) volume u d) ∧
      (0 ≤ ∑ i : Fin n, ∫ s in u..d, (-Real.log |r i - Φ s|)) ∧
      (∀ i : Fin n, ∫ s in u..d, (-Real.log |r i - Φ s|) ≤
        antideriv (d - s₀ i) - antideriv (u - s₀ i)) := by
    intro u hu_lo hu_hi
    have hint_phi : ∀ i : Fin n,
        IntervalIntegrable (fun s => -Real.log |r i - Φ s|) volume u d := by
      intro i
      let K : ℝ := |r i| + max |Φ u| |Φ d| + 1
      have hK1 : 1 ≤ K := by dsimp only [K]; linarith [abs_nonneg (r i), le_max_left |Φ u| |Φ d|, abs_nonneg (Φ u)]
      have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
      have hmeas_log : Measurable Real.log :=
        measurable_of_continuousOn_compl_singleton (0 : ℝ) Real.continuousOn_log
      have hmeas : Measurable (fun s => -Real.log |r i - Φ s|) :=
        (hmeas_log.comp ((measurable_const.sub hΦ_mono.measurable).abs)).neg
      have hdom_int : IntervalIntegrable (fun s => Real.log K + ‖-Real.log |s₀ i - s|‖) volume u d :=
        intervalIntegrable_const.add (intervalIntegrable_neg_log_abs_sub u d (s₀ i)).norm
      have hae_ne : ∀ᵐ s ∂volume, s ≠ s₀ i := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ s₀ i} = {s₀ i} := by ext s; simp
        rw [this]; simp
      refine hdom_int.mono_fun' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_ne] with s hs hne
      rw [uIoc_of_le hu_hi] at hs
      have hΦ_lo : Φ u ≤ Φ s := hΦ_mono hs.1.le
      have hΦ_hi : Φ s ≤ Φ d := hΦ_mono hs.2
      have hΦ_abs : |Φ s| ≤ max |Φ u| |Φ d| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Φ u), le_max_left |Φ u| |Φ d|]
        · linarith [le_abs_self (Φ d), le_max_right |Φ u| |Φ d|]
      have hdist_le : |r i - Φ s| ≤ K := by
        dsimp only [K]
        calc |r i - Φ s| ≤ |r i| + |Φ s| := abs_sub _ _
          _ ≤ |r i| + max |Φ u| |Φ d| + 1 := by linarith
      have hs0_pos : 0 < |s₀ i - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hdist_ge : |s₀ i - s| ≤ |r i - Φ s| := hs₀_dist i s
      have hdist_pos : 0 < |r i - Φ s| := lt_of_lt_of_le hs0_pos hdist_ge
      have hlog_lo : Real.log |s₀ i - s| ≤ Real.log |r i - Φ s| :=
        Real.log_le_log hs0_pos hdist_ge
      have hlog_hi : Real.log |r i - Φ s| ≤ Real.log K :=
        Real.log_le_log hdist_pos hdist_le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [abs_nonneg (-Real.log |s₀ i - s|)],
        by linarith [le_abs_self (-Real.log |s₀ i - s|)]⟩
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∫ s in u..d, (-Real.log |r i - Φ s|) := by
      rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_phi i)]
      refine intervalIntegral.integral_nonneg_of_ae_restrict hu_hi ?_
      have hae_each : ∀ i : Fin n, ∀ᵐ s ∂volume, Φ s ≠ r i := by
        intro i
        rw [ae_iff]
        have hsub : ({s : ℝ | ¬ Φ s ≠ r i}).Subsingleton := by
          intro x hx y hy
          simp only [Set.mem_ofPred_eq, not_not] at hx hy
          exact hΦ_smono.injective (hx.trans hy.symm)
        exact hsub.countable.measure_zero volume
      have hae_all : ∀ᵐ s ∂volume, ∀ i : Fin n, Φ s ≠ r i := Filter.eventually_all.mpr hae_each
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_all] with s hs hne
      have hs_Ioc : s ∈ Ioc c d := ⟨hu_lo.trans_le hs.1, hs.2⟩
      have hprod_le : (∏ i : Fin n, |Φ s - r i|) ≤ 1 := hΦ_F s hs_Ioc
      have hne_abs : ∀ i ∈ (Finset.univ : Finset (Fin n)), |Φ s - r i| ≠ 0 :=
        fun i _ => abs_ne_zero.mpr (sub_ne_zero.mpr (hne i))
      have hprod_pos : 0 < ∏ i : Fin n, |Φ s - r i| :=
        Finset.prod_pos (fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hne i)))
      have hsum_eq : (∑ i : Fin n, -Real.log |r i - Φ s|) =
          -Real.log (∏ i : Fin n, |Φ s - r i|) := by
        rw [Real.log_prod hne_abs, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_sub_comm]
      rw [hsum_eq]
      exact neg_nonneg.mpr (Real.log_nonpos hprod_pos.le hprod_le)
    have hle_antideriv : ∀ i : Fin n,
        ∫ s in u..d, (-Real.log |r i - Φ s|) ≤ antideriv (d - s₀ i) - antideriv (u - s₀ i) := by
      intro i
      rw [← integral_neg_log_abs_sub u d (s₀ i)]
      refine intervalIntegral.integral_mono_ae hu_hi (hint_phi i)
        (intervalIntegrable_neg_log_abs_sub u d (s₀ i)) ?_
      have hae_ne : ∀ᵐ s ∂volume, s ≠ s₀ i := by
        rw [ae_iff]
        have : {s : ℝ | ¬ s ≠ s₀ i} = {s₀ i} := by ext s; simp
        rw [this]; simp
      filter_upwards [hae_ne] with s hne
      have hs0_pos : 0 < |s₀ i - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      exact neg_le_neg (Real.log_le_log hs0_pos (hs₀_dist i s))
    exact ⟨hint_phi, hsum_nonneg, hle_antideriv⟩
  obtain ⟨_, hA_nonneg, hA_ub⟩ := hint_helper a ha_lo ha_hi
  obtain ⟨_, hB_nonneg, hB_ub⟩ := hint_helper b hb_lo hb_hi
  -- Term 0 is strictly positive
  have hTerm0_pos : 0 < ∑ i : Fin n, (-Real.log (r i)) := by
    have hri_pos : ∀ i : Fin n, 0 < r i := fun i => hc_pos.trans_le (hr i).1
    have hsum_eq : (∑ i : Fin n, -Real.log (r i)) = -Real.log (∏ i : Fin n, |r i|) := by
      rw [Real.log_prod (fun i _ => (abs_pos.mpr (hri_pos i).ne').ne'), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_pos (hri_pos i)]
    rw [hsum_eq]
    have hprod_pos : 0 < ∏ i : Fin n, |r i| :=
      Finset.prod_pos fun i _ => abs_pos.mpr (hri_pos i).ne'
    exact neg_pos.mpr (Real.log_neg hprod_pos h0)
  -- Term C is nonnegative
  have hTermC_nonneg : 0 ≤ C * ∑ i : Fin n, (-Real.log |Φ d - r i|) := by
    rcases hC_sep with rfl | hsep
    · simp
    · have hpos_each : ∀ i : Fin n, 0 < Φ d - r i := fun i => by
        have h1 : r i ≤ t₀ + 1 := (hr i).2
        have h2 : d ≤ Φ d := hΦ_ge d hcd.le
        linarith
      have hsum_eq : (∑ i : Fin n, -Real.log |Φ d - r i|) =
          -Real.log (∏ i : Fin n, |Φ d - r i|) := by
        rw [Real.log_prod (fun i _ => (abs_pos.mpr (hpos_each i).ne').ne'),
          ← Finset.sum_neg_distrib]
      rw [hsum_eq]
      have hprod_pos : 0 < ∏ i : Fin n, |Φ d - r i| :=
        Finset.prod_pos fun i _ => abs_pos.mpr (hpos_each i).ne'
      have hprod_le : (∏ i : Fin n, |Φ d - r i|) ≤ 1 := hΦ_F d ⟨hcd, le_rfl⟩
      exact mul_nonneg hC (neg_nonneg.mpr (Real.log_nonpos hprod_pos.le hprod_le))
  -- Total dual sum is strictly positive
  let term : Fin n → ℝ := fun i =>
    -Real.log (r i)
      + A * (∫ s in a..d, (-Real.log |r i - Φ s|))
      + B * (∫ s in b..d, (-Real.log |r i - Φ s|))
      + C * (-Real.log |Φ d - r i|)
  have hTotal_pos : 0 < ∑ i : Fin n, term i := by
    have hsplit : ∑ i : Fin n, term i =
        (∑ i : Fin n, (-Real.log (r i)))
        + A * (∑ i : Fin n, ∫ s in a..d, (-Real.log |r i - Φ s|))
        + B * (∑ i : Fin n, ∫ s in b..d, (-Real.log |r i - Φ s|))
        + C * (∑ i : Fin n, (-Real.log |Φ d - r i|)) := by
      dsimp only [term]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have h1 : 0 ≤ A * ∑ i : Fin n, ∫ s in a..d, (-Real.log |r i - Φ s|) := mul_nonneg hA hA_nonneg
    have h2 : 0 ≤ B * ∑ i : Fin n, ∫ s in b..d, (-Real.log |r i - Φ s|) := mul_nonneg hB hB_nonneg
    linarith
  -- Yet each term i is strictly negative!
  have hEach_neg : ∀ i : Fin n, term i < 0 := by
    intro i
    have hs0_pos : 0 < s₀ i := hc_pos.trans_le (hs₀_mem i).1
    have h0_le : -Real.log (r i) ≤ -Real.log (s₀ i) :=
      neg_le_neg (Real.log_le_log hs0_pos (hs₀_le_r i))
    have hA_le : A * (∫ s in a..d, (-Real.log |r i - Φ s|)) ≤
        A * (antideriv (d - s₀ i) - antideriv (a - s₀ i)) :=
      mul_le_mul_of_nonneg_left (hA_ub i) hA
    have hB_le : B * (∫ s in b..d, (-Real.log |r i - Φ s|)) ≤
        B * (antideriv (d - s₀ i) - antideriv (b - s₀ i)) :=
      mul_le_mul_of_nonneg_left (hB_ub i) hB
    have hC_le : C * (-Real.log |Φ d - r i|) ≤ C * (-Real.log (d - s₀ i)) := by
      rcases hC_sep with rfl | hsep
      · simp
      · have hds0 : 0 < d - s₀ i := by linarith [(hs₀_mem i).2]
        have hdist : d - s₀ i ≤ |Φ d - r i| := by
          have := hs₀_dist i d
          rw [abs_of_neg (by linarith : s₀ i - d < 0), abs_sub_comm] at this
          linarith
        exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hds0 hdist)) hC
    have hlt := hpot (s₀ i) (hs₀_mem i)
    dsimp only [term]
    linarith
  have hTotal_neg : ∑ i : Fin n, term i < 0 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hEach_neg i)
    simpa using this
  linarith

/-- Normalized root contradiction: if `r : Fin n → ℝ` (`n > 0`) lies in `[t₀ - 1, t₀ + 1]`
with `t₀ > √2`, `∏ |r_i| < 1`, and `volume ({x | ∏ |x - r_i| < 1} ∩ [0, ∞)) > 2√2`,
then we reach a contradiction. -/
private lemma normalized_roots_contradiction
    {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} {t₀ : ℝ}
    (ht₀_lo : Real.sqrt 2 < t₀)
    (hr : ∀ i, r i ∈ Icc (t₀ - 1) (t₀ + 1))
    (h0 : (∏ i : Fin n, |r i|) < 1)
    (hvol : ENNReal.ofReal (2 * Real.sqrt 2) <
      volume ({x : ℝ | (∏ i : Fin n, |x - r i|) < 1} ∩ Ici 0)) :
    False := by
  let E : Set ℝ := {x : ℝ | (∏ i : Fin n, |x - r i|) < 1}
  let P : ℝ → ℝ := fun x => ∏ i : Fin n, |x - r i|
  let c : ℝ := t₀ - 1
  let d : ℝ := 2 * Real.sqrt 2
  -- First, 0 ∈ E forces t₀ < 2
  have ht₀_hi : t₀ < 2 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ∏ i : Fin n, |r i| := finset_one_le_prod Finset.univ fun i _ => by
      have hri : 1 ≤ r i := by linarith [(hr i).1]
      rw [abs_of_nonneg (by linarith)]; exact hri
    linarith
  have hc_pos : 0 < c := by dsimp only [c]; linarith [sqrt_two_lo]
  have hcd : c < d := by dsimp only [c, d]; linarith [two_sqrt_two_lo]
  -- E is bounded above by t₀ + 2
  have hE_ub : ∀ x ∈ E, x < t₀ + 2 := by
    intro x hx
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ∏ i : Fin n, |x - r i| := finset_one_le_prod Finset.univ fun i _ => by
      have hdiff : 1 ≤ x - r i := by linarith [(hr i).2]
      rw [abs_of_nonneg (by linarith)]; exact hdiff
    exact not_lt_of_ge h1 hx
  -- volume (E ∩ Ici c) > ENNReal.ofReal (d - c)
  have hvol_c : ENNReal.ofReal (d - c) < volume (E ∩ Ici c) := by
    have hsub : E ∩ Ici 0 ⊆ (E ∩ Ico 0 c) ∪ (E ∩ Ici c) := by
      intro x ⟨hxE, hx0⟩
      rcases lt_or_ge x c with hxc | hcx
      · exact Or.inl ⟨hxE, hx0, hxc⟩
      · exact Or.inr ⟨hxE, hcx⟩
    have h1 : volume (E ∩ Ici 0) ≤ ENNReal.ofReal c + volume (E ∩ Ici c) := by
      calc volume (E ∩ Ici 0)
          ≤ volume ((E ∩ Ico 0 c) ∪ (E ∩ Ici c)) := measure_mono hsub
        _ ≤ volume (E ∩ Ico 0 c) + volume (E ∩ Ici c) := measure_union_le _ _
        _ ≤ volume (Ico (0 : ℝ) c) + volume (E ∩ Ici c) :=
          add_le_add (measure_mono inter_subset_right) le_rfl
        _ = ENNReal.ofReal c + volume (E ∩ Ici c) := by rw [Real.volume_Ico, sub_zero]
    have hd_split : ENNReal.ofReal d = ENNReal.ofReal c + ENNReal.ofReal (d - c) := by
      rw [← ENNReal.ofReal_add hc_pos.le (sub_nonneg.mpr hcd.le), add_sub_cancel]
    have hlt : ENNReal.ofReal c + ENNReal.ofReal (d - c) <
        ENNReal.ofReal c + volume (E ∩ Ici c) := by
      calc ENNReal.ofReal c + ENNReal.ofReal (d - c)
          = ENNReal.ofReal d := hd_split.symm
        _ < volume (E ∩ Ici 0) := hvol
        _ ≤ ENNReal.ofReal c + volume (E ∩ Ici c) := h1
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt
  -- Cumulative measure g(y) := (volume (E ∩ Ioc c y)).toReal
  let g : ℝ → ℝ := fun y => (volume (E ∩ Ioc c y)).toReal
  have hfin : ∀ y : ℝ, volume (E ∩ Ioc c y) ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hgc : g c = 0 := by simp [g]
  have hg_top : d - c < g (t₀ + 2) := by
    have hsub : E ∩ Ici c ⊆ (E ∩ Ioc c (t₀ + 2)) ∪ {c} := by
      intro x ⟨hxE, hxc⟩
      rcases eq_or_lt_of_le hxc with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hxE, hlt, (hE_ub x hxE).le⟩
    have hle : volume (E ∩ Ici c) ≤ volume (E ∩ Ioc c (t₀ + 2)) := by
      calc volume (E ∩ Ici c)
          ≤ volume ((E ∩ Ioc c (t₀ + 2)) ∪ {c}) := measure_mono hsub
        _ ≤ volume (E ∩ Ioc c (t₀ + 2)) + volume ({c} : Set ℝ) := measure_union_le _ _
        _ = volume (E ∩ Ioc c (t₀ + 2)) := by simp
    have hlt : ENNReal.ofReal (d - c) < volume (E ∩ Ioc c (t₀ + 2)) := lt_of_lt_of_le hvol_c hle
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hfin (t₀ + 2))).mpr hlt
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)] at this
  have hg_lip : ∀ y₁ y₂, c ≤ y₁ → y₁ ≤ y₂ → g y₂ - g y₁ ≤ y₂ - y₁ := by
    intro y₁ y₂ hcy₁ hy₁₂
    have hsub : E ∩ Ioc c y₂ ⊆ (E ∩ Ioc c y₁) ∪ (E ∩ Ioc y₁ y₂) := by
      intro x ⟨hxE, hxc, hxy₂⟩
      rcases le_or_gt x y₁ with hle | hgt
      · exact Or.inl ⟨hxE, hxc, hle⟩
      · exact Or.inr ⟨hxE, hgt, hxy₂⟩
    have h1 : volume (E ∩ Ioc c y₂) ≤ volume (E ∩ Ioc c y₁) + ENNReal.ofReal (y₂ - y₁) := by
      calc volume (E ∩ Ioc c y₂)
          ≤ volume ((E ∩ Ioc c y₁) ∪ (E ∩ Ioc y₁ y₂)) := measure_mono hsub
        _ ≤ volume (E ∩ Ioc c y₁) + volume (E ∩ Ioc y₁ y₂) := measure_union_le _ _
        _ ≤ volume (E ∩ Ioc c y₁) + volume (Ioc y₁ y₂) :=
          add_le_add le_rfl (measure_mono inter_subset_right)
        _ = volume (E ∩ Ioc c y₁) + ENNReal.ofReal (y₂ - y₁) := by rw [Real.volume_Ioc]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin y₁, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin y₁) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy₁₂)] at h2
    dsimp only [g]; linarith
  -- Generalized inverse φ on [c, d]
  let S : ℝ → Set ℝ := fun s => {y : ℝ | c ≤ y ∧ s - c ≤ g y}
  let φ : ℝ → ℝ := fun s => sInf (S s)
  have hS_ne : ∀ s ∈ Icc c d, (S s).Nonempty := fun s hs =>
    ⟨t₀ + 2, by dsimp only [c]; linarith, by linarith [hs.2]⟩
  have hS_bdd : ∀ s : ℝ, BddBelow (S s) := fun _ => ⟨c, fun _ hy => hy.1⟩
  have hφ_ge_c : ∀ s ∈ Icc c d, c ≤ φ s := fun s hs =>
    le_csInf (hS_ne s hs) (fun _ hy => hy.1)
  have hφ_g : ∀ s ∈ Icc c d, g (φ s) = s - c := by
    intro s hs
    have h1 : s - c ≤ g (φ s) := by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (s - c - g (φ s)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt (hS_ne s hs) (show φ s < φ s + ε by linarith)
      have hφy : φ s ≤ y := csInf_le (hS_bdd s) hy_mem
      have hlip := hg_lip (φ s) y (hφ_ge_c s hs) hφy
      have := hy_mem.2
      dsimp only [ε] at hy_lt
      linarith
    have h2 : g (φ s) ≤ s - c := by
      by_contra hlt
      push Not at hlt
      have hφ_gt : c < φ s := by
        rcases eq_or_lt_of_le (hφ_ge_c s hs) with heq | hlt'
        · rw [← heq, hgc] at hlt; linarith [hs.1]
        · exact hlt'
      let δ : ℝ := min ((φ s - c) / 2) ((g (φ s) - (s - c)) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let y' : ℝ := φ s - δ
      have hcy' : c ≤ y' := by dsimp only [y', δ]; linarith [min_le_left ((φ s - c) / 2) ((g (φ s) - (s - c)) / 2)]
      have hlip := hg_lip y' (φ s) hcy' (by dsimp only [y']; linarith)
      have hy'_mem : y' ∈ S s :=
        ⟨hcy', by dsimp only [y', δ] at hlip ⊢; linarith [min_le_right ((φ s - c) / 2) ((g (φ s) - (s - c)) / 2)]⟩
      have : φ s ≤ y' := csInf_le (hS_bdd s) hy'_mem
      dsimp only [y'] at this; linarith
    exact le_antisymm h2 h1
  have hφ_c : φ c = c := by
    refine le_antisymm (csInf_le (hS_bdd c) ⟨le_rfl, by simp [hgc]⟩) (hφ_ge_c c ⟨le_rfl, hcd.le⟩)
  have hφ_exp : ∀ s₁ s₂, c ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ d → s₂ - s₁ ≤ φ s₂ - φ s₁ := by
    intro s₁ s₂ hcs₁ hs₁₂ hs₂d
    have hs₁ : s₁ ∈ Icc c d := ⟨hcs₁, hs₁₂.trans hs₂d⟩
    have hs₂ : s₂ ∈ Icc c d := ⟨hcs₁.trans hs₁₂, hs₂d⟩
    have hφ_le : φ s₁ ≤ φ s₂ :=
      csInf_le (hS_bdd s₁) ⟨hφ_ge_c s₂ hs₂, by rw [hφ_g s₂ hs₂]; linarith⟩
    have hlip := hg_lip (φ s₁) (φ s₂) (hφ_ge_c s₁ hs₁) hφ_le
    rw [hφ_g s₁ hs₁, hφ_g s₂ hs₂] at hlip
    linarith
  have hφ_F : ∀ s ∈ Ioc c d, P (φ s) ≤ 1 := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hs_cc : s ∈ Icc c d := ⟨hs.1.le, hs.2⟩
    have hφ_gt : c < φ s := by
      rcases eq_or_lt_of_le (hφ_ge_c s hs_cc) with heq | hlt
      · have := hφ_g s hs_cc; rw [← heq, hgc] at this; linarith [hs.1]
      · exact hlt
    have hP_cont : Continuous P :=
      continuous_finsetProd _ fun i _ => (continuous_id.sub continuous_const).abs
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt (P (φ s) - 1) (by linarith)
    let δ' : ℝ := min (δ / 2) ((φ s - c) / 2)
    have hδ' : 0 < δ' := lt_min (by linarith) (by linarith)
    let y' : ℝ := φ s - δ'
    have hcy' : c ≤ y' := by dsimp only [y', δ']; linarith [min_le_right (δ / 2) ((φ s - c) / 2)]
    have hset_eq : E ∩ Ioc c (φ s) = E ∩ Ioc c y' := by
      ext x
      constructor
      · rintro ⟨hxE, hxc, hxφ⟩
        refine ⟨hxE, hxc, ?_⟩
        by_contra hxgt
        push Not at hxgt
        have hdist : dist x (φ s) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          dsimp only [y', δ'] at hxgt
          linarith [min_le_left (δ / 2) ((φ s - c) / 2)]
        have hP_near := hδ hdist
        rw [Real.dist_eq] at hP_near
        have hP_gt1 : 1 < P x := by linarith [(abs_lt.mp hP_near).1]
        exact not_lt_of_ge hP_gt1.le hxE
      · rintro ⟨hxE, hxc, hxy'⟩
        exact ⟨hxE, hxc, hxy'.trans (by dsimp only [y']; linarith)⟩
    have hgy' : g y' = s - c := by
      dsimp only [g]
      rw [← hset_eq]
      exact hφ_g s hs_cc
    have : φ s ≤ y' := csInf_le (hS_bdd s) ⟨hcy', hgy'.ge⟩
    dsimp only [y'] at this; linarith
  -- Extend φ to all of ℝ
  let Φ : ℝ → ℝ := fun s => if s < c then s else if s ≤ d then φ s else φ d + (s - d)
  have hΦ_c : Φ c = c := by simp [Φ, hcd.le, hφ_c]
  have hΦ_on : ∀ s ∈ Icc c d, Φ s = φ s := fun s hs => by
    simp [Φ, not_lt.mpr hs.1, hs.2]
  have hΦ_exp : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ - s₁ ≤ Φ s₂ - Φ s₁ := by
    intro s₁ s₂ hle
    by_cases h1 : s₁ < c
    · by_cases h2 : s₂ < c
      · simp [Φ, h1, h2]
      · push Not at h2
        by_cases h2d : s₂ ≤ d
        · simp only [Φ, h1, ↓reduceIte, not_lt.mpr h2, h2d]
          have := hφ_exp c s₂ le_rfl h2 h2d
          rw [hφ_c] at this; linarith
        · push Not at h2d
          simp only [Φ, h1, ↓reduceIte, not_lt.mpr h2, not_le.mpr h2d]
          have := hφ_exp c d le_rfl hcd.le le_rfl
          rw [hφ_c] at this; linarith
    · push Not at h1
      have h2 : ¬ s₂ < c := not_lt.mpr (h1.trans hle)
      by_cases h1d : s₁ ≤ d
      · by_cases h2d : s₂ ≤ d
        · simp only [Φ, not_lt.mpr h1, ↓reduceIte, h1d, h2, h2d]
          exact hφ_exp s₁ s₂ h1 hle h2d
        · push Not at h2d
          simp only [Φ, not_lt.mpr h1, ↓reduceIte, h1d, h2, not_le.mpr h2d]
          have := hφ_exp s₁ d h1 h1d le_rfl
          linarith
      · push Not at h1d
        have h2d : ¬ s₂ ≤ d := not_le.mpr (h1d.trans_le hle)
        simp only [Φ, not_lt.mpr h1, ↓reduceIte, not_le.mpr h1d, h2, h2d]
        linarith
  have hΦ_F : ∀ s ∈ Ioc c d, P (Φ s) ≤ 1 := fun s hs => by
    rw [hΦ_on s ⟨hs.1.le, hs.2⟩]
    exact hφ_F s hs
  -- Dispatch to Case 1, Case 2, or Case 3
  rcases le_or_gt t₀ (7 / 4 : ℝ) with h1 | h1
  · -- Case 1: √2 < t₀ ≤ 7/4
    obtain ⟨C, hC_pos, hpot⟩ := case1_potential ht₀_lo h1
    exact duality_contradiction hn ht₀_lo ht₀_hi hr h0 hΦ_exp hΦ_c hΦ_F
      0 0 C d d le_rfl le_rfl hC_pos.le hcd le_rfl hcd le_rfl
      (Or.inr (by linarith [two_sqrt_two_lo]))
      (fun t ht => by simpa using hpot t ht)
  · rcases le_or_gt (9 / 5 : ℝ) t₀ with h2 | h2
    · -- Case 2: 9/5 ≤ t₀ < 2
      exact duality_contradiction hn ht₀_lo ht₀_hi hr h0 hΦ_exp hΦ_c hΦ_F
        (723 / 1000) 0 0 (2269 / 1000) d
        (by norm_num) le_rfl le_rfl
        (by linarith) (by linarith [two_sqrt_two_lo])
        hcd le_rfl (Or.inl rfl)
        (fun t ht => by
          have ht' : (4 / 5 : ℝ) ≤ t := by linarith [ht.1]
          simpa using case2_potential ht')
    · -- Case 3: 7/4 < t₀ < 9/5
      exact duality_contradiction hn ht₀_lo ht₀_hi hr h0 hΦ_exp hΦ_c hΦ_F
        (1 / 5) (11 / 50) (31 / 200) (33 / 20) (48 / 25)
        (by norm_num) (by norm_num) (by norm_num)
        (by linarith) (by linarith [two_sqrt_two_lo])
        (by linarith) (by linarith [two_sqrt_two_lo])
        (Or.inr (by linarith [two_sqrt_two_lo]))
        (fun t ht => case3_potential (by linarith [ht.1]) (by linarith [ht.2]))

/-! ### Section 5: Reduction from Polynomials and Main Theorem -/

private lemma list_prod_eq_fin_prod {α : Type*} [CommMonoid α] (L : List ℝ) (g : ℝ → α) :
    (L.map g).prod = ∏ i : Fin L.length, g L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (t.length + 1) => g (a :: t)[i])).symm

private lemma roots_sublevel_upperBound {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, r i ∈ Icc (-1 : ℝ) 1) :
    volume {x : ℝ | (∏ i : Fin n, |x - r i|) < 1} ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
  by_contra hlt
  push Not at hlt
  let E : Set ℝ := {x : ℝ | (∏ i : Fin n, |x - r i|) < 1}
  change ENNReal.ofReal (2 * Real.sqrt 2) < volume E at hlt
  have hE_sub : E ⊆ Ioo (-2 : ℝ) 2 := by
    intro x hx
    constructor
    · by_contra hle
      push Not at hle
      have h1 : (1 : ℝ) ≤ ∏ i : Fin n, |x - r i| := finset_one_le_prod Finset.univ fun i _ => by
        have hdiff : x - r i ≤ -1 := by linarith [(hr i).1]
        rw [abs_of_nonpos (by linarith)]; linarith
      exact not_lt_of_ge h1 hx
    · by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ≤ ∏ i : Fin n, |x - r i| := finset_one_le_prod Finset.univ fun i _ => by
        have hdiff : 1 ≤ x - r i := by linarith [(hr i).2]
        rw [abs_of_nonneg (by linarith)]; exact hdiff
      exact not_lt_of_ge h1 hx
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hE_sub)
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hlt
    exact not_lt_zero hlt
  have hE_bddBelow : BddBelow E := ⟨-2, fun x hx => (hE_sub hx).1.le⟩
  have hE_bddAbove : BddAbove E := ⟨2, fun x hx => (hE_sub hx).2.le⟩
  let m₁ : ℝ := sInf E
  let m₂ : ℝ := sSup E
  have htoReal : 2 * Real.sqrt 2 < (volume E).toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hE_fin).mpr hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  let δ : ℝ := ((volume E).toReal - 2 * Real.sqrt 2) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M_lo, hM_lo_mem, hM_lo_lt⟩ := exists_lt_of_csInf_lt hE_ne (show m₁ < m₁ + δ by linarith)
  obtain ⟨M_hi, hM_hi_mem, hM_hi_gt⟩ := exists_lt_of_lt_csSup hE_ne (show m₂ - δ < m₂ by linarith)
  have hvol_Icc : ENNReal.ofReal (2 * Real.sqrt 2) < volume (E ∩ Icc M_lo M_hi) := by
    have hcov : E ⊆ (E ∩ Icc M_lo M_hi) ∪ Ico m₁ M_lo ∪ Ioc M_hi m₂ := by
      intro x hx
      have hx1 : m₁ ≤ x := csInf_le hE_bddBelow hx
      have hx2 : x ≤ m₂ := le_csSup hE_bddAbove hx
      rcases lt_or_ge x M_lo with hxm | hmx
      · exact Or.inl (Or.inr ⟨hx1, hxm⟩)
      · rcases lt_or_ge M_hi x with hpx | hxp
        · exact Or.inr ⟨hpx, hx2⟩
        · exact Or.inl (Or.inl ⟨hx, hmx, hxp⟩)
    have hfin_Icc : volume (E ∩ Icc M_lo M_hi) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
    have hbound : volume E ≤ volume (E ∩ Icc M_lo M_hi) + ENNReal.ofReal δ + ENNReal.ofReal δ := by
      calc volume E
          ≤ volume ((E ∩ Icc M_lo M_hi) ∪ Ico m₁ M_lo ∪ Ioc M_hi m₂) := measure_mono hcov
        _ ≤ volume ((E ∩ Icc M_lo M_hi) ∪ Ico m₁ M_lo) + volume (Ioc M_hi m₂) := measure_union_le _ _
        _ ≤ volume (E ∩ Icc M_lo M_hi) + volume (Ico m₁ M_lo) + volume (Ioc M_hi m₂) :=
          add_le_add (measure_union_le _ _) le_rfl
        _ = volume (E ∩ Icc M_lo M_hi) + ENNReal.ofReal (M_lo - m₁) + ENNReal.ofReal (m₂ - M_hi) := by
          rw [Real.volume_Ico, Real.volume_Ioc]
        _ ≤ volume (E ∩ Icc M_lo M_hi) + ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
            (ENNReal.ofReal_le_ofReal (by linarith))
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin_Icc, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩)
      hbound
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_Icc, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfin_Icc ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hto
    have hreal_lt : 2 * Real.sqrt 2 < (volume (E ∩ Icc M_lo M_hi)).toReal := by dsimp only [δ] at hto; linarith
    refine (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin_Icc).mp ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact hreal_lt
  have hM_diff : 2 * Real.sqrt 2 < M_hi - M_lo := by
    have hle : volume (E ∩ Icc M_lo M_hi) ≤ ENNReal.ofReal (M_hi - M_lo) := by
      calc volume (E ∩ Icc M_lo M_hi) ≤ volume (Icc M_lo M_hi) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (M_hi - M_lo) := Real.volume_Icc
    have hlt' : ENNReal.ofReal (2 * Real.sqrt 2) < ENNReal.ofReal (M_hi - M_lo) :=
      lt_of_lt_of_le hvol_Icc hle
    by_contra hle'
    push Not at hle'
    exact not_le_of_gt hlt' (ENNReal.ofReal_le_ofReal hle')
  -- By pigeonhole, either -M_lo > √2 or M_hi > √2
  rcases lt_or_ge (Real.sqrt 2) (-M_lo) with hneg | hpos
  · -- Translate by -M_lo: x ↦ x - M_lo, roots r' i = r i - M_lo, t₀ = -M_lo
    let r' : Fin n → ℝ := fun i => r i - M_lo
    have h0' : (∏ i : Fin n, |r' i|) < 1 := by
      have : (∏ i : Fin n, |r' i|) = ∏ i : Fin n, |M_lo - r i| :=
        Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
      rw [this]; exact hM_lo_mem
    have hvol' : ENNReal.ofReal (2 * Real.sqrt 2) <
        volume ({x : ℝ | (∏ i : Fin n, |x - r' i|) < 1} ∩ Ici 0) := by
      have hpre : volume ((fun x => M_lo + x) ⁻¹' (E ∩ Icc M_lo M_hi)) = volume (E ∩ Icc M_lo M_hi) :=
        MeasureTheory.measure_preimage_add volume M_lo (E ∩ Icc M_lo M_hi)
      have hsub : (fun x => M_lo + x) ⁻¹' (E ∩ Icc M_lo M_hi) ⊆
          {x : ℝ | (∏ i : Fin n, |x - r' i|) < 1} ∩ Ici 0 := by
        rintro x ⟨hxE, hx1, _⟩
        dsimp only at hxE hx1
        refine ⟨?_, Set.mem_Ici.mpr (by linarith only [hx1])⟩
        show (∏ i : Fin n, |x - r' i|) < 1
        have heq : (∏ i : Fin n, |x - r' i|) = ∏ i : Fin n, |(M_lo + x) - r i| :=
          Finset.prod_congr rfl fun i _ => by dsimp only [r']; congr 1; ring
        rw [heq]; exact hxE
      exact lt_of_lt_of_le hvol_Icc (hpre ▸ measure_mono hsub)
    exact normalized_roots_contradiction hn hneg
      (fun i => ⟨by dsimp only [r']; linarith [(hr i).1], by dsimp only [r']; linarith [(hr i).2]⟩)
      h0' hvol'
  · -- Reflect and translate: x ↦ M_hi - x, roots r' i = M_hi - r i, t₀ = M_hi
    have hM_hi_gt_sqrt2 : Real.sqrt 2 < M_hi := by linarith
    let r' : Fin n → ℝ := fun i => M_hi - r i
    have h0' : (∏ i : Fin n, |r' i|) < 1 := hM_hi_mem
    have hvol' : ENNReal.ofReal (2 * Real.sqrt 2) <
        volume ({x : ℝ | (∏ i : Fin n, |x - r' i|) < 1} ∩ Ici 0) := by
      let S : Set ℝ := E ∩ Icc M_lo M_hi
      let T : Set ℝ := (fun x : ℝ => M_hi - x) ⁻¹' S
      have hS_meas : MeasurableSet S := by
        have hP_cont : Continuous (fun x : ℝ => ∏ i : Fin n, |x - r i|) :=
          continuous_finsetProd _ fun i _ => (continuous_id.sub continuous_const).abs
        exact (isOpen_lt hP_cont continuous_const).measurableSet.inter measurableSet_Icc
      have hT_meas : MeasurableSet T :=
        hS_meas.preimage (measurable_const.sub measurable_id)
      have hS_fin : volume S ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
      have hT_sub_Icc : T ⊆ Icc 0 (M_hi - M_lo) := by
        rintro x ⟨_, hx1, hx2⟩
        dsimp only at hx1 hx2
        exact ⟨by linarith, by linarith⟩
      have hT_fin : volume T ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono hT_sub_Icc)
      have hT_Ioc : volume (T ∩ Ioc 0 (M_hi - M_lo)) = volume T := by
        apply le_antisymm (measure_mono inter_subset_left)
        have hcov : T ⊆ (T ∩ Ioc 0 (M_hi - M_lo)) ∪ {0} := by
          intro x hx
          have hmem := hT_sub_Icc hx
          rcases eq_or_lt_of_le hmem.1 with heq | hlt0
          · exact Or.inr heq.symm
          · exact Or.inl ⟨hx, hlt0, hmem.2⟩
        calc volume T ≤ volume ((T ∩ Ioc 0 (M_hi - M_lo)) ∪ {0}) := measure_mono hcov
          _ ≤ volume (T ∩ Ioc 0 (M_hi - M_lo)) + volume ({0} : Set ℝ) := measure_union_le _ _
          _ = volume (T ∩ Ioc 0 (M_hi - M_lo)) := by simp
      have hS_Ioc : volume (S ∩ Ioc M_lo M_hi) = volume S := by
        apply le_antisymm (measure_mono inter_subset_left)
        have hcov : S ⊆ (S ∩ Ioc M_lo M_hi) ∪ {M_lo} := by
          intro x hx
          rcases eq_or_lt_of_le hx.2.1 with heq | hlt0
          · exact Or.inr heq.symm
          · exact Or.inl ⟨hx, hlt0, hx.2.2⟩
        calc volume S ≤ volume ((S ∩ Ioc M_lo M_hi) ∪ {M_lo}) := measure_mono hcov
          _ ≤ volume (S ∩ Ioc M_lo M_hi) + volume ({M_lo} : Set ℝ) := measure_union_le _ _
          _ = volume (S ∩ Ioc M_lo M_hi) := by simp
      have h_int_eq : (∫ x in (0 : ℝ)..(M_hi - M_lo), T.indicator (fun _ => (1 : ℝ)) x) =
          ∫ x in M_lo..M_hi, S.indicator (fun _ => (1 : ℝ)) x := by
        have hfun : ∀ x, T.indicator (fun _ => (1 : ℝ)) x =
            S.indicator (fun _ => (1 : ℝ)) (M_hi - x) := fun x => by
          by_cases hx : M_hi - x ∈ S <;> simp [T, hx]
        simp_rw [hfun]
        rw [intervalIntegral.integral_comp_sub_left (S.indicator (fun _ => (1 : ℝ))) M_hi]
        simp
      have hI_T : (∫ x in (0 : ℝ)..(M_hi - M_lo), T.indicator (fun _ => (1 : ℝ)) x) =
          (volume T).toReal := by
        rw [intervalIntegral.integral_of_le (by linarith [hM_diff, sqrt_two_lo]),
          MeasureTheory.integral_indicator hT_meas, Measure.restrict_restrict hT_meas,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hT_Ioc]
      have hI_S : (∫ x in M_lo..M_hi, S.indicator (fun _ => (1 : ℝ)) x) = (volume S).toReal := by
        rw [intervalIntegral.integral_of_le (by linarith [hM_diff, sqrt_two_lo]),
          MeasureTheory.integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hS_Ioc]
      have hpre : volume T = volume S :=
        (ENNReal.toReal_eq_toReal_iff' hT_fin hS_fin).mp (by rw [← hI_T, ← hI_S, h_int_eq])
      have hsub : T ⊆ {x : ℝ | (∏ i : Fin n, |x - r' i|) < 1} ∩ Ici 0 := by
        rintro x ⟨hxE, _, hx2⟩
        dsimp only at hxE hx2
        refine ⟨?_, Set.mem_Ici.mpr (by linarith only [hx2])⟩
        show (∏ i : Fin n, |x - r' i|) < 1
        have heq : (∏ i : Fin n, |x - r' i|) = ∏ i : Fin n, |(M_hi - x) - r i| :=
          Finset.prod_congr rfl fun i _ => by
            dsimp only [r']
            rw [← abs_neg (x - (M_hi - r i))]
            congr 1; ring
        rw [heq]; exact hxE
      exact lt_of_lt_of_le hvol_Icc (hpre ▸ measure_mono hsub)
    exact normalized_roots_contradiction hn hM_hi_gt_sqrt2
      (fun i => ⟨by dsimp only [r']; linarith [(hr i).2], by dsimp only [r']; linarith [(hr i).1]⟩)
      h0' hvol'

private lemma poly_sublevel_upperBound (f : Polynomial ℝ) (hf_monic : f.Monic)
    (hf_roots : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree) :
    volume {x : ℝ | |f.eval x| < 1} ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
  by_cases hdeg : f.natDegree = 0
  · have hf1 : f = 1 := by
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [← hdeg, hf_monic.coeff_natDegree, map_one] at hc
      exact hc
    subst hf1
    have hempty : {x : ℝ | |(1 : Polynomial ℝ).eval x| < 1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
    exact zero_le
  · have hn : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg
    have hle : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card ≤ f.roots.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    have hcard : f.roots.card = f.natDegree :=
      le_antisymm f.card_roots' (hf_roots ▸ hle)
    have hfilt : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1) = f.roots :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
    have hmem : ∀ a ∈ f.roots, a ∈ Set.Icc (-1 : ℝ) 1 :=
      Multiset.filter_eq_self.mp hfilt
    have hsplit : (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod = f :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf_monic hcard
    obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
    have hL_eq : f.roots = (L : Multiset ℝ) := hL.symm
    have hL_len : L.length = f.natDegree := by
      rw [← Multiset.coe_card, ← hL_eq, hcard]
    let r : Fin L.length → ℝ := fun i => L[i]
    have hr_mem : ∀ i : Fin L.length, r i ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
      hmem L[i] (by rw [hL_eq, Multiset.mem_coe]; exact List.getElem_mem i.2)
    have heval : ∀ x : ℝ, |f.eval x| = ∏ i : Fin L.length, |x - r i| := by
      intro x
      rw [← hsplit, Polynomial.eval_multiset_prod, Multiset.map_map, hL_eq]
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Multiset.map_coe, Multiset.prod_coe]
      rw [list_prod_eq_fin_prod L (fun a => x - a), Finset.abs_prod]
    simp_rw [heval]
    exact roots_sublevel_upperBound (hL_len ▸ hn) r hr_mem

private lemma quadratic_extremizer_volume :
    volume {x : ℝ | |x ^ 2 - 1| < 1} = ENNReal.ofReal (2 * Real.sqrt 2) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let I : Set ℝ := Ioo (-Real.sqrt 2) (Real.sqrt 2)
  have hupper : {x : ℝ | |x ^ 2 - 1| < 1} ⊆ I := by
    intro x (hx : |x ^ 2 - 1| < 1)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    exact ⟨by nlinarith [sq_nonneg (x + Real.sqrt 2)], by nlinarith [sq_nonneg (x - Real.sqrt 2)]⟩
  have hlower : I \ {0} ⊆ {x : ℝ | |x ^ 2 - 1| < 1} := by
    rintro x ⟨⟨hlo, hhi⟩, hne⟩
    have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hne
    have hlt : x ^ 2 < 2 := by nlinarith only [hsq, mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)]
    show |x ^ 2 - 1| < 1
    rw [abs_lt]
    exact ⟨by linarith only [hpos], by linarith only [hlt]⟩
  have hI : volume I = ENNReal.ofReal (2 * Real.sqrt 2) := by
    rw [Real.volume_Ioo]; congr 1; ring
  apply le_antisymm
  · exact (measure_mono hupper).trans_eq hI
  · have h : volume (I \ {0}) ≤ volume {x : ℝ | |x ^ 2 - 1| < 1} := measure_mono hlower
    rwa [measure_sdiff_null (by simp), hI] at h

private lemma ofReal_two_sqrt_two_eq :
    ENNReal.ofReal (2 * Real.sqrt 2) = (2 * 2 ^ (1 / 2 : ℝ) : ℝ≥0∞) := by
  rw [ENNReal.ofReal_mul zero_le_two, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by norm_num)]
  norm_num

open Polynomial in
/-- The supremum of `|{x ∈ ℝ : |f x| < 1}|` over all monic polynomials `f` such that
all of its roots are real and contained in `[-1, 1]` is `2 * 2 ^ (1 / 2)`. -/
theorem erdos_1038.parts.ii : 2 * 2 ^ (1 / 2 : ℝ) =
    ⨆ f : {f : Polynomial ℝ // f.Monic ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x | |f.1.eval x| < 1} := by
  apply le_antisymm
  · have hroots : (X ^ 2 - C 1 : ℝ[X]).roots = {-1, 1} := nthRoots_two_one
    refine le_iSup_of_le ⟨X ^ 2 - C 1, monic_X_pow_sub_C 1 two_ne_zero, ?_⟩ ?_
    · rw [hroots, natDegree_X_pow_sub_C]
      norm_num [Multiset.filter_singleton]
    · simp only [eval_sub, eval_pow, eval_X, eval_C]
      rw [quadratic_extremizer_volume, ofReal_two_sqrt_two_eq]
  · refine iSup_le fun f => ?_
    rw [← ofReal_two_sqrt_two_eq]
    exact poly_sublevel_upperBound f.1 f.2.1 f.2.2

end Erdos1038
