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
   and rational Padé-type lower/upper bounds `logLo3Poly`, `logHi2Poly` around `1` combined with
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

/-- Mean-value monotonicity: a function with nonnegative derivative on `(p, q)` satisfies `F p ≤ F q`. -/
lemma le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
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

/-- Convexity endpoint maximum: if `F'' ≥ 0` on `(p, q)`, then `F x ≤ max (F p) (F q)` on `[p, q]`. -/
lemma le_max_of_hasDerivAt_second_nonneg {F F' F'' : ℝ → ℝ} {p q : ℝ}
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

/-- Concavity endpoint minimum: if `F'' ≤ 0` on `(p, q)`, then `min (F p) (F q) ≤ F x` on `[p, q]`. -/
lemma min_le_of_hasDerivAt_second_nonpos {F F' F'' : ℝ → ℝ} {p q : ℝ}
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

/-- Finite sum of continuous functions on `t` is continuous on `t`. -/
lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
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

/-- Finite sum rule for `HasDerivAt`. -/
lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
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

/-- 1-Lipschitz bound for `Real.cos`: `|cos a - cos b| ≤ |a - b|`. -/
lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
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

/-- Jordan's inequality on `[0, π / 2]`: `(2 / π) * u ≤ sin u`. -/
lemma jordan_sin_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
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

/-- Symmetric Jordan inequality on `[-π / 2, π / 2]`: `(2 / π) * |u| ≤ |sin u|`. -/
lemma jordan_abs_sin {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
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

/-- For any positive integer `d` and angle `θ ∈ [0, π]`, `d * θ` lies in `[i * π, (i + 1) * π]`
for some `i < d`. -/
lemma exists_nat_mul_pi_bracket {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ∃ i : ℕ, i < d ∧ (i : ℝ) * Real.pi ≤ (d : ℝ) * θ ∧
      (d : ℝ) * θ ≤ ((i : ℝ) + 1) * Real.pi := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (d : ℝ) * θ / Real.pi
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hd_pos.le hθ0) Real.pi_pos.le
  have hud : u ≤ (d : ℝ) := by
    dsimp only [u]
    rw [div_le_iff₀ Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hθpi hd_pos.le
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

/-- Shifting a cosine argument by an odd half-multiple `(2 i + 1) π / 2` turns `|cos α|` into
`|sin (α - (2 i + 1) π / 2)|`. -/
lemma abs_cos_eq_abs_sin_midpoint_shift (i : ℕ) (α : ℝ) :
    |Real.cos α| = |Real.sin (α - (2 * (i : ℝ) + 1) * Real.pi / 2)| := by
  set δ : ℝ := α - (2 * (i : ℝ) + 1) * Real.pi / 2
  have hsplit : α = (δ + (i : ℝ) * Real.pi) + Real.pi / 2 := by
    dsimp only [δ]; ring
  rw [hsplit, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, zero_sub, mul_one, abs_neg, Real.sin_add,
    (sin_cos_nat_mul_pi i).1, mul_zero, add_zero, abs_mul,
    (sin_cos_nat_mul_pi i).2, mul_one]

/-- A real number outside the symmetric open interval `(a - Δ, a + Δ)` is at distance at least `Δ`
from `a`. -/
lemma abs_sub_ge_of_not_mem_Ioo {x a Δ : ℝ} (hnot : x ∉ Ioo (a - Δ) (a + Δ)) :
    Δ ≤ |x - a| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  exact hnot ⟨by linarith only [h1], by linarith only [h2]⟩

/-- Hyperbolic-cosine reciprocal identity: for `y ≥ 1`, `(y + √(y² - 1))⁻¹ = y - √(y² - 1)`. -/
lemma inv_add_sqrt_sq_sub_one {y : ℝ} (hy1 : 1 ≤ y) :
    (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
  have hy2 : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hy2
  apply inv_eq_of_mul_eq_one_right
  calc (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1))
      = y ^ 2 - Real.sqrt (y ^ 2 - 1) ^ 2 := by ring
    _ = y ^ 2 - (y ^ 2 - 1) := by rw [hsq]
    _ = 1 := by ring

private noncomputable def posRat (n d : ℕ) : ℝ := (n : ℝ) / (d : ℝ)

private noncomputable def negRat (n d : ℕ) : ℝ := -((n : ℝ) / (d : ℝ))

private lemma posRat_div_1e6 (n : ℕ) : posRat n 1000000 = (n : ℝ) / 1000000 := by
  unfold posRat; norm_num

private lemma negRat_div_1e6 (n : ℕ) : negRat n 1000000 = -((n : ℝ) / 1000000) := by
  unfold negRat; norm_num

private lemma negRat_le_negRat {n1 d1 n2 d2 : ℕ} (h : 0 < d1 ∧ 0 < d2 ∧ n2 * d1 ≤ n1 * d2) :
    negRat n1 d1 ≤ negRat n2 d2 := by
  have hd1 : (0 : ℝ) < (d1 : ℝ) := Nat.cast_pos.mpr h.1
  have hd2 : (0 : ℝ) < (d2 : ℝ) := Nat.cast_pos.mpr h.2.1
  have hmul : (n2 : ℝ) * (d1 : ℝ) ≤ (n1 : ℝ) * (d2 : ℝ) := by exact_mod_cast h.2.2
  have hdiv : (n2 : ℝ) / (d2 : ℝ) ≤ (n1 : ℝ) / (d1 : ℝ) :=
    (div_le_div_iff₀ hd2 hd1).mpr hmul
  unfold negRat
  linarith only [hdiv]

/-- Degree-5 odd Taylor lower approximant for `log ((1 + y) / (1 - y))`. -/
noncomputable def logLo3Poly (y : ℝ) : ℝ :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5)

/-- Rational upper approximant for `log ((1 + y) / (1 - y))` on `[0, 1)`. -/
noncomputable def logHi2Poly (y : ℝ) : ℝ :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / (5 * (1 - y ^ 2)))

/-- Derivative of `t ↦ log ((1 + t) / (1 - t))` on `(-1, 1)`. -/
lemma hasDerivAt_log_one_add_div_one_sub {y : ℝ} (hy0 : -1 < y) (hy1 : y < 1) :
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

/-- Certified lower bound `logLo3Poly y ≤ log ((1 + y) / (1 - y))` for `y ∈ [0, 1)`. -/
lemma logLo3Poly_le_log {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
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

/-- Certified upper bound `log ((1 + y) / (1 - y)) ≤ logHi2Poly y` for `y ∈ [0, 1)`. -/
lemma log_le_logHi2Poly {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤ logHi2Poly y := by
  let F : ℝ → ℝ := fun t => logHi2Poly t - Real.log ((1 + t) / (1 - t))
  let F' : ℝ → ℝ := fun t => 4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2)
  have hhd : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt F (F' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
    have ht0 : -1 < t := by linarith [ht.1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    have h1 := hasDerivAt_log_one_add_div_one_sub ht0 ht1
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1; ring
    have hden_d : HasDerivAt (fun s : ℝ => 5 * (1 - s ^ 2)) (-10 * t) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul 5) using 1
      ring
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / (5 * (1 - s ^ 2)))
        ((5 * t ^ 4 * (5 * (1 - t ^ 2)) - t ^ 5 * (-10 * t)) / (5 * (1 - t ^ 2)) ^ 2) t :=
      (hasDerivAt_pow 5 t).div hden_d (mul_ne_zero (by norm_num) hden)
    have h2 : HasDerivAt logHi2Poly
        (2 * (1 + t ^ 2 +
          (5 * t ^ 4 * (5 * (1 - t ^ 2)) - t ^ 5 * (-10 * t)) / (5 * (1 - t ^ 2)) ^ 2)) t := by
      unfold logHi2Poly
      have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      exact ((hp1.add hp3).add hp5).const_mul 2
    dsimp only [F, F']
    rw [show 4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2) =
        2 * (1 + t ^ 2 +
          (5 * t ^ 4 * (5 * (1 - t ^ 2)) - t ^ 5 * (-10 * t)) / (5 * (1 - t ^ 2)) ^ 2) -
        2 / (1 - t ^ 2) by
      field_simp [hden]; ring]
    exact h2.sub h1
  have hF0 : F 0 = 0 := by simp [F, logHi2Poly]
  have hle : F 0 ≤ F y := le_of_hasDerivAt_nonneg hy0
    (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hhd t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht => by
      dsimp only [F']
      positivity)
  linarith

private lemma logLo3Poly_ge_nat (p q m : ℕ) (hq : p < q)
    (hm : m * (15 * q ^ 5) ≤ 1000000 * (2 * p * (15 * q ^ 4 + 5 * p ^ 2 * q ^ 2 + 3 * p ^ 4))) :
    (m : ℝ) / 1000000 ≤ logLo3Poly ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : (m : ℝ) * (15 * (q : ℝ) ^ 5) ≤
      1000000 * (2 * (p : ℝ) *
        (15 * (q : ℝ) ^ 4 + 5 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2 + 3 * (p : ℝ) ^ 4)) := by
    have ht := Nat.cast_le (α := ℝ).mpr hm
    push_cast at ht
    exact ht
  have hpoly : logLo3Poly ((p : ℝ) / (q : ℝ)) =
      2 * (p : ℝ) * (15 * (q : ℝ) ^ 4 + 5 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2 + 3 * (p : ℝ) ^ 4) /
        (15 * (q : ℝ) ^ 5) := by
    unfold logLo3Poly
    field_simp [hq0.ne']
    ring
  rw [hpoly,
    div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) (mul_pos (by norm_num : (0 : ℝ) < 15) (pow_pos hq0 5))]
  linarith only [hmR]

private lemma logHi2Poly_le_nat (p q m : ℕ) (hq : p < q)
    (hm : 1000000 * (30 * p * q ^ 4) + m * (15 * p ^ 2 * q ^ 3) ≤
      m * (15 * q ^ 5) + 1000000 * (20 * p ^ 3 * q ^ 2 + 4 * p ^ 5)) :
    logHi2Poly ((p : ℝ) / (q : ℝ)) ≤ (m : ℝ) / 1000000 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hdiff : (0 : ℝ) < (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by nlinarith
  have h1my : (0 : ℝ) < 1 - ((p : ℝ) / (q : ℝ)) ^ 2 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 hq0.ne')]
    exact div_pos hdiff (pow_pos hq0 2)
  have hmR : 1000000 * (30 * (p : ℝ) * (q : ℝ) ^ 4) + (m : ℝ) * (15 * (p : ℝ) ^ 2 * (q : ℝ) ^ 3) ≤
      (m : ℝ) * (15 * (q : ℝ) ^ 5) +
        1000000 * (20 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 + 4 * (p : ℝ) ^ 5) := by
    have ht := Nat.cast_le (α := ℝ).mpr hm
    push_cast at ht
    exact ht
  have hpoly : logHi2Poly ((p : ℝ) / (q : ℝ)) =
      (30 * (p : ℝ) * (q : ℝ) ^ 4 - 20 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 - 4 * (p : ℝ) ^ 5) /
        (15 * (q : ℝ) ^ 3 * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2)) := by
    unfold logHi2Poly
    field_simp [hq0.ne', hdiff.ne', h1my.ne']
    ring
  rw [hpoly,
    div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 15) (pow_pos hq0 3)) hdiff)
      (by norm_num : (0 : ℝ) < 1000000)]
  have hrew : (m : ℝ) * (15 * (q : ℝ) ^ 3 * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2)) -
      (30 * (p : ℝ) * (q : ℝ) ^ 4 - 20 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 - 4 * (p : ℝ) ^ 5) * 1000000 =
      ((m : ℝ) * (15 * (q : ℝ) ^ 5) +
        1000000 * (20 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 + 4 * (p : ℝ) ^ 5)) -
      (1000000 * (30 * (p : ℝ) * (q : ℝ) ^ 4) + (m : ℝ) * (15 * (p : ℝ) ^ 2 * (q : ℝ) ^ 3)) := by
    ring
  linarith only [hrew, hmR]

private lemma log_ge_of_y_lo {z : ℝ} {p q m : ℕ} (hq : p < q)
    (hz : ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) ≤ z)
    (hm : m * (15 * q ^ 5) ≤ 1000000 * (2 * p * (15 * q ^ 4 + 5 * p ^ 2 * q ^ 2 + 3 * p ^ 4))) :
    (m : ℝ) / 1000000 ≤ Real.log z := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have hy0 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg p) hq0.le
  have hy1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hq0).mpr hpq
  have hfrac : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) := by
    field_simp [hq0.ne', (sub_pos.mpr hpq).ne']
  have hpos : 0 < ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) :=
    div_pos (by linarith [Nat.cast_nonneg (α := ℝ) p]) (sub_pos.mpr hpq)
  calc (m : ℝ) / 1000000
      ≤ logLo3Poly ((p : ℝ) / (q : ℝ)) := logLo3Poly_ge_nat p q m hq hm
    _ ≤ Real.log ((1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ))) := logLo3Poly_le_log hy0 hy1
    _ = Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) := by rw [hfrac]
    _ ≤ Real.log z := Real.log_le_log hpos hz

private lemma log_le_of_y_hi {z : ℝ} {p q m : ℕ} (hq : p < q) (hz0 : 0 < z)
    (hz : z ≤ ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)))
    (hm : 1000000 * (30 * p * q ^ 4) + m * (15 * p ^ 2 * q ^ 3) ≤
      m * (15 * q ^ 5) + 1000000 * (20 * p ^ 3 * q ^ 2 + 4 * p ^ 5)) :
    Real.log z ≤ (m : ℝ) / 1000000 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have hy0 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg p) hq0.le
  have hy1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hq0).mpr hpq
  have hfrac : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) := by
    field_simp [hq0.ne', (sub_pos.mpr hpq).ne']
  calc Real.log z
      ≤ Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) := Real.log_le_log hz0 hz
    _ = Real.log ((1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ))) := by rw [hfrac]
    _ ≤ logHi2Poly ((p : ℝ) / (q : ℝ)) := log_le_logHi2Poly hy0 hy1
    _ ≤ (m : ℝ) / 1000000 := logHi2Poly_le_nat p q m hq hm

private lemma log_two_eq_decomp :
    Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
  rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

private lemma log_two_lo : (693146 / 1000000 : ℝ) ≤ Real.log 2 := by
  rw [log_two_eq_decomp]
  have h1 := logLo3Poly_le_log (show (0 : ℝ) ≤ 1 / 7 by norm_num) (show (1 / 7 : ℝ) < 1 by norm_num)
  have h2 := logLo3Poly_le_log (show (0 : ℝ) ≤ 1 / 17 by norm_num) (show (1 / 17 : ℝ) < 1 by norm_num)
  rw [show (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 by norm_num] at h1
  rw [show (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 by norm_num] at h2
  unfold logLo3Poly at h1 h2
  norm_num at h1 h2
  linarith only [h1, h2]

private lemma log_two_hi : Real.log 2 ≤ (693148 / 1000000 : ℝ) := by
  rw [log_two_eq_decomp]
  have h1 := log_le_logHi2Poly (show (0 : ℝ) ≤ 1 / 7 by norm_num) (show (1 / 7 : ℝ) < 1 by norm_num)
  have h2 := log_le_logHi2Poly (show (0 : ℝ) ≤ 1 / 17 by norm_num) (show (1 / 17 : ℝ) < 1 by norm_num)
  rw [show (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 by norm_num] at h1
  rw [show (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 by norm_num] at h2
  unfold logHi2Poly at h1 h2
  norm_num at h1 h2
  linarith only [h1, h2]

private lemma log_div_ge_pos_lo (zn zd k p q m B : ℕ)
    (h : 0 < zn ∧ 0 < zd ∧ p < q ∧
      (q + p) * zd * 2 ^ k + zn * p ≤ zn * q ∧
      m * (15 * q ^ 5) ≤ 1000000 * (2 * p * (15 * q ^ 4 + 5 * p ^ 2 * q ^ 2 + 3 * p ^ 4)) ∧
      B ≤ m + k * 693146) :
    posRat B 1000000 ≤ Real.log (posRat zn zd) := by
  obtain ⟨hzn, hzd, hq, hz, hm, hB⟩ := h
  have hznR : (0 : ℝ) < (zn : ℝ) := Nat.cast_pos.mpr hzn
  have hzdR : (0 : ℝ) < (zd : ℝ) := Nat.cast_pos.mpr hzd
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < posRat zn zd := div_pos hznR hzdR
  have hzR : ((q : ℝ) + (p : ℝ)) * (zd : ℝ) * (2 : ℝ) ^ k + (zn : ℝ) * (p : ℝ) ≤
      (zn : ℝ) * (q : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hz; push_cast at ht; exact ht
  have hz_div : ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) ≤ posRat zn zd / (2 : ℝ) ^ k := by
    unfold posRat
    rw [div_div, div_le_div_iff₀ (sub_pos.mpr hpq) (mul_pos hzdR h2k)]
    have h1 : ((q : ℝ) + (p : ℝ)) * ((zd : ℝ) * (2 : ℝ) ^ k) =
        ((q : ℝ) + (p : ℝ)) * (zd : ℝ) * (2 : ℝ) ^ k := by ring
    have h2 : (zn : ℝ) * ((q : ℝ) - (p : ℝ)) = (zn : ℝ) * (q : ℝ) - (zn : ℝ) * (p : ℝ) := by ring
    linarith only [hzR, h1, h2]
  have hlog1 : (m : ℝ) / 1000000 ≤ Real.log (posRat zn zd / (2 : ℝ) ^ k) :=
    log_ge_of_y_lo hq hz_div hm
  have hlog_eq : Real.log (posRat zn zd) =
      Real.log (posRat zn zd / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hx.ne' h2k.ne', Real.log_pow]
    ring
  have h2 : (k : ℝ) * (693146 / 1000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  have hBR : (B : ℝ) ≤ (m : ℝ) + (k : ℝ) * 693146 := by
    have ht := Nat.cast_le (α := ℝ).mpr hB; push_cast at ht; exact ht
  rw [posRat_div_1e6]
  linarith only [hlog_eq, hlog1, h2, hBR]

private lemma log_div_ge_pos_hi (zn zd k p q m B : ℕ)
    (h : 0 < zn ∧ 0 < zd ∧ p < q ∧
      2 ^ k * zd * q ≤ (q + p) * zn + 2 ^ k * zd * p ∧
      1000000 * (30 * p * q ^ 4) + m * (15 * p ^ 2 * q ^ 3) ≤
        m * (15 * q ^ 5) + 1000000 * (20 * p ^ 3 * q ^ 2 + 4 * p ^ 5) ∧
      B + m ≤ k * 693146) :
    posRat B 1000000 ≤ Real.log (posRat zn zd) := by
  obtain ⟨hzn, hzd, hq, hz, hm, hB⟩ := h
  have hznR : (0 : ℝ) < (zn : ℝ) := Nat.cast_pos.mpr hzn
  have hzdR : (0 : ℝ) < (zd : ℝ) := Nat.cast_pos.mpr hzd
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < posRat zn zd := div_pos hznR hzdR
  have hzR : (2 : ℝ) ^ k * (zd : ℝ) * (q : ℝ) ≤
      ((q : ℝ) + (p : ℝ)) * (zn : ℝ) + (2 : ℝ) ^ k * (zd : ℝ) * (p : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hz; push_cast at ht; exact ht
  have hz_div : (2 : ℝ) ^ k / posRat zn zd ≤ ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) := by
    unfold posRat
    rw [div_div_eq_mul_div, div_le_div_iff₀ hznR (sub_pos.mpr hpq)]
    have h1 : (2 : ℝ) ^ k * (zd : ℝ) * ((q : ℝ) - (p : ℝ)) =
        (2 : ℝ) ^ k * (zd : ℝ) * (q : ℝ) - (2 : ℝ) ^ k * (zd : ℝ) * (p : ℝ) := by ring
    linarith only [hzR, h1]
  have hlog1 : Real.log ((2 : ℝ) ^ k / posRat zn zd) ≤ (m : ℝ) / 1000000 :=
    log_le_of_y_hi hq (div_pos h2k hx) hz_div hm
  have hlog_eq : Real.log (posRat zn zd) =
      (k : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ k / posRat zn zd) := by
    rw [Real.log_div h2k.ne' hx.ne', Real.log_pow]
    ring
  have h2 : (k : ℝ) * (693146 / 1000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lo (Nat.cast_nonneg k)
  have hBR : (B : ℝ) + (m : ℝ) ≤ (k : ℝ) * 693146 := by
    have ht := Nat.cast_le (α := ℝ).mpr hB; push_cast at ht; exact ht
  rw [posRat_div_1e6]
  linarith only [hlog_eq, hlog1, h2, hBR]

private lemma log_div_ge_neg_lo (zn zd k p q m B : ℕ)
    (h : 0 < zn ∧ 0 < zd ∧ p < q ∧
      (q + p) * zd + zn * 2 ^ k * p ≤ zn * 2 ^ k * q ∧
      m * (15 * q ^ 5) ≤ 1000000 * (2 * p * (15 * q ^ 4 + 5 * p ^ 2 * q ^ 2 + 3 * p ^ 4)) ∧
      k * 693148 ≤ B + m) :
    negRat B 1000000 ≤ Real.log (posRat zn zd) := by
  obtain ⟨hzn, hzd, hq, hz, hm, hB⟩ := h
  have hznR : (0 : ℝ) < (zn : ℝ) := Nat.cast_pos.mpr hzn
  have hzdR : (0 : ℝ) < (zd : ℝ) := Nat.cast_pos.mpr hzd
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < posRat zn zd := div_pos hznR hzdR
  have hzR : ((q : ℝ) + (p : ℝ)) * (zd : ℝ) + (zn : ℝ) * (2 : ℝ) ^ k * (p : ℝ) ≤
      (zn : ℝ) * (2 : ℝ) ^ k * (q : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hz; push_cast at ht; exact ht
  have hz_div : ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) ≤ posRat zn zd * (2 : ℝ) ^ k := by
    unfold posRat
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sub_pos.mpr hpq) hzdR]
    have h1 : (zn : ℝ) * (2 : ℝ) ^ k * ((q : ℝ) - (p : ℝ)) =
        (zn : ℝ) * (2 : ℝ) ^ k * (q : ℝ) - (zn : ℝ) * (2 : ℝ) ^ k * (p : ℝ) := by ring
    linarith only [hzR, h1]
  have hlog1 : (m : ℝ) / 1000000 ≤ Real.log (posRat zn zd * (2 : ℝ) ^ k) :=
    log_ge_of_y_lo hq hz_div hm
  have hlog_eq : Real.log (posRat zn zd) =
      Real.log (posRat zn zd * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx.ne' h2k.ne', Real.log_pow]
    ring
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693148 / 1000000 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  have hBR : (k : ℝ) * 693148 ≤ (B : ℝ) + (m : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hB; push_cast at ht; exact ht
  rw [negRat_div_1e6]
  linarith only [hlog_eq, hlog1, h2, hBR]

private lemma log_div_ge_neg_hi (zn zd k p q m B : ℕ)
    (h : 0 < zn ∧ 0 < zd ∧ p < q ∧
      zd * q ≤ (q + p) * zn * 2 ^ k + zd * p ∧
      1000000 * (30 * p * q ^ 4) + m * (15 * p ^ 2 * q ^ 3) ≤
        m * (15 * q ^ 5) + 1000000 * (20 * p ^ 3 * q ^ 2 + 4 * p ^ 5) ∧
      k * 693148 + m ≤ B) :
    negRat B 1000000 ≤ Real.log (posRat zn zd) := by
  obtain ⟨hzn, hzd, hq, hz, hm, hB⟩ := h
  have hznR : (0 : ℝ) < (zn : ℝ) := Nat.cast_pos.mpr hzn
  have hzdR : (0 : ℝ) < (zd : ℝ) := Nat.cast_pos.mpr hzd
  have hpq : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx : 0 < posRat zn zd := div_pos hznR hzdR
  have hzR : (zd : ℝ) * (q : ℝ) ≤
      ((q : ℝ) + (p : ℝ)) * (zn : ℝ) * (2 : ℝ) ^ k + (zd : ℝ) * (p : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hz; push_cast at ht; exact ht
  have hz_div : 1 / (posRat zn zd * (2 : ℝ) ^ k) ≤ ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) := by
    have hsimp : 1 / (posRat zn zd * (2 : ℝ) ^ k) = (zd : ℝ) / ((zn : ℝ) * (2 : ℝ) ^ k) := by
      unfold posRat
      field_simp [hznR.ne', hzdR.ne', h2k.ne']
    rw [hsimp, div_le_div_iff₀ (mul_pos hznR h2k) (sub_pos.mpr hpq)]
    have h1 : (zd : ℝ) * ((q : ℝ) - (p : ℝ)) = (zd : ℝ) * (q : ℝ) - (zd : ℝ) * (p : ℝ) := by ring
    have h2 : ((q : ℝ) + (p : ℝ)) * ((zn : ℝ) * (2 : ℝ) ^ k) =
        ((q : ℝ) + (p : ℝ)) * (zn : ℝ) * (2 : ℝ) ^ k := by ring
    linarith only [hzR, h1, h2]
  have hlog1 : Real.log (1 / (posRat zn zd * (2 : ℝ) ^ k)) ≤ (m : ℝ) / 1000000 :=
    log_le_of_y_hi hq (div_pos one_pos (mul_pos hx h2k)) hz_div hm
  have hlog_eq : Real.log (posRat zn zd) =
      -(k : ℝ) * Real.log 2 - Real.log (1 / (posRat zn zd * (2 : ℝ) ^ k)) := by
    rw [Real.log_div one_ne_zero (mul_ne_zero hx.ne' h2k.ne'), Real.log_one,
      Real.log_mul hx.ne' h2k.ne', Real.log_pow]
    ring
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693148 / 1000000 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_hi (Nat.cast_nonneg k)
  have hBR : (k : ℝ) * 693148 + (m : ℝ) ≤ (B : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hB; push_cast at ht; exact ht
  rw [negRat_div_1e6]
  linarith only [hlog_eq, hlog1, h2, hBR]

private lemma log_abs_negRat_sub_one_ge (xn xd an : ℕ) {b : ℝ}
    (h : 0 < xd ∧ xn + xd = an)
    (hlog : b ≤ Real.log (posRat an xd)) :
    b ≤ Real.log |negRat xn xd - 1| := by
  have hxdR : (0 : ℝ) < (xd : ℝ) := Nat.cast_pos.mpr h.1
  have hsum : (xn : ℝ) + (xd : ℝ) = (an : ℝ) := by exact_mod_cast h.2
  have hsub : negRat xn xd - 1 = -posRat an xd := by
    unfold negRat posRat
    field_simp [hxdR.ne']
    linarith only [hsum]
  have hpos : 0 ≤ posRat an xd := div_nonneg (Nat.cast_nonneg an) hxdR.le
  rwa [hsub, abs_neg, abs_of_nonneg hpos]

private lemma log_abs_posRat_sub_one_ge (xn xd an : ℕ) {b : ℝ}
    (h : 0 < xd ∧ xd + an = xn)
    (hlog : b ≤ Real.log (posRat an xd)) :
    b ≤ Real.log |posRat xn xd - 1| := by
  have hxdR : (0 : ℝ) < (xd : ℝ) := Nat.cast_pos.mpr h.1
  have hsum : (xd : ℝ) + (an : ℝ) = (xn : ℝ) := by exact_mod_cast h.2
  have hsub : posRat xn xd - 1 = posRat an xd := by
    unfold posRat
    field_simp [hxdR.ne']
    linarith only [hsum]
  have hpos : 0 ≤ posRat an xd := div_nonneg (Nat.cast_nonneg an) hxdR.le
  rwa [hsub, abs_of_nonneg hpos]

/-! ### Section 2: Monic Shifted Chebyshev Polynomials and Exact Bounds -/

/-- Shifted Chebyshev node `i` of degree `d` on `[-1, c]`. -/
noncomputable def chebRoot (c : ℝ) (d i : ℕ) : ℝ :=
  (c - 1) / 2 + (c + 1) / 2 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))

/-- Monic shifted Chebyshev polynomial of degree `d` on `[-1, c]` in factored root form. -/
noncomputable def monicCheb (c : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (chebRoot c d i))

/-- Three-term recurrence for the shifted Chebyshev polynomial on `[-1, c]`. -/
noncomputable def recCheb (c : ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X - Polynomial.C ((c - 1) / 2)
  | n + 2 => (Polynomial.X - Polynomial.C ((c - 1) / 2)) * recCheb c (n + 1) -
      Polynomial.C (((c + 1) / 4) ^ 2) * recCheb c n

/-- Logarithmic Chebyshev potential of `[-1, c]` evaluated at `x`. -/
noncomputable def chebPot (c x : ℝ) : ℝ :=
  if |x - (c - 1) / 2| ≤ (c + 1) / 2 then
    Real.log ((c + 1) / 4)
  else
    Real.log ((|x - (c - 1) / 2| + Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)) / 2)

/-- Exceptional `ε`-neighborhood around the `d` Chebyshev roots on `[-1, c]`. -/
noncomputable def badSet (c : ℝ) (d : ℕ) (ε : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range d,
    Ioo (chebRoot c d i - Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))
        (chebRoot c d i + Real.pi * ((c + 1) / 2) * ε / (2 * (d : ℝ)))

/-- Finite product of linear monic factors `∏ (X - C (r i))` is monic. -/
lemma prod_X_sub_C_monic {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic := by
  induction s using Finset.cons_induction with
  | empty => simp [Polynomial.monic_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons ha]
    exact (Polynomial.monic_X_sub_C (r a)).mul ih

/-- Degree of a finite product of linear factors `∏ (X - C (r i))` equals `s.card`. -/
lemma prod_X_sub_C_natDegree {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree = s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons ha, Finset.card_cons]
    have h1 : (Polynomial.X - Polynomial.C (r a)).Monic := Polynomial.monic_X_sub_C (r a)
    have h2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic := prod_X_sub_C_monic s r
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

/-- Root multiplicity count in `[-1, 1]` for a product of linear factors with roots in `[-1, 1]`. -/
lemma prod_X_sub_C_roots_card_Icc {ι : Type*} (s : Finset ι) (r : ι → ℝ)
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

/-- Every shifted Chebyshev root `chebRoot c d i` lies in `[-1, 1]` for `-1 < c ≤ 1`. -/
lemma chebRoot_mem_Icc {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) (d i : ℕ) :
    chebRoot c d i ∈ Icc (-1 : ℝ) 1 := by
  unfold chebRoot
  have hcos := Real.neg_one_le_cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))
  have hcos' := Real.cos_le_one ((2 * (i : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))
  have hR : 0 < (c + 1) / 2 := by linarith
  constructor <;> nlinarith

/-- The shifted monic Chebyshev polynomial `monicCheb c d` is monic. -/
lemma monicCheb_monic (c : ℝ) (d : ℕ) : (monicCheb c d).Monic :=
  prod_X_sub_C_monic (Finset.range d) (chebRoot c d)

/-- The shifted monic Chebyshev polynomial `monicCheb c d` has degree `d`. -/
lemma monicCheb_natDegree (c : ℝ) (d : ℕ) : (monicCheb c d).natDegree = d := by
  unfold monicCheb
  rw [prod_X_sub_C_natDegree, Finset.card_range]

/-- All `d` roots of `monicCheb c d` lie in `[-1, 1]` for `-1 < c ≤ 1`. -/
lemma monicCheb_roots_card_Icc {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) (d : ℕ) :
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

/-- Trigonometric evaluation of the shifted Chebyshev recurrence `recCheb`. -/
lemma recCheb_eval_cos (c : ℝ) :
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

/-- Hyperbolic/Joukowsky evaluation of the shifted Chebyshev recurrence `recCheb`. -/
lemma recCheb_eval_cosh (c : ℝ) :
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

/-- Equivalence of the factored root form `monicCheb` and the three-term recurrence `recCheb`. -/
lemma monicCheb_eq_recCheb {c : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d) :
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
  set s : ℝ := Real.sqrt (y ^ 2 - 1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set w : ℝ := y + s
  have hw1 : 1 ≤ w := by dsimp only [w]; linarith
  have hw_pos : 0 < w := by linarith
  have hwinv : w⁻¹ = y - s := inv_add_sqrt_sq_sub_one hy1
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

/-- Finite subadditivity of Lebesgue measure over a `Finset`-indexed union. -/
lemma volume_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ) :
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

/-- Measure upper bound on the exceptional root-neighborhood `badSet c d ε`. -/
lemma volume_badSet_le {c : ℝ} {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} :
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

/-- Lower bound on `|(monicCheb c d).eval x|` inside `[-1, c]` away from `badSet c d ε`. -/
lemma abs_eval_monicCheb_ge_inside {c x ε : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d)
    (hx : |x - (c - 1) / 2| ≤ (c + 1) / 2) (hnot : x ∉ badSet c d ε) :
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
  obtain ⟨i, hi_lt, hi_lo, hi_hi⟩ := exists_nat_mul_pi_bracket hd hθ0 hθpi
  set δ : ℝ := (d : ℝ) * θ - (2 * (i : ℝ) + 1) * Real.pi / 2
  have hδ_le : |δ| ≤ Real.pi / 2 := abs_le.mpr ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
  have hcos_eq_sin : |Real.cos ((d : ℝ) * θ)| = |Real.sin δ| :=
    abs_cos_eq_abs_sin_midpoint_shift i ((d : ℝ) * θ)
  set Δ : ℝ := Real.pi * R * ε / (2 * (d : ℝ))
  have hnot_i : x ∉ Ioo (chebRoot c d i - Δ) (chebRoot c d i + Δ) := by
    intro hx_in
    apply hnot
    unfold badSet
    exact Set.mem_biUnion (Finset.mem_range.mpr hi_lt) hx_in
  have hdist : Δ ≤ |x - chebRoot c d i| := abs_sub_ge_of_not_mem_Ioo hnot_i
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

/-- Global Chebyshev potential lower bound on `|(monicCheb c d).eval x|` outside `badSet c d ε`. -/
lemma abs_eval_monicCheb_ge {c x ε : ℝ} (hc : -1 < c) {d : ℕ} (hd : 1 ≤ d)
    (hε1 : ε ≤ 1 / 2) (hnot : x ∉ badSet c d ε) :
    2 * ε * Real.exp ((d : ℝ) * chebPot c x) ≤ |(monicCheb c d).eval x| := by
  by_cases hx : |x - (c - 1) / 2| ≤ (c + 1) / 2
  · exact abs_eval_monicCheb_ge_inside hc hd hx hnot
  · have hge : (c + 1) / 2 ≤ |x - (c - 1) / 2| := le_of_not_ge hx
    have hout := abs_eval_monicCheb_ge_outside hc hd hge
    have hmul : 2 * ε * Real.exp ((d : ℝ) * chebPot c x) ≤ 1 * Real.exp ((d : ℝ) * chebPot c x) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε1]) (Real.exp_pos _).le
    linarith only [hmul, hout]

/-! ### Section 3: Potential `U_int`, Monotonicity, and Subinterval Concavity -/

private noncomputable def cs (j : Fin 9) : ℝ :=
  match j.val with
  | 0 => negRat 199 200
  | 1 => negRat 197 200
  | 2 => negRat 97 100
  | 3 => negRat 19 20
  | 4 => negRat 37 40
  | 5 => negRat 179 200
  | 6 => negRat 43 50
  | 7 => negRat 33 40
  | _ => negRat 161 200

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

private noncomputable def bk (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => negRat 1 1
  | 1 => negRat 199 200
  | 2 => negRat 197 200
  | 3 => negRat 97 100
  | 4 => negRat 19 20
  | 5 => negRat 37 40
  | 6 => negRat 179 200
  | 7 => negRat 43 50
  | 8 => negRat 33 40
  | 9 => negRat 161 200
  | _ => negRat 1 40

private lemma bk_step (i : Fin 10) : bk ⟨i.val, by omega⟩ ≤ bk ⟨i.val + 1, by omega⟩ := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> exact negRat_le_negRat (by decide)

private lemma bk_mono_aux : ∀ (n m : ℕ) (hn : n < 11) (hm : m < 11), n ≤ m →
    bk ⟨n, hn⟩ ≤ bk ⟨m, hm⟩ := by
  intro n m
  induction m with
  | zero =>
    intro hn hm hle
    have : n = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    intro hn hm hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih hn (by omega) (by omega)).trans (bk_step ⟨m, by omega⟩)

private lemma cs_eq_bk (j : Fin 9) : cs j = bk ⟨j.val + 1, by omega⟩ := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> rfl

private lemma bk_split (i : Fin 10) (j : Fin 9) :
    bk ⟨i.val + 1, by omega⟩ ≤ cs j ∨ cs j ≤ bk ⟨i.val, by omega⟩ := by
  rw [cs_eq_bk j]
  by_cases h : i.val ≤ j.val
  · exact Or.inl (bk_mono_aux (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega))
  · exact Or.inr (bk_mono_aux (j.val + 1) i.val (by omega) (by omega) (by omega))

private lemma cs_bounds (j : Fin 9) : -1 < cs j ∧ cs j ≤ -161 / 200 := by
  rw [cs_eq_bk j]
  have hlo : (-1 : ℝ) < bk ⟨1, by decide⟩ := by dsimp only [bk, negRat]; norm_num
  have hhi : bk ⟨9, by decide⟩ = (-161 / 200 : ℝ) := by dsimp only [bk, negRat]; norm_num
  exact ⟨lt_of_lt_of_le hlo (bk_mono_aux 1 (j.val + 1) (by decide) (by omega) (by omega)),
    (bk_mono_aux (j.val + 1) 9 (by omega) (by decide) (by omega)).trans_eq hhi⟩

private lemma ms_pos (j : Fin 9) : 1 ≤ ms j := by
  revert j
  decide

private noncomputable def U_int (x : ℝ) : ℝ :=
  41313 * Real.log |x - 1| + ∑ j : Fin 9, (ms j : ℝ) * chebPot (cs j) x

private lemma U_int_eq (x : ℝ) :
    U_int x = 41313 * Real.log |x - 1| +
      91 * chebPot (negRat 199 200) x +
      137 * chebPot (negRat 197 200) x +
      189 * chebPot (negRat 97 100) x +
      245 * chebPot (negRat 19 20) x +
      304 * chebPot (negRat 37 40) x +
      367 * chebPot (negRat 179 200) x +
      395 * chebPot (negRat 43 50) x +
      2459 * chebPot (negRat 33 40) x +
      4500 * chebPot (negRat 161 200) x := by
  unfold U_int
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  simp only [ms, cs, Fin.val_zero, Fin.val_succ, Nat.cast_ofNat]
  ring

/-- On the equilibrium interval `[-1, c]`, the Chebyshev potential `chebPot c x` is constant. -/
lemma chebPot_eq_inside {c x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ c) :
    chebPot c x = Real.log ((c + 1) / 4) := by
  unfold chebPot
  have habs : |x - (c - 1) / 2| ≤ (c + 1) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [habs, ↓reduceIte]

/-- Explicit formula for `chebPot c x` to the right of `[-1, c]`. -/
lemma chebPot_eq_right {c x : ℝ} (hc : -1 < c) (hx : c ≤ x) :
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

/-- Explicit formula for `chebPot c x` to the left of `[-1, c]`. -/
lemma chebPot_eq_left {c x : ℝ} (hc : -1 < c) (hx : x ≤ -1) :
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

/-- `chebPot c` is antitone on `(-∞, -1]`. -/
lemma chebPot_antitone_left {c x₁ x₂ : ℝ} (hc : -1 < c) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ -1) :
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

/-- `chebPot c` is monotone on `[c, ∞)`. -/
lemma chebPot_monotone_right {c x₁ x₂ : ℝ} (hc : -1 < c) (h1 : c ≤ x₁) (h12 : x₁ ≤ x₂) :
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

/-- First derivative of `chebPot c` on `[-1, ∞) \ {c}`. -/
noncomputable def chebPotDeriv (c x : ℝ) : ℝ :=
  if x ≤ c then 0
  else 1 / Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2)

/-- Second derivative of `chebPot c` on `[-1, ∞) \ {c}`. -/
noncomputable def chebPotDeriv2 (c x : ℝ) : ℝ :=
  if x ≤ c then 0
  else -(x - (c - 1) / 2) /
    (((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2) *
      Real.sqrt ((x - (c - 1) / 2) ^ 2 - ((c + 1) / 2) ^ 2))

/-- `chebPot c` is continuous on any closed subinterval `[u, v] ⊆ [-1, ∞)` not crossing `c`. -/
lemma continuousOn_chebPot_Icc {c u v : ℝ} (hc : -1 < c) (hu : -1 ≤ u)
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

/-- First and second derivative identities and concavity (`chebPotDeriv2 ≤ 0`) on `(u, v)`. -/
lemma chebPot_derivs_on_Ioo {c u v : ℝ} (hc : -1 < c) (hu : -1 ≤ u)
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

private lemma chebPot_inside_neg_of_log (cn cd xn xd rn rd : ℕ) {b : ℝ}
    (h : 0 < cd ∧ 0 < xd ∧ 0 < rd ∧ cn < cd ∧ xn ≤ xd ∧ cn * xd ≤ xn * cd ∧
      (cd - cn) * rd = 4 * cd * rn)
    (hlog : b ≤ Real.log (posRat rn rd)) :
    b ≤ chebPot (negRat cn cd) (negRat xn xd) := by
  obtain ⟨hcd, hxd, hrd, hcn_lt, hxn_le, hx_le, hreq⟩ := h
  have hcdR : (0 : ℝ) < (cd : ℝ) := Nat.cast_pos.mpr hcd
  have hxdR : (0 : ℝ) < (xd : ℝ) := Nat.cast_pos.mpr hxd
  have hrdR : (0 : ℝ) < (rd : ℝ) := Nat.cast_pos.mpr hrd
  have hx1 : -1 ≤ negRat xn xd := by
    unfold negRat
    have h1 : (xn : ℝ) / (xd : ℝ) ≤ 1 := (div_le_one hxdR).mpr (Nat.cast_le.mpr hxn_le)
    linarith only [h1]
  have hx2 : negRat xn xd ≤ negRat cn cd :=
    negRat_le_negRat ⟨hxd, hcd, hx_le⟩
  rw [chebPot_eq_inside hx1 hx2]
  have harg : (negRat cn cd + 1) / 4 = posRat rn rd := by
    have hreqR : ((cd : ℝ) - (cn : ℝ)) * (rd : ℝ) = 4 * (cd : ℝ) * (rn : ℝ) := by
      have ht : (((cd - cn) * rd : ℕ) : ℝ) = ((4 * cd * rn : ℕ) : ℝ) := by exact_mod_cast hreq
      rw [Nat.cast_mul, Nat.cast_sub hcn_lt.le] at ht
      push_cast at ht
      exact ht
    have h1 : (negRat cn cd + 1) / 4 = ((cd : ℝ) - (cn : ℝ)) / (4 * (cd : ℝ)) := by
      unfold negRat; field_simp [hcdR.ne']; ring
    rw [h1]
    unfold posRat
    rw [div_eq_div_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hcdR.ne') hrdR.ne']
    linarith only [hreqR]
  rwa [harg]

private lemma chebPot_ge_sq_neg (cn cd xn xd sn sd qn qd : ℕ) {b : ℝ}
    (h : 0 < cd ∧ 0 < xd ∧ 0 < sd ∧ 0 < qd ∧ 0 < qn ∧ cn < cd ∧ xn * cd ≤ cn * xd ∧
      sn * sn * (cd * xd * xd) + sd * sd * (cn * xd * xn + xn * cd * xd) ≤
        sd * sd * (cn * xd * xd + xn * xn * cd) ∧
      4 * qn * (cd * xd * sd) + 2 * xn * cd * sd * qd ≤
        qd * ((cn + cd) * xd * sd + 2 * sn * cd * xd))
    (hlog : b ≤ Real.log (posRat qn qd)) :
    b ≤ chebPot (negRat cn cd) (negRat xn xd) := by
  obtain ⟨hcd, hxd, hsd, hqd, hqn, hcn_lt, hx_le, hsq_nat, hq_nat⟩ := h
  have hcdR : (0 : ℝ) < (cd : ℝ) := Nat.cast_pos.mpr hcd
  have hxdR : (0 : ℝ) < (xd : ℝ) := Nat.cast_pos.mpr hxd
  have hsdR : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
  have hqdR : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd
  have hqnR : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn
  have hc : -1 < negRat cn cd := by
    unfold negRat
    have h1 : (cn : ℝ) / (cd : ℝ) < 1 := (div_lt_one hcdR).mpr (Nat.cast_lt.mpr hcn_lt)
    linarith only [h1]
  have hx : negRat cn cd ≤ negRat xn xd :=
    negRat_le_negRat ⟨hcd, hxd, hx_le⟩
  have hs : 0 ≤ (sn : ℝ) / (sd : ℝ) := div_nonneg (Nat.cast_nonneg sn) hsdR.le
  have hsqR : (sn : ℝ) * (sn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) +
      (sd : ℝ) * (sd : ℝ) * ((cn : ℝ) * (xd : ℝ) * (xn : ℝ) + (xn : ℝ) * (cd : ℝ) * (xd : ℝ)) ≤
      (sd : ℝ) * (sd : ℝ) * ((cn : ℝ) * (xd : ℝ) * (xd : ℝ) + (xn : ℝ) * (xn : ℝ) * (cd : ℝ)) := by
    have ht := Nat.cast_le (α := ℝ).mpr hsq_nat; push_cast at ht; exact ht
  have hsq : ((sn : ℝ) / (sd : ℝ)) ^ 2 ≤
      (negRat xn xd - (negRat cn cd - 1) / 2) ^ 2 - ((negRat cn cd + 1) / 2) ^ 2 := by
    have hrhs : (negRat xn xd - (negRat cn cd - 1) / 2) ^ 2 - ((negRat cn cd + 1) / 2) ^ 2 =
        ((cn : ℝ) * (xd : ℝ) * (xd : ℝ) + (xn : ℝ) * (xn : ℝ) * (cd : ℝ) -
          ((cn : ℝ) * (xd : ℝ) * (xn : ℝ) + (xn : ℝ) * (cd : ℝ) * (xd : ℝ))) /
          ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) := by
      unfold negRat; field_simp [hcdR.ne', hxdR.ne']; ring
    rw [hrhs, div_pow, div_le_div_iff₀ (pow_pos hsdR 2) (mul_pos (mul_pos hcdR hxdR) hxdR)]
    have hrew : ((cn : ℝ) * (xd : ℝ) * (xd : ℝ) + (xn : ℝ) * (xn : ℝ) * (cd : ℝ) -
        ((cn : ℝ) * (xd : ℝ) * (xn : ℝ) + (xn : ℝ) * (cd : ℝ) * (xd : ℝ))) * (sd : ℝ) ^ 2 -
        (sn : ℝ) ^ 2 * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) =
        ((sd : ℝ) * (sd : ℝ) * ((cn : ℝ) * (xd : ℝ) * (xd : ℝ) + (xn : ℝ) * (xn : ℝ) * (cd : ℝ))) -
        ((sn : ℝ) * (sn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) +
          (sd : ℝ) * (sd : ℝ) * ((cn : ℝ) * (xd : ℝ) * (xn : ℝ) + (xn : ℝ) * (cd : ℝ) * (xd : ℝ))) := by
      ring
    linarith only [hrew, hsqR]
  have hqR : 4 * (qn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ)) +
      2 * (xn : ℝ) * (cd : ℝ) * (sd : ℝ) * (qd : ℝ) ≤
      (qd : ℝ) * (((cn : ℝ) + (cd : ℝ)) * (xd : ℝ) * (sd : ℝ) +
        2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) := by
    have ht := Nat.cast_le (α := ℝ).mpr hq_nat; push_cast at ht; exact ht
  have hq : posRat qn qd ≤ (negRat xn xd - (negRat cn cd - 1) / 2 + (sn : ℝ) / (sd : ℝ)) / 2 := by
    have hrhs : (negRat xn xd - (negRat cn cd - 1) / 2 + (sn : ℝ) / (sd : ℝ)) / 2 =
        (((cn : ℝ) + (cd : ℝ)) * (xd : ℝ) * (sd : ℝ) + 2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ) -
          2 * (xn : ℝ) * (cd : ℝ) * (sd : ℝ)) / (4 * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ))) := by
      unfold negRat; field_simp [hcdR.ne', hxdR.ne', hsdR.ne']; ring
    rw [hrhs]
    unfold posRat
    rw [div_le_div_iff₀ hqdR (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos (mul_pos hcdR hxdR) hsdR))]
    have hrew : (((cn : ℝ) + (cd : ℝ)) * (xd : ℝ) * (sd : ℝ) + 2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ) -
        2 * (xn : ℝ) * (cd : ℝ) * (sd : ℝ)) * (qd : ℝ) -
        (qn : ℝ) * (4 * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ))) =
        (qd : ℝ) * (((cn : ℝ) + (cd : ℝ)) * (xd : ℝ) * (sd : ℝ) + 2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) -
        (4 * (qn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ)) +
          2 * (xn : ℝ) * (cd : ℝ) * (sd : ℝ) * (qd : ℝ)) := by
      ring
    linarith only [hrew, hqR]
  exact chebPot_ge_of_sq_le ((sn : ℝ) / (sd : ℝ)) (posRat qn qd) hc hx hs hsq hq
    (div_pos hqnR hqdR) hlog

private lemma chebPot_ge_sq_pos (cn cd xn xd sn sd qn qd : ℕ) {b : ℝ}
    (h : 0 < cd ∧ 0 < xd ∧ 0 < sd ∧ 0 < qd ∧ 0 < qn ∧ cn < cd ∧
      sn * sn * (cd * xd * xd) ≤ sd * sd * ((xn * cd + cn * xd) * (xn + xd)) ∧
      4 * qn * (cd * xd * sd) ≤ qd * ((2 * xn * cd + (cn + cd) * xd) * sd + 2 * sn * cd * xd))
    (hlog : b ≤ Real.log (posRat qn qd)) :
    b ≤ chebPot (negRat cn cd) (posRat xn xd) := by
  obtain ⟨hcd, hxd, hsd, hqd, hqn, hcn_lt, hsq_nat, hq_nat⟩ := h
  have hcdR : (0 : ℝ) < (cd : ℝ) := Nat.cast_pos.mpr hcd
  have hxdR : (0 : ℝ) < (xd : ℝ) := Nat.cast_pos.mpr hxd
  have hsdR : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
  have hqdR : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd
  have hqnR : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn
  have hc : -1 < negRat cn cd := by
    unfold negRat
    have h1 : (cn : ℝ) / (cd : ℝ) < 1 := (div_lt_one hcdR).mpr (Nat.cast_lt.mpr hcn_lt)
    linarith only [h1]
  have hx : negRat cn cd ≤ posRat xn xd := by
    unfold negRat posRat
    have h1 : (0 : ℝ) ≤ (cn : ℝ) / (cd : ℝ) := div_nonneg (Nat.cast_nonneg cn) hcdR.le
    have h2 : (0 : ℝ) ≤ (xn : ℝ) / (xd : ℝ) := div_nonneg (Nat.cast_nonneg xn) hxdR.le
    linarith only [h1, h2]
  have hs : 0 ≤ (sn : ℝ) / (sd : ℝ) := div_nonneg (Nat.cast_nonneg sn) hsdR.le
  have hsqR : (sn : ℝ) * (sn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) ≤
      (sd : ℝ) * (sd : ℝ) * (((xn : ℝ) * (cd : ℝ) + (cn : ℝ) * (xd : ℝ)) * ((xn : ℝ) + (xd : ℝ))) := by
    have ht := Nat.cast_le (α := ℝ).mpr hsq_nat; push_cast at ht; exact ht
  have hsq : ((sn : ℝ) / (sd : ℝ)) ^ 2 ≤
      (posRat xn xd - (negRat cn cd - 1) / 2) ^ 2 - ((negRat cn cd + 1) / 2) ^ 2 := by
    have hrhs : (posRat xn xd - (negRat cn cd - 1) / 2) ^ 2 - ((negRat cn cd + 1) / 2) ^ 2 =
        (((xn : ℝ) * (cd : ℝ) + (cn : ℝ) * (xd : ℝ)) * ((xn : ℝ) + (xd : ℝ))) /
          ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) := by
      unfold posRat negRat; field_simp [hcdR.ne', hxdR.ne']; ring
    rw [hrhs, div_pow, div_le_div_iff₀ (pow_pos hsdR 2) (mul_pos (mul_pos hcdR hxdR) hxdR)]
    have hrew : (((xn : ℝ) * (cd : ℝ) + (cn : ℝ) * (xd : ℝ)) * ((xn : ℝ) + (xd : ℝ))) * (sd : ℝ) ^ 2 -
        (sn : ℝ) ^ 2 * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) =
        (sd : ℝ) * (sd : ℝ) * (((xn : ℝ) * (cd : ℝ) + (cn : ℝ) * (xd : ℝ)) * ((xn : ℝ) + (xd : ℝ))) -
        (sn : ℝ) * (sn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (xd : ℝ)) := by
      ring
    linarith only [hrew, hsqR]
  have hqR : 4 * (qn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ)) ≤
      (qd : ℝ) * ((2 * (xn : ℝ) * (cd : ℝ) + ((cn : ℝ) + (cd : ℝ)) * (xd : ℝ)) * (sd : ℝ) +
        2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) := by
    have ht := Nat.cast_le (α := ℝ).mpr hq_nat; push_cast at ht; exact ht
  have hq : posRat qn qd ≤ (posRat xn xd - (negRat cn cd - 1) / 2 + (sn : ℝ) / (sd : ℝ)) / 2 := by
    have hrhs : (posRat xn xd - (negRat cn cd - 1) / 2 + (sn : ℝ) / (sd : ℝ)) / 2 =
        ((2 * (xn : ℝ) * (cd : ℝ) + ((cn : ℝ) + (cd : ℝ)) * (xd : ℝ)) * (sd : ℝ) +
          2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) / (4 * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ))) := by
      unfold posRat negRat; field_simp [hcdR.ne', hxdR.ne', hsdR.ne']; ring
    rw [hrhs]
    unfold posRat
    rw [div_le_div_iff₀ hqdR (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos (mul_pos hcdR hxdR) hsdR))]
    have hrew : ((2 * (xn : ℝ) * (cd : ℝ) + ((cn : ℝ) + (cd : ℝ)) * (xd : ℝ)) * (sd : ℝ) +
        2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) * (qd : ℝ) -
        (qn : ℝ) * (4 * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ))) =
        (qd : ℝ) * ((2 * (xn : ℝ) * (cd : ℝ) + ((cn : ℝ) + (cd : ℝ)) * (xd : ℝ)) * (sd : ℝ) +
          2 * (sn : ℝ) * (cd : ℝ) * (xd : ℝ)) -
        4 * (qn : ℝ) * ((cd : ℝ) * (xd : ℝ) * (sd : ℝ)) := by
      ring
    linarith only [hrew, hqR]
  exact chebPot_ge_of_sq_le ((sn : ℝ) / (sd : ℝ)) (posRat qn qd) hc hx hs hsq hq
    (div_pos hqnR hqdR) hlog

private lemma U_int_ge_half_of_bounds_neg {x : ℝ}
    (A_one A0 A1 A2 A3 A4 A5 A6 A7 A8 : ℕ)
    (h_one : posRat A_one 1000000 ≤ Real.log |x - 1|)
    (h0 : negRat A0 1000000 ≤ chebPot (negRat 199 200) x)
    (h1 : negRat A1 1000000 ≤ chebPot (negRat 197 200) x)
    (h2 : negRat A2 1000000 ≤ chebPot (negRat 97 100) x)
    (h3 : negRat A3 1000000 ≤ chebPot (negRat 19 20) x)
    (h4 : negRat A4 1000000 ≤ chebPot (negRat 37 40) x)
    (h5 : negRat A5 1000000 ≤ chebPot (negRat 179 200) x)
    (h6 : negRat A6 1000000 ≤ chebPot (negRat 43 50) x)
    (h7 : negRat A7 1000000 ≤ chebPot (negRat 33 40) x)
    (h8 : negRat A8 1000000 ≤ chebPot (negRat 161 200) x)
    (hsum : 500000 + 91 * A0 + 137 * A1 + 189 * A2 + 245 * A3 + 304 * A4 +
      367 * A5 + 395 * A6 + 2459 * A7 + 4500 * A8 ≤ 41313 * A_one) :
    (1 / 2 : ℝ) ≤ U_int x := by
  have h_eq := U_int_eq x
  rw [posRat_div_1e6] at h_one
  rw [negRat_div_1e6] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hsumR : (500000 : ℝ) + 91 * (A0 : ℝ) + 137 * (A1 : ℝ) + 189 * (A2 : ℝ) +
      245 * (A3 : ℝ) + 304 * (A4 : ℝ) + 367 * (A5 : ℝ) + 395 * (A6 : ℝ) +
      2459 * (A7 : ℝ) + 4500 * (A8 : ℝ) ≤ 41313 * (A_one : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hsum; push_cast at ht; exact ht
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8, hsumR]

private lemma U_int_ge_half_of_bounds_pos {x : ℝ}
    (A_one A0 A1 A2 A3 A4 A5 A6 A7 A8 : ℕ)
    (h_one : negRat A_one 1000000 ≤ Real.log |x - 1|)
    (h0 : posRat A0 1000000 ≤ chebPot (negRat 199 200) x)
    (h1 : posRat A1 1000000 ≤ chebPot (negRat 197 200) x)
    (h2 : posRat A2 1000000 ≤ chebPot (negRat 97 100) x)
    (h3 : posRat A3 1000000 ≤ chebPot (negRat 19 20) x)
    (h4 : posRat A4 1000000 ≤ chebPot (negRat 37 40) x)
    (h5 : posRat A5 1000000 ≤ chebPot (negRat 179 200) x)
    (h6 : posRat A6 1000000 ≤ chebPot (negRat 43 50) x)
    (h7 : posRat A7 1000000 ≤ chebPot (negRat 33 40) x)
    (h8 : posRat A8 1000000 ≤ chebPot (negRat 161 200) x)
    (hsum : 500000 + 41313 * A_one ≤
      91 * A0 + 137 * A1 + 189 * A2 + 245 * A3 + 304 * A4 +
      367 * A5 + 395 * A6 + 2459 * A7 + 4500 * A8) :
    (1 / 2 : ℝ) ≤ U_int x := by
  have h_eq := U_int_eq x
  rw [negRat_div_1e6] at h_one
  rw [posRat_div_1e6] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hsumR : (500000 : ℝ) + 41313 * (A_one : ℝ) ≤
      91 * (A0 : ℝ) + 137 * (A1 : ℝ) + 189 * (A2 : ℝ) + 245 * (A3 : ℝ) +
      304 * (A4 : ℝ) + 367 * (A5 : ℝ) + 395 * (A6 : ℝ) + 2459 * (A7 : ℝ) +
      4500 * (A8 : ℝ) := by
    have ht := Nat.cast_le (α := ℝ).mpr hsum; push_cast at ht; exact ht
  linarith only [h_eq, h_one, h0, h1, h2, h3, h4, h5, h6, h7, h8, hsumR]

/-! ### Section 4: Certified Rational Lower Bounds at the 12 Breakpoints -/

private lemma log_R_lo_0 : negRat 6684621 1000000 ≤ Real.log (posRat 1 800) :=
  log_div_ge_neg_lo 1 800 10 7 57 246859 6684621 (by decide)

private lemma log_R_lo_1 : negRat 5586006 1000000 ≤ Real.log (posRat 3 800) :=
  log_div_ge_neg_hi 3 800 8 1 49 40822 5586006 (by decide)

private lemma log_R_lo_2 : negRat 4892858 1000000 ≤ Real.log (posRat 3 400) :=
  log_div_ge_neg_hi 3 400 7 1 49 40822 4892858 (by decide)

private lemma log_R_lo_3 : negRat 4382032 1000000 ≤ Real.log (posRat 1 80) :=
  log_div_ge_neg_hi 1 80 6 1 9 223144 4382032 (by decide)

private lemma log_R_lo_4 : negRat 3976567 1000000 ≤ Real.log (posRat 3 160) :=
  log_div_ge_neg_lo 3 160 6 1 11 182321 3976567 (by decide)

private lemma log_R_lo_5 : negRat 3640094 1000000 ≤ Real.log (posRat 21 800) :=
  log_div_ge_neg_hi 21 800 5 2 23 174354 3640094 (by decide)

private lemma log_R_lo_6 : negRat 3352412 1000000 ≤ Real.log (posRat 7 200) :=
  log_div_ge_neg_lo 7 200 5 3 53 113328 3352412 (by decide)

private lemma log_R_lo_7 : negRat 3129269 1000000 ≤ Real.log (posRat 7 160) :=
  log_div_ge_neg_lo 7 160 5 1 6 336471 3129269 (by decide)

private lemma log_R_lo_8 : negRat 3021054 1000000 ≤ Real.log (posRat 39 800) :=
  log_div_ge_neg_hi 39 800 4 11 89 248462 3021054 (by decide)

private lemma chebPot_c0_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 199 * xd ≤ xn * 200) :
    negRat 6684621 1000000 ≤ chebPot (negRat 199 200) (negRat xn xd) :=
  chebPot_inside_neg_of_log 199 200 xn xd 1 800
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_0

private lemma chebPot_c1_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 197 * xd ≤ xn * 200) :
    negRat 5586006 1000000 ≤ chebPot (negRat 197 200) (negRat xn xd) :=
  chebPot_inside_neg_of_log 197 200 xn xd 3 800
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_1

private lemma chebPot_c2_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 97 * xd ≤ xn * 100) :
    negRat 4892858 1000000 ≤ chebPot (negRat 97 100) (negRat xn xd) :=
  chebPot_inside_neg_of_log 97 100 xn xd 3 400
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_2

private lemma chebPot_c3_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 19 * xd ≤ xn * 20) :
    negRat 4382032 1000000 ≤ chebPot (negRat 19 20) (negRat xn xd) :=
  chebPot_inside_neg_of_log 19 20 xn xd 1 80
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_3

private lemma chebPot_c4_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 37 * xd ≤ xn * 40) :
    negRat 3976567 1000000 ≤ chebPot (negRat 37 40) (negRat xn xd) :=
  chebPot_inside_neg_of_log 37 40 xn xd 3 160
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_4

private lemma chebPot_c5_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 179 * xd ≤ xn * 200) :
    negRat 3640094 1000000 ≤ chebPot (negRat 179 200) (negRat xn xd) :=
  chebPot_inside_neg_of_log 179 200 xn xd 21 800
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_5

private lemma chebPot_c6_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 43 * xd ≤ xn * 50) :
    negRat 3352412 1000000 ≤ chebPot (negRat 43 50) (negRat xn xd) :=
  chebPot_inside_neg_of_log 43 50 xn xd 7 200
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_6

private lemma chebPot_c7_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 33 * xd ≤ xn * 40) :
    negRat 3129269 1000000 ≤ chebPot (negRat 33 40) (negRat xn xd) :=
  chebPot_inside_neg_of_log 33 40 xn xd 7 160
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_7

private lemma chebPot_c8_inside (xn xd : ℕ) (h : 0 < xd ∧ xn ≤ xd ∧ 161 * xd ≤ xn * 200) :
    negRat 3021054 1000000 ≤ chebPot (negRat 161 200) (negRat xn xd) :=
  chebPot_inside_neg_of_log 161 200 xn xd 39 800
    ⟨by decide, h.1, by decide, by decide, h.2.1, h.2.2, by decide⟩ log_R_lo_8

private lemma U_int_ge_half_m1 : (1 / 2 : ℝ) ≤ U_int (negRat 1 1) :=
  U_int_ge_half_of_bounds_neg 693146 6684621 5586006 4892858 4382032 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 1 1 2 (by decide)
      (log_div_ge_pos_lo 2 1 1 0 1 0 693146 (by decide)))
    (chebPot_c0_inside 1 1 (by decide))
    (chebPot_c1_inside 1 1 (by decide))
    (chebPot_c2_inside 1 1 (by decide))
    (chebPot_c3_inside 1 1 (by decide))
    (chebPot_c4_inside 1 1 (by decide))
    (chebPot_c5_inside 1 1 (by decide))
    (chebPot_c6_inside 1 1 (by decide))
    (chebPot_c7_inside 1 1 (by decide))
    (chebPot_c8_inside 1 1 (by decide))
    (by decide)

private lemma U_int_ge_half_c0 : (1 / 2 : ℝ) ≤ U_int (negRat 199 200) :=
  U_int_ge_half_of_bounds_neg 690642 6684621 5586006 4892858 4382032 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 199 200 399 (by decide)
      (log_div_ge_pos_hi 399 200 1 1 799 2504 690642 (by decide)))
    (chebPot_c0_inside 199 200 (by decide))
    (chebPot_c1_inside 199 200 (by decide))
    (chebPot_c2_inside 199 200 (by decide))
    (chebPot_c3_inside 199 200 (by decide))
    (chebPot_c4_inside 199 200 (by decide))
    (chebPot_c5_inside 199 200 (by decide))
    (chebPot_c6_inside 199 200 (by decide))
    (chebPot_c7_inside 199 200 (by decide))
    (chebPot_c8_inside 199 200 (by decide))
    (by decide)

private lemma U_int_ge_half_c1 : (1 / 2 : ℝ) ≤ U_int (negRat 197 200) :=
  U_int_ge_half_of_bounds_neg 685617 4392395 5586006 4892858 4382032 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 197 200 397 (by decide)
      (log_div_ge_pos_hi 397 200 1 3 797 7529 685617 (by decide)))
    (chebPot_ge_sq_neg 199 200 197 200 3 245 6 485 (by decide)
      (log_div_ge_neg_hi 6 485 6 101 869 233507 4392395 (by decide)))
    (chebPot_c1_inside 197 200 (by decide))
    (chebPot_c2_inside 197 200 (by decide))
    (chebPot_c3_inside 197 200 (by decide))
    (chebPot_c4_inside 197 200 (by decide))
    (chebPot_c5_inside 197 200 (by decide))
    (chebPot_c6_inside 197 200 (by decide))
    (chebPot_c7_inside 197 200 (by decide))
    (chebPot_c8_inside 197 200 (by decide))
    (by decide)

private lemma U_int_ge_half_c2 : (1 / 2 : ℝ) ≤ U_int (negRat 97 100) :=
  U_int_ge_half_of_bounds_neg 678032 3595794 3823459 4892858 4382032 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 97 100 197 (by decide)
      (log_div_ge_pos_hi 197 100 1 3 397 15114 678032 (by decide)))
    (chebPot_ge_sq_neg 199 200 97 100 27 986 9 328 (by decide)
      (log_div_ge_neg_hi 9 328 5 5 77 130054 3595794 (by decide)))
    (chebPot_ge_sq_neg 197 200 97 100 7 330 21 961 (by decide)
      (log_div_ge_neg_lo 21 961 6 164 987 335429 3823459 (by decide)))
    (chebPot_c2_inside 97 100 (by decide))
    (chebPot_c3_inside 97 100 (by decide))
    (chebPot_c4_inside 97 100 (by decide))
    (chebPot_c5_inside 97 100 (by decide))
    (chebPot_c6_inside 97 100 (by decide))
    (chebPot_c7_inside 97 100 (by decide))
    (chebPot_c8_inside 97 100 (by decide))
    (by decide)

private lemma U_int_ge_half_c3 : (1 / 2 : ℝ) ≤ U_int (negRat 19 20) :=
  U_int_ge_half_of_bounds_neg 667828 3047775 3166252 3402227 4382032 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 19 20 39 (by decide)
      (log_div_ge_pos_hi 39 20 1 1 79 25318 667828 (by decide)))
    (chebPot_ge_sq_neg 199 200 19 20 12 253 44 927 (by decide)
      (log_div_ge_neg_hi 44 927 4 51 373 275183 3047775 (by decide)))
    (chebPot_ge_sq_neg 197 200 19 20 21 502 39 925 (by decide)
      (log_div_ge_neg_lo 39 925 5 147 989 299488 3166252 (by decide)))
    (chebPot_ge_sq_neg 97 100 19 20 8 253 33 991 (by decide)
      (log_div_ge_neg_lo 33 991 5 2 63 63513 3402227 (by decide)))
    (chebPot_c3_inside 19 20 (by decide))
    (chebPot_c4_inside 19 20 (by decide))
    (chebPot_c5_inside 19 20 (by decide))
    (chebPot_c6_inside 19 20 (by decide))
    (chebPot_c7_inside 19 20 (by decide))
    (chebPot_c8_inside 19 20 (by decide))
    (by decide)

private lemma U_int_ge_half_c4 : (1 / 2 : ℝ) ≤ U_int (negRat 37 40) :=
  U_int_ge_half_of_bounds_neg 654924 2624672 2698758 2829455 3065146 3976567 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 37 40 77 (by decide)
      (log_div_ge_pos_hi 77 40 1 3 157 38222 654924 (by decide)))
    (chebPot_ge_sq_neg 199 200 37 40 71 980 5 69 (by decide)
      (log_div_ge_neg_lo 5 69 4 11 149 147920 2624672 (by decide)))
    (chebPot_ge_sq_neg 197 200 37 40 54 805 36 535 (by decide)
      (log_div_ge_neg_lo 36 535 4 10 271 73834 2698758 (by decide)))
    (chebPot_ge_sq_neg 97 100 37 40 14 241 47 796 (by decide)
      (log_div_ge_neg_hi 47 796 4 11 387 56863 2829455 (by decide)))
    (chebPot_ge_sq_neg 19 20 37 40 21 485 16 343 (by decide)
      (log_div_ge_neg_hi 16 343 4 87 599 292554 3065146 (by decide)))
    (chebPot_c4_inside 37 40 (by decide))
    (chebPot_c5_inside 37 40 (by decide))
    (chebPot_c6_inside 37 40 (by decide))
    (chebPot_c7_inside 37 40 (by decide))
    (chebPot_c8_inside 37 40 (by decide))
    (by decide)

private lemma U_int_ge_half_c5 : (1 / 2 : ℝ) ≤ U_int (negRat 179 200) :=
  U_int_ge_half_of_bounds_neg 639217 2278047 2329496 2414998 2551122 2783691 3640094 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 179 200 379 (by decide)
      (log_div_ge_pos_hi 379 200 1 21 779 53929 639217 (by decide)))
    (chebPot_ge_sq_neg 199 200 179 200 83 810 33 322 (by decide)
      (log_div_ge_neg_hi 33 322 3 29 293 198603 2278047 (by decide)))
    (chebPot_ge_sq_neg 197 200 179 200 94 967 11 113 (by decide)
      (log_div_ge_neg_hi 11 113 3 25 201 250052 2329496 (by decide)))
    (chebPot_ge_sq_neg 97 100 179 200 26 293 58 649 (by decide)
      (log_div_ge_neg_hi 58 649 3 62 373 335554 2414998 (by decide)))
    (chebPot_ge_sq_neg 19 20 179 200 44 579 28 359 (by decide)
      (log_div_ge_neg_lo 28 359 4 89 807 221470 2551122 (by decide)))
    (chebPot_ge_sq_neg 37 40 179 200 11 196 28 453 (by decide)
      (log_div_ge_neg_hi 28 453 4 5 901 11099 2783691 (by decide)))
    (chebPot_c5_inside 179 200 (by decide))
    (chebPot_c6_inside 179 200 (by decide))
    (chebPot_c7_inside 179 200 (by decide))
    (chebPot_c8_inside 179 200 (by decide))
    (by decide)

private lemma U_int_ge_half_c6 : (1 / 2 : ℝ) ≤ U_int (negRat 43 50) :=
  U_int_ge_half_of_bounds_neg 620575 1984233 2022000 2083081 2174962 2313198 2543018 3352412 3129269 3021054
    (log_abs_negRat_sub_one_ge 43 50 93 (by decide)
      (log_div_ge_pos_hi 93 50 1 7 193 72571 620575 (by decide)))
    (chebPot_ge_sq_neg 199 200 43 50 73 531 128 931 (by decide)
      (log_div_ge_neg_lo 128 931 3 46 967 95211 1984233 (by decide)))
    (chebPot_ge_sq_neg 197 200 43 50 59 446 103 778 (by decide)
      (log_div_ge_neg_lo 103 778 3 23 801 57444 2022000 (by decide)))
    (chebPot_ge_sq_neg 97 100 43 50 103 830 103 827 (by decide)
      (log_div_ge_neg_hi 103 827 3 1 550 3637 2083081 (by decide)))
    (chebPot_ge_sq_neg 19 20 43 50 11 98 111 977 (by decide)
      (log_div_ge_neg_hi 111 977 3 22 461 95518 2174962 (by decide)))
    (chebPot_ge_sq_neg 37 40 43 50 89 933 75 758 (by decide)
      (log_div_ge_neg_hi 75 758 3 79 679 233754 2313198 (by decide)))
    (chebPot_ge_sq_neg 179 200 43 50 3 43 46 585 (by decide)
      (log_div_ge_neg_lo 46 585 4 4 35 229574 2543018 (by decide)))
    (chebPot_c6_inside 43 50 (by decide))
    (chebPot_c7_inside 43 50 (by decide))
    (chebPot_c8_inside 43 50 (by decide))
    (by decide)

private lemma U_int_ge_half_c7 : (1 / 2 : ℝ) ≤ U_int (negRat 33 40) :=
  U_int_ge_half_of_bounds_neg 601578 1757425 1787290 1834811 1904240 2003283 2149124 2390011 3129269 3021054
    (log_abs_negRat_sub_one_ge 33 40 73 (by decide)
      (log_div_ge_pos_hi 73 40 1 7 153 91568 601578 (by decide)))
    (chebPot_ge_sq_neg 199 200 33 40 89 516 79 458 (by decide)
      (log_div_ge_neg_lo 79 458 3 87 545 322019 1757425 (by decide)))
    (chebPot_ge_sq_neg 197 200 33 40 42 251 112 669 (by decide)
      (log_div_ge_neg_lo 112 669 3 123 848 292154 1787290 (by decide)))
    (chebPot_ge_sq_neg 97 100 33 40 18 113 72 451 (by decide)
      (log_div_ge_neg_lo 72 451 3 37 304 244633 1834811 (by decide)))
    (chebPot_ge_sq_neg 19 20 33 40 88 595 7 47 (by decide)
      (log_div_ge_neg_lo 7 47 3 9 103 175204 1904240 (by decide)))
    (chebPot_ge_sq_neg 37 40 33 40 59 446 75 556 (by decide)
      (log_div_ge_neg_lo 75 556 3 11 289 76161 2003283 (by decide)))
    (chebPot_ge_sq_neg 179 200 33 40 57 515 97 832 (by decide)
      (log_div_ge_neg_hi 97 832 3 7 201 69680 2149124 (by decide)))
    (chebPot_ge_sq_neg 43 50 33 40 9 115 81 884 (by decide)
      (log_div_ge_neg_hi 81 884 3 59 383 310567 2390011 (by decide)))
    (chebPot_c7_inside 33 40 (by decide))
    (chebPot_c8_inside 33 40 (by decide))
    (by decide)

private lemma U_int_ge_half_c8 : (1 / 2 : ℝ) ≤ U_int (negRat 161 200) :=
  U_int_ge_half_of_bounds_neg 590559 1647722 1674392 1716587 1777415 1862848 1984233 2169311 2465493 3021054
    (log_abs_negRat_sub_one_ge 161 200 361 (by decide)
      (log_div_ge_pos_hi 361 200 1 39 761 102587 590559 (by decide)))
    (chebPot_ge_sq_neg 199 200 161 200 169 878 41 213 (by decide)
      (log_div_ge_neg_hi 41 213 2 49 377 261426 1647722 (by decide)))
    (chebPot_ge_sq_neg 197 200 161 200 77 411 152 811 (by decide)
      (log_div_ge_neg_hi 152 811 2 101 706 288096 1674392 (by decide)))
    (chebPot_ge_sq_neg 97 100 161 200 40 223 168 935 (by decide)
      (log_div_ge_neg_hi 168 935 2 127 776 330291 1716587 (by decide)))
    (chebPot_ge_sq_neg 19 20 161 200 151 898 117 692 (by decide)
      (log_div_ge_neg_lo 117 692 3 61 407 302029 1777415 (by decide)))
    (chebPot_ge_sq_neg 37 40 161 200 67 438 138 889 (by decide)
      (log_div_ge_neg_lo 138 889 3 63 584 216596 1862848 (by decide)))
    (chebPot_ge_sq_neg 179 200 161 200 113 853 128 931 (by decide)
      (log_div_ge_neg_lo 128 931 3 46 967 95211 1984233 (by decide)))
    (chebPot_ge_sq_neg 43 50 161 200 32 309 113 989 (by decide)
      (log_div_ge_neg_hi 113 989 3 37 824 89867 2169311 (by decide)))
    (chebPot_ge_sq_neg 33 40 161 200 62 993 13 153 (by decide)
      (log_div_ge_neg_lo 13 153 4 55 361 307099 2465493 (by decide)))
    (chebPot_c8_inside 161 200 (by decide))
    (by decide)

private lemma U_int_ge_half_a : (1 / 2 : ℝ) ≤ U_int (negRat 1 40) :=
  U_int_ge_half_of_bounds_neg 24692 27891 33061 40887 51470 64942 81483 101322 121788 133780
    (log_abs_negRat_sub_one_ge 1 40 41 (by decide)
      (log_div_ge_pos_lo 41 40 0 1 81 24692 24692 (by decide)))
    (chebPot_ge_sq_neg 199 200 1 40 495 509 884 909 (by decide)
      (log_div_ge_neg_hi 884 909 0 7 502 27891 27891 (by decide)))
    (chebPot_ge_sq_neg 197 200 1 40 803 830 119 123 (by decide)
      (log_div_ge_neg_hi 119 123 0 2 121 33061 33061 (by decide)))
    (chebPot_ge_sq_neg 97 100 1 40 646 673 623 649 (by decide)
      (log_div_ge_neg_hi 623 649 0 13 636 40887 40887 (by decide)))
    (chebPot_ge_sq_neg 19 20 1 40 717 755 284 299 (by decide)
      (log_div_ge_neg_hi 284 299 0 15 583 51470 51470 (by decide)))
    (chebPot_ge_sq_neg 37 40 1 40 311 332 775 827 (by decide)
      (log_div_ge_neg_hi 775 827 0 26 801 64942 64942 (by decide)))
    (chebPot_ge_sq_neg 179 200 1 40 478 519 695 754 (by decide)
      (log_div_ge_neg_hi 695 754 0 34 835 81483 81483 (by decide)))
    (chebPot_ge_sq_neg 43 50 1 40 434 481 769 851 (by decide)
      (log_div_ge_neg_hi 769 851 0 41 810 101322 101322 (by decide)))
    (chebPot_ge_sq_neg 33 40 1 40 824 933 803 907 (by decide)
      (log_div_ge_neg_hi 803 907 0 52 855 121788 121788 (by decide)))
    (chebPot_ge_sq_neg 161 200 1 40 743 852 503 575 (by decide)
      (log_div_ge_neg_hi 503 575 0 36 539 133780 133780 (by decide)))
    (by decide)

private lemma U_int_ge_half_b : (1 / 2 : ℝ) ≤ U_int (posRat 18099 10000) :=
  U_int_ge_half_of_bounds_pos 210850 1032255 1030465 1027784 1024177 1019656 1014193 1007754 1001250 997503
    (log_abs_posRat_sub_one_ge 18099 10000 8099 (by decide)
      (log_div_ge_neg_hi 8099 10000 0 73 695 210850 210850 (by decide)))
    (chebPot_ge_sq_pos 199 200 18099 10000 2201 784 2201 784 (by decide)
      (log_div_ge_pos_lo 2201 784 1 131 780 339109 1032255 (by decide)))
    (chebPot_ge_sq_pos 197 200 18099 10000 2581 921 2581 921 (by decide)
      (log_div_ge_pos_lo 2581 921 1 135 808 337319 1030465 (by decide)))
    (chebPot_ge_sq_pos 97 100 18099 10000 2711 970 109 39 (by decide)
      (log_div_ge_pos_lo 109 39 1 31 187 334638 1027784 (by decide)))
    (chebPot_ge_sq_pos 19 20 18099 10000 1501 539 1139 409 (by decide)
      (log_div_ge_pos_lo 1139 409 1 31 189 331031 1024177 (by decide)))
    (chebPot_ge_sq_pos 37 40 18099 10000 2567 926 2739 988 (by decide)
      (log_div_ge_pos_lo 2739 988 1 128 791 326510 1019656 (by decide)))
    (chebPot_ge_sq_pos 179 200 18099 10000 2098 761 193 70 (by decide)
      (log_div_ge_pos_lo 193 70 1 53 333 321047 1014193 (by decide)))
    (chebPot_ge_sq_pos 43 50 18099 10000 934 341 1493 545 (by decide)
      (log_div_ge_pos_lo 1493 545 1 127 814 314608 1007754 (by decide)))
    (chebPot_ge_sq_pos 33 40 18099 10000 2087 767 2572 945 (by decide)
      (log_div_ge_pos_lo 2572 945 1 94 615 308104 1001250 (by decide)))
    (chebPot_ge_sq_pos 161 200 18099 10000 1808 667 2660 981 (by decide)
      (log_div_ge_pos_lo 2660 981 1 119 788 304357 997503 (by decide)))
    (by decide)

/-! ### Section 5: Global Potential Bound, Explicit Witness, and Main Theorem -/

private lemma U_int_ge_half_Icc {u v x : ℝ} (hu : -1 ≤ u) (hv : v < 1)
    (hsplit : ∀ j : Fin 9, v ≤ cs j ∨ cs j ≤ u)
    (hUu : (1 / 2 : ℝ) ≤ U_int u) (hUv : (1 / 2 : ℝ) ≤ U_int v)
    (hx : x ∈ Icc u v) : (1 / 2 : ℝ) ≤ U_int x :=
  (le_min hUu hUv).trans (U_int_ge_min_on_Icc hu hv hsplit hx)

private lemma U_int_ge_half_bk (i : Fin 11) : (1 / 2 : ℝ) ≤ U_int (bk i) := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact U_int_ge_half_m1
  · exact U_int_ge_half_c0
  · exact U_int_ge_half_c1
  · exact U_int_ge_half_c2
  · exact U_int_ge_half_c3
  · exact U_int_ge_half_c4
  · exact U_int_ge_half_c5
  · exact U_int_ge_half_c6
  · exact U_int_ge_half_c7
  · exact U_int_ge_half_c8
  · exact U_int_ge_half_a

private lemma U_int_ge_half_Icc_bk :
    ∀ (n : ℕ) (hn : n < 11) {x : ℝ},
      bk ⟨0, by decide⟩ ≤ x → x ≤ bk ⟨n, hn⟩ → (1 / 2 : ℝ) ≤ U_int x := by
  intro n
  induction n with
  | zero =>
    intro _hn x h1 h2
    have hx : x = bk ⟨0, by decide⟩ := le_antisymm h2 h1
    rw [hx]
    exact U_int_ge_half_bk ⟨0, by decide⟩
  | succ n ih =>
    intro hn x h1 h2
    by_cases hle : x ≤ bk ⟨n, by omega⟩
    · exact ih (by omega) h1 hle
    · have hge : bk ⟨n, by omega⟩ ≤ x := le_of_not_ge hle
      have hu : (-1 : ℝ) ≤ bk ⟨n, by omega⟩ := by
        have hm1 : (-1 : ℝ) = bk ⟨0, by decide⟩ := by dsimp only [bk, negRat]; norm_num
        rw [hm1]
        exact bk_mono_aux 0 n (by decide) (by omega) (Nat.zero_le n)
      have hv : bk ⟨n + 1, hn⟩ < 1 := by
        have ha : bk ⟨10, by decide⟩ < 1 := by dsimp only [bk, negRat]; norm_num
        exact lt_of_le_of_lt (bk_mono_aux (n + 1) 10 hn (by decide) (by omega)) ha
      exact U_int_ge_half_Icc hu hv (bk_split ⟨n, by omega⟩)
        (U_int_ge_half_bk ⟨n, by omega⟩) (U_int_ge_half_bk ⟨n + 1, hn⟩) ⟨hge, h2⟩

private lemma U_int_ge_half {x : ℝ} (hx : x ∉ Ioo (-1 / 40 : ℝ) (18099 / 10000)) :
    (1 / 2 : ℝ) ≤ U_int x := by
  have hcases : x ≤ -1 / 40 ∨ 18099 / 10000 ≤ x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  have hm1_eq : negRat 1 1 = (-1 : ℝ) := by unfold negRat; norm_num
  have ha_eq : negRat 1 40 = (-1 / 40 : ℝ) := by unfold negRat; norm_num
  have hb_eq : posRat 18099 10000 = (18099 / 10000 : ℝ) := by unfold posRat; norm_num
  rcases hcases with hle_a | hge_b
  · by_cases h0 : x ≤ -1
    · exact (hm1_eq ▸ U_int_ge_half_m1).trans (U_int_ge_of_le_neg_one h0)
    · exact U_int_ge_half_Icc_bk 10 (by decide)
        (by dsimp only [bk]; rw [hm1_eq]; exact le_of_not_ge h0)
        (by dsimp only [bk]; rw [ha_eq]; exact hle_a)
  · exact (hb_eq ▸ U_int_ge_half_b).trans (U_int_ge_of_ge_b hge_b)

private lemma quad_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let F : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => Real.exp t - (1 + t)
  have hhd : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    exact h1.sub (h2.add h3)
  have hle : F 0 ≤ F x := le_of_hasDerivAt_nonneg hx
    (fun t _ => (hhd t).continuousAt.continuousWithinAt)
    (fun t _ => hhd t)
    (fun t _ => by
      dsimp only [F']
      have h := Real.add_one_le_exp t
      linarith only [h])
  have hF0 : F 0 = 0 := by dsimp only [F]; rw [Real.exp_zero]; norm_num
  rw [hF0] at hle
  dsimp only [F] at hle
  linarith only [hle]

private lemma exp_115_gt : (50000 : ℝ) ^ 9 < Real.exp 115 := by
  have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := quad_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
    exact h
  have h3 : (15 : ℝ) ≤ Real.exp 3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) h1 3
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (1 : ℝ) = 3 by norm_num] at hp
    exact le_trans (by norm_num : (15 : ℝ) ≤ (5 / 2 : ℝ) ^ 3) hp
  have h12 : (50000 : ℝ) < Real.exp 12 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) h3 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (3 : ℝ) = 12 by norm_num] at hp
    exact lt_of_lt_of_le (by norm_num : (50000 : ℝ) < (15 : ℝ) ^ 4) hp
  have h108 : (50000 : ℝ) ^ 9 < Real.exp 108 := by
    have hp := pow_lt_pow_left₀ h12 (by norm_num : (0 : ℝ) ≤ 50000) (by norm_num : 9 ≠ 0)
    rwa [← Real.exp_nat_mul, show ((9 : ℕ) : ℝ) * (12 : ℝ) = 108 by norm_num] at hp
  exact lt_of_lt_of_le h108 (Real.exp_le_exp.mpr (by norm_num))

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

private noncomputable def witnessPoly (N : ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) ^ (41313 * N) *
    ∏ j : Fin 9, monicCheb (cs j) (ms j * N)

private lemma witnessPoly_admissible (N : ℕ) :
    (witnessPoly N).Monic ∧
      ((witnessPoly N).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card =
        (witnessPoly N).natDegree := by
  unfold witnessPoly
  have hpow_eq : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N) =
      ∏ _i ∈ Finset.range (41313 * N), (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have h1m : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).Monic := by
    rw [hpow_eq]; exact prod_X_sub_C_monic _ _
  have h1r : (((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).roots.filter
      fun x => x ∈ Icc (-1 : ℝ) 1).card =
      ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).natDegree := by
    rw [hpow_eq, prod_X_sub_C_natDegree]
    exact prod_X_sub_C_roots_card_Icc _ _ (fun _ _ => ⟨by norm_num, le_rfl⟩)
  have h2 := admissible_finset_prod Finset.univ (fun j : Fin 9 => monicCheb (cs j) (ms j * N))
    (fun j _ => monicCheb_monic (cs j) (ms j * N))
    (fun j _ => monicCheb_roots_card_Icc (cs_bounds j).1 (by linarith [(cs_bounds j).2]) (ms j * N))
  exact admissible_mul h1m h2.1 h1r h2.2

private lemma witnessPoly_ne_one {N : ℕ} (hN : 1 ≤ N) : witnessPoly N ≠ 1 := by
  have hpow_eq : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N) =
      ∏ _i ∈ Finset.range (41313 * N), (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have h1m : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).Monic := by
    rw [hpow_eq]; exact prod_X_sub_C_monic _ _
  have h2m : (∏ j : Fin 9, monicCheb (cs j) (ms j * N)).Monic :=
    (admissible_finset_prod Finset.univ (fun j : Fin 9 => monicCheb (cs j) (ms j * N))
      (fun j _ => monicCheb_monic (cs j) (ms j * N))
      (fun j _ => monicCheb_roots_card_Icc (cs_bounds j).1
        (by linarith [(cs_bounds j).2]) (ms j * N))).1
  have hdeg_pos : 0 < (witnessPoly N).natDegree := by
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

private noncomputable def totalBad (N : ℕ) : Set ℝ :=
  Ioo (-1 / 40 : ℝ) (18099 / 10000) ∪
    ⋃ j : Fin 9, badSet (cs j) (ms j * N) (1 / 100000)

private lemma sublevel_subset_totalBad {N : ℕ} (hN : 230 ≤ N) :
    {x : ℝ | |(witnessPoly N).eval x| < 1} ⊆ totalBad N := by
  intro x hx
  by_contra hnot
  have hx_out : x ∉ Ioo (-1 / 40 : ℝ) (18099 / 10000) := fun h => hnot (Or.inl h)
  have hx_bad : ∀ j : Fin 9, x ∉ badSet (cs j) (ms j * N) (1 / 100000) :=
    fun j h => hnot (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
  have hU : (1 / 2 : ℝ) ≤ U_int x := U_int_ge_half hx_out
  have hx_ne1 : x ≠ 1 := by
    intro h1
    apply hx_out
    rw [h1]
    constructor <;> norm_num
  have habs1_pos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx_ne1)
  have hfac1 : |((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).eval x| =
      Real.exp (((41313 * N : ℕ) : ℝ) * Real.log |x - 1|) := by
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      abs_pow, Real.exp_nat_mul, Real.exp_log habs1_pos]
  have hfac2 : (2 / 100000 : ℝ) ^ 9 *
      Real.exp (∑ j : Fin 9, ((ms j * N : ℕ) : ℝ) * chebPot (cs j) x) ≤
      |(∏ j : Fin 9, monicCheb (cs j) (ms j * N)).eval x| := by
    rw [Polynomial.eval_prod, Finset.abs_prod]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 9)),
        2 * (1 / 100000 : ℝ) * Real.exp (((ms j * N : ℕ) : ℝ) * chebPot (cs j) x) ≤
          |(monicCheb (cs j) (ms j * N)).eval x| := fun j _ =>
      abs_eval_monicCheb_ge (cs_bounds j).1
        (Nat.succ_le_of_lt (Nat.mul_pos (ms_pos j) (by omega)))
        (by norm_num) (hx_bad j)
    have hprod := finset_prod_le_prod Finset.univ
      (fun j _ => mul_nonneg (by norm_num) (Real.exp_pos _).le) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum] at hprod
    simpa only [show (2 : ℝ) * (1 / 100000 : ℝ) = 2 / 100000 by norm_num] using hprod
  have hprod_eval : |(witnessPoly N).eval x| =
      |((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (41313 * N)).eval x| *
        |(∏ j : Fin 9, monicCheb (cs j) (ms j * N)).eval x| := by
    unfold witnessPoly
    rw [Polynomial.eval_mul, abs_mul]
  have hexp_eq : ((41313 * N : ℕ) : ℝ) * Real.log |x - 1| +
      ∑ j : Fin 9, ((ms j * N : ℕ) : ℝ) * chebPot (cs j) x = (N : ℝ) * U_int x := by
    unfold U_int
    rw [mul_add, Finset.mul_sum]
    have hsum_eq : ∑ j : Fin 9, ((ms j * N : ℕ) : ℝ) * chebPot (cs j) x =
        ∑ j : Fin 9, (N : ℝ) * ((ms j : ℝ) * chebPot (cs j) x) :=
      Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsum_eq]
    push_cast
    ring
  have hNR : (230 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNU : (115 : ℝ) ≤ (N : ℝ) * U_int x := by nlinarith only [hNR, hU]
  have hge : (2 / 100000 : ℝ) ^ 9 * Real.exp 115 ≤ |(witnessPoly N).eval x| := by
    rw [hprod_eval, hfac1]
    calc (2 / 100000 : ℝ) ^ 9 * Real.exp 115
        ≤ (2 / 100000 : ℝ) ^ 9 * Real.exp ((N : ℝ) * U_int x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNU) (by positivity)
      _ = Real.exp (((41313 * N : ℕ) : ℝ) * Real.log |x - 1|) *
          ((2 / 100000 : ℝ) ^ 9 *
            Real.exp (∑ j : Fin 9, ((ms j * N : ℕ) : ℝ) * chebPot (cs j) x)) := by
          rw [← hexp_eq, Real.exp_add]; ring
      _ ≤ Real.exp (((41313 * N : ℕ) : ℝ) * Real.log |x - 1|) *
          |(∏ j : Fin 9, monicCheb (cs j) (ms j * N)).eval x| :=
          mul_le_mul_of_nonneg_left hfac2 (Real.exp_pos _).le
  have hgt1 : (1 : ℝ) < (2 / 100000 : ℝ) ^ 9 * Real.exp 115 := by
    have hmul1 : (2 / 100000 : ℝ) ^ 9 * (50000 : ℝ) ^ 9 = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 : ℝ) = (2 / 100000 : ℝ) ^ 9 * (50000 : ℝ) ^ 9 := hmul1.symm
      _ < (2 / 100000 : ℝ) ^ 9 * Real.exp 115 :=
          mul_lt_mul_of_pos_left exp_115_gt (by positivity)
  have hx' : |(witnessPoly N).eval x| < 1 := hx
  linarith only [hge, hgt1, hx']

/-- `ENNReal.ofReal` distributes over finite sums of nonnegative real numbers. -/
lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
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
  simp only [cs, negRat, Fin.val_zero, Fin.val_succ, Nat.cast_ofNat]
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

private lemma volume_witnessPoly_lt {N : ℕ} (hN : 230 ≤ N) :
    volume {x : ℝ | |(witnessPoly N).eval x| < 1} < (1.835 : ℝ≥0∞) := by
  have hunion : (⋃ j : Fin 9, badSet (cs j) (ms j * N) (1 / 100000)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin 9)), badSet (cs j) (ms j * N) (1 / 100000) := by
    ext x; simp
  have hbad_le : volume (⋃ j : Fin 9, badSet (cs j) (ms j * N) (1 / 100000)) ≤
      ENNReal.ofReal (∑ j : Fin 9, Real.pi * ((cs j + 1) / 2) * (1 / 100000)) := by
    rw [hunion]
    calc volume (⋃ j ∈ (Finset.univ : Finset (Fin 9)),
            badSet (cs j) (ms j * N) (1 / 100000))
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin 9)),
            volume (badSet (cs j) (ms j * N) (1 / 100000)) :=
          volume_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 9)),
            ENNReal.ofReal (Real.pi * ((cs j + 1) / 2) * (1 / 100000)) :=
          Finset.sum_le_sum fun j _ =>
            volume_badSet_le
              (Nat.succ_le_of_lt (Nat.mul_pos (ms_pos j) (by omega)))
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
  calc volume {x : ℝ | |(witnessPoly N).eval x| < 1}
      ≤ volume (totalBad N) := measure_mono (sublevel_subset_totalBad hN)
    _ ≤ volume (Ioo (-1 / 40 : ℝ) (18099 / 10000)) +
        volume (⋃ j : Fin 9, badSet (cs j) (ms j * N) (1 / 100000)) :=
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
      ⟨witnessPoly 230, (witnessPoly_admissible 230).1,
        witnessPoly_ne_one (by decide), (witnessPoly_admissible 230).2⟩)
    (volume_witnessPoly_lt (by decide))

end Erdos1038
