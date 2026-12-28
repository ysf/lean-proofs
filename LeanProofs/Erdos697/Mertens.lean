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

/-- Elementary upper bound `log 4 ≤ 2` (from `log 4 = 2 * log 2 < 2`). -/
lemma log4_le_two : Real.log (4 : ℝ) ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [log2_lt_one]

/-- For every `T ≥ 1`, `T - 1 ≤ log ⌊exp T⌋ ≤ T`. -/
lemma log_floor_exp_bounds {T : ℝ} (hT : 1 ≤ T) :
    T - 1 ≤ Real.log ((Nat.floor (Real.exp T) : ℕ) : ℝ) ∧
    Real.log ((Nat.floor (Real.exp T) : ℕ) : ℝ) ≤ T := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbig := he1.trans (Real.exp_le_exp.mpr hT)
  have h1 : Real.exp (T - 1) + 1 ≤ Real.exp T := by
    rw [Real.exp_sub]
    have := div_le_div_of_nonneg_left (Real.exp_pos T).le (by norm_num) he1
    linarith
  have hfl_ge : Real.exp (T - 1) ≤ (Nat.floor (Real.exp T) : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.exp T)]
  have hfl_pos := (Real.exp_pos _).trans_le hfl_ge
  refine ⟨?_, ?_⟩
  · calc T - 1 = Real.log (Real.exp (T - 1)) := (Real.log_exp _).symm
      _ ≤ Real.log ((Nat.floor (Real.exp T) : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) hfl_ge
  · calc Real.log ((Nat.floor (Real.exp T) : ℕ) : ℝ) ≤ Real.log (Real.exp T) :=
          Real.log_le_log hfl_pos (Nat.floor_le (Real.exp_pos _).le)
      _ = T := Real.log_exp T

/-- Standard asymptotic: `log m / m^r → 0` as `m → ∞` for every `r > 0`. -/
lemma tendsto_log_div_rpow {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ r) Filter.atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- Standard asymptotic: `(log m)^2 / m^r → 0` as `m → ∞` for every `r > 0`. -/
lemma tendsto_logsq_div_rpow {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ r) Filter.atTop (nhds 0) := by
  have h1 := tendsto_log_div_rpow (show 0 < r / 2 by linarith)
  have h2 := h1.mul h1
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  calc Real.log (m : ℝ) / (m : ℝ) ^ (r / 2) * (Real.log (m : ℝ) / (m : ℝ) ^ (r / 2))
      = (Real.log (m : ℝ)) ^ 2 / ((m : ℝ) ^ (r / 2) * (m : ℝ) ^ (r / 2)) := by ring
    _ = (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ r := by rw [← Real.rpow_add hm_pos, add_halves]

/-- Two-sided block-counting bounds for any `L`-periodic set `T ⊆ ℕ` (`L > 0`):
    `(N / L) * c ≤ |(range N).filter (· ∈ T)| ≤ (N / L) * c + L`, where `c = |(range L).filter (· ∈ T)|`. -/
lemma periodic_card_bounds (T : Set ℕ) [DecidablePred (· ∈ T)] {L : ℕ} (hL : 0 < L)
    (hT : ∀ n, n + L ∈ T ↔ n ∈ T) (N : ℕ) :
    (N / L) * ((Finset.range L).filter (· ∈ T)).card ≤ ((Finset.range N).filter (· ∈ T)).card ∧
    ((Finset.range N).filter (· ∈ T)).card ≤ (N / L) * ((Finset.range L).filter (· ∈ T)).card + L := by
  let F : ℕ → ℕ := fun M => ((Finset.range M).filter (· ∈ T)).card
  let c : ℕ := F L
  have hmono : ∀ {a b}, a ≤ b → F a ≤ F b := fun hab =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hadd : ∀ M, F (M + L) = F M + c := by
    intro M
    have hunion : (Finset.range (M + L)).filter (· ∈ T) =
        (Finset.range L).filter (· ∈ T) ∪ ((Finset.range M).filter (· ∈ T)).image (· + L) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx, hxT⟩
        rcases lt_or_ge x L with hlt | hge
        · exact Or.inl ⟨hlt, hxT⟩
        · refine Or.inr ⟨x - L, ⟨by omega, ?_⟩, Nat.sub_add_cancel hge⟩
          exact (hT (x - L)).mp (by rwa [Nat.sub_add_cancel hge])
      · rintro (⟨hxL, hxT⟩ | ⟨y, ⟨hyM, hyT⟩, rfl⟩)
        · exact ⟨by omega, hxT⟩
        · exact ⟨by omega, (hT y).mpr hyT⟩
    have hdisj : Disjoint ((Finset.range L).filter (· ∈ T))
        (((Finset.range M).filter (· ∈ T)).image (· + L)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨y, _, rfl⟩
      omega
    change ((Finset.range (M + L)).filter (· ∈ T)).card = F M + c
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h), add_comm]
  have hmul : ∀ k, F (k * L) = k * c := by
    intro k
    induction k with
    | zero => simp [F]
    | succ k ih => rw [Nat.add_mul, Nat.one_mul, hadd, ih, Nat.add_mul, Nat.one_mul]
  have hcL : c ≤ L := (Finset.card_filter_le (Finset.range L) (· ∈ T)).trans (by simp)
  have hN_hi : N ≤ (N / L + 1) * L := by
    have := Nat.div_add_mod N L
    have := Nat.mod_lt N hL
    nlinarith
  exact ⟨hmul (N / L) ▸ hmono (Nat.div_mul_le_self N L),
    (hmono hN_hi).trans (by rw [hmul, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hcL _)⟩

/-- Standard real bounds on natural division: `n / d - 1 ≤ ⌊n / d⌋ ≤ n / d` for `d > 0`. -/
lemma natDiv_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) ∧ ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · have h1 : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      nlinarith
    have h1r : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast h1
    have := (div_lt_iff₀ hd_pos).mpr h1r
    linarith
  · rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self n d

/-- Telescoping sum over `Finset.Icc a b` (`a ≤ b`): `∑ k ∈ Icc a b, (f (k+1) - f k) = f (b+1) - f a`. -/
lemma sum_Icc_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (f (k + 1) - f k) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

/-- Reversed telescoping sum over `Finset.Icc a b` (`a ≤ b`): `∑ k ∈ Icc a b, (f k - f (k+1)) = f a - f (b+1)`. -/
lemma sum_Icc_telescope_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  have h := sum_Icc_telescope (fun k => -f k) hab
  have heq : ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) =
      ∑ k ∈ Finset.Icc a b, (-f (k + 1) - -f k) :=
    Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Shifted telescoping sum over `Finset.Icc a b` (`a ≤ b`):
    `∑ j ∈ Icc a b, (f (j - 1) - f j) = f (a - 1) - f b`. -/
lemma sum_Icc_telescope_pred (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (f (j - 1) - f j) = f (a - 1) - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- Finite geometric-series upper bound: `∑ k ∈ Icc a b, r ^ k ≤ r ^ a / (1 - r)` for `0 ≤ r < 1`. -/
lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - r), Finset.sum_mul]
  rcases lt_or_ge b a with hlt | hle
  · simp only [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    exact pow_nonneg hr0 a
  · have htel : ∑ k ∈ Finset.Icc a b, r ^ k * (1 - r) = r ^ a - r ^ (b + 1) := by
      induction b, hle using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton, _root_.pow_succ]; ring
      | succ j hj ih => rw [Finset.sum_Icc_succ_top (by omega), ih, _root_.pow_succ r (j + 1)]; ring
    linarith [pow_nonneg hr0 (b + 1)]

/-- Discrete Abel summation (summation by parts) over `Finset.Icc a (m + 1)` (`a ≤ m + 1`):
    `∑ k ∈ Icc a (m + 1), (A k - A (k - 1)) * g k =
      A (m + 1) * g (m + 1) - A (a - 1) * g a + ∑ k ∈ Icc a m, A k * (g k - g (k + 1))`. -/
lemma abel_summation_Icc (A g : ℕ → ℝ) {a m : ℕ} (ham : a ≤ m + 1) :
    ∑ k ∈ Finset.Icc a (m + 1), (A k - A (k - 1)) * g k =
      A (m + 1) * g (m + 1) - A (a - 1) * g a + ∑ k ∈ Finset.Icc a m, A k * (g k - g (k + 1)) := by
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [Finset.sum_Icc_succ_top (by omega)]; simp; ring
    · have ha : a = 1 := by omega
      subst ha
      rw [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1)]
      simp; ring
  | succ j ih =>
    rcases lt_or_eq_of_le ham with hlt | rfl
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega),
        Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      ring
    · rw [Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _), Finset.sum_empty, Nat.add_sub_cancel]
      ring

/-- Elementary two-sided bound on logarithm increments:
    `(b - a) / b ≤ log b - log a ≤ (b - a) / a` for `0 < a, b`. -/
lemma log_sub_log_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have : (b - a) / b = 1 - a / b := by rw [sub_div, div_self hb.ne']
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have : (b - a) / a = b / a - 1 := by rw [sub_div, div_self ha.ne']
    linarith

/-- Monotonicity of finite real products with nonnegative factors. -/
lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Subadditivity of nonnegative sums over a `Finset.biUnion`. -/
lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (S : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ S.biUnion t, f a ≤ ∑ i ∈ S, ∑ a ∈ t i, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]

/-- Telescoping bound `∑_{p ≤ z} 1 / (p * (p - 1)) ≤ 1`. -/
lemma sum_inv_mul_pred_le (z : ℕ) (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : (Finset.Icc 1 z).filter Nat.Prime ⊆ Finset.Icc 2 z := fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2.two_le, hp.1.2⟩
  have h1 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ j ∈ Finset.Icc 2 z, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 2 z, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => by
            have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            exact div_nonneg zero_le_one (by nlinarith)
      _ = ∑ j ∈ Finset.Icc 2 z, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj2
          rw [hcast]; field_simp [show (j : ℝ) ≠ 0 by linarith, show (j : ℝ) - 1 ≠ 0 by linarith]; ring
  have htel : ∑ j ∈ Finset.Icc 2 z, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) = 1 - 1 / (z : ℝ) := by
    rw [sum_Icc_telescope_pred (fun k => (1 : ℝ) / (k : ℝ)) hz]
    norm_num
  linarith [show (0 : ℝ) ≤ 1 / (z : ℝ) by positivity]

/-- Upper bound `log (n!) ≤ n * log n` for all `n : ℕ`. -/
lemma log_factorial_le (n : ℕ) :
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
  have hpow := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial n)).mp hterm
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
    exact Finset.sum_congr rfl fun m _ => (ArithmeticFunction.vonMangoldt_sum).symm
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
    have hdiv := (natDiv_bounds n (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)).1
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith [show (n : ℝ) * (Λ d / d) = Λ d * ((n : ℝ) / d) by ring]
  have hhigh : Real.log (Nat.factorial n) ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d := by
    rw [← hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdiv := (natDiv_bounds n (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)).2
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
  have hfl := log_factorial_le n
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

/-- Injecting non-prime prime powers `p^k` (`k ≥ 2`) into `(k, p)` bounds the non-prime
    von Mangoldt reciprocal sum by `∑_{k=2}^{⌊log₂ n⌋+2} ∑_{p ≤ n} log p / p^k`. -/
lemma sum_vonMangoldt_not_prime_div_le_double (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d ≤
      ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
        Real.log p / ((p : ℝ) ^ k) := by
  have hnonneg : ∀ x ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime),
      (0 : ℝ) ≤ Real.log x.2 / ((x.2 : ℝ) ^ x.1) := by
    intro ⟨k, p⟩ hkp
    have hp : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hkp).2).1).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) (by positivity)
  rw [← Finset.sum_product']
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
  have hdecomp : ∀ d ∈ S, d.minFac.Prime ∧ 2 ≤ d.minFac.log d ∧ d.minFac ^ (d.minFac.log d) = d := by
    intro d hd
    simp only [S, Finset.mem_filter] at hd
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff d).mp hd.2.2
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      subst hk1; exact hd.2.1 (by simpa using hp)
    have hne1 : p ^ k ≠ 1 := by
      have h2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      omega
    have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
    have hmf := (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
    rw [hmf, Nat.log_pow hp.one_lt k]
    exact ⟨hp, hk2, rfl⟩
  let f : ℕ → ℕ × ℕ := fun d => (d.minFac.log d, d.minFac)
  have hf_maps : ∀ d ∈ S, f d ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime) := by
    intro d hd
    obtain ⟨hp, hk2, hpow⟩ := hdecomp d hd
    have hdn : d ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hk_le : d.minFac.log d ≤ Nat.log 2 n + 2 := by
      have h2n := (Nat.pow_le_pow_left hp.two_le _).trans (hpow.le.trans hdn)
      have hle := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2n
      omega
    have hp_le : d.minFac ≤ n := (Nat.le_self_pow (by omega) _).trans (hpow.le.trans hdn)
    simp only [f, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨⟨hk2, hk_le⟩, ⟨⟨hp.two_le, hp_le⟩, hp⟩⟩
  have hf_inj : Set.InjOn f S := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    obtain ⟨_, _, hpow₁⟩ := hdecomp d₁ hd₁
    obtain ⟨_, _, hpow₂⟩ := hdecomp d₂ hd₂
    simp only [f, Prod.mk.injEq] at hfeq
    rw [← hpow₁, ← hpow₂, hfeq.1, hfeq.2]
  have hval : ∀ d ∈ S, Λ d / d = Real.log (f d).2 / (((f d).2 : ℝ) ^ (f d).1) := by
    intro d hd
    obtain ⟨hp, hk2, hpow⟩ := hdecomp d hd
    conv_lhs => rw [← hpow]
    simp only [f, ArithmeticFunction.vonMangoldt_apply_pow (by omega : d.minFac.log d ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
  calc ∑ d ∈ S, Λ d / d
      = ∑ d ∈ S, (fun x : ℕ × ℕ => Real.log x.2 / ((x.2 : ℝ) ^ x.1)) (f d) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ S.image f, Real.log x.2 / ((x.2 : ℝ) ^ x.1) :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => Real.log x.2 / ((x.2 : ℝ) ^ x.1)) hf_inj).symm
    _ ≤ ∑ x ∈ (Finset.Icc 2 (Nat.log 2 n + 2)) ×ˢ ((Finset.Icc 2 n).filter Nat.Prime),
          Real.log x.2 / ((x.2 : ℝ) ^ x.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_maps) (fun x hx _ => hnonneg x hx)

/-- Pointwise telescoping bound: for every integer `m ≥ 2`,
    `log m / (m * (m - 1)) ≤ 3 * (1 / √(m - 1) - 1 / √m)`. -/
lemma log_div_mul_pred_le_three_sub_inv_sqrt {m : ℕ} (hm : 2 ≤ m) :
    Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (3 : ℝ) * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hs1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hms : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by linarith)
  have hms1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
    Real.mul_self_sqrt (by linarith)
  have hlog_le_sqrt : Real.log m ≤ Real.sqrt m := by
    have hlog4 := log4_le_two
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
      nlinarith [hms, hms1]
    have hsum_pos : 0 < Real.sqrt m + Real.sqrt ((m : ℝ) - 1) := by positivity
    field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
    linarith
  rw [hdiff]
  have hsq_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have hden_le : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) ≤
      3 * (Real.sqrt m * ((m : ℝ) - 1)) := by
    have h1 : (m : ℝ) * Real.sqrt ((m : ℝ) - 1) ≤ 2 * ((m : ℝ) - 1) * Real.sqrt m :=
      mul_le_mul (by linarith) hsq_le hs1.le (by linarith)
    have hexp : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) =
        (m : ℝ) * Real.sqrt ((m : ℝ) - 1) + ((m : ℝ) - 1) * Real.sqrt m := by
      calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))
          = (Real.sqrt m * Real.sqrt m) * Real.sqrt ((m : ℝ) - 1) +
            (Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * Real.sqrt m := by ring
        _ = (m : ℝ) * Real.sqrt ((m : ℝ) - 1) + ((m : ℝ) - 1) * Real.sqrt m := by rw [hms, hms1]
    linarith
  have hstep1 : Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      1 / (Real.sqrt m * ((m : ℝ) - 1)) := by
    calc Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ Real.sqrt m / ((m : ℝ) * ((m : ℝ) - 1)) := by gcongr
      _ = 1 / (Real.sqrt m * ((m : ℝ) - 1)) := by
          rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (mul_ne_zero hs2.ne' (by linarith)),
            ← mul_assoc, hms, one_mul]
  have hstep2 : 1 / (Real.sqrt m * ((m : ℝ) - 1)) ≤
      3 * (1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)))) := by
    rw [mul_one_div, one_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  exact hstep1.trans hstep2

/-- Non-prime contributions to `∑_{d ≤ n} Λ d / d` are uniformly bounded by `3`. -/
lemma sum_vonMangoldt_not_prime_div_le (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d ≤ 3 := by
  have hsub := sum_vonMangoldt_not_prime_div_le_double n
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
      have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      calc ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), (1 / (p : ℝ)) ^ k
          ≤ (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
            sum_Icc_pow_le (by positivity) hr1 2 (Nat.log 2 n + 2)
        _ = (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) := (mul_one_div _ _).symm
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
    calc ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), Real.log p / ((p : ℝ) ^ k)
        = Real.log p * ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 2), (1 / (p : ℝ)) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hsum_pow hlogp
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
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
      · have hcast : ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) =
            ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_congr rfl fun m hm => by
            rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hm).1; omega), Nat.cast_one]
        rw [hcast, sum_Icc_telescope_pred (fun k => (1 : ℝ) / Real.sqrt (k : ℝ)) hn2]
        have : (1 : ℝ) / Real.sqrt ((2 - 1 : ℕ) : ℝ) = 1 := by simp
        linarith [show (0 : ℝ) ≤ 1 / Real.sqrt n by positivity]
    linarith
  exact (hsub.trans hgeom).trans (hsum_all.trans ((Finset.sum_le_sum fun m hm =>
    log_div_mul_pred_le_three_sub_inv_sqrt (Finset.mem_Icc.mp hm).1).trans hsum_tel))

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
  have hlog4 := log4_le_two
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- Abel summation identity relating `∑_{p ≤ n} 1 / p` to `A(k) = ∑_{p ≤ k} log p / p`
    for `n ≥ 2`. -/
lemma sum_primesLE_inv_eq_abel {n : ℕ} (hn : 2 ≤ n) :
    let A : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log p / p
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) =
      A n / Real.log n +
        ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
  intro A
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
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ k ∈ Finset.Icc 2 n, (A k - A (k - 1)) / Real.log k := by
    rw [Finset.sum_filter]
    have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp only [Nat.not_prime_one, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => hA_diff k (Finset.mem_Icc.mp hk).1
  have hA1 : A 1 = 0 := by
    simp only [A]
    have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hx hp
      have hx1 : x = 1 := by omega
      exact Nat.not_prime_one (hx1 ▸ hp)
    rw [this, Finset.sum_empty]
  rw [hsum_eq]
  have h := abel_summation_Icc A (fun k => 1 / Real.log (k : ℝ)) (a := 2) (m := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, hA1] at h
  simpa only [mul_one_div, zero_div, sub_zero] using h

/-- Two-sided comparison of `∑_{k=2}^{n-1} (log(k+1) - log k) / log(k+1)` with
    `log(log n) - log(log 2)` for `n ≥ 3`. -/
lemma sum_log_step_div_log_bounds {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) ≤
      Real.log (Real.log n) - Real.log (Real.log 2) ∧
    Real.log (Real.log n) - Real.log (Real.log 2) ≤
      ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) + 1 / Real.log 2 := by
  have hmono : ∀ k ∈ Finset.Icc 2 (n - 1), 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ k + 1))
    linarith [one_div_le_one_div_of_le hlk hle]
  have htel_inv : ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      1 / Real.log 2 - 1 / Real.log n := by
    have := sum_Icc_telescope_sub (fun k => 1 / Real.log (k : ℝ)) (by omega : 2 ≤ n - 1)
    simpa [show n - 1 + 1 = n by omega] using this
  have htel_ll : Real.log (Real.log n) - Real.log (Real.log 2) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) := by
    have := sum_Icc_telescope (fun k => Real.log (Real.log (k : ℝ))) (by omega : 2 ≤ n - 1)
    simpa [show n - 1 + 1 = n by omega] using this.symm
  constructor
  · rw [htel_ll]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    exact (log_sub_log_bounds
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1)))).1
  · have htel2 : ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤ 1 / Real.log 2 := by
      rw [htel_inv]
      have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith [show (0 : ℝ) ≤ 1 / Real.log n by positivity]
    have hstep : ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), ((Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) +
          (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have ha : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hb : 0 < Real.log (k + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlog_hi := (log_sub_log_bounds ha hb).2
      have hba_le1 : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 := by
        have h1 := (log_sub_log_bounds (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
          (by positivity : (0 : ℝ) < (k + 1 : ℕ))).2
        have h2 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ) = 1 / (k : ℝ) := by push_cast; ring
        have h3 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast (by omega : 1 ≤ k)
        linarith
      have hmul : (Real.log (k + 1 : ℕ) - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
          1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by nlinarith [hmono k hk]
      have halg : (Real.log (k + 1 : ℕ) - Real.log k) / Real.log k =
          (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) +
          (Real.log (k + 1 : ℕ) - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
        ring
      linarith
    rw [Finset.sum_add_distrib] at hstep
    linarith [htel_ll]

/-- **Mertens' Second Theorem** (elementary summation by parts):
    `|∑ p ∈ (Icc 1 n).filter Prime, 1 / p - log (log n)| ≤ 20` for all `n ≥ 3`. -/
theorem abs_sum_primesLE_inv_sub_log_log_le (n : ℕ) (hn : 3 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) - Real.log (Real.log n)| ≤ 20 := by
  let A : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log p / p
  have hsbp : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 / (p : ℝ)) =
      A n / Real.log n +
        ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) :=
    sum_primesLE_inv_eq_abel (by omega)
  let E : ℕ → ℝ := fun k => A k - Real.log k
  have hE := fun k hk => abs_sum_primesLE_log_div_sub_log_le k hk
  have hdecomp : A n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), A k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      (1 + ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) +
      (E n / Real.log n + ∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
    have hlogn : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hAn : A n / Real.log n = 1 + E n / Real.log n := by simp only [E]; field_simp [hlogn]; ring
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
  have hmono : ∀ k ∈ Finset.Icc 2 (n - 1), 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ k + 1))
    linarith [one_div_le_one_div_of_le hlk hle]
  have htel_inv : ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      1 / Real.log 2 - 1 / Real.log n := by
    have := sum_Icc_telescope_sub (fun k => 1 / Real.log (k : ℝ)) (by omega : 2 ≤ n - 1)
    simpa [show n - 1 + 1 = n by omega] using this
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
      calc |∑ k ∈ Finset.Icc 2 (n - 1), E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))|
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1), |E k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), 10 * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_of_nonneg (hmono k hk)]
            exact mul_le_mul_of_nonneg_right (hE k (by have := (Finset.mem_Icc.mp hk).1; omega)) (hmono k hk)
        _ = 10 * ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
            rw [← Finset.mul_sum]
        _ = 10 * (1 / Real.log 2 - 1 / Real.log n) := by rw [htel_inv]
    linarith [show 10 / Real.log n = 10 * (1 / Real.log n) by ring,
      show 10 / Real.log 2 = 10 * (1 / Real.log 2) by ring]
  obtain ⟨hmain_lo, hmain_hi⟩ := sum_log_step_div_log_bounds hn
  have hlog2_lo := log2_gt_two_thirds
  have hlog2_hi := log2_lt_one
  have hll2_lo : -(1 : ℝ) < Real.log (Real.log 2) := by
    have he : Real.exp (-1) < 2 / 3 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    calc -(1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp _).symm
      _ < Real.log (Real.log 2) := Real.log_lt_log (Real.exp_pos _) (he.trans hlog2_lo)
  have hll2_hi := Real.log_neg (by linarith) hlog2_hi
  have hinv_l2 : 1 / Real.log 2 < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h10_l2 : 10 / Real.log 2 < 15 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  rw [hsbp, hdecomp]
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

/-- For `x ≥ 3` and any `N : ℕ`, every prime in `(x, N]` lies in one of the
    doubly exponential blocks `(x^(2^k), x^(2^(k+1))]` for `k < N + 1`. -/
lemma primes_Ioc_subset_dyadic_pow_biUnion {x : ℕ} (hx : 3 ≤ x) (N : ℕ) :
    (Finset.Ioc x N).filter Nat.Prime ⊆
      (Finset.range (N + 1)).biUnion fun k =>
        (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime := by
  let K := N + 1
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range] at hp ⊢
  rcases hp with ⟨⟨hxp, hpN⟩, hprime⟩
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

/-- Single doubly-exponential block bound at `σ = 1 + 1 / log x`: for `x ≥ 3` and `k : ℕ`,
    `∑_{p ∈ (x^(2^k), x^(2^(k+1))]} p^(-(1 + 1 / log x)) ≤ 41 * exp (-(k + 1))`. -/
lemma sum_primes_dyadic_pow_block_rpow_le {x : ℕ} (hx : 3 ≤ x) (k : ℕ) :
    ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
      (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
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
    rw [hlog_ratio, abs_le] at hm
    linarith [log2_lt_one]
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
        have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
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

/-- Elementary prime tail bound at `σ = 1 + 1 / log x`: for all `x ≥ 3` and any `N : ℕ`,
    `∑ p ∈ (Ioc x N).filter Prime, (p : ℝ) ^ (-(1 + 1 / log x)) ≤ 50`. -/
theorem sum_primes_Ioc_rpow_le {x : ℕ} (hx : 3 ≤ x) (N : ℕ) :
    ∑ p ∈ (Finset.Ioc x N).filter Nat.Prime, (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 50 := by
  let K := N + 1
  have hcover := primes_Ioc_subset_dyadic_pow_biUnion hx N
  have hgeom : ∑ k ∈ Finset.range K, Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    have hpow : ∀ k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ k := by
      intro k
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hrange : Finset.range K = Finset.Icc 0 N := by
      ext k; simp only [K, Finset.mem_range, Finset.mem_Icc]; omega
    have he_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hsum := sum_Icc_pow_le (Real.exp_pos (-1 : ℝ)).le (by linarith) 0 N
    rw [pow_zero] at hsum
    calc ∑ k ∈ Finset.range K, Real.exp (-((k + 1 : ℕ) : ℝ))
        = Real.exp (-1) * ∑ k ∈ Finset.Icc 0 N, (Real.exp (-1)) ^ k := by
          rw [hrange]; simp_rw [hpow]; rw [← Finset.mul_sum]
      _ ≤ Real.exp (-1) * (1 / (1 - Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  calc ∑ p ∈ (Finset.Ioc x N).filter Nat.Prime, (p : ℝ) ^ (-(1 + 1 / Real.log x))
      ≤ ∑ p ∈ (Finset.range K).biUnion (fun k => (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime),
          (p : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ p ∈ (Finset.Ioc (x ^ (2 ^ k)) (x ^ (2 ^ (k + 1)))).filter Nat.Prime,
            (p : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        sum_biUnion_le _ _ _ fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ∑ k ∈ Finset.range K, 41 * Real.exp (-((k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ => sum_primes_dyadic_pow_block_rpow_le hx k
    _ = 41 * ∑ k ∈ Finset.range K, Real.exp (-((k + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 41 * 1 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 50 := by norm_num

/-- Elementary bound `m / φ(m) ≤ exp 21 * log m` for all `m ≥ 3`. -/
theorem div_totient_le {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) ≤ Real.exp 21 * Real.log m := by
  have hprod : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
  have hratio : (m : ℝ) / (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [hprod]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [div_mul_eq_div_div, div_self hm_ne, one_div, Finset.prod_inv_distrib]
  rw [hratio]
  have hsub : m.primeFactors ⊆ (Finset.Icc 1 m).filter Nat.Prime := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_of_dvd (by omega) hdvd⟩, hpr⟩
  have hstep1 : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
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
      refine prod_le_prod_real m.primeFactors _ _ (fun p hp => ?_) hterm
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      positivity
    rw [← Real.exp_sum] at hle1
    refine hle1.trans (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    exact add_nonneg (div_nonneg zero_le_one hp0)
      (div_nonneg zero_le_one (mul_nonneg hp0 hp1))
  rw [Finset.sum_add_distrib] at hstep1
  have hsum1 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / (p : ℝ)) ≤ Real.log (Real.log m) + 20 := by
    have := (abs_le.mp (abs_sum_primesLE_inv_sub_log_log_le m hm)).2
    linarith
  have hsum2 := sum_inv_mul_pred_le m (by omega)
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  calc ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 / ((p : ℝ) * ((p : ℝ) - 1)))) := hstep1
    _ ≤ Real.exp (Real.log (Real.log m) + 21) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 21 * Real.log m := by rw [Real.exp_add, Real.exp_log hlogm_pos, mul_comm]

end Erdos697.Mertens
