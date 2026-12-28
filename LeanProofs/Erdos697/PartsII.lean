/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import LeanProofs.Erdos697DeltaLt
public import LeanProofs.Erdos697.Mertens
public import LeanProofs.Erdos697.ProbCRT
public import LeanProofs.Erdos697.EulerPrimeSum
public import LeanProofs.Erdos697.APBounds

/-!
# Erdős Problem 697 (`parts.ii`: `α > 1 / log 2 → δ(m, α) → 1`)

Elementary, zero-PNT, zero-Siegel-Walfisz proof of R. R. Hall's theorem (1992), upper half:
for every `α > 1 / log 2`, `Tendsto (δ · α) atTop (𝓝 1)`.

## Proof outline
Fix `β = (α + 1 / log 2) / 2` so `1 / log 2 < β < α` and `η = β * log 2 - 1 > 0`.
Split the primes into two disjoint ranges:
* `P₁ = (m², ⌊exp(m^β)⌋] ∩ Primes`
* `P₂ = (⌊exp(m^β)⌋, ⌊exp(m^α / 2)⌋] ∩ Primes`

1. **Subset-product coverage on `(ZMod m)ˣ` via `u = 1/2` Parseval:**
   For `S_n = P₁.filter (· ∣ n)`, let `c_n(g)` count subsets `I ⊆ S_n` with `∏_{p ∈ I} p ≡ g (mod m)`,
   and `A(n) = {g ∈ (ZMod m)ˣ | c_n(g) > 0}`.
   By character orthogonality on `(ZMod m)ˣ`:
   `|G \ A(n)| * 2^{|S_n|} ≤ φ(m) * ∑_{χ ≠ 1} ∏_{p ∈ S_n} (1 + Re(χ(p)))`.
   Averaging over `Finset.range (primeProd P₁)` via `ProbCRT.sum_prod_dvd_eq` and applying
   `EulerPrimeSum.sum_re_chi_div_prime_le` gives
   `E[|G \ A(n)| * 2^{ω_{P₁}(n)}] ≤ exp(90) * φ(m)² * (log m)²`.
   Combined with Chebyshev's bound (`ProbCRT.card_omegaIn_dev_le`), almost every `n` satisfies
   `K₀ ≤ ω_{P₁}(n) ≤ K₁` and `|G \ A(n)| ≤ m^{-η/4} * φ(m)`.

2. **Disjoint `P₂` completion via Brun-Titchmarsh (`APBounds.card_ap_coprime_le_bt`):**
   For any good `n₁`, the bad primes `q ∈ P₂` with `q⁻¹ ∉ A(n₁)` fall into at most `m^{-η/4} φ(m)`
   residue classes, each contributing `O((log m) / φ(m))` to `∑ 1/q`, so their total reciprocal sum
   tends to `0`. By Mertens' 2nd theorem (`Mertens.abs_sum_primes_Ioc_inv_sub_le`), the good primes
   `B(n₁) ⊆ P₂` satisfy `∑_{q ∈ B(n₁)} 1/q → ∞`, so the probability that no `q ∈ B(n₁)` divides `n`
   is `∏_{q ∈ B(n₁)} (1 - 1/q) ≤ exp(-∑ 1/q) → 0`.
   Any `q ∈ B(n₁)` with `q ∣ n` and `I ⊆ S_{n₁}` with `∏_{p ∈ I} p ≡ q⁻¹ (mod m)` produces a divisor
   `d = q * ∏_{p ∈ I} p ∣ n` with `d ≡ 1 (mod m)` and `1 < d < exp(m^α)`.
-/

@[expose] public section

open Filter Set Real Finset Nat
open scoped Topology BigOperators

namespace Erdos697.PartsII

/-! ### Elementary utilities -/

/-- Cardinality of `Set.Iio N` as a natural number equals `N`. -/
lemma ncard_Iio (N : ℕ) : (Set.Iio N).ncard = N := by
  rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]
  simp

/-- Canonical embedding of `p` into `(ZMod m)ˣ` when `p.Coprime m`, and `1` otherwise. -/
def coprimeUnit (m p : ℕ) : (ZMod m)ˣ :=
  if h : p.Coprime m then ZMod.unitOfCoprime p h else 1

lemma coprimeUnit_eq {m p : ℕ} (h : p.Coprime m) :
    coprimeUnit m p = ZMod.unitOfCoprime p h := by
  dsimp only [coprimeUnit]; split_ifs; rfl

lemma coe_coprimeUnit {m p : ℕ} (h : p.Coprime m) :
    ((coprimeUnit m p : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
  rw [coprimeUnit_eq h, ZMod.coe_unitOfCoprime]

lemma coe_prod_coprimeUnit {m : ℕ} {I : Finset ℕ} (hI : ∀ p ∈ I, p.Coprime m) :
    ((∏ p ∈ I, coprimeUnit m p : (ZMod m)ˣ) : ZMod m) = ∏ p ∈ I, (p : ZMod m) := by
  rw [show ((∏ p ∈ I, coprimeUnit m p : (ZMod m)ˣ) : ZMod m) =
      (Units.coeHom (ZMod m)) (∏ p ∈ I, coprimeUnit m p) from rfl, map_prod]
  exact Finset.prod_congr rfl fun p hp => coe_coprimeUnit (hI p hp)

/-- Subset products of primes in `P` dividing `n`, viewed inside `(ZMod m)ˣ`. -/
def subsetProds (m : ℕ) (P : Finset ℕ) (n : ℕ) : Finset (ZMod m)ˣ :=
  (P.filter (· ∣ n)).powerset.image (fun I => ∏ p ∈ I, coprimeUnit m p)

lemma card_filter_add_not_range (Q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((Finset.range Q).filter P).card : ℝ) +
      (((Finset.range Q).filter (fun n => ¬ P n)).card : ℝ) = (Q : ℝ) := by
  have h : ((Finset.range Q).filter P).card +
      ((Finset.range Q).filter (fun n => ¬ P n)).card = Q := by
    simpa [Finset.sum_const, Finset.card_range] using
      Finset.sum_filter_add_sum_filter_not (Finset.range Q) P (fun _ => (1 : ℕ))
  exact_mod_cast h

/-- Any prime `p > m²` (with `m ≥ 3`) is coprime to `m`. -/
lemma prime_coprime_of_gt_sq {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hgt : m ^ 2 < p) : p.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
    nlinarith

/-- Product of distinct primes dividing `n` divides `n`. -/
lemma prod_primes_dvd_of_dvd {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hS p (Finset.mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hps]
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp.1 (hs r hr).1).mpr fun heq => hps (heq ▸ hr)
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)

/-- Elementary harmonic tail bound: `∑_{k = a}^b 1 / k ≤ 1 / a + log (b / a)` for `1 ≤ a ≤ b`. -/
lemma sum_Icc_inv_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (show (a : ℝ) ≠ 0 by positivity)]
  | succ j hj ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hstep : 1 / ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
      rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at h1
      have : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / ((j + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    rw [Real.log_div hj1_pos.ne' ha_pos.ne']
    rw [Real.log_div hj_pos.ne' ha_pos.ne'] at ih
    linarith

/-- Bounds on `log (log x)` when `m^r / 2^k - 1 ≤ log x ≤ m^r` and `2 ≤ m^r / 2^k`. -/
lemma log_log_bounds_of_rpow {m : ℕ} {x r : ℝ} (k : ℕ)
    (hm : (0 : ℝ) < m) (hbig : 2 ≤ (m : ℝ) ^ r / (2 : ℝ) ^ k)
    (hlo : (m : ℝ) ^ r / (2 : ℝ) ^ k - 1 ≤ Real.log x) (hhi : Real.log x ≤ (m : ℝ) ^ r) :
    r * Real.log (m : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ Real.log (Real.log x) ∧
    Real.log (Real.log x) ≤ r * Real.log (m : ℝ) := by
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ r := Real.rpow_pos_of_pos hm r
  have hhalf : (m : ℝ) ^ r / (2 : ℝ) ^ (k + 1) ≤ Real.log x := by
    rw [pow_succ, ← div_div]; linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  refine ⟨?_, (Real.log_le_log hlogx_pos hhi).trans_eq (Real.log_rpow hm r)⟩
  have h1 := Real.log_le_log (by positivity) hhalf
  rw [Real.log_div hpow_pos.ne' (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    Real.log_rpow hm r, Real.log_pow] at h1
  have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hk_nn, Mertens.log2_lt_one]

/-- For `m ≥ 3`, `0 ≤ log (log m)`. -/
lemma log_log_nonneg_of_three_le {m : ℕ} (hm3 : 3 ≤ m) :
    0 ≤ Real.log (Real.log (m : ℝ)) := by
  have h3e : Real.exp 1 ≤ (m : ℝ) := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith [Real.exp_one_lt_d9]
  exact Real.log_nonneg ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h3e))

/-- `(a * log m + b) / m ^ c → 0` for any `c > 0`. -/
lemma tendsto_linear_log_div_rpow (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (a * Real.log (m : ℝ) + b) / (m : ℝ) ^ c) atTop (𝓝 0) := by
  have h1 := Mertens.tendsto_log_div_rpow hc
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have h3 : Tendsto (fun m : ℕ => a * (Real.log (m : ℝ) / (m : ℝ) ^ c) + b * (1 / (m : ℝ) ^ c))
      atTop (𝓝 0) := by
    simpa using (h1.const_mul a).add (h2.const_mul b)
  exact h3.congr fun m => by ring

/-- Eventually `log (log m) + C ≤ c * log m` for any `c > 0` and constant `C`. -/
lemma eventually_log_log_add_le_mul_log {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, Real.log (Real.log (m : ℝ)) + C ≤ c * Real.log (m : ℝ) := by
  have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    simp [Real.rpow_one]
  have h1 : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) + C / Real.log (m : ℝ))
      atTop (𝓝 0) := by
    simpa using (hlog_div.comp htend_logm).add (tendsto_const_nhds.div_atTop htend_logm)
  filter_upwards [h1.eventually (gt_mem_nhds hc), eventually_ge_atTop 3] with m hm hm3
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have : (Real.log (Real.log (m : ℝ)) + C) / Real.log (m : ℝ) < c := by convert hm using 1; ring
  exact ((div_lt_iff₀ hlogm_pos).mp this).le

/-- Eventually `(a * log m + b) / (c * log m)^2 < τ` for any `c > 0`, `τ > 0`. -/
lemma eventually_linear_log_div_sq_lt (a b : ℝ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∀ᶠ m : ℕ in atTop, (a * Real.log (m : ℝ) + b) / (c * Real.log (m : ℝ)) ^ 2 < τ := by
  have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => (a / c ^ 2) / Real.log (m : ℝ) +
      (b / c ^ 2) / (Real.log (m : ℝ)) ^ 2) atTop (𝓝 0) := by
    have ht1 := tendsto_const_nhds.div_atTop (a := a / c ^ 2) htend_logm
    have ht2 := tendsto_const_nhds.div_atTop (a := b / c ^ 2)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_logm)
    simpa using ht1.add ht2
  filter_upwards [h1.eventually (gt_mem_nhds hτ), eventually_ge_atTop 3] with m hm hm3
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  convert hm using 1; field_simp [hlogm_pos.ne', hc.ne']

/-- Eventually `(a * log m + b) * m^β < m^α / 2` whenever `β < α`. -/
lemma eventually_linear_log_mul_rpow_lt_half (a b : ℝ) {α β : ℝ} (hβα : β < α) :
    ∀ᶠ m : ℕ in atTop, (a * Real.log (m : ℝ) + b) * (m : ℝ) ^ β < (m : ℝ) ^ α / 2 := by
  filter_upwards [(tendsto_linear_log_div_rpow a b (by linarith : 0 < α - β)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (α - β) := Real.rpow_pos_of_pos hm_pos _
  have hsplit : (m : ℝ) ^ α = (m : ℝ) ^ β * (m : ℝ) ^ (α - β) := by
    rw [← Real.rpow_add hm_pos]; ring_nf
  have hlt2 : a * Real.log (m : ℝ) + b < (m : ℝ) ^ (α - β) / 2 := by
    linarith [(div_lt_iff₀ hpow_pos).mp hm]
  rw [hsplit]; nlinarith [Real.rpow_pos_of_pos hm_pos β]

/-- Finite Cauchy-Schwarz inequality: `(∑ x ∈ s, f x)^2 ≤ s.card * ∑ x ∈ s, (f x)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]; ring
  linarith

/-- For any finite set `B` of primes, `∏ q ∈ B, (1 - 1 / q) ≤ exp (- ∑ q ∈ B, 1 / q)`. -/
lemma prod_one_sub_inv_le_exp_neg_sum {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) :
    ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ Real.exp (-(∑ q ∈ B, (1 : ℝ) / (q : ℝ))) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Mertens.prod_le_prod_real B _ _ (fun q hq => ?_)
    (fun q _ => by linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))])
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hB q hq).two_le
  have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-! ### Density bounds for `δ(m, α)` -/

/-- `δ m α ≤ 1` for every `m` and `α`. -/
lemma delta_le_one (m : ℕ) (α : ℝ) : δ m α ≤ 1 := by
  refine le_of_tendsto (hasDensity_δ m α) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity
    Set.univ N ≤ 1
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ncard_Iio]
  have h1 := Set.ncard_le_ncard
    (s := {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N)
    Set.inter_subset_right (Set.finite_lt_nat N)
  rw [ncard_Iio] at h1
  exact (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast h1)

/-- If `S ⊆ {n | ∃ d, d ≡ 1 [MOD m] ∧ d ∈ (1, exp(m^α)) ∧ d ∣ n}` is `Q`-periodic (`Q > 0`),
    then `((range Q).filter (· ∈ S)).card / Q ≤ δ m α`. -/
lemma periodic_density_le_delta {m Q : ℕ} {α : ℝ} (hQ : 0 < Q)
    (S : Set ℕ) [DecidablePred (· ∈ S)]
    (hper : ∀ n, n + Q ∈ S ↔ n ∈ S)
    (hsub : S ⊆ {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}) :
    (((Finset.range Q).filter (· ∈ S)).card : ℝ) / (Q : ℝ) ≤ δ m α := by
  classical
  set c : ℕ := ((Finset.range Q).filter (· ∈ S)).card
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlim : Tendsto (fun N : ℕ => (c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ))
      atTop (𝓝 ((c : ℝ) / (Q : ℝ))) := by
    have h0 : Tendsto (fun N : ℕ => (c : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine le_of_tendsto_of_tendsto hlim (hasDensity_δ m α) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  change (c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ) ≤
    ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity Set.univ N
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ncard_Iio]
  have hmono_card : ((Finset.range N).filter (· ∈ S)).card ≤
      ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard := by
    rw [← Set.ncard_coe_finset,
      show (↑((Finset.range N).filter (· ∈ S)) : Set ℕ) = S ∩ Set.Iio N by ext x; simp [Set.mem_Iio, and_comm]]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) ((Set.finite_lt_nat N).subset Set.inter_subset_right)
  have hdiv_ge : (N : ℝ) / (Q : ℝ) - 1 ≤ ((N / Q : ℕ) : ℝ) := by
    have h1 : (N : ℝ) < (((N / Q : ℕ) : ℝ) + 1) * Q := by
      exact_mod_cast (show N < (N / Q + 1) * Q by
        have := Nat.div_add_mod N Q; have := Nat.mod_lt N hQ; nlinarith)
    linarith [(div_lt_iff₀ hQ_pos).mpr h1]
  have hlow : ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) ≤
      (({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard : ℝ) :=
    calc ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ)
        ≤ ((N / Q : ℕ) : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg c)
      _ ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := by
          exact_mod_cast (Mertens.periodic_card_bounds S hQ hper N).1
      _ ≤ _ := by exact_mod_cast hmono_card
  rw [le_div_iff₀ hN_pos]
  have hrew : ((c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ)) * (N : ℝ) = ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) := by
    field_simp [hN_pos.ne', hQ_pos.ne']
  linarith

/-! ### Parseval subset-product coverage on `(ZMod m)ˣ` -/

lemma norm_dirichlet_unit_eq_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (u : (ZMod m)ˣ) : ‖χ (u : ZMod m)‖ = 1 := by
  have hmul : χ (u : ZMod m) * χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod m)‖ * ‖χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith [DirichletCharacter.norm_le_one χ (u : ZMod m),
    DirichletCharacter.norm_le_one χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m),
    norm_nonneg (χ (u : ZMod m)), norm_nonneg (χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m))]

/-- For any unit complex number `z`, `‖1 + z‖^2 = 2 * (1 + z.re)`. -/
lemma norm_one_add_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 : ℂ) + z‖ ^ 2 = 2 * (1 + z.re) := by
  have hnsq := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at hnsq
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  linarith

/-- Parseval identity on `(ZMod m)ˣ`: `φ(m) * ∑ g, (c g)^2 = ∑ χ, ‖∑ g, (c g : ℂ) * χ g‖^2`. -/
lemma parseval_zmod_units {m : ℕ} [NeZero m] (c : (ZMod m)ˣ → ℝ) :
    (Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 =
      ∑ χ : DirichletCharacter ℂ m, ‖∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)‖ ^ 2 := by
  let F : DirichletCharacter ℂ m → ℂ := fun χ => ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)
  have hconj : ∀ χ : DirichletCharacter ℂ m,
      starRingEnd ℂ (F χ) = ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ ((g : ZMod m)⁻¹) := fun χ => by
    simp only [F, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
    have hinv_u : ((g⁻¹ : (ZMod m)ˣ) : ZMod m) = (g : ZMod m)⁻¹ :=
      (left_inv_eq_right_inv ((ZMod.inv_mul_eq_one_of_isUnit g.isUnit (g : ZMod m)).mpr rfl)
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm
    have h1 : χ (g : ZMod m) * starRingEnd ℂ (χ (g : ZMod m)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dirichlet_unit_eq_one χ g]; norm_num
    have h2 : χ (g : ZMod m) * χ ((g : ZMod m)⁻¹) = 1 := by
      rw [← hinv_u, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact (inv_eq_of_mul_eq_one_right h1).symm.trans (inv_eq_of_mul_eq_one_right h2)
  have hC : ∑ χ : DirichletCharacter ℂ m, (starRingEnd ℂ (F χ)) * F χ =
      ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 : ℂ) := by
    simp_rw [hconj, F, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ g₁ : (ZMod m)ˣ, ∑ χ : DirichletCharacter ℂ m, ∑ g₂ : (ZMod m)ˣ,
            (c g₁ : ℂ) * χ ((g₁ : ZMod m)⁻¹) * ((c g₂ : ℂ) * χ (g₂ : ZMod m))
        = ∑ g₁ : (ZMod m)ˣ, ∑ g₂ : (ZMod m)ˣ,
            (c g₁ : ℂ) * (c g₂ : ℂ) *
              ∑ χ : DirichletCharacter ℂ m, χ ((g₁ : ZMod m)⁻¹) * χ (g₂ : ZMod m) := by
            refine Finset.sum_congr rfl fun g₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g₂ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ g₁ : (ZMod m)ˣ, ∑ g₂ : (ZMod m)ˣ,
            (c g₁ : ℂ) * (c g₂ : ℂ) * (if g₁ = g₂ then (Nat.totient m : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ g₁.isUnit (g₂ : ZMod m)]
            simp [Units.ext_iff]
      _ = ∑ g₁ : (ZMod m)ˣ, (c g₁ : ℂ) ^ 2 * (Nat.totient m : ℂ) := by
            refine Finset.sum_congr rfl fun g₁ _ => ?_
            rw [Finset.sum_eq_single g₁]
            · simp [sq]
            · intro g₂ _ hne; simp [hne.symm]
            · exact fun h => absurd (Finset.mem_univ g₁) h
      _ = ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 : ℂ) := by
            rw [← Finset.sum_mul, mul_comm]; push_cast; rfl
  have hre := congrArg Complex.re hC
  have hlhs : ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 : ℂ).re =
      (Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 := by norm_cast
  have hrhs : (∑ χ : DirichletCharacter ℂ m, (starRingEnd ℂ (F χ)) * F χ).re =
      ∑ χ : DirichletCharacter ℂ m, ‖F χ‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun χ _ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  linarith

/-- Number of subsets `I ⊆ S` whose `coprimeUnit` product in `(ZMod m)ˣ` equals `g`. -/
def subsetProdCount (m : ℕ) (S : Finset ℕ) (g : (ZMod m)ˣ) : ℝ :=
  ((S.powerset.filter (fun I => (∏ p ∈ I, coprimeUnit m p) = g)).card : ℝ)

/-- Total subset-product multiplicity across `(ZMod m)ˣ` equals `2^|S|`. -/
lemma sum_subsetProdCount_eq (m : ℕ) [NeZero m] (S : Finset ℕ) :
    ∑ g : (ZMod m)ˣ, subsetProdCount m S g = (2 : ℝ) ^ S.card := by
  have h1 : ∑ g : (ZMod m)ˣ,
      (S.powerset.filter (fun I => (∏ p ∈ I, coprimeUnit m p) = g)).card = S.powerset.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun I : Finset ℕ => ∏ p ∈ I, coprimeUnit m p)
      (s := S.powerset) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have h2 : ∑ g : (ZMod m)ˣ, subsetProdCount m S g = (S.powerset.card : ℝ) := by
    simp only [subsetProdCount]; exact_mod_cast h1
  rw [h2, Finset.card_powerset]; norm_cast

/-- Any element outside the image of subset products has zero fiber multiplicity. -/
lemma subsetProdCount_eq_zero_of_not_mem {m : ℕ} (S : Finset ℕ) {g : (ZMod m)ˣ}
    (hg : g ∉ S.powerset.image (fun I => ∏ p ∈ I, coprimeUnit m p)) :
    subsetProdCount m S g = 0 := by
  have hemp : S.powerset.filter (fun I => (∏ p ∈ I, coprimeUnit m p) = g) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun I hI hprod =>
      hg (Finset.mem_image.mpr ⟨I, hI, hprod⟩)
  simp [subsetProdCount, hemp]

/-- Fourier transform of subset-product fiber counts on `(ZMod m)ˣ` equals `∏ p ∈ S, (1 + χ p)`. -/
lemma fourier_subsetProdCount_eq {m : ℕ} [NeZero m]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Coprime m) (χ : DirichletCharacter ℂ m) :
    ∑ g : (ZMod m)ˣ, (subsetProdCount m S g : ℂ) * χ (g : ZMod m) =
      ∏ p ∈ S, (1 + χ (p : ZMod m)) := by
  calc ∑ g : (ZMod m)ˣ, (subsetProdCount m S g : ℂ) * χ (g : ZMod m)
      = ∑ g : (ZMod m)ˣ,
          ∑ _I ∈ S.powerset.filter (fun I => (∏ p ∈ I, coprimeUnit m p) = g), χ (g : ZMod m) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]; simp only [subsetProdCount]; norm_cast
    _ = ∑ g : (ZMod m)ˣ,
          ∑ I ∈ S.powerset.filter (fun I => (∏ p ∈ I, coprimeUnit m p) = g),
            χ ((∏ p ∈ I, coprimeUnit m p : (ZMod m)ˣ) : ZMod m) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun I hI => by
          rw [(Finset.mem_filter.mp hI).2]
    _ = ∑ I ∈ S.powerset, χ ((∏ p ∈ I, coprimeUnit m p : (ZMod m)ˣ) : ZMod m) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = ∑ I ∈ S.powerset, ∏ p ∈ I, χ (p : ZMod m) :=
        Finset.sum_congr rfl fun I hI => by
          rw [coe_prod_coprimeUnit (fun p hp => hS p (Finset.mem_powerset.mp hI hp)), map_prod]
    _ = ∏ p ∈ S, (1 + χ (p : ZMod m)) := by rw [Finset.prod_one_add]

/-- Squared modulus of `∏ p ∈ S, (1 + χ p)` for elements coprime to `m`. -/
lemma norm_sq_prod_one_add_char {m : ℕ} [NeZero m]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Coprime m) (χ : DirichletCharacter ℂ m) :
    ‖∏ p ∈ S, ((1 : ℂ) + χ (p : ZMod m))‖ ^ 2 =
      (2 : ℝ) ^ S.card * ∏ p ∈ S, (1 + (χ (p : ZMod m)).re) := by
  rw [norm_prod, ← Finset.prod_pow]
  have hfactor : ∀ p ∈ S, ‖(1 : ℂ) + χ (p : ZMod m)‖ ^ 2 = 2 * (1 + (χ (p : ZMod m)).re) :=
    fun p hp => norm_one_add_sq (by
      rw [← ZMod.coe_unitOfCoprime p (hS p hp)]
      exact norm_dirichlet_unit_eq_one χ (ZMod.unitOfCoprime p (hS p hp)))
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const]

/-- For any finite set `S` of primes all coprime to `m` (`m ≥ 1`), define the set of subset products
    in `(ZMod m)ˣ` via `unitOfCoprime`. The number of uncovered residue classes `g ∉ A(S)` satisfies
    the exact Parseval bound:
    `|(ZMod m)ˣ \ A(S)| * 2^|S| ≤ φ(m) * ∑_{χ ≠ 1} ∏_{p ∈ S} (1 + (χ p).re)`. -/
theorem card_uncovered_units_mul_two_pow_le {m : ℕ} [NeZero m]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Coprime m) :
    let u : ℕ → (ZMod m)ˣ := fun p =>
      if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
    let A : Finset (ZMod m)ˣ := S.powerset.image (fun I => ∏ p ∈ I, u p)
    (((Finset.univ \ A).card : ℝ) * (2 : ℝ) ^ S.card) ≤
      (Nat.totient m : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
          ∏ p ∈ S, (1 + (χ (p : ZMod m)).re) := by
  classical
  intro u A
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  set S_χ := (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)
  let c : (ZMod m)ˣ → ℝ := subsetProdCount m S
  let F : DirichletCharacter ℂ m → ℂ := fun χ => ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)
  have hF_eval : ∀ χ : DirichletCharacter ℂ m, F χ = ∏ p ∈ S, (1 + χ (p : ZMod m)) :=
    fourier_subsetProdCount_eq S hS
  have hF1 : ‖F 1‖ ^ 2 = ((2 : ℝ) ^ S.card) ^ 2 := by
    rw [hF_eval 1]
    have hprod1 : ∏ p ∈ S, (1 + (1 : DirichletCharacter ℂ m) (p : ZMod m)) = ((2 : ℝ) ^ S.card : ℂ) := by
      have h1 : ∀ p ∈ S, (1 : DirichletCharacter ℂ m) (p : ZMod m) = 1 := fun p hp =>
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p m).mpr (hS p hp))
      rw [Finset.prod_congr rfl fun p hp => by rw [h1 p hp], Finset.prod_const]; norm_num
    rw [hprod1, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsplit_chi : ∑ χ : DirichletCharacter ℂ m, ‖F χ‖ ^ 2 =
      ((2 : ℝ) ^ S.card) ^ 2 + ∑ χ ∈ S_χ, ‖F χ‖ ^ 2 := by
    have hunion : (Finset.univ : Finset (DirichletCharacter ℂ m)) = insert 1 S_χ := by
      ext χ; simp only [S_χ, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne χ 1
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert (by simp [S_χ]), hF1]
  have hsum_A : ∑ g ∈ A, c g = (2 : ℝ) ^ S.card := by
    rw [← sum_subsetProdCount_eq m S]
    exact Finset.sum_subset (Finset.subset_univ A) fun g _ hgA =>
      subsetProdCount_eq_zero_of_not_mem S hgA
  have hcs : ((2 : ℝ) ^ S.card) ^ 2 ≤ (A.card : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 :=
    calc ((2 : ℝ) ^ S.card) ^ 2 = (∑ g ∈ A, c g) ^ 2 := by rw [hsum_A]
      _ ≤ (A.card : ℝ) * ∑ g ∈ A, (c g) ^ 2 := sq_sum_le_card_mul_sum_sq A c
      _ ≤ (A.card : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
  have hA_compl : (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = (Nat.totient m : ℝ) := by
    have h1 : A.card + (Finset.univ \ A).card = Nat.totient m := by
      rw [← ZMod.card_units_eq_totient m, ← Finset.card_univ, Finset.card_sdiff, Finset.inter_univ]
      exact Nat.add_sub_of_le (Finset.card_le_univ A)
    exact_mod_cast h1
  set E : ℝ := ∑ χ ∈ S_χ, ‖F χ‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_phi : (Nat.totient m : ℝ) * ((2 : ℝ) ^ S.card) ^ 2 ≤
      (A.card : ℝ) * (((2 : ℝ) ^ S.card) ^ 2 + E) :=
    calc (Nat.totient m : ℝ) * ((2 : ℝ) ^ S.card) ^ 2
        ≤ (Nat.totient m : ℝ) * ((A.card : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hphi_pos.le
      _ = (A.card : ℝ) * ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2) := by ring
      _ = (A.card : ℝ) * (((2 : ℝ) ^ S.card) ^ 2 + E) := by rw [parseval_zmod_units c, hsplit_chi]
  have hbound_E : ((Finset.univ \ A).card : ℝ) * ((2 : ℝ) ^ S.card) ^ 2 ≤ (Nat.totient m : ℝ) * E := by
    have hnn : 0 ≤ ((Finset.univ \ A).card : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) hE_nn
    nlinarith [hA_compl, hcs_phi, hnn]
  have hE_eq : E = (2 : ℝ) ^ S.card * ∑ χ ∈ S_χ, ∏ p ∈ S, (1 + (χ (p : ZMod m)).re) := by
    simp only [E, hF_eval, norm_sq_prod_one_add_char S hS, ← Finset.mul_sum]
  rw [hE_eq] at hbound_E
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  nlinarith

/-! ### Dyadic Brun-Titchmarsh prime reciprocal bound in an arithmetic progression -/

/-- Cover primes in `(x₁, x₂]` congruent to `r (mod m)` by dyadic blocks `(2^k, 2^(k+1)]`. -/
lemma dyadic_prime_ap_cover (m x₁ x₂ r : ℕ) :
    (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) ⊆
      (Finset.Icc (Nat.log 2 x₁) (Nat.log 2 x₂)).biUnion fun k =>
        (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) := by
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc] at hq ⊢
  rcases hq with ⟨⟨hq1, hq2⟩, hpr, hmod⟩
  let k := Nat.log 2 (q - 1)
  have hq_ge2 : 2 ≤ q := hpr.two_le
  have hlo : 2 ^ k ≤ q - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : q - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q - 1)
  exact ⟨k, ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩,
    ⟨by omega, by omega⟩, hpr, hmod⟩

/-- Lower bound `log (2^(k/3) / m) ≥ k / 25` when `m ≥ 1`, `k ≥ 9`, and `m^2 ≤ 2 * 2^(k/3)`. -/
lemma log_dyadic_sieve_ratio_ge {m k : ℕ} (hm : 1 ≤ m) (hk9 : 9 ≤ k)
    (hm2_le : m ^ 2 ≤ 2 * 2 ^ (k / 3)) :
    (k : ℝ) / 25 ≤ Real.log (((2 ^ (k / 3) : ℕ) : ℝ) / (m : ℝ)) := by
  set z := 2 ^ (k / 3)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz_pos : (0 : ℝ) < z := by positivity
  have hsq_ge : (z : ℝ) / 2 ≤ ((z : ℝ) / (m : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (m : ℝ) ^ 2 ≤ 2 * (z : ℝ) := by exact_mod_cast hm2_le
    nlinarith
  have hlog_sq := Real.log_le_log (by positivity) hsq_ge
  rw [Real.log_pow, Real.log_div hz_pos.ne' (by norm_num),
    show Real.log (z : ℝ) = ((k / 3 : ℕ) : ℝ) * Real.log 2 by
      simp only [z, Nat.cast_pow, Real.log_pow]; norm_num] at hlog_sq
  have hk3_ge : (4 / 27 : ℝ) * (k : ℝ) ≤ ((k / 3 : ℕ) : ℝ) - 1 := by
    have h1r : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show k ≤ 3 * (k / 3) + 2 by omega)
    have hk9r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
    linarith
  have hprod : (8 / 81 : ℝ) * (k : ℝ) ≤ (((k / 3 : ℕ) : ℝ) - 1) * Real.log 2 := by
    nlinarith [Mertens.log2_gt_two_thirds, show (0 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) - 1 by nlinarith]
  linarith

/-- Elementary bound `φ(m) * k ≤ 8 * 2^(k/3)` when `k ≥ 9` and `m^2 ≤ 2 * 2^(k/3)`. -/
lemma totient_mul_le_eight_dyadic {m k : ℕ} (hk9 : 9 ≤ k)
    (hm2_le : m ^ 2 ≤ 2 * 2 ^ (k / 3)) :
    (Nat.totient m : ℝ) * (k : ℝ) ≤ 8 * ((2 ^ (k / 3) : ℕ) : ℝ) := by
  set z := 2 ^ (k / 3)
  have hk2_le : k ^ 2 ≤ 32 * z := by
    have hind : ∀ j : ℕ, 3 ≤ j → (3 * j + 2) ^ 2 ≤ 32 * 2 ^ j := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ t ht ih =>
        rw [pow_succ 2 t]
        have : (3 * (t + 1) + 2) ^ 2 ≤ 2 * (3 * t + 2) ^ 2 := by nlinarith
        nlinarith
    exact (Nat.pow_le_pow_left (by omega : k ≤ 3 * (k / 3) + 2) 2).trans
      (hind (k / 3) (by omega))
  have hmk_sq : (m * k) ^ 2 ≤ (8 * z) ^ 2 := by
    rw [mul_pow, show (8 * z) ^ 2 = (2 * z) * (32 * z) by ring]
    exact Nat.mul_le_mul hm2_le hk2_le
  have hphik : Nat.totient m * k ≤ 8 * z :=
    (Nat.mul_le_mul_right k (Nat.totient_le m)).trans (by nlinarith)
  exact_mod_cast hphik

/-- Single dyadic Brun-Titchmarsh reciprocal prime sum bound on `(2^k, 2^(k+1)]`. -/
lemma sum_primes_ap_dyadic_inv_le {m k : ℕ} (hm : 3 ≤ m) (hk9 : 9 ≤ k)
    (hm2_le : m ^ 2 ≤ 2 * 2 ^ (k / 3)) (r : ℕ) :
    ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
        (1 : ℝ) / (q : ℝ) ≤
      100 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  let z := 2 ^ (k / 3)
  have hz_ge_2m : 2 * m ≤ z := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · exact (by norm_num : 2 * 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have : 4 * m ≤ m ^ 2 := by nlinarith
      omega
  have hsub_sieve : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) ⊆
      (Finset.Icc 1 (2 ^ (k + 1))).filter (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    rcases hq with ⟨⟨hlo, hhi⟩, hpr, hmod⟩
    refine ⟨⟨hpr.one_le, hhi⟩, hmod, ?_⟩
    unfold APBounds.sieveProd
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp_le : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hz_le_2k : z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k 3)
    exact (Nat.coprime_primes hp_pr hpr).mpr (by omega)
  have hcard_le : (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).card : ℝ) ≤
      ((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2 :=
    (by exact_mod_cast Finset.card_le_card hsub_sieve : _ ≤ _).trans
      (APBounds.card_ap_coprime_le_bt hm1 r (2 ^ (k + 1)) hz_ge_2m)
  have hlog_zm : (k : ℝ) / 25 ≤ Real.log ((z : ℝ) / (m : ℝ)) :=
    log_dyadic_sieve_ratio_ge hm1 hk9 hm2_le
  have hmk_le : (Nat.totient m : ℝ) * (k : ℝ) ≤ 8 * (z : ℝ) :=
    totient_mul_le_eight_dyadic hk9 hm2_le
  have herr_term : (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) ≤ 8 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
    have hz3_le : (z : ℝ) ^ 3 ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show z ^ 3 ≤ 2 ^ k by
        simp only [z, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have hz_pos : (0 : ℝ) < z := by positivity
    calc (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ)
        ≤ 1 / (z : ℝ) := by rw [div_le_div_iff₀ h2k_pos hz_pos]; nlinarith
      _ ≤ 8 / ((Nat.totient m : ℝ) * (k : ℝ)) := by rw [div_le_div_iff₀ hz_pos (by positivity)]; linarith
  have hmain_term : (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))) /
        ((2 ^ k : ℕ) : ℝ) ≤ 50 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
    have h2eq : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    rw [h2eq, div_right_comm, mul_div_cancel_right₀ _ h2k_pos.ne']
    calc (2 : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))
        ≤ 2 / ((Nat.totient m : ℝ) * ((k : ℝ) / 25)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_zm hphi_pos.le)
      _ = 50 / ((Nat.totient m : ℝ) * (k : ℝ)) := by field_simp [hphi_pos.ne', hk_pos.ne']; ring
  calc ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ)
      ≤ ∑ _q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
          (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
        Finset.sum_le_sum fun q hq =>
          one_div_le_one_div_of_le h2k_pos (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1.le)
    _ = (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).card : ℝ) /
          ((2 ^ k : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2) /
          ((2 ^ k : ℕ) : ℝ) := div_le_div_of_nonneg_right hcard_le h2k_pos.le
    _ = (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))) / ((2 ^ k : ℕ) : ℝ) +
        (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) := add_div _ _ _
    _ ≤ 50 / ((Nat.totient m : ℝ) * (k : ℝ)) + 8 / ((Nat.totient m : ℝ) * (k : ℝ)) :=
        add_le_add hmain_term herr_term
    _ ≤ 100 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Harmonic sum over dyadic indices `[⌊log₂ x₁⌋, ⌊log₂ x₂⌋]` bounded by
    `log (log x₂) - log (log x₁) + 3` for `2 ≤ x₁ ≤ x₂`. -/
lemma sum_Icc_log2_inv_le {x₁ x₂ : ℕ} (hx₁ : 2 ≤ x₁) (h12 : x₁ ≤ x₂) :
    ∑ k ∈ Finset.Icc (Nat.log 2 x₁) (Nat.log 2 x₂), (1 : ℝ) / (k : ℝ) ≤
      Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3 := by
  set k₁ := Nat.log 2 x₁
  set k₂ := Nat.log 2 x₂
  have hk1_ge1 : 1 ≤ k₁ := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ x₁)
  have hk1_le : k₁ ≤ k₂ := Nat.log_mono_right h12
  have h1 := sum_Icc_inv_le hk1_ge1 hk1_le
  have hinv_le : (1 : ℝ) / (k₁ : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < k₁))]; exact_mod_cast hk1_ge1
  have hlogx1_pos : 0 < Real.log x₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < x₁))
  have hlogx2_pos : 0 < Real.log x₂ := Real.log_pos (by exact_mod_cast (by omega : 1 < x₂))
  have hk1_pos : (0 : ℝ) < k₁ := by exact_mod_cast (show 0 < k₁ by omega)
  have hk2_pos : (0 : ℝ) < k₂ := by exact_mod_cast (show 0 < k₂ by omega)
  have hratio_le : ((k₂ : ℝ) / (k₁ : ℝ)) ≤ 2 * (Real.log x₂ / Real.log x₁) := by
    have hlo1 : Real.log x₁ ≤ ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 :=
      calc Real.log x₁ ≤ Real.log ((2 ^ (k₁ + 1) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < x₁))
              (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) x₁).le)
        _ = ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hhi2 : (k₂ : ℝ) * Real.log 2 ≤ Real.log x₂ :=
      calc (k₂ : ℝ) * Real.log 2 = Real.log ((2 ^ k₂ : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]; norm_num
        _ ≤ Real.log x₂ := Real.log_le_log (by positivity)
            (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : x₂ ≠ 0))
    have hk1_2 : ((k₁ + 1 : ℕ) : ℝ) ≤ 2 * (k₁ : ℝ) := by
      exact_mod_cast (show k₁ + 1 ≤ 2 * k₁ by omega)
    have hmul : (k₂ : ℝ) * Real.log x₁ ≤ 2 * (k₁ : ℝ) * Real.log x₂ :=
      calc (k₂ : ℝ) * Real.log x₁
          ≤ (k₂ : ℝ) * (((k₁ + 1 : ℕ) : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlo1 (Nat.cast_nonneg _)
        _ = ((k₁ + 1 : ℕ) : ℝ) * ((k₂ : ℝ) * Real.log 2) := by ring
        _ ≤ (2 * (k₁ : ℝ)) * Real.log x₂ :=
            mul_le_mul hk1_2 hhi2 (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le)
              (by positivity)
    rw [div_le_iff₀ hk1_pos,
      show 2 * (Real.log x₂ / Real.log x₁) * (k₁ : ℝ) = (2 * (k₁ : ℝ) * Real.log x₂) / Real.log x₁ by ring,
      le_div_iff₀ hlogx1_pos]
    exact hmul
  have hlr := Real.log_le_log (div_pos hk2_pos hk1_pos) hratio_le
  rw [Real.log_mul (by norm_num) (div_pos hlogx2_pos hlogx1_pos).ne',
    Real.log_div hlogx2_pos.ne' hlogx1_pos.ne'] at hlr
  linarith [Mertens.log2_lt_one]

/-- **Dyadic Brun-Titchmarsh prime reciprocal bound in a single residue class**:
    for `m ≥ 3`, `x₁ ≤ x₂` with `x₁ ≥ m ^ 6`, and any `r : ℕ`:
    `∑ q ∈ (Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), 1 / q ≤
      (100 / φ(m)) * (log (log x₂) - log (log x₁) + 3)`. -/
theorem sum_primes_ap_inv_le {m x₁ x₂ : ℕ} (hm : 3 ≤ m)
    (hx₁ : m ^ 6 ≤ x₁) (h12 : x₁ ≤ x₂) (r : ℕ) :
    ∑ q ∈ (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ) ≤
      (100 / (Nat.totient m : ℝ)) * (Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3) := by
  have hm1 : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
  have h729 : 3 ^ 6 ≤ x₁ := (Nat.pow_le_pow_left hm 6).trans hx₁
  set k₁ := Nat.log 2 x₁
  set k₂ := Nat.log 2 x₂
  have hk1_ge9 : 9 ≤ k₁ := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 9 ≤ x₁)
  have hblock : ∀ k ∈ Finset.Icc k₁ k₂,
      ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        100 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
    intro k hk
    have hk_ge : k₁ ≤ k := (Finset.mem_Icc.mp hk).1
    have hm2_le : m ^ 2 ≤ 2 * 2 ^ (k / 3) := by
      have hcube : m ^ 6 < (2 * 2 ^ (k / 3)) ^ 3 := by
        have h1 : x₁ < 2 ^ (k₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) x₁
        have h2 : 2 ^ (k₁ + 1) ≤ 2 ^ (3 * (k / 3) + 3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (3 * (k / 3) + 3) = (2 * 2 ^ (k / 3)) ^ 3 := by
          rw [pow_add, mul_comm 3 (k / 3), pow_mul, mul_pow]; norm_num; ring
        omega
      by_contra hgt; push Not at hgt
      have : (2 * 2 ^ (k / 3)) ^ 3 < (m ^ 2) ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num)
      have : (m ^ 2) ^ 3 = m ^ 6 := by ring
      omega
    exact sum_primes_ap_dyadic_inv_le hm (hk1_ge9.trans hk_ge) hm2_le r
  calc ∑ q ∈ (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ (Finset.Icc k₁ k₂).biUnion
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])),
          (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (dyadic_prime_ap_cover m x₁ x₂ r) fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂,
          ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
            (1 : ℝ) / (q : ℝ) :=
        Mertens.sum_biUnion_le _ _ _ fun _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc k₁ k₂, 100 / ((Nat.totient m : ℝ) * (k : ℝ)) :=
        Finset.sum_le_sum hblock
    _ = (100 / (Nat.totient m : ℝ)) * ∑ k ∈ Finset.Icc k₁ k₂, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (100 / (Nat.totient m : ℝ)) * (Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3) :=
        mul_le_mul_of_nonneg_left (sum_Icc_log2_inv_le (by omega) h12) (by positivity)

/-! ### Average Parseval coverage over `P₁` -/

/-- Average over `Finset.range (primeProd P₁)` of `|(ZMod m)ˣ \ A(n)| * 2^{ω_{P₁}(n)}` is bounded by
    `exp 90 * φ(m)^2 * (log m)^2`. -/
theorem avg_uncovered_mul_two_pow_le {m x₁ : ℕ} [NeZero m] (hm : 3 ≤ m) (hx₁ : m ^ 2 ≤ x₁) :
    let P₁ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
    let u : ℕ → (ZMod m)ˣ := fun p => if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
    let A : ℕ → Finset (ZMod m)ˣ := fun n =>
      (P₁.filter (· ∣ n)).powerset.image (fun I => ∏ p ∈ I, u p)
    ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
        (((Finset.univ \ A n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n)) ≤
      (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log m) ^ 2) := by
  classical
  intro P₁ u A
  set S_χ := (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₁_cop : ∀ p ∈ P₁, p.Coprime m := fun p hp =>
    prime_coprime_of_gt_sq hm (hP₁ p hp) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hpointwise : ∀ n ∈ Finset.range (ProbCRT.primeProd P₁),
      ((Finset.univ \ A n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n) ≤
        (Nat.totient m : ℝ) * ∑ χ ∈ S_χ, ∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1 :=
    fun n _ =>
      (card_uncovered_units_mul_two_pow_le (m := m) (P₁.filter (· ∣ n))
        (fun p hp => hP₁_cop p (Finset.mem_filter.mp hp).1)).trans_eq
        (congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_filter]))
  have hper_chi : ∀ χ ∈ S_χ,
      ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
        (∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1) ≤
      (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2) := by
    intro χ hχ_mem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχ_mem).2
    rw [ProbCRT.sum_prod_dvd_eq hP₁ (fun p => 1 + (χ (p : ZMod m)).re)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsimp : ∀ p : ℕ, 1 + (1 + (χ (p : ZMod m)).re - 1) / (p : ℝ) =
        1 + (χ (p : ZMod m)).re / (p : ℝ) := fun _ => by ring
    simp_rw [hsimp]
    have hprod_le : ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ)) ≤
        Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := by
      rw [Real.exp_sum]
      refine Mertens.prod_le_prod_real P₁ _ _ (fun p hp => ?_)
        (fun p _ => by linarith [Real.add_one_le_exp ((χ (p : ZMod m)).re / (p : ℝ))])
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP₁ p hp).two_le
      have hre : -1 ≤ (χ (p : ZMod m)).re :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _))).1
      have hdiv : -(1 / (p : ℝ)) ≤ (χ (p : ZMod m)).re / (p : ℝ) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hre (by linarith)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    calc ∏ p ∈ P₁, (1 + (χ (p : ZMod m)).re / (p : ℝ))
        ≤ Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := hprod_le
      _ ≤ Real.exp (2 * Real.log (Real.log m) + 90) :=
          Real.exp_le_exp.mpr (EulerPrimeSum.sum_re_chi_div_prime_le hm hχ hx₁)
      _ = Real.exp 90 * (Real.log m) ^ 2 := by
          rw [Real.exp_add, mul_comm,
            show (2 : ℝ) * Real.log (Real.log m) = ((2 : ℕ) : ℝ) * Real.log (Real.log m) by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos hlogm_pos 2)]
  have hcard_chi : (S_χ.card : ℝ) ≤ (Nat.totient m : ℝ) := by
    have h2 : Fintype.card (DirichletCharacter ℂ m) = Nat.totient m := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq h2)
  refine (Finset.sum_le_sum hpointwise).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc (Nat.totient m : ℝ) * ∑ χ ∈ S_χ, ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
          (∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1)
      ≤ (Nat.totient m : ℝ) * ∑ _χ ∈ S_χ, ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_chi) (Nat.cast_nonneg _)
    _ = (Nat.totient m : ℝ) * ((S_χ.card : ℝ) * ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.totient m : ℝ) * ((Nat.totient m : ℝ) * ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_chi (by positivity)) (Nat.cast_nonneg _)
    _ = (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log m) ^ 2) := by ring

/-! ### Modular steps for `erdos_697.parts.ii` -/

/-- If an integer count `w` falls outside `[⌈(β - δ₀) log m⌉, ⌊(β + δ₀) log m⌋]` while `μ₁`
    lies in `[β log m - log log m - 42, β log m + 42]` and `log log m + 46 ≤ (δ₀ / 2) log m`,
    then `|w - μ₁| ≥ (δ₀ / 2) log m`. -/
lemma abs_sub_ge_of_not_mem_window {m w : ℕ} {β η δ₀ μ₁ : ℝ}
    (hm3 : 3 ≤ m) (hβ_gt1 : 1 < β) (hη_def : η = β * Real.log 2 - 1)
    (hδ₀_def : δ₀ = η / (4 * Real.log 2))
    (hll46 : Real.log (Real.log (m : ℝ)) + 46 ≤ (δ₀ / 2) * Real.log (m : ℝ))
    (hμ₁_bounds : β * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - 42 ≤ μ₁ ∧
      μ₁ ≤ β * Real.log (m : ℝ) + 42)
    (hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)))
    (hnot : ¬ (Nat.ceil ((β - δ₀) * Real.log (m : ℝ)) ≤ w ∧
      w ≤ Nat.floor ((β + δ₀) * Real.log (m : ℝ)))) :
    (δ₀ / 2) * Real.log (m : ℝ) ≤ |(w : ℝ) - μ₁| := by
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set K₀ := Nat.ceil ((β - δ₀) * Real.log (m : ℝ))
  set K₁ := Nat.floor ((β + δ₀) * Real.log (m : ℝ))
  have hK₀_le : (K₀ : ℝ) ≤ (β - δ₀) * Real.log (m : ℝ) + 1 := by
    have hδβ : δ₀ < β := by
      rw [hδ₀_def, hη_def, div_lt_iff₀ (by positivity)]
      linarith only [mul_pos (show (0 : ℝ) < β by linarith only [hβ_gt1]) hlog2_pos]
    linarith only [Nat.ceil_lt_add_one
      (mul_nonneg (show (0 : ℝ) ≤ β - δ₀ by linarith only [hδβ]) hlogm_pos.le)]
  have hK₁_ge : (β + δ₀) * Real.log (m : ℝ) - 1 ≤ (K₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((β + δ₀) * Real.log (m : ℝ))]
  by_cases hlt : w < K₀
  · have h1 : (w : ℝ) < (K₀ : ℝ) := by exact_mod_cast hlt
    linarith [hμ₁_bounds.1, hK₀_le, hll46, neg_le_abs ((w : ℝ) - μ₁)]
  · have h1 : (K₁ : ℝ) < (w : ℝ) := by exact_mod_cast (show K₁ < w by omega)
    exact (by linarith only [hμ₁_bounds.2, hK₁_ge, h1, hll46, hll_nn] :
      (δ₀ / 2) * Real.log (m : ℝ) ≤ (w : ℝ) - μ₁).trans (le_abs_self _)

/-- Markov bound on integers `n < Q₁` with `ω_{P₁}(n) ≥ K₀` whose uncovered subset-product
    classes exceed `m^{-η/4} φ(m)`. -/
lemma card_bad_cov_P1_le {m x₁ : ℕ} [NeZero m] {β η δ₀ ε : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hη_def : η = β * Real.log 2 - 1) (hδ₀_def : δ₀ = η / (4 * Real.log 2))
    (hmark : Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2) < ε / 3) :
    let P₁ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
    let Q₁ := ProbCRT.primeProd P₁
    let K₀ := Nat.ceil ((β - δ₀) * Real.log (m : ℝ))
    (((Finset.range Q₁).filter (fun n => K₀ ≤ ProbCRT.omegaIn P₁ n ∧
        (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) <
          ((Finset.univ \ subsetProds m P₁ n).card : ℝ))).card : ℝ) ≤
      (ε / 3) * (Q₁ : ℝ) := by
  intro P₁ Q₁ K₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set BadCov := (Finset.range Q₁).filter (fun n => K₀ ≤ ProbCRT.omegaIn P₁ n ∧
    (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) < ((Finset.univ \ subsetProds m P₁ n).card : ℝ))
  have h2K₀ : (m : ℝ) ^ (1 + 3 * η / 4) ≤ (2 : ℝ) ^ K₀ := by
    have hK₀_ge : (β - δ₀) * Real.log (m : ℝ) ≤ (K₀ : ℝ) := Nat.le_ceil _
    have hexp : (1 + 3 * η / 4) * Real.log (m : ℝ) ≤ (K₀ : ℝ) * Real.log 2 := by
      rw [show 1 + 3 * η / 4 = (β - δ₀) * Real.log 2 by
        rw [hδ₀_def, hη_def]; field_simp [hlog2_pos.ne']; ring]
      nlinarith
    calc (m : ℝ) ^ (1 + 3 * η / 4) = Real.exp ((1 + 3 * η / 4) * Real.log (m : ℝ)) := by
          rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ Real.exp ((K₀ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = (2 : ℝ) ^ K₀ := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hmark_step : (BadCov.card : ℝ) * ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4)) ≤
      (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) :=
    calc (BadCov.card : ℝ) * ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4))
        = ∑ _n ∈ BadCov, ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ BadCov, (((Finset.univ \ subsetProds m P₁ n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n)) :=
          Finset.sum_le_sum fun n hn => by
            have hn' := (Finset.mem_filter.mp hn).2
            exact mul_le_mul hn'.2.le (h2K₀.trans (pow_le_pow_right₀ (by norm_num) hn'.1))
              (by positivity) (by positivity)
      _ ≤ ∑ n ∈ Finset.range Q₁,
            (((Finset.univ \ subsetProds m P₁ n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) :=
          avg_uncovered_mul_two_pow_le hm3 hx1_ge_m2
  have hcomb : (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4) =
      (Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2)) := by
    have hr : (m : ℝ) ^ (-(η / 4)) * (m : ℝ) ^ (1 + 3 * η / 4) = (m : ℝ) * (m : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_add hm_pos, show -(η / 4) + (1 + 3 * η / 4) = 1 + η / 2 by ring,
        Real.rpow_add hm_pos, Real.rpow_one]
    rw [← hr]; ring
  rw [hcomb] at hmark_step
  have hden_pos : 0 < (Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2)) := by positivity
  rw [← le_div_iff₀ hden_pos] at hmark_step
  have hphi_le_m : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
  have hnum : (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) ≤
      (Q₁ : ℝ) * (Real.exp 90 * ((Nat.totient m : ℝ) * (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos 90).le) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hdiv_le : (BadCov.card : ℝ) ≤
      (Q₁ : ℝ) * (Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2)) :=
    hmark_step.trans ((div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq (by
      field_simp [hphi_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hm_pos (η / 2)).ne']))
  exact (hdiv_le.trans (mul_le_mul_of_nonneg_left hmark.le (Nat.cast_nonneg _))).trans_eq (mul_comm _ _)

/-- **Step A (`P₁` bad-count bound):** among `n < Q₁`, at most `(2ε/3) * Q₁` integers fail either
    the Chebyshev `ω_{P₁}(n)` concentration window `[K₀, K₁]` or the Parseval coverage bound
    `|(ZMod m)ˣ \ A(n)| ≤ m^{-η/4} φ(m)`. -/
lemma card_bad_P1_le {m x₁ : ℕ} [NeZero m] {β η δ₀ ε : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hβ_gt1 : 1 < β) (hη_def : η = β * Real.log 2 - 1) (hδ₀_def : δ₀ = η / (4 * Real.log 2))
    (hδ₀_pos : 0 < δ₀)
    (hll46 : Real.log (Real.log (m : ℝ)) + 46 ≤ (δ₀ / 2) * Real.log (m : ℝ))
    (hcheb : (β * Real.log (m : ℝ) + 45) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 < ε / 3)
    (hmark : Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2) < ε / 3)
    (hμ₁_bounds : β * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - 42 ≤
        (∑ p ∈ (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ β * Real.log (m : ℝ) + 42)
    (hll_nn : 0 ≤ Real.log (Real.log (m : ℝ))) :
    let P₁ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
    let Q₁ := ProbCRT.primeProd P₁
    let K₀ := Nat.ceil ((β - δ₀) * Real.log (m : ℝ))
    let K₁ := Nat.floor ((β + δ₀) * Real.log (m : ℝ))
    let Good₁ : ℕ → Prop := fun n =>
      K₀ ≤ ProbCRT.omegaIn P₁ n ∧ ProbCRT.omegaIn P₁ n ≤ K₁ ∧
      ((Finset.univ \ subsetProds m P₁ n).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)
    (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤ (2 * ε / 3) * (Q₁ : ℝ) := by
  intro P₁ Q₁ K₀ K₁ Good₁
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set μ₁ : ℝ := ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)
  let BadCheb := (Finset.range Q₁).filter (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P₁ n : ℝ) - μ₁|)
  let BadCov := (Finset.range Q₁).filter (fun n => K₀ ≤ ProbCRT.omegaIn P₁ n ∧
    (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) < ((Finset.univ \ subsetProds m P₁ n).card : ℝ))
  have hsub_bad : (Finset.range Q₁).filter (fun n => ¬ Good₁ n) ⊆ BadCheb ∪ BadCov := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union, BadCheb, BadCov] at hn ⊢
    rcases hn with ⟨hnQ, hng⟩
    by_cases hK : K₀ ≤ ProbCRT.omegaIn P₁ n ∧ ProbCRT.omegaIn P₁ n ≤ K₁
    · right
      refine ⟨hnQ, hK.1, ?_⟩
      by_contra hle; push Not at hle
      exact hng ⟨hK.1, hK.2, hle⟩
    · left
      exact ⟨hnQ, abs_sub_ge_of_not_mem_window hm3 hβ_gt1 hη_def hδ₀_def hll46 hμ₁_bounds hll_nn hK⟩
  have hcheb_card : (BadCheb.card : ℝ) ≤ (ε / 3) * (Q₁ : ℝ) :=
    calc (BadCheb.card : ℝ)
        ≤ (Q₁ : ℝ) * μ₁ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 :=
          ProbCRT.card_omegaIn_dev_le hP₁ (show 0 < (δ₀ / 2) * Real.log (m : ℝ) by positivity)
      _ = (Q₁ : ℝ) * (μ₁ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ (Q₁ : ℝ) * ((β * Real.log (m : ℝ) + 45) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (Q₁ : ℝ) * (ε / 3) := mul_le_mul_of_nonneg_left hcheb.le (Nat.cast_nonneg _)
      _ = (ε / 3) * (Q₁ : ℝ) := by ring
  have hcov_card : (BadCov.card : ℝ) ≤ (ε / 3) * (Q₁ : ℝ) :=
    card_bad_cov_P1_le hm3 hx1_ge_m2 hη_def hδ₀_def hmark
  have hcard_union : (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤
      (BadCheb.card : ℝ) + (BadCov.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
  linarith

/-- Exact CRT count of integers `n < primeProd P` divisible by no prime in `B ⊆ P`:
    `#{n < primeProd P | ∀ q ∈ B, ¬ q ∣ n} = primeProd P * ∏ q ∈ B, (1 - 1 / q)`. -/
lemma card_not_dvd_subset_eq {P B : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (hBP : B ⊆ P) :
    (((Finset.range (ProbCRT.primeProd P)).filter (fun n => ∀ q ∈ B, ¬ q ∣ n)).card : ℝ) =
      (ProbCRT.primeProd P : ℝ) * ∏ q ∈ B, (1 - 1 / (q : ℝ)) := by
  have h1 : (((Finset.range (ProbCRT.primeProd P)).filter (fun n => ∀ q ∈ B, ¬ q ∣ n)).card : ℝ) =
      ∑ n ∈ Finset.range (ProbCRT.primeProd P),
        ∏ q ∈ P, if q ∣ n then (if q ∈ B then (0 : ℝ) else 1) else 1 := by
    symm
    have hterm : ∀ n ∈ Finset.range (ProbCRT.primeProd P),
        (∏ q ∈ P, if q ∣ n then (if q ∈ B then (0 : ℝ) else 1) else 1) =
          if ∀ q ∈ B, ¬ q ∣ n then (1 : ℝ) else 0 := fun n _ => by
      split_ifs with hall
      · refine Finset.prod_eq_one fun q _ => ?_
        split_ifs with hqd hqB
        · exact absurd hqd (hall q hqB)
        · rfl
        · rfl
      · push Not at hall
        obtain ⟨q₀, hq₀B, hq₀d⟩ := hall
        exact Finset.prod_eq_zero (hBP hq₀B) (by simp [hq₀d, hq₀B])
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  rw [h1, ProbCRT.sum_prod_dvd_eq hP]
  congr 1
  have hpart : P = B ∪ (P \ B) := (Finset.union_sdiff_of_subset hBP).symm
  rw [hpart, Finset.prod_union Finset.disjoint_sdiff]
  have hones : ∏ q ∈ P \ B, (1 + ((if q ∈ B then (0 : ℝ) else 1) - 1) / (q : ℝ)) = 1 :=
    Finset.prod_eq_one fun q hq => by simp [(Finset.mem_sdiff.mp hq).2]
  rw [hones, mul_one]
  exact Finset.prod_congr rfl fun q hq => by simp only [hq, ↓reduceIte]; ring

/-- Reciprocal sum of primes `q ∈ (x₁, x₂]` missing `A_set ⊆ (ZMod m)ˣ` (via `(coprimeUnit m q)⁻¹`),
    bounded via Brun-Titchmarsh (`sum_primes_ap_inv_le`). -/
lemma sum_bad_P2_inv_le {m x₁ x₂ : ℕ} [NeZero m] {α β η : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m6 : m ^ 6 ≤ x₁) (hx1_le_x2 : x₁ ≤ x₂) (hβ_lt : β < α)
    (hllx1_lo : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)))
    (hllx2_hi : Real.log (Real.log (x₂ : ℝ)) ≤ α * Real.log (m : ℝ))
    (A_set : Finset (ZMod m)ˣ)
    (hcov : ((Finset.univ \ A_set).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)) :
    let P₂ := (Finset.Ioc x₁ x₂).filter Nat.Prime
    let B := P₂.filter (fun q => (coprimeUnit m q)⁻¹ ∈ A_set)
    ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ) ≤
      100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) := by
  intro P₂ B
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hx1_ge_m2 : m ^ 2 ≤ x₁ := (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 6)).trans hx1_ge_m6
  have hP₂_cop : ∀ q ∈ P₂, q.Coprime m := fun q hq =>
    prime_coprime_of_gt_sq hm3 (hP₂ q hq)
      (lt_of_le_of_lt hx1_ge_m2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
  have hcover_bad : P₂ \ B ⊆
      (Finset.univ \ A_set).biUnion fun g =>
        (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val [MOD m]) := by
    intro q hq
    simp only [Finset.mem_sdiff, B, Finset.mem_filter, not_and] at hq
    rcases hq with ⟨hqP₂, hnot⟩
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨(coprimeUnit m q)⁻¹, hnot hqP₂, (Finset.mem_filter.mp hqP₂).1, (Finset.mem_filter.mp hqP₂).2, ?_⟩
    rw [inv_inv, coe_coprimeUnit (hP₂_cop q hqP₂), ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hll_diff : Real.log (Real.log (x₂ : ℝ)) - Real.log (Real.log (x₁ : ℝ)) + 3 ≤
      (α - β) * Real.log (m : ℝ) + 5 := by linarith
  have hαβ : 0 ≤ α - β := by linarith
  calc ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ (Finset.univ \ A_set).biUnion (fun g =>
          (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val [MOD m])),
          (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_bad fun _ _ _ => by positivity
    _ ≤ ∑ g ∈ Finset.univ \ A_set,
          ∑ q ∈ (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val [MOD m]),
            (1 : ℝ) / (q : ℝ) :=
        Mertens.sum_biUnion_le _ _ _ fun _ => by positivity
    _ ≤ ∑ _g ∈ Finset.univ \ A_set,
          ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) :=
        Finset.sum_le_sum fun _ _ =>
          (sum_primes_ap_inv_le hm3 hx1_ge_m6 hx1_le_x2 _).trans
            (mul_le_mul_of_nonneg_left hll_diff (by positivity))
    _ = ((Finset.univ \ A_set).card : ℝ) *
          ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)) *
          ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) :=
        mul_le_mul_of_nonneg_right hcov (by positivity)
    _ = 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) := by
        rw [Real.rpow_neg hm_pos.le]
        field_simp [hphi_pos.ne', (Real.rpow_pos_of_pos hm_pos (η / 4)).ne']

/-- **Step B (`P₂` completion bound):** whenever `A_set ⊆ (ZMod m)ˣ` misses at most
    `m^{-η/4} φ(m)` residue classes, at least `(1 - ε/3) * Q₂` integers in `range Q₂` are divisible
    by a prime `q ∈ P₂` with `(coprimeUnit m q)⁻¹ ∈ A_set`. -/
lemma card_good_P2_ge {m x₁ x₂ : ℕ} [NeZero m] {α β η ε : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m6 : m ^ 6 ≤ x₁) (hx1_le_x2 : x₁ ≤ x₂) (hβ_lt : β < α)
    (hllx1 : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) ∧
      Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ))
    (hllx2 : α * Real.log (m : ℝ) - 2 ≤ Real.log (Real.log (x₂ : ℝ)) ∧
      Real.log (Real.log (x₂ : ℝ)) ≤ α * Real.log (m : ℝ))
    (hbadp2 : 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) ≤ 1)
    (hp2surv : Real.exp (-((α - β) * Real.log (m : ℝ) - 46)) < ε / 3)
    (A_set : Finset (ZMod m)ˣ)
    (hcov : ((Finset.univ \ A_set).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)) :
    let P₂ := (Finset.Ioc x₁ x₂).filter Nat.Prime
    let Q₂ := ProbCRT.primeProd P₂
    let B := P₂.filter (fun q => (coprimeUnit m q)⁻¹ ∈ A_set)
    (1 - ε / 3) * (Q₂ : ℝ) ≤ (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B, q ∣ n₂)).card : ℝ) := by
  intro P₂ Q₂ B
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hx1_ge_m2 : m ^ 2 ≤ x₁ := (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 6)).trans hx1_ge_m6
  have hx1_ge3 : 3 ≤ x₁ := (by nlinarith : 3 ≤ m ^ 2).trans hx1_ge_m2
  have hcomp : (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) =
      (Q₂ : ℝ) * ∏ q ∈ B, (1 - 1 / (q : ℝ)) :=
    card_not_dvd_subset_eq hP₂ (Finset.filter_subset _ _)
  have hsumB_ge : (α - β) * Real.log (m : ℝ) - 46 ≤ ∑ q ∈ B, (1 : ℝ) / (q : ℝ) := by
    have hsumP₂_ge : (α - β) * Real.log (m : ℝ) - 45 ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := by
      linarith [(abs_le.mp (Mertens.abs_sum_primes_Ioc_inv_sub_le hx1_ge3 hx1_le_x2)).1, hllx1.2, hllx2.1]
    have hbadP₂_le : ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ) ≤ 1 :=
      (sum_bad_P2_inv_le hm3 hx1_ge_m6 hx1_le_x2 hβ_lt hllx1.1 hllx2.2 A_set hcov).trans hbadp2
    have hsplitP₂ : ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) =
        ∑ q ∈ B, (1 : ℝ) / (q : ℝ) + ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    linarith
  have hprod_le : ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ ε / 3 :=
    (prod_one_sub_inv_le_exp_neg_sum fun q hq => hP₂ q (Finset.mem_filter.mp hq).1).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans hp2surv.le)
  have hcomp_le : (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) ≤ (ε / 3) * (Q₂ : ℝ) := by
    rw [hcomp, mul_comm]; exact mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _)
  have htot : (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B, q ∣ n₂)).card : ℝ) +
      (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) = (Q₂ : ℝ) := by
    have hiff : ∀ n₂, ¬ (∃ q ∈ B, q ∣ n₂) ↔ ∀ q ∈ B, ¬ q ∣ n₂ := fun n₂ => by push Not; rfl
    simp_rw [← hiff]
    convert card_filter_add_not_range Q₂ (fun n₂ => ∃ q ∈ B, q ∣ n₂)
  linarith

/-- **Step C (divisor construction):** a prime `q ∈ P₂` dividing `n` together with a subset
    `I ⊆ P₁ ∩ Div(n)` of size `≤ K₁` whose product mod `m` equals `q⁻¹` yields a divisor
    `d = q * ∏_{p ∈ I} p ∣ n` with `d ≡ 1 (mod m)` and `1 < d < exp(m^α)`. -/
lemma good_subset_divSet {m x₁ x₂ K₁ : ℕ} [NeZero m] {α β : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hx1_le_exp : (x₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ β))
    (hx2_le_exp : (x₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ α / 2))
    (hexp_lt : (m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β < (m : ℝ) ^ α)
    {n : ℕ}
    (hω_le : ProbCRT.omegaIn ((Finset.Ioc (m ^ 2) x₁).filter Nat.Prime) n ≤ K₁)
    (hq_exists : ∃ q ∈ ((Finset.Ioc x₁ x₂).filter Nat.Prime).filter
        (fun q => (coprimeUnit m q)⁻¹ ∈ subsetProds m ((Finset.Ioc (m ^ 2) x₁).filter Nat.Prime) n),
        q ∣ n) :
    ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n := by
  classical
  set P₁ : Finset ℕ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc x₁ x₂).filter Nat.Prime
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hP₁₂_disj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  rcases hq_exists with ⟨q, hqB, hqn⟩
  have hqP₂ : q ∈ P₂ := (Finset.mem_filter.mp hqB).1
  obtain ⟨I, hI_pow, hI_prod⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hqB).2
  have hI_sub : I ⊆ P₁.filter (· ∣ n) := Finset.mem_powerset.mp hI_pow
  let d := q * ∏ p ∈ I, p
  refine ⟨d, ?_, ⟨?_, ?_⟩, ?_⟩
  · have hq_cop : q.Coprime m :=
      prime_coprime_of_gt_sq hm3 (hP₂ q hqP₂)
        (lt_of_le_of_lt hx1_ge_m2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqP₂).1).1)
    have hI_cop : ∀ p ∈ I, p.Coprime m := fun p hp =>
      let hpP1 : p ∈ P₁ := (Finset.mem_filter.mp (hI_sub hp)).1
      prime_coprime_of_gt_sq hm3 (hP₁ p hpP1) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP1).1).1
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [d, Nat.cast_mul, Nat.cast_prod, Nat.cast_one]
    rw [← coe_coprimeUnit hq_cop, ← coe_prod_coprimeUnit hI_cop, hI_prod,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hIpos : 1 ≤ ∏ p ∈ I, p :=
      Finset.one_le_prod fun p hp => (hP₁ p (Finset.mem_filter.mp (hI_sub hp)).1).one_le
    dsimp only [d]
    exact_mod_cast (show 1 < q * ∏ p ∈ I, p by nlinarith [(hP₂ q hqP₂).two_le])
  · have hm_pos : (0 : ℝ) < m := by positivity
    have hq_le : (q : ℝ) ≤ Real.exp ((m : ℝ) ^ α / 2) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqP₂).1).2 : (q : ℝ) ≤ (x₂ : ℝ)).trans hx2_le_exp
    have hI_le : ((∏ p ∈ I, p : ℕ) : ℝ) ≤ Real.exp ((K₁ : ℝ) * (m : ℝ) ^ β) := by
      have h1 : ((∏ p ∈ I, p : ℕ) : ℝ) ≤ (x₁ : ℝ) ^ I.card := by
        rw [Nat.cast_prod, ← Finset.prod_const]
        refine Mertens.prod_le_prod_real I _ _ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hI_sub hp)).1).1).2
      have h2 : (x₁ : ℝ) ^ I.card ≤ (Real.exp ((m : ℝ) ^ β)) ^ K₁ :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hx1_le_exp _).trans
          (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ((Finset.card_le_card hI_sub).trans hω_le))
      rw [← Real.exp_nat_mul] at h2
      exact h1.trans h2
    calc (d : ℝ) = (q : ℝ) * ((∏ p ∈ I, p : ℕ) : ℝ) := by simp [d]
      _ ≤ Real.exp ((m : ℝ) ^ α / 2) * Real.exp ((K₁ : ℝ) * (m : ℝ) ^ β) :=
          mul_le_mul hq_le hI_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β) := (Real.exp_add _ _).symm
      _ < Real.exp ((m : ℝ) ^ α) := Real.exp_lt_exp.mpr hexp_lt
  · have hq_not_I : q ∉ I := fun hqI =>
      Finset.disjoint_left.mp hP₁₂_disj (Finset.mem_filter.mp (hI_sub hqI)).1 hqP₂
    rw [show d = ∏ p ∈ insert q I, p by rw [Finset.prod_insert hq_not_I]]
    refine prod_primes_dvd_of_dvd fun r hr => ?_
    rcases Finset.mem_insert.mp hr with rfl | hrI
    · exact ⟨hP₂ r hqP₂, hqn⟩
    · exact ⟨hP₁ r (Finset.mem_filter.mp (hI_sub hrI)).1, (Finset.mem_filter.mp (hI_sub hrI)).2⟩

/-- **Step D (CRT fiber counting):** for coprime prime products `Q₁, Q₂` and `Q₁`-periodic `Good₁, B`
    with `B n ⊆ P₂`, counting `{n < Q₁ * Q₂ | Good₁ n ∧ ∃ q ∈ B n, q ∣ n}` factors cleanly over
    `n₁ < Q₁` and `n₂ < Q₂`. -/
lemma card_crt_good_eq {P₁ P₂ : Finset ℕ}
    (hQ₁_pos : 0 < ProbCRT.primeProd P₁) (hQ₂_pos : 0 < ProbCRT.primeProd P₂)
    (hQ₁₂_cop : (ProbCRT.primeProd P₁).Coprime (ProbCRT.primeProd P₂))
    (Good₁ : ℕ → Prop) [DecidablePred Good₁] (B : ℕ → Finset ℕ)
    (hB_sub : ∀ n, B n ⊆ P₂)
    (hGood_mod : ∀ n, Good₁ n ↔ Good₁ (n % ProbCRT.primeProd P₁))
    (hB_mod : ∀ n, B n = B (n % ProbCRT.primeProd P₁)) :
    (((Finset.range (ProbCRT.primeProd P₁ * ProbCRT.primeProd P₂)).filter
        (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card : ℝ) =
      ∑ n₁ ∈ (Finset.range (ProbCRT.primeProd P₁)).filter Good₁,
        (((Finset.range (ProbCRT.primeProd P₂)).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) := by
  set Q₁ := ProbCRT.primeProd P₁
  set Q₂ := ProbCRT.primeProd P₂
  rw [← Finset.sum_boole,
    ProbCRT.sum_range_mul_crt hQ₁_pos hQ₂_pos hQ₁₂_cop
      (fun n₁ n₂ => if Good₁ n₁ ∧ ∃ q ∈ B n₁, q ∣ n₂ then (1 : ℝ) else 0)
      (fun a₁ a₂ b ha => by
        have hg : Good₁ a₁ ↔ Good₁ a₂ := by rw [hGood_mod a₁, hGood_mod a₂, ha]
        have hb : B a₁ = B a₂ := by rw [hB_mod a₁, hB_mod a₂, ha]
        simp [hg, hb])
      (fun a b₁ b₂ hb => by
        have hiff : (∃ q ∈ B a, q ∣ b₁) ↔ (∃ q ∈ B a, q ∣ b₂) :=
          exists_congr fun q => and_congr_right fun hq =>
            Nat.ModEq.dvd_iff hb (Finset.dvd_prod_of_mem id (hB_sub a hq))
        simp [hiff])]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  by_cases hg : Good₁ n₁ <;> simp [hg, Finset.sum_boole]

/-- Two-stage CRT density combination: if `P₁, P₂` are disjoint prime sets, `Good₁` and `B n ⊆ P₂`
    depend only on `n mod Q₁`, at most `(2ε/3) Q₁` residues fail `Good₁`, and for every `Good₁ n₁`
    at least `(1 - ε/3) Q₂` residues hit `B n₁`, then `Good₁ n ∧ ∃ q ∈ B n, q ∣ n` is
    `Q₁ * Q₂`-periodic with density `> 1 - ε`. -/
lemma crt_two_stage_density_gt {P₁ P₂ : Finset ℕ} {ε : ℝ}
    (hP₁ : ∀ p ∈ P₁, p.Prime) (hP₂ : ∀ q ∈ P₂, q.Prime) (hdisj : Disjoint P₁ P₂)
    (hε : 0 < ε) (hε1 : ε < 1)
    (Good₁ : ℕ → Prop) [DecidablePred Good₁] (B : ℕ → Finset ℕ)
    (hB_sub : ∀ n, B n ⊆ P₂)
    (hGood_mod : ∀ {a b : ℕ}, a ≡ b [MOD ProbCRT.primeProd P₁] → (Good₁ a ↔ Good₁ b))
    (hB_mod : ∀ {a b : ℕ}, a ≡ b [MOD ProbCRT.primeProd P₁] → B a = B b)
    (hbad1 : (((Finset.range (ProbCRT.primeProd P₁)).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤
        (2 * ε / 3) * (ProbCRT.primeProd P₁ : ℝ))
    (hgood2 : ∀ n₁ : ℕ, Good₁ n₁ →
      (1 - ε / 3) * (ProbCRT.primeProd P₂ : ℝ) ≤
        (((Finset.range (ProbCRT.primeProd P₂)).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ)) :
    let Q₁ := ProbCRT.primeProd P₁
    let Q₂ := ProbCRT.primeProd P₂
    (∀ n, (Good₁ (n + Q₁ * Q₂) ∧ ∃ q ∈ B (n + Q₁ * Q₂), q ∣ n + Q₁ * Q₂) ↔
      (Good₁ n ∧ ∃ q ∈ B n, q ∣ n)) ∧
    1 - ε < (((Finset.range (Q₁ * Q₂)).filter
      (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card : ℝ) / ((Q₁ * Q₂ : ℕ) : ℝ) := by
  intro Q₁ Q₂
  have hQ₁_pos : 0 < Q₁ := ProbCRT.primeProd_pos hP₁
  have hQ₂_pos : 0 < Q₂ := ProbCRT.primeProd_pos hP₂
  have hQ₁₂_cop : Q₁.Coprime Q₂ := by
    dsimp only [Q₁, Q₂]; unfold ProbCRT.primeProd
    exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hP₁ p hp) (hP₂ q hq)).mpr (Finset.disjoint_left.mp hdisj hp ∘ fun heq => heq ▸ hq)
  constructor
  · intro n
    have hmod1 : n + Q₁ * Q₂ ≡ n [MOD Q₁] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hmod2 : n + Q₁ * Q₂ ≡ n [MOD Q₂] := by rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    have hP2_iff : (∃ q ∈ B (n + Q₁ * Q₂), q ∣ n + Q₁ * Q₂) ↔ (∃ q ∈ B n, q ∣ n) := by
      rw [hB_mod hmod1]
      exact exists_congr fun q => and_congr_right fun hqB =>
        Nat.ModEq.dvd_iff hmod2 (Finset.dvd_prod_of_mem id (hB_sub n hqB))
    exact and_congr (hGood_mod hmod1) hP2_iff
  · have hcount_eq : (((Finset.range (Q₁ * Q₂)).filter
        (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card : ℝ) =
        ∑ n₁ ∈ (Finset.range Q₁).filter Good₁,
          (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) :=
      card_crt_good_eq hQ₁_pos hQ₂_pos hQ₁₂_cop Good₁ B hB_sub
        (fun n => hGood_mod (Nat.mod_modEq n Q₁).symm)
        (fun n => hB_mod (Nat.mod_modEq n Q₁).symm)
    have hbad1' : (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤ (2 * ε / 3) * (Q₁ : ℝ) :=
      hbad1
    have hgood1_ge : (1 - 2 * ε / 3) * (Q₁ : ℝ) ≤ (((Finset.range Q₁).filter Good₁).card : ℝ) := by
      linarith only [card_filter_add_not_range Q₁ Good₁, hbad1']
    have hlow : (1 - ε) * ((Q₁ * Q₂ : ℕ) : ℝ) <
        (((Finset.range (Q₁ * Q₂)).filter (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card : ℝ) := by
      rw [hcount_eq]
      have hsum_ge : (((Finset.range Q₁).filter Good₁).card : ℝ) * ((1 - ε / 3) * (Q₂ : ℝ)) ≤
          ∑ n₁ ∈ (Finset.range Q₁).filter Good₁,
            (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) :=
        calc _ = ∑ _n₁ ∈ (Finset.range Q₁).filter Good₁, ((1 - ε / 3) * (Q₂ : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun n₁ hn₁ => hgood2 n₁ (Finset.mem_filter.mp hn₁).2
      have hprod_gt : (1 - ε) * ((Q₁ * Q₂ : ℕ) : ℝ) <
          ((1 - 2 * ε / 3) * (Q₁ : ℝ)) * ((1 - ε / 3) * (Q₂ : ℝ)) := by
        rw [Nat.cast_mul]
        have hQ12 : (0 : ℝ) < (Q₁ : ℝ) * (Q₂ : ℝ) := by exact_mod_cast Nat.mul_pos hQ₁_pos hQ₂_pos
        have hcoef : 1 - ε < (1 - 2 * ε / 3) * (1 - ε / 3) := by nlinarith only [hε]
        exact (mul_lt_mul_of_pos_right hcoef hQ12).trans_eq (by ring)
      have hstep : ((1 - 2 * ε / 3) * (Q₁ : ℝ)) * ((1 - ε / 3) * (Q₂ : ℝ)) ≤
          (((Finset.range Q₁).filter Good₁).card : ℝ) * ((1 - ε / 3) * (Q₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hgood1_ge (mul_nonneg (by linarith only [hε1]) (Nat.cast_nonneg Q₂))
      linarith only [hprod_gt, hstep, hsum_ge]
    exact (lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hQ₁_pos hQ₂_pos)).mpr hlow

/-- If `3 ≤ m` and `6 * log m + 2 ≤ m^β`, then `m^6 ≤ ⌊exp(m^β)⌋`. -/
lemma pow_six_le_floor_exp_rpow {m : ℕ} {β : ℝ} (hm3 : 3 ≤ m)
    (h6log : 6 * Real.log (m : ℝ) + 2 ≤ (m : ℝ) ^ β) :
    m ^ 6 ≤ Nat.floor (Real.exp ((m : ℝ) ^ β)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm6_le : ((m ^ 6 : ℕ) : ℝ) + 1 ≤ Real.exp ((m : ℝ) ^ β) := by
    have hm6_eq : ((m ^ 6 : ℕ) : ℝ) = Real.exp (6 * Real.log (m : ℝ)) := by
      rw [Nat.cast_pow,
        show (6 : ℝ) * Real.log (m : ℝ) = ((6 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hm6_eq]
    refine (show Real.exp (6 * Real.log (m : ℝ)) + 1 ≤ Real.exp (6 * Real.log (m : ℝ) + 2) by
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (2 : ℝ),
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ 6 * Real.log (m : ℝ))]).trans
      (Real.exp_le_exp.mpr h6log)
  have : m ^ 6 < Nat.floor (Real.exp ((m : ℝ) ^ β)) + 1 := by
    exact_mod_cast (by
      linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ β))] :
        ((m ^ 6 : ℕ) : ℝ) < (Nat.floor (Real.exp ((m : ℝ) ^ β)) : ℝ) + 1)
  omega

/-- For `m ≥ 3`, `4 ≤ m^β`, and `m^β ≤ m^α / 2`, the endpoints `x₁ = ⌊exp(m^β)⌋` and
    `x₂ = ⌊exp(m^α / 2)⌋` satisfy `x₁ ≤ x₂` and tight `log log` bounds. -/
lemma log_log_floor_exp_rpow_bounds {m : ℕ} {α β : ℝ} (hm3 : 3 ≤ m)
    (h4mβ : 4 ≤ (m : ℝ) ^ β) (hmβ_le_ma2 : (m : ℝ) ^ β ≤ (m : ℝ) ^ α / 2) :
    let x₁ := Nat.floor (Real.exp ((m : ℝ) ^ β))
    let x₂ := Nat.floor (Real.exp ((m : ℝ) ^ α / 2))
    x₁ ≤ x₂ ∧
    (β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) ∧
      Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ)) ∧
    (α * Real.log (m : ℝ) - 2 ≤ Real.log (Real.log (x₂ : ℝ)) ∧
      Real.log (Real.log (x₂ : ℝ)) ≤ α * Real.log (m : ℝ)) := by
  intro x₁ x₂
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx1_le_x2 : x₁ ≤ x₂ := Nat.floor_mono (Real.exp_le_exp.mpr hmβ_le_ma2)
  have ⟨hlogx1_lo, hlogx1_hi⟩ := Mertens.log_floor_exp_bounds (by linarith : (1 : ℝ) ≤ (m : ℝ) ^ β)
  have ⟨hlogx2_lo, hlogx2_hi⟩ := Mertens.log_floor_exp_bounds (by linarith : (1 : ℝ) ≤ (m : ℝ) ^ α / 2)
  have hllx1 : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) ∧
      Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ) := by
    have h := log_log_bounds_of_rpow (x := x₁) (r := β) 0 hm_pos (by simp only [pow_zero, div_one]; linarith)
      (by simp only [pow_zero, div_one]; exact hlogx1_lo) hlogx1_hi
    push_cast at h
    exact ⟨by linarith only [h.1], h.2⟩
  have hllx2 : α * Real.log (m : ℝ) - 2 ≤ Real.log (Real.log (x₂ : ℝ)) ∧
      Real.log (Real.log (x₂ : ℝ)) ≤ α * Real.log (m : ℝ) := by
    have h := log_log_bounds_of_rpow (x := x₂) (r := α) 1 hm_pos (by simp only [pow_one]; linarith)
      (by simp only [pow_one]; exact hlogx2_lo) (by linarith [Real.rpow_pos_of_pos hm_pos α])
    push_cast at h
    exact ⟨by linarith only [h.1], h.2⟩
  exact ⟨hx1_le_x2, hllx1, hllx2⟩

/-- Mertens bounds on `∑_{p ∈ (m², x₁]} 1 / p` when `m ≥ 3`, `m² ≤ x₁`, and
    `β log m - 1 ≤ log log x₁ ≤ β log m`. -/
lemma sum_primes_P1_inv_bounds {m x₁ : ℕ} {β : ℝ} (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hllx1 : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) ∧
      Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ)) :
    β * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - 42 ≤
        (∑ p ∈ (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        β * Real.log (m : ℝ) + 42 := by
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := log_log_nonneg_of_three_le hm3
  have hmert := abs_le.mp (Mertens.abs_sum_primes_Ioc_inv_sub_le (show 3 ≤ m ^ 2 by nlinarith) hx1_ge_m2)
  have hllm2_lo : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]; refine Real.log_le_log hlogm_pos ?_; norm_num; linarith
  have hllm2_hi : Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) ≤ Real.log (Real.log (m : ℝ)) + 1 := by
    rw [Nat.cast_pow, Real.log_pow,
      show ((2 : ℕ) : ℝ) * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) by norm_num,
      Real.log_mul (by norm_num) hlogm_pos.ne']
    linarith [Mertens.log2_lt_one]
  constructor <;> linarith [hllx1.1, hllx1.2]

/-- Divisibility by elements of `P` depends only on the residue class modulo `primeProd P`. -/
lemma filter_dvd_congr_of_modEq {P : Finset ℕ} {a b : ℕ}
    (hab : a ≡ b [MOD ProbCRT.primeProd P]) :
    P.filter (· ∣ a) = P.filter (· ∣ b) := by
  ext p; simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun hp => Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id hp)

/-- Quantitative single-`m` lower bound `1 - ε < δ m α` once `m ≥ 3` satisfies the asymptotic
    inequalities for parameters `β ∈ (1 / log 2, α)`, `η = β log 2 - 1`, `δ₀ = η / (4 log 2)`. -/
lemma one_sub_eps_lt_delta_of_bounds {m : ℕ} {α β η δ₀ ε : ℝ}
    (hm3 : 3 ≤ m) (hβ_gt1 : 1 < β) (hβ_lt : β < α)
    (hη_def : η = β * Real.log 2 - 1) (hδ₀_def : δ₀ = η / (4 * Real.log 2))
    (hδ₀_pos : 0 < δ₀) (hε : 0 < ε) (hε1 : ε < 1)
    (h6log : 6 * Real.log (m : ℝ) + 2 ≤ (m : ℝ) ^ β)
    (hK1mβ : ((β + δ₀) * Real.log (m : ℝ) + 2) * (m : ℝ) ^ β < (m : ℝ) ^ α / 2)
    (hll46 : Real.log (Real.log (m : ℝ)) + 46 ≤ (δ₀ / 2) * Real.log (m : ℝ))
    (hcheb : (β * Real.log (m : ℝ) + 45) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 < ε / 3)
    (hmark : Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2) < ε / 3)
    (hbadp2 : 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) ≤ 1)
    (hp2surv : Real.exp (-((α - β) * Real.log (m : ℝ) - 46)) < ε / 3)
    (h4mβ : 4 ≤ (m : ℝ) ^ β) :
    1 - ε < δ m α := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set x₁ : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ β))
  set x₂ : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ α / 2))
  have hx1_ge_m6 : m ^ 6 ≤ x₁ := pow_six_le_floor_exp_rpow hm3 h6log
  have hx1_ge_m2 : m ^ 2 ≤ x₁ := (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 6)).trans hx1_ge_m6
  have hmβ_le_ma2 : (m : ℝ) ^ β ≤ (m : ℝ) ^ α / 2 := by
    have h1 : (2 : ℝ) ≤ (β + δ₀) * Real.log (m : ℝ) + 2 := by
      linarith [mul_nonneg (show (0 : ℝ) ≤ β + δ₀ by linarith) hlogm_pos.le]
    nlinarith [Real.rpow_pos_of_pos hm_pos β]
  have ⟨hx1_le_x2, hllx1, hllx2⟩ := log_log_floor_exp_rpow_bounds hm3 h4mβ hmβ_le_ma2
  set P₁ : Finset ℕ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc x₁ x₂).filter Nat.Prime
  set Q₁ : ℕ := ProbCRT.primeProd P₁
  set Q₂ : ℕ := ProbCRT.primeProd P₂
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hP₁₂_disj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  set K₀ : ℕ := Nat.ceil ((β - δ₀) * Real.log (m : ℝ))
  set K₁ : ℕ := Nat.floor ((β + δ₀) * Real.log (m : ℝ))
  let Good₁ : ℕ → Prop := fun n =>
    K₀ ≤ ProbCRT.omegaIn P₁ n ∧ ProbCRT.omegaIn P₁ n ≤ K₁ ∧
    ((Finset.univ \ subsetProds m P₁ n).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)
  let B : ℕ → Finset ℕ := fun n₁ => P₂.filter (fun q => (coprimeUnit m q)⁻¹ ∈ subsetProds m P₁ n₁)
  have hbad1_card : (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤ (2 * ε / 3) * (Q₁ : ℝ) :=
    card_bad_P1_le hm3 hx1_ge_m2 hβ_gt1 hη_def hδ₀_def hδ₀_pos hll46 hcheb hmark
      (sum_primes_P1_inv_bounds hm3 hx1_ge_m2 hllx1) (log_log_nonneg_of_three_le hm3)
  have hgood2_card : ∀ n₁ : ℕ, Good₁ n₁ →
      (1 - ε / 3) * (Q₂ : ℝ) ≤ (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) :=
    fun n₁ hn₁ => card_good_P2_ge hm3 hx1_ge_m6 hx1_le_x2 hβ_lt hllx1 hllx2 hbadp2 hp2surv
      (subsetProds m P₁ n₁) hn₁.2.2
  have ⟨hS_per, hS_density⟩ := crt_two_stage_density_gt hP₁ hP₂ hP₁₂_disj hε hε1 Good₁ B
    (fun _ => Finset.filter_subset _ _)
    (fun hab => by simp only [Good₁, ProbCRT.omegaIn, subsetProds, filter_dvd_congr_of_modEq hab])
    (fun hab => by simp only [B, subsetProds, filter_dvd_congr_of_modEq hab]; rfl)
    hbad1_card hgood2_card
  have hexp_lt : (m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β < (m : ℝ) ^ α := by
    have hK1_le : (K₁ : ℝ) ≤ (β + δ₀) * Real.log (m : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith only [hβ_gt1, hδ₀_pos]) hlogm_pos.le)
    have : (K₁ : ℝ) * (m : ℝ) ^ β ≤ ((β + δ₀) * Real.log (m : ℝ) + 2) * (m : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right (by linarith only [hK1_le]) (Real.rpow_pos_of_pos hm_pos β).le
    linarith only [this, hK1mβ]
  let S_good : Set ℕ := {n : ℕ | Good₁ n ∧ ∃ q ∈ B n, q ∣ n}
  have hS_sub : S_good ⊆ {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} :=
    fun _ ⟨hn₁, hq⟩ => good_subset_divSet hm3 hx1_ge_m2
      (Nat.floor_le (Real.exp_pos ((m : ℝ) ^ β)).le)
      (Nat.floor_le (Real.exp_pos ((m : ℝ) ^ α / 2)).le) hexp_lt hn₁.2.1 hq
  have hcard_eq : ((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card =
      ((Finset.range (Q₁ * Q₂)).filter (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  have hS_dens' : 1 - ε < (((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card : ℝ) / ((Q₁ * Q₂ : ℕ) : ℝ) := by
    rwa [hcard_eq]
  exact hS_dens'.trans_le
    (periodic_density_le_delta (Nat.mul_pos (ProbCRT.primeProd_pos hP₁) (ProbCRT.primeProd_pos hP₂))
      S_good hS_per hS_sub)

/-! ### Main theorem -/

/-- **Erdős Problem 697 (`parts.ii`)**: for every `α > 1 / log 2`, `δ(m, α) → 1` as `m → ∞`. -/
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / Real.log (2 : ℝ) < α) :
    Tendsto (δ · α) atTop (𝓝 1) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := Mertens.log2_lt_one
  set β : ℝ := (α + 1 / Real.log 2) / 2
  have hβ_gt : 1 / Real.log 2 < β := by simp only [β]; linarith
  have hβ_lt : β < α := by simp only [β]; linarith
  have hβ_gt1 : 1 < β := lt_trans ((one_lt_div hlog2_pos).mpr hlog2_lt1) hβ_gt
  set η : ℝ := β * Real.log 2 - 1
  have hη_pos : 0 < η := by linarith [(div_lt_iff₀ hlog2_pos).mp hβ_gt]
  set δ₀ : ℝ := η / (4 * Real.log 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev2 : ∀ᶠ m : ℕ in atTop, (6 * Real.log (m : ℝ) + 2) ≤ (m : ℝ) ^ β := by
    filter_upwards [(tendsto_linear_log_div_rpow 6 2 (by linarith : 0 < β)).eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop 1] with m hm hm1
    exact ((div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hm1) β)).mp hm).le
  have hev3 := eventually_linear_log_mul_rpow_lt_half (β + δ₀) 2 hβ_lt
  have hev4 := eventually_log_log_add_le_mul_log (by positivity : 0 < δ₀ / 2) 46
  have hev5 := eventually_linear_log_div_sq_lt β 45 (by positivity : 0 < δ₀ / 2) (by positivity : 0 < ε / 3)
  have hev6 : ∀ᶠ m : ℕ in atTop, Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2) < ε / 3 := by
    have h1 := (Mertens.tendsto_logsq_div_rpow (show 0 < η / 2 by linarith)).const_mul (Real.exp 90)
    simp only [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with m hm
    convert hm using 1; ring
  have hev7 : ∀ᶠ m : ℕ in atTop, 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) ≤ 1 := by
    filter_upwards [(tendsto_linear_log_div_rpow (100 * (α - β)) 500 (by linarith : 0 < η / 4)).eventually
      (gt_mem_nhds zero_lt_one)] with m hm
    exact (show 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) < 1 by convert hm using 1; ring).le
  have hev8 : ∀ᶠ m : ℕ in atTop, Real.exp (-((α - β) * Real.log (m : ℝ) - 46)) < ε / 3 := by
    have h1 : Tendsto (fun m : ℕ => -((α - β) * Real.log (m : ℝ) - 46)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((htend_logm.const_mul_atTop (by linarith : 0 < α - β)).atTop_add tendsto_const_nhds)
    exact (Real.tendsto_exp_atBot.comp h1).eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  have hev9 : ∀ᶠ m : ℕ in atTop, 4 ≤ (m : ℝ) ^ β :=
    ((tendsto_rpow_atTop (by linarith : 0 < β)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ))
  rw [← Filter.eventually_atTop]
  filter_upwards [eventually_ge_atTop 3, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    with m hm3 h6log hK1mβ hll46 hcheb hmark hbadp2 hp2surv h4mβ
  have hδ_ge : 1 - ε < δ m α :=
    one_sub_eps_lt_delta_of_bounds hm3 hβ_gt1 hβ_lt rfl rfl hδ₀_pos hε hε1
      h6log hK1mβ hll46 hcheb hmark hbadp2 hp2surv h4mβ
  have hδ_le : δ m α ≤ 1 := delta_le_one m α
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hδ_ge, hδ_le, hε_le, hε₀]

end Erdos697.PartsII
