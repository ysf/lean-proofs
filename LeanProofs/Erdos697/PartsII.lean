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

2. **Disjoint `P₂` completion via Brun–Titchmarsh (`APBounds.card_ap_coprime_le_bt`):**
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

/-- `δ m α ≤ 1` for every `m` and `α`. -/
lemma delta_le_one (m : ℕ) (α : ℝ) : δ m α ≤ 1 := by
  have hd := hasDensity_δ m α
  refine le_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity
    Set.univ N ≤ 1
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have h1 : (({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard : ℝ) ≤
      ((Set.Iio N).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.finite_lt_nat N)
  have h2 : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]
    simp
  rw [h2] at h1 ⊢
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact (div_le_one hNpos).mpr h1

/-- If `S ⊆ {n | ∃ d, d ≡ 1 [MOD m] ∧ d ∈ (1, exp(m^α)) ∧ d ∣ n}` is `Q`-periodic (`Q > 0`),
    then `((range Q).filter (· ∈ S)).card / Q ≤ δ m α`. -/
private lemma norm_dirichlet_unit_eq_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (u : (ZMod m)ˣ) : ‖χ (u : ZMod m)‖ = 1 := by
  have hmul : χ (u : ZMod m) * χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod m)‖ * ‖χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have h1 : ‖χ (u : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 : ‖χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  nlinarith [norm_nonneg (χ (u : ZMod m)), norm_nonneg (χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m))]

lemma periodic_density_le_delta {m Q : ℕ} {α : ℝ} (hQ : 0 < Q)
    (S : Set ℕ) [DecidablePred (· ∈ S)]
    (hper : ∀ n, n + Q ∈ S ↔ n ∈ S)
    (hsub : S ⊆ {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}) :
    (((Finset.range Q).filter (· ∈ S)).card : ℝ) / (Q : ℝ) ≤ δ m α := by
  classical
  set c : ℕ := ((Finset.range Q).filter (· ∈ S)).card
  have hcount : ∀ N : ℕ, (N / Q) * c ≤ ((Finset.range N).filter (· ∈ S)).card :=
    fun N => (Mertens.periodic_card_bounds S hQ hper N).1
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlim : Tendsto (fun N : ℕ => (c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ)) atTop (𝓝 ((c : ℝ) / (Q : ℝ))) := by
    have h0 : Tendsto (fun N : ℕ => (c : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine le_of_tendsto_of_tendsto hlim (hasDensity_δ m α) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  change (c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ) ≤
    ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}).partialDensity Set.univ N
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ↑(Finset.range N) by ext x; simp [Set.mem_Iio]]; simp
  rw [hIio]
  have hmono_card : ((Finset.range N).filter (· ∈ S)).card ≤
      ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard := by
    rw [← Set.ncard_coe_finset,
      show (↑((Finset.range N).filter (· ∈ S)) : Set ℕ) = S ∩ Set.Iio N by ext x; simp [Set.mem_Iio, and_comm]]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) ((Set.finite_lt_nat N).subset Set.inter_subset_right)
  have hdiv_ge : (N : ℝ) / (Q : ℝ) - 1 ≤ ((N / Q : ℕ) : ℝ) := by
    have h1 : N < (N / Q + 1) * Q := by
      have := Nat.div_add_mod N Q; have := Nat.mod_lt N hQ; nlinarith
    have h1r : (N : ℝ) < (((N / Q : ℕ) : ℝ) + 1) * Q := by exact_mod_cast h1
    linarith [(div_lt_iff₀ hQ_pos).mpr h1r]
  have hlow : ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) ≤
      (({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} ∩ Set.Iio N).ncard : ℝ) := by
    calc ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ)
        ≤ ((N / Q : ℕ) : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg c)
      _ ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := by exact_mod_cast hcount N
      _ ≤ _ := by exact_mod_cast hmono_card
  rw [le_div_iff₀ hN_pos]
  have hrew : ((c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ)) * (N : ℝ) = ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) := by
    field_simp [hN_pos.ne', hQ_pos.ne']
  linarith

/-- For any unit complex number `z`, `‖1 + z‖^2 = 2 * (1 + z.re)`. -/
private lemma norm_one_add_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 : ℂ) + z‖ ^ 2 = 2 * (1 + z.re) := by
  have hnsq := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at hnsq
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  linarith

/-- Parseval identity on `(ZMod m)ˣ`: `φ(m) * ∑ g, (c g)^2 = ∑ χ, ‖∑ g, (c g : ℂ) * χ g‖^2`. -/
private lemma parseval_zmod_units {m : ℕ} [NeZero m] (c : (ZMod m)ˣ → ℝ) :
    (Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 =
      ∑ χ : DirichletCharacter ℂ m, ‖∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)‖ ^ 2 := by
  let F : DirichletCharacter ℂ m → ℂ := fun χ => ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)
  have hC : ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 : ℂ) =
      ∑ χ : DirichletCharacter ℂ m, (starRingEnd ℂ (F χ)) * F χ := by
    have hconj : ∀ χ : DirichletCharacter ℂ m,
        starRingEnd ℂ (F χ) = ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ ((g : ZMod m)⁻¹) := by
      intro χ
      simp only [F, map_sum, map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      have hinv_u : ((g⁻¹ : (ZMod m)ˣ) : ZMod m) = (g : ZMod m)⁻¹ := by
        have h1 : (g : ZMod m)⁻¹ * (g : ZMod m) = 1 :=
          (ZMod.inv_mul_eq_one_of_isUnit g.isUnit (g : ZMod m)).mpr rfl
        have h2 : (g : ZMod m) * ((g⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc ((g⁻¹ : (ZMod m)ˣ) : ZMod m)
            = ((g : ZMod m)⁻¹ * (g : ZMod m)) * ((g⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [h1, one_mul]
          _ = (g : ZMod m)⁻¹ * ((g : ZMod m) * ((g⁻¹ : (ZMod m)ˣ) : ZMod m)) := mul_assoc _ _ _
          _ = (g : ZMod m)⁻¹ := by rw [h2, mul_one]
      have hinv : χ ((g : ZMod m)⁻¹) = (χ (g : ZMod m))⁻¹ := by
        rw [← hinv_u]
        have hmul : χ (g : ZMod m) * χ ((g⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        exact inv_eq_of_mul_eq_one_right hmul |>.symm
      have hconj_eq : starRingEnd ℂ (χ (g : ZMod m)) = (χ (g : ZMod m))⁻¹ := by
        have h1 : (χ (g : ZMod m)) * starRingEnd ℂ (χ (g : ZMod m)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dirichlet_unit_eq_one χ g]; norm_num
        exact inv_eq_of_mul_eq_one_right h1 |>.symm
      rw [hinv, hconj_eq]
    simp_rw [hconj, F, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : ∑ g₁ : (ZMod m)ˣ, ∑ χ : DirichletCharacter ℂ m, ∑ g₂ : (ZMod m)ˣ,
          (c g₁ : ℂ) * χ ((g₁ : ZMod m)⁻¹) * ((c g₂ : ℂ) * χ (g₂ : ZMod m)) =
        ∑ g₁ : (ZMod m)ˣ, ∑ g₂ : (ZMod m)ˣ,
          (c g₁ : ℂ) * (c g₂ : ℂ) *
            ∑ χ : DirichletCharacter ℂ m, χ ((g₁ : ZMod m)⁻¹) * χ (g₂ : ZMod m) := by
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm]
    have horth : ∀ g₁ g₂ : (ZMod m)ˣ,
        ∑ χ : DirichletCharacter ℂ m, χ ((g₁ : ZMod m)⁻¹) * χ (g₂ : ZMod m) =
          if g₁ = g₂ then (Nat.totient m : ℂ) else 0 := by
      intro g₁ g₂
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ g₁.isUnit (g₂ : ZMod m)]
      simp [Units.ext_iff]
    simp_rw [horth]
    have hdiag : ∑ g₁ : (ZMod m)ˣ, ∑ g₂ : (ZMod m)ˣ,
          (c g₁ : ℂ) * (c g₂ : ℂ) * (if g₁ = g₂ then (Nat.totient m : ℂ) else 0) =
        ∑ g₁ : (ZMod m)ˣ, (c g₁ : ℂ) ^ 2 * (Nat.totient m : ℂ) := by
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_eq_single g₁]
      · simp [sq]
      · intro g₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    rw [hdiag, ← Finset.sum_mul, mul_comm]
    push_cast; rfl
  have hre := congrArg Complex.re hC
  have hlhs : ((Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 : ℂ).re =
      (Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 := by norm_cast
  have hrhs : (∑ χ : DirichletCharacter ℂ m, (starRingEnd ℂ (F χ)) * F χ).re =
      ∑ χ : DirichletCharacter ℂ m, ‖F χ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  linarith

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
  have hcardG : (Fintype.card (ZMod m)ˣ : ℝ) = (Nat.totient m : ℝ) := by
    exact_mod_cast ZMod.card_units_eq_totient m
  -- Count `c g = #{I ⊆ S | ∏ p ∈ I, u p = g}`.
  let c : (ZMod m)ˣ → ℝ := fun g => ((S.powerset.filter (fun I => (∏ p ∈ I, u p) = g)).card : ℝ)
  have hsum_c : ∑ g : (ZMod m)ˣ, c g = (2 : ℝ) ^ S.card := by
    have h1 : ∑ g : (ZMod m)ˣ, (S.powerset.filter (fun I => (∏ p ∈ I, u p) = g)).card = S.powerset.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun I : Finset ℕ => ∏ p ∈ I, u p)
        (s := S.powerset) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact this.symm
    have h2 : (S.powerset.card : ℝ) = (2 : ℝ) ^ S.card := by
      rw [Finset.card_powerset]; exact_mod_cast rfl
    have h3 : ∑ g : (ZMod m)ˣ, c g = (S.powerset.card : ℝ) := by simp only [c]; exact_mod_cast h1
    linarith
  have hc_zero : ∀ g ∈ (Finset.univ \ A), c g = 0 := by
    intro g hg
    have hnot : g ∉ A := (Finset.mem_sdiff.mp hg).2
    have hemp : S.powerset.filter (fun I => (∏ p ∈ I, u p) = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro I hI hprod
      exact hnot (Finset.mem_image.mpr ⟨I, hI, hprod⟩)
    simp [c, hemp]
  -- Fourier transform `F χ = ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m) = ∏ p ∈ S, (1 + χ p)`.
  let F : DirichletCharacter ℂ m → ℂ := fun χ => ∑ g : (ZMod m)ˣ, (c g : ℂ) * χ (g : ZMod m)
  have hF_eval : ∀ χ : DirichletCharacter ℂ m, F χ = ∏ p ∈ S, (1 + χ (p : ZMod m)) := by
    intro χ
    have h1 : F χ = ∑ I ∈ S.powerset, χ ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) := by
      simp only [F, c]
      have hfib : ∑ I ∈ S.powerset, χ ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) =
          ∑ g : (ZMod m)ˣ, ∑ I ∈ S.powerset.filter (fun I => (∏ p ∈ I, u p) = g),
            χ ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hcongr : ∑ I ∈ S.powerset.filter (fun I => (∏ p ∈ I, u p) = g),
            χ ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) =
          ∑ _I ∈ S.powerset.filter (fun I => (∏ p ∈ I, u p) = g), χ (g : ZMod m) :=
        Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      norm_cast
    rw [h1]
    have h2 : ∑ I ∈ S.powerset, χ ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) =
        ∑ I ∈ S.powerset, ∏ p ∈ I, χ (p : ZMod m) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [show ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) = (Units.coeHom (ZMod m)) (∏ p ∈ I, u p) from rfl,
        map_prod, map_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hcop : p.Coprime m := hS p (Finset.mem_powerset.mp hI hp)
      rw [Units.coeHom_apply, show u p = ZMod.unitOfCoprime p hcop from by dsimp only [u]; split_ifs; rfl, ZMod.coe_unitOfCoprime]
    rw [h2, Finset.prod_one_add]
  -- Exact Parseval identity on `(ZMod m)ˣ`: `φ(m) * ∑ g, (c g)^2 = ∑ χ, ‖F χ‖^2`.
  have hparseval : (Nat.totient m : ℝ) * ∑ g : (ZMod m)ˣ, (c g) ^ 2 =
      ∑ χ : DirichletCharacter ℂ m, ‖F χ‖ ^ 2 := parseval_zmod_units c
  -- Separate the principal character `χ = 1`, where `‖F 1‖^2 = (2^|S|)^2`!
  have hF1 : ‖F 1‖ ^ 2 = ((2 : ℝ) ^ S.card) ^ 2 := by
    rw [hF_eval 1]
    have hprod1 : ∏ p ∈ S, (1 + (1 : DirichletCharacter ℂ m) (p : ZMod m)) = ((2 : ℝ) ^ S.card : ℂ) := by
      have : ∀ p ∈ S, (1 : DirichletCharacter ℂ m) (p : ZMod m) = 1 := fun p hp =>
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p m).mpr (hS p hp))
      rw [Finset.prod_congr rfl fun p hp => by rw [this p hp]]
      rw [Finset.prod_const]; norm_num
    rw [hprod1, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsplit_chi : ∑ χ : DirichletCharacter ℂ m, ‖F χ‖ ^ 2 =
      ((2 : ℝ) ^ S.card) ^ 2 +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1), ‖F χ‖ ^ 2 := by
    have hunion : (Finset.univ : Finset (DirichletCharacter ℂ m)) =
        insert 1 ((Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)) := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne χ 1
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert (by simp), hF1]
  -- Variance identity: `∑ g, (c g - 2^|S|/φ(m))^2 = ∑ g, (c g)^2 - (2^|S|)^2 / φ(m)`.
  have hvar : ∑ g : (ZMod m)ˣ, (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 =
      (Nat.totient m : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1), ‖F χ‖ ^ 2 := by
    have hexp : ∑ g : (ZMod m)ˣ, (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 =
        (∑ g : (ZMod m)ˣ, (c g) ^ 2) - ((2 : ℝ) ^ S.card) ^ 2 / (Nat.totient m : ℝ) := by
      have h1 : ∀ g : (ZMod m)ˣ, (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 =
          (c g) ^ 2 - 2 * ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) * c g +
          ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 := fun g => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardG, hsum_c]
      field_simp [hphi_pos.ne']; ring
    rw [hexp]
    have hmul : (Nat.totient m : ℝ) *
        ((∑ g : (ZMod m)ˣ, (c g) ^ 2) - ((2 : ℝ) ^ S.card) ^ 2 / (Nat.totient m : ℝ)) =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1), ‖F χ‖ ^ 2 := by
      rw [mul_sub, mul_div_cancel₀ _ hphi_pos.ne', hparseval, hsplit_chi]; ring
    rw [← hmul, inv_mul_cancel_left₀ hphi_pos.ne']
  -- Lower bound LHS by restricting to `g ∈ univ \ A` where `c g = 0`!
  have hlow : ((Finset.univ \ A).card : ℝ) * ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 ≤
      ∑ g : (ZMod m)ˣ, (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 := by
    calc ((Finset.univ \ A).card : ℝ) * ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2
        = ∑ g ∈ (Finset.univ \ A), (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 := by
          symm
          calc ∑ g ∈ (Finset.univ \ A), (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2
              = ∑ _g ∈ (Finset.univ \ A), ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 := by
                refine Finset.sum_congr rfl fun g hg => by rw [hc_zero g hg]; ring
            _ = ((Finset.univ \ A).card : ℝ) * ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g : (ZMod m)ˣ, (c g - (2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  -- Rewrite `‖F χ‖^2 = 2^|S| * ∏ p ∈ S, (1 + (χ p).re)` using `norm_one_add_sq`.
  have hF_norm : ∀ χ : DirichletCharacter ℂ m,
      ‖F χ‖ ^ 2 = (2 : ℝ) ^ S.card * ∏ p ∈ S, (1 + (χ (p : ZMod m)).re) := by
    intro χ
    rw [hF_eval χ, norm_prod, ← Finset.prod_pow]
    have hfactor : ∀ p ∈ S, ‖(1 : ℂ) + χ (p : ZMod m)‖ ^ 2 = 2 * (1 + (χ (p : ZMod m)).re) :=
      fun p hp => norm_one_add_sq (by
        rw [← ZMod.coe_unitOfCoprime p (hS p hp)]
        exact norm_dirichlet_unit_eq_one χ (ZMod.unitOfCoprime p (hS p hp)))
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hvar] at hlow
  simp_rw [hF_norm, ← Finset.mul_sum] at hlow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  -- Multiply both sides of `hlow` by `φ(m)^2 / 2^|S|`!
  have hmul := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ (Nat.totient m : ℝ) ^ 2 / (2 : ℝ) ^ S.card by positivity)
  have hL : (Nat.totient m : ℝ) ^ 2 / (2 : ℝ) ^ S.card *
      (((Finset.univ \ A).card : ℝ) * ((2 : ℝ) ^ S.card / (Nat.totient m : ℝ)) ^ 2) =
      ((Finset.univ \ A).card : ℝ) * (2 : ℝ) ^ S.card := by
    field_simp [hphi_pos.ne', h2pos.ne']
  have hR : (Nat.totient m : ℝ) ^ 2 / (2 : ℝ) ^ S.card *
      ((Nat.totient m : ℝ)⁻¹ * ((2 : ℝ) ^ S.card *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
          ∏ p ∈ S, (1 + (χ (p : ZMod m)).re))) =
      (Nat.totient m : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
          ∏ p ∈ S, (1 + (χ (p : ZMod m)).re) := by
    field_simp [hphi_pos.ne', h2pos.ne']
  linarith

/-- **Dyadic Brun–Titchmarsh prime reciprocal bound in a single residue class**:
    for `m ≥ 3`, `x₁ ≤ x₂` with `x₁ ≥ m ^ 6`, and any `r : ℕ`:
    `∑ q ∈ (Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), 1 / q ≤
      (100 / φ(m)) * (log (log x₂) - log (log x₁) + 3)`. -/
theorem sum_primes_ap_inv_le {m x₁ x₂ : ℕ} (hm : 3 ≤ m)
    (hx₁ : m ^ 6 ≤ x₁) (h12 : x₁ ≤ x₂) (r : ℕ) :
    ∑ q ∈ (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ) ≤
      (100 / (Nat.totient m : ℝ)) * (Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3) := by
  have hm1 : 1 ≤ m := by omega
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
  have hx1_ge : 3 ≤ x₁ := by
    have : 3 ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left hm 6
    omega
  set k₁ := Nat.log 2 x₁
  set k₂ := Nat.log 2 x₂ + 1
  have hk1_le : k₁ ≤ k₂ := by
    have : Nat.log 2 x₁ ≤ Nat.log 2 x₂ := Nat.log_mono_right h12; omega
  have hk1_ge9 : 9 ≤ k₁ := by
    have h512 : 2 ^ 9 ≤ x₁ := by
      have : 3 ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left hm 6
      omega
    exact Nat.le_log_of_pow_le (by norm_num) h512
  -- Cover `(Ioc x₁ x₂).filter ...` by dyadic blocks `Ioc (2^k) (2^(k+1))` for `k ∈ Icc k₁ (k₂ - 1)`.
  have hcover : (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) ⊆
      (Finset.Icc k₁ (k₂ - 1)).biUnion fun k =>
        (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc] at hq ⊢
    rcases hq with ⟨⟨hq1, hq2⟩, hpr, hmod⟩
    let k := Nat.log 2 (q - 1)
    have hq_ge2 : 2 ≤ q := hpr.two_le
    have hq1_pos : q - 1 ≠ 0 := by omega
    have hlo : 2 ^ k ≤ q - 1 := Nat.pow_log_le_self 2 hq1_pos
    have hhi : q - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q - 1)
    have hk_lo : k₁ ≤ k := Nat.log_mono_right (by omega : x₁ ≤ q - 1)
    have hk_hi : k ≤ k₂ - 1 := by
      have : k ≤ Nat.log 2 x₂ := Nat.log_mono_right (by omega : q - 1 ≤ x₂)
      omega
    exact ⟨k, ⟨hk_lo, hk_hi⟩, ⟨by omega, by omega⟩, hpr, hmod⟩
  -- Bound each dyadic block `k ∈ Icc k₁ (k₂ - 1)` by `100 / (φ(m) * k)`.
  have hblock : ∀ k ∈ Finset.Icc k₁ (k₂ - 1),
      ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ) ≤
        100 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
    intro k hk
    have hk_ge : k₁ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk9 : 9 ≤ k := hk1_ge9.trans hk_ge
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
    let z := 2 ^ (k / 3)
    have hz_cube : m ^ 6 < 8 * z ^ 3 := by
      have h1 : x₁ < 2 ^ (k₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) x₁
      have h2 : 2 ^ (k₁ + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : k + 1 ≤ 3 * (k / 3) + 3 := by omega
      have h4 : 2 ^ (k + 1) ≤ 2 ^ (3 * (k / 3) + 3) := Nat.pow_le_pow_right (by norm_num) h3
      have h5 : 2 ^ (3 * (k / 3) + 3) = 8 * z ^ 3 := by
        simp only [z, ← pow_mul]; rw [mul_comm (k / 3) 3, pow_add]; norm_num; ring
      omega
    have hm2_le : m ^ 2 ≤ 2 * z := by
      by_contra hgt; push Not at hgt
      have : (2 * z) ^ 3 < (m ^ 2) ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num)
      have h1 : (2 * z) ^ 3 = 8 * z ^ 3 := by ring
      have h2 : (m ^ 2) ^ 3 = m ^ 6 := by ring
      omega
    have hz_ge_2m : 2 * m ≤ z := by
      by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le hm with rfl | hm4
      · have hk3 : 3 ≤ k / 3 := by omega
        have : 2 ^ 3 ≤ z := Nat.pow_le_pow_right (by norm_num) hk3
        omega
      · have hm4' : 4 ≤ m := hm4
        have : m ^ 2 < 4 * m := by nlinarith
        nlinarith
    -- Every prime `q ∈ (2^k, 2^(k+1)]` is `> z`, hence coprime to `sieveProd m z`.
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
      have hz_lt_q : z < q := by
        have : z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k 3)
        omega
      exact (Nat.coprime_primes hp_pr hpr).mpr (by omega)
    have hcard_le : (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).card : ℝ) ≤
        ((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2 := by
      have h1 : (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).card : ℝ) ≤
          (((Finset.Icc 1 (2 ^ (k + 1))).filter (fun b => b ≡ r [MOD m] ∧ (APBounds.sieveProd m z).Coprime b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_sieve
      exact h1.trans (APBounds.card_ap_coprime_le_bt hm1 r (2 ^ (k + 1)) hz_ge_2m)
    -- Lower bound `log (z / m) ≥ (k : ℝ) / 25` via `(z / m)^2 ≥ z / 2` and `k / 3 - 1 ≥ (4 / 27) * k`.
    have hlog_zm : (k : ℝ) / 25 ≤ Real.log ((z : ℝ) / (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have hz_pos : (0 : ℝ) < z := by positivity
      have hsq_ge : (z : ℝ) / 2 ≤ ((z : ℝ) / (m : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (m : ℝ) ^ 2 ≤ 2 * (z : ℝ) := by exact_mod_cast hm2_le
        nlinarith
      have hlog_sq := Real.log_le_log (by positivity) hsq_ge
      rw [Real.log_pow, Real.log_div hz_pos.ne' (by norm_num)] at hlog_sq
      have hlogz : Real.log (z : ℝ) = ((k / 3 : ℕ) : ℝ) * Real.log 2 := by
        simp only [z, Nat.cast_pow, Real.log_pow]; norm_num
      rw [hlogz] at hlog_sq
      have hlog2_lo : (2 / 3 : ℝ) < Real.log 2 := Mertens.log2_gt_two_thirds
      have hk3_ge : (4 / 27 : ℝ) * (k : ℝ) ≤ ((k / 3 : ℕ) : ℝ) - 1 := by
        have h1 : k ≤ 3 * (k / 3) + 2 := by omega
        have h1r : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        have hk9r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
        linarith
      have hprod : (8 / 81 : ℝ) * (k : ℝ) ≤ (((k / 3 : ℕ) : ℝ) - 1) * Real.log 2 := by
        nlinarith [show (0 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) - 1 by nlinarith]
      linarith
    -- Elementary bound `k ^ 2 ≤ 32 * z` by induction on `j = k / 3 ≥ 3`, giving `m * k ≤ 8 * z`.
    have hmk_le : (Nat.totient m : ℝ) * (k : ℝ) ≤ 8 * (z : ℝ) := by
      have hk2_le : k ^ 2 ≤ 32 * z := by
        have hind : ∀ j : ℕ, 3 ≤ j → (3 * j + 2) ^ 2 ≤ 32 * 2 ^ j := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ t ht ih =>
            rw [pow_succ 2 t]
            have hstep : (3 * (t + 1) + 2) ^ 2 ≤ 2 * (3 * t + 2) ^ 2 := by nlinarith
            nlinarith
        have hk_le : k ≤ 3 * (k / 3) + 2 := by omega
        have hsq : k ^ 2 ≤ (3 * (k / 3) + 2) ^ 2 := Nat.pow_le_pow_left hk_le 2
        exact hsq.trans (hind (k / 3) (by omega))
      have hmk_sq : (m * k) ^ 2 ≤ (8 * z) ^ 2 := by
        have h1 : (m * k) ^ 2 = m ^ 2 * k ^ 2 := by ring
        have h2 : (8 * z) ^ 2 = (2 * z) * (32 * z) := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul hm2_le hk2_le
      have hmk_nat : m * k ≤ 8 * z := by nlinarith
      have hphi_le : Nat.totient m ≤ m := Nat.totient_le m
      have hphik : Nat.totient m * k ≤ 8 * z := (Nat.mul_le_mul_right k hphi_le).trans hmk_nat
      exact_mod_cast hphik
    -- Bound `(z^2) / (2^k) ≤ 1 / z ≤ 8 / (φ(m) * k)` (actually `z^3 ≤ 2^k` since `3 * (k / 3) ≤ k`).
    have herr_term : (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) ≤ 8 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
      have hz3_le : (z : ℝ) ^ 3 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have : z ^ 3 ≤ 2 ^ k := by
          simp only [z, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hz_pos : (0 : ℝ) < z := by positivity
      have h1 : (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / (z : ℝ) := by
        rw [div_le_div_iff₀ h2k_pos hz_pos]; nlinarith
      have h2 : 1 / (z : ℝ) ≤ 8 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
        rw [div_le_div_iff₀ hz_pos (by positivity)]; linarith
      exact h1.trans h2
    -- Combine main term `2 / (φ(m) * (k / 25)) = 50 / (φ(m) * k)` + error `8 / (φ(m) * k)` ≤ `100 / (φ(m) * k)`!
    have hmain_term : (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))) / ((2 ^ k : ℕ) : ℝ) ≤
        50 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
      have h2eq : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      rw [h2eq, div_right_comm, mul_div_cancel_right₀ _ h2k_pos.ne']
      calc (2 : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))
          ≤ 2 / ((Nat.totient m : ℝ) * ((k : ℝ) / 25)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hlog_zm hphi_pos.le)
        _ = 50 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
            field_simp [hphi_pos.ne', hk_pos.ne']; ring
    calc ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
            (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hlo : 2 ^ k < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
          exact one_div_le_one_div_of_le h2k_pos (by exact_mod_cast hlo.le)
      _ = (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).card : ℝ) /
            ((2 ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ))) + (z : ℝ) ^ 2) /
            ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le h2k_pos.le
      _ = (((2 ^ (k + 1) : ℕ) : ℝ) / ((Nat.totient m : ℝ) * Real.log ((z : ℝ) / (m : ℝ)))) / ((2 ^ k : ℕ) : ℝ) +
          (z : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) := add_div _ _ _
      _ ≤ 50 / ((Nat.totient m : ℝ) * (k : ℝ)) + 8 / ((Nat.totient m : ℝ) * (k : ℝ)) :=
          add_le_add hmain_term herr_term
      _ ≤ 100 / ((Nat.totient m : ℝ) * (k : ℝ)) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  -- Sum `1 / k` over `k ∈ Icc k₁ (k₂ - 1)` and compare with `log (log x₂) - log (log x₁) + 3`.
  have hsum_inv_k : ∑ k ∈ Finset.Icc k₁ (k₂ - 1), (1 : ℝ) / (k : ℝ) ≤
      Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3 := by
    -- Elementary telescoping bound: `∑_{k = a}^b 1/k ≤ 1/a + log (b / a)` for `1 ≤ a ≤ b`.
    have htel : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
        ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
      intro a b ha hab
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
    have hk1_le_end : k₁ ≤ k₂ - 1 := by
      have : Nat.log 2 x₁ ≤ Nat.log 2 x₂ := Nat.log_mono_right h12; omega
    have h1 := htel k₁ (k₂ - 1) (by omega) hk1_le_end
    have hinv_le : (1 : ℝ) / (k₁ : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k₁)
    -- Bound `(k₂ - 1) / k₁ ≤ 2 * (log x₂ / log x₁)`!
    have hlogx1_pos : 0 < Real.log x₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < x₁))
    have hlogx2_pos : 0 < Real.log x₂ := Real.log_pos (by exact_mod_cast (by omega : 1 < x₂))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio_le : (((k₂ - 1 : ℕ) : ℝ) / (k₁ : ℝ)) ≤ 2 * (Real.log x₂ / Real.log x₁) := by
      have hlo1 : Real.log x₁ ≤ ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hlt : (x₁ : ℝ) < ((2 ^ (k₁ + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) x₁
        calc Real.log x₁ ≤ Real.log ((2 ^ (k₁ + 1) : ℕ) : ℝ) := Real.log_le_log (by positivity) hlt.le
          _ = ((k₁ + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
      have hhi2 : ((k₂ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x₂ := by
        have hle : ((2 ^ (k₂ - 1) : ℕ) : ℝ) ≤ (x₂ : ℝ) := by
          have hk2eq : k₂ - 1 = Nat.log 2 x₂ := by omega
          rw [hk2eq]
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : x₂ ≠ 0)
        calc ((k₂ - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 ^ (k₂ - 1) : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Real.log_pow]; norm_num
          _ ≤ Real.log x₂ := Real.log_le_log (by positivity) hle
      have hk1_2 : ((k₁ + 1 : ℕ) : ℝ) ≤ 2 * (k₁ : ℝ) := by
        have : k₁ + 1 ≤ 2 * k₁ := by omega
        exact_mod_cast this
      have hk1_pos : (0 : ℝ) < k₁ := by positivity
      rw [div_le_iff₀ hk1_pos]
      have hmul : ((k₂ - 1 : ℕ) : ℝ) * Real.log x₁ ≤ 2 * (k₁ : ℝ) * Real.log x₂ := by
        have h1' : ((k₂ - 1 : ℕ) : ℝ) * Real.log x₁ ≤ ((k₂ - 1 : ℕ) : ℝ) * (((k₁ + 1 : ℕ) : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlo1 (Nat.cast_nonneg _)
        have h2' : ((k₂ - 1 : ℕ) : ℝ) * (((k₁ + 1 : ℕ) : ℝ) * Real.log 2) =
            ((k₁ + 1 : ℕ) : ℝ) * (((k₂ - 1 : ℕ) : ℝ) * Real.log 2) := by ring
        have h3' : ((k₁ + 1 : ℕ) : ℝ) * (((k₂ - 1 : ℕ) : ℝ) * Real.log 2) ≤ (2 * (k₁ : ℝ)) * Real.log x₂ :=
          mul_le_mul hk1_2 hhi2 (by positivity) (by positivity)
        linarith
      rw [show 2 * (Real.log x₂ / Real.log x₁) * (k₁ : ℝ) = (2 * (k₁ : ℝ) * Real.log x₂) / Real.log x₁ by ring,
        le_div_iff₀ hlogx1_pos]
      exact hmul
    have hlog_ratio : Real.log (((k₂ - 1 : ℕ) : ℝ) / (k₁ : ℝ)) ≤
        Real.log (Real.log x₂) - Real.log (Real.log x₁) + 2 := by
      have hk21_pos : (0 : ℝ) < (k₂ - 1 : ℕ) := by exact_mod_cast (show 0 < k₂ - 1 by omega)
      have hk1_pos : (0 : ℝ) < k₁ := by positivity
      have hlr := Real.log_le_log (div_pos hk21_pos hk1_pos) hratio_le
      rw [Real.log_mul (by norm_num) (div_pos hlogx2_pos hlogx1_pos).ne',
        Real.log_div hlogx2_pos.ne' hlogx1_pos.ne'] at hlr
      have hlog2_lt := Mertens.log2_lt_one
      linarith
    linarith
  calc ∑ q ∈ (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), (1 : ℝ) / (q : ℝ)
      ≤ ∑ q ∈ (Finset.Icc k₁ (k₂ - 1)).biUnion
          (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])),
          (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc k₁ (k₂ - 1),
          ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
            (1 : ℝ) / (q : ℝ) :=
        Mertens.sum_biUnion_le _ _ _ fun _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc k₁ (k₂ - 1), 100 / ((Nat.totient m : ℝ) * (k : ℝ)) :=
        Finset.sum_le_sum hblock
    _ = (100 / (Nat.totient m : ℝ)) * ∑ k ∈ Finset.Icc k₁ (k₂ - 1), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (100 / (Nat.totient m : ℝ)) * (Real.log (Real.log x₂) - Real.log (Real.log x₁) + 3) :=
        mul_le_mul_of_nonneg_left hsum_inv_k (by positivity)

/-- Any prime `p > m²` (with `m ≥ 3`) is coprime to `m`. -/
private lemma prime_coprime_of_gt_sq {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hgt : m ^ 2 < p) : p.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
    nlinarith

/-- `(a * log m + b) / m ^ c → 0` for any `c > 0`. -/
private lemma tendsto_linear_log_div_rpow (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (a * Real.log (m : ℝ) + b) / (m : ℝ) ^ c) atTop (𝓝 0) := by
  have h1 := Mertens.tendsto_log_div_rpow hc
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have h3 : Tendsto (fun m : ℕ => a * (Real.log (m : ℝ) / (m : ℝ) ^ c) + b * (1 / (m : ℝ) ^ c))
      atTop (𝓝 0) := by
    simpa using (h1.const_mul a).add (h2.const_mul b)
  exact h3.congr fun m => by ring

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
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₁_cop : ∀ p ∈ P₁, p.Coprime m := fun p hp =>
    prime_coprime_of_gt_sq hm (hP₁ p hp) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hpointwise : ∀ n ∈ Finset.range (ProbCRT.primeProd P₁),
      ((Finset.univ \ A n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n) ≤
        (Nat.totient m : ℝ) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
            ∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1 := by
    intro n _
    have hS : ∀ p ∈ P₁.filter (· ∣ n), p.Coprime m := fun p hp => hP₁_cop p (Finset.mem_filter.mp hp).1
    have hbase := card_uncovered_units_mul_two_pow_le (m := m) (P₁.filter (· ∣ n)) hS
    refine hbase.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.prod_filter]
  have hsum_chi : ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
        ((Nat.totient m : ℝ) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
            ∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1) ≤
      (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log m) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_chi : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
        ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
          (∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1) ≤
        (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2) := by
      intro χ hχ_mem
      have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχ_mem).2
      rw [ProbCRT.sum_prod_dvd_eq hP₁ (fun p => 1 + (χ (p : ZMod m)).re)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hprod_le : ∏ p ∈ P₁, (1 + (1 + (χ (p : ZMod m)).re - 1) / (p : ℝ)) ≤
          Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := by
        rw [Real.exp_sum]
        refine Mertens.prod_le_prod_real P₁ _ _ (fun p hp => ?_) (fun p _ => ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP₁ p hp).two_le
          have hre : -1 ≤ (χ (p : ZMod m)).re :=
            (abs_le.mp ((Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _))).1
          have hdiv : -(1 / (p : ℝ)) ≤ (χ (p : ZMod m)).re / (p : ℝ) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right hre (by linarith)
          have h12 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith [show 1 + (1 + (χ (p : ZMod m)).re - 1) / (p : ℝ) = 1 + (χ (p : ZMod m)).re / (p : ℝ) by ring]
        · rw [show 1 + (1 + (χ (p : ZMod m)).re - 1) / (p : ℝ) = (χ (p : ZMod m)).re / (p : ℝ) + 1 by ring]
          exact Real.add_one_le_exp _
      have hsum_bound := EulerPrimeSum.sum_re_chi_div_prime_le hm hχ hx₁
      have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      calc ∏ p ∈ P₁, (1 + (1 + (χ (p : ZMod m)).re - 1) / (p : ℝ))
          ≤ Real.exp (∑ p ∈ P₁, (χ (p : ZMod m)).re / (p : ℝ)) := hprod_le
        _ ≤ Real.exp (2 * Real.log (Real.log m) + 90) := Real.exp_le_exp.mpr hsum_bound
        _ = Real.exp 90 * (Real.log m) ^ 2 := by
            rw [Real.exp_add, mul_comm, show (2 : ℝ) * Real.log (Real.log m) = ((2 : ℕ) : ℝ) * Real.log (Real.log m) by norm_num,
              ← Real.log_pow, Real.exp_log (pow_pos hlogm_pos 2)]
    have hcard_chi : (((Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)).card : ℝ) ≤
        (Nat.totient m : ℝ) := by
      have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)).card ≤
          Fintype.card (DirichletCharacter ℂ m) := Finset.card_filter_le _ _
      have h2 : Fintype.card (DirichletCharacter ℂ m) = Nat.totient m := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
      exact_mod_cast (h1.trans_eq h2)
    calc (Nat.totient m : ℝ) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
            ∑ n ∈ Finset.range (ProbCRT.primeProd P₁),
              (∏ p ∈ P₁, if p ∣ n then (1 + (χ (p : ZMod m)).re) else 1)
        ≤ (Nat.totient m : ℝ) *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1),
            ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_chi) (Nat.cast_nonneg _)
      _ = (Nat.totient m : ℝ) *
            ((((Finset.univ : Finset (DirichletCharacter ℂ m)).filter (· ≠ 1)).card : ℝ) *
              ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.totient m : ℝ) *
            ((Nat.totient m : ℝ) * ((ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Real.log m) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hcard_chi (by positivity)
      _ = (ProbCRT.primeProd P₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log m) ^ 2) := by
          ring
  exact (Finset.sum_le_sum hpointwise).trans hsum_chi

/-- **Step A (`P₁` bad-count bound):** among `n < Q₁`, at most `(2ε/3) * Q₁` integers fail either
    the Chebyshev `ω_{P₁}(n)` concentration window `[K₀, K₁]` or the Parseval coverage bound
    `|(ZMod m)ˣ \ A(n)| ≤ m^{-η/4} φ(m)`. -/
private lemma card_bad_P1_le {m x₁ : ℕ} [NeZero m] {β η δ₀ ε : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hβ_gt1 : 1 < β) (hη_def : η = β * Real.log 2 - 1) (hδ₀_def : δ₀ = η / (4 * Real.log 2))
    (hη_pos : 0 < η) (hδ₀_pos : 0 < δ₀)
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
    let u : ℕ → (ZMod m)ˣ := fun p => if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
    let A : ℕ → Finset (ZMod m)ˣ := fun n =>
      (P₁.filter (· ∣ n)).powerset.image (fun I => ∏ p ∈ I, u p)
    let Good₁ : ℕ → Prop := fun n =>
      K₀ ≤ ProbCRT.omegaIn P₁ n ∧ ProbCRT.omegaIn P₁ n ≤ K₁ ∧
      ((Finset.univ \ A n).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)
    (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤ (2 * ε / 3) * (Q₁ : ℝ) := by
  classical
  intro P₁ Q₁ K₀ K₁ u A Good₁
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set μ₁ : ℝ := ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)
  let BadCheb := (Finset.range Q₁).filter (fun n => (δ₀ / 2) * Real.log (m : ℝ) ≤ |(ProbCRT.omegaIn P₁ n : ℝ) - μ₁|)
  let BadCov := (Finset.range Q₁).filter (fun n => K₀ ≤ ProbCRT.omegaIn P₁ n ∧
    (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) < ((Finset.univ \ A n).card : ℝ))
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
      refine ⟨hnQ, ?_⟩
      have hK₀_le : (K₀ : ℝ) ≤ (β - δ₀) * Real.log (m : ℝ) + 1 := by
        have hδβ : δ₀ < β := by
          rw [hδ₀_def, hη_def, div_lt_iff₀ (by positivity)]
          linarith only [mul_pos (show (0 : ℝ) < β by linarith only [hβ_gt1]) hlog2_pos]
        have := Nat.ceil_lt_add_one (mul_nonneg (show (0 : ℝ) ≤ β - δ₀ by linarith only [hδβ]) hlogm_pos.le)
        linarith only [this]
      have hK₁_ge : (β + δ₀) * Real.log (m : ℝ) - 1 ≤ (K₁ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((β + δ₀) * Real.log (m : ℝ))]
      by_cases hlt : ProbCRT.omegaIn P₁ n < K₀
      · have h1 : (ProbCRT.omegaIn P₁ n : ℝ) < (K₀ : ℝ) := by exact_mod_cast hlt
        have h2 : (δ₀ / 2) * Real.log (m : ℝ) ≤ μ₁ - (ProbCRT.omegaIn P₁ n : ℝ) := by
          linarith [hμ₁_bounds.1, hK₀_le, hll46]
        have h3 := neg_le_abs ((ProbCRT.omegaIn P₁ n : ℝ) - μ₁)
        linarith only [h2, h3]
      · have hgt : K₁ < ProbCRT.omegaIn P₁ n := by omega
        have h1 : (K₁ : ℝ) < (ProbCRT.omegaIn P₁ n : ℝ) := by exact_mod_cast hgt
        have h2 : (δ₀ / 2) * Real.log (m : ℝ) ≤ (ProbCRT.omegaIn P₁ n : ℝ) - μ₁ := by
          linarith only [hμ₁_bounds.2, hK₁_ge, h1, hll46, hll_nn]
        exact h2.trans (le_abs_self _)
  have hcheb_card : (BadCheb.card : ℝ) ≤ (ε / 3) * (Q₁ : ℝ) := by
    have h1 := ProbCRT.card_omegaIn_dev_le hP₁ (show 0 < (δ₀ / 2) * Real.log (m : ℝ) by positivity)
    calc (BadCheb.card : ℝ)
        ≤ (Q₁ : ℝ) * μ₁ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 := h1
      _ = (Q₁ : ℝ) * (μ₁ / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ (Q₁ : ℝ) * ((β * Real.log (m : ℝ) + 45) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (Q₁ : ℝ) * (ε / 3) := mul_le_mul_of_nonneg_left hcheb.le (Nat.cast_nonneg _)
      _ = (ε / 3) * (Q₁ : ℝ) := by ring
  have hcov_card : (BadCov.card : ℝ) ≤ (ε / 3) * (Q₁ : ℝ) := by
    have h2K₀ : (m : ℝ) ^ (1 + 3 * η / 4) ≤ (2 : ℝ) ^ K₀ := by
      have hK₀_ge : (β - δ₀) * Real.log (m : ℝ) ≤ (K₀ : ℝ) := Nat.le_ceil _
      have hexp : (1 + 3 * η / 4) * Real.log (m : ℝ) ≤ (K₀ : ℝ) * Real.log 2 := by
        have hcoef : 1 + 3 * η / 4 = (β - δ₀) * Real.log 2 := by
          rw [hδ₀_def, hη_def]; field_simp [hlog2_pos.ne']; ring
        rw [hcoef]; nlinarith
      calc (m : ℝ) ^ (1 + 3 * η / 4) = Real.exp ((1 + 3 * η / 4) * Real.log (m : ℝ)) := by
            rw [Real.rpow_def_of_pos hm_pos, mul_comm]
        _ ≤ Real.exp ((K₀ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
        _ = (2 : ℝ) ^ K₀ := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have havg := avg_uncovered_mul_two_pow_le hm3 hx1_ge_m2
    have hmark_step : (BadCov.card : ℝ) * ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4)) ≤
        (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := by
      calc (BadCov.card : ℝ) * ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4))
          = ∑ _n ∈ BadCov, ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ BadCov, (((Finset.univ \ A n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := (Finset.mem_filter.mp hn).2
            have h2pow : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n) :=
              pow_le_pow_right₀ (by norm_num) hn'.1
            exact mul_le_mul hn'.2.le (h2K₀.trans h2pow) (by positivity) (by positivity)
        _ ≤ ∑ n ∈ Finset.range Q₁, (((Finset.univ \ A n).card : ℝ) * (2 : ℝ) ^ (ProbCRT.omegaIn P₁ n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := havg
    have hcomb : (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ) * (m : ℝ) ^ (1 + 3 * η / 4) =
        (Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2)) := by
      have hr : (m : ℝ) ^ (-(η / 4)) * (m : ℝ) ^ (1 + 3 * η / 4) = (m : ℝ) * (m : ℝ) ^ (η / 2) := by
        rw [← Real.rpow_add hm_pos, show -(η / 4) + (1 + 3 * η / 4) = 1 + η / 2 by ring,
          Real.rpow_add hm_pos, Real.rpow_one]
      rw [← hr]; ring
    rw [hcomb] at hmark_step
    have hden_pos : 0 < (Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2)) := by positivity
    have hphi_le_m : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have hdiv_le : (BadCov.card : ℝ) ≤
        (Q₁ : ℝ) * (Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2)) := by
      rw [← le_div_iff₀ hden_pos] at hmark_step
      refine hmark_step.trans ?_
      have hstep : (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) ≤
          (Q₁ : ℝ) * (Real.exp 90 * ((Nat.totient m : ℝ) * (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsq : (Nat.totient m : ℝ) ^ 2 ≤ (Nat.totient m : ℝ) * (m : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hphi_le_m hphi_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.exp_pos 90).le) (sq_nonneg _)
      calc (Q₁ : ℝ) * (Real.exp 90 * (Nat.totient m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) /
            ((Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2)))
          ≤ (Q₁ : ℝ) * (Real.exp 90 * ((Nat.totient m : ℝ) * (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) /
            ((Nat.totient m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (η / 2))) :=
            div_le_div_of_nonneg_right hstep hden_pos.le
        _ = (Q₁ : ℝ) * (Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2)) := by
            field_simp [hphi_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hm_pos (η / 2)).ne']
    calc (BadCov.card : ℝ)
        ≤ (Q₁ : ℝ) * (Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2)) := hdiv_le
      _ ≤ (Q₁ : ℝ) * (ε / 3) := mul_le_mul_of_nonneg_left hmark.le (Nat.cast_nonneg _)
      _ = (ε / 3) * (Q₁ : ℝ) := by ring
  have hcard_union : (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤
      (BadCheb.card : ℝ) + (BadCov.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
  linarith

/-- **Step B (`P₂` completion bound):** whenever `A_set ⊆ (ZMod m)ˣ` misses at most
    `m^{-η/4} φ(m)` residue classes, at least `(1 - ε/3) * Q₂` integers in `range Q₂` are divisible
    by a prime `q ∈ P₂` with `(u q)⁻¹ ∈ A_set`. -/
private lemma card_good_P2_ge {m x₁ x₂ : ℕ} [NeZero m] {α β η ε : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m6 : m ^ 6 ≤ x₁) (hx1_le_x2 : x₁ ≤ x₂)
    (hβ_lt : β < α) (h4mβ : 4 ≤ (m : ℝ) ^ β)
    (hlogx1_lo : (m : ℝ) ^ β - 1 ≤ Real.log (x₁ : ℝ))
    (hlogx1_hi : Real.log (x₁ : ℝ) ≤ (m : ℝ) ^ β)
    (hlogx2_lo : (m : ℝ) ^ α / 2 - 1 ≤ Real.log (x₂ : ℝ))
    (hlogx2_hi : Real.log (x₂ : ℝ) ≤ (m : ℝ) ^ α / 2)
    (hmβ_le_ma2 : (m : ℝ) ^ β ≤ (m : ℝ) ^ α / 2)
    (hbadp2 : 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) ≤ 1)
    (hp2surv : Real.exp (-((α - β) * Real.log (m : ℝ) - 46)) < ε / 3)
    (A_set : Finset (ZMod m)ˣ)
    (hcov : ((Finset.univ \ A_set).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)) :
    let P₂ := (Finset.Ioc x₁ x₂).filter Nat.Prime
    let Q₂ := ProbCRT.primeProd P₂
    let u : ℕ → (ZMod m)ˣ := fun p => if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
    let B := P₂.filter (fun q => (u q)⁻¹ ∈ A_set)
    (1 - ε / 3) * (Q₂ : ℝ) ≤ (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B, q ∣ n₂)).card : ℝ) := by
  classical
  intro P₂ Q₂ u B
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := Mertens.log2_lt_one
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hx1_ge_m2 : m ^ 2 ≤ x₁ := (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 6)).trans hx1_ge_m6
  have hx1_ge3 : 3 ≤ x₁ := (by nlinarith : 3 ≤ m ^ 2).trans hx1_ge_m2
  have hcomp : (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) =
      (Q₂ : ℝ) * ∏ q ∈ B, (1 - 1 / (q : ℝ)) := by
    have h1 : (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) =
        ∑ n₂ ∈ Finset.range Q₂, ∏ q ∈ P₂, if q ∣ n₂ then (if q ∈ B then (0 : ℝ) else 1) else 1 := by
      symm
      have hterm : ∀ n₂ ∈ Finset.range Q₂,
          (∏ q ∈ P₂, if q ∣ n₂ then (if q ∈ B then (0 : ℝ) else 1) else 1) =
            if ∀ q ∈ B, ¬ q ∣ n₂ then (1 : ℝ) else 0 := by
        intro n₂ _
        split_ifs with hall
        · refine Finset.prod_eq_one fun q _ => ?_
          split_ifs with hqd hqB
          · exact absurd hqd (hall q hqB)
          · rfl
          · rfl
        · push Not at hall
          obtain ⟨q₀, hq₀B, hq₀d⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_filter.mp hq₀B).1 (by simp [hq₀d, hq₀B])
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    rw [h1, ProbCRT.sum_prod_dvd_eq hP₂]
    congr 1
    have hpart : P₂ = B ∪ (P₂ \ B) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    rw [hpart, Finset.prod_union Finset.disjoint_sdiff]
    have hones : ∏ q ∈ (P₂ \ B), (1 + ((if q ∈ B then (0 : ℝ) else 1) - 1) / (q : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      have hnot : q ∉ B := (Finset.mem_sdiff.mp hq).2
      simp [hnot]
    rw [hones, mul_one]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [hq, ↓reduceIte]; ring
  have hsumB_ge : (α - β) * Real.log (m : ℝ) - 46 ≤ ∑ q ∈ B, (1 : ℝ) / (q : ℝ) := by
    have hsumP₂_ge : (α - β) * Real.log (m : ℝ) - 45 ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := by
      have hmert := (abs_le.mp (Mertens.abs_sum_primes_Ioc_inv_sub_le hx1_ge3 hx1_le_x2)).1
      have hllx2_lo : α * Real.log (m : ℝ) - 2 ≤ Real.log (Real.log (x₂ : ℝ)) := by
        have hma : (m : ℝ) ^ α / 4 ≤ Real.log (x₂ : ℝ) := by linarith
        have h1 := Real.log_le_log (by positivity) hma
        rw [Real.log_div (Real.rpow_pos_of_pos hm_pos α).ne' (by norm_num), Real.log_rpow hm_pos] at h1
        have hlog4 : Real.log 4 < 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
        linarith
      have hllx1_hi : Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ) := by
        calc Real.log (Real.log (x₁ : ℝ)) ≤ Real.log ((m : ℝ) ^ β) :=
              Real.log_le_log (by linarith) hlogx1_hi
          _ = β * Real.log (m : ℝ) := Real.log_rpow hm_pos β
      linarith
    have hbadP₂_le : ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ) ≤ 1 := by
      have hP₂_cop : ∀ q ∈ P₂, q.Coprime m := fun q hq =>
        prime_coprime_of_gt_sq hm3 (hP₂ q hq)
          (lt_of_le_of_lt hx1_ge_m2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
      have hcover_bad : P₂ \ B ⊆
          (Finset.univ \ A_set).biUnion fun g =>
            (Finset.Ioc x₁ x₂).filter (fun q => q.Prime ∧ q ≡ ((g⁻¹ : (ZMod m)ˣ) : ZMod m).val [MOD m]) := by
        intro q hq
        simp only [Finset.mem_sdiff, B, Finset.mem_filter, not_and] at hq
        rcases hq with ⟨hqP₂, hnot⟩
        have hnotA : (u q)⁻¹ ∉ A_set := hnot hqP₂
        simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨(u q)⁻¹, hnotA, (Finset.mem_filter.mp hqP₂).1, (Finset.mem_filter.mp hqP₂).2, ?_⟩
        rw [inv_inv]
        have hcop : q.Coprime m := hP₂_cop q hqP₂
        have huq : ((u q : (ZMod m)ˣ) : ZMod m) = (q : ZMod m) := by
          rw [show u q = ZMod.unitOfCoprime q hcop from by dsimp only [u]; split_ifs; rfl, ZMod.coe_unitOfCoprime]
        rw [huq, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hll_diff : Real.log (Real.log (x₂ : ℝ)) - Real.log (Real.log (x₁ : ℝ)) + 3 ≤
          (α - β) * Real.log (m : ℝ) + 5 := by
        have hllx2_hi : Real.log (Real.log (x₂ : ℝ)) ≤ α * Real.log (m : ℝ) := by
          have h1 : Real.log (x₂ : ℝ) ≤ (m : ℝ) ^ α := by linarith only [hlogx2_hi, Real.rpow_pos_of_pos hm_pos α]
          have hlogx2_pos : 0 < Real.log (x₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x₂))
          calc Real.log (Real.log (x₂ : ℝ)) ≤ Real.log ((m : ℝ) ^ α) :=
                Real.log_le_log hlogx2_pos h1
            _ = α * Real.log (m : ℝ) := Real.log_rpow hm_pos α
        have hllx1_lo : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) := by
          have hhalf : (m : ℝ) ^ β / 2 ≤ Real.log (x₁ : ℝ) := by linarith
          have h1 := Real.log_le_log (by positivity) hhalf
          rw [Real.log_div (Real.rpow_pos_of_pos hm_pos β).ne' (by norm_num), Real.log_rpow hm_pos] at h1
          linarith
        linarith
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
              ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) := by
            refine Finset.sum_le_sum fun g _ => ?_
            exact (sum_primes_ap_inv_le hm3 hx1_ge_m6 hx1_le_x2 _).trans
              (mul_le_mul_of_nonneg_left hll_diff (by positivity))
        _ = ((Finset.univ \ A_set).card : ℝ) * ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)) *
              ((100 / (Nat.totient m : ℝ)) * ((α - β) * Real.log (m : ℝ) + 5)) := by
            refine mul_le_mul_of_nonneg_right hcov ?_
            have hnn : 0 ≤ (α - β) * Real.log (m : ℝ) + 5 := by
              have := mul_nonneg (show (0 : ℝ) ≤ α - β by linarith only [hβ_lt]) hlogm_pos.le
              linarith only [this]
            exact mul_nonneg (div_nonneg (by norm_num) hphi_pos.le) hnn
        _ = 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) := by
            rw [Real.rpow_neg hm_pos.le]
            field_simp [hphi_pos.ne', (Real.rpow_pos_of_pos hm_pos (η / 4)).ne']
        _ ≤ 1 := hbadp2
    have hsplitP₂ : ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) =
        ∑ q ∈ B, (1 : ℝ) / (q : ℝ) + ∑ q ∈ P₂ \ B, (1 : ℝ) / (q : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    linarith
  have hprod_le : ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ ε / 3 := by
    have h1 : ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ Real.exp (-(∑ q ∈ B, (1 : ℝ) / (q : ℝ))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Mertens.prod_le_prod_real B _ _ (fun q hq => ?_) (fun q _ => ?_)
      · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP₂ q (Finset.mem_filter.mp hq).1).two_le
        have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    exact h1.trans ((Real.exp_le_exp.mpr (by linarith)).trans hp2surv.le)
  have hcomp_le : (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) ≤ (ε / 3) * (Q₂ : ℝ) := by
    rw [hcomp, mul_comm]; exact mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _)
  have htot : ((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B, q ∣ n₂)).card +
      ((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card = Q₂ := by
    have hiff : ∀ n₂, ¬ (∃ q ∈ B, q ∣ n₂) ↔ ∀ q ∈ B, ¬ q ∣ n₂ := by intro n₂; push Not; rfl
    simp_rw [← hiff]
    simpa [Finset.sum_const, Finset.card_range] using
      Finset.sum_filter_add_sum_filter_not (Finset.range Q₂) (fun n₂ => ∃ q ∈ B, q ∣ n₂) (fun _ => (1 : ℕ))
  have htotR : (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B, q ∣ n₂)).card : ℝ) +
      (((Finset.range Q₂).filter (fun n₂ => ∀ q ∈ B, ¬ q ∣ n₂)).card : ℝ) = (Q₂ : ℝ) := by
    exact_mod_cast htot
  linarith

/-- **Step C (divisor construction):** a prime `q ∈ P₂` dividing `n` together with a subset
    `I ⊆ P₁ ∩ Div(n)` of size `≤ K₁` whose product mod `m` equals `q⁻¹` yields a divisor
    `d = q * ∏_{p ∈ I} p ∣ n` with `d ≡ 1 (mod m)` and `1 < d < exp(m^α)`. -/
private lemma good_subset_divSet {m x₁ x₂ K₁ : ℕ} [NeZero m] {α β : ℝ}
    (hm3 : 3 ≤ m) (hx1_ge_m2 : m ^ 2 ≤ x₁)
    (hx1_le_exp : (x₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ β))
    (hx2_le_exp : (x₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ α / 2))
    (hexp_lt : (m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β < (m : ℝ) ^ α)
    {n : ℕ}
    (hω_le : ProbCRT.omegaIn ((Finset.Ioc (m ^ 2) x₁).filter Nat.Prime) n ≤ K₁)
    (hq_exists : ∃ q ∈ ((Finset.Ioc x₁ x₂).filter Nat.Prime).filter (fun q =>
        (if h : q.Coprime m then ZMod.unitOfCoprime q h else 1)⁻¹ ∈
          (((Finset.Ioc (m ^ 2) x₁).filter Nat.Prime).filter (· ∣ n)).powerset.image
            (fun I => ∏ p ∈ I, if h : p.Coprime m then ZMod.unitOfCoprime p h else 1)),
        q ∣ n) :
    ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n := by
  classical
  set P₁ : Finset ℕ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc x₁ x₂).filter Nat.Prime
  let u : ℕ → (ZMod m)ˣ := fun p => if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hP₁₂_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  rcases hq_exists with ⟨q, hqB, hqn⟩
  have hqP₂ : q ∈ P₂ := (Finset.mem_filter.mp hqB).1
  have hqA : (u q)⁻¹ ∈ (P₁.filter (· ∣ n)).powerset.image (fun I => ∏ p ∈ I, u p) :=
    (Finset.mem_filter.mp hqB).2
  obtain ⟨I, hI_pow, hI_prod⟩ := Finset.mem_image.mp hqA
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
    have huq : (q : ZMod m) = ((u q : (ZMod m)ˣ) : ZMod m) := by
      rw [show u q = ZMod.unitOfCoprime q hq_cop from by dsimp only [u]; split_ifs; rfl, ZMod.coe_unitOfCoprime]
    have huI : (∏ p ∈ I, (p : ZMod m)) = ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) := by
      rw [show ((∏ p ∈ I, u p : (ZMod m)ˣ) : ZMod m) = (Units.coeHom (ZMod m)) (∏ p ∈ I, u p) from rfl, map_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpcop : p.Coprime m := hI_cop p hp
      rw [Units.coeHom_apply, show u p = ZMod.unitOfCoprime p hpcop from by dsimp only [u]; split_ifs; rfl,
        ZMod.coe_unitOfCoprime]
    rw [huq, huI, hI_prod, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hq2 : 2 ≤ q := (hP₂ q hqP₂).two_le
    have hIpos : 1 ≤ ∏ p ∈ I, p := Finset.one_le_prod fun p hp => (hP₁ p (Finset.mem_filter.mp (hI_sub hp)).1).one_le
    have hd_gt1 : 1 < d :=
      calc 1 < 2 := by norm_num
        _ ≤ q := hq2
        _ = q * 1 := (mul_one q).symm
        _ ≤ q * ∏ p ∈ I, p := Nat.mul_le_mul_left q hIpos
    exact_mod_cast hd_gt1
  · have hm_pos : (0 : ℝ) < m := by positivity
    have hq_le : (q : ℝ) ≤ Real.exp ((m : ℝ) ^ α / 2) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqP₂).1).2 : (q : ℝ) ≤ (x₂ : ℝ)).trans hx2_le_exp
    have hI_le : ((∏ p ∈ I, p : ℕ) : ℝ) ≤ Real.exp ((K₁ : ℝ) * (m : ℝ) ^ β) := by
      have h1 : ((∏ p ∈ I, p : ℕ) : ℝ) ≤ (x₁ : ℝ) ^ I.card := by
        rw [Nat.cast_prod]
        calc ∏ p ∈ I, (p : ℝ) ≤ ∏ _p ∈ I, (x₁ : ℝ) := by
              refine Mertens.prod_le_prod_real I _ _ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
              exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hI_sub hp)).1).1).2
          _ = (x₁ : ℝ) ^ I.card := Finset.prod_const _
      have hIcard : I.card ≤ K₁ := (Finset.card_le_card hI_sub).trans hω_le
      have h2 : (x₁ : ℝ) ^ I.card ≤ (Real.exp ((m : ℝ) ^ β)) ^ K₁ :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hx1_le_exp _).trans
          (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hIcard)
      rw [← Real.exp_nat_mul] at h2
      exact h1.trans h2
    calc (d : ℝ) = (q : ℝ) * ((∏ p ∈ I, p : ℕ) : ℝ) := by simp [d]
      _ ≤ Real.exp ((m : ℝ) ^ α / 2) * Real.exp ((K₁ : ℝ) * (m : ℝ) ^ β) :=
          mul_le_mul hq_le hI_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β) := (Real.exp_add _ _).symm
      _ < Real.exp ((m : ℝ) ^ α) := Real.exp_lt_exp.mpr hexp_lt
  · have hI_dvd : (∏ p ∈ I, p) ∣ n := by
      have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ n) → (∏ p ∈ S, p) ∣ n := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hps ih =>
          intro hS
          have hp := hS p (Finset.mem_insert_self p s)
          have hs : ∀ r ∈ s, r.Prime ∧ r ∣ n := fun r hr => hS r (Finset.mem_insert_of_mem hr)
          rw [Finset.prod_insert hps]
          have hcop : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hp.1 (hs r hr).1).mpr fun heq => hps (heq ▸ hr)
          exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)
      exact hind I fun p hp => ⟨hP₁ p (Finset.mem_filter.mp (hI_sub hp)).1, (Finset.mem_filter.mp (hI_sub hp)).2⟩
    have hq_cop_I : q.Coprime (∏ p ∈ I, p) := Nat.Coprime.prod_right fun p hp =>
      let hpP1 : p ∈ P₁ := (Finset.mem_filter.mp (hI_sub hp)).1
      (Nat.coprime_primes (hP₂ q hqP₂) (hP₁ p hpP1)).mpr
        fun heq => Finset.disjoint_left.mp hP₁₂_disj hpP1 (heq ▸ hqP₂)
    exact hq_cop_I.mul_dvd_of_dvd_of_dvd hqn hI_dvd

/-- **Step D (CRT fiber counting):** for coprime prime products `Q₁, Q₂` and `Q₁`-periodic `Good₁, B`
    with `B n ⊆ P₂`, counting `{n < Q₁ * Q₂ | Good₁ n ∧ ∃ q ∈ B n, q ∣ n}` factors cleanly over
    `n₁ < Q₁` and `n₂ < Q₂`. -/
private lemma card_crt_good_eq {P₁ P₂ : Finset ℕ}
    (hQ₁_pos : 0 < ProbCRT.primeProd P₁) (hQ₂_pos : 0 < ProbCRT.primeProd P₂)
    (hQ₁₂_cop : (ProbCRT.primeProd P₁).Coprime (ProbCRT.primeProd P₂))
    (Good₁ : ℕ → Prop) (B : ℕ → Finset ℕ)
    (hB_sub : ∀ n, B n ⊆ P₂)
    (hGood_mod : ∀ n, Good₁ n ↔ Good₁ (n % ProbCRT.primeProd P₁))
    (hB_mod : ∀ n, B n = B (n % ProbCRT.primeProd P₁)) :
    open scoped Classical in
    (((Finset.range (ProbCRT.primeProd P₁ * ProbCRT.primeProd P₂)).filter
        (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card : ℝ) =
      ∑ n₁ ∈ (Finset.range (ProbCRT.primeProd P₁)).filter Good₁,
        (((Finset.range (ProbCRT.primeProd P₂)).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) := by
  classical
  set Q₁ := ProbCRT.primeProd P₁
  set Q₂ := ProbCRT.primeProd P₂
  have hind_split : ∀ n ∈ Finset.range (Q₁ * Q₂),
      (if Good₁ n ∧ ∃ q ∈ B n, q ∣ n then (1 : ℝ) else 0) =
        ∑ n₁ ∈ (Finset.range Q₁).filter Good₁,
          (if n ≡ n₁ [MOD Q₁] then (1 : ℝ) else 0) *
            (if ∃ q ∈ B n₁, q ∣ n then (1 : ℝ) else 0) := by
    intro n _
    have hn1_mem : n % Q₁ ∈ Finset.range Q₁ := Finset.mem_range.mpr (Nat.mod_lt n hQ₁_pos)
    have hmod_n1 : n ≡ n % Q₁ [MOD Q₁] := (Nat.mod_modEq n Q₁).symm
    by_cases hg : Good₁ (n % Q₁)
    · rw [Finset.sum_eq_single (n % Q₁)]
      · simp only [hGood_mod n, hg, true_and, hB_mod n, hmod_n1, ↓reduceIte, one_mul]
      · intro n₁ hn₁ hne
        have hn1_lt : n₁ < Q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
        have hnot : ¬ n ≡ n₁ [MOD Q₁] := fun h => by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hn1_lt] at h; exact hne h.symm
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hn1_mem, hg⟩) hnot
    · have hnotS : ¬ (Good₁ n ∧ ∃ q ∈ B n, q ∣ n) := fun h => hg ((hGood_mod n).mp h.1)
      simp only [hnotS, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun n₁ hn₁ => ?_
      have hn1_lt : n₁ < Q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
      have hn1_g : Good₁ n₁ := (Finset.mem_filter.mp hn₁).2
      have hnot : ¬ n ≡ n₁ [MOD Q₁] := fun h => by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hn1_lt] at h; exact hg (h ▸ hn1_g)
      simp [hnot]
  rw [← Finset.sum_boole, Finset.sum_congr rfl hind_split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  have hf1 : ∀ a b, a ≡ b [MOD Q₁] →
      (if a ≡ n₁ [MOD Q₁] then (1 : ℝ) else 0) = (if b ≡ n₁ [MOD Q₁] then (1 : ℝ) else 0) := by
    intro a b hab
    have : a ≡ n₁ [MOD Q₁] ↔ b ≡ n₁ [MOD Q₁] := ⟨fun h => hab.symm.trans h, fun h => hab.trans h⟩
    simp [this]
  have hf2 : ∀ a b, a ≡ b [MOD Q₂] →
      (if ∃ q ∈ B n₁, q ∣ a then (1 : ℝ) else 0) = (if ∃ q ∈ B n₁, q ∣ b then (1 : ℝ) else 0) := by
    intro a b hab
    have hiff : (∃ q ∈ B n₁, q ∣ a) ↔ (∃ q ∈ B n₁, q ∣ b) :=
      exists_congr fun q => and_congr_right fun hqB =>
        Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id (hB_sub n₁ hqB))
    simp [hiff]
  rw [ProbCRT.sum_range_mul_of_coprime hQ₁_pos hQ₂_pos hQ₁₂_cop _ _ hf1 hf2]
  have h1_eq : ∑ a ∈ Finset.range Q₁, (if a ≡ n₁ [MOD Q₁] then (1 : ℝ) else 0) = 1 := by
    have hn1_mem : n₁ ∈ Finset.range Q₁ := (Finset.mem_filter.mp hn₁).1
    have hn1_lt : n₁ < Q₁ := Finset.mem_range.mp hn1_mem
    rw [Finset.sum_eq_single n₁]
    · simp [Nat.ModEq.refl]
    · intro a ha hne
      have ha_lt : a < Q₁ := Finset.mem_range.mp ha
      have hnot : ¬ a ≡ n₁ [MOD Q₁] := fun h => by
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hn1_lt] at h; exact hne h
      simp [hnot]
    · intro hnot; exact absurd hn1_mem hnot
  rw [h1_eq, one_mul, Finset.sum_boole]

/-- **Erdős Problem 697 (`parts.ii`)**: for every `α > 1 / log 2`, `δ(m, α) → 1` as `m → ∞`. -/
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / Real.log (2 : ℝ) < α) :
    Tendsto (δ · α) atTop (𝓝 1) := by
  classical
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := Mertens.log2_lt_one
  set β : ℝ := (α + 1 / Real.log 2) / 2
  have hβ_gt : 1 / Real.log 2 < β := by simp only [β]; linarith
  have hβ_lt : β < α := by simp only [β]; linarith
  have hβ_gt1 : 1 < β := by
    have : (1 : ℝ) < 1 / Real.log 2 := (one_lt_div hlog2_pos).mpr hlog2_lt1
    linarith
  set η : ℝ := β * Real.log 2 - 1
  have hη_pos : 0 < η := by
    simp only [η]
    have := (div_lt_iff₀ hlog2_pos).mp hβ_gt
    linarith
  set δ₀ : ℝ := η / (4 * Real.log 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  -- Prove `Tendsto (δ · α) atTop (𝓝 1)` via `Metric.tendsto_atTop`:
  -- since `δ m α ≤ 1`, it suffices to show that for every `ε > 0`, eventually `1 - ε < δ m α`.
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  -- Gather all standard real-analysis asymptotics as `m : ℕ → ∞` into one `eventually_atTop` block.
  have htend_logm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_loglog_div_log : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
      simp [Real.rpow_one]
    exact h'.comp htend_logm
  have hev1 : ∀ᶠ m : ℕ in atTop, 3 ≤ m := eventually_ge_atTop 3
  have hev2 : ∀ᶠ m : ℕ in atTop, (6 * Real.log (m : ℝ) + 2) ≤ (m : ℝ) ^ β := by
    filter_upwards [(tendsto_linear_log_div_rpow 6 2 (by linarith : 0 < β)).eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop 1] with m hm hm1
    exact ((div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hm1) β)).mp hm).le
  have hev3 : ∀ᶠ m : ℕ in atTop, ((β + δ₀) * Real.log (m : ℝ) + 2) * (m : ℝ) ^ β < (m : ℝ) ^ α / 2 := by
    filter_upwards [(tendsto_linear_log_div_rpow (β + δ₀) 2 (by linarith : 0 < α - β)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (α - β) := Real.rpow_pos_of_pos hm_pos _
    have hsplit : (m : ℝ) ^ α = (m : ℝ) ^ β * (m : ℝ) ^ (α - β) := by rw [← Real.rpow_add hm_pos]; ring_nf
    have hlt2 : (β + δ₀) * Real.log (m : ℝ) + 2 < (m : ℝ) ^ (α - β) / 2 := by
      have := (div_lt_iff₀ hpow_pos).mp hm; linarith
    rw [hsplit]; nlinarith [Real.rpow_pos_of_pos hm_pos β]
  have hev4 : ∀ᶠ m : ℕ in atTop, Real.log (Real.log (m : ℝ)) + 46 ≤ (δ₀ / 2) * Real.log (m : ℝ) := by
    have h1 : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) + 46 / Real.log (m : ℝ))
        atTop (𝓝 0) := by
      simpa using htend_loglog_div_log.add (tendsto_const_nhds.div_atTop htend_logm)
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < δ₀ / 2 by linarith)), eventually_ge_atTop 3] with m hm hm3
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have : (Real.log (Real.log (m : ℝ)) + 46) / Real.log (m : ℝ) < δ₀ / 2 := by convert hm using 1; ring
    exact ((div_lt_iff₀ hlogm_pos).mp this).le
  have hev5 : ∀ᶠ m : ℕ in atTop, (β * Real.log (m : ℝ) + 45) / ((δ₀ / 2) * Real.log (m : ℝ)) ^ 2 < ε / 3 := by
    have h1 : Tendsto (fun m : ℕ => (β / (δ₀ / 2) ^ 2) / Real.log (m : ℝ) + (45 / (δ₀ / 2) ^ 2) / (Real.log (m : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      have ht1 := tendsto_const_nhds.div_atTop (a := β / (δ₀ / 2) ^ 2) htend_logm
      have ht2 := tendsto_const_nhds.div_atTop (a := 45 / (δ₀ / 2) ^ 2)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_logm)
      simpa using ht1.add ht2
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith)), eventually_ge_atTop 3] with m hm hm3
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    convert hm using 1
    field_simp [hlogm_pos.ne', (show δ₀ / 2 ≠ 0 by linarith)]
  have hev6 : ∀ᶠ m : ℕ in atTop, Real.exp 90 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ (η / 2) < ε / 3 := by
    have h1 := (Mertens.tendsto_logsq_div_rpow (show 0 < η / 2 by linarith)).const_mul (Real.exp 90)
    simp only [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith))] with m hm
    convert hm using 1; ring
  have hev7 : ∀ᶠ m : ℕ in atTop, 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) ≤ 1 := by
    filter_upwards [(tendsto_linear_log_div_rpow (100 * (α - β)) 500 (by linarith : 0 < η / 4)).eventually
      (gt_mem_nhds zero_lt_one)] with m hm
    exact (show 100 * ((α - β) * Real.log (m : ℝ) + 5) / (m : ℝ) ^ (η / 4) < 1 by convert hm using 1; ring).le
  have hev8 : ∀ᶠ m : ℕ in atTop, Real.exp (-((α - β) * Real.log (m : ℝ) - 46)) < ε / 3 := by
    have h1 : Tendsto (fun m : ℕ => -((α - β) * Real.log (m : ℝ) - 46)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((htend_logm.const_mul_atTop (by linarith : 0 < α - β)).atTop_add tendsto_const_nhds)
    exact (Real.tendsto_exp_atBot.comp h1).eventually (gt_mem_nhds (show 0 < ε / 3 by linarith))
  have hev9 : ∀ᶠ m : ℕ in atTop, 4 ≤ (m : ℝ) ^ β ∧ 1 ≤ (δ₀ / 2) * Real.log (m : ℝ) :=
    (((tendsto_rpow_atTop (by linarith : 0 < β)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))).and
      ((htend_logm.const_mul_atTop (by linarith : 0 < δ₀ / 2)).eventually (eventually_ge_atTop (1 : ℝ)))
  have hall := hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and (hev7.and (hev8.and hev9)))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨M, hM⟩ := hall
  refine ⟨M, fun m hm => ?_⟩
  rcases hM m hm with ⟨hm3, h6log, hK1mβ, hll46, hcheb, hmark, hbadp2, hp2surv, h4mβ, _⟩
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set x₁ : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ β))
  set x₂ : ℕ := Nat.floor (Real.exp ((m : ℝ) ^ α / 2))
  have hx1_le_exp : (x₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ β) := Nat.floor_le (Real.exp_pos _).le
  have hx2_le_exp : (x₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ α / 2) := Nat.floor_le (Real.exp_pos _).le
  have hx1_ge_m6 : m ^ 6 ≤ x₁ := by
    have hm6_le : ((m ^ 6 : ℕ) : ℝ) + 1 ≤ Real.exp ((m : ℝ) ^ β) := by
      have hm6_eq : ((m ^ 6 : ℕ) : ℝ) = Real.exp (6 * Real.log (m : ℝ)) := by
        rw [Nat.cast_pow, show (6 : ℝ) * Real.log (m : ℝ) = ((6 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
      have h1 : Real.exp (6 * Real.log (m : ℝ)) + 1 ≤ Real.exp (6 * Real.log (m : ℝ) + 2) := by
        have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hpos : (1 : ℝ) ≤ Real.exp (6 * Real.log (m : ℝ)) := Real.one_le_exp (by positivity)
        rw [Real.exp_add]; nlinarith
      rw [hm6_eq]; exact h1.trans (Real.exp_le_exp.mpr h6log)
    have hlt : ((m ^ 6 : ℕ) : ℝ) < (x₁ : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ β))]
    have : m ^ 6 < x₁ + 1 := by exact_mod_cast hlt
    omega
  have hx1_ge_m2 : m ^ 2 ≤ x₁ := (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 6)).trans hx1_ge_m6
  have hmβ_le_ma2 : (m : ℝ) ^ β ≤ (m : ℝ) ^ α / 2 := by
    have h1 : (2 : ℝ) ≤ (β + δ₀) * Real.log (m : ℝ) + 2 := by
      linarith [mul_nonneg (show (0 : ℝ) ≤ β + δ₀ by linarith) hlogm_pos.le]
    nlinarith [Real.rpow_pos_of_pos hm_pos β]
  have hx1_le_x2 : x₁ ≤ x₂ := Nat.floor_mono (Real.exp_le_exp.mpr hmβ_le_ma2)
  have ⟨hlogx1_lo, hlogx1_hi⟩ := Mertens.log_floor_exp_bounds (by linarith : (1 : ℝ) ≤ (m : ℝ) ^ β)
  have ⟨hlogx2_lo, hlogx2_hi⟩ := Mertens.log_floor_exp_bounds (by linarith : (1 : ℝ) ≤ (m : ℝ) ^ α / 2)
  set P₁ : Finset ℕ := (Finset.Ioc (m ^ 2) x₁).filter Nat.Prime
  set P₂ : Finset ℕ := (Finset.Ioc x₁ x₂).filter Nat.Prime
  have hP₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP₂ : ∀ q ∈ P₂, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hP₁₂_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
  set Q₁ : ℕ := ProbCRT.primeProd P₁
  set Q₂ : ℕ := ProbCRT.primeProd P₂
  have hQ₁_pos : 0 < Q₁ := ProbCRT.primeProd_pos hP₁
  have hQ₂_pos : 0 < Q₂ := ProbCRT.primeProd_pos hP₂
  have hQ₁₂_cop : Q₁.Coprime Q₂ := by
    unfold Q₁ Q₂ ProbCRT.primeProd
    exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hP₁ p hp) (hP₂ q hq)).mpr (Finset.disjoint_left.mp hP₁₂_disj hp ∘ fun heq => heq ▸ hq)
  have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := by
    have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      have h3e : Real.exp 1 ≤ (m : ℝ) := by
        have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) h3e
    exact Real.log_nonneg hlogm_ge1
  have hμ₁_bounds : β * Real.log (m : ℝ) - Real.log (Real.log (m : ℝ)) - 42 ≤
      (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) ≤ β * Real.log (m : ℝ) + 42 := by
    have hmert := abs_le.mp (Mertens.abs_sum_primes_Ioc_inv_sub_le (show 3 ≤ m ^ 2 by nlinarith) hx1_ge_m2)
    have hllx1_lo : β * Real.log (m : ℝ) - 1 ≤ Real.log (Real.log (x₁ : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) (show (m : ℝ) ^ β / 2 ≤ Real.log (x₁ : ℝ) by linarith)
      rw [Real.log_div (Real.rpow_pos_of_pos hm_pos β).ne' (by norm_num), Real.log_rpow hm_pos] at h1
      linarith
    have hllx1_hi : Real.log (Real.log (x₁ : ℝ)) ≤ β * Real.log (m : ℝ) :=
      (Real.log_le_log (by linarith) hlogx1_hi).trans_eq (Real.log_rpow hm_pos β)
    have hllm2_lo : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.log_pow]; refine Real.log_le_log hlogm_pos ?_; norm_num; linarith
    have hllm2_hi : Real.log (Real.log ((m ^ 2 : ℕ) : ℝ)) ≤ Real.log (Real.log (m : ℝ)) + 1 := by
      rw [Nat.cast_pow, Real.log_pow,
        show ((2 : ℕ) : ℝ) * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) by norm_num,
        Real.log_mul (by norm_num) hlogm_pos.ne']
      linarith
    constructor <;> linarith
  set K₀ : ℕ := Nat.ceil ((β - δ₀) * Real.log (m : ℝ))
  set K₁ : ℕ := Nat.floor ((β + δ₀) * Real.log (m : ℝ))
  let u : ℕ → (ZMod m)ˣ := fun p => if h : p.Coprime m then ZMod.unitOfCoprime p h else 1
  let A : ℕ → Finset (ZMod m)ˣ := fun n => (P₁.filter (· ∣ n)).powerset.image (fun I => ∏ p ∈ I, u p)
  let Good₁ : ℕ → Prop := fun n =>
    K₀ ≤ ProbCRT.omegaIn P₁ n ∧ ProbCRT.omegaIn P₁ n ≤ K₁ ∧
    ((Finset.univ \ A n).card : ℝ) ≤ (m : ℝ) ^ (-(η / 4)) * (Nat.totient m : ℝ)
  let B : ℕ → Finset ℕ := fun n₁ => P₂.filter (fun q => (u q)⁻¹ ∈ A n₁)
  -- Step A: Bad `P₁` count `≤ (2ε/3) * Q₁`.
  have hbad1_card : (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) ≤ (2 * ε / 3) * (Q₁ : ℝ) :=
    card_bad_P1_le hm3 hx1_ge_m2 hβ_gt1 rfl rfl hη_pos hδ₀_pos hll46 hcheb hmark hμ₁_bounds hll_nn
  -- Step B: For every `Good₁ n₁`, at least `(1 - ε/3) * Q₂` integers in `range Q₂` hit `B n₁`.
  have hgood2_card : ∀ n₁ : ℕ, Good₁ n₁ →
      (1 - ε / 3) * (Q₂ : ℝ) ≤ (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) :=
    fun n₁ hn₁ => card_good_P2_ge hm3 hx1_ge_m6 hx1_le_x2 hβ_lt h4mβ hlogx1_lo hlogx1_hi
      hlogx2_lo hlogx2_hi hmβ_le_ma2 hbadp2 hp2surv (A n₁) hn₁.2.2
  -- Step C: `S_good` is `Q₁ * Q₂`-periodic and embeds into `divSet m α`.
  let S_good : Set ℕ := {n : ℕ | Good₁ n ∧ ∃ q ∈ B n, q ∣ n}
  have hP1_mod : ∀ {a b : ℕ}, a ≡ b [MOD Q₁] → P₁.filter (· ∣ a) = P₁.filter (· ∣ b) := fun hab => by
    ext p; simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun hp => Nat.ModEq.dvd_iff hab (Finset.dvd_prod_of_mem id hp)
  have hS_per : ∀ n, n + Q₁ * Q₂ ∈ S_good ↔ n ∈ S_good := fun n => by
    have hP1_eq := hP1_mod (show n + Q₁ * Q₂ ≡ n [MOD Q₁] by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
    have hmod2 : n + Q₁ * Q₂ ≡ n [MOD Q₂] := by rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    have hA_eq : A (n + Q₁ * Q₂) = A n := by simp only [A, hP1_eq]
    have hGood_iff : Good₁ (n + Q₁ * Q₂) ↔ Good₁ n := by simp only [Good₁, ProbCRT.omegaIn, hP1_eq, hA_eq]
    have hB_eq : B (n + Q₁ * Q₂) = B n := by simp only [B, hA_eq]
    have hP2_iff : (∃ q ∈ B (n + Q₁ * Q₂), q ∣ n + Q₁ * Q₂) ↔ (∃ q ∈ B n, q ∣ n) := by
      rw [hB_eq]; exact exists_congr fun q => and_congr_right fun hqB =>
        Nat.ModEq.dvd_iff hmod2 (Finset.dvd_prod_of_mem id (Finset.mem_filter.mp hqB).1)
    simp only [S_good, Set.mem_ofPred_eq, hGood_iff, hP2_iff]
  have hexp_lt : (m : ℝ) ^ α / 2 + (K₁ : ℝ) * (m : ℝ) ^ β < (m : ℝ) ^ α := by
    have hK1_le : (K₁ : ℝ) ≤ (β + δ₀) * Real.log (m : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hlogm_pos.le)
    have : (K₁ : ℝ) * (m : ℝ) ^ β ≤ ((β + δ₀) * Real.log (m : ℝ) + 2) * (m : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hm_pos β).le
    linarith
  have hS_sub : S_good ⊆ {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n} :=
    fun _ ⟨hn₁, hq⟩ => good_subset_divSet hm3 hx1_ge_m2 hx1_le_exp hx2_le_exp hexp_lt hn₁.2.1 hq
  -- Step D: Factor `S_good` count over `range Q₁ × range Q₂` via CRT.
  have hS_density : 1 - ε < (((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card : ℝ) / ((Q₁ * Q₂ : ℕ) : ℝ) := by
    have hcount_eq : (((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card : ℝ) =
        ∑ n₁ ∈ (Finset.range Q₁).filter Good₁,
          (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) := by
      have hcard_eq : ((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card =
          ((Finset.range (Q₁ * Q₂)).filter (fun n => Good₁ n ∧ ∃ q ∈ B n, q ∣ n)).card :=
        congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      rw [hcard_eq]
      convert card_crt_good_eq hQ₁_pos hQ₂_pos hQ₁₂_cop Good₁ B (fun _ => Finset.filter_subset _ _)
        (fun n => by
          have hP1_eq := hP1_mod (Nat.mod_modEq n Q₁).symm
          simp only [Good₁, ProbCRT.omegaIn, A, hP1_eq]; rfl)
        (fun n => by
          have hP1_eq := hP1_mod (Nat.mod_modEq n Q₁).symm
          simp only [B, A, hP1_eq]; rfl)
    have hgood1_ge : (1 - 2 * ε / 3) * (Q₁ : ℝ) ≤ (((Finset.range Q₁).filter Good₁).card : ℝ) := by
      have htot : ((Finset.range Q₁).filter Good₁).card + ((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card = Q₁ := by
        simpa [Finset.sum_const, Finset.card_range] using
          Finset.sum_filter_add_sum_filter_not (Finset.range Q₁) Good₁ (fun _ => (1 : ℕ))
      have htotR : (((Finset.range Q₁).filter Good₁).card : ℝ) +
          (((Finset.range Q₁).filter (fun n => ¬ Good₁ n)).card : ℝ) = (Q₁ : ℝ) := by exact_mod_cast htot
      linarith only [htotR, hbad1_card]
    have hlow : (1 - ε) * ((Q₁ * Q₂ : ℕ) : ℝ) < (((Finset.range (Q₁ * Q₂)).filter (· ∈ S_good)).card : ℝ) := by
      rw [hcount_eq]
      have hsum_ge : (((Finset.range Q₁).filter Good₁).card : ℝ) * ((1 - ε / 3) * (Q₂ : ℝ)) ≤
          ∑ n₁ ∈ (Finset.range Q₁).filter Good₁,
            (((Finset.range Q₂).filter (fun n₂ => ∃ q ∈ B n₁, q ∣ n₂)).card : ℝ) := by
        calc _ = ∑ _n₁ ∈ (Finset.range Q₁).filter Good₁, ((1 - ε / 3) * (Q₂ : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun n₁ hn₁ => hgood2_card n₁ (Finset.mem_filter.mp hn₁).2
      have hprod_gt : (1 - ε) * ((Q₁ * Q₂ : ℕ) : ℝ) <
          ((1 - 2 * ε / 3) * (Q₁ : ℝ)) * ((1 - ε / 3) * (Q₂ : ℝ)) := by
        rw [Nat.cast_mul]
        have hQ12 : (0 : ℝ) < (Q₁ : ℝ) * (Q₂ : ℝ) := by exact_mod_cast Nat.mul_pos hQ₁_pos hQ₂_pos
        have hcoef_lt : 1 - ε < (1 - 2 * ε / 3) * (1 - ε / 3) := by
          have : (0 : ℝ) < 2 * ε ^ 2 / 9 := by positivity
          linarith only [this, show (1 - 2 * ε / 3) * (1 - ε / 3) = 1 - ε + 2 * ε ^ 2 / 9 by ring]
        calc (1 - ε) * ((Q₁ : ℝ) * (Q₂ : ℝ))
            < ((1 - 2 * ε / 3) * (1 - ε / 3)) * ((Q₁ : ℝ) * (Q₂ : ℝ)) :=
              mul_lt_mul_of_pos_right hcoef_lt hQ12
          _ = ((1 - 2 * ε / 3) * (Q₁ : ℝ)) * ((1 - ε / 3) * (Q₂ : ℝ)) := by ring
      have hstep : ((1 - 2 * ε / 3) * (Q₁ : ℝ)) * ((1 - ε / 3) * (Q₂ : ℝ)) ≤
          (((Finset.range Q₁).filter Good₁).card : ℝ) * ((1 - ε / 3) * (Q₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hgood1_ge
          (mul_nonneg (by linarith only [hε1]) (Nat.cast_nonneg Q₂))
      linarith only [hprod_gt, hstep, hsum_ge]
    exact (lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hQ₁_pos hQ₂_pos)).mpr hlow
  -- Step E: Conclude `dist (δ m α) 1 < ε₀`.
  have hδ_ge : 1 - ε < δ m α := hS_density.trans_le
    (periodic_density_le_delta (Nat.mul_pos hQ₁_pos hQ₂_pos) S_good hS_per hS_sub)
  have hδ_le : δ m α ≤ 1 := delta_le_one m α
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos697.PartsII
