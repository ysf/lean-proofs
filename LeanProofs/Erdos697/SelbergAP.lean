/-
SPDX-License-Identifier: CC-BY-NC-4.0
Copyright (c) 2026 ysf

Licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0). See LICENSE.
-/
module

public import Mathlib

/-!
# Elementary Selberg Upper-Bound Sieve in Arithmetic Progressions

Instantiates Mathlib's `BoundingSieve` (`Mathlib.NumberTheory.SelbergSieve`) for the
arithmetic progression `{b ∈ Icc 1 X | b ≡ r [MOD m]}` (`Nat.Coprime r m`) sifted by all
primes `p ≤ z` not dividing `m`.

Main results:
1. `selberg_upper_bound`: For any `s : BoundingSieve` with `|s.rem d| ≤ 1` for all `d ∣ s.prodPrimes`
   and level `z ≥ 1`,
   `s.siftedSum ≤ s.totalMass / G(s, z) + (z : ℝ) ^ 2`,
   where `G(s, z) = ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l`.
2. `card_ap_coprime_le`: For `m ≥ 1`, `r` coprime to `m`, `X ≥ 1`, `z ≥ 1`,
   `#({b ∈ Icc 1 X | b ≡ r [MOD m] ∧ b.Coprime P(m, z)}) ≤ (X : ℝ) / (m * G(m, z)) + z^2`.
3. `selberg_denom_ge`: Lower bound `G(m, z) ≥ ∑ n ∈ (Icc 1 z).filter (·.Coprime m), (1 / (n : ℝ))`,
   which yields the Brun–Titchmarsh denominator `(φ(m) / m) * log z`.
-/

@[expose] public section

open Finset Real Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos697.SelbergAP

/-- Selberg denominator `G(s, z) = ∑_{l ∣ P, l ≤ z} selbergTerms l`. -/
noncomputable def selbergDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l

lemma selbergDenom_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < selbergDenom s z := by
  unfold selbergDenom
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  refine Finset.sum_pos' (fun l hl => ?_) ⟨1, h1mem, ?_⟩
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
  · exact s.selbergTerms_pos (one_dvd _)

private lemma div_dvd_div_local {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) : b / a ∣ c / a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases hbc with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [Nat.mul_comm b k, Nat.mul_div_assoc k hab, Nat.mul_comm]

/-- Optimal Selberg weights `w(d)` supported on `d ∣ P, d ≤ z`. -/
noncomputable def selbergWeight (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if _hd : d ∣ s.prodPrimes ∧ d ≤ z then
    ((μ d : ℝ) / (selbergDenom s z * s.nu d)) *
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l
  else 0

lemma selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    selbergWeight s z 1 = 1 := by
  have hcond : 1 ∣ s.prodPrimes ∧ 1 ≤ z := ⟨one_dvd _, hz⟩
  simp only [selbergWeight, hcond, ↓reduceDIte, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    s.nu_mult.map_one, mul_one, one_dvd, true_and]
  have hGpos := (selbergDenom_pos s hz).ne'
  unfold selbergDenom at hGpos ⊢
  field_simp [hGpos]

/-- Diagonalized inner sum identity: for `l ∣ P`,
    `∑ d ∈ P.divisors, (if l ∣ d then ν(d) * w(d) else 0) = if l ≤ z then μ(l) * g(l) / G else 0`. -/
lemma sum_nu_mul_selbergWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z else 0 := by
  have hGne : selbergDenom s z ≠ 0 := (selbergDenom_pos s hz).ne'
  -- Rewrite LHS as a double sum over `(d, k)` with `l ∣ d`, `d ∣ k`, `k ∣ P`, `k ≤ z`.
  have hlhs : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      (selbergDenom s z)⁻¹ *
        ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
          s.selbergTerms k * (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) := by
    have hterm : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d then s.nu d * selbergWeight s z d else 0) =
          (selbergDenom s z)⁻¹ *
            ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
              if l ∣ d ∧ d ∣ k then s.selbergTerms k * (μ d : ℝ) else 0 := by
      intro d hd
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hnu_ne : s.nu d ≠ 0 := s.nu_ne_zero hdP
      by_cases hld : l ∣ d
      · by_cases hdz : d ≤ z
        · simp only [hld, ↓reduceIte, selbergWeight, hdP, hdz, and_self, ↓reduceDIte, true_and]
          rw [show s.nu d * ((μ d : ℝ) / (selbergDenom s z * s.nu d) *
                ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ z), s.selbergTerms k) =
              (selbergDenom s z)⁻¹ *
                ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ z), s.selbergTerms k * (μ d : ℝ) by
            rw [← Finset.sum_mul]; field_simp [hnu_ne, hGne]]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hkP, hdk, hkz⟩ => ⟨⟨hkP, hld.trans hdk, hkz⟩, hdk⟩,
                 fun ⟨⟨hkP, _, hkz⟩, hdk⟩ => ⟨hkP, hdk, hkz⟩⟩
        · simp only [hld, ↓reduceIte, selbergWeight, hdP, hdz, and_false, ↓reduceDIte, mul_zero]
          symm
          rw [_root_.mul_eq_zero]
          right
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkz : k ≤ z := (Finset.mem_filter.mp hk).2.2
          have hk0 : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1))
          split_ifs with hdk
          · exfalso; exact hdz ((Nat.le_of_dvd hk0 hdk.2).trans hkz)
          · rfl
      · simp [hld]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hlhs]
  -- Evaluate the inner Möbius sum `∑_{l ∣ d ∣ k} μ(d) = if k = l then μ(l) else 0`!
  have hinner : ∀ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
      (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) =
        if k = l then (μ l : ℝ) else 0 := by
    intro k hk
    have hkP : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
    have hlk : l ∣ k := (Finset.mem_filter.mp hk).2.1
    have hksq : Squarefree k := s.squarefree_of_dvd_prodPrimes hkP
    have hcop : l.Coprime (k / l) :=
      Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hlk).symm ▸ hksq)
    have hbij : (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) =
        (μ l : ℝ) * ∑ t ∈ (k / l).divisors, (μ t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
      · intro d hd
        have hld : l ∣ d := (Finset.mem_filter.mp hd).2.1
        have hdk : d ∣ k := (Finset.mem_filter.mp hd).2.2
        have hkl_ne : k / l ≠ 0 := by
          intro h0
          have hk0 : k = 0 := by rw [← Nat.mul_div_cancel' hlk, h0, mul_zero]
          exact s.prodPrimes_ne_zero (zero_dvd_iff.mp (hk0 ▸ hkP))
        exact Nat.mem_divisors.mpr ⟨div_dvd_div_local hld hdk, hkl_ne⟩
      · intro a ha b hb hab
        have hla : l ∣ a := (Finset.mem_filter.mp ha).2.1
        have hlb : l ∣ b := (Finset.mem_filter.mp hb).2.1
        rw [← Nat.mul_div_cancel' hla, ← Nat.mul_div_cancel' hlb, hab]
      · intro t ht
        have ht_dvd : t ∣ k / l := Nat.dvd_of_mem_divisors ht
        have hlt_dvd : l * t ∣ k := by
          have := Nat.mul_dvd_mul_left l ht_dvd
          rwa [Nat.mul_div_cancel' hlk] at this
        have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl)
        refine ⟨l * t, ?_, Nat.mul_div_cancel_left t hl_pos⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hlt_dvd.trans hkP, s.prodPrimes_ne_zero⟩, dvd_mul_right l t, hlt_dvd⟩
      · intro d hd
        have hld : l ∣ d := (Finset.mem_filter.mp hd).2.1
        have hdk : d ∣ k := (Finset.mem_filter.mp hd).2.2
        have hdl_dvd : d / l ∣ k / l := div_dvd_div_local hld hdk
        have hcop_dt : l.Coprime (d / l) := hcop.coprime_dvd_right hdl_dvd
        have hmul : μ (l * (d / l)) = μ l * μ (d / l) :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dt
        rw [Nat.mul_div_cancel' hld] at hmul
        exact_mod_cast hmul
    rw [hbij]
    have hmob : ∑ t ∈ (k / l).divisors, (μ t : ℝ) = if k / l = 1 then 1 else 0 := by
      have h1 : ∑ t ∈ (k / l).divisors, μ t = if k / l = 1 then 1 else 0 := by
        have hcz := ArithmeticFunction.coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℤ)) (x := k / l)
        simpa [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] using hcz.symm
      exact_mod_cast h1
    rw [hmob]
    have hiff : k / l = 1 ↔ k = l := by
      constructor
      · intro h1; rw [← Nat.mul_div_cancel' hlk, h1, mul_one]
      · intro heq; subst heq
        exact Nat.div_self (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl))
    simp [hiff]
  have hsum_collapse :
      ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
        s.selbergTerms k * (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) =
      if l ≤ z then s.selbergTerms l * (μ l : ℝ) else 0 := by
    have hcongr :
        (∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
          s.selbergTerms k * (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ))) =
        ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z),
          s.selbergTerms k * (if k = l then (μ l : ℝ) else 0) :=
      Finset.sum_congr rfl fun k hk => by rw [hinner k hk]
    rw [hcongr]
    split_ifs with hlz
    · have hlmem : l ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ z) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hl, s.prodPrimes_ne_zero⟩, dvd_rfl, hlz⟩
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact absurd hlmem hnot
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hkz : k ≤ z := (Finset.mem_filter.mp hk).2.2
      have hne : k ≠ l := fun heq => hlz (heq ▸ hkz)
      simp [hne]
  rw [hsum_collapse]
  split_ifs with hlz
  · ring
  · ring

/-- **Key boundedness lemma**: `|selbergWeight s z d| ≤ 1` for every `d : ℕ`. -/
theorem abs_selbergWeight_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergWeight s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes ∧ d ≤ z
  · rcases hd with ⟨hdP, hdz⟩
    have hGpos := selbergDenom_pos s hz
    have hnu_pos := s.nu_pos_of_dvd_prodPrimes hdP
    have hd_sq := s.squarefree_of_dvd_prodPrimes hdP
    simp only [selbergWeight, hdP, hdz, and_self, ↓reduceDIte]
    have hsum_nn : 0 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l :=
      Finset.sum_nonneg fun l hl =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
    have hmu_le : |(μ d : ℝ)| ≤ 1 := by
      have : |μ d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      exact_mod_cast this
    -- Rewrite `selbergTerms (d * k) / nu d = (selbergTerms d / nu d) * selbergTerms k`
    -- and note `selbergTerms d / nu d = ∑ r ∣ d, selbergTerms r` via `sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv`!
    have hfactor : (s.nu d)⁻¹ *
        ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l ≤
        selbergDenom s z := by
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP)
      have hfactor_l : ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l =
          s.selbergTerms d *
            ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun k => k ≤ z / d), s.selbergTerms k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
        · intro l hl
          have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
          have hdl : d ∣ l := (Finset.mem_filter.mp hl).2.1
          have hlz : l ≤ z := (Finset.mem_filter.mp hl).2.2
          have hPd_ne : s.prodPrimes / d ≠ 0 := by
            intro h0; exact s.prodPrimes_ne_zero (by rw [← Nat.mul_div_cancel' hdP, h0, mul_zero])
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨div_dvd_div_local hdl hlP, hPd_ne⟩, Nat.div_le_div_right hlz⟩
        · intro a ha b hb hab
          have hda : d ∣ a := (Finset.mem_filter.mp ha).2.1
          have hdb : d ∣ b := (Finset.mem_filter.mp hb).2.1
          rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
        · intro k hk
          have hkPd : k ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
          have hkzd : k ≤ z / d := (Finset.mem_filter.mp hk).2
          have hdkP : d * k ∣ s.prodPrimes := by
            have := Nat.mul_dvd_mul_left d hkPd
            rwa [Nat.mul_div_cancel' hdP] at this
          have hdkz : d * k ≤ z := (Nat.le_div_iff_mul_le hd_pos).mp hkzd |> fun h => by linarith
          refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hdkP, s.prodPrimes_ne_zero⟩, dvd_mul_right d k, hdkz⟩
        · intro l hl
          have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
          have hdl : d ∣ l := (Finset.mem_filter.mp hl).2.1
          have hlsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
          have hcop : d.Coprime (l / d) :=
            Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdl).symm ▸ hlsq)
          have hm := s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
          rwa [Nat.mul_div_cancel' hdl] at hm
      rw [hfactor_l, ← mul_assoc, mul_comm (s.nu d)⁻¹,
        ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
      -- Expand `(∑ r ∣ d, g r) * (∑ k ∣ (P/d), k ≤ z/d, g k) = ∑_{(r,k)} g(r * k) ≤ G(s, z)`!
      have hr_eq : (∑ r ∈ s.prodPrimes.divisors, if r ∣ d then s.selbergTerms r else 0) =
          ∑ r ∈ d.divisors, s.selbergTerms r := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨_, hrd⟩ => ⟨hrd, hd_pos.ne'⟩, fun ⟨hrd, _⟩ => ⟨⟨hrd.trans hdP, s.prodPrimes_ne_zero⟩, hrd⟩⟩
      rw [hr_eq, Finset.sum_mul_sum, ← Finset.sum_product']
      let prodSet := d.divisors ×ˢ (s.prodPrimes / d).divisors.filter (fun k => k ≤ z / d)
      have hcop_P : d.Coprime (s.prodPrimes / d) :=
        Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) prodSet := by
        intro ⟨r₁, k₁⟩ h₁ ⟨r₂, k₂⟩ h₂ heq
        dsimp only at heq
        simp only [prodSet, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
        have hr1 : r₁ ∣ d := h₁.1.1
        have hk1 : k₁ ∣ s.prodPrimes / d := h₁.2.1.1
        have hr2 : r₂ ∣ d := h₂.1.1
        have hk2 : k₂ ∣ s.prodPrimes / d := h₂.2.1.1
        have hcop12 : r₁.Coprime k₂ := (hcop_P.coprime_dvd_left hr1).coprime_dvd_right hk2
        have hcop21 : r₂.Coprime k₁ := (hcop_P.coprime_dvd_left hr2).coprime_dvd_right hk1
        have hr1_dvd : r₁ ∣ r₂ := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right r₁ k₁)
        have hr2_dvd : r₂ ∣ r₁ := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right r₂ k₂)
        have hr_eq' : r₁ = r₂ := Nat.dvd_antisymm hr1_dvd hr2_dvd
        have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' hr1)
        have hk_eq' : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hr1_pos (hr_eq' ▸ heq)
        exact Prod.ext hr_eq' hk_eq'
      have hmaps : ∀ x ∈ prodSet, x.1 * x.2 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
        intro ⟨r, k⟩ hx
        simp only [prodSet, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
        have hr_le : r ≤ d := Nat.le_of_dvd hd_pos hx.1.1
        have hdk_le : d * k ≤ z := (Nat.le_div_iff_mul_le hd_pos).mp hx.2.2 |> fun h => by linarith
        have hrk_dvd : r * k ∣ s.prodPrimes := by
          have := Nat.mul_dvd_mul hx.1.1 hx.2.1.1
          rwa [Nat.mul_div_cancel' hdP] at this
        exact ⟨⟨hrk_dvd, s.prodPrimes_ne_zero⟩, (Nat.mul_le_mul_right k hr_le).trans hdk_le⟩
      have hval : ∀ x ∈ prodSet, s.selbergTerms x.1 * s.selbergTerms x.2 = s.selbergTerms (x.1 * x.2) := by
        intro ⟨r, k⟩ hx
        simp only [prodSet, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx
        have hcop_rk : r.Coprime k := (hcop_P.coprime_dvd_left hx.1.1).coprime_dvd_right hx.2.1.1
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_rk).symm
      calc ∑ x ∈ prodSet, s.selbergTerms x.1 * s.selbergTerms x.2
          = ∑ x ∈ prodSet, s.selbergTerms (x.1 * x.2) := Finset.sum_congr rfl hval
        _ = ∑ l ∈ prodSet.image (fun x : ℕ × ℕ => x.1 * x.2), s.selbergTerms l :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun l hl _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
    have habs_eq : |(μ d : ℝ) / (selbergDenom s z * s.nu d) *
        ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l| =
        |(μ d : ℝ)| * ((selbergDenom s z)⁻¹ *
          ((s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l)) := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hGpos hnu_pos), abs_of_nonneg hsum_nn]
      field_simp [hGpos.ne', hnu_pos.ne']
    rw [habs_eq]
    have hratio : (selbergDenom s z)⁻¹ *
        ((s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l) ≤ 1 := by
      rw [inv_mul_le_iff₀ hGpos, mul_one]
      exact hfactor
    have hnn : 0 ≤ (selbergDenom s z)⁻¹ *
        ((s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l) := by
      positivity
    nlinarith
  · simp [selbergWeight, hd]

/-- **General Selberg Upper-Bound Sieve**: if `|s.rem d| ≤ 1` for all `d ∣ s.prodPrimes` and `1 ≤ z`,
    then `s.siftedSum ≤ s.totalMass / selbergDenom s z + (z : ℝ) ^ 2`. -/
theorem selberg_upper_bound (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (_hX : 0 ≤ s.totalMass) (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / selbergDenom s z + (z : ℝ) ^ 2 := by
  let w := selbergWeight s z
  have hup : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared w) :=
    BoundingSieve.upperMoebius_lambdaSquared w (selbergWeight_one s hz)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hup
  have hGpos := selbergDenom_pos s hz
  -- Step 1: Evaluate `mainSum (lambdaSquared w) = 1 / selbergDenom s z` via Mathlib's diagonalization!
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = (selbergDenom s z)⁻¹ := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hcongr : ∀ l ∈ s.prodPrimes.divisors,
        (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2 =
          if l ≤ z then s.selbergTerms l / (selbergDenom s z) ^ 2 else 0 := by
      intro l hl
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      rw [sum_nu_mul_selbergWeight s hz hlP]
      split_ifs with hlz
      · have hlsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
        have hmu_sq : (μ l : ℝ) ^ 2 = 1 := by
          have : (μ l) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hlsq, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact_mod_cast this
        have hg_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
        rw [div_pow, mul_pow, hmu_sq, one_mul]
        field_simp [hg_ne, hGpos.ne']
      · simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, ← Finset.sum_div]
    unfold selbergDenom
    field_simp [hGpos.ne']
  -- Step 2: Bound `errSum (lambdaSquared w) ≤ z^2` using `|w(d)| ≤ 1` and `w(d) = 0` for `d > z`!
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (z : ℝ) ^ 2 := by
    unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
    calc ∑ d ∈ s.prodPrimes.divisors,
            |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors,
            ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
              if d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
          have hr1 : |s.rem d| ≤ 1 := hrem d hdP
          calc |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| * |s.rem d|
              ≤ |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| * 1 :=
                mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
            _ = |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| := mul_one _
            _ ≤ ∑ d₁ ∈ d.divisors, |∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| :=
                Finset.sum_le_sum fun d₁ _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
                refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
                split_ifs <;> simp [abs_mul]
            _ ≤ ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
                  if d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
                have hsub : d.divisors ⊆ s.prodPrimes.divisors := Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hdP
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) |>.trans' ?_
                refine Finset.sum_le_sum fun d₁ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
      _ = ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors, |w d₁| * |w d₂| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have hlcm : d₁.lcm d₂ ∈ s.prodPrimes.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂),
              s.prodPrimes_ne_zero⟩
          rw [Finset.sum_ite_eq' _ (d₁.lcm d₂)]
          simp [hlcm]
      _ = (∑ d ∈ s.prodPrimes.divisors, |w d|) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (z : ℝ) ^ 2 := by
          have hsum_le : ∑ d ∈ s.prodPrimes.divisors, |w d| ≤ (z : ℝ) := by
            have hfilt : ∑ d ∈ s.prodPrimes.divisors, |w d| =
                ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), |w d| := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
              have hgt : ¬ d ≤ z := fun hle => hnot (Finset.mem_filter.mpr ⟨hd, hle⟩)
              simp [w, selbergWeight, hgt]
            rw [hfilt]
            calc ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), |w d|
                ≤ ∑ _d ∈ s.prodPrimes.divisors.filter (· ≤ z), (1 : ℝ) :=
                  Finset.sum_le_sum fun d _ => abs_selbergWeight_le_one s hz d
              _ = ((s.prodPrimes.divisors.filter (· ≤ z)).card : ℝ) := by simp
              _ ≤ ((Finset.Icc 1 z).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (fun d hd => by
                    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
                    exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd.1.1), hd.2⟩)
              _ = (z : ℝ) := by simp
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_le 2
  rw [hmain] at hbase
  rw [div_eq_mul_inv]
  linarith

end Erdos697.SelbergAP
