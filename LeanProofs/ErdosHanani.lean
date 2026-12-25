/-
Copyright (c) 2026 ysf. All rights reserved.
Portions (definitions and theorem statements in namespace `ErdosHanani`) adapted from
`google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/ErdosHananiConjecture.lean`),
Copyright 2026 The Formal Conjectures Authors, licensed under Apache-2.0.
Original proof licensed under CC-BY-NC-4.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

namespace ErdosHanani

def IsPacking (n k r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ s ∈ F, s.card = k) ∧
    ∀ t : Finset (Fin n), t.card = r → (F.filter fun s => t ⊆ s).card ≤ 1

def IsCovering (n k r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ s ∈ F, s.card = k) ∧
    ∀ t : Finset (Fin n), t.card = r → ∃ s ∈ F, t ⊆ s

noncomputable def maxPacking (n k r : ℕ) : ℕ :=
  sSup {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N}

noncomputable def minCovering (n k r : ℕ) : ℕ :=
  sInf {N | ∃ F : Finset (Finset (Fin n)), IsCovering n k r F ∧ F.card = N}

section Helpers

/-! ### Section 1: Elementary Real & Finset Inequalities -/

private lemma card_sdiff_add_card_of_subset {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : t ⊆ s) : (s \ t).card + t.card = s.card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  rwa [Finset.inter_eq_right.mpr h] at h1

private lemma card_sdiff_eq_sub_of_subset {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : t ⊆ s) : (s \ t).card = s.card - t.card := by
  have := card_sdiff_add_card_of_subset h
  omega

private lemma not_disjoint_iff_exists {α : Type*} [DecidableEq α] {s t : Finset α} :
    ¬ Disjoint s t ↔ ∃ x ∈ s, x ∈ t := by
  rw [Finset.disjoint_left]
  push Not
  rfl

private lemma not_subset_iff_exists {α : Type*} {s t : Finset α} :
    ¬ s ⊆ t ↔ ∃ x ∈ s, x ∉ t := by
  rw [Finset.subset_iff]
  push Not
  rfl

private lemma disjoint_union_left_iff {α : Type*} [DecidableEq α] {s t u : Finset α} :
    Disjoint (s ∪ t) u ↔ Disjoint s u ∧ Disjoint t u := by
  simp only [Finset.disjoint_left, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 hx
    · exact h2 hx

private lemma disjoint_union_right_iff {α : Type*} [DecidableEq α] {s t u : Finset α} :
    Disjoint s (t ∪ u) ↔ Disjoint s t ∧ Disjoint s u := by
  simp only [Finset.disjoint_left, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun x hxs hxt => h hxs (Or.inl hxt), fun x hxs hxu => h hxs (Or.inr hxu)⟩
  · rintro ⟨h1, h2⟩ x hxs (hxt | hxu)
    · exact h1 hxs hxt
    · exact h2 hxs hxu

private lemma erase_insert_of_ne_eq {α : Type*} [DecidableEq α]
    {a i : α} (hne : a ≠ i) (t : Finset α) :
    (insert a t).erase i = insert a (t.erase i) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hxi, rfl | hxt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxi, hxt⟩
  · rintro (rfl | ⟨hxi, hxt⟩)
    · exact ⟨hne, Or.inl rfl⟩
    · exact ⟨hxi, Or.inr hxt⟩

private lemma powerset_insert_eq {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
  ext T
  simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hT
    by_cases haT : a ∈ T
    · refine Or.inr ⟨T.erase a, ?_, Finset.insert_erase haT⟩
      intro x hx
      rcases Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hx)) with rfl | hxs
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hxs
    · refine Or.inl fun x hx => ?_
      rcases Finset.mem_insert.mp (hT hx) with rfl | hxs
      · exact (haT hx).elim
      · exact hxs
  · rintro (hT | ⟨T', hT', rfl⟩)
    · exact hT.trans (Finset.subset_insert a s)
    · exact Finset.insert_subset_insert a hT'

private lemma bernoulli_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_sub hx0 hx1 m
    have h1 : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

private lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h0 : 0 ≤ 1 - x := by linarith
  calc
    (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = Real.exp ((m : ℝ) * (-x)) := (Real.exp_nat_mul (-x) m).symm
    _ = Real.exp (-(m : ℝ) * x) := by ring_nf

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hprod : Real.exp x * (1 - x) ≤ 1 := by
    calc
      Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma exp_neg_le_one_sub_three_quarters {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp (-x) ≤ 1 - 3 * x / 4 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hprod : Real.exp (-x) * (1 + x) ≤ 1 := by
    calc
      Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

private lemma one_sub_pow_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (1 - p) ^ a - (1 - p) ^ (a + b) ≤ (b : ℝ) * p := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  have hpa : (1 - p) ^ a ≤ 1 := pow_le_one₀ h0 h1
  have hpa0 : 0 ≤ (1 - p) ^ a := pow_nonneg h0 a
  have hpb : 1 - (b : ℝ) * p ≤ (1 - p) ^ b := bernoulli_sub hp0 hp1 b
  have hpb1 : (1 - p) ^ b ≤ 1 := pow_le_one₀ h0 h1
  rw [pow_add]
  nlinarith

private lemma exp_neg_mul_one_sub_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    Real.exp (-(m : ℝ) * p) * (1 - (m : ℝ) * p ^ 2) ≤ (1 - p) ^ m := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hstep : 1 - p ^ 2 ≤ (1 - p) * Real.exp p := by nlinarith
  have hsq0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hsq1 : p ^ 2 ≤ 1 := by nlinarith
  have hbase0 : 0 ≤ 1 - p ^ 2 := by linarith
  have hpow : (1 - p ^ 2) ^ m ≤ ((1 - p) * Real.exp p) ^ m :=
    pow_le_pow_left₀ hbase0 hstep m
  have hbern : 1 - (m : ℝ) * p ^ 2 ≤ (1 - p ^ 2) ^ m := bernoulli_sub hsq0 hsq1 m
  have hcomb : 1 - (m : ℝ) * p ^ 2 ≤ (1 - p) ^ m * Real.exp ((m : ℝ) * p) := by
    calc
      1 - (m : ℝ) * p ^ 2 ≤ (1 - p ^ 2) ^ m := hbern
      _ ≤ ((1 - p) * Real.exp p) ^ m := hpow
      _ = (1 - p) ^ m * (Real.exp p) ^ m := mul_pow _ _ _
      _ = (1 - p) ^ m * Real.exp ((m : ℝ) * p) := by rw [← Real.exp_nat_mul]
  have hexp0 : 0 ≤ Real.exp (-(m : ℝ) * p) := (Real.exp_pos _).le
  calc
    Real.exp (-(m : ℝ) * p) * (1 - (m : ℝ) * p ^ 2)
        ≤ Real.exp (-(m : ℝ) * p) * ((1 - p) ^ m * Real.exp ((m : ℝ) * p)) :=
      mul_le_mul_of_nonneg_left hcomb hexp0
    _ = (1 - p) ^ m * (Real.exp (-(m : ℝ) * p) * Real.exp ((m : ℝ) * p)) := by ring
    _ = (1 - p) ^ m := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

private lemma card_biUnion_ge_sum_sub_sum_inter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) :
    ∑ i ∈ s, (f i).card ≤ (s.biUnion f).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (f i ∩ f j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    have hunion : (f a ∪ t.biUnion f).card + (f a ∩ t.biUnion f).card =
        (f a).card + (t.biUnion f).card := Finset.card_union_add_card_inter _ _
    have hinter_eq : f a ∩ t.biUnion f = t.biUnion (fun j => f a ∩ f j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, b, hb, h2⟩ => ⟨b, hb, h1, h2⟩, fun ⟨b, hb, h1, h2⟩ => ⟨h1, b, hb, h2⟩⟩
    have hinter_le : (f a ∩ t.biUnion f).card ≤ ∑ j ∈ t, (f a ∩ f j).card := by
      rw [hinter_eq]
      exact Finset.card_biUnion_le
    have hsum_ins :
        ∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, (f i ∩ f j).card =
          (∑ j ∈ t, (f a ∩ f j).card) +
            ∑ i ∈ t, ((f i ∩ f a).card + ∑ j ∈ t.erase i, (f i ∩ f j).card) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne_eq hne t, Finset.sum_insert (by simp [ha])]
    rw [hsum_ins, Finset.sum_add_distrib]
    omega

/-! ### Section 2: Finite Bernoulli(p) Expectation & Second Moment -/

private def bernWeight {β : Type*} (U : Finset β) (p : ℝ) (S : Finset β) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

private lemma bernWeight_nonneg {β : Type*} {U S : Finset β} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bernWeight U p S := by
  unfold bernWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

private lemma sum_bernWeight {β : Type*} [DecidableEq β] (U : Finset β) (p : ℝ) :
    ∑ S ∈ U.powerset, bernWeight U p S = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bernWeight]
  | @insert a s ha ih =>
    rw [powerset_insert_eq]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
    rw [Finset.sum_union hdisj]
    have h1 : ∑ S ∈ s.powerset, bernWeight (insert a s) p S =
        (1 - p) * ∑ S ∈ s.powerset, bernWeight s p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      unfold bernWeight
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
      ring
    have h2 : ∑ S ∈ s.powerset.image (insert a), bernWeight (insert a s) p S =
        p * ∑ S ∈ s.powerset, bernWeight s p S := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hnot : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        unfold bernWeight
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hnot,
          Nat.succ_sub_succ, pow_succ]
        ring
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1' : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁) h)
        have h2' : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂) h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
    rw [h1, h2, ih]
    ring

private lemma sum_bernWeight_subset_disjoint {β : Type*} [DecidableEq β]
    (U A B : Finset β) (p : ℝ) (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B) :
    ∑ S ∈ U.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S), bernWeight U p S =
      p ^ A.card * (1 - p) ^ B.card := by
  let R := U \ (A ∪ B)
  have hfilt : U.powerset.filter (fun S => A ⊆ S ∧ Disjoint B S) =
      R.powerset.image (fun T => A ∪ T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSU, hAS, hBS⟩
      refine ⟨S \ A, ?_, Finset.union_sdiff_of_subset hAS⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_sdiff.mpr ⟨hSU hx.1, ?_⟩
      intro hABx
      rcases Finset.mem_union.mp hABx with hxA | hxB
      · exact hx.2 hxA
      · exact Finset.disjoint_left.mp hBS hxB hx.1
    · rintro ⟨T, hTR, rfl⟩
      refine ⟨Finset.union_subset hA (hTR.trans Finset.sdiff_subset), Finset.subset_union_left, ?_⟩
      rw [disjoint_union_right_iff]
      refine ⟨hAB.symm, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxB hxT
      exact (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_right A hxB)
  rw [hfilt, Finset.sum_image]
  · have hUcard : U.card = A.card + B.card + R.card := by
      have hABU : A ∪ B ⊆ U := Finset.union_subset hA hB
      have h1 : R.card + (A ∪ B).card = U.card := card_sdiff_add_card_of_subset hABU
      have h2 := Finset.card_union_of_disjoint hAB
      omega
    have hsum :
        ∑ T ∈ R.powerset, bernWeight U p (A ∪ T) =
          (p ^ A.card * (1 - p) ^ B.card) * ∑ T ∈ R.powerset, bernWeight R p T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTR : T ⊆ R := Finset.mem_powerset.mp hT
      have hAT : Disjoint A T := by
        rw [Finset.disjoint_left]
        intro x hxA hxT
        exact (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_left B hxA)
      have hTle : T.card ≤ R.card := Finset.card_le_card hTR
      unfold bernWeight
      rw [Finset.card_union_of_disjoint hAT, hUcard]
      have hsub : A.card + B.card + R.card - (A.card + T.card) = B.card + (R.card - T.card) := by
        omega
      rw [hsub, pow_add, pow_add]
      ring
    rw [hsum, sum_bernWeight, mul_one]
  · intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have hAT₁ : Disjoint A T₁ := by
      rw [Finset.disjoint_left]
      intro x hxA hxT
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁) hxT)).2
        (Finset.mem_union_left B hxA)
    have hAT₂ : Disjoint A T₂ := by
      rw [Finset.disjoint_left]
      intro x hxA hxT
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂) hxT)).2
        (Finset.mem_union_left B hxA)
    ext x
    constructor
    · intro hx
      have hx' : x ∈ A ∪ T₂ := by rw [← heq]; exact Finset.mem_union_right A hx
      rcases Finset.mem_union.mp hx' with hxA | hxT₂
      · exact (Finset.disjoint_left.mp hAT₁ hxA hx).elim
      · exact hxT₂
    · intro hx
      have hx' : x ∈ A ∪ T₁ := by rw [heq]; exact Finset.mem_union_right A hx
      rcases Finset.mem_union.mp hx' with hxA | hxT₁
      · exact (Finset.disjoint_left.mp hAT₂ hxA hx).elim
      · exact hxT₁

private lemma sum_bernWeight_disjoint {β : Type*} [DecidableEq β]
    (U B : Finset β) (p : ℝ) (hB : B ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S => Disjoint B S), bernWeight U p S = (1 - p) ^ B.card := by
  have h := sum_bernWeight_subset_disjoint U ∅ B p (Finset.empty_subset U) hB
    (Finset.disjoint_empty_left B)
  simpa using h

private lemma sum_bernWeight_mem_disjoint {β : Type*} [DecidableEq β]
    (U B : Finset β) (a : β) (p : ℝ) (ha : a ∈ U) (hB : B ⊆ U) (haB : a ∉ B) :
    ∑ S ∈ U.powerset.filter (fun S => a ∈ S ∧ Disjoint B S), bernWeight U p S =
      p * (1 - p) ^ B.card := by
  have h := sum_bernWeight_subset_disjoint U {a} B p (Finset.singleton_subset_iff.mpr ha) hB
    (Finset.disjoint_singleton_left.mpr haB)
  simpa using h

private lemma sum_bernWeight_mem {β : Type*} [DecidableEq β]
    (U : Finset β) (a : β) (p : ℝ) (ha : a ∈ U) :
    ∑ S ∈ U.powerset.filter (fun S => a ∈ S), bernWeight U p S = p := by
  have h := sum_bernWeight_mem_disjoint U ∅ a p ha (Finset.empty_subset U) (by simp)
  simpa using h

private lemma exists_lt_of_sum_bernWeight_lt {β : Type*} [DecidableEq β]
    (U : Finset β) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset β → ℝ) (c : ℝ)
    (h : ∑ S ∈ U.powerset, bernWeight U p S * f S < c) :
    ∃ S ∈ U.powerset, f S < c := by
  by_contra hall
  push Not at hall
  have hle : c ≤ ∑ S ∈ U.powerset, bernWeight U p S * f S := by
    calc
      c = (∑ S ∈ U.powerset, bernWeight U p S) * c := by rw [sum_bernWeight, one_mul]
      _ = ∑ S ∈ U.powerset, bernWeight U p S * c := Finset.sum_mul _ _ _
      _ ≤ ∑ S ∈ U.powerset, bernWeight U p S * f S := by
        refine Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (hall S hS) (bernWeight_nonneg hp0 hp1)
  linarith

private lemma sum_bernWeight_card_disjoint {ι β : Type*} [DecidableEq β]
    (U : Finset β) (I : Finset ι) (F : ι → Finset β) (p : ℝ)
    (hF : ∀ i ∈ I, F i ⊆ U) :
    ∑ S ∈ U.powerset, bernWeight U p S * ((I.filter (fun i => Disjoint (F i) S)).card : ℝ) =
      ∑ i ∈ I, (1 - p) ^ (F i).card := by
  have hcard : ∀ S : Finset β,
      ((I.filter (fun i => Disjoint (F i) S)).card : ℝ) =
        ∑ i ∈ I, if Disjoint (F i) S then (1 : ℝ) else 0 := by
    intro S
    rw [Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  calc
    ∑ S ∈ U.powerset, bernWeight U p S * (if Disjoint (F i) S then (1 : ℝ) else 0)
        = ∑ S ∈ U.powerset.filter (fun S => Disjoint (F i) S), bernWeight U p S := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ = (1 - p) ^ (F i).card := sum_bernWeight_disjoint U (F i) p (hF i hi)

private lemma sum_bernWeight_var_disjoint {ι β : Type*} [DecidableEq β]
    (U : Finset β) (I : Finset ι) (F : ι → Finset β) (p : ℝ)
    (hF : ∀ i ∈ I, F i ⊆ U) :
    let μ := ∑ i ∈ I, (1 - p) ^ (F i).card
    ∑ S ∈ U.powerset,
        bernWeight U p S * (((I.filter (fun i => Disjoint (F i) S)).card : ℝ) - μ) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I,
        ((1 - p) ^ (F i ∪ F j).card - (1 - p) ^ ((F i).card + (F j).card)) := by
  intro μ
  let X : Finset β → ℝ := fun S => ((I.filter (fun i => Disjoint (F i) S)).card : ℝ)
  have hEX : ∑ S ∈ U.powerset, bernWeight U p S * X S = μ :=
    sum_bernWeight_card_disjoint U I F p hF
  have hEX2 : ∑ S ∈ U.powerset, bernWeight U p S * (X S) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (1 - p) ^ (F i ∪ F j).card := by
    have hX : ∀ S : Finset β,
        (X S) ^ 2 = ∑ i ∈ I, ∑ j ∈ I,
          if Disjoint (F i ∪ F j) S then (1 : ℝ) else 0 := by
      intro S
      have h1 : X S = ∑ i ∈ I, if Disjoint (F i) S then (1 : ℝ) else 0 := by
        simp [X, Finset.sum_boole]
      rw [sq, h1, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : Disjoint (F i) S <;> by_cases hj : Disjoint (F j) S <;>
        simp [hi, hj]
    simp_rw [hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    calc
      ∑ S ∈ U.powerset, bernWeight U p S * (if Disjoint (F i ∪ F j) S then (1 : ℝ) else 0)
          = ∑ S ∈ U.powerset.filter (fun S => Disjoint (F i ∪ F j) S), bernWeight U p S := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ = (1 - p) ^ (F i ∪ F j).card :=
        sum_bernWeight_disjoint U (F i ∪ F j) p (Finset.union_subset (hF i hi) (hF j hj))
  have hμ2 : μ ^ 2 = ∑ i ∈ I, ∑ j ∈ I, (1 - p) ^ ((F i).card + (F j).card) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
  have hexpand :
      ∑ S ∈ U.powerset, bernWeight U p S * (X S - μ) ^ 2 =
        (∑ S ∈ U.powerset, bernWeight U p S * (X S) ^ 2) -
          2 * μ * (∑ S ∈ U.powerset, bernWeight U p S * X S) +
          μ ^ 2 * (∑ S ∈ U.powerset, bernWeight U p S) := by
    have hpt : ∀ S, bernWeight U p S * (X S - μ) ^ 2 =
        bernWeight U p S * (X S) ^ 2 - 2 * μ * (bernWeight U p S * X S) +
          μ ^ 2 * bernWeight U p S := fun S => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hEX, hEX2, sum_bernWeight, mul_one]
  have hsub : (∑ i ∈ I, ∑ j ∈ I, (1 - p) ^ (F i ∪ F j).card) - 2 * μ * μ + μ ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, (1 - p) ^ (F i ∪ F j).card) - μ ^ 2 := by ring
  rw [hsub, hμ2]
  simp_rw [← Finset.sum_sub_distrib]

/-! ### Section 3: Abstract K-Uniform Hypergraphs & Rödl Nibble -/

private def incV {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (v : α) :
    Finset (Finset α) :=
  E.filter (fun e => v ∈ e)

private def deg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (v : α) : ℕ :=
  (incV E v).card

private def codeg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (u v : α) : ℕ :=
  (E.filter (fun e => u ∈ e ∧ v ∈ e)).card

private def incE {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (e : Finset α) :
    Finset (Finset α) :=
  E.filter (fun f => ¬ Disjoint e f)

private def IsMatching {α : Type*} [DecidableEq α]
    (E M : Finset (Finset α)) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

private structure GoodHypergraph {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (K : ℕ) (D γ β : ℝ) : Prop where
  sub : ∀ e ∈ E, e ⊆ V
  unif : ∀ e ∈ E, e.card = K
  deg_le : ∀ v ∈ V, (deg E v : ℝ) ≤ D
  codeg_le : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (codeg E u v : ℝ) ≤ β * D
  edge_ge : (1 - γ) * D * (V.card : ℝ) ≤ (K : ℝ) * (E.card : ℝ)

private lemma incV_inter_eq {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (u v : α) :
    incV E u ∩ incV E v = E.filter (fun e => u ∈ e ∧ v ∈ e) := by
  ext e
  simp [incV, and_left_comm, and_assoc]

private lemma sum_deg_eq {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ}
    (hsub : ∀ e ∈ E, e ⊆ V) (hunif : ∀ e ∈ E, e.card = K) :
    ∑ v ∈ V, deg E v = K * E.card := by
  have h1 : ∑ v ∈ V, deg E v = ∑ v ∈ V, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [deg, incV, Finset.sum_boole]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e ∈ E, (∑ v ∈ V, if v ∈ e then 1 else 0) = K := by
    intro e he
    rw [Finset.sum_boole, Nat.cast_id]
    have : V.filter (fun v => v ∈ e) = e := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub e he h, h⟩⟩
    rw [this, hunif e he]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_incE_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β : ℝ}
    (hH : GoodHypergraph V E K D γ β) {e : Finset α} (he : e ∈ E) :
    ((incE E e).card : ℝ) ≤ (K : ℝ) * D := by
  have hsub_inc : incE E e ⊆ e.biUnion (fun v => incV E v) := by
    intro f hf
    rw [incE, Finset.mem_filter] at hf
    rw [not_disjoint_iff_exists] at hf
    rcases hf.2 with ⟨v, hve, hvf⟩
    exact Finset.mem_biUnion.mpr ⟨v, hve, Finset.mem_filter.mpr ⟨hf.1, hvf⟩⟩
  have hcard : (incE E e).card ≤ ∑ v ∈ e, deg E v :=
    (Finset.card_le_card hsub_inc).trans Finset.card_biUnion_le
  have hcast : ((incE E e).card : ℝ) ≤ ∑ v ∈ e, (deg E v : ℝ) := by exact_mod_cast hcard
  calc
    ((incE E e).card : ℝ) ≤ ∑ v ∈ e, (deg E v : ℝ) := hcast
    _ ≤ ∑ _v ∈ e, D := Finset.sum_le_sum fun v hv => hH.deg_le v (hH.sub e he hv)
    _ = (K : ℝ) * D := by rw [Finset.sum_const, hH.unif e he, nsmul_eq_mul]

private lemma card_V_le_two_mul_beta_sq {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K) (hV : V.Nonempty)
    (hD : 0 < D) (hγ : γ ≤ 1 / 2) (hβ : 0 ≤ β) :
    (V.card : ℝ) ≤ 2 * β * (V.card : ℝ) ^ 2 := by
  have hsum : (1 - γ) * D * (V.card : ℝ) ≤ ∑ v ∈ V, (deg E v : ℝ) := by
    have h := sum_deg_eq hH.sub hH.unif
    have hcast : (∑ v ∈ V, (deg E v : ℝ)) = (K : ℝ) * (E.card : ℝ) := by exact_mod_cast h
    linarith [hH.edge_ge]
  have hex : ∃ v ∈ V, (1 - γ) * D ≤ (deg E v : ℝ) := by
    by_contra h
    push Not at h
    have hlt : ∑ v ∈ V, (deg E v : ℝ) < ∑ _v ∈ V, (1 - γ) * D :=
      Finset.sum_lt_sum_of_nonempty hV h
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
    linarith
  rcases hex with ⟨v, hv, hvdeg⟩
  have hcount : (K - 1) * deg E v = ∑ u ∈ V.erase v, codeg E u v := by
    have h1 : (K - 1) * deg E v = ∑ e ∈ incV E v, (e.erase v).card := by
      have hconst : ∀ e ∈ incV E v, (e.erase v).card = K - 1 := by
        intro e he
        rw [incV, Finset.mem_filter] at he
        rw [Finset.card_erase_of_mem he.2, hH.unif e he.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, deg]
    have h2 : ∑ e ∈ incV E v, (e.erase v).card =
        ∑ e ∈ incV E v, ∑ u ∈ V.erase v, if u ∈ e then 1 else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [incV, Finset.mem_filter] at he
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun hu => ⟨⟨hu.1, hH.sub e he.1 hu.2⟩, hu.2⟩, fun hu => ⟨hu.1.1, hu.2⟩⟩
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    unfold codeg incV
    congr 1
    ext e
    simp only [Finset.mem_filter]
    tauto
  have hle : (deg E v : ℝ) ≤ (V.card : ℝ) * (β * D) := by
    have hnat : deg E v ≤ ∑ u ∈ V.erase v, codeg E u v := by
      rw [← hcount]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hreal : (deg E v : ℝ) ≤ ∑ u ∈ V.erase v, (codeg E u v : ℝ) := by exact_mod_cast hnat
    calc
      (deg E v : ℝ) ≤ ∑ u ∈ V.erase v, (codeg E u v : ℝ) := hreal
      _ ≤ ∑ _u ∈ V.erase v, β * D :=
        Finset.sum_le_sum fun u hu => hH.codeg_le u (Finset.mem_of_mem_erase hu) v hv
          (Finset.ne_of_mem_erase hu)
      _ = ((V.erase v).card : ℝ) * (β * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V.card : ℝ) * (β * D) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.erase_subset v V)
  have h1 : (1 - γ) * D ≤ (V.card : ℝ) * (β * D) := le_trans hvdeg hle
  have h1' : (1 / 2) * D ≤ ((V.card : ℝ) * β) * D := by
    have hhalf : (1 / 2) * D ≤ (1 - γ) * D := mul_le_mul_of_nonneg_right (by linarith) hD.le
    have hring : (V.card : ℝ) * (β * D) = ((V.card : ℝ) * β) * D := by ring
    linarith
  have h2 : 1 / 2 ≤ (V.card : ℝ) * β := le_of_mul_le_mul_right h1' hD
  have hV0 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  calc
    (V.card : ℝ) = (1 / 2) * (2 * (V.card : ℝ)) := by ring
    _ ≤ ((V.card : ℝ) * β) * (2 * (V.card : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = 2 * β * (V.card : ℝ) ^ 2 := by ring

/-! #### 1-Step Rödl Nibble Sub-lemmas -/

private lemma nibble_expect_uncov_bounds {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε : ℝ}
    (hH : GoodHypergraph V E K D γ β)
    (hD : 1 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let p := ε / D
    let μV := ∑ v ∈ V, (1 - p) ^ deg E v
    (1 - ε) * (V.card : ℝ) ≤ μV ∧
      μV ≤ Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) := by
  intro p μV
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  constructor
  · calc
      (1 - ε) * (V.card : ℝ) = ∑ _v ∈ V, (1 - ε) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ V, (1 - p) ^ deg E v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hdeg : (deg E v : ℝ) ≤ D := hH.deg_le v hv
        have hb : 1 - (deg E v : ℝ) * p ≤ (1 - p) ^ deg E v := bernoulli_sub hp0 hp1 (deg E v)
        have hdp : (deg E v : ℝ) * p ≤ ε := by
          calc
            (deg E v : ℝ) * (ε / D) ≤ D * (ε / D) :=
              mul_le_mul_of_nonneg_right hdeg (by positivity)
            _ = ε := mul_div_cancel₀ ε (by linarith)
        linarith
  · have hsum_deg : (1 - γ) * D * (V.card : ℝ) ≤ ∑ v ∈ V, (deg E v : ℝ) := by
      have h : (∑ v ∈ V, (deg E v : ℝ)) = (K : ℝ) * (E.card : ℝ) := by
        exact_mod_cast sum_deg_eq hH.sub hH.unif
      linarith [hH.edge_ge]
    have hsum_gap : ∑ v ∈ V, (D - (deg E v : ℝ)) ≤ γ * D * (V.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hring : (1 - γ) * D * (V.card : ℝ) = (V.card : ℝ) * D - γ * D * (V.card : ℝ) := by ring
      linarith
    have hpt : ∀ v ∈ V, (1 - p) ^ deg E v ≤
        Real.exp (-ε) * (1 + 2 * p * (D - (deg E v : ℝ))) := by
      intro v hv
      have hdeg : (deg E v : ℝ) ≤ D := hH.deg_le v hv
      have hgap0 : 0 ≤ p * (D - (deg E v : ℝ)) := mul_nonneg hp0 (by linarith)
      have hgap1 : p * (D - (deg E v : ℝ)) ≤ 1 / 2 := by
        have : p * (D - (deg E v : ℝ)) ≤ p * D :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (deg E v)]) hp0
        have hpD : p * D = ε := div_mul_cancel₀ ε (by linarith)
        linarith
      have hsplit : -((deg E v : ℝ) * p) = -ε + p * (D - (deg E v : ℝ)) := by
        have hpD : p * D = ε := div_mul_cancel₀ ε (by linarith)
        have : p * (D - (deg E v : ℝ)) = p * D - (deg E v : ℝ) * p := by ring
        linarith
      calc
        (1 - p) ^ deg E v ≤ Real.exp (-(deg E v : ℝ) * p) := one_sub_pow_le_exp hp1 (deg E v)
        _ = Real.exp (-ε) * Real.exp (p * (D - (deg E v : ℝ))) := by
          rw [← Real.exp_add, neg_mul, hsplit]
        _ ≤ Real.exp (-ε) * (1 + 2 * (p * (D - (deg E v : ℝ)))) :=
          mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hgap0 hgap1) (Real.exp_pos _).le
        _ = Real.exp (-ε) * (1 + 2 * p * (D - (deg E v : ℝ))) := by ring
    calc
      μV ≤ ∑ v ∈ V, Real.exp (-ε) * (1 + 2 * p * (D - (deg E v : ℝ))) :=
        Finset.sum_le_sum hpt
      _ = Real.exp (-ε) * ((V.card : ℝ) + 2 * p * ∑ v ∈ V, (D - (deg E v : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
      _ ≤ Real.exp (-ε) * ((V.card : ℝ) + 2 * p * (γ * D * (V.card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [mul_le_mul_of_nonneg_left hsum_gap (by positivity : 0 ≤ 2 * p)]
      _ = Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) := by
        have hpD : p * D = ε := div_mul_cancel₀ ε (by linarith)
        have htmp : 2 * p * (γ * D * (V.card : ℝ)) = 2 * ε * γ * (V.card : ℝ) := by
          calc
            2 * p * (γ * D * (V.card : ℝ)) = 2 * (p * D) * γ * (V.card : ℝ) := by ring
            _ = 2 * ε * γ * (V.card : ℝ) := by rw [hpD]
        rw [htmp]
        ring

private lemma nibble_var_uncov_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K) (hV : V.Nonempty)
    (hD : 1 ≤ D) (hγ : γ ≤ 1 / 2) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let p := ε / D
    let μV := ∑ v ∈ V, (1 - p) ^ deg E v
    ∑ N ∈ E.powerset,
        bernWeight E p N * (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 ≤
      3 * β * (V.card : ℝ) ^ 2 := by
  intro p μV
  have hDne : D ≠ 0 := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have huncov_eq : ∀ N ∈ E.powerset,
      V \ N.biUnion id = V.filter (fun v => Disjoint (incV E v) N) := by
    intro N hN
    have hNE : N ⊆ E := Finset.mem_powerset.mp hN
    ext v
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, Finset.disjoint_left.mpr ?_⟩
      intro e he heN
      exact hnot ⟨e, heN, (Finset.mem_filter.mp he).2⟩
    · rintro ⟨hv, hdisj⟩
      refine ⟨hv, ?_⟩
      rintro ⟨e, heN, hve⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hNE heN, hve⟩) heN
  have hrew :
      ∑ N ∈ E.powerset, bernWeight E p N * (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 =
        ∑ N ∈ E.powerset,
          bernWeight E p N * (((V.filter (fun v => Disjoint (incV E v) N)).card : ℝ) - μV) ^ 2 := by
    refine Finset.sum_congr rfl fun N hN => by rw [huncov_eq N hN]
  rw [hrew]
  dsimp only [μV, deg]
  rw [sum_bernWeight_var_disjoint E V (incV E) p (fun v _ => Finset.filter_subset _ E)]
  have hterm : ∀ u ∈ V, ∀ v ∈ V,
      (1 - p) ^ (incV E u ∪ incV E v).card - (1 - p) ^ ((incV E u).card + (incV E v).card) ≤
        if u = v then 1 else β * ε := by
    intro u hu v hv
    split_ifs with huv
    · have h0 : 0 ≤ 1 - p := by linarith
      have h1 : 1 - p ≤ 1 := by linarith
      have ha : (1 - p) ^ (incV E u ∪ incV E v).card ≤ 1 := pow_le_one₀ h0 h1
      have hb : 0 ≤ (1 - p) ^ ((incV E u).card + (incV E v).card) := pow_nonneg h0 _
      linarith
    · have hcard := Finset.card_union_add_card_inter (incV E u) (incV E v)
      have hsub : (1 - p) ^ (incV E u ∪ incV E v).card -
            (1 - p) ^ ((incV E u).card + (incV E v).card) ≤
          ((incV E u ∩ incV E v).card : ℝ) * p := by
        rw [← hcard]
        exact one_sub_pow_sub_pow_le hp0 hp1 _ _
      rw [incV_inter_eq] at hsub
      have hcd : (codeg E u v : ℝ) ≤ β * D := hH.codeg_le u hu v hv huv
      calc
        (1 - p) ^ (incV E u ∪ incV E v).card - (1 - p) ^ ((incV E u).card + (incV E v).card)
            ≤ (codeg E u v : ℝ) * p := hsub
        _ ≤ (β * D) * (ε / D) := mul_le_mul_of_nonneg_right hcd hp0
        _ = β * ε := by field_simp [hDne]
  have hsum_le :
      ∑ u ∈ V, ∑ v ∈ V,
        ((1 - p) ^ (incV E u ∪ incV E v).card - (1 - p) ^ ((incV E u).card + (incV E v).card)) ≤
      ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else β * ε) :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm u hu v hv
  have hsum_eval :
      ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else β * ε) ≤
        (V.card : ℝ) + β * ε * (V.card : ℝ) ^ 2 := by
    have hpt : ∀ u ∈ V, ∀ v ∈ V, (if u = v then (1 : ℝ) else β * ε) ≤
        (if u = v then 1 else 0) + β * ε := by
      intro u _ v _
      split_ifs <;> linarith [show 0 ≤ β * ε by positivity]
    calc
      ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else β * ε)
          ≤ ∑ u ∈ V, ∑ v ∈ V, ((if u = v then (1 : ℝ) else 0) + β * ε) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
      _ = (V.card : ℝ) + β * ε * (V.card : ℝ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hdiag : ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else 0) = (V.card : ℝ) := by
          have : ∀ u ∈ V, (∑ v ∈ V, if u = v then (1 : ℝ) else 0) = 1 := fun u hu => by
            simp [hu]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hdiag, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
  have hVsq : (V.card : ℝ) ≤ 2 * β * (V.card : ℝ) ^ 2 :=
    card_V_le_two_mul_beta_sq hH hK hV (by linarith) hγ hβ
  have hβsq : β * ε * (V.card : ℝ) ^ 2 ≤ β * (V.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ β * (V.card : ℝ) ^ 2)
    have hring : β * (V.card : ℝ) ^ 2 * ε = β * ε * (V.card : ℝ) ^ 2 := by ring
    linarith
  linarith

private def isoMatching {α : Type*} [DecidableEq α]
    (E N : Finset (Finset α)) : Finset (Finset α) :=
  N.filter (fun e => Disjoint (incE E e \ {e}) N)

private lemma isoMatching_isMatching {α : Type*} [DecidableEq α]
    {E N : Finset (Finset α)} (hN : N ⊆ E) :
    IsMatching E (isoMatching E N) := by
  refine ⟨(Finset.filter_subset _ N).trans hN, ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  rw [isoMatching, Finset.mem_filter] at he₁ he₂
  by_contra hndisj
  have he₂_inc : e₂ ∈ incE E e₁ \ {e₁} := by
    rw [Finset.mem_sdiff, Finset.mem_singleton, incE, Finset.mem_filter]
    exact ⟨⟨hN he₂.1, hndisj⟩, hne.symm⟩
  exact Finset.disjoint_left.mp he₁.2 he₂_inc he₂.1

private lemma nibble_expect_waste_matching {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε : ℝ}
    (hH : GoodHypergraph V E K D γ β)
    (hD : 1 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let p := ε / D
    ∑ N ∈ E.powerset,
        bernWeight E p N * ((K : ℝ) * ((N \ isoMatching E N).card : ℝ)) ≤
      (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
  intro p
  have hDne : D ≠ 0 := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hEN : ∑ N ∈ E.powerset, bernWeight E p N * (N.card : ℝ) = (E.card : ℝ) * p := by
    have hcard : ∀ N ∈ E.powerset, (N.card : ℝ) = ∑ e ∈ E, if e ∈ N then (1 : ℝ) else 0 := by
      intro N hN
      rw [Finset.sum_boole]
      have hset : E.filter (fun e => e ∈ N) = N := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hN h, h⟩⟩
      rw [hset]
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * (N.card : ℝ)
          = ∑ N ∈ E.powerset, bernWeight E p N * ∑ e ∈ E, if e ∈ N then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun N hN => by rw [hcard N hN]
      _ = ∑ e ∈ E, ∑ N ∈ E.powerset, bernWeight E p N * (if e ∈ N then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ e ∈ E, p := by
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 : ∑ N ∈ E.powerset, bernWeight E p N * (if e ∈ N then (1 : ℝ) else 0) =
            ∑ N ∈ E.powerset.filter (fun N => e ∈ N), bernWeight E p N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun N _ => by split_ifs <;> ring
        rw [h1, sum_bernWeight_mem E e p he]
      _ = (E.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
  have hEM : (E.card : ℝ) * p * (1 - (K : ℝ) * ε) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((isoMatching E N).card : ℝ) := by
    have hcard : ∀ N ∈ E.powerset,
        ((isoMatching E N).card : ℝ) =
          ∑ e ∈ E, if e ∈ N ∧ Disjoint (incE E e \ {e}) N then (1 : ℝ) else 0 := by
      intro N hN
      rw [Finset.sum_boole]
      have hset : isoMatching E N = E.filter (fun e => e ∈ N ∧ Disjoint (incE E e \ {e}) N) := by
        ext e
        simp only [isoMatching, Finset.mem_filter]
        exact ⟨fun h => ⟨Finset.mem_powerset.mp hN h.1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
      rw [hset]
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * ((isoMatching E N).card : ℝ)
          = ∑ N ∈ E.powerset, bernWeight E p N *
              ∑ e ∈ E, if e ∈ N ∧ Disjoint (incE E e \ {e}) N then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun N hN => by rw [hcard N hN]
      _ = ∑ e ∈ E, ∑ N ∈ E.powerset,
            bernWeight E p N * (if e ∈ N ∧ Disjoint (incE E e \ {e}) N then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ e ∈ E, p * (1 - p) ^ (incE E e \ {e}).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 : ∑ N ∈ E.powerset,
              bernWeight E p N * (if e ∈ N ∧ Disjoint (incE E e \ {e}) N then (1 : ℝ) else 0) =
            ∑ N ∈ E.powerset.filter (fun N => e ∈ N ∧ Disjoint (incE E e \ {e}) N),
              bernWeight E p N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun N _ => by split_ifs <;> ring
        rw [h1]
        exact sum_bernWeight_mem_disjoint E (incE E e \ {e}) e p he
          (Finset.sdiff_subset.trans (Finset.filter_subset _ E)) (by simp)
      _ ≥ ∑ _e ∈ E, p * (1 - (K : ℝ) * ε) := by
        refine Finset.sum_le_sum fun e he => ?_
        apply mul_le_mul_of_nonneg_left _ hp0
        have hb := bernoulli_sub hp0 hp1 (incE E e \ {e}).card
        have hle1 : ((incE E e \ {e}).card : ℝ) ≤ ((incE E e).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hle2 : ((incE E e).card : ℝ) ≤ (K : ℝ) * D := card_incE_le hH he
        have hmul : ((incE E e \ {e}).card : ℝ) * p ≤ (K : ℝ) * ε := by
          calc
            ((incE E e \ {e}).card : ℝ) * (ε / D) ≤ ((K : ℝ) * D) * (ε / D) :=
              mul_le_mul_of_nonneg_right (hle1.trans hle2) hp0
            _ = (K : ℝ) * ε := by field_simp [hDne]
        linarith
      _ = (E.card : ℝ) * p * (1 - (K : ℝ) * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiff : ∀ N : Finset (Finset α),
      ((N \ isoMatching E N).card : ℝ) = (N.card : ℝ) - ((isoMatching E N).card : ℝ) := by
    intro N
    have hsub : isoMatching E N ⊆ N := Finset.filter_subset _ N
    have hnat := card_sdiff_add_card_of_subset hsub
    have hreal : ((N \ isoMatching E N).card : ℝ) + ((isoMatching E N).card : ℝ) = (N.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hKE_le : (K : ℝ) * (E.card : ℝ) ≤ D * (V.card : ℝ) := by
    have h1 : (∑ v ∈ V, (deg E v : ℝ)) = (K : ℝ) * (E.card : ℝ) := by
      exact_mod_cast sum_deg_eq hH.sub hH.unif
    have h2 : ∑ v ∈ V, (deg E v : ℝ) ≤ ∑ _v ∈ V, D :=
      Finset.sum_le_sum fun v hv => hH.deg_le v hv
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
    linarith
  calc
    ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((N \ isoMatching E N).card : ℝ))
        = (K : ℝ) * ((∑ N ∈ E.powerset, bernWeight E p N * (N.card : ℝ)) -
            (∑ N ∈ E.powerset, bernWeight E p N * ((isoMatching E N).card : ℝ))) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun N _ => by rw [hdiff N]; ring
    _ ≤ (K : ℝ) * ((E.card : ℝ) * p - (E.card : ℝ) * p * (1 - (K : ℝ) * ε)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
      linarith
    _ = ((K : ℝ) * (E.card : ℝ)) * (p * ((K : ℝ) * ε)) := by ring
    _ ≤ (D * (V.card : ℝ)) * (p * ((K : ℝ) * ε)) := by
      apply mul_le_mul_of_nonneg_right hKE_le
      positivity
    _ = (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
      dsimp only [p]
      field_simp [hDne]

private lemma nibble_card_F_ge {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β α_def : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    {v : α} {e : Finset α} (he : e ∈ E) (hve : v ∈ e)
    (hclean : ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ)) :
    (((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β) * D ≤
      ((incE E e \ incV E v).card : ℝ) := by
  have heq : incE E e \ incV E v = (e.erase v).biUnion (fun u => incV E u \ incV E v) := by
    ext f
    simp only [Finset.mem_sdiff, incE, incV, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_erase, not_disjoint_iff_exists]
    constructor
    · rintro ⟨⟨hfE, u, hue, huf⟩, hnot⟩
      have huv : u ≠ v := fun h => hnot ⟨hfE, h ▸ huf⟩
      exact ⟨u, ⟨huv, hue⟩, ⟨hfE, huf⟩, hnot⟩
    · rintro ⟨u, ⟨_, hue⟩, ⟨hfE, huf⟩, hnot⟩
      exact ⟨⟨hfE, u, hue, huf⟩, hnot⟩
  rw [heq]
  have hie := card_biUnion_ge_sum_sub_sum_inter (e.erase v) (fun u => incV E u \ incV E v)
  have hie_r :
      (∑ u ∈ e.erase v, ((incV E u \ incV E v).card : ℝ)) -
        (∑ u ∈ e.erase v, ∑ w ∈ (e.erase v).erase u,
          (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ)) ≤
      (((e.erase v).biUnion (fun u => incV E u \ incV E v)).card : ℝ) := by
    have hcast :
        (∑ u ∈ e.erase v, ((incV E u \ incV E v).card : ℝ)) ≤
          (((e.erase v).biUnion (fun u => incV E u \ incV E v)).card : ℝ) +
          ∑ u ∈ e.erase v, ∑ w ∈ (e.erase v).erase u,
            (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ) := by
      exact_mod_cast hie
    linarith
  have hvV : v ∈ V := hH.sub e he hve
  have hsum1 :
      (((K : ℝ) - 1) * ((1 - α_def) * D - β * D)) ≤
        ∑ u ∈ e.erase v, ((incV E u \ incV E v).card : ℝ) := by
    have hpt : ∀ u ∈ e.erase v, (1 - α_def) * D - β * D ≤ ((incV E u \ incV E v).card : ℝ) := by
      intro u hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      have hue : u ∈ e := Finset.mem_of_mem_erase hu
      have hcard_sd : ((incV E u \ incV E v).card : ℝ) =
          (deg E u : ℝ) - (codeg E u v : ℝ) := by
        have h1 : (incV E u \ incV E v).card + (incV E u ∩ incV E v).card = (incV E u).card :=
          Finset.card_sdiff_add_card_inter _ _
        have h2 : (incV E u ∩ incV E v).card = codeg E u v := by
          rw [incV_inter_eq]; rfl
        have h1r : ((incV E u \ incV E v).card : ℝ) + (codeg E u v : ℝ) = (deg E u : ℝ) := by
          rw [← h2]; exact_mod_cast h1
        linarith
      rw [hcard_sd]
      linarith [hclean u hue, hH.codeg_le u (hH.sub e he hue) v hvV huv]
    calc
      ((K : ℝ) - 1) * ((1 - α_def) * D - β * D)
          = ((e.erase v).card : ℝ) * ((1 - α_def) * D - β * D) := by
            rw [Finset.card_erase_of_mem hve, hH.unif e he, Nat.cast_sub (by omega), Nat.cast_one]
      _ = ∑ _u ∈ e.erase v, ((1 - α_def) * D - β * D) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ e.erase v, ((incV E u \ incV E v).card : ℝ) := Finset.sum_le_sum hpt
  have hsum2 :
      ∑ u ∈ e.erase v, ∑ w ∈ (e.erase v).erase u,
          (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ) ≤
        ((K : ℝ) - 1) * ((K : ℝ) - 2) * (β * D) := by
    have hpt : ∀ u ∈ e.erase v, ∀ w ∈ (e.erase v).erase u,
        (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ) ≤ β * D := by
      intro u hu w hw
      have hwu : w ≠ u := Finset.ne_of_mem_erase hw
      have hue : u ∈ e := Finset.mem_of_mem_erase hu
      have hwe : w ∈ e := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hsub_int : (incV E u \ incV E v) ∩ (incV E w \ incV E v) ⊆ incV E u ∩ incV E w :=
        Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
      have hcard : (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ) ≤
          (codeg E u w : ℝ) := by
        rw [codeg, ← incV_inter_eq]
        exact_mod_cast Finset.card_le_card hsub_int
      exact hcard.trans (hH.codeg_le u (hH.sub e he hue) w (hH.sub e he hwe) hwu.symm)
    calc
      ∑ u ∈ e.erase v, ∑ w ∈ (e.erase v).erase u,
            (((incV E u \ incV E v) ∩ (incV E w \ incV E v)).card : ℝ)
          ≤ ∑ u ∈ e.erase v, ∑ _w ∈ (e.erase v).erase u, (β * D) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hpt u hu w hw
      _ = ∑ u ∈ e.erase v, (((e.erase v).erase u).card : ℝ) * (β * D) := by
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _u ∈ e.erase v, ((K : ℝ) - 2) * (β * D) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hve, hH.unif e he]
        have hcast : ((K - 1 - 1 : ℕ) : ℝ) = (K : ℝ) - 2 := by
          have : K - 1 - 1 = K - 2 := by omega
          rw [this, Nat.cast_sub hK]
          norm_num
        rw [hcast]
      _ = ((K : ℝ) - 1) * ((K : ℝ) - 2) * (β * D) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hve, hH.unif e he,
          Nat.cast_sub (by omega), Nat.cast_one]
        ring
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hβD : 0 ≤ β * D := mul_nonneg hβ hD
  have halg : (((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β) * D ≤
      ((K : ℝ) - 1) * ((1 - α_def) * D - β * D) - ((K : ℝ) - 1) * ((K : ℝ) - 2) * (β * D) := by
    have hdiff_eq :
        (((K : ℝ) - 1) * ((1 - α_def) * D - β * D) - ((K : ℝ) - 1) * ((K : ℝ) - 2) * (β * D)) -
          (((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β) * D =
        (2 * (K : ℝ) - 1) * (β * D) := by ring
    have hpos : 0 ≤ (2 * (K : ℝ) - 1) * (β * D) := by nlinarith
    linarith
  linarith

private lemma nibble_var_Xv_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E E_clean : Finset (Finset α)} {K : ℕ} {D γ β ε : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hclean_sub : E_clean ⊆ E)
    (hD : 1 ≤ D) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : α} (hv : v ∈ V) :
    let p := ε / D
    let I := E_clean.filter (fun e => v ∈ e)
    let F : Finset α → Finset (Finset α) := fun e => incE E e \ incV E v
    let μ := ∑ e ∈ I, (1 - p) ^ (F e).card
    ∑ N ∈ E.powerset,
        bernWeight E p N * (((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2 ≤
      2 * (K : ℝ) ^ 2 * β * D ^ 2 := by
  intro p I F μ
  have hDne : D ≠ 0 := by linarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hFsub : ∀ e ∈ I, F e ⊆ E := fun e _ => Finset.sdiff_subset.trans (Finset.filter_subset _ E)
  rw [sum_bernWeight_var_disjoint E I F p hFsub]
  have hI_le : (I.card : ℝ) ≤ D := by
    have hsubI : I ⊆ incV E v := by
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨hclean_sub he.1, he.2⟩
    exact (by exact_mod_cast Finset.card_le_card hsubI : (I.card : ℝ) ≤ (deg E v : ℝ)).trans
      (hH.deg_le v hv)
  have hterm : ∀ e₁ ∈ I, ∀ e₂ ∈ I,
      (1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card) ≤
        if Disjoint (e₁.erase v) (e₂.erase v) then (K : ℝ) ^ 2 * β * ε else 1 := by
    intro e₁ he₁ e₂ he₂
    have he₁E : e₁ ∈ E := hclean_sub (Finset.mem_filter.mp he₁).1
    have he₂E : e₂ ∈ E := hclean_sub (Finset.mem_filter.mp he₂).1
    split_ifs with hdisj
    · have hcard := Finset.card_union_add_card_inter (F e₁) (F e₂)
      have hsub := one_sub_pow_sub_pow_le hp0 hp1 (F e₁ ∪ F e₂).card (F e₁ ∩ F e₂).card
      rw [hcard] at hsub
      have hinter_sub : F e₁ ∩ F e₂ ⊆
          (e₁.erase v).biUnion (fun u₁ => (e₂.erase v).biUnion (fun u₂ => incV E u₁ ∩ incV E u₂)) := by
        intro f hf
        rw [Finset.mem_inter] at hf
        have hf1 := Finset.mem_sdiff.mp hf.1
        have hf2 := Finset.mem_sdiff.mp hf.2
        have hfE : f ∈ E := (Finset.mem_filter.mp hf1.1).1
        have hvf : v ∉ f := fun h => hf1.2 (Finset.mem_filter.mpr ⟨hfE, h⟩)
        rcases not_disjoint_iff_exists.mp (Finset.mem_filter.mp hf1.1).2 with ⟨u₁, hu₁e, hu₁f⟩
        rcases not_disjoint_iff_exists.mp (Finset.mem_filter.mp hf2.1).2 with ⟨u₂, hu₂e, hu₂f⟩
        refine Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_erase.mpr ⟨fun h => hvf (h ▸ hu₁f), hu₁e⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_erase.mpr ⟨fun h => hvf (h ▸ hu₂f), hu₂e⟩, ?_⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hfE, hu₁f⟩,
          Finset.mem_filter.mpr ⟨hfE, hu₂f⟩⟩
      have hinter_card : ((F e₁ ∩ F e₂).card : ℝ) ≤ (K : ℝ) ^ 2 * β * D := by
        have h1 : (F e₁ ∩ F e₂).card ≤
            ∑ u₁ ∈ e₁.erase v, ∑ u₂ ∈ e₂.erase v, (incV E u₁ ∩ incV E u₂).card := by
          refine (Finset.card_le_card hinter_sub).trans ?_
          refine Finset.card_biUnion_le.trans ?_
          exact Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        have h1r : ((F e₁ ∩ F e₂).card : ℝ) ≤
            ∑ u₁ ∈ e₁.erase v, ∑ u₂ ∈ e₂.erase v, ((incV E u₁ ∩ incV E u₂).card : ℝ) := by
          exact_mod_cast h1
        calc
          ((F e₁ ∩ F e₂).card : ℝ)
              ≤ ∑ u₁ ∈ e₁.erase v, ∑ _u₂ ∈ e₂.erase v, (β * D) := by
                refine h1r.trans (Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => ?_)
                rw [incV_inter_eq]
                have hne : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj hu₁ (h ▸ hu₂)
                exact hH.codeg_le u₁ (hH.sub e₁ he₁E (Finset.mem_of_mem_erase hu₁))
                  u₂ (hH.sub e₂ he₂E (Finset.mem_of_mem_erase hu₂)) hne
          _ = ((e₁.erase v).card : ℝ) * ((e₂.erase v).card : ℝ) * (β * D) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]
            ring
          _ ≤ (K : ℝ) * (K : ℝ) * (β * D) := by
            have hle1 : ((e₁.erase v).card : ℝ) ≤ (K : ℝ) := by
              rw [← hH.unif e₁ he₁E]
              exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₁)
            have hle2 : ((e₂.erase v).card : ℝ) ≤ (K : ℝ) := by
              rw [← hH.unif e₂ he₂E]
              exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₂)
            have hprod : ((e₁.erase v).card : ℝ) * ((e₂.erase v).card : ℝ) ≤ (K : ℝ) * (K : ℝ) :=
              mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (K : ℝ) ^ 2 * β * D := by ring
      calc
        (1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card)
            ≤ ((F e₁ ∩ F e₂).card : ℝ) * p := hsub
        _ ≤ ((K : ℝ) ^ 2 * β * D) * (ε / D) := mul_le_mul_of_nonneg_right hinter_card hp0
        _ = (K : ℝ) ^ 2 * β * ε := by field_simp [hDne]
    · have h0 : 0 ≤ 1 - p := by linarith
      have h1 : 1 - p ≤ 1 := by linarith
      have ha : (1 - p) ^ (F e₁ ∪ F e₂).card ≤ 1 := pow_le_one₀ h0 h1
      have hb : 0 ≤ (1 - p) ^ ((F e₁).card + (F e₂).card) := pow_nonneg h0 _
      linarith
  have hbad_count : ∀ e₁ ∈ I,
      ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ) ≤
        (K : ℝ) * β * D := by
    intro e₁ he₁
    have he₁E : e₁ ∈ E := hclean_sub (Finset.mem_filter.mp he₁).1
    have hsub : I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v)) ⊆
        (e₁.erase v).biUnion (fun u => incV E u ∩ incV E v) := by
      intro e₂ he₂
      rw [Finset.mem_filter] at he₂
      rcases not_disjoint_iff_exists.mp he₂.2 with ⟨u, hu₁, hu₂⟩
      have he₂m := Finset.mem_filter.mp he₂.1
      refine Finset.mem_biUnion.mpr ⟨u, hu₁, ?_⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hclean_sub he₂m.1, Finset.mem_of_mem_erase hu₂⟩,
         Finset.mem_filter.mpr ⟨hclean_sub he₂m.1, he₂m.2⟩⟩
    have h1 : ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ) ≤
        ∑ u ∈ e₁.erase v, ((incV E u ∩ incV E v).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ)
          ≤ ∑ _u ∈ e₁.erase v, (β * D) := by
            refine h1.trans (Finset.sum_le_sum fun u hu => ?_)
            rw [incV_inter_eq]
            exact hH.codeg_le u (hH.sub e₁ he₁E (Finset.mem_of_mem_erase hu)) v hv
              (Finset.ne_of_mem_erase hu)
      _ = ((e₁.erase v).card : ℝ) * (β * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (β * D) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← hH.unif e₁ he₁E]
        exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₁)
      _ = (K : ℝ) * β * D := by ring
  have hsum_le :
      ∑ e₁ ∈ I, ∑ e₂ ∈ I,
        ((1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card)) ≤
      ∑ e₁ ∈ I, ((I.card : ℝ) * ((K : ℝ) ^ 2 * β * ε) +
        ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ)) := by
    refine Finset.sum_le_sum fun e₁ he₁ => ?_
    have hpt : ∀ e₂ ∈ I,
        (1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card) ≤
          (K : ℝ) ^ 2 * β * ε + if ¬ Disjoint (e₁.erase v) (e₂.erase v) then 1 else 0 := by
      intro e₂ he₂
      have ht := hterm e₁ he₁ e₂ he₂
      by_cases h : Disjoint (e₁.erase v) (e₂.erase v)
      · simp only [h, ↓reduceIte, not_true_eq_false] at ht ⊢
        linarith
      · simp only [h, ↓reduceIte, not_false_eq_true] at ht ⊢
        linarith [show (0 : ℝ) ≤ (K : ℝ) ^ 2 * β * ε by positivity]
    calc
      ∑ e₂ ∈ I, ((1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card))
          ≤ ∑ e₂ ∈ I, ((K : ℝ) ^ 2 * β * ε +
              if ¬ Disjoint (e₁.erase v) (e₂.erase v) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hpt
      _ = (I.card : ℝ) * ((K : ℝ) ^ 2 * β * ε) +
            ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
  calc
    ∑ e₁ ∈ I, ∑ e₂ ∈ I,
        ((1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card))
        ≤ ∑ _e₁ ∈ I, (D * ((K : ℝ) ^ 2 * β * ε) + (K : ℝ) * β * D) := by
          refine hsum_le.trans (Finset.sum_le_sum fun e₁ he₁ => ?_)
          have h1 : (I.card : ℝ) * ((K : ℝ) ^ 2 * β * ε) ≤ D * ((K : ℝ) ^ 2 * β * ε) :=
            mul_le_mul_of_nonneg_right hI_le (by positivity)
          linarith [hbad_count e₁ he₁]
    _ = (I.card : ℝ) * (D * ((K : ℝ) ^ 2 * β * ε) + (K : ℝ) * β * D) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (D * ((K : ℝ) ^ 2 * β * ε) + (K : ℝ) * β * D) := by
      apply mul_le_mul_of_nonneg_right hI_le
      positivity
    _ ≤ 2 * (K : ℝ) ^ 2 * β * D ^ 2 := by
      have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
        have h1 : K ≤ K ^ 2 := by rw [sq]; exact Nat.le_mul_self K
        exact_mod_cast h1
      have h1 : D * (D * ((K : ℝ) ^ 2 * β * ε) + (K : ℝ) * β * D) =
          ((K : ℝ) ^ 2 * ε + (K : ℝ)) * (β * D ^ 2) := by ring
      have h2 : (K : ℝ) ^ 2 * ε + (K : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
        have : (K : ℝ) ^ 2 * ε ≤ (K : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ β * D ^ 2)
      have h4 : 2 * (K : ℝ) ^ 2 * (β * D ^ 2) = 2 * (K : ℝ) ^ 2 * β * D ^ 2 := by ring
      linarith

private lemma nibble_expect_bad_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def σ : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    (hD : 1 ≤ D) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hα : 0 < α_def) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let B : Finset (Finset α) → Finset α := fun N =>
      (V \ N.biUnion id).filter (fun v =>
        D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    ∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ) ≤
      (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ) := by
  intro p E_clean D' B
  have hDne : D ≠ 0 := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_le1 : ε ≤ 1 := by nlinarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hB_card : ∀ N, ((B N).card : ℝ) = ∑ v ∈ V, if v ∈ B N then (1 : ℝ) else 0 := by
    intro N
    rw [Finset.sum_boole]
    have hset : B N = V.filter (fun v => v ∈ B N) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · intro hv
        have hv' := Finset.mem_filter.mp hv
        exact ⟨(Finset.mem_sdiff.mp hv'.1).1, hv⟩
      · exact fun h => h.2
    exact congrArg (fun s : Finset α => (s.card : ℝ)) hset
  simp_rw [hB_card, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper_v : ∀ v ∈ V,
      ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0) ≤
        16 * (K : ℝ) ^ 2 * β / σ ^ 2 := by
    intro v hv
    let I := E_clean.filter (fun e => v ∈ e)
    let F : Finset α → Finset (Finset α) := fun e => incE E e \ incV E v
    let μ := ∑ e ∈ I, (1 - p) ^ (F e).card
    let Δ := (σ / 2) * D * Real.exp (-((K : ℝ) - 1) * ε)
    have hΔpos : 0 < Δ := by positivity
    have hμ_le : μ ≤ D' - Δ := by
      let cF := ((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β
      let ξ := (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε
      have hξ0 : 0 ≤ ξ := by positivity
      have hξ_half : ξ ≤ 1 / 2 := by linarith
      have hexp_ξ : Real.exp ξ ≤ 1 + σ / 2 := by
        have := exp_le_one_add_two_mul hξ0 hξ_half
        linarith
      have hterm_μ : ∀ e ∈ I, (1 - p) ^ (F e).card ≤ Real.exp (-cF * ε) := by
        intro e he
        have hem := Finset.mem_filter.mp he
        have hec := Finset.mem_filter.mp hem.1
        have hFge := nibble_card_F_ge hH hK (by linarith) hβ hec.1 hem.2 hec.2
        have hpow := one_sub_pow_le_exp hp1 (F e).card
        refine hpow.trans (Real.exp_le_exp.mpr ?_)
        have hmul : cF * ε ≤ ((F e).card : ℝ) * p := by
          calc
            cF * ε = (cF * D) * (ε / D) := by field_simp [hDne]
            _ ≤ ((F e).card : ℝ) * p := mul_le_mul_of_nonneg_right hFge hp0
        linarith
      have hI_le : (I.card : ℝ) ≤ D := by
        have hsub : I ⊆ incV E v := fun e he =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
            (Finset.mem_filter.mp he).2⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : (I.card : ℝ) ≤ (deg E v : ℝ)).trans
          (hH.deg_le v hv)
      have hμ1 : μ ≤ D * Real.exp (-cF * ε) := by
        calc
          μ ≤ ∑ _e ∈ I, Real.exp (-cF * ε) := Finset.sum_le_sum hterm_μ
          _ = (I.card : ℝ) * Real.exp (-cF * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D * Real.exp (-cF * ε) :=
            mul_le_mul_of_nonneg_right hI_le (Real.exp_pos _).le
      have hsplit : -cF * ε = -((K : ℝ) - 1) * ε + ξ := by dsimp only [cF, ξ]; ring
      rw [hsplit, Real.exp_add] at hμ1
      have hμ2 : D * (Real.exp (-((K : ℝ) - 1) * ε) * Real.exp ξ) ≤
          D * (Real.exp (-((K : ℝ) - 1) * ε) * (1 + σ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_left hexp_ξ (Real.exp_pos _).le
      have hEq : D * (Real.exp (-((K : ℝ) - 1) * ε) * (1 + σ / 2)) = D' - Δ := by
        dsimp only [D', Δ]; ring
      linarith
    have hpt : ∀ N ∈ E.powerset,
        (if v ∈ B N then (1 : ℝ) else 0) ≤
          (((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2 / Δ ^ 2 := by
      intro N hN
      have hNE : N ⊆ E := Finset.mem_powerset.mp hN
      split_ifs with hvB
      · have hvBm := Finset.mem_filter.mp hvB
        have hv_uncov : v ∈ V \ N.biUnion id := hvBm.1
        have hdeg_gt : D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ) :=
          hvBm.2
        have hfilt_eq : E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id) =
            I.filter (fun e => Disjoint (F e) N) := by
          ext e
          simp only [I, F, Finset.mem_filter]
          constructor
          · rintro ⟨hec, hve, hesub⟩
            refine ⟨⟨hec, hve⟩, ?_⟩
            rw [Finset.disjoint_left]
            intro f hf hfN
            have hfinc := (Finset.mem_sdiff.mp hf).1
            rcases not_disjoint_iff_exists.mp (Finset.mem_filter.mp hfinc).2 with ⟨u, hue, huf⟩
            have hu_uncov := hesub hue
            exact (Finset.mem_sdiff.mp hu_uncov).2 (Finset.mem_biUnion.mpr ⟨f, hfN, huf⟩)
          · rintro ⟨⟨hec, hve⟩, hdisj⟩
            refine ⟨hec, hve, ?_⟩
            have heE : e ∈ E := (Finset.mem_filter.mp hec).1
            intro u hue
            refine Finset.mem_sdiff.mpr ⟨hH.sub e heE hue, ?_⟩
            intro hu_cov
            rcases Finset.mem_biUnion.mp hu_cov with ⟨f, hfN, huf⟩
            by_cases hvf : v ∈ f
            · exact (Finset.mem_sdiff.mp hv_uncov).2 (Finset.mem_biUnion.mpr ⟨f, hfN, hvf⟩)
            · have hfF : f ∈ incE E e \ incV E v := by
                rw [Finset.mem_sdiff, incE, incV, Finset.mem_filter, Finset.mem_filter]
                exact ⟨⟨hNE hfN, not_disjoint_iff_exists.mpr ⟨u, hue, huf⟩⟩, fun h => hvf h.2⟩
              exact Finset.disjoint_left.mp hdisj hfF hfN
        rw [hfilt_eq] at hdeg_gt
        have hgap : Δ ≤ ((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ := by linarith
        rw [le_div_iff₀ (sq_pos_of_pos hΔpos), one_mul]
        nlinarith
      · positivity
    have hEclean_sub : E_clean ⊆ E := Finset.filter_subset _ E
    have hvar := nibble_var_Xv_le hH hEclean_sub hD hβ hε0 hε_le1 hv
    have hE_le :
        ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0) ≤
          (2 * (K : ℝ) ^ 2 * β * D ^ 2) / Δ ^ 2 := by
      calc
        ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0)
            ≤ ∑ N ∈ E.powerset, bernWeight E p N *
                ((((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2 / Δ ^ 2) :=
          Finset.sum_le_sum fun N hN =>
            mul_le_mul_of_nonneg_left (hpt N hN) (bernWeight_nonneg hp0 hp1)
        _ = (∑ N ∈ E.powerset, bernWeight E p N *
              (((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2) / Δ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun N _ => by ring
        _ ≤ (2 * (K : ℝ) ^ 2 * β * D ^ 2) / Δ ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg Δ)
    have hexp_bound : Real.exp (2 * ((K : ℝ) - 1) * ε) ≤ 2 := by
      have hx0 : 0 ≤ 2 * ((K : ℝ) - 1) * ε := by nlinarith
      have hx1 : 2 * ((K : ℝ) - 1) * ε ≤ 1 / 2 := by nlinarith
      linarith [exp_le_one_add_two_mul hx0 hx1]
    have hΔeq :
        (2 * (K : ℝ) ^ 2 * β * D ^ 2) / Δ ^ 2 =
          (8 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp (2 * ((K : ℝ) - 1) * ε) := by
      dsimp only [Δ]
      have hσne : σ ≠ 0 := by linarith
      have hesq : (Real.exp (-((K : ℝ) - 1) * ε)) ^ 2 = Real.exp (-(2 * ((K : ℝ) - 1) * ε)) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, mul_pow, hesq, Real.exp_neg]
      field_simp [hDne, hσne]
      ring
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0)
          ≤ (2 * (K : ℝ) ^ 2 * β * D ^ 2) / Δ ^ 2 := hE_le
      _ = (8 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp (2 * ((K : ℝ) - 1) * ε) := hΔeq
      _ ≤ (8 * (K : ℝ) ^ 2 * β / σ ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = 16 * (K : ℝ) ^ 2 * β / σ ^ 2 := by ring
  calc
    ∑ v ∈ V, ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0)
        ≤ ∑ _v ∈ V, (16 * (K : ℝ) ^ 2 * β / σ ^ 2) := Finset.sum_le_sum hper_v
    _ = (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Reusable hypergraph uncovered-vertex equivalence:
for any sub-family `N ⊆ E`, the uncovered vertices `V \ N.biUnion id` are precisely those
vertices `v ∈ V` whose incident edge set `incV E v` is disjoint from `N`. -/
private lemma sdiff_biUnion_eq_filter_disjoint_incV {α : Type*} [DecidableEq α]
    (V : Finset α) (E N : Finset (Finset α)) (hNE : N ⊆ E) :
    V \ N.biUnion id = V.filter (fun v => Disjoint (incV E v) N) := by
  ext v
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hv, hnot⟩
    refine ⟨hv, Finset.disjoint_left.mpr ?_⟩
    intro e he heN
    exact hnot ⟨e, heN, (Finset.mem_filter.mp he).2⟩
  · rintro ⟨hv, hdisj⟩
    refine ⟨hv, ?_⟩
    rintro ⟨e, heN, hve⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hNE heN, hve⟩) heN

/-- Reusable hypergraph surviving-edge equivalence:
for any `E_clean ⊆ E` and sub-family `N ⊆ E` of a hypergraph on `V`, an edge `e ∈ E_clean`
lies inside `V \ N.biUnion id` if and only if its incident edge set `incE E e` is disjoint
from `N`. -/
private lemma filter_subset_sdiff_biUnion_eq_disjoint_incE {α : Type*} [DecidableEq α]
    {V : Finset α} {E E_clean N : Finset (Finset α)}
    (hsub : ∀ e ∈ E, e ⊆ V) (hclean : E_clean ⊆ E) (hNE : N ⊆ E) :
    E_clean.filter (fun e => e ⊆ V \ N.biUnion id) =
      E_clean.filter (fun e => Disjoint (incE E e) N) := by
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hec, hesub⟩
    refine ⟨hec, ?_⟩
    rw [Finset.disjoint_left]
    intro f hf hfN
    rcases not_disjoint_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨u, hue, huf⟩
    exact (Finset.mem_sdiff.mp (hesub hue)).2 (Finset.mem_biUnion.mpr ⟨f, hfN, huf⟩)
  · rintro ⟨hec, hdisj⟩
    refine ⟨hec, ?_⟩
    have heE : e ∈ E := hclean hec
    intro u hue
    refine Finset.mem_sdiff.mpr ⟨hsub e heE hue, ?_⟩
    intro hu_cov
    rcases Finset.mem_biUnion.mp hu_cov with ⟨f, hfN, huf⟩
    have hfinc : f ∈ incE E e := Finset.mem_filter.mpr
      ⟨hNE hfN, not_disjoint_iff_exists.mpr ⟨u, hue, huf⟩⟩
    exact Finset.disjoint_left.mp hdisj hfinc hfN

/-- Reusable hypergraph degree-defect cleanup bound:
removing all edges incident to vertices with degree `< (1 - α_def) * D` from a `GoodHypergraph`
preserves at least `(1 - γ * (1 + K / α_def)) * D * |V| / K` clean edges. -/
private lemma nibble_clean_edges_lower_bound {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β α_def : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hD : 1 ≤ D) (hα : 0 < α_def) :
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    (1 - γ * (1 + (K : ℝ) / α_def)) * D * (V.card : ℝ) ≤
      (K : ℝ) * (E_clean.card : ℝ) := by
  intro E_clean
  let V_def := V.filter (fun u => (deg E u : ℝ) < (1 - α_def) * D)
  have hVdef_le : (V_def.card : ℝ) ≤ (γ / α_def) * (V.card : ℝ) := by
    have hsum_deg : (1 - γ) * D * (V.card : ℝ) ≤ ∑ v ∈ V, (deg E v : ℝ) := by
      have h : (∑ v ∈ V, (deg E v : ℝ)) = (K : ℝ) * (E.card : ℝ) := by
        exact_mod_cast sum_deg_eq hH.sub hH.unif
      linarith [hH.edge_ge]
    have h1 : α_def * D * (V_def.card : ℝ) ≤ ∑ u ∈ V_def, (D - (deg E u : ℝ)) := by
      calc
        α_def * D * (V_def.card : ℝ) = ∑ _u ∈ V_def, α_def * D := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ V_def, (D - (deg E u : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hlt := (Finset.mem_filter.mp hu).2
          have hring : (1 - α_def) * D = D - α_def * D := by ring
          linarith
    have h2 : ∑ u ∈ V_def, (D - (deg E u : ℝ)) ≤ ∑ u ∈ V, (D - (deg E u : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ V) ?_
      intro u hu _
      linarith [hH.deg_le u hu]
    have h3 : ∑ u ∈ V, (D - (deg E u : ℝ)) ≤ γ * D * (V.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hring : (1 - γ) * D * (V.card : ℝ) = (V.card : ℝ) * D - γ * D * (V.card : ℝ) := by ring
      linarith
    have hcomb : α_def * D * (V_def.card : ℝ) ≤ γ * D * (V.card : ℝ) :=
      h1.trans (h2.trans h3)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    have hcomb' : ((V_def.card : ℝ) * α_def) * D ≤ (γ * (V.card : ℝ)) * D := by
      have hL : ((V_def.card : ℝ) * α_def) * D = α_def * D * (V_def.card : ℝ) := by ring
      have hR : (γ * (V.card : ℝ)) * D = γ * D * (V.card : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_right hcomb' (by linarith)
  have hdirty_sub : E \ E_clean ⊆ V_def.biUnion (fun u => incV E u) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hnot : ¬ ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ) := fun hall =>
      he.2 (Finset.mem_filter.mpr ⟨he.1, hall⟩)
    push Not at hnot
    rcases hnot with ⟨u, hue, hudeg⟩
    exact Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hH.sub e he.1 hue, hudeg⟩, Finset.mem_filter.mpr ⟨he.1, hue⟩⟩
  have hdirty_card : ((E \ E_clean).card : ℝ) ≤ D * (V_def.card : ℝ) := by
    have h1 : ((E \ E_clean).card : ℝ) ≤ ∑ u ∈ V_def, (deg E u : ℝ) := by
      exact_mod_cast (Finset.card_le_card hdirty_sub).trans Finset.card_biUnion_le
    calc
      ((E \ E_clean).card : ℝ) ≤ ∑ _u ∈ V_def, D :=
        h1.trans (Finset.sum_le_sum fun u hu => hH.deg_le u (Finset.mem_filter.mp hu).1)
      _ = D * (V_def.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit : ((E \ E_clean).card : ℝ) + (E_clean.card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_of_subset (Finset.filter_subset _ E)
  have hdirty_bound : (K : ℝ) * ((E \ E_clean).card : ℝ) ≤ (K : ℝ) * (γ / α_def) * D * (V.card : ℝ) := by
    have h1 : ((E \ E_clean).card : ℝ) ≤ D * ((γ / α_def) * (V.card : ℝ)) :=
      hdirty_card.trans (mul_le_mul_of_nonneg_left hVdef_le (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    have hring : (K : ℝ) * (D * ((γ / α_def) * (V.card : ℝ))) =
        (K : ℝ) * (γ / α_def) * D * (V.card : ℝ) := by ring
    linarith
  have hring1 : (1 - γ * (1 + (K : ℝ) / α_def)) * D * (V.card : ℝ) =
      (1 - γ) * D * (V.card : ℝ) - (K : ℝ) * (γ / α_def) * D * (V.card : ℝ) := by ring
  have hKsplit : (K : ℝ) * ((E \ E_clean).card : ℝ) + (K : ℝ) * (E_clean.card : ℝ) =
      (K : ℝ) * (E.card : ℝ) := by
    rw [← mul_add, hsplit]
  linarith [hH.edge_ge]

private lemma nibble_expect_deficit_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def σ γ' : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    (hD : 1 ≤ D) (hγ0 : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hα : 0 < α_def) (hσ0 : 0 < σ) (hσ1 : σ ≤ γ' / 1000) (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1 / 4)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
    (hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000)
    (hD_err : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    (hB_err : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let B : Finset (Finset α) → Finset α := fun N =>
      (V \ N.biUnion id).filter (fun v =>
        D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    let V' : Finset (Finset α) → Finset α := fun N => (V \ N.biUnion id) \ B N
    let E' : Finset (Finset α) → Finset (Finset α) := fun N =>
      E_clean.filter (fun e => e ⊆ V' N)
    ∑ N ∈ E.powerset, bernWeight E p N * (D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ)) ≤
      (γ' / 200) * D' * (V.card : ℝ) := by
  intro p E_clean D' B V' E'
  have hDne : D ≠ 0 := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_half : ε ≤ 1 / 2 := by nlinarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hD'pos : 0 < D' := by positivity
  -- Step 1: Upper bound on E[|V'(N)|]
  have hEV' : ∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ) ≤
      Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) := by
    have hsub : ∀ N ∈ E.powerset, ((V' N).card : ℝ) ≤ ((V \ N.biUnion id).card : ℝ) := fun N _ => by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have huncov_eq : ∀ N ∈ E.powerset,
        V \ N.biUnion id = V.filter (fun v => Disjoint (incV E v) N) := fun N hN =>
      sdiff_biUnion_eq_filter_disjoint_incV V E N (Finset.mem_powerset.mp hN)
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ)
          ≤ ∑ N ∈ E.powerset, bernWeight E p N * ((V \ N.biUnion id).card : ℝ) :=
        Finset.sum_le_sum fun N hN =>
          mul_le_mul_of_nonneg_left (hsub N hN) (bernWeight_nonneg hp0 hp1)
      _ = ∑ N ∈ E.powerset, bernWeight E p N * ((V.filter (fun v => Disjoint (incV E v) N)).card : ℝ) :=
        Finset.sum_congr rfl fun N hN => by rw [huncov_eq N hN]
      _ = ∑ v ∈ V, (1 - p) ^ deg E v :=
        sum_bernWeight_card_disjoint E V (incV E) p (fun v _ => Finset.filter_subset _ E)
      _ ≤ Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) :=
        (nibble_expect_uncov_bounds hH hD hε0 hε_half).2
  -- Step 2: Lower bound on K * |E_clean| via `nibble_clean_edges_lower_bound`
  have hEclean : (1 - γ * (1 + (K : ℝ) / α_def)) * D * (V.card : ℝ) ≤
      (K : ℝ) * (E_clean.card : ℝ) :=
    nibble_clean_edges_lower_bound hH hD hα
  -- Step 3: Lower bound on E[K * |E'_raw(N)|]
  let E_raw : Finset (Finset α) → Finset (Finset α) := fun N =>
    E_clean.filter (fun e => e ⊆ V \ N.biUnion id)
  have hEraw : (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) := by
    have hraw_eq : ∀ N ∈ E.powerset,
        E_raw N = E_clean.filter (fun e => Disjoint (incE E e) N) := fun N hN =>
      filter_subset_sdiff_biUnion_eq_disjoint_incE hH.sub (Finset.filter_subset _ E)
        (Finset.mem_powerset.mp hN)
    have hsum_raw :
        ∑ N ∈ E.powerset, bernWeight E p N * ((E_raw N).card : ℝ) =
          ∑ e ∈ E_clean, (1 - p) ^ (incE E e).card := by
      calc
        ∑ N ∈ E.powerset, bernWeight E p N * ((E_raw N).card : ℝ)
            = ∑ N ∈ E.powerset,
                bernWeight E p N * ((E_clean.filter (fun e => Disjoint (incE E e) N)).card : ℝ) :=
          Finset.sum_congr rfl fun N hN => by rw [hraw_eq N hN]
        _ = ∑ e ∈ E_clean, (1 - p) ^ (incE E e).card :=
          sum_bernWeight_card_disjoint E E_clean (incE E) p (fun e _ => Finset.filter_subset _ E)
    have hpt_raw : ∀ e ∈ E_clean,
        Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D) ≤ (1 - p) ^ (incE E e).card := by
      intro e hec
      have heE : e ∈ E := (Finset.mem_filter.mp hec).1
      have hinc : ((incE E e).card : ℝ) ≤ (K : ℝ) * D := card_incE_le hH heE
      have h1 := exp_neg_mul_one_sub_le_one_sub_pow hp0 hp1 (incE E e).card
      have hexp_le : Real.exp (-(K : ℝ) * ε) ≤ Real.exp (-((incE E e).card : ℝ) * p) := by
        apply Real.exp_le_exp.mpr
        have hmul : ((incE E e).card : ℝ) * p ≤ (K : ℝ) * ε := by
          calc
            ((incE E e).card : ℝ) * (ε / D) ≤ ((K : ℝ) * D) * (ε / D) :=
              mul_le_mul_of_nonneg_right hinc hp0
            _ = (K : ℝ) * ε := by field_simp [hDne]
        linarith
      have hfac_le : 1 - (K : ℝ) * ε ^ 2 / D ≤ 1 - ((incE E e).card : ℝ) * p ^ 2 := by
        have hmul : ((incE E e).card : ℝ) * p ^ 2 ≤ (K : ℝ) * ε ^ 2 / D := by
          calc
            ((incE E e).card : ℝ) * (ε / D) ^ 2 ≤ ((K : ℝ) * D) * (ε / D) ^ 2 :=
              mul_le_mul_of_nonneg_right hinc (sq_nonneg p)
            _ = (K : ℝ) * ε ^ 2 / D := by field_simp [hDne]
        linarith
      have hfac0 : 0 ≤ 1 - (K : ℝ) * ε ^ 2 / D := by linarith
      calc
        Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D)
            ≤ Real.exp (-((incE E e).card : ℝ) * p) * (1 - (K : ℝ) * ε ^ 2 / D) :=
          mul_le_mul_of_nonneg_right hexp_le hfac0
        _ ≤ Real.exp (-((incE E e).card : ℝ) * p) * (1 - ((incE E e).card : ℝ) * p ^ 2) :=
          mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le
        _ ≤ (1 - p) ^ (incE E e).card := h1
    have hsum_ge :
        (E_clean.card : ℝ) * (Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D)) ≤
          ∑ e ∈ E_clean, (1 - p) ^ (incE E e).card := by
      calc
        (E_clean.card : ℝ) * (Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D))
            = ∑ _e ∈ E_clean, Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ E_clean, (1 - p) ^ (incE E e).card := Finset.sum_le_sum hpt_raw
    have hprod_ge : (1 - 2 * γ' / 1000) ≤
        (1 - γ * (1 + (K : ℝ) / α_def)) * (1 - (K : ℝ) * ε ^ 2 / D) := by
      have ha : 0 ≤ γ * (1 + (K : ℝ) / α_def) := by positivity
      have hb : 0 ≤ (K : ℝ) * ε ^ 2 / D := by positivity
      nlinarith
    have hLHS_eq :
        ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) =
          (K : ℝ) * ∑ N ∈ E.powerset, bernWeight E p N * ((E_raw N).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => by ring
    rw [hLHS_eq, hsum_raw]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hexp0 : 0 ≤ Real.exp (-(K : ℝ) * ε) := (Real.exp_pos _).le
    have hfac0 : 0 ≤ 1 - (K : ℝ) * ε ^ 2 / D := by linarith
    calc
      (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)
          = (1 - 2 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) := by ring
      _ ≤ ((1 - γ * (1 + (K : ℝ) / α_def)) * (1 - (K : ℝ) * ε ^ 2 / D)) *
            (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod_ge (by positivity)
      _ = ((1 - γ * (1 + (K : ℝ) / α_def)) * D * (V.card : ℝ)) *
            (Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D)) := by ring
      _ ≤ ((K : ℝ) * (E_clean.card : ℝ)) *
            (Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D)) :=
        mul_le_mul_of_nonneg_right hEclean (mul_nonneg hexp0 hfac0)
      _ = (K : ℝ) * ((E_clean.card : ℝ) *
            (Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D))) := by ring
      _ ≤ (K : ℝ) * ∑ e ∈ E_clean, (1 - p) ^ (incE E e).card :=
        mul_le_mul_of_nonneg_left hsum_ge hK0
  -- Step 4: Edges lost to B(N)
  have hloss : ∀ N, ((E_raw N).card : ℝ) - D * ((B N).card : ℝ) ≤ ((E' N).card : ℝ) := by
    intro N
    have hsub_E' : E' N ⊆ E_raw N := by
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨he.1, he.2.trans Finset.sdiff_subset⟩
    have hdiff_sub : E_raw N \ E' N ⊆ (B N).biUnion (fun v => incV E v) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hm := Finset.mem_filter.mp he.1
      have hnot : ¬ e ⊆ V' N := fun h => he.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
      rw [not_subset_iff_exists] at hnot
      rcases hnot with ⟨v, hve, hvnot⟩
      have hv_uncov : v ∈ V \ N.biUnion id := hm.2 hve
      have hvB : v ∈ B N := by
        by_contra h
        exact hvnot (Finset.mem_sdiff.mpr ⟨hv_uncov, h⟩)
      exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hve⟩⟩
    have hdiff_le : ((E_raw N \ E' N).card : ℝ) ≤ D * ((B N).card : ℝ) := by
      have h1 : ((E_raw N \ E' N).card : ℝ) ≤ ∑ v ∈ B N, (deg E v : ℝ) := by
        exact_mod_cast (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
      calc
        ((E_raw N \ E' N).card : ℝ) ≤ ∑ _v ∈ B N, D :=
          h1.trans (Finset.sum_le_sum fun v hv => hH.deg_le v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)
        _ = D * ((B N).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit : ((E_raw N \ E' N).card : ℝ) + ((E' N).card : ℝ) = ((E_raw N).card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_of_subset hsub_E'
    linarith
  have hEB : ∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ) ≤
      (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ) :=
    nibble_expect_bad_le hH hK hD hβ hε0 hε1 hα hσ0 (by linarith) hξ
  have hEE' :
      (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
        ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) := by
    have hpt : ∀ N ∈ E.powerset,
        bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) -
          (K : ℝ) * D * (bernWeight E p N * ((B N).card : ℝ)) ≤
        bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) := by
      intro N _
      have h1 := hloss N
      have hw : 0 ≤ bernWeight E p N := bernWeight_nonneg hp0 hp1
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1' : (K : ℝ) * (((E_raw N).card : ℝ) - D * ((B N).card : ℝ)) ≤
          (K : ℝ) * ((E' N).card : ℝ) := mul_le_mul_of_nonneg_left h1 hK0
      have h2' := mul_le_mul_of_nonneg_left h1' hw
      have hring : bernWeight E p N * ((K : ℝ) * (((E_raw N).card : ℝ) - D * ((B N).card : ℝ))) =
          bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) -
            (K : ℝ) * D * (bernWeight E p N * ((B N).card : ℝ)) := by ring
      linarith
    have hsum1 :
        (∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ))) -
          (K : ℝ) * D * (∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ)) ≤
        ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hpt
    have hexpK : Real.exp ((K : ℝ) * ε) ≤ 2 := by
      have := exp_le_one_add_two_mul (by positivity : 0 ≤ (K : ℝ) * ε) (by linarith)
      linarith
    have hBterm :
        (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) ≤
          (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by
      have h1 : (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp ((K : ℝ) * ε) ≤ γ' / 1000 := by
        calc
          (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp ((K : ℝ) * ε)
              ≤ (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left hexpK (by positivity)
          _ = 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) := by ring
          _ ≤ γ' / 1000 := hB_err
      have hmul := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ))
      have hecancel : Real.exp ((K : ℝ) * ε) * Real.exp (-(K : ℝ) * ε) = 1 := by
        rw [← Real.exp_add, show (K : ℝ) * ε + -(K : ℝ) * ε = 0 by ring, Real.exp_zero]
      have hlhs :
          (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp ((K : ℝ) * ε) *
            (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) =
          (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) := by
        calc
          (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * Real.exp ((K : ℝ) * ε) *
              (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ))
              = (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) *
                  (Real.exp ((K : ℝ) * ε) * Real.exp (-(K : ℝ) * ε)) := by ring
          _ = (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) := by
            rw [hecancel, mul_one]
      have hrhs : (γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) =
          (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by ring
      linarith
    have hKD0 : 0 ≤ (K : ℝ) * D := by positivity
    have hEBmul := mul_le_mul_of_nonneg_left hEB hKD0
    have hring : (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) -
        (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) =
        (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by ring
    linarith
  -- Step 5: Combine upper bound on E[D' * |V'|] and lower bound on E[K * |E'|]
  have hD'EV' :
      D' * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ)) ≤
        (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by
    have heq : D' * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ)) =
        ((1 + σ) * (1 + 2 * ε * γ)) * (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) := by
      dsimp only [D']
      have : Real.exp (-((K : ℝ) - 1) * ε) * Real.exp (-ε) = Real.exp (-(K : ℝ) * ε) := by
        rw [← Real.exp_add]; ring_nf
      calc
        (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ))
            = (1 + σ) * (1 + 2 * ε * γ) * (D * (Real.exp (-((K : ℝ) - 1) * ε) * Real.exp (-ε)) * (V.card : ℝ)) := by ring
        _ = (1 + σ) * (1 + 2 * ε * γ) * (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) := by rw [this]
    rw [heq]
    have hcoeff : (1 + σ) * (1 + 2 * ε * γ) ≤ 1 + 2 * γ' / 1000 := by
      have hring : (1 + σ) * (1 + 2 * ε * γ) = 1 + σ + 2 * ε * γ * (1 + σ) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ))
    have hrhs : (1 + 2 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ)) =
        (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by ring
    linarith
  have hDexp_le_D' : D * Real.exp (-(K : ℝ) * ε) ≤ D' := by
    dsimp only [D']
    have h1 : Real.exp (-(K : ℝ) * ε) ≤ Real.exp (-((K : ℝ) - 1) * ε) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : D * Real.exp (-((K : ℝ) - 1) * ε) ≤ (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) := by
      have h3 : 1 * (D * Real.exp (-((K : ℝ) - 1) * ε)) ≤ (1 + σ) * (D * Real.exp (-((K : ℝ) - 1) * ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc
      D * Real.exp (-(K : ℝ) * ε) ≤ D * Real.exp (-((K : ℝ) - 1) * ε) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) := h2
  have hsplit_sum :
      ∑ N ∈ E.powerset, bernWeight E p N * (D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ)) =
        D' * (∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ)) -
          (∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ))) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun N _ => by ring
  rw [hsplit_sum]
  have hD'mul : D' * (∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ)) ≤
      D' * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hEV' hD'pos.le
  have h5 : (5 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) * (V.card : ℝ) ≤
      (γ' / 200) * D' * (V.card : ℝ) := by
    have : 5 * γ' / 1000 = γ' / 200 := by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hDexp_le_D' (by positivity : 0 ≤ γ' / 200)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) V.card)
    linarith
  have hdiff_ring :
      (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) -
        (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) =
      (5 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) * (V.card : ℝ) := by ring
  linarith

/-! #### Main 1-Step Rödl Nibble Theorem -/

set_option maxHeartbeats 800000 in
private lemma rodl_nibble_step_core {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ}
    {ε σ α_def γ β γ' β' D'_min D : ℝ}
    (hK : 2 ≤ K) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1 / 4) (hβ'0 : 0 < β')
    (hσ0 : 0 < σ) (hσ_le : σ ≤ γ' / 1000) (hα0 : 0 < α_def)
    (hγ0 : 0 < γ) (hγ_16 : γ ≤ 1 / 16)
    (hβ0 : 0 < β) (hβ_le1 : β ≤ β' / 2) (hβ_le5 : β ≤ ε ^ 2 / 9600)
    (hD1 : 1 ≤ D) (hD2D' : 2 * D'_min ≤ D)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
    (hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000)
    (hDerr : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    (hB_err1 : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 ≤ (K : ℝ) * ε ^ 2 / 50)
    (hB_err2 : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000)
    (hV : V.Nonempty) (hH : GoodHypergraph V E K D γ β) :
    ∃ (M : Finset (Finset α)) (V' : Finset α) (E' : Finset (Finset α)) (D' : ℝ),
      IsMatching E M ∧
      V' ⊆ V ∧ E' ⊆ E ∧
      (∀ e ∈ M, Disjoint e V') ∧
      D'_min ≤ D' ∧
      GoodHypergraph V' E' K D' γ' β' ∧
      (V'.card : ℝ) ≤ (1 - ε / 2) * (V.card : ℝ) ∧
      (V.card : ℝ) - (V'.card : ℝ) - (K : ℝ) * (M.card : ℝ) ≤
        5 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_le : ε ≤ 1 / 16 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  let p := ε / D
  have hp0 : 0 ≤ p := div_nonneg hε0.le (by linarith)
  have hp1 : p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
  let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
  have hD'pos : 0 < D' := mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)
  have hD'_ge_half : D / 2 ≤ D' := by
    dsimp only [D']
    have hexp : Real.exp (((K : ℝ) - 1) * ε) ≤ 2 := by
      have := exp_le_one_add_two_mul (by nlinarith : 0 ≤ ((K : ℝ) - 1) * ε) (by nlinarith)
      linarith
    have hinv : 1 / 2 ≤ Real.exp (-((K : ℝ) - 1) * ε) := by
      rw [show -((K : ℝ) - 1) * ε = -(((K : ℝ) - 1) * ε) by ring, Real.exp_neg, ← one_div]
      have hpos : 0 < Real.exp (((K : ℝ) - 1) * ε) := Real.exp_pos _
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    calc
      D / 2 = 1 * D * (1 / 2) := by ring
      _ ≤ (1 + σ) * D * (1 / 2) := by nlinarith
      _ ≤ (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith) (by linarith))
  let B : Finset (Finset α) → Finset α := fun N =>
    (V \ N.biUnion id).filter (fun v =>
      D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
  let V' : Finset (Finset α) → Finset α := fun N => (V \ N.biUnion id) \ B N
  let E' : Finset (Finset α) → Finset (Finset α) := fun N =>
    E_clean.filter (fun e => e ⊆ V' N)
  let μV := ∑ v ∈ V, (1 - p) ^ deg E v
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hden1_pos : 0 < ((ε / 8) * (V.card : ℝ)) ^ 2 :=
    sq_pos_of_pos (mul_pos (by linarith) hVpos)
  have hden2_pos : 0 < 4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hKpos) (sq_pos_of_pos hε0)) hVpos
  have hden3_pos : 0 < (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos hKpos (sq_pos_of_pos hε0)) hVpos
  have hden4_pos : 0 < (γ' / 2) * D' * (V.card : ℝ) :=
    mul_pos (mul_pos (by linarith) hD'pos) hVpos
  -- Define the 4 nonnegative normalized badness functions
  let f1 : Finset (Finset α) → ℝ := fun N =>
    (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 / ((ε / 8) * (V.card : ℝ)) ^ 2
  let f2 : Finset (Finset α) → ℝ := fun N =>
    ((K : ℝ) * ((N \ isoMatching E N).card : ℝ)) / (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ))
  let f3 : Finset (Finset α) → ℝ := fun N =>
    ((B N).card : ℝ) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ))
  let f4 : Finset (Finset α) → ℝ := fun N =>
    (D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ)) / ((γ' / 2) * D' * (V.card : ℝ))
  -- Deterministic nonnegativity of f1, f2, f3, f4 (and degree bound on V')
  have hdeg_V' : ∀ N, ∀ v ∈ V' N, (deg (E' N) v : ℝ) ≤ D' := by
    intro N v hv
    have hvm := Finset.mem_sdiff.mp hv
    have hnotB : ¬ D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ) :=
      fun h => hvm.2 (Finset.mem_filter.mpr ⟨hvm.1, h⟩)
    push Not at hnotB
    have hsub : incV (E' N) v ⊆ E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id) := by
      intro e he
      rw [incV, Finset.mem_filter] at he
      have hem := Finset.mem_filter.mp he.1
      exact Finset.mem_filter.mpr ⟨hem.1, he.2, hem.2.trans Finset.sdiff_subset⟩
    exact (by exact_mod_cast Finset.card_le_card hsub :
      (deg (E' N) v : ℝ) ≤ ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ)).trans hnotB
  have hf1_nn : ∀ N, 0 ≤ f1 N := fun _ => div_nonneg (sq_nonneg _) hden1_pos.le
  have hf2_nn : ∀ N, 0 ≤ f2 N := fun _ =>
    div_nonneg (mul_nonneg hKpos.le (Nat.cast_nonneg _)) hden2_pos.le
  have hf3_nn : ∀ N, 0 ≤ f3 N := fun _ => div_nonneg (Nat.cast_nonneg _) hden3_pos.le
  have hf4_nn : ∀ N, 0 ≤ f4 N := by
    intro N
    dsimp only [f4]
    apply div_nonneg _ hden4_pos.le
    have hE'sub : ∀ e ∈ E' N, e ⊆ V' N := fun e he => (Finset.mem_filter.mp he).2
    have hE'unif : ∀ e ∈ E' N, e.card = K := fun e he =>
      hH.unif e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hsum : (K : ℝ) * ((E' N).card : ℝ) = ∑ v ∈ V' N, (deg (E' N) v : ℝ) := by
      exact_mod_cast (sum_deg_eq hE'sub hE'unif).symm
    have hle : ∑ v ∈ V' N, (deg (E' N) v : ℝ) ≤ ∑ _v ∈ V' N, D' :=
      Finset.sum_le_sum fun v hv => hdeg_V' N v hv
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hle
    linarith
  -- Expectation bounds on f1, f2, f3, f4
  have hEf1 : ∑ N ∈ E.powerset, bernWeight E p N * f1 N ≤ 1 / 50 := by
    have hvar := nibble_var_uncov_le hH hK hV hD1 (by linarith) hβ0.le hε0 (by linarith)
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * f1 N
          = (∑ N ∈ E.powerset, bernWeight E p N * (((V \ N.biUnion id).card : ℝ) - μV) ^ 2) /
              ((ε / 8) * (V.card : ℝ)) ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun N _ => by dsimp only [f1]; ring
      _ ≤ (3 * β * (V.card : ℝ) ^ 2) / ((ε / 8) * (V.card : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hvar hden1_pos.le
      _ = 192 * β / ε ^ 2 := by
        rw [mul_pow, div_pow]
        field_simp [hVpos.ne', hε0.ne']
        norm_num
      _ ≤ 1 / 50 := by
        have h1 : 192 * β ≤ 192 * (ε ^ 2 / 9600) := by linarith
        rw [div_le_iff₀ (sq_pos_of_pos hε0)]
        linarith
  have hEf2 : ∑ N ∈ E.powerset, bernWeight E p N * f2 N ≤ 1 / 4 := by
    have hw := nibble_expect_waste_matching hH hD1 hε0 (by linarith)
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * f2 N
          = (∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((N \ isoMatching E N).card : ℝ))) /
              (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun N _ => by dsimp only [f2]; ring
      _ ≤ ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) / (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        div_le_div_of_nonneg_right hw hden2_pos.le
      _ = 1 / 4 := by field_simp [hKpos.ne', hε0.ne', hVpos.ne']
  have hEf3 : ∑ N ∈ E.powerset, bernWeight E p N * f3 N ≤ 1 / 50 := by
    have hB := nibble_expect_bad_le hH hK hD1 hβ0.le hε0 hε1 hα0 hσ0 (by linarith) hξ
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * f3 N
          = (∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ)) /
              ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun N _ => by dsimp only [f3]; ring
      _ ≤ ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        div_le_div_of_nonneg_right hB hden3_pos.le
      _ ≤ (((K : ℝ) * ε ^ 2 / 50) * (V.card : ℝ)) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB_err1 hVpos.le) hden3_pos.le
      _ = 1 / 50 := by field_simp [hKpos.ne', hε0.ne', hVpos.ne']
  have hEf4 : ∑ N ∈ E.powerset, bernWeight E p N * f4 N ≤ 1 / 100 := by
    have hdef := nibble_expect_deficit_le hH hK hD1 hγ0.le hβ0.le hε0 hε1 hα0 hσ0
      hσ_le hγ'0 hγ'1 hγ_clean hγ_uncov hDerr hξ hB_err2
    calc
      ∑ N ∈ E.powerset, bernWeight E p N * f4 N
          = (∑ N ∈ E.powerset, bernWeight E p N *
              (D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ))) /
              ((γ' / 2) * D' * (V.card : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun N _ => by dsimp only [f4]; ring
      _ ≤ ((γ' / 200) * D' * (V.card : ℝ)) / ((γ' / 2) * D' * (V.card : ℝ)) :=
        div_le_div_of_nonneg_right hdef hden4_pos.le
      _ = 1 / 100 := by
        field_simp [hγ'0.ne', hD'pos.ne', hVpos.ne']
        norm_num
  -- Combine via probabilistic method
  have hEtotal : ∑ N ∈ E.powerset, bernWeight E p N * (f1 N + f2 N + f3 N + f4 N) < 1 := by
    have hsplit :
        ∑ N ∈ E.powerset, bernWeight E p N * (f1 N + f2 N + f3 N + f4 N) =
          (∑ N ∈ E.powerset, bernWeight E p N * f1 N) +
          (∑ N ∈ E.powerset, bernWeight E p N * f2 N) +
          (∑ N ∈ E.powerset, bernWeight E p N * f3 N) +
          (∑ N ∈ E.powerset, bernWeight E p N * f4 N) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    linarith
  rcases exists_lt_of_sum_bernWeight_lt E p hp0 hp1 (fun N => f1 N + f2 N + f3 N + f4 N) 1 hEtotal with
    ⟨N, hNpow, hΦ⟩
  have hNE : N ⊆ E := Finset.mem_powerset.mp hNpow
  have hf1_lt : f1 N < 1 := by linarith [hf2_nn N, hf3_nn N, hf4_nn N]
  have hf2_lt : f2 N < 1 := by linarith [hf1_nn N, hf3_nn N, hf4_nn N]
  have hf3_lt : f3 N < 1 := by linarith [hf1_nn N, hf2_nn N, hf4_nn N]
  have hf4_lt : f4 N < 1 := by linarith [hf1_nn N, hf2_nn N, hf3_nn N]
  -- Extract consequences of f1, f2, f3, f4 < 1
  have hμ_bounds := nibble_expect_uncov_bounds hH hD1 hε0 (by linarith)
  have huncov_diff : |((V \ N.biUnion id).card : ℝ) - μV| ≤ (ε / 8) * (V.card : ℝ) := by
    dsimp only [f1] at hf1_lt
    rw [div_lt_one hden1_pos] at hf1_lt
    have hsq : (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 ≤ ((ε / 8) * (V.card : ℝ)) ^ 2 := hf1_lt.le
    rw [← sq_abs] at hsq
    have hpos : 0 ≤ (ε / 8) * (V.card : ℝ) := mul_nonneg (by linarith) hVpos.le
    exact (sq_le_sq₀ (abs_nonneg _) hpos).mp hsq
  have huncov_ub : ((V \ N.biUnion id).card : ℝ) ≤ (1 - ε / 2) * (V.card : ℝ) := by
    have hexp_ε := exp_neg_le_one_sub_three_quarters hε0.le (by linarith)
    have hμ_ub : μV ≤ (1 - 5 * ε / 8) * (V.card : ℝ) := by
      have h1 : Real.exp (-ε) * (1 + 2 * ε * γ) ≤ (1 - 3 * ε / 4) * (1 + ε / 8) := by
        have h2γ : 2 * ε * γ ≤ ε / 8 := by
          have := mul_le_mul_of_nonneg_left hγ_16 (show (0 : ℝ) ≤ 2 * ε by linarith)
          linarith
        have hnn : 0 ≤ 1 + 2 * ε * γ := by
          have : 0 ≤ 2 * ε * γ := mul_nonneg (by linarith) hγ0.le
          linarith
        exact mul_le_mul hexp_ε (by linarith) hnn (by linarith)
      have h2 : (1 - 3 * ε / 4) * (1 + ε / 8) ≤ 1 - 5 * ε / 8 := by
        have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
        have hr : (1 - 5 * ε / 8) - (1 - 3 * ε / 4) * (1 + ε / 8) = 3 * ε ^ 2 / 32 := by ring
        linarith
      have h3 : Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) ≤ (1 - 5 * ε / 8) * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hVpos.le
      exact hμ_bounds.2.trans h3
    have hring : (1 - 5 * ε / 8) * (V.card : ℝ) + (ε / 8) * (V.card : ℝ) =
        (1 - ε / 2) * (V.card : ℝ) := by ring
    linarith [(abs_le.mp huncov_diff).2]
  have huncov_lb : (3 / 4) * (V.card : ℝ) ≤ ((V \ N.biUnion id).card : ℝ) := by
    have h1 := (abs_le.mp huncov_diff).1
    have hring : (1 - ε) * (V.card : ℝ) - (ε / 8) * (V.card : ℝ) =
        (1 - 9 * ε / 8) * (V.card : ℝ) := by ring
    have h2 : (3 / 4) * (V.card : ℝ) ≤ (1 - 9 * ε / 8) * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hVpos.le
    linarith [hμ_bounds.1]
  have hB_ub : ((B N).card : ℝ) ≤ (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
    dsimp only [f3] at hf3_lt
    rw [div_lt_one hden3_pos] at hf3_lt
    exact hf3_lt.le
  have hV'_lb : (1 / 2) * (V.card : ℝ) ≤ ((V' N).card : ℝ) := by
    have hsubB : B N ⊆ V \ N.biUnion id := Finset.filter_subset _ _
    have hsplit : ((V' N).card : ℝ) + ((B N).card : ℝ) = ((V \ N.biUnion id).card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_of_subset hsubB
    have hKε2 : (K : ℝ) * ε ^ 2 ≤ 1 / 4 := by
      have h1 : (K : ℝ) * ε ^ 2 = ((K : ℝ) * ε) * ε := by ring
      have h2 := mul_le_mul hε1 hε_le hε0.le (by norm_num)
      linarith
    have hB_quarter : ((B N).card : ℝ) ≤ (1 / 4) * (V.card : ℝ) :=
      hB_ub.trans (mul_le_mul_of_nonneg_right hKε2 hVpos.le)
    linarith
  have hV'_ub : ((V' N).card : ℝ) ≤ (1 - ε / 2) * (V.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset :
      ((V' N).card : ℝ) ≤ ((V \ N.biUnion id).card : ℝ)).trans huncov_ub
  have hE'_ge : (1 - γ') * D' * ((V' N).card : ℝ) ≤ (K : ℝ) * ((E' N).card : ℝ) := by
    dsimp only [f4] at hf4_lt
    rw [div_lt_one hden4_pos] at hf4_lt
    have hstep : (γ' / 2) * D' * (V.card : ℝ) ≤ γ' * D' * ((V' N).card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hV'_lb (mul_nonneg hγ'0.le hD'pos.le)
      have hring : γ' * D' * ((1 / 2) * (V.card : ℝ)) = (γ' / 2) * D' * (V.card : ℝ) := by ring
      linarith
    have hring2 : (1 - γ') * D' * ((V' N).card : ℝ) =
        D' * ((V' N).card : ℝ) - γ' * D' * ((V' N).card : ℝ) := by ring
    linarith
  have hwaste_M : (K : ℝ) * ((N \ isoMatching E N).card : ℝ) ≤
      4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
    dsimp only [f2] at hf2_lt
    rw [div_lt_one hden2_pos] at hf2_lt
    exact hf2_lt.le
  have hwaste_total :
      (V.card : ℝ) - ((V' N).card : ℝ) - (K : ℝ) * ((isoMatching E N).card : ℝ) ≤
        5 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
    have hV'_sub : V' N ⊆ V := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hdiff_sub : V \ V' N ⊆ N.biUnion id ∪ B N := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      by_cases hcov : v ∈ N.biUnion id
      · exact Finset.mem_union_left _ hcov
      · refine Finset.mem_union_right _ ?_
        by_contra hnotB
        exact hv.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hcov⟩, hnotB⟩)
    have hN_split : N.biUnion id = (isoMatching E N).biUnion id ∪ (N \ isoMatching E N).biUnion id := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, id_eq]
      constructor
      · rintro ⟨e, heN, hve⟩
        by_cases heM : e ∈ isoMatching E N
        · exact Or.inl ⟨e, heM, hve⟩
        · exact Or.inr ⟨e, ⟨heN, heM⟩, hve⟩
      · rintro (⟨e, heM, hve⟩ | ⟨e, ⟨heN, _⟩, hve⟩)
        · exact ⟨e, (Finset.filter_subset _ N) heM, hve⟩
        · exact ⟨e, heN, hve⟩
    have hcard_M : ((isoMatching E N).biUnion id).card ≤ K * (isoMatching E N).card := by
      refine Finset.card_biUnion_le.trans ?_
      have hconst : ∀ e ∈ isoMatching E N, e.card = K := fun e he =>
        hH.unif e (hNE ((Finset.filter_subset _ N) he))
      dsimp only [id]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_NM : ((N \ isoMatching E N).biUnion id).card ≤ K * (N \ isoMatching E N).card := by
      refine Finset.card_biUnion_le.trans ?_
      have hconst : ∀ e ∈ N \ isoMatching E N, e.card = K := fun e he =>
        hH.unif e (hNE (Finset.mem_sdiff.mp he).1)
      dsimp only [id]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_diff : (V \ V' N).card ≤
        K * (isoMatching E N).card + K * (N \ isoMatching E N).card + (B N).card := by
      calc
        (V \ V' N).card ≤ (N.biUnion id ∪ B N).card := Finset.card_le_card hdiff_sub
        _ ≤ (N.biUnion id).card + (B N).card := Finset.card_union_le _ _
        _ ≤ ((isoMatching E N).biUnion id).card + ((N \ isoMatching E N).biUnion id).card + (B N).card := by
          rw [hN_split]
          linarith [Finset.card_union_le ((isoMatching E N).biUnion id) ((N \ isoMatching E N).biUnion id)]
        _ ≤ K * (isoMatching E N).card + K * (N \ isoMatching E N).card + (B N).card := by omega
    have hcard_split : ((V \ V' N).card : ℝ) + ((V' N).card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_of_subset hV'_sub
    have hcard_diff_r : ((V \ V' N).card : ℝ) ≤
        (K : ℝ) * ((isoMatching E N).card : ℝ) + (K : ℝ) * ((N \ isoMatching E N).card : ℝ) + ((B N).card : ℝ) := by
      exact_mod_cast hcard_diff
    linarith
  -- Package everything cleanly
  refine ⟨isoMatching E N, V' N, E' N, D', isoMatching_isMatching hNE,
    Finset.sdiff_subset.trans Finset.sdiff_subset,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_, hV'_ub, hwaste_total⟩
  · intro e he
    rw [Finset.disjoint_left]
    intro v hve hvV'
    have hv_uncov := (Finset.mem_sdiff.mp hvV').1
    exact (Finset.mem_sdiff.mp hv_uncov).2
      (Finset.mem_biUnion.mpr ⟨e, (Finset.filter_subset _ N) he, hve⟩)
  · linarith
  · refine ⟨fun e he => (Finset.mem_filter.mp he).2,
      fun e he => hH.unif e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
      hdeg_V' N, ?_, hE'_ge⟩
    intro u hu v hv huv
    have hE'subE : E' N ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcd_le : (codeg (E' N) u v : ℝ) ≤ (codeg E u v : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hE'subE)
    have huV : u ∈ V := (Finset.sdiff_subset.trans Finset.sdiff_subset) hu
    have hvV : v ∈ V := (Finset.sdiff_subset.trans Finset.sdiff_subset) hv
    have h1 := hcd_le.trans (hH.codeg_le u huV v hvV huv)
    have h2 : β * D ≤ β' * D' := by
      calc
        β * D ≤ (β' / 2) * D := mul_le_mul_of_nonneg_right hβ_le1 (by linarith)
        _ = β' * (D / 2) := by ring
        _ ≤ β' * D' := mul_le_mul_of_nonneg_left hD'_ge_half hβ'0.le
    exact h1.trans h2

private lemma rodl_nibble_step
    (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (γ' β' D'_min : ℝ) (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1 / 4) (hβ'0 : 0 < β') (_hD'0 : 0 < D'_min) :
    ∃ γ β D_min : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧ 0 < β ∧ 0 < D_min ∧
      ∀ {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α)) (D : ℝ),
        V.Nonempty → D_min ≤ D → GoodHypergraph V E K D γ β →
        ∃ (M : Finset (Finset α)) (V' : Finset α) (E' : Finset (Finset α)) (D' : ℝ),
          IsMatching E M ∧
          V' ⊆ V ∧ E' ⊆ E ∧
          (∀ e ∈ M, Disjoint e V') ∧
          D'_min ≤ D' ∧
          GoodHypergraph V' E' K D' γ' β' ∧
          (V'.card : ℝ) ≤ (1 - ε / 2) * (V.card : ℝ) ∧
          (V.card : ℝ) - (V'.card : ℝ) - (K : ℝ) * (M.card : ℝ) ≤
            5 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hε_le : ε ≤ 1 / 16 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  -- Concrete parameter choices
  let σ : ℝ := γ' / 1000
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 4000 := by dsimp only [σ]; linarith
  let α_def : ℝ := σ / (8 * (K : ℝ) * ε)
  have hα0 : 0 < α_def := by positivity
  let γ : ℝ := min (1 / 16) (γ' / (1000 * (1 + (K : ℝ) / α_def)))
  have hγ0 : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_16 : γ ≤ 1 / 16 := min_le_left _ _
  have hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000 := by
    have hle : γ ≤ γ' / (1000 * (1 + (K : ℝ) / α_def)) := min_le_right _ _
    have hpos : 0 < 1 + (K : ℝ) / α_def := by positivity
    calc
      γ * (1 + (K : ℝ) / α_def) ≤
          (γ' / (1000 * (1 + (K : ℝ) / α_def))) * (1 + (K : ℝ) / α_def) :=
        mul_le_mul_of_nonneg_right hle hpos.le
      _ = γ' / 1000 := by field_simp [hpos.ne']
  let D_min : ℝ := max (max 1 (2 * D'_min)) (1000 * (K : ℝ) * ε ^ 2 / γ')
  have hD_min_pos : 0 < D_min := lt_of_lt_of_le (by norm_num)
    ((le_max_left 1 (2 * D'_min)).trans (le_max_left _ _))
  let β1 := β' / 2
  let β2 := σ / (8 * (K : ℝ) ^ 2 * ε)
  let β3 := (K : ℝ) * ε ^ 2 * σ ^ 2 / (50 * 16 * (K : ℝ) ^ 2)
  let β4 := γ' * σ ^ 2 / (1000 * 2 * (K : ℝ) * 16 * (K : ℝ) ^ 2)
  let β5 := ε ^ 2 / 9600
  let β : ℝ := min (min β1 β2) (min β3 (min β4 β5))
  have hβ0 : 0 < β := by
    dsimp only [β, β1, β2, β3, β4, β5]
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨γ, β, D_min, hγ0, by linarith, hβ0, hD_min_pos, ?_⟩
  intro α _ V E D hV hDmin hH
  have hD1 : 1 ≤ D := ((le_max_left 1 (2 * D'_min)).trans (le_max_left _ _)).trans hDmin
  have hD2D' : 2 * D'_min ≤ D := ((le_max_right 1 (2 * D'_min)).trans (le_max_left _ _)).trans hDmin
  have hDerr : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000 := by
    have hle : 1000 * (K : ℝ) * ε ^ 2 / γ' ≤ D := (le_max_right _ _).trans hDmin
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hle hγ'0.le
    rw [div_mul_cancel₀ _ hγ'0.ne'] at hmul
    have hL : (K : ℝ) * ε ^ 2 * 1000 = 1000 * (K : ℝ) * ε ^ 2 := by ring
    have hR : γ' * D = D * γ' := by ring
    linarith
  have hβ_le1 : β ≤ β1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ_le2 : β ≤ β2 := (min_le_left _ _).trans (min_le_right _ _)
  have hβ_le3 : β ≤ β3 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le4 : β ≤ β4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_le5 : β ≤ β5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4 := by
    have h1 : ((K : ℝ) - 1) * α_def * ε ≤ σ / 8 := by
      have hKα : (K : ℝ) * α_def * ε = σ / 8 := by
        dsimp only [α_def]; field_simp [hKpos.ne', hε0.ne']
      have hsub : ((K : ℝ) - 1) * α_def * ε = (K : ℝ) * α_def * ε - α_def * ε := by ring
      have hnn : 0 ≤ α_def * ε := by positivity
      linarith
    have h2 : (K : ℝ) ^ 2 * β * ε ≤ σ / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hβ_le2 (by positivity : 0 ≤ (K : ℝ) ^ 2 * ε)
      have heq : (K : ℝ) ^ 2 * ε * β2 = σ / 8 := by
        dsimp only [β2]; field_simp [hKpos.ne', hε0.ne']
      have hL : (K : ℝ) ^ 2 * β * ε = (K : ℝ) ^ 2 * ε * β := by ring
      linarith
    have hexp : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε =
        ((K : ℝ) - 1) * α_def * ε + (K : ℝ) ^ 2 * β * ε := by ring
    linarith
  have hB_err1 : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 ≤ (K : ℝ) * ε ^ 2 / 50 := by
    have hmul := mul_le_mul_of_nonneg_left hβ_le3 (by positivity : 0 ≤ 16 * (K : ℝ) ^ 2 / σ ^ 2)
    have heq : 16 * (K : ℝ) ^ 2 / σ ^ 2 * β3 = (K : ℝ) * ε ^ 2 / 50 := by
      dsimp only [β3]; field_simp [hKpos.ne', hσ0.ne']
    have hL : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 = 16 * (K : ℝ) ^ 2 / σ ^ 2 * β := by ring
    linarith
  have hB_err2 : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000 := by
    have hmul := mul_le_mul_of_nonneg_left hβ_le4
      (by positivity : 0 ≤ 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2))
    have heq : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2) * β4 = γ' / 1000 := by
      dsimp only [β4]; field_simp [hKpos.ne', hσ0.ne']
    have hL : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) =
        2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2) * β := by ring
    linarith
  have hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000 := by
    have h1 : γ ≤ γ' / 1000 := by
      have : 1 ≤ 1 + (K : ℝ) / α_def := by linarith [show 0 ≤ (K : ℝ) / α_def by positivity]
      have hmul : γ * 1 ≤ γ * (1 + (K : ℝ) / α_def) := mul_le_mul_of_nonneg_left this hγ0.le
      linarith
    have h2 : 2 * ε * (1 + σ) ≤ 1 := by nlinarith
    have h3 : 2 * ε * γ * (1 + σ) = (2 * ε * (1 + σ)) * γ := by ring
    have h4 : (2 * ε * (1 + σ)) * γ ≤ 1 * (γ' / 1000) :=
      mul_le_mul h2 h1 hγ0.le (by norm_num)
    linarith
  exact rodl_nibble_step_core hK hε0 hε1 hγ'0 hγ'1 hβ'0 hσ0 (le_refl _) hα0
    hγ0 hγ_16 hβ0 hβ_le1 hβ_le5 hD1 hD2D' hγ_clean hγ_uncov hDerr hξ hB_err1 hB_err2 hV hH

/-! #### Multi-Step Nibble Induction -/

private lemma rodl_nibble_iter
    (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8) :
    ∀ T : ℕ, ∃ γ β D_min : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧ 0 < β ∧ 0 < D_min ∧
      ∀ {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α)) (D : ℝ),
        D_min ≤ D → GoodHypergraph V E K D γ β →
        ∃ M : Finset (Finset α), IsMatching E M ∧
          (V.card : ℝ) - (K : ℝ) * (M.card : ℝ) ≤
            ((1 - ε / 2) ^ T + 10 * (K : ℝ) * ε) * (V.card : ℝ) := by
  intro T
  induction T with
  | zero =>
    refine ⟨1 / 4, 1, 1, by norm_num, le_refl _, by norm_num, by norm_num, ?_⟩
    intro α _ V E D _ _
    refine ⟨∅, ⟨Finset.empty_subset _, by simp⟩, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, pow_zero]
    have hring : (1 + 10 * (K : ℝ) * ε) * (V.card : ℝ) =
        (V.card : ℝ) + 10 * (K : ℝ) * ε * (V.card : ℝ) := by ring
    have hnn : 0 ≤ 10 * (K : ℝ) * ε * (V.card : ℝ) := by positivity
    linarith
  | succ T ih =>
    rcases ih with ⟨γ', β', D'_min, hγ'0, hγ'1, hβ'0, hD'0, hIH⟩
    rcases rodl_nibble_step K hK ε hε0 hε1 γ' β' D'_min hγ'0 hγ'1 hβ'0 hD'0 with
      ⟨γ, β, D_min, hγ0, hγ1, hβ0, hD0, hstep⟩
    refine ⟨γ, β, D_min, hγ0, hγ1, hβ0, hD0, ?_⟩
    intro α _ V E D hD hH
    by_cases hV : V.Nonempty
    · rcases hstep V E D hV hD hH with
        ⟨M₁, V', E', D', hM₁, hV'V, hE'E, hM₁disj, hD', hH', hV'card, hwaste⟩
      rcases hIH V' E' D' hD' hH' with ⟨M₂, hM₂, hM₂bound⟩
      have hMdisj : Disjoint M₁ M₂ := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have hesub : e ⊆ V' := hH'.sub e (hM₂.1 he₂)
        have hecard : e.card = K := hH'.unif e (hM₂.1 he₂)
        have hene : e.Nonempty := Finset.card_pos.mp (by omega)
        rcases hene with ⟨v, hve⟩
        exact Finset.disjoint_left.mp (hM₁disj e he₁) hve (hesub hve)
      refine ⟨M₁ ∪ M₂, ?_, ?_⟩
      · refine ⟨Finset.union_subset hM₁.1 (hM₂.1.trans hE'E), ?_⟩
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact hM₁.2 e₁ h1 e₂ h2 hne
        · exact (hM₁disj e₁ h1).mono_right (hH'.sub e₂ (hM₂.1 h2))
        · exact ((hM₁disj e₂ h2).mono_right (hH'.sub e₁ (hM₂.1 h1))).symm
        · exact hM₂.2 e₁ h1 e₂ h2 hne
      · have hcardU : ((M₁ ∪ M₂).card : ℝ) = (M₁.card : ℝ) + (M₂.card : ℝ) := by
          exact_mod_cast Finset.card_union_of_disjoint hMdisj
        rw [hcardU, mul_add]
        have hr0 : 0 ≤ 1 - ε / 2 := by
          have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          nlinarith
        have hcoef0 : 0 ≤ (1 - ε / 2) ^ T + 10 * (K : ℝ) * ε := by positivity
        have hmul : ((1 - ε / 2) ^ T + 10 * (K : ℝ) * ε) * (V'.card : ℝ) ≤
            ((1 - ε / 2) ^ T + 10 * (K : ℝ) * ε) * ((1 - ε / 2) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hV'card hcoef0
        have halg :
            5 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) +
              ((1 - ε / 2) ^ T + 10 * (K : ℝ) * ε) * ((1 - ε / 2) * (V.card : ℝ)) =
            ((1 - ε / 2) ^ (T + 1) + 10 * (K : ℝ) * ε) * (V.card : ℝ) := by
          rw [pow_succ]; ring
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      subst hV
      refine ⟨∅, ⟨Finset.empty_subset _, by simp⟩, by simp⟩

private lemma rodl_nibble_matching (K : ℕ) (hK : 2 ≤ K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ β₀ D₀ : ℝ, 0 < β₀ ∧ 0 < D₀ ∧
      ∀ {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α)) (D : ℝ),
        D₀ ≤ D → GoodHypergraph V E K D 0 β₀ →
        ∃ M : Finset (Finset α), IsMatching E M ∧
          (1 - δ) * ((V.card : ℝ) / (K : ℝ)) ≤ (M.card : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let ε : ℝ := min (1 / (8 * (K : ℝ))) (δ / (20 * (K : ℝ)))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hKε : (K : ℝ) * ε ≤ 1 / 8 := by
    have h1 : ε ≤ 1 / (8 * (K : ℝ)) := min_le_left _ _
    calc
      (K : ℝ) * ε ≤ (K : ℝ) * (1 / (8 * (K : ℝ))) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = 1 / 8 := by field_simp [hKpos.ne']
  have h10Kε : 10 * (K : ℝ) * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (20 * (K : ℝ)) := min_le_right _ _
    calc
      10 * (K : ℝ) * ε ≤ 10 * (K : ℝ) * (δ / (20 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ / 2 := by field_simp [hKpos.ne']; ring
  have hr0 : 0 ≤ 1 - ε / 2 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hr1 : 1 - ε / 2 < 1 := by linarith
  have htend : Filter.Tendsto (fun T : ℕ => (1 - ε / 2) ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hev : ∀ᶠ T : ℕ in Filter.atTop, (1 - ε / 2) ^ T < δ / 2 :=
    htend.eventually (gt_mem_nhds (by positivity))
  rcases hev.exists with ⟨T, hT⟩
  rcases rodl_nibble_iter K hK ε hε0 hKε T with ⟨γ₀, β₀, D₀, hγ₀, _, hβ₀, hD₀, hiter⟩
  refine ⟨β₀, D₀, hβ₀, hD₀, ?_⟩
  intro α _ V E D hD hH
  have hH' : GoodHypergraph V E K D γ₀ β₀ :=
    ⟨hH.sub, hH.unif, hH.deg_le, hH.codeg_le, by
      have hD_nn : 0 ≤ D := (hD₀.trans_le hD).le
      have hnn : 0 ≤ γ₀ * D * (V.card : ℝ) :=
        mul_nonneg (mul_nonneg hγ₀.le hD_nn) (Nat.cast_nonneg _)
      have hring : (1 - γ₀) * D * (V.card : ℝ) =
          (1 - 0) * D * (V.card : ℝ) - γ₀ * D * (V.card : ℝ) := by ring
      linarith [hH.edge_ge]⟩
  rcases hiter V E D hD hH' with ⟨M, hM, hbound⟩
  refine ⟨M, hM, ?_⟩
  have hsum : (1 - ε / 2) ^ T + 10 * (K : ℝ) * ε ≤ δ := by linarith
  have h1 : (V.card : ℝ) - (K : ℝ) * (M.card : ℝ) ≤ δ * (V.card : ℝ) :=
    hbound.trans (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))
  rw [← mul_div_assoc, div_le_iff₀ hKpos]
  have hring : (1 - δ) * (V.card : ℝ) = (V.card : ℝ) - δ * (V.card : ℝ) := by ring
  have hcomm : (M.card : ℝ) * (K : ℝ) = (K : ℝ) * (M.card : ℝ) := by ring
  linarith

/-! ### Section 4: Erdős-Hanani Hypergraph Instantiation & Packing Theorem -/

private lemma card_filter_subset_powersetCard (n k m : ℕ) (w : Finset (Fin n))
    (hw : w.card = m) (hmk : m ≤ k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun s => w ⊆ s)).card =
      (n - m).choose (k - m) := by
  have heq :
      ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun s => w ⊆ s)) =
        ((Finset.univ \ w).powersetCard (k - m)).image (fun t => w ∪ t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hsc, hws⟩
      refine ⟨s \ w, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hws⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · rw [card_sdiff_eq_sub_of_subset hws, hsc, hw]
    · rintro ⟨t, ⟨htsub, htcard⟩, rfl⟩
      have hdisj : Disjoint w t := by
        rw [Finset.disjoint_left]
        intro x hxw hxt
        exact (Finset.mem_sdiff.mp (htsub hxt)).2 hxw
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hw, htcard]
      omega
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, card_sdiff_eq_sub_of_subset (Finset.subset_univ w),
      Finset.card_univ, Fintype.card_fin, hw]
  · intro t₁ ht₁ t₂ ht₂ heq'
    dsimp only at heq'
    have hdisj₁ : Disjoint w t₁ := by
      rw [Finset.disjoint_left]
      intro x hxw hxt
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht₁)).1 hxt)).2 hxw
    have hdisj₂ : Disjoint w t₂ := by
      rw [Finset.disjoint_left]
      intro x hxw hxt
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht₂)).1 hxt)).2 hxw
    ext x
    constructor
    · intro hx
      have hx' : x ∈ w ∪ t₂ := by rw [← heq']; exact Finset.mem_union_right w hx
      rcases Finset.mem_union.mp hx' with hxw | hxt₂
      · exact (Finset.disjoint_left.mp hdisj₁ hxw hx).elim
      · exact hxt₂
    · intro hx
      have hx' : x ∈ w ∪ t₁ := by rw [heq']; exact Finset.mem_union_right w hx
      rcases Finset.mem_union.mp hx' with hxw | hxt₁
      · exact (Finset.disjoint_left.mp hdisj₂ hxw hx).elim
      · exact hxt₁

private lemma biUnion_powersetCard_eq {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s.card) :
    (s.powersetCard r).biUnion id = s := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, id_eq]
  constructor
  · rintro ⟨t, ⟨hts, _⟩, hxt⟩
    exact hts hxt
  · intro hxs
    have hcard : r - 1 ≤ (s.erase x).card := by
      rw [Finset.card_erase_of_mem hxs]; omega
    rcases Finset.exists_subset_card_eq hcard with ⟨t', ht'sub, ht'card⟩
    refine ⟨insert x t', ⟨?_, ?_⟩, Finset.mem_insert_self x t'⟩
    · exact Finset.insert_subset hxs (ht'sub.trans (Finset.erase_subset x s))
    · have hxnot : x ∉ t' := fun h => (Finset.notMem_erase x s) (ht'sub h)
      rw [Finset.card_insert_of_notMem hxnot, ht'card]
      omega

private lemma powersetCard_injOn {α : Type*} [DecidableEq α] (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    Set.InjOn (fun s : Finset α => s.powersetCard r) {s | s.card = k} := by
  intro s₁ hs₁ s₂ hs₂ heq
  dsimp only at heq
  have hs₁' : s₁.card = k := hs₁
  have hs₂' : s₂.card = k := hs₂
  have h1 := biUnion_powersetCard_eq s₁ r hr1 (by omega)
  have h2 := biUnion_powersetCard_eq s₂ r hr1 (by omega)
  rw [← h1, ← h2, heq]

private lemma choose_ge_two {k r : ℕ} (hr : 2 ≤ r) (hk : r < k) : 2 ≤ k.choose r := by
  have h := Nat.choose_succ_succ (k - 1) (r - 1)
  have hk1 : (k - 1).succ = k := by omega
  have hr1 : (r - 1).succ = r := by omega
  rw [hk1, hr1] at h
  have h1 : 0 < (k - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have h2 : 0 < (k - 1).choose r := Nat.choose_pos (by omega)
  omega

private lemma succ_mul_choose_succ (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have h1 : (0 : ℕ).choose (k + 1) = 0 := Nat.choose_zero_succ k
      have h2 : (1 : ℕ).choose (k + 1 + 1) = (0 : ℕ).choose (k + 1) + (0 : ℕ).choose (k + 1 + 1) :=
        Nat.choose_succ_succ 0 (k + 1)
      have h3 : (0 : ℕ).choose (k + 1 + 1) = 0 := Nat.choose_zero_succ (k + 1)
      rw [h2, h1, h3, add_zero, mul_zero, mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right, Nat.choose_one_right]
      ring
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h4 : (n + 1 + 1).choose (k + 1 + 1) =
          (n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      rw [h4]
      calc
        (n + 1 + 1) * (n + 1).choose (k + 1)
            = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
              rw [h3]; ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (k + 1) * (n + 1).choose (k + 1) + (k + 1 + 1) * (n + 1).choose (k + 1 + 1) +
              (n + 1).choose (k + 1) := by rw [h2, h1]
        _ = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by ring

private lemma isPacking_card_le (n k r : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsPacking n k r F) :
    F.card * k.choose r ≤ n.choose r := by
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun s => s.powersetCard r) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (s₁.powersetCard r) (s₂.powersetCard r)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    have hcard := hF.2 t ht₁.2
    have h1 : s₁ ∈ F.filter (fun s => t ⊆ s) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs₁, ht₁.1⟩
    have h2 : s₂ ∈ F.filter (fun s => t ⊆ s) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs₂, ht₂.1⟩
    have hpair : ({s₁, s₂} : Finset (Finset (Fin n))) ⊆ F.filter (fun s => t ⊆ s) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair hne] at hle
    omega
  have hsub : F.biUnion (fun s => s.powersetCard r) ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨s, _, hts⟩
    rw [Finset.mem_powersetCard] at hts ⊢
    exact ⟨Finset.subset_univ t, hts.2⟩
  have hcard_u : (F.biUnion (fun s => s.powersetCard r)).card = F.card * k.choose r := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ s ∈ F, (s.powersetCard r).card = k.choose r := fun s hs => by
      rw [Finset.card_powersetCard, hF.1 s hs]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  calc
    F.card * k.choose r = (F.biUnion (fun s => s.powersetCard r)).card := hcard_u.symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hsub
    _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma maxPacking_bddAbove (n k r : ℕ) :
    BddAbove {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N} := by
  refine ⟨(Finset.univ : Finset (Finset (Fin n))).card, ?_⟩
  rintro N ⟨F, _, rfl⟩
  exact Finset.card_le_univ F

private lemma maxPacking_nonempty (n k r : ℕ) :
    {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N}.Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩

private lemma le_maxPacking (n k r : ℕ) (F : Finset (Finset (Fin n))) (hF : IsPacking n k r F) :
    F.card ≤ maxPacking n k r :=
  le_csSup (maxPacking_bddAbove n k r) ⟨F, hF, rfl⟩

private lemma maxPacking_mul_choose_le (n k r : ℕ) :
    maxPacking n k r * k.choose r ≤ n.choose r := by
  have hmem := Nat.sSup_mem (maxPacking_nonempty n k r) (maxPacking_bddAbove n k r)
  rcases hmem with ⟨F, hF, hcard⟩
  rw [maxPacking, ← hcard]
  exact isPacking_card_le n k r F hF

private lemma eh_good_hypergraph (n k r : ℕ) (hr : 2 ≤ r) (hk : r < k) (hn : k ≤ n) :
    let V := (Finset.univ : Finset (Fin n)).powersetCard r
    let E := ((Finset.univ : Finset (Fin n)).powersetCard k).image (fun s => s.powersetCard r)
    GoodHypergraph V E (k.choose r) (((n - r).choose (k - r) : ℕ) : ℝ) 0
      (((k - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) := by
  intro V E
  have hinj : Set.InjOn (fun s : Finset (Fin n) => s.powersetCard r)
      ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    exact powersetCard_injOn k r (by omega) (by omega)
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₁)).2
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₂)).2 heq
  have hsub : ∀ e ∈ E, e ⊆ V := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ t, ht.2⟩
  have hunif : ∀ e ∈ E, e.card = k.choose r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
    rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hs).2]
  have hdeg_eq : ∀ v ∈ V, deg E v = (n - r).choose (k - r) := by
    intro v hv
    have hvcard : v.card = r := (Finset.mem_powersetCard.mp hv).2
    have hfilt_eq : incV E v =
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => v ⊆ s)).image
          (fun s => s.powersetCard r) := by
      ext e
      simp only [incV, E, Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨s, ⟨hsu, hsc⟩, rfl⟩, hvs⟩
        exact ⟨s, ⟨⟨hsu, hsc⟩, (Finset.mem_powersetCard.mp hvs).1⟩, rfl⟩
      · rintro ⟨s, ⟨⟨hsu, hsc⟩, hvs⟩, rfl⟩
        exact ⟨⟨s, ⟨hsu, hsc⟩, rfl⟩, Finset.mem_powersetCard.mpr ⟨hvs, hvcard⟩⟩
    rw [deg, hfilt_eq, Finset.card_image_of_injOn (hinj.mono (fun s hs =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1))]
    exact card_filter_subset_powersetCard n k r v hvcard (by omega)
  refine ⟨hsub, hunif, ?_, ?_, ?_⟩
  · intro v hv
    rw [hdeg_eq v hv]
  · intro u hu v hv huv
    have hucard : u.card = r := (Finset.mem_powersetCard.mp hu).2
    have hvcard : v.card = r := (Finset.mem_powersetCard.mp hv).2
    have hnot_sub : ¬ v ⊆ u := fun hsub_vu => huv (Finset.eq_of_subset_of_card_le hsub_vu (by omega)).symm
    rw [not_subset_iff_exists] at hnot_sub
    rcases hnot_sub with ⟨x, hxv, hxu⟩
    let w := insert x u
    have hwcard : w.card = r + 1 := by rw [Finset.card_insert_of_notMem hxu, hucard]
    have hcodeg_sub : E.filter (fun e => u ∈ e ∧ v ∈ e) ⊆
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).image
          (fun s => s.powersetCard r) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases Finset.mem_image.mp he.1 with ⟨s, hs, rfl⟩
      simp only [Finset.mem_powersetCard] at he
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
      exact Finset.insert_subset (he.2.2.1 hxv) he.2.1.1
    have hcodeg_le_nat : codeg E u v ≤ (n - (r + 1)).choose (k - (r + 1)) := by
      calc
        codeg E u v ≤
            ((((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).image
              (fun s => s.powersetCard r)).card := Finset.card_le_card hcodeg_sub
        _ = (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).card :=
          Finset.card_image_of_injOn (hinj.mono (fun s hs =>
            Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1))
        _ = (n - (r + 1)).choose (k - (r + 1)) :=
          card_filter_subset_powersetCard n k (r + 1) w hwcard (by omega)
    have hident : (n - r) * (n - (r + 1)).choose (k - (r + 1)) =
        (k - r) * (n - r).choose (k - r) := by
      have ha : (n - (r + 1)) + 1 = n - r := by omega
      have hb : (k - (r + 1)) + 1 = k - r := by omega
      have h := succ_mul_choose_succ (n - (r + 1)) (k - (r + 1))
      rw [ha, hb] at h
      exact h
    have hident_r : ((n - r : ℕ) : ℝ) * ((n - (r + 1)).choose (k - (r + 1)) : ℝ) =
        ((k - r : ℕ) : ℝ) * ((n - r).choose (k - r) : ℝ) := by exact_mod_cast hident
    have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
    have hcodeg_r : (codeg E u v : ℝ) ≤ ((n - (r + 1)).choose (k - (r + 1)) : ℝ) := by
      exact_mod_cast hcodeg_le_nat
    have heq_rat : ((n - (r + 1)).choose (k - (r + 1)) : ℝ) =
        (((k - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * ((n - r).choose (k - r) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hnr_pos.ne', mul_comm]
      exact hident_r
    linarith
  · have hsum : ∑ v ∈ V, deg E v = k.choose r * E.card := sum_deg_eq hsub hunif
    have hsum2 : ∑ v ∈ V, deg E v = V.card * (n - r).choose (k - r) := by
      rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul]
    have hnat : (n - r).choose (k - r) * V.card = k.choose r * E.card := by
      rw [mul_comm, ← hsum2, hsum]
    have hreal : ((n - r).choose (k - r) : ℝ) * (V.card : ℝ) = (k.choose r : ℝ) * (E.card : ℝ) := by
      exact_mod_cast hnat
    simp only [sub_zero, one_mul]
    exact hreal.le

private lemma packing_of_matching (n k r : ℕ) (hr : 2 ≤ r) (hk : r < k)
    (M : Finset (Finset (Finset (Fin n))))
    (hM : IsMatching
      (((Finset.univ : Finset (Fin n)).powersetCard k).image (fun s => s.powersetCard r)) M) :
    ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = M.card := by
  let F := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => s.powersetCard r ∈ M)
  have hinj : Set.InjOn (fun s : Finset (Fin n) => s.powersetCard r)
      ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    exact powersetCard_injOn k r (by omega) (by omega)
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₁)).2
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₂)).2 heq
  have himg : F.image (fun s => s.powersetCard r) = M := by
    ext e
    simp only [F, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨s, ⟨_, hsM⟩, rfl⟩; exact hsM
    · intro heM
      rcases Finset.mem_image.mp (hM.1 heM) with ⟨s, hs, rfl⟩
      exact ⟨s, ⟨hs, heM⟩, rfl⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  · intro t ht
    rw [Finset.card_le_one]
    intro s₁ hs₁ s₂ hs₂
    rw [Finset.mem_filter] at hs₁ hs₂
    have hs₁F := Finset.mem_filter.mp hs₁.1
    have hs₂F := Finset.mem_filter.mp hs₂.1
    have ht₁ : t ∈ s₁.powersetCard r := Finset.mem_powersetCard.mpr ⟨hs₁.2, ht⟩
    have ht₂ : t ∈ s₂.powersetCard r := Finset.mem_powersetCard.mpr ⟨hs₂.2, ht⟩
    have heq_img : s₁.powersetCard r = s₂.powersetCard r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 _ hs₁F.2 _ hs₂F.2 hne) ht₁ ht₂
    exact hinj (Finset.mem_coe.mpr hs₁F.1) (Finset.mem_coe.mpr hs₂F.1) heq_img
  · rw [← himg, Finset.card_image_of_injOn (hinj.mono (fun s hs =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1))]

/-! ### Section 5: Covering Helpers -/

private lemma isCovering_card_ge (n k r : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsCovering n k r F) :
    n.choose r ≤ F.card * k.choose r := by
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard r ⊆ F.biUnion (fun s => s.powersetCard r) := by
    intro t ht
    rcases hF.2 t (Finset.mem_powersetCard.mp ht).2 with ⟨s, hsF, hts⟩
    exact Finset.mem_biUnion.mpr ⟨s, hsF, Finset.mem_powersetCard.mpr ⟨hts, (Finset.mem_powersetCard.mp ht).2⟩⟩
  calc
    n.choose r = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ (F.biUnion (fun s => s.powersetCard r)).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ F, (s.powersetCard r).card := Finset.card_biUnion_le
    _ = F.card * k.choose r := by
      have hconst : ∀ s ∈ F, (s.powersetCard r).card = k.choose r := fun s hs => by
        rw [Finset.card_powersetCard, hF.1 s hs]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma exists_superset_card_eq (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n)
    (t : Finset (Fin n)) (ht : t.card = r) :
    ∃ s : Finset (Fin n), s.card = k ∧ t ⊆ s := by
  have hcard : k - r ≤ (Finset.univ \ t).card := by
    rw [card_sdiff_eq_sub_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin, ht]
    omega
  rcases Finset.exists_subset_card_eq hcard with ⟨u, husub, hucard⟩
  have hdisj : Disjoint t u := by
    rw [Finset.disjoint_left]
    intro x hxt hxu
    exact (Finset.mem_sdiff.mp (husub hxu)).2 hxt
  refine ⟨t ∪ u, ?_, Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, ht, hucard]
  omega

private lemma minCovering_nonempty (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
    {N | ∃ F : Finset (Finset (Fin n)), IsCovering n k r F ∧ F.card = N}.Nonempty := by
  refine ⟨((Finset.univ : Finset (Fin n)).powersetCard k).card,
    (Finset.univ : Finset (Fin n)).powersetCard k, ⟨?_, ?_⟩, rfl⟩
  · intro s hs; exact (Finset.mem_powersetCard.mp hs).2
  · intro t ht
    rcases exists_superset_card_eq n k r hk hn t ht with ⟨s, hsc, hts⟩
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hsc⟩, hts⟩

private lemma minCovering_mul_choose_ge (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
    n.choose r ≤ minCovering n k r * k.choose r := by
  have hmem := Nat.sInf_mem (minCovering_nonempty n k r hk hn)
  rcases hmem with ⟨F, hF, hcard⟩
  rw [minCovering, ← hcard]
  exact isCovering_card_ge n k r F hF

private lemma minCovering_le_from_maxPacking (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
    minCovering n k r ≤ maxPacking n k r + (n.choose r - maxPacking n k r * k.choose r) := by
  have hmem := Nat.sSup_mem (maxPacking_nonempty n k r) (maxPacking_bddAbove n k r)
  rcases hmem with ⟨F, hF, hFcard⟩
  let V := (Finset.univ : Finset (Fin n)).powersetCard r
  let cov := F.biUnion (fun s => s.powersetCard r)
  let uncov := V \ cov
  have hcov_sub : cov ⊆ V := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨s, _, hts⟩
    rw [Finset.mem_powersetCard] at hts ⊢
    exact ⟨Finset.subset_univ t, hts.2⟩
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun s => s.powersetCard r) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (s₁.powersetCard r) (s₂.powersetCard r)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    have hcard := hF.2 t ht₁.2
    have h1 : s₁ ∈ F.filter (fun s => t ⊆ s) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs₁, ht₁.1⟩
    have h2 : s₂ ∈ F.filter (fun s => t ⊆ s) := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hs₂, ht₂.1⟩
    have hpair : ({s₁, s₂} : Finset (Finset (Fin n))) ⊆ F.filter (fun s => t ⊆ s) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair hne] at hle
    omega
  have hcov_card : cov.card = F.card * k.choose r := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ s ∈ F, (s.powersetCard r).card = k.choose r := fun s hs => by
      rw [Finset.card_powersetCard, hF.1 s hs]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have huncov_card : uncov.card = n.choose r - F.card * k.choose r := by
    rw [card_sdiff_eq_sub_of_subset hcov_sub, hcov_card]
    simp [V, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hext : ∀ t : Finset (Fin n), ∃ s : Finset (Fin n), t.card = r → s.card = k ∧ t ⊆ s := by
    intro t
    by_cases ht : t.card = r
    · rcases exists_superset_card_eq n k r hk hn t ht with ⟨s, hsc, hts⟩
      exact ⟨s, fun _ => ⟨hsc, hts⟩⟩
    · exact ⟨∅, fun h => (ht h).elim⟩
  choose g hg using hext
  let G := F ∪ uncov.image g
  have hGcov : IsCovering n k r G := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hsF | hsU
      · exact hF.1 s hsF
      · rcases Finset.mem_image.mp hsU with ⟨t, htU, rfl⟩
        have htV := (Finset.mem_sdiff.mp htU).1
        exact (hg t (Finset.mem_powersetCard.mp htV).2).1
    · intro t ht
      by_cases htcov : t ∈ cov
      · rcases Finset.mem_biUnion.mp htcov with ⟨s, hsF, hts⟩
        exact ⟨s, Finset.mem_union_left _ hsF, (Finset.mem_powersetCard.mp hts).1⟩
      · have htU : t ∈ uncov := Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht⟩, htcov⟩
        exact ⟨g t, Finset.mem_union_right _ (Finset.mem_image_of_mem g htU), (hg t ht).2⟩
  have hmin : minCovering n k r ≤ G.card := Nat.sInf_le ⟨G, hGcov, rfl⟩
  have hGcard : G.card ≤ F.card + uncov.card :=
    (Finset.card_union_le F (uncov.image g)).trans (Nat.add_le_add_left Finset.card_image_le _)
  rw [huncov_card, hFcard] at hGcard
  exact hmin.trans hGcard

end Helpers

/-! ### Main Theorems -/

theorem erdos_hanani_packing (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  have hK : 2 ≤ k.choose r := choose_ge_two hr hk
  have hKpos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast (by omega : 0 < k.choose r)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rcases rodl_nibble_matching (k.choose r) hK (δ / 2) (by positivity) with
    ⟨β₀, D₀, hβ₀, hD₀, hmatch⟩
  -- Pick N large enough that k ≤ n, (k - r)/(n - r) ≤ β₀, and (n - r)/(k - r) ≥ D₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((k - r : ℕ) : ℝ) / β₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (D₀ * ((k - r : ℕ) : ℝ))
  refine ⟨max (max k (r + 1)) (r + max N₁ N₂), ?_⟩
  intro n hn
  have hkn : k ≤ n := ((le_max_left k (r + 1)).trans (le_max_left _ _)).trans hn
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - r)
  have hn_N1 : N₁ ≤ n - r := by
    have : r + N₁ ≤ n := ((Nat.add_le_add_left (le_max_left N₁ N₂) r).trans (le_max_right _ _)).trans hn
    omega
  have hn_N2 : N₂ ≤ n - r := by
    have : r + N₂ ≤ n := ((Nat.add_le_add_left (le_max_right N₁ N₂) r).trans (le_max_right _ _)).trans hn
    omega
  have hβ_le : ((k - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ≤ β₀ := by
    rw [div_le_iff₀ hnr_pos]
    have h1 : ((k - r : ℕ) : ℝ) / β₀ < (N₁ : ℝ) := hN₁
    have h2 : (N₁ : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast hn_N1
    have h3 : ((k - r : ℕ) : ℝ) / β₀ < ((n - r : ℕ) : ℝ) := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hβ₀, mul_comm] at h3
    exact h3.le
  have hD_ge : D₀ ≤ ((n - r).choose (k - r) : ℝ) := by
    have hident : (n - r) * (n - (r + 1)).choose (k - (r + 1)) =
        (k - r) * (n - r).choose (k - r) := by
      have ha : (n - (r + 1)) + 1 = n - r := by omega
      have hb : (k - (r + 1)) + 1 = k - r := by omega
      have h := succ_mul_choose_succ (n - (r + 1)) (k - (r + 1))
      rw [ha, hb] at h
      exact h
    have hpos_ch : 1 ≤ (n - (r + 1)).choose (k - (r + 1)) := Nat.choose_pos (by omega)
    have hle_nat : n - r ≤ (k - r) * (n - r).choose (k - r) := by
      calc
        n - r = (n - r) * 1 := (mul_one _).symm
        _ ≤ (n - r) * (n - (r + 1)).choose (k - (r + 1)) := Nat.mul_le_mul_left _ hpos_ch
        _ = (k - r) * (n - r).choose (k - r) := hident
    have hle_r : ((n - r : ℕ) : ℝ) ≤ ((k - r : ℕ) : ℝ) * ((n - r).choose (k - r) : ℝ) := by
      exact_mod_cast hle_nat
    have hN2_r : D₀ * ((k - r : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) :=
      hN₂.le.trans (by exact_mod_cast hn_N2)
    have hmul : D₀ * ((k - r : ℕ) : ℝ) ≤ ((n - r).choose (k - r) : ℝ) * ((k - r : ℕ) : ℝ) := by
      rw [mul_comm] at hle_r
      exact hN2_r.trans hle_r
    exact le_of_mul_le_mul_right hmul hkr_pos
  have hH0 := eh_good_hypergraph n k r hr hk hkn
  have hH : GoodHypergraph
      ((Finset.univ : Finset (Fin n)).powersetCard r)
      (((Finset.univ : Finset (Fin n)).powersetCard k).image (fun s => s.powersetCard r))
      (k.choose r) ((n - r).choose (k - r) : ℝ) 0 β₀ := by
    refine ⟨hH0.sub, hH0.unif, hH0.deg_le, ?_, hH0.edge_ge⟩
    intro u hu v hv huv
    have h1 := hH0.codeg_le u hu v hv huv
    have h2 : (((k - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * ((n - r).choose (k - r) : ℝ) ≤
        β₀ * ((n - r).choose (k - r) : ℝ) :=
      mul_le_mul_of_nonneg_right hβ_le (Nat.cast_nonneg _)
    exact h1.trans h2
  rcases hmatch _ _ _ hD_ge hH with ⟨M, hM, hMcard⟩
  rcases packing_of_matching n k r hr hk M hM with ⟨F, hF, hFcard⟩
  have hQpos : (0 : ℝ) < (n.choose r : ℝ) / (k.choose r : ℝ) := by
    have hnr_ch : (0 : ℝ) < (n.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
    exact div_pos hnr_ch hKpos
  have hVcard : (((Finset.univ : Finset (Fin n)).powersetCard r).card : ℝ) = (n.choose r : ℝ) := by
    exact_mod_cast (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] :
      ((Finset.univ : Finset (Fin n)).powersetCard r).card = n.choose r)
  rw [hVcard] at hMcard
  have hlb : 1 - δ / 2 ≤ (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)) := by
    rw [le_div_iff₀ hQpos]
    have hle : (F.card : ℝ) ≤ (maxPacking n k r : ℝ) := by
      exact_mod_cast le_maxPacking n k r F hF
    rw [hFcard] at hle
    exact hMcard.trans hle
  have hub : (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)) ≤ 1 := by
    rw [div_le_one hQpos, le_div_iff₀ hKpos]
    exact_mod_cast maxPacking_mul_choose_le n k r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem erdos_hanani_covering (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (minCovering n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  have hK : 2 ≤ k.choose r := choose_ge_two hr hk
  have hKpos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast (by omega : 0 < k.choose r)
  have hpack := erdos_hanani_packing k r hr hk
  have hupper :
      Filter.Tendsto
        (fun n => (k.choose r : ℝ) - ((k.choose r : ℝ) - 1) *
          ((maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ))))
        Filter.atTop (nhds 1) := by
    have hlim :
        Filter.Tendsto
          (fun n => (k.choose r : ℝ) - ((k.choose r : ℝ) - 1) *
            ((maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ))))
          Filter.atTop (nhds ((k.choose r : ℝ) - ((k.choose r : ℝ) - 1) * 1)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hpack)
    have h1 : (k.choose r : ℝ) - ((k.choose r : ℝ) - 1) * 1 = 1 := by ring
    rwa [h1] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hQpos : (0 : ℝ) < (n.choose r : ℝ) / (k.choose r : ℝ) := by
      have hnr_ch : (0 : ℝ) < (n.choose r : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
      exact div_pos hnr_ch hKpos
    rw [le_div_iff₀ hQpos, one_mul, div_le_iff₀ hKpos]
    exact_mod_cast minCovering_mul_choose_ge n k r (by omega) hn
  · filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hnr_ch : (0 : ℝ) < (n.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
    have hQpos : (0 : ℝ) < (n.choose r : ℝ) / (k.choose r : ℝ) := div_pos hnr_ch hKpos
    have hle_nat := minCovering_le_from_maxPacking n k r (by omega) hn
    have hpack_le := maxPacking_mul_choose_le n k r
    have hle_r : (minCovering n k r : ℝ) ≤
        (n.choose r : ℝ) - ((k.choose r : ℝ) - 1) * (maxPacking n k r : ℝ) := by
      have h1 : (minCovering n k r : ℝ) ≤
          (maxPacking n k r : ℝ) + ((n.choose r - maxPacking n k r * k.choose r : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      rw [Nat.cast_sub hpack_le, Nat.cast_mul] at h1
      have hring :
          (maxPacking n k r : ℝ) + ((n.choose r : ℝ) - (maxPacking n k r : ℝ) * (k.choose r : ℝ)) =
          (n.choose r : ℝ) - ((k.choose r : ℝ) - 1) * (maxPacking n k r : ℝ) := by ring
      linarith
    rw [div_le_iff₀ hQpos]
    have hrhs :
        ((k.choose r : ℝ) - ((k.choose r : ℝ) - 1) *
          ((maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))) *
          ((n.choose r : ℝ) / (k.choose r : ℝ)) =
        (n.choose r : ℝ) - ((k.choose r : ℝ) - 1) * (maxPacking n k r : ℝ) := by
      field_simp [hQpos.ne', hKpos.ne', hnr_ch.ne']
    linarith

end ErdosHanani
