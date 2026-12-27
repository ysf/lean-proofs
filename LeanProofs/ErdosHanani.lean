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

lemma card_sdiff_add_card_of_subset {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : t ⊆ s) : (s \ t).card + t.card = s.card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  rwa [Finset.inter_eq_right.mpr h] at h1

lemma card_sdiff_eq_sub_of_subset {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : t ⊆ s) : (s \ t).card = s.card - t.card := by
  have := card_sdiff_add_card_of_subset h
  omega

lemma not_disjoint_iff_exists {α : Type*} [DecidableEq α] {s t : Finset α} :
    ¬ Disjoint s t ↔ ∃ x ∈ s, x ∈ t := by
  rw [Finset.disjoint_left]
  push Not
  rfl

lemma not_subset_iff_exists {α : Type*} {s t : Finset α} :
    ¬ s ⊆ t ↔ ∃ x ∈ s, x ∉ t := by
  rw [Finset.subset_iff]
  push Not
  rfl

lemma disjoint_union_left_iff {α : Type*} [DecidableEq α] {s t u : Finset α} :
    Disjoint (s ∪ t) u ↔ Disjoint s u ∧ Disjoint t u := by
  simp only [Finset.disjoint_left, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 hx
    · exact h2 hx

lemma disjoint_union_right_iff {α : Type*} [DecidableEq α] {s t u : Finset α} :
    Disjoint s (t ∪ u) ↔ Disjoint s t ∧ Disjoint s u := by
  simp only [Finset.disjoint_left, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun x hxs hxt => h hxs (Or.inl hxt), fun x hxs hxu => h hxs (Or.inr hxu)⟩
  · rintro ⟨h1, h2⟩ x hxs (hxt | hxu)
    · exact h1 hxs hxt
    · exact h2 hxs hxu

lemma erase_insert_of_ne_eq {α : Type*} [DecidableEq α]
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

lemma powerset_insert_eq {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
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

lemma bernoulli_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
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

lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h0 : 0 ≤ 1 - x := by linarith
  calc
    (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = Real.exp ((m : ℝ) * (-x)) := (Real.exp_nat_mul (-x) m).symm
    _ = Real.exp (-(m : ℝ) * x) := by ring_nf

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hprod : Real.exp x * (1 - x) ≤ 1 := by
    calc
      Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

lemma exp_neg_le_one_sub_three_quarters {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp (-x) ≤ 1 - 3 * x / 4 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hprod : Real.exp (-x) * (1 + x) ≤ 1 := by
    calc
      Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 hexp.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

lemma one_sub_pow_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (1 - p) ^ a - (1 - p) ^ (a + b) ≤ (b : ℝ) * p := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  have hpa : (1 - p) ^ a ≤ 1 := pow_le_one₀ h0 h1
  have hpa0 : 0 ≤ (1 - p) ^ a := pow_nonneg h0 a
  have hpb : 1 - (b : ℝ) * p ≤ (1 - p) ^ b := bernoulli_sub hp0 hp1 b
  have hpb1 : (1 - p) ^ b ≤ 1 := pow_le_one₀ h0 h1
  rw [pow_add]
  nlinarith

lemma one_sub_pow_sub_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (1 - p) ^ a - (1 - p) ^ b ≤ 1 := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  have ha : (1 - p) ^ a ≤ 1 := pow_le_one₀ h0 h1
  have hb : 0 ≤ (1 - p) ^ b := pow_nonneg h0 b
  linarith

lemma one_sub_pow_union_sub_add_le {α : Type*} [DecidableEq α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A B : Finset α) :
    (1 - p) ^ (A ∪ B).card - (1 - p) ^ (A.card + B.card) ≤ ((A ∩ B).card : ℝ) * p := by
  rw [← Finset.card_union_add_card_inter A B]
  exact one_sub_pow_sub_pow_le hp0 hp1 (A ∪ B).card (A ∩ B).card

lemma exp_neg_mul_one_sub_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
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

/-- Lower bound comparing `(1 - ε / D) ^ m` against `exp(-K * ε)` whenever `m ≤ K * D`. -/
lemma exp_neg_mul_le_one_sub_div_pow {K D ε : ℝ} {m : ℕ}
    (hD : 1 ≤ D) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) ≤ K * D) (hfac0 : 0 ≤ 1 - K * ε ^ 2 / D) :
    Real.exp (-K * ε) * (1 - K * ε ^ 2 / D) ≤ (1 - ε / D) ^ m := by
  have hDne : D ≠ 0 := by linarith
  have hp0 : 0 ≤ ε / D := div_nonneg hε0 (by linarith)
  have hp1 : ε / D ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 := exp_neg_mul_one_sub_le_one_sub_pow hp0 hp1 m
  have hexp_le : Real.exp (-K * ε) ≤ Real.exp (-(m : ℝ) * (ε / D)) := by
    apply Real.exp_le_exp.mpr
    have hmul : (m : ℝ) * (ε / D) ≤ K * ε := by
      calc
        (m : ℝ) * (ε / D) ≤ (K * D) * (ε / D) := mul_le_mul_of_nonneg_right hm hp0
        _ = K * ε := by field_simp [hDne]
    linarith
  have hfac_le : 1 - K * ε ^ 2 / D ≤ 1 - (m : ℝ) * (ε / D) ^ 2 := by
    have hmul : (m : ℝ) * (ε / D) ^ 2 ≤ K * ε ^ 2 / D := by
      calc
        (m : ℝ) * (ε / D) ^ 2 ≤ (K * D) * (ε / D) ^ 2 :=
          mul_le_mul_of_nonneg_right hm (sq_nonneg _)
        _ = K * ε ^ 2 / D := by field_simp [hDne]
    linarith
  calc
    Real.exp (-K * ε) * (1 - K * ε ^ 2 / D)
        ≤ Real.exp (-(m : ℝ) * (ε / D)) * (1 - K * ε ^ 2 / D) :=
      mul_le_mul_of_nonneg_right hexp_le hfac0
    _ ≤ Real.exp (-(m : ℝ) * (ε / D)) * (1 - (m : ℝ) * (ε / D) ^ 2) :=
      mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le
    _ ≤ (1 - ε / D) ^ m := h1

/-- Upper bound on a double sum over `V × V` with diagonal value `1` and non-negative
off-diagonal value `c`. -/
lemma double_sum_ite_eq_le {α : Type*} [DecidableEq α] (V : Finset α) {c : ℝ} (hc : 0 ≤ c) :
    ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else c) ≤
      (V.card : ℝ) + c * (V.card : ℝ) ^ 2 := by
  have hpt : ∀ u ∈ V, ∀ v ∈ V, (if u = v then (1 : ℝ) else c) ≤
      (if u = v then 1 else 0) + c := by
    intro u _ v _
    split_ifs <;> linarith
  calc
    ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else c)
        ≤ ∑ u ∈ V, ∑ v ∈ V, ((if u = v then (1 : ℝ) else 0) + c) :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
    _ = (V.card : ℝ) + c * (V.card : ℝ) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hdiag : ∑ u ∈ V, ∑ v ∈ V, (if u = v then (1 : ℝ) else 0) = (V.card : ℝ) := by
        have : ∀ u ∈ V, (∑ v ∈ V, if u = v then (1 : ℝ) else 0) = 1 := fun u hu => by
          simp [hu]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hdiag, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring

/-- Absorbs an error term `a` into `b * exp(-x)` whenever `0 ≤ x ≤ 1 / 8` and `2 * a ≤ b`. -/
lemma mul_le_mul_exp_neg_of_two_mul_le {a b x y : ℝ}
    (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) (hy : 0 ≤ y) (hab : 2 * a ≤ b) :
    a * y ≤ b * Real.exp (-x) * y := by
  have hexp : Real.exp x ≤ 2 := by
    have := exp_le_one_add_two_mul hx0 (by linarith)
    linarith
  have h1 : a * Real.exp x ≤ b := by
    calc
      a * Real.exp x ≤ a * 2 := mul_le_mul_of_nonneg_left hexp ha
      _ = 2 * a := by ring
      _ ≤ b := hab
  have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos (-x)).le hy)
  have hecancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlhs : a * Real.exp x * (Real.exp (-x) * y) = a * y := by
    calc
      a * Real.exp x * (Real.exp (-x) * y) = a * y * (Real.exp x * Real.exp (-x)) := by ring
      _ = a * y := by rw [hecancel, mul_one]
  have hrhs : b * (Real.exp (-x) * y) = b * Real.exp (-x) * y := by ring
  linarith

/-- Converts a strict normalized square bound `(x - μ) ^ 2 / a ^ 2 < 1` (with `0 < a`)
into `|x - μ| ≤ a`. -/
lemma abs_sub_le_of_sq_div_sq_lt_one {x μ a : ℝ} (ha : 0 < a)
    (h : (x - μ) ^ 2 / a ^ 2 < 1) : |x - μ| ≤ a := by
  rw [div_lt_one (sq_pos_of_pos ha)] at h
  have hsq : (x - μ) ^ 2 ≤ a ^ 2 := h.le
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) ha.le).mp hsq

/-- Upper bound on a finite sum whose terms are bounded by `c ≥ 0` on a predicate `P` and by `1`
on its complement `¬ P`. -/
lemma sum_le_card_mul_add_filter_not {ι : Type*} (I : Finset ι) (P : ι → Prop) [DecidablePred P]
    {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ i ∈ I, g i ≤ if P i then c else 1) :
    ∑ i ∈ I, g i ≤ (I.card : ℝ) * c + ((I.filter (fun i => ¬ P i)).card : ℝ) := by
  have hpt : ∀ i ∈ I, g i ≤ c + if ¬ P i then (1 : ℝ) else 0 := by
    intro i hi
    have ht := hg i hi
    by_cases h : P i
    · simp only [h, ↓reduceIte, not_true_eq_false] at ht ⊢
      linarith
    · simp only [h, ↓reduceIte, not_false_eq_true] at ht ⊢
      linarith
  calc
    ∑ i ∈ I, g i ≤ ∑ i ∈ I, (c + if ¬ P i then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
    _ = (I.card : ℝ) * c + ((I.filter (fun i => ¬ P i)).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]

lemma card_biUnion_ge_sum_sub_sum_inter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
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

def bernWeight {β : Type*} (U : Finset β) (p : ℝ) (S : Finset β) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

lemma bernWeight_nonneg {β : Type*} {U S : Finset β} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bernWeight U p S := by
  unfold bernWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma sum_bernWeight {β : Type*} [DecidableEq β] (U : Finset β) (p : ℝ) :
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

lemma sum_bernWeight_subset_disjoint {β : Type*} [DecidableEq β]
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

lemma sum_bernWeight_disjoint {β : Type*} [DecidableEq β]
    (U B : Finset β) (p : ℝ) (hB : B ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S => Disjoint B S), bernWeight U p S = (1 - p) ^ B.card := by
  have h := sum_bernWeight_subset_disjoint U ∅ B p (Finset.empty_subset U) hB
    (Finset.disjoint_empty_left B)
  simpa using h

lemma sum_bernWeight_mem_disjoint {β : Type*} [DecidableEq β]
    (U B : Finset β) (a : β) (p : ℝ) (ha : a ∈ U) (hB : B ⊆ U) (haB : a ∉ B) :
    ∑ S ∈ U.powerset.filter (fun S => a ∈ S ∧ Disjoint B S), bernWeight U p S =
      p * (1 - p) ^ B.card := by
  have h := sum_bernWeight_subset_disjoint U {a} B p (Finset.singleton_subset_iff.mpr ha) hB
    (Finset.disjoint_singleton_left.mpr haB)
  simpa using h

lemma sum_bernWeight_mem {β : Type*} [DecidableEq β]
    (U : Finset β) (a : β) (p : ℝ) (ha : a ∈ U) :
    ∑ S ∈ U.powerset.filter (fun S => a ∈ S), bernWeight U p S = p := by
  have h := sum_bernWeight_mem_disjoint U ∅ a p ha (Finset.empty_subset U) (by simp)
  simpa using h

lemma exists_lt_of_sum_bernWeight_lt {β : Type*} [DecidableEq β]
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

lemma sum_bernWeight_card_disjoint {ι β : Type*} [DecidableEq β]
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

lemma sum_bernWeight_var_disjoint {ι β : Type*} [DecidableEq β]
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

/-- Pulls a constant denominator out of a `bernWeight` expectation sum. -/
lemma sum_bernWeight_div {β : Type*} [DecidableEq β]
    (U : Finset β) (p d : ℝ) (g : Finset β → ℝ) :
    ∑ S ∈ U.powerset, bernWeight U p S * (g S / d) =
      (∑ S ∈ U.powerset, bernWeight U p S * g S) / d := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Scales an upper bound on a `bernWeight` expectation by a positive constant denominator `d`. -/
lemma sum_bernWeight_div_le {β : Type*} [DecidableEq β]
    {U : Finset β} {p d b : ℝ} {g : Finset β → ℝ}
    (hd : 0 < d) (hE : ∑ S ∈ U.powerset, bernWeight U p S * g S ≤ b) :
    ∑ S ∈ U.powerset, bernWeight U p S * (g S / d) ≤ b / d := by
  rw [sum_bernWeight_div]
  exact div_le_div_of_nonneg_right hE hd.le

/-- Linear expectation monotonicity under `bernWeight`: if `g S - c * h S ≤ k S` for every
`S ⊆ U`, then `E[g] - c * E[h] ≤ E[k]`. -/
lemma sum_bernWeight_sub_mul_le {β : Type*} [DecidableEq β]
    (U : Finset β) (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g h k : Finset β → ℝ) (hpt : ∀ S ∈ U.powerset, g S - c * h S ≤ k S) :
    (∑ S ∈ U.powerset, bernWeight U p S * g S) -
      c * (∑ S ∈ U.powerset, bernWeight U p S * h S) ≤
    ∑ S ∈ U.powerset, bernWeight U p S * k S := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  have hw : 0 ≤ bernWeight U p S := bernWeight_nonneg hp0 hp1
  have hmul := mul_le_mul_of_nonneg_left (hpt S hS) hw
  have hring : bernWeight U p S * (g S - c * h S) =
      bernWeight U p S * g S - c * (bernWeight U p S * h S) := by ring
  linarith

/-- Expected cardinality of a `Bernoulli(p)` random subset `S ⊆ U`. -/
lemma sum_bernWeight_card {β : Type*} [DecidableEq β] (U : Finset β) (p : ℝ) :
    ∑ S ∈ U.powerset, bernWeight U p S * (S.card : ℝ) = (U.card : ℝ) * p := by
  have hcard : ∀ S ∈ U.powerset, (S.card : ℝ) = ∑ e ∈ U, if e ∈ S then (1 : ℝ) else 0 := by
    intro S hS
    rw [Finset.sum_boole]
    have hset : U.filter (fun e => e ∈ S) = S := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hS h, h⟩⟩
    rw [hset]
  calc
    ∑ S ∈ U.powerset, bernWeight U p S * (S.card : ℝ)
        = ∑ S ∈ U.powerset, bernWeight U p S * ∑ e ∈ U, if e ∈ S then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun S hS => by rw [hcard S hS]
    _ = ∑ e ∈ U, ∑ S ∈ U.powerset, bernWeight U p S * (if e ∈ S then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ e ∈ U, p := by
      refine Finset.sum_congr rfl fun e he => ?_
      have h1 : ∑ S ∈ U.powerset, bernWeight U p S * (if e ∈ S then (1 : ℝ) else 0) =
          ∑ S ∈ U.powerset.filter (fun S => e ∈ S), bernWeight U p S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [h1, sum_bernWeight_mem U e p he]
    _ = (U.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Expected number of elements `e ∈ S` whose forbidden neighborhood `F e ⊆ U \ {e}`
is disjoint from a `Bernoulli(p)` random subset `S ⊆ U`. -/
lemma sum_bernWeight_card_mem_disjoint {β : Type*} [DecidableEq β]
    (U : Finset β) (F : β → Finset β) (p : ℝ)
    (hFsub : ∀ e ∈ U, F e ⊆ U) (hFnot : ∀ e ∈ U, e ∉ F e) :
    ∑ S ∈ U.powerset, bernWeight U p S * ((S.filter (fun e => Disjoint (F e) S)).card : ℝ) =
      ∑ e ∈ U, p * (1 - p) ^ (F e).card := by
  have hcard : ∀ S ∈ U.powerset,
      ((S.filter (fun e => Disjoint (F e) S)).card : ℝ) =
        ∑ e ∈ U, if e ∈ S ∧ Disjoint (F e) S then (1 : ℝ) else 0 := by
    intro S hS
    rw [Finset.sum_boole]
    have hset : S.filter (fun e => Disjoint (F e) S) =
        U.filter (fun e => e ∈ S ∧ Disjoint (F e) S) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_powerset.mp hS h.1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
    rw [hset]
  calc
    ∑ S ∈ U.powerset, bernWeight U p S * ((S.filter (fun e => Disjoint (F e) S)).card : ℝ)
        = ∑ S ∈ U.powerset, bernWeight U p S *
            ∑ e ∈ U, if e ∈ S ∧ Disjoint (F e) S then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun S hS => by rw [hcard S hS]
    _ = ∑ e ∈ U, ∑ S ∈ U.powerset,
          bernWeight U p S * (if e ∈ S ∧ Disjoint (F e) S then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ e ∈ U, p * (1 - p) ^ (F e).card := by
      refine Finset.sum_congr rfl fun e he => ?_
      have h1 : ∑ S ∈ U.powerset,
            bernWeight U p S * (if e ∈ S ∧ Disjoint (F e) S then (1 : ℝ) else 0) =
          ∑ S ∈ U.powerset.filter (fun S => e ∈ S ∧ Disjoint (F e) S),
            bernWeight U p S := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [h1]
      exact sum_bernWeight_mem_disjoint U (F e) e p he (hFsub e he) (hFnot e he)

/-- Four-event first-moment union bound over a `Bernoulli(p)` sample space:
if four non-negative observables have expectations summing to less than `1`, then some
sample `S ⊆ U` simultaneously makes all four observables strictly less than `1`. -/
lemma exists_four_lt_one_of_sum_bernWeight_lt {β : Type*} [DecidableEq β]
    (U : Finset β) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f₁ f₂ f₃ f₄ : Finset β → ℝ)
    (hf₁ : ∀ S, 0 ≤ f₁ S) (hf₂ : ∀ S, 0 ≤ f₂ S)
    (hf₃ : ∀ S, 0 ≤ f₃ S) (hf₄ : ∀ S, 0 ≤ f₄ S)
    (hsum : (∑ S ∈ U.powerset, bernWeight U p S * f₁ S) +
            (∑ S ∈ U.powerset, bernWeight U p S * f₂ S) +
            (∑ S ∈ U.powerset, bernWeight U p S * f₃ S) +
            (∑ S ∈ U.powerset, bernWeight U p S * f₄ S) < 1) :
    ∃ S ∈ U.powerset, f₁ S < 1 ∧ f₂ S < 1 ∧ f₃ S < 1 ∧ f₄ S < 1 := by
  have hEtotal :
      ∑ S ∈ U.powerset, bernWeight U p S * (f₁ S + f₂ S + f₃ S + f₄ S) < 1 := by
    have hsplit :
        ∑ S ∈ U.powerset, bernWeight U p S * (f₁ S + f₂ S + f₃ S + f₄ S) =
          (∑ S ∈ U.powerset, bernWeight U p S * f₁ S) +
          (∑ S ∈ U.powerset, bernWeight U p S * f₂ S) +
          (∑ S ∈ U.powerset, bernWeight U p S * f₃ S) +
          (∑ S ∈ U.powerset, bernWeight U p S * f₄ S) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  rcases exists_lt_of_sum_bernWeight_lt U p hp0 hp1
    (fun S => f₁ S + f₂ S + f₃ S + f₄ S) 1 hEtotal with ⟨S, hSpow, hΦ⟩
  exact ⟨S, hSpow,
    by linarith [hf₂ S, hf₃ S, hf₄ S],
    by linarith [hf₁ S, hf₃ S, hf₄ S],
    by linarith [hf₁ S, hf₂ S, hf₄ S],
    by linarith [hf₁ S, hf₂ S, hf₃ S]⟩

/-! ### Section 3: Abstract K-Uniform Hypergraphs & Rödl Nibble -/

/-- The set of hyperedges in `E` incident to a vertex `v`. -/
def incV {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (v : α) :
    Finset (Finset α) :=
  E.filter (fun e => v ∈ e)

/-- The degree of a vertex `v` in a hypergraph edge family `E`. -/
def deg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (v : α) : ℕ :=
  (incV E v).card

/-- The codegree of two vertices `u, v` in a hypergraph edge family `E`. -/
def codeg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (u v : α) : ℕ :=
  (E.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- The set of hyperedges in `E` intersecting a given hyperedge `e`. -/
def incE {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (e : Finset α) :
    Finset (Finset α) :=
  E.filter (fun f => ¬ Disjoint e f)

/-- A matching `M` in a hypergraph edge family `E` is a sub-family of pairwise disjoint edges. -/
def IsMatching {α : Type*} [DecidableEq α]
    (E M : Finset (Finset α)) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- A `K`-uniform hypergraph `(V, E)` that is nearly `D`-regular (average degree at least
`(1 - γ) * D`, max degree at most `D`) with pairwise codegrees at most `β * D`. -/
structure GoodHypergraph {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (K : ℕ) (D γ β : ℝ) : Prop where
  sub : ∀ e ∈ E, e ⊆ V
  unif : ∀ e ∈ E, e.card = K
  deg_le : ∀ v ∈ V, (deg E v : ℝ) ≤ D
  codeg_le : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (codeg E u v : ℝ) ≤ β * D
  edge_ge : (1 - γ) * D * (V.card : ℝ) ≤ (K : ℝ) * (E.card : ℝ)

lemma incV_inter_eq {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (u v : α) :
    incV E u ∩ incV E v = E.filter (fun e => u ∈ e ∧ v ∈ e) := by
  ext e
  simp [incV, and_left_comm, and_assoc]

/-- Reusable hypergraph uncovered-vertex equivalence:
for any sub-family `N ⊆ E`, the uncovered vertices `V \ N.biUnion id` are precisely those
vertices `v ∈ V` whose incident edge set `incV E v` is disjoint from `N`. -/
lemma sdiff_biUnion_eq_filter_disjoint_incV {α : Type*} [DecidableEq α]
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
lemma filter_subset_sdiff_biUnion_eq_disjoint_incE {α : Type*} [DecidableEq α]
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

/-- Edges incident to `e` but not containing `v` decompose as the union of
`incV E u \ incV E v` over all `u ∈ e.erase v`. -/
lemma incE_sdiff_incV_eq_biUnion {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (e : Finset α) (v : α) :
    incE E e \ incV E v = (e.erase v).biUnion (fun u => incV E u \ incV E v) := by
  ext f
  simp only [Finset.mem_sdiff, incE, incV, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_erase, not_disjoint_iff_exists]
  constructor
  · rintro ⟨⟨hfE, u, hue, huf⟩, hnot⟩
    have huv : u ≠ v := fun h => hnot ⟨hfE, h ▸ huf⟩
    exact ⟨u, ⟨huv, hue⟩, ⟨hfE, huf⟩, hnot⟩
  · rintro ⟨u, ⟨_, hue⟩, ⟨hfE, huf⟩, hnot⟩
    exact ⟨⟨hfE, u, hue, huf⟩, hnot⟩

/-- For an uncovered vertex `v ∈ V \ N.biUnion id` in a hypergraph `(V, E)`, the clean edges
incident to `v` that stay inside `V \ N.biUnion id` are precisely those `e ∈ E_clean` with
`v ∈ e` whose external neighborhood `incE E e \ incV E v` is disjoint from `N`. -/
lemma filter_incV_subset_sdiff_biUnion_eq {α : Type*} [DecidableEq α]
    {V : Finset α} {E E_clean N : Finset (Finset α)}
    (hsub : ∀ e ∈ E, e ⊆ V) (hclean : E_clean ⊆ E) (hNE : N ⊆ E)
    {v : α} (hv_uncov : v ∈ V \ N.biUnion id) :
    E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id) =
      (E_clean.filter (fun e => v ∈ e)).filter (fun e => Disjoint (incE E e \ incV E v) N) := by
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hec, hve, hesub⟩
    refine ⟨⟨hec, hve⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro f hf hfN
    have hfinc := (Finset.mem_sdiff.mp hf).1
    rcases not_disjoint_iff_exists.mp (Finset.mem_filter.mp hfinc).2 with ⟨u, hue, huf⟩
    exact (Finset.mem_sdiff.mp (hesub hue)).2 (Finset.mem_biUnion.mpr ⟨f, hfN, huf⟩)
  · rintro ⟨⟨hec, hve⟩, hdisj⟩
    refine ⟨hec, hve, ?_⟩
    have heE : e ∈ E := hclean hec
    intro u hue
    refine Finset.mem_sdiff.mpr ⟨hsub e heE hue, ?_⟩
    intro hu_cov
    rcases Finset.mem_biUnion.mp hu_cov with ⟨f, hfN, huf⟩
    by_cases hvf : v ∈ f
    · exact (Finset.mem_sdiff.mp hv_uncov).2 (Finset.mem_biUnion.mpr ⟨f, hfN, hvf⟩)
    · have hfF : f ∈ incE E e \ incV E v := by
        rw [Finset.mem_sdiff, incE, incV, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨hNE hfN, not_disjoint_iff_exists.mpr ⟨u, hue, huf⟩⟩, fun h => hvf h.2⟩
      exact Finset.disjoint_left.mp hdisj hfF hfN

/-- Deleting a vertex subset `B ⊆ U` from a hypergraph `(V, E)` of maximum degree at most `D`
removes at most `D * |B|` edges from any sub-family `E_clean ⊆ E` lying inside `U`. -/
lemma card_filter_subset_sdiff_ge {α : Type*} [DecidableEq α]
    {V U B : Finset α} {E E_clean : Finset (Finset α)} {D : ℝ}
    (hclean : E_clean ⊆ E) (hU : U ⊆ V) (hB : B ⊆ U)
    (hdeg : ∀ v ∈ V, (deg E v : ℝ) ≤ D) :
    ((E_clean.filter (fun e => e ⊆ U)).card : ℝ) - D * (B.card : ℝ) ≤
      ((E_clean.filter (fun e => e ⊆ U \ B)).card : ℝ) := by
  have hsub : E_clean.filter (fun e => e ⊆ U \ B) ⊆ E_clean.filter (fun e => e ⊆ U) := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_filter.mpr ⟨he.1, he.2.trans Finset.sdiff_subset⟩
  have hdiff_sub :
      (E_clean.filter (fun e => e ⊆ U)) \ (E_clean.filter (fun e => e ⊆ U \ B)) ⊆
        B.biUnion (fun v => incV E v) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hm := Finset.mem_filter.mp he.1
    have hnot : ¬ e ⊆ U \ B := fun h => he.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
    rw [not_subset_iff_exists] at hnot
    rcases hnot with ⟨v, hve, hvnot⟩
    have hvU : v ∈ U := hm.2 hve
    have hvB : v ∈ B := by
      by_contra h
      exact hvnot (Finset.mem_sdiff.mpr ⟨hvU, h⟩)
    exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr ⟨hclean hm.1, hve⟩⟩
  have hdiff_le :
      (((E_clean.filter (fun e => e ⊆ U)) \ (E_clean.filter (fun e => e ⊆ U \ B))).card : ℝ) ≤
        D * (B.card : ℝ) := by
    have h1 :
        (((E_clean.filter (fun e => e ⊆ U)) \ (E_clean.filter (fun e => e ⊆ U \ B))).card : ℝ) ≤
          ∑ v ∈ B, (deg E v : ℝ) := by
      exact_mod_cast (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    calc
      (((E_clean.filter (fun e => e ⊆ U)) \ (E_clean.filter (fun e => e ⊆ U \ B))).card : ℝ)
          ≤ ∑ _v ∈ B, D :=
        h1.trans (Finset.sum_le_sum fun v hv => hdeg v (hU (hB hv)))
      _ = D * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit :
      (((E_clean.filter (fun e => e ⊆ U)) \ (E_clean.filter (fun e => e ⊆ U \ B))).card : ℝ) +
        ((E_clean.filter (fun e => e ⊆ U \ B)).card : ℝ) =
        ((E_clean.filter (fun e => e ⊆ U)).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_of_subset hsub
  linarith

/-- Handshaking lemma for a `K`-uniform hypergraph: the sum of vertex degrees equals `K * |E|`. -/
lemma sum_deg_eq {α : Type*} [DecidableEq α]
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

/-- Incidence upper bound `K * |E| ≤ D * |V|` for a `K`-uniform hypergraph of max degree `≤ D`. -/
lemma uniform_edge_card_le_of_deg_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D : ℝ}
    (hsub : ∀ e ∈ E, e ⊆ V) (hunif : ∀ e ∈ E, e.card = K)
    (hdeg : ∀ v ∈ V, (deg E v : ℝ) ≤ D) :
    (K : ℝ) * (E.card : ℝ) ≤ D * (V.card : ℝ) := by
  have h1 : (∑ v ∈ V, (deg E v : ℝ)) = (K : ℝ) * (E.card : ℝ) := by
    exact_mod_cast sum_deg_eq hsub hunif
  have h2 : ∑ v ∈ V, (deg E v : ℝ) ≤ ∑ _v ∈ V, D :=
    Finset.sum_le_sum fun v hv => hdeg v hv
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
  linarith

/-- In a `GoodHypergraph`, every edge `e ∈ E` intersects at most `K * D` edges of `E`. -/
lemma card_incE_le {α : Type*} [DecidableEq α]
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

/-- Lower bound on the vertex count of a non-empty `GoodHypergraph` in terms of the codegree
ratio `β`, written in the quadratic form `|V| ≤ 2 * β * |V| ^ 2`. -/
lemma card_V_le_two_mul_beta_sq {α : Type*} [DecidableEq α]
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

/-- Two-sided expectation bounds for the number of uncovered vertices after a `Bernoulli(ε / D)`
nibble step in a `GoodHypergraph`. -/
lemma nibble_expect_uncov_bounds {α : Type*} [DecidableEq α]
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

/-- Second-moment (variance) bound on the number of uncovered vertices after a `Bernoulli(ε / D)`
nibble step in a `GoodHypergraph`. -/
lemma nibble_var_uncov_le {α : Type*} [DecidableEq α]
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
  have hrew :
      ∑ N ∈ E.powerset, bernWeight E p N * (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 =
        ∑ N ∈ E.powerset,
          bernWeight E p N * (((V.filter (fun v => Disjoint (incV E v) N)).card : ℝ) - μV) ^ 2 :=
    Finset.sum_congr rfl fun N hN => by
      rw [sdiff_biUnion_eq_filter_disjoint_incV V E N (Finset.mem_powerset.mp hN)]
  rw [hrew]
  dsimp only [μV, deg]
  rw [sum_bernWeight_var_disjoint E V (incV E) p (fun v _ => Finset.filter_subset _ E)]
  have hterm : ∀ u ∈ V, ∀ v ∈ V,
      (1 - p) ^ (incV E u ∪ incV E v).card - (1 - p) ^ ((incV E u).card + (incV E v).card) ≤
        if u = v then 1 else β * ε := by
    intro u hu v hv
    split_ifs with huv
    · exact one_sub_pow_sub_le_one hp0 hp1 _ _
    · have hsub := one_sub_pow_union_sub_add_le hp0 hp1 (incV E u) (incV E v)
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
  have hsum_eval := double_sum_ite_eq_le V (show 0 ≤ β * ε by positivity)
  have hVsq : (V.card : ℝ) ≤ 2 * β * (V.card : ℝ) ^ 2 :=
    card_V_le_two_mul_beta_sq hH hK hV (by linarith) hγ hβ
  have hβsq : β * ε * (V.card : ℝ) ^ 2 ≤ β * (V.card : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ β * (V.card : ℝ) ^ 2)
    have hring : β * (V.card : ℝ) ^ 2 * ε = β * ε * (V.card : ℝ) ^ 2 := by ring
    linarith
  linarith

/-- The isolated matching extracted from a sampled sub-family `N ⊆ E`: edges in `N` that are
disjoint from every other edge in `N`. -/
def isoMatching {α : Type*} [DecidableEq α]
    (E N : Finset (Finset α)) : Finset (Finset α) :=
  N.filter (fun e => Disjoint (incE E e \ {e}) N)

/-- For any sub-family `N ⊆ E`, `isoMatching E N` is a valid matching in `E`. -/
lemma isoMatching_isMatching {α : Type*} [DecidableEq α]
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

/-- Expected vertex-waste upper bound for discarding intersecting edges in a `Bernoulli(ε / D)`
nibble sample `N ⊆ E`. -/
lemma nibble_expect_waste_matching {α : Type*} [DecidableEq α]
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
  have hEN : ∑ N ∈ E.powerset, bernWeight E p N * (N.card : ℝ) = (E.card : ℝ) * p :=
    sum_bernWeight_card E p
  have hEM_eq :
      ∑ N ∈ E.powerset, bernWeight E p N * ((isoMatching E N).card : ℝ) =
        ∑ e ∈ E, p * (1 - p) ^ (incE E e \ {e}).card :=
    sum_bernWeight_card_mem_disjoint E (fun e => incE E e \ {e}) p
      (fun _ _ => Finset.sdiff_subset.trans (Finset.filter_subset _ E)) (fun _ _ => by simp)
  have hEM : (E.card : ℝ) * p * (1 - (K : ℝ) * ε) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((isoMatching E N).card : ℝ) := by
    rw [hEM_eq]
    calc
      (E.card : ℝ) * p * (1 - (K : ℝ) * ε) = ∑ _e ∈ E, p * (1 - (K : ℝ) * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ E, p * (1 - p) ^ (incE E e \ {e}).card := by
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
  have hdiff : ∀ N : Finset (Finset α),
      ((N \ isoMatching E N).card : ℝ) = (N.card : ℝ) - ((isoMatching E N).card : ℝ) := by
    intro N
    have hreal : ((N \ isoMatching E N).card : ℝ) + ((isoMatching E N).card : ℝ) = (N.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_of_subset (Finset.filter_subset _ N)
    linarith
  have hKE_le : (K : ℝ) * (E.card : ℝ) ≤ D * (V.card : ℝ) :=
    uniform_edge_card_le_of_deg_le hH.sub hH.unif hH.deg_le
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

/-- Upper bound on the pairwise overlap sum of `(incV E u \ incV E v)` over distinct vertices
`u, w ∈ e.erase v` in a `GoodHypergraph`. -/
lemma nibble_sum_inter_incV_sdiff_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    {v : α} {e : Finset α} (he : e ∈ E) (hve : v ∈ e) :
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

/-- Lower bound on the external neighborhood size `|incE E e \ incV E v|` of a clean hyperedge
`e ∈ E` containing `v`. -/
lemma nibble_card_F_ge {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β α_def : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    {v : α} {e : Finset α} (he : e ∈ E) (hve : v ∈ e)
    (hclean : ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ)) :
    (((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β) * D ≤
      ((incE E e \ incV E v).card : ℝ) := by
  rw [incE_sdiff_incV_eq_biUnion E e v]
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
  have hsum2 := nibble_sum_inter_incV_sdiff_le hH hK he hve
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

/-- For two edges `e₁, e₂ ∈ E` that only possibly share `v`, the number of hyperedges avoiding `v`
that meet both `e₁` and `e₂` is at most `K ^ 2 * β * D`. -/
lemma card_inter_incE_sdiff_incV_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    {v : α} {e₁ e₂ : Finset α} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (hdisj : Disjoint (e₁.erase v) (e₂.erase v)) :
    (((incE E e₁ \ incV E v) ∩ (incE E e₂ \ incV E v)).card : ℝ) ≤
      (K : ℝ) ^ 2 * β * D := by
  have hinter_sub : (incE E e₁ \ incV E v) ∩ (incE E e₂ \ incV E v) ⊆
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
  have h1 : ((incE E e₁ \ incV E v) ∩ (incE E e₂ \ incV E v)).card ≤
      ∑ u₁ ∈ e₁.erase v, ∑ u₂ ∈ e₂.erase v, (incV E u₁ ∩ incV E u₂).card := by
    refine (Finset.card_le_card hinter_sub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have h1r : (((incE E e₁ \ incV E v) ∩ (incE E e₂ \ incV E v)).card : ℝ) ≤
      ∑ u₁ ∈ e₁.erase v, ∑ u₂ ∈ e₂.erase v, ((incV E u₁ ∩ incV E u₂).card : ℝ) := by
    exact_mod_cast h1
  calc
    (((incE E e₁ \ incV E v) ∩ (incE E e₂ \ incV E v)).card : ℝ)
        ≤ ∑ u₁ ∈ e₁.erase v, ∑ _u₂ ∈ e₂.erase v, (β * D) := by
          refine h1r.trans (Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => ?_)
          rw [incV_inter_eq]
          have hne : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj hu₁ (h ▸ hu₂)
          exact hH.codeg_le u₁ (hH.sub e₁ he₁ (Finset.mem_of_mem_erase hu₁))
            u₂ (hH.sub e₂ he₂ (Finset.mem_of_mem_erase hu₂)) hne
    _ = ((e₁.erase v).card : ℝ) * ((e₂.erase v).card : ℝ) * (β * D) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (K : ℝ) * (K : ℝ) * (β * D) := by
      have hle1 : ((e₁.erase v).card : ℝ) ≤ (K : ℝ) := by
        rw [← hH.unif e₁ he₁]
        exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₁)
      have hle2 : ((e₂.erase v).card : ℝ) ≤ (K : ℝ) := by
        rw [← hH.unif e₂ he₂]
        exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₂)
      have hprod : ((e₁.erase v).card : ℝ) * ((e₂.erase v).card : ℝ) ≤ (K : ℝ) * (K : ℝ) :=
        mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hprod (mul_nonneg hβ hD)
    _ = (K : ℝ) ^ 2 * β * D := by ring

/-- For any subset `I ⊆ incV E v` of edges incident to `v ∈ V` and any `e₁ ∈ E`, at most
`K * β * D` edges `e₂ ∈ I` share another vertex besides `v` with `e₁`. -/
lemma card_filter_not_disjoint_erase_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E I : Finset (Finset α)} {K : ℕ} {D γ β : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    {v : α} (hv : v ∈ V) (hI : I ⊆ incV E v) {e₁ : Finset α} (he₁ : e₁ ∈ E) :
    ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ) ≤
      (K : ℝ) * β * D := by
  have hsub : I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v)) ⊆
      (e₁.erase v).biUnion (fun u => incV E u ∩ incV E v) := by
    intro e₂ he₂
    rw [Finset.mem_filter] at he₂
    rcases not_disjoint_iff_exists.mp he₂.2 with ⟨u, hu₁, hu₂⟩
    have he₂inc := Finset.mem_filter.mp (hI he₂.1)
    refine Finset.mem_biUnion.mpr ⟨u, hu₁, ?_⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨he₂inc.1, Finset.mem_of_mem_erase hu₂⟩,
       Finset.mem_filter.mpr ⟨he₂inc.1, he₂inc.2⟩⟩
  have h1 : ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ) ≤
      ∑ u ∈ e₁.erase v, ((incV E u ∩ incV E v).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ)
        ≤ ∑ _u ∈ e₁.erase v, (β * D) := by
          refine h1.trans (Finset.sum_le_sum fun u hu => ?_)
          rw [incV_inter_eq]
          exact hH.codeg_le u (hH.sub e₁ he₁ (Finset.mem_of_mem_erase hu)) v hv
            (Finset.ne_of_mem_erase hu)
    _ = ((e₁.erase v).card : ℝ) * (β * D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (β * D) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hβ hD)
      rw [← hH.unif e₁ he₁]
      exact_mod_cast Finset.card_le_card (Finset.erase_subset v e₁)
    _ = (K : ℝ) * β * D := by ring

/-- Variance upper bound for the surviving clean degree of a vertex `v ∈ V` after a
`Bernoulli(ε / D)` nibble step. -/
lemma nibble_var_Xv_le {α : Type*} [DecidableEq α]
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
  have hsubI : I ⊆ incV E v := fun e he =>
    Finset.mem_filter.mpr ⟨hclean_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  have hI_le : (I.card : ℝ) ≤ D :=
    (by exact_mod_cast Finset.card_le_card hsubI : (I.card : ℝ) ≤ (deg E v : ℝ)).trans
      (hH.deg_le v hv)
  have hterm : ∀ e₁ ∈ I, ∀ e₂ ∈ I,
      (1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card) ≤
        if Disjoint (e₁.erase v) (e₂.erase v) then (K : ℝ) ^ 2 * β * ε else 1 := by
    intro e₁ he₁ e₂ he₂
    have he₁E : e₁ ∈ E := hclean_sub (Finset.mem_filter.mp he₁).1
    have he₂E : e₂ ∈ E := hclean_sub (Finset.mem_filter.mp he₂).1
    split_ifs with hdisj
    · have hsub := one_sub_pow_union_sub_add_le hp0 hp1 (F e₁) (F e₂)
      have hinter_card : ((F e₁ ∩ F e₂).card : ℝ) ≤ (K : ℝ) ^ 2 * β * D :=
        card_inter_incE_sdiff_incV_le hH (by linarith) hβ he₁E he₂E hdisj
      calc
        (1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card)
            ≤ ((F e₁ ∩ F e₂).card : ℝ) * p := hsub
        _ ≤ ((K : ℝ) ^ 2 * β * D) * (ε / D) := mul_le_mul_of_nonneg_right hinter_card hp0
        _ = (K : ℝ) ^ 2 * β * ε := by field_simp [hDne]
    · exact one_sub_pow_sub_le_one hp0 hp1 _ _
  have hsum_le :
      ∑ e₁ ∈ I, ∑ e₂ ∈ I,
        ((1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card)) ≤
      ∑ e₁ ∈ I, ((I.card : ℝ) * ((K : ℝ) ^ 2 * β * ε) +
        ((I.filter (fun e₂ => ¬ Disjoint (e₁.erase v) (e₂.erase v))).card : ℝ)) :=
    Finset.sum_le_sum fun e₁ he₁ =>
      sum_le_card_mul_add_filter_not I (fun e₂ => Disjoint (e₁.erase v) (e₂.erase v))
        (by positivity) (fun e₂ he₂ => hterm e₁ he₁ e₂ he₂)
  calc
    ∑ e₁ ∈ I, ∑ e₂ ∈ I,
        ((1 - p) ^ (F e₁ ∪ F e₂).card - (1 - p) ^ ((F e₁).card + (F e₂).card))
        ≤ ∑ _e₁ ∈ I, (D * ((K : ℝ) ^ 2 * β * ε) + (K : ℝ) * β * D) := by
          refine hsum_le.trans (Finset.sum_le_sum fun e₁ he₁ => ?_)
          have h1 : (I.card : ℝ) * ((K : ℝ) ^ 2 * β * ε) ≤ D * ((K : ℝ) ^ 2 * β * ε) :=
            mul_le_mul_of_nonneg_right hI_le (by positivity)
          have hbad := card_filter_not_disjoint_erase_le hH (by linarith) hβ hv hsubI
            (hclean_sub (Finset.mem_filter.mp he₁).1)
          linarith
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

/-- Expected surviving clean degree upper bound for a vertex `v ∈ V` after a `Bernoulli(ε / D)`
nibble step. -/
lemma nibble_expect_deg_surviving_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def σ : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    (hD : 1 ≤ D) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 < α_def) (hσ1 : σ ≤ 1 / 4)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    {v : α} (hv : v ∈ V) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let I := E_clean.filter (fun e => v ∈ e)
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let Δ := (σ / 2) * D * Real.exp (-((K : ℝ) - 1) * ε)
    ∑ e ∈ I, (1 - p) ^ (incE E e \ incV E v).card ≤ D' - Δ := by
  intro p E_clean I D' Δ
  have hDne : D ≠ 0 := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  let cF := ((K : ℝ) - 1) * (1 - α_def) - (K : ℝ) ^ 2 * β
  let ξ := (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε
  have hξ0 : 0 ≤ ξ :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) hα.le) (mul_nonneg (sq_nonneg _) hβ)) hε0.le
  have hξ_le : ξ ≤ σ / 4 := hξ
  have hξ_half : ξ ≤ 1 / 2 := by linarith
  have hexp_ξ : Real.exp ξ ≤ 1 + σ / 2 := by
    have := exp_le_one_add_two_mul hξ0 hξ_half
    linarith
  have hterm_μ : ∀ e ∈ I, (1 - p) ^ (incE E e \ incV E v).card ≤ Real.exp (-cF * ε) := by
    intro e he
    have hem := Finset.mem_filter.mp he
    have hec := Finset.mem_filter.mp hem.1
    have hFge := nibble_card_F_ge hH hK (by linarith) hβ hec.1 hem.2 hec.2
    have hpow := one_sub_pow_le_exp hp1 (incE E e \ incV E v).card
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hmul : cF * ε ≤ ((incE E e \ incV E v).card : ℝ) * p := by
      calc
        cF * ε = (cF * D) * (ε / D) := by field_simp [hDne]
        _ ≤ ((incE E e \ incV E v).card : ℝ) * p := mul_le_mul_of_nonneg_right hFge hp0
    linarith
  have hI_le : (I.card : ℝ) ≤ D := by
    have hsub : I ⊆ incV E v := fun e he =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
        (Finset.mem_filter.mp he).2⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (I.card : ℝ) ≤ (deg E v : ℝ)).trans
      (hH.deg_le v hv)
  have hμ1 : ∑ e ∈ I, (1 - p) ^ (incE E e \ incV E v).card ≤ D * Real.exp (-cF * ε) := by
    calc
      ∑ e ∈ I, (1 - p) ^ (incE E e \ incV E v).card
          ≤ ∑ _e ∈ I, Real.exp (-cF * ε) := Finset.sum_le_sum hterm_μ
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

/-- Per-vertex Chebyshev upper bound on the probability that an uncovered vertex `v ∈ V`
has surviving clean degree strictly exceeding `D'` after a `Bernoulli(ε / D)` nibble step. -/
lemma nibble_prob_bad_vertex_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def σ : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    (hD : 1 ≤ D) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hα : 0 < α_def) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    {v : α} (hv : v ∈ V) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let B : Finset (Finset α) → Finset α := fun N =>
      (V \ N.biUnion id).filter (fun u =>
        D' < ((E_clean.filter (fun e => u ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0) ≤
      16 * (K : ℝ) ^ 2 * β / σ ^ 2 := by
  intro p E_clean D' B
  have hDne : D ≠ 0 := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_le1 : ε ≤ 1 := by nlinarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  let I := E_clean.filter (fun e => v ∈ e)
  let F : Finset α → Finset (Finset α) := fun e => incE E e \ incV E v
  let μ := ∑ e ∈ I, (1 - p) ^ (F e).card
  let Δ := (σ / 2) * D * Real.exp (-((K : ℝ) - 1) * ε)
  have hΔpos : 0 < Δ := by positivity
  have hμ_le : μ ≤ D' - Δ :=
    nibble_expect_deg_surviving_le hH hK hD hβ hε0 hε_le1 hα hσ1 hξ hv
  have hEclean : E_clean ⊆ E := Finset.filter_subset _ E
  have hpt : ∀ N ∈ E.powerset,
      (if v ∈ B N then (1 : ℝ) else 0) ≤
        (((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2 / Δ ^ 2 := by
    intro N hN
    have hNE : N ⊆ E := Finset.mem_powerset.mp hN
    split_ifs with hvB
    · have hvBm := Finset.mem_filter.mp hvB
      have hdeg_gt : D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ) :=
        hvBm.2
      have hfilt_eq : E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id) =
          I.filter (fun e => Disjoint (F e) N) :=
        filter_incV_subset_sdiff_biUnion_eq hH.sub hEclean hNE hvBm.1
      rw [hfilt_eq] at hdeg_gt
      have hgap : Δ ≤ ((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ := by linarith
      rw [le_div_iff₀ (sq_pos_of_pos hΔpos), one_mul]
      nlinarith
    · positivity
  have hvar := nibble_var_Xv_le hH hEclean hD hβ hε0 hε_le1 hv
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
            (((I.filter (fun e => Disjoint (F e) N)).card : ℝ) - μ) ^ 2) / Δ ^ 2 :=
        sum_bernWeight_div E p _ _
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

/-- Expected number of over-degree bad vertices `B(N)` after a `Bernoulli(ε / D)` nibble step. -/
lemma nibble_expect_bad_le {α : Type*} [DecidableEq α]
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
  calc
    ∑ v ∈ V, ∑ N ∈ E.powerset, bernWeight E p N * (if v ∈ B N then (1 : ℝ) else 0)
        ≤ ∑ _v ∈ V, (16 * (K : ℝ) ^ 2 * β / σ ^ 2) :=
          Finset.sum_le_sum fun v hv =>
            nibble_prob_bad_vertex_le hH hK hD hβ hε0 hε1 hα hσ0 hσ1 hξ hv
    _ = (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Reusable hypergraph degree-defect cleanup bound:
removing all edges incident to vertices with degree `< (1 - α_def) * D` from a `GoodHypergraph`
preserves at least `(1 - γ * (1 + K / α_def)) * D * |V| / K` clean edges. -/
lemma nibble_clean_edges_lower_bound {α : Type*} [DecidableEq α]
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

/-- Lower bound on the expected surviving clean-edge incidence `E[K * |E_raw(N)|]`
after a `Bernoulli(ε / D)` nibble step, before removing over-degree bad vertices. -/
lemma nibble_expect_raw_edges_ge {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def γ' : ℝ}
    (hH : GoodHypergraph V E K D γ β)
    (hD : 1 ≤ D) (hγ0 : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 < α_def) (hγ'1 : γ' ≤ 1 / 4)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
    (hD_err : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let E_raw : Finset (Finset α) → Finset (Finset α) := fun N =>
      E_clean.filter (fun e => e ⊆ V \ N.biUnion id)
    (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) := by
  intro p E_clean E_raw
  have hEclean : (1 - γ * (1 + (K : ℝ) / α_def)) * D * (V.card : ℝ) ≤
      (K : ℝ) * (E_clean.card : ℝ) :=
    nibble_clean_edges_lower_bound hH hD hα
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
  have hfac0 : 0 ≤ 1 - (K : ℝ) * ε ^ 2 / D := by linarith
  have hpt_raw : ∀ e ∈ E_clean,
      Real.exp (-(K : ℝ) * ε) * (1 - (K : ℝ) * ε ^ 2 / D) ≤ (1 - p) ^ (incE E e).card := by
    intro e hec
    have heE : e ∈ E := (Finset.mem_filter.mp hec).1
    exact exp_neg_mul_le_one_sub_div_pow hD hε0.le hε1 (card_incE_le hH heE) hfac0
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

/-- Lower bound on the expected surviving edge incidence `E[K * |E'(N)|]` after removing
both covered vertices and over-degree bad vertices `B(N)`. -/
lemma nibble_expect_surviving_edges_ge {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε α_def σ γ' : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hK : 2 ≤ K)
    (hD : 1 ≤ D) (hγ0 : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hα : 0 < α_def) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4) (hγ'1 : γ' ≤ 1 / 4)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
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
    (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) := by
  intro p E_clean D' B V' E'
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_le1 : ε ≤ 1 := by nlinarith
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  let E_raw : Finset (Finset α) → Finset (Finset α) := fun N =>
    E_clean.filter (fun e => e ⊆ V \ N.biUnion id)
  have hEraw :
      (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
        ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ)) :=
    nibble_expect_raw_edges_ge hH hD hγ0 hε0 hε_le1 hα hγ'1 hγ_clean hD_err
  have hloss : ∀ N, ((E_raw N).card : ℝ) - D * ((B N).card : ℝ) ≤ ((E' N).card : ℝ) := fun N =>
    card_filter_subset_sdiff_ge (Finset.filter_subset _ E) Finset.sdiff_subset
      (Finset.filter_subset _ _) hH.deg_le
  have hEB : ∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ) ≤
      (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ) :=
    nibble_expect_bad_le hH hK hD hβ hε0 hε1 hα hσ0 hσ1 hξ
  have hsum1 :
      (∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E_raw N).card : ℝ))) -
        (K : ℝ) * D * (∑ N ∈ E.powerset, bernWeight E p N * ((B N).card : ℝ)) ≤
      ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) := by
    refine sum_bernWeight_sub_mul_le E p ((K : ℝ) * D) hp0 hp1 _ _ _ fun N _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hloss N) (Nat.cast_nonneg (α := ℝ) K)
    have hring : (K : ℝ) * (((E_raw N).card : ℝ) - D * ((B N).card : ℝ)) =
        (K : ℝ) * ((E_raw N).card : ℝ) - (K : ℝ) * D * ((B N).card : ℝ) := by ring
    linarith
  have hBterm :
      (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) ≤
        (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by
    have hab := mul_le_mul_exp_neg_of_two_mul_le
      (a := (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2)) (b := γ' / 1000)
      (x := (K : ℝ) * ε) (y := D * (V.card : ℝ))
      (by positivity) (by positivity) hε1 (by positivity) (by rw [← mul_assoc]; exact hB_err)
    have hL : (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (D * (V.card : ℝ)) =
        (K : ℝ) * D * ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) := by ring
    have hR : (γ' / 1000) * Real.exp (-((K : ℝ) * ε)) * (D * (V.card : ℝ)) =
        (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by
      rw [show -((K : ℝ) * ε) = -(K : ℝ) * ε by ring]; ring
    linarith
  have hKD0 : 0 ≤ (K : ℝ) * D := by positivity
  have hEBmul := mul_le_mul_of_nonneg_left hEB hKD0
  have hring : (1 - 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) -
      (γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) =
      (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by ring
  linarith

/-- Upper bound on the expected cardinality of any residual vertex subset `V'(N) ⊆ V \ N.biUnion id`
after a `Bernoulli(ε / D)` nibble step. -/
lemma nibble_expect_residual_vertices_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ} {D γ β ε : ℝ}
    (hH : GoodHypergraph V E K D γ β)
    (hD : 1 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (V' : Finset (Finset α) → Finset α)
    (hV'_sub : ∀ N ∈ E.powerset, V' N ⊆ V \ N.biUnion id) :
    let p := ε / D
    ∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ) ≤
      Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) := by
  intro p
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc
    ∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ)
        ≤ ∑ N ∈ E.powerset, bernWeight E p N * ((V \ N.biUnion id).card : ℝ) :=
      Finset.sum_le_sum fun N hN =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hV'_sub N hN))
          (bernWeight_nonneg hp0 hp1)
    _ = ∑ N ∈ E.powerset, bernWeight E p N * ((V.filter (fun v => Disjoint (incV E v) N)).card : ℝ) :=
      Finset.sum_congr rfl fun N hN => by
        rw [sdiff_biUnion_eq_filter_disjoint_incV V E N (Finset.mem_powerset.mp hN)]
    _ = ∑ v ∈ V, (1 - p) ^ deg E v :=
      sum_bernWeight_card_disjoint E V (incV E) p (fun v _ => Finset.filter_subset _ E)
    _ ≤ Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) :=
      (nibble_expect_uncov_bounds hH hD hε0 hε1).2

/-- Combines the updated target degree `D' = (1 + σ) * D * exp(-(K - 1) * ε)` with the
uncovered-vertex factor `exp(-ε) * (1 + 2 * ε * γ)`, yielding both the product upper bound
and the comparison `D * exp(-K * ε) ≤ D'`. -/
lemma nibble_deg_exp_product_bounds {K : ℕ} {D ε σ γ γ' : ℝ}
    (hD : 0 ≤ D) (hε0 : 0 ≤ ε) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ γ' / 1000) (hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000) :
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    D' * (Real.exp (-ε) * (1 + 2 * ε * γ)) ≤
      (1 + 2 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) ∧
    D * Real.exp (-(K : ℝ) * ε) ≤ D' := by
  intro D'
  constructor
  · have heq : D' * (Real.exp (-ε) * (1 + 2 * ε * γ)) =
        ((1 + σ) * (1 + 2 * ε * γ)) * (D * Real.exp (-(K : ℝ) * ε)) := by
      dsimp only [D']
      have : Real.exp (-((K : ℝ) - 1) * ε) * Real.exp (-ε) = Real.exp (-(K : ℝ) * ε) := by
        rw [← Real.exp_add]; ring_nf
      calc
        (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) * (Real.exp (-ε) * (1 + 2 * ε * γ))
            = (1 + σ) * (1 + 2 * ε * γ) * (D * (Real.exp (-((K : ℝ) - 1) * ε) * Real.exp (-ε))) := by ring
        _ = (1 + σ) * (1 + 2 * ε * γ) * (D * Real.exp (-(K : ℝ) * ε)) := by rw [this]
    rw [heq]
    have hcoeff : (1 + σ) * (1 + 2 * ε * γ) ≤ 1 + 2 * γ' / 1000 := by
      have hring : (1 + σ) * (1 + 2 * ε * γ) = 1 + σ + 2 * ε * γ * (1 + σ) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hD (Real.exp_pos _).le)
  · dsimp only [D']
    have h1 : Real.exp (-(K : ℝ) * ε) ≤ Real.exp (-((K : ℝ) - 1) * ε) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : D * Real.exp (-((K : ℝ) - 1) * ε) ≤ (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) := by
      have h3 : 1 * (D * Real.exp (-((K : ℝ) - 1) * ε)) ≤
          (1 + σ) * (D * Real.exp (-((K : ℝ) - 1) * ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hD (Real.exp_pos _).le)
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hD).trans h2

/-- Expected edge-incidence deficit upper bound `E[D' * |V'(N)| - K * |E'(N)|]` after a
`Bernoulli(ε / D)` nibble step. -/
lemma nibble_expect_deficit_le {α : Type*} [DecidableEq α]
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
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hε_half : ε ≤ 1 / 2 := by nlinarith
  have hD'pos : 0 < D' := by positivity
  have hEV' : ∑ N ∈ E.powerset, bernWeight E p N * ((V' N).card : ℝ) ≤
      Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) :=
    nibble_expect_residual_vertices_le hH hD hε0 hε_half V' (fun _ _ => Finset.sdiff_subset)
  have hEE' :
      (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) ≤
        ∑ N ∈ E.powerset, bernWeight E p N * ((K : ℝ) * ((E' N).card : ℝ)) :=
    nibble_expect_surviving_edges_ge hH hK hD hγ0 hβ hε0 hε1 hα hσ0
      (by linarith) hγ'1 hγ_clean hD_err hξ hB_err
  have hprod :
      D' * (Real.exp (-ε) * (1 + 2 * ε * γ)) ≤
        (1 + 2 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) ∧
      D * Real.exp (-(K : ℝ) * ε) ≤ D' :=
    nibble_deg_exp_product_bounds (by linarith) hε0.le hσ0.le hσ1 hγ_uncov
  have hD'EV' :
      D' * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ)) ≤
        (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hprod.1 (Nat.cast_nonneg (α := ℝ) V.card)
    have hL : D' * (Real.exp (-ε) * (1 + 2 * ε * γ)) * (V.card : ℝ) =
        D' * (Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ)) := by ring
    have hR : (1 + 2 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) * (V.card : ℝ) =
        (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) := by ring
    linarith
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
    have h1 := mul_le_mul_of_nonneg_left hprod.2 (by positivity : 0 ≤ γ' / 200)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) V.card)
    linarith
  have hdiff_ring :
      (1 + 2 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) -
        (1 - 3 * γ' / 1000) * D * Real.exp (-(K : ℝ) * ε) * (V.card : ℝ) =
      (5 * γ' / 1000) * (D * Real.exp (-(K : ℝ) * ε)) * (V.card : ℝ) := by ring
  linarith

/-! #### Main 1-Step Rödl Nibble Theorem -/

/-- For `1 ≤ K`, `0 ≤ D`, `0 ≤ ε`, `K * ε ≤ 1 / 8`, and `0 ≤ σ`, the updated target degree
`(1 + σ) * D * exp(-(K - 1) * ε)` stays at least `D / 2`. -/
lemma nibble_next_deg_ge_half {K : ℕ} {D ε σ : ℝ}
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hε0 : 0 ≤ ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8) (hσ0 : 0 ≤ σ) :
    D / 2 ≤ (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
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
      mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith) hD)

/-- Every vertex `v ∈ V' = (V \ N.biUnion id) \ B` outside the over-degree bad set `B`
has surviving clean degree at most `D'`. -/
lemma nibble_deg_surviving_le {α : Type*} [DecidableEq α]
    (V : Finset α) (E_clean N : Finset (Finset α)) (D' : ℝ) :
    let B := (V \ N.biUnion id).filter (fun v =>
      D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    let V' := (V \ N.biUnion id) \ B
    let E' := E_clean.filter (fun e => e ⊆ V')
    ∀ v ∈ V', (deg E' v : ℝ) ≤ D' := by
  intro B V' E' v hv
  have hvm := Finset.mem_sdiff.mp hv
  have hnotB : ¬ D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ) :=
    fun h => hvm.2 (Finset.mem_filter.mpr ⟨hvm.1, h⟩)
  push Not at hnotB
  have hsub : incV E' v ⊆ E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id) := by
    intro e he
    rw [incV, Finset.mem_filter] at he
    have hem := Finset.mem_filter.mp he.1
    exact Finset.mem_filter.mpr ⟨hem.1, he.2, hem.2.trans Finset.sdiff_subset⟩
  exact (by exact_mod_cast Finset.card_le_card hsub :
    (deg E' v : ℝ) ≤ ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ)).trans
    hnotB

/-- Deterministic vertex-waste bound for a nibble `N ⊆ E` and removed bad set `B`:
the number of vertices lost outside `V' = (V \ N.biUnion id) \ B` and not covered by the
isolated matching `isoMatching E N` is at most `K * |N \ isoMatching E N| + |B|`. -/
lemma nibble_vertex_waste_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E N : Finset (Finset α)} {B : Finset α} {K : ℕ}
    (hunif : ∀ e ∈ E, e.card = K) (hNE : N ⊆ E) :
    let V' := (V \ N.biUnion id) \ B
    (V.card : ℝ) - (V'.card : ℝ) - (K : ℝ) * ((isoMatching E N).card : ℝ) ≤
      (K : ℝ) * ((N \ isoMatching E N).card : ℝ) + (B.card : ℝ) := by
  intro V'
  have hV'_sub : V' ⊆ V := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hdiff_sub : V \ V' ⊆ N.biUnion id ∪ B := by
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
      hunif e (hNE ((Finset.filter_subset _ N) he))
    dsimp only [id]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_NM : ((N \ isoMatching E N).biUnion id).card ≤ K * (N \ isoMatching E N).card := by
    refine Finset.card_biUnion_le.trans ?_
    have hconst : ∀ e ∈ N \ isoMatching E N, e.card = K := fun e he =>
      hunif e (hNE (Finset.mem_sdiff.mp he).1)
    dsimp only [id]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_diff : (V \ V').card ≤
      K * (isoMatching E N).card + K * (N \ isoMatching E N).card + B.card := by
    calc
      (V \ V').card ≤ (N.biUnion id ∪ B).card := Finset.card_le_card hdiff_sub
      _ ≤ (N.biUnion id).card + B.card := Finset.card_union_le _ _
      _ ≤ ((isoMatching E N).biUnion id).card + ((N \ isoMatching E N).biUnion id).card + B.card := by
        rw [hN_split]
        linarith [Finset.card_union_le ((isoMatching E N).biUnion id) ((N \ isoMatching E N).biUnion id)]
      _ ≤ K * (isoMatching E N).card + K * (N \ isoMatching E N).card + B.card := by omega
  have hcard_split : ((V \ V').card : ℝ) + (V'.card : ℝ) = (V.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_of_subset hV'_sub
  have hcard_diff_r : ((V \ V').card : ℝ) ≤
      (K : ℝ) * ((isoMatching E N).card : ℝ) + (K : ℝ) * ((N \ isoMatching E N).card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcard_diff
  linarith

/-- Converts a concentration bound `|u - μV| ≤ (ε / 8) * vcard` around the expected uncovered
count `μV` into explicit bounds `(3 / 4) * vcard ≤ u ≤ (1 - ε / 2) * vcard`. -/
lemma nibble_uncov_card_bounds {u μV vcard ε γ : ℝ}
    (hV0 : 0 ≤ vcard) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 16) (hγ0 : 0 ≤ γ) (hγ_16 : γ ≤ 1 / 16)
    (hμ_lb : (1 - ε) * vcard ≤ μV)
    (hμ_ub : μV ≤ Real.exp (-ε) * (1 + 2 * ε * γ) * vcard)
    (hdiff : |u - μV| ≤ (ε / 8) * vcard) :
    u ≤ (1 - ε / 2) * vcard ∧ (3 / 4) * vcard ≤ u := by
  constructor
  · have hexp_ε := exp_neg_le_one_sub_three_quarters hε0.le (by linarith)
    have hμ_ub' : μV ≤ (1 - 5 * ε / 8) * vcard := by
      have h1 : Real.exp (-ε) * (1 + 2 * ε * γ) ≤ (1 - 3 * ε / 4) * (1 + ε / 8) := by
        have h2γ : 2 * ε * γ ≤ ε / 8 := by
          have := mul_le_mul_of_nonneg_left hγ_16 (show (0 : ℝ) ≤ 2 * ε by linarith)
          linarith
        have hnn : 0 ≤ 1 + 2 * ε * γ := by
          have : 0 ≤ 2 * ε * γ := mul_nonneg (by linarith) hγ0
          linarith
        exact mul_le_mul hexp_ε (by linarith) hnn (by linarith)
      have h2 : (1 - 3 * ε / 4) * (1 + ε / 8) ≤ 1 - 5 * ε / 8 := by
        have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
        have hr : (1 - 5 * ε / 8) - (1 - 3 * ε / 4) * (1 + ε / 8) = 3 * ε ^ 2 / 32 := by ring
        linarith
      have h3 : Real.exp (-ε) * (1 + 2 * ε * γ) * vcard ≤ (1 - 5 * ε / 8) * vcard :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hV0
      exact hμ_ub.trans h3
    have hring : (1 - 5 * ε / 8) * vcard + (ε / 8) * vcard = (1 - ε / 2) * vcard := by ring
    linarith [(abs_le.mp hdiff).2]
  · have h1 := (abs_le.mp hdiff).1
    have hring : (1 - ε) * vcard - (ε / 8) * vcard = (1 - 9 * ε / 8) * vcard := by ring
    have h2 : (3 / 4) * vcard ≤ (1 - 9 * ε / 8) * vcard :=
      mul_le_mul_of_nonneg_right (by linarith) hV0
    linarith

/-- Normalized first- and second-moment expectation bounds for the four bad events in one
Rödl nibble step: uncovered-vertex variance (`≤ 1 / 50`), matching waste (`≤ 1 / 4`),
over-degree bad vertices (`≤ 1 / 50`), and surviving-edge deficit (`≤ 1 / 100`). -/
lemma nibble_norm_expectations_le {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ}
    {ε σ α_def γ β γ' D : ℝ}
    (hK : 2 ≤ K) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1 / 4)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ γ' / 1000) (hα0 : 0 < α_def)
    (hγ0 : 0 < γ) (hγ_16 : γ ≤ 1 / 16)
    (hβ0 : 0 < β) (hβ_le5 : β ≤ ε ^ 2 / 9600)
    (hD1 : 1 ≤ D)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
    (hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000)
    (hDerr : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    (hB_err1 : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 ≤ (K : ℝ) * ε ^ 2 / 50)
    (hB_err2 : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000)
    (hV : V.Nonempty) (hH : GoodHypergraph V E K D γ β) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let B : Finset (Finset α) → Finset α := fun N =>
      (V \ N.biUnion id).filter (fun v =>
        D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    let V' : Finset (Finset α) → Finset α := fun N => (V \ N.biUnion id) \ B N
    let E' : Finset (Finset α) → Finset (Finset α) := fun N =>
      E_clean.filter (fun e => e ⊆ V' N)
    let μV := ∑ v ∈ V, (1 - p) ^ deg E v
    (∑ N ∈ E.powerset, bernWeight E p N *
        ((((V \ N.biUnion id).card : ℝ) - μV) ^ 2 / ((ε / 8) * (V.card : ℝ)) ^ 2)) ≤ 1 / 50 ∧
    (∑ N ∈ E.powerset, bernWeight E p N *
        (((K : ℝ) * ((N \ isoMatching E N).card : ℝ)) / (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ)))) ≤ 1 / 4 ∧
    (∑ N ∈ E.powerset, bernWeight E p N *
        (((B N).card : ℝ) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ)))) ≤ 1 / 50 ∧
    (∑ N ∈ E.powerset, bernWeight E p N *
        ((D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ)) / ((γ' / 2) * D' * (V.card : ℝ)))) ≤
      1 / 100 := by
  intro p E_clean D' B V' E' μV
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hε_le : ε ≤ 1 / 16 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hD'pos : 0 < D' := mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hden1_pos : 0 < ((ε / 8) * (V.card : ℝ)) ^ 2 :=
    sq_pos_of_pos (mul_pos (by linarith) hVpos)
  have hden2_pos : 0 < 4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hKpos) (sq_pos_of_pos hε0)) hVpos
  have hden3_pos : 0 < (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos hKpos (sq_pos_of_pos hε0)) hVpos
  have hden4_pos : 0 < (γ' / 2) * D' * (V.card : ℝ) :=
    mul_pos (mul_pos (by linarith) hD'pos) hVpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hvar := nibble_var_uncov_le hH hK hV hD1 (by linarith) hβ0.le hε0 (by linarith)
    calc
      _ ≤ (3 * β * (V.card : ℝ) ^ 2) / ((ε / 8) * (V.card : ℝ)) ^ 2 :=
        sum_bernWeight_div_le hden1_pos hvar
      _ = 192 * β / ε ^ 2 := by rw [mul_pow, div_pow]; field_simp [hVpos.ne', hε0.ne']; norm_num
      _ ≤ 1 / 50 := by
        have h1 : 192 * β ≤ 192 * (ε ^ 2 / 9600) := by linarith
        rw [div_le_iff₀ (sq_pos_of_pos hε0)]; linarith
  · have hw := nibble_expect_waste_matching hH hD1 hε0 (by linarith)
    calc
      _ ≤ ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) / (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        sum_bernWeight_div_le hden2_pos hw
      _ = 1 / 4 := by field_simp [hKpos.ne', hε0.ne', hVpos.ne']
  · have hB := nibble_expect_bad_le hH hK hD1 hβ0.le hε0 hε1 hα0 hσ0 (by linarith) hξ
    calc
      _ ≤ ((16 * (K : ℝ) ^ 2 * β / σ ^ 2) * (V.card : ℝ)) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        sum_bernWeight_div_le hden3_pos hB
      _ ≤ (((K : ℝ) * ε ^ 2 / 50) * (V.card : ℝ)) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB_err1 hVpos.le) hden3_pos.le
      _ = 1 / 50 := by field_simp [hKpos.ne', hε0.ne', hVpos.ne']
  · have hdef := nibble_expect_deficit_le hH hK hD1 hγ0.le hβ0.le hε0 hε1 hα0 hσ0
      hσ_le hγ'0 hγ'1 hγ_clean hγ_uncov hDerr hξ hB_err2
    calc
      _ ≤ ((γ' / 200) * D' * (V.card : ℝ)) / ((γ' / 2) * D' * (V.card : ℝ)) :=
        sum_bernWeight_div_le hden4_pos hdef
      _ = 1 / 100 := by field_simp [hγ'0.ne', hD'pos.ne', hVpos.ne']; norm_num

/-- Probabilistic existence of a single good nibble sample `N ⊆ E` simultaneously satisfying
uncovered-vertex concentration, small matching waste, few over-degree bad vertices `B(N)`,
and bounded edge-incidence deficit. -/
lemma nibble_exists_good_sample {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {K : ℕ}
    {ε σ α_def γ β γ' D : ℝ}
    (hK : 2 ≤ K) (hε0 : 0 < ε) (hε1 : (K : ℝ) * ε ≤ 1 / 8)
    (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1 / 4)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ γ' / 1000) (hα0 : 0 < α_def)
    (hγ0 : 0 < γ) (hγ_16 : γ ≤ 1 / 16)
    (hβ0 : 0 < β) (hβ_le5 : β ≤ ε ^ 2 / 9600)
    (hD1 : 1 ≤ D)
    (hγ_clean : γ * (1 + (K : ℝ) / α_def) ≤ γ' / 1000)
    (hγ_uncov : 2 * ε * γ * (1 + σ) ≤ γ' / 1000)
    (hDerr : (K : ℝ) * ε ^ 2 / D ≤ γ' / 1000)
    (hξ : (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4)
    (hB_err1 : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 ≤ (K : ℝ) * ε ^ 2 / 50)
    (hB_err2 : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000)
    (hV : V.Nonempty) (hH : GoodHypergraph V E K D γ β) :
    let p := ε / D
    let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
    let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
    let B : Finset (Finset α) → Finset α := fun N =>
      (V \ N.biUnion id).filter (fun v =>
        D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
    let V' : Finset (Finset α) → Finset α := fun N => (V \ N.biUnion id) \ B N
    let E' : Finset (Finset α) → Finset (Finset α) := fun N =>
      E_clean.filter (fun e => e ⊆ V' N)
    let μV := ∑ v ∈ V, (1 - p) ^ deg E v
    ∃ N ∈ E.powerset,
      |((V \ N.biUnion id).card : ℝ) - μV| ≤ (ε / 8) * (V.card : ℝ) ∧
      (K : ℝ) * ((N \ isoMatching E N).card : ℝ) ≤ 4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) ∧
      ((B N).card : ℝ) ≤ (K : ℝ) * ε ^ 2 * (V.card : ℝ) ∧
      D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ) ≤
        (γ' / 2) * D' * (V.card : ℝ) := by
  intro p E_clean D' B V' E' μV
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hε_le : ε ≤ 1 / 16 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hp0 : 0 ≤ p := div_nonneg hε0.le (by linarith)
  have hp1 : p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hD'pos : 0 < D' := mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hden1_pos : 0 < ((ε / 8) * (V.card : ℝ)) ^ 2 :=
    sq_pos_of_pos (mul_pos (by linarith) hVpos)
  have hden2_pos : 0 < 4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hKpos) (sq_pos_of_pos hε0)) hVpos
  have hden3_pos : 0 < (K : ℝ) * ε ^ 2 * (V.card : ℝ) :=
    mul_pos (mul_pos hKpos (sq_pos_of_pos hε0)) hVpos
  have hden4_pos : 0 < (γ' / 2) * D' * (V.card : ℝ) :=
    mul_pos (mul_pos (by linarith) hD'pos) hVpos
  let f1 : Finset (Finset α) → ℝ := fun N =>
    (((V \ N.biUnion id).card : ℝ) - μV) ^ 2 / ((ε / 8) * (V.card : ℝ)) ^ 2
  let f2 : Finset (Finset α) → ℝ := fun N =>
    ((K : ℝ) * ((N \ isoMatching E N).card : ℝ)) / (4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ))
  let f3 : Finset (Finset α) → ℝ := fun N =>
    ((B N).card : ℝ) / ((K : ℝ) * ε ^ 2 * (V.card : ℝ))
  let f4 : Finset (Finset α) → ℝ := fun N =>
    (D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ)) / ((γ' / 2) * D' * (V.card : ℝ))
  have hf4_nn : ∀ N, 0 ≤ f4 N := by
    intro N; dsimp only [f4]
    apply div_nonneg _ hden4_pos.le
    have hle : (K : ℝ) * ((E' N).card : ℝ) ≤ D' * ((V' N).card : ℝ) :=
      uniform_edge_card_le_of_deg_le
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => hH.unif e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
        (nibble_deg_surviving_le V E_clean N D')
    linarith
  have hE :
      (∑ N ∈ E.powerset, bernWeight E p N * f1 N) ≤ 1 / 50 ∧
      (∑ N ∈ E.powerset, bernWeight E p N * f2 N) ≤ 1 / 4 ∧
      (∑ N ∈ E.powerset, bernWeight E p N * f3 N) ≤ 1 / 50 ∧
      (∑ N ∈ E.powerset, bernWeight E p N * f4 N) ≤ 1 / 100 :=
    nibble_norm_expectations_le hK hε0 hε1 hγ'0 hγ'1 hσ0 hσ_le hα0 hγ0 hγ_16 hβ0 hβ_le5
      hD1 hγ_clean hγ_uncov hDerr hξ hB_err1 hB_err2 hV hH
  rcases hE with ⟨hEf1, hEf2, hEf3, hEf4⟩
  rcases exists_four_lt_one_of_sum_bernWeight_lt E p hp0 hp1 f1 f2 f3 f4
    (fun _ => div_nonneg (sq_nonneg _) hden1_pos.le)
    (fun _ => div_nonneg (mul_nonneg hKpos.le (Nat.cast_nonneg _)) hden2_pos.le)
    (fun _ => div_nonneg (Nat.cast_nonneg _) hden3_pos.le)
    hf4_nn (by linarith) with ⟨N, hNpow, hf1_lt, hf2_lt, hf3_lt, hf4_lt⟩
  refine ⟨N, hNpow, ?_, ?_, ?_, ?_⟩
  · dsimp only [f1] at hf1_lt
    exact abs_sub_le_of_sq_div_sq_lt_one (mul_pos (by linarith) hVpos) hf1_lt
  · dsimp only [f2] at hf2_lt; rw [div_lt_one hden2_pos] at hf2_lt; exact hf2_lt.le
  · dsimp only [f3] at hf3_lt; rw [div_lt_one hden3_pos] at hf3_lt; exact hf3_lt.le
  · dsimp only [f4] at hf4_lt; rw [div_lt_one hden4_pos] at hf4_lt; exact hf4_lt.le

/-- Any uniform sub-hypergraph `(V', E')` of a `GoodHypergraph V E K D γ β` inherits the
codegree bound `β' * D'` whenever `β ≤ β' / 2` and `D / 2 ≤ D'`. -/
lemma goodHypergraph_of_sub {α : Type*} [DecidableEq α]
    {V V' : Finset α} {E E' : Finset (Finset α)} {K : ℕ} {D D' γ β γ' β' : ℝ}
    (hH : GoodHypergraph V E K D γ β) (hV' : V' ⊆ V) (hE' : E' ⊆ E)
    (hsub : ∀ e ∈ E', e ⊆ V') (hdeg : ∀ v ∈ V', (deg E' v : ℝ) ≤ D')
    (hedge : (1 - γ') * D' * (V'.card : ℝ) ≤ (K : ℝ) * (E'.card : ℝ))
    (hD0 : 0 ≤ D) (hβ'0 : 0 < β') (hβ_le1 : β ≤ β' / 2) (hD'_ge_half : D / 2 ≤ D') :
    GoodHypergraph V' E' K D' γ' β' := by
  refine ⟨hsub, fun e he => hH.unif e (hE' he), hdeg, ?_, hedge⟩
  intro u hu v hv huv
  have hcd_le : (codeg E' u v : ℝ) ≤ (codeg E u v : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hE')
  have h1 := hcd_le.trans (hH.codeg_le u (hV' hu) v (hV' hv) huv)
  have h2 : β * D ≤ β' * D' := by
    calc
      β * D ≤ (β' / 2) * D := mul_le_mul_of_nonneg_right hβ_le1 hD0
      _ = β' * (D / 2) := by ring
      _ ≤ β' * D' := mul_le_mul_of_nonneg_left hD'_ge_half hβ'0.le
  exact h1.trans h2

/-- Every edge in `isoMatching E N` is disjoint from any residual subset `(V \ N.biUnion id) \ B`. -/
lemma isoMatching_disjoint_sdiff_biUnion {α : Type*} [DecidableEq α]
    {V B : Finset α} {E N : Finset (Finset α)} {e : Finset α} (he : e ∈ isoMatching E N) :
    Disjoint e ((V \ N.biUnion id) \ B) := by
  rw [Finset.disjoint_left]
  intro v hve hvV'
  have hv_uncov := (Finset.mem_sdiff.mp hvV').1
  exact (Finset.mem_sdiff.mp hv_uncov).2
    (Finset.mem_biUnion.mpr ⟨e, (Finset.filter_subset _ N) he, hve⟩)

/-- Converts uncovered-vertex, bad-vertex, and edge-deficit bounds into the residual regularity
inequality `(1 - γ') * D' * v'card ≤ K * ecard`. -/
lemma nibble_edge_ge_of_deficit {u vcard v'card bcard ecard K D' ε γ' : ℝ}
    (hV0 : 0 ≤ vcard) (hε0 : 0 < ε) (hε1 : K * ε ≤ 1 / 8) (hε_le : ε ≤ 1 / 16)
    (hγ'0 : 0 ≤ γ') (hD'0 : 0 ≤ D')
    (huncov_lb : (3 / 4) * vcard ≤ u) (hB_ub : bcard ≤ K * ε ^ 2 * vcard)
    (hsplit : v'card + bcard = u)
    (hdef_ub : D' * v'card - K * ecard ≤ (γ' / 2) * D' * vcard) :
    (1 - γ') * D' * v'card ≤ K * ecard := by
  have hV'_lb : (1 / 2) * vcard ≤ v'card := by
    have hKε2 : K * ε ^ 2 ≤ 1 / 4 := by
      have h1 : K * ε ^ 2 = (K * ε) * ε := by ring
      have h2 := mul_le_mul hε1 hε_le hε0.le (by norm_num)
      linarith
    have hB_quarter : bcard ≤ (1 / 4) * vcard :=
      hB_ub.trans (mul_le_mul_of_nonneg_right hKε2 hV0)
    linarith
  have hstep : (γ' / 2) * D' * vcard ≤ γ' * D' * v'card := by
    have h1 := mul_le_mul_of_nonneg_left hV'_lb (mul_nonneg hγ'0 hD'0)
    have hring : γ' * D' * ((1 / 2) * vcard) = (γ' / 2) * D' * vcard := by ring
    linarith
  have hring2 : (1 - γ') * D' * v'card = D' * v'card - γ' * D' * v'card := by ring
  linarith

/-- Core one-step Rödl nibble theorem: given explicit admissible step parameters, extracts a
disjoint matching `M` and residual `GoodHypergraph (V', E')` shrinking `|V|` by at least `ε / 2`
while losing at most `5 * K * ε ^ 2 * |V|` vertices to waste. -/
lemma rodl_nibble_step_core {α : Type*} [DecidableEq α]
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
  have hε_le : ε ≤ 1 / 16 := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  let p := ε / D
  let E_clean := E.filter (fun e => ∀ u ∈ e, (1 - α_def) * D ≤ (deg E u : ℝ))
  let D' := (1 + σ) * D * Real.exp (-((K : ℝ) - 1) * ε)
  have hD'pos : 0 < D' := mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)
  have hD'_ge_half : D / 2 ≤ D' :=
    nibble_next_deg_ge_half (by omega) (by linarith) hε0.le hε1 hσ0.le
  let B : Finset (Finset α) → Finset α := fun N =>
    (V \ N.biUnion id).filter (fun v =>
      D' < ((E_clean.filter (fun e => v ∈ e ∧ e ⊆ V \ N.biUnion id)).card : ℝ))
  let V' : Finset (Finset α) → Finset α := fun N => (V \ N.biUnion id) \ B N
  let E' : Finset (Finset α) → Finset (Finset α) := fun N =>
    E_clean.filter (fun e => e ⊆ V' N)
  let μV := ∑ v ∈ V, (1 - p) ^ deg E v
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hsample : ∃ N ∈ E.powerset,
      |((V \ N.biUnion id).card : ℝ) - μV| ≤ (ε / 8) * (V.card : ℝ) ∧
      (K : ℝ) * ((N \ isoMatching E N).card : ℝ) ≤ 4 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) ∧
      ((B N).card : ℝ) ≤ (K : ℝ) * ε ^ 2 * (V.card : ℝ) ∧
      D' * ((V' N).card : ℝ) - (K : ℝ) * ((E' N).card : ℝ) ≤
        (γ' / 2) * D' * (V.card : ℝ) :=
    nibble_exists_good_sample hK hε0 hε1 hγ'0 hγ'1 hσ0 hσ_le hα0 hγ0 hγ_16 hβ0 hβ_le5
      hD1 hγ_clean hγ_uncov hDerr hξ hB_err1 hB_err2 hV hH
  rcases hsample with ⟨N, hNpow, huncov_diff, hwaste_M, hB_ub, hdef_ub⟩
  have hNE : N ⊆ E := Finset.mem_powerset.mp hNpow
  have hμ_bounds :
      (1 - ε) * (V.card : ℝ) ≤ μV ∧ μV ≤ Real.exp (-ε) * (1 + 2 * ε * γ) * (V.card : ℝ) :=
    nibble_expect_uncov_bounds hH hD1 hε0 (by linarith)
  rcases nibble_uncov_card_bounds hVpos.le hε0 hε_le hγ0.le hγ_16
    hμ_bounds.1 hμ_bounds.2 huncov_diff with ⟨huncov_ub, huncov_lb⟩
  have hsplit : ((V' N).card : ℝ) + ((B N).card : ℝ) = ((V \ N.biUnion id).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_of_subset (Finset.filter_subset _ _)
  have hV'_ub : ((V' N).card : ℝ) ≤ (1 - ε / 2) * (V.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset :
      ((V' N).card : ℝ) ≤ ((V \ N.biUnion id).card : ℝ)).trans huncov_ub
  have hE'_ge : (1 - γ') * D' * ((V' N).card : ℝ) ≤ (K : ℝ) * ((E' N).card : ℝ) :=
    nibble_edge_ge_of_deficit hVpos.le hε0 hε1 hε_le hγ'0.le hD'pos.le
      huncov_lb hB_ub hsplit hdef_ub
  have hwaste_total :
      (V.card : ℝ) - ((V' N).card : ℝ) - (K : ℝ) * ((isoMatching E N).card : ℝ) ≤
        5 * (K : ℝ) * ε ^ 2 * (V.card : ℝ) := by
    have hdet :
        (V.card : ℝ) - ((V' N).card : ℝ) - (K : ℝ) * ((isoMatching E N).card : ℝ) ≤
          (K : ℝ) * ((N \ isoMatching E N).card : ℝ) + ((B N).card : ℝ) :=
      nibble_vertex_waste_le hH.unif hNE
    linarith
  have hV'_sub : V' N ⊆ V := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hE'_sub : E' N ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  exact ⟨isoMatching E N, V' N, E' N, D', isoMatching_isMatching hNE, hV'_sub, hE'_sub,
    fun _ he => isoMatching_disjoint_sdiff_biUnion he, by linarith,
    goodHypergraph_of_sub hH hV'_sub hE'_sub (fun _ he => (Finset.mem_filter.mp he).2)
      (nibble_deg_surviving_le V E_clean N D') hE'_ge (by linarith) hβ'0 hβ_le1 hD'_ge_half,
    hV'_ub, hwaste_total⟩

/-- Existence of a positive codegree threshold `β` satisfying all five analytic upper bounds
required by one step of the Rödl nibble. -/
lemma rodl_nibble_exists_beta {K : ℕ} {ε γ' β' σ α_def : ℝ}
    (hK : 2 ≤ K) (hε0 : 0 < ε) (hγ'0 : 0 < γ') (hβ'0 : 0 < β') (hσ0 : 0 < σ)
    (hα_eq : α_def = σ / (8 * (K : ℝ) * ε)) :
    ∃ β : ℝ, 0 < β ∧ β ≤ β' / 2 ∧ β ≤ ε ^ 2 / 9600 ∧
      (((K : ℝ) - 1) * α_def + (K : ℝ) ^ 2 * β) * ε ≤ σ / 4 ∧
      16 * (K : ℝ) ^ 2 * β / σ ^ 2 ≤ (K : ℝ) * ε ^ 2 / 50 ∧
      2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) ≤ γ' / 1000 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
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
  have hβ_le1 : β ≤ β1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ_le2 : β ≤ β2 := (min_le_left _ _).trans (min_le_right _ _)
  have hβ_le3 : β ≤ β3 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le4 : β ≤ β4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_le5 : β ≤ β5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨β, hβ0, hβ_le1, hβ_le5, ?_, ?_, ?_⟩
  · have h1 : ((K : ℝ) - 1) * α_def * ε ≤ σ / 8 := by
      have hKα : (K : ℝ) * α_def * ε = σ / 8 := by
        rw [hα_eq]; field_simp [hKpos.ne', hε0.ne']
      have hsub : ((K : ℝ) - 1) * α_def * ε = (K : ℝ) * α_def * ε - α_def * ε := by ring
      have hnn : 0 ≤ α_def * ε := by rw [hα_eq]; positivity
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
  · have hmul := mul_le_mul_of_nonneg_left hβ_le3 (by positivity : 0 ≤ 16 * (K : ℝ) ^ 2 / σ ^ 2)
    have heq : 16 * (K : ℝ) ^ 2 / σ ^ 2 * β3 = (K : ℝ) * ε ^ 2 / 50 := by
      dsimp only [β3]; field_simp [hKpos.ne', hσ0.ne']
    have hL : 16 * (K : ℝ) ^ 2 * β / σ ^ 2 = 16 * (K : ℝ) ^ 2 / σ ^ 2 * β := by ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hβ_le4
      (by positivity : 0 ≤ 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2))
    have heq : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2) * β4 = γ' / 1000 := by
      dsimp only [β4]; field_simp [hKpos.ne', hσ0.ne']
    have hL : 2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 * β / σ ^ 2) =
        2 * (K : ℝ) * (16 * (K : ℝ) ^ 2 / σ ^ 2) * β := by ring
    linarith

/-- One-step Rödl nibble existence theorem: for any target regularity parameters `(γ', β', D'_min)`,
there exist input parameters `(γ, β, D_min)` guaranteeing a matching step and residual
`GoodHypergraph`. -/
lemma rodl_nibble_step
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
  rcases rodl_nibble_exists_beta hK hε0 hγ'0 hβ'0 hσ0 rfl with
    ⟨β, hβ0, hβ_le1, hβ_le5, hξ, hB_err1, hB_err2⟩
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

/-- `T`-step iterated Rödl nibble: after `T` nibble rounds, at most
`((1 - ε / 2) ^ T + 10 * K * ε) * |V|` vertices remain uncovered by the accumulated matching. -/
lemma rodl_nibble_iter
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

/-- Frankl-Rödl / Rödl nibble matching theorem: any `K`-uniform hypergraph (`K ≥ 2`) that is
regular with degree `D ≥ D₀` and small pairwise codegree `≤ β₀ * D` admits a matching covering
at least `(1 - δ)` of its vertices. -/
lemma rodl_nibble_matching (K : ℕ) (hK : 2 ≤ K) (δ : ℝ) (hδ : 0 < δ) :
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

lemma card_filter_subset_powersetCard (n k m : ℕ) (w : Finset (Fin n))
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

lemma biUnion_powersetCard_eq {α : Type*} [DecidableEq α]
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

lemma powersetCard_injOn {α : Type*} [DecidableEq α] (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    Set.InjOn (fun s : Finset α => s.powersetCard r) {s | s.card = k} := by
  intro s₁ hs₁ s₂ hs₂ heq
  dsimp only at heq
  have hs₁' : s₁.card = k := hs₁
  have hs₂' : s₂.card = k := hs₂
  have h1 := biUnion_powersetCard_eq s₁ r hr1 (by omega)
  have h2 := biUnion_powersetCard_eq s₂ r hr1 (by omega)
  rw [← h1, ← h2, heq]

lemma choose_ge_two {k r : ℕ} (hr : 2 ≤ r) (hk : r < k) : 2 ≤ k.choose r := by
  have h := Nat.choose_succ_succ (k - 1) (r - 1)
  have hk1 : (k - 1).succ = k := by omega
  have hr1 : (r - 1).succ = r := by omega
  rw [hk1, hr1] at h
  have h1 : 0 < (k - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have h2 : 0 < (k - 1).choose r := Nat.choose_pos (by omega)
  omega

lemma succ_mul_choose_succ (n k : ℕ) :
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

/-- Shifted binomial absorption identity
`(n - r) * C(n - (r + 1), k - (r + 1)) = (k - r) * C(n - r, k - r)` for `r < k ≤ n`. -/
lemma sub_mul_choose_sub_succ {n k r : ℕ} (hk : r < k) (hn : k ≤ n) :
    (n - r) * (n - (r + 1)).choose (k - (r + 1)) = (k - r) * (n - r).choose (k - r) := by
  have ha : (n - (r + 1)) + 1 = n - r := by omega
  have hb : (k - (r + 1)) + 1 = k - r := by omega
  have h := succ_mul_choose_succ (n - (r + 1)) (k - (r + 1))
  rw [ha, hb] at h
  exact h

/-- In any `(n, k, r)`-packing `F`, the `r`-subsets covered by `F` are pairwise disjoint across
blocks and have total cardinality `F.card * k.choose r`. -/
lemma isPacking_biUnion_card (n k r : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsPacking n k r F) :
    (F.biUnion (fun s => s.powersetCard r)).card = F.card * k.choose r := by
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
  rw [Finset.card_biUnion hdisj]
  have hconst : ∀ s ∈ F, (s.powersetCard r).card = k.choose r := fun s hs => by
    rw [Finset.card_powersetCard, hF.1 s hs]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

lemma isPacking_card_le (n k r : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsPacking n k r F) :
    F.card * k.choose r ≤ n.choose r := by
  have hsub : F.biUnion (fun s => s.powersetCard r) ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨s, _, hts⟩
    rw [Finset.mem_powersetCard] at hts ⊢
    exact ⟨Finset.subset_univ t, hts.2⟩
  calc
    F.card * k.choose r = (F.biUnion (fun s => s.powersetCard r)).card :=
      (isPacking_biUnion_card n k r F hF).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hsub
    _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma maxPacking_bddAbove (n k r : ℕ) :
    BddAbove {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N} := by
  refine ⟨(Finset.univ : Finset (Finset (Fin n))).card, ?_⟩
  rintro N ⟨F, _, rfl⟩
  exact Finset.card_le_univ F

lemma maxPacking_nonempty (n k r : ℕ) :
    {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N}.Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩

lemma le_maxPacking (n k r : ℕ) (F : Finset (Finset (Fin n))) (hF : IsPacking n k r F) :
    F.card ≤ maxPacking n k r :=
  le_csSup (maxPacking_bddAbove n k r) ⟨F, hF, rfl⟩

lemma maxPacking_mul_choose_le (n k r : ℕ) :
    maxPacking n k r * k.choose r ≤ n.choose r := by
  have hmem := Nat.sSup_mem (maxPacking_nonempty n k r) (maxPacking_bddAbove n k r)
  rcases hmem with ⟨F, hF, hcard⟩
  rw [maxPacking, ← hcard]
  exact isPacking_card_le n k r F hF

/-- Pairwise codegree bound in the Erdős-Hanani `k`-subset-on-`r`-subset hypergraph:
any two distinct `r`-subsets `u ≠ v` are jointly contained in at most `C(n - (r + 1), k - (r + 1))`
`k`-subsets. -/
lemma eh_hypergraph_codeg_le (n k r : ℕ) (hr : 1 ≤ r) (hk : r < k)
    {u v : Finset (Fin n)} (hu : u.card = r) (hv : v.card = r) (huv : u ≠ v) :
    let E := ((Finset.univ : Finset (Fin n)).powersetCard k).image (fun s => s.powersetCard r)
    codeg E u v ≤ (n - (r + 1)).choose (k - (r + 1)) := by
  intro E
  have hinj : Set.InjOn (fun s : Finset (Fin n) => s.powersetCard r)
      ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    exact powersetCard_injOn k r hr (by omega)
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₁)).2
      (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₂)).2 heq
  have hnot_sub : ¬ v ⊆ u := fun hsub_vu => huv (Finset.eq_of_subset_of_card_le hsub_vu (by omega)).symm
  rw [not_subset_iff_exists] at hnot_sub
  rcases hnot_sub with ⟨x, hxv, hxu⟩
  let w := insert x u
  have hwcard : w.card = r + 1 := by rw [Finset.card_insert_of_notMem hxu, hu]
  have hcodeg_sub : E.filter (fun e => u ∈ e ∧ v ∈ e) ⊆
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).image
        (fun s => s.powersetCard r) := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases Finset.mem_image.mp he.1 with ⟨s, hs, rfl⟩
    simp only [Finset.mem_powersetCard] at he
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    exact Finset.insert_subset (he.2.2.1 hxv) he.2.1.1
  calc
    codeg E u v ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).image
          (fun s => s.powersetCard r)).card := Finset.card_le_card hcodeg_sub
    _ = (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => w ⊆ s)).card :=
      Finset.card_image_of_injOn (hinj.mono (fun s hs =>
        Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1))
    _ = (n - (r + 1)).choose (k - (r + 1)) :=
      card_filter_subset_powersetCard n k (r + 1) w hwcard (by omega)

/-- The Erdős-Hanani hypergraph on `r`-subsets of `Fin n`, whose edges are the `r`-subset
shadows of `k`-subsets, is a regular `C(k, r)`-uniform `GoodHypergraph` with degree
`C(n - r, k - r)` and codegree ratio `(k - r) / (n - r)`. -/
lemma eh_good_hypergraph (n k r : ℕ) (hr : 2 ≤ r) (hk : r < k) (hn : k ≤ n) :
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
    have hcodeg_le_nat : codeg E u v ≤ (n - (r + 1)).choose (k - (r + 1)) :=
      eh_hypergraph_codeg_le n k r (by omega) hk hucard hvcard huv
    have hident_r : ((n - r : ℕ) : ℝ) * ((n - (r + 1)).choose (k - (r + 1)) : ℝ) =
        ((k - r : ℕ) : ℝ) * ((n - r).choose (k - r) : ℝ) := by
      exact_mod_cast sub_mul_choose_sub_succ hk hn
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

/-- Any matching `M` in the Erdős-Hanani hypergraph lifts back to an `(n, k, r)`-packing `F`
of the same cardinality. -/
lemma packing_of_matching (n k r : ℕ) (hr : 2 ≤ r) (hk : r < k)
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

lemma isCovering_card_ge (n k r : ℕ) (F : Finset (Finset (Fin n)))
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

lemma exists_superset_card_eq (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n)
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

lemma minCovering_nonempty (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
    {N | ∃ F : Finset (Finset (Fin n)), IsCovering n k r F ∧ F.card = N}.Nonempty := by
  refine ⟨((Finset.univ : Finset (Fin n)).powersetCard k).card,
    (Finset.univ : Finset (Fin n)).powersetCard k, ⟨?_, ?_⟩, rfl⟩
  · intro s hs; exact (Finset.mem_powersetCard.mp hs).2
  · intro t ht
    rcases exists_superset_card_eq n k r hk hn t ht with ⟨s, hsc, hts⟩
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hsc⟩, hts⟩

lemma minCovering_mul_choose_ge (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
    n.choose r ≤ minCovering n k r * k.choose r := by
  have hmem := Nat.sInf_mem (minCovering_nonempty n k r hk hn)
  rcases hmem with ⟨F, hF, hcard⟩
  rw [minCovering, ← hcard]
  exact isCovering_card_ge n k r F hF

lemma minCovering_le_from_maxPacking (n k r : ℕ) (hk : r ≤ k) (hn : k ≤ n) :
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
  have hcov_card : cov.card = F.card * k.choose r := isPacking_biUnion_card n k r F hF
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
    have hident := sub_mul_choose_sub_succ hk hkn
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
