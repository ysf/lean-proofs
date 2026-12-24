/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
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

theorem erdos_hanani_packing (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

theorem erdos_hanani_covering (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (minCovering n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end ErdosHanani
