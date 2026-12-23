/-
SPDX-License-Identifier: Apache-2.0

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace Set` (`Set.partialDensity`, `Set.HasDensity`):
  reused from `FormalConjecturesForMathlib/Data/Set/Density.lean`
  Copyright 2025 The Formal Conjectures Authors.
- `namespace Erdos697` (`Erdos697.density_exists`, `Erdos697.δ`,
  `Erdos697.erdos_697.variants.delta_lt`, `Erdos697.erdos_697.parts.i`,
  `Erdos697.erdos_697.parts.ii`):
  reused from `FormalConjectures/ErdosProblems/697.lean`
  Copyright 2026 The Formal Conjectures Authors.

Upstream notice (preserved verbatim from `google-deepmind/formal-conjectures`):
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Local adaptations (standalone Mathlib4 Challenge packaging):
Copyright (c) 2026 ysf; likewise licensed under the Apache License, Version 2.0.
Full license text is included in `THIRD_PARTY_LICENSES/APACHE-2.0.txt`.
(Original proof files in this repository are separately licensed under CC-BY-NC-4.0; see `LICENSE`.)
-/
module

public import Mathlib

/-!
# Erdős Problem 697 (Challenge Statements)

Verbatim statements of `FormalConjectures/ErdosProblems/697.lean` over pure Mathlib4:
- `Erdos697.density_exists`
- `Erdos697.erdos_697.variants.delta_lt`
- `Erdos697.erdos_697.parts.i` (R. R. Hall 1992, `α < 1 / log 2`)
- `Erdos697.erdos_697.parts.ii` (R. R. Hall 1992, `1 / log 2 < α`)
-/

@[expose] public section

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjecturesForMathlib/Data/Set/Density.lean` (Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
namespace Set

open Filter
open scoped Topology

/-- Partial natural density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- `HasDensity S α A` means the partial densities of `S` relative to `A` tend to `α`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

open Filter Set Real
open scoped Topology

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjectures/ErdosProblems/697.lean` (Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
namespace Erdos697

/-- For each `m` and `α`, the density of integers divisible by some `d ≡ 1 (mod m)`
with `1 < d < exp (m ^ α)` exists. -/
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  sorry

/-- Natural density `δ(m, α)` chosen by `Classical.epsilon` (matching `FormalConjectures`). -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ :=
  Classical.epsilon fun δ ↦ HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ

/-- `δ m α < (m ^ α + 1) / m` for every `m > 0` and `α : ℝ`. -/
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  sorry

/-- `lim_{m → ∞} δ(m, α) = 0` for every `α < 1 / log 2` (R. R. Hall 1992). -/
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / log (2 : ℝ)) : Tendsto (δ · α) atTop (𝓝 0) := by
  sorry

/-- `lim_{m → ∞} δ(m, α) = 1` for every `1 / log 2 < α` (R. R. Hall 1992). -/
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) : Tendsto (δ · α) atTop (𝓝 1) := by
  sorry

end Erdos697
