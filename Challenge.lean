/-
SPDX-License-Identifier: Apache-2.0

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace Set` (`Set.partialDensity`, `Set.HasDensity`):
  reused from `FormalConjecturesForMathlib/Data/Set/Density.lean`
  Copyright 2025 The Formal Conjectures Authors.
- `namespace Erdos50` (`Erdos50.IsDistributionOfPhiRatio`, `Erdos50.erdos_50_schoenberg`):
  reused verbatim from `FormalConjectures/ErdosProblems/50.lean`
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
# Erdős Problem 50, Schoenberg's Theorem (Challenge Statement)

Verbatim statement of `Erdos50.erdos_50_schoenberg` from
`FormalConjectures/ErdosProblems/50.lean` over pure Mathlib4.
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

open Filter Set Topology
open scoped Nat Topology

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjectures/ErdosProblems/50.lean` (Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
namespace Erdos50

/--
A function $f : \mathbb{R} \to \mathbb{R}$ is the asymptotic distribution function of the values
of $\varphi(n)/n$ if for all $c \in [0, 1]$, the natural density of $\{n : \varphi(n) < cn\}$
exists and equals $f(c)$.
-/
def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)

/--
Schoenberg [Sch38] proved that the asymptotic distribution function of $\varphi(n)/n$ exists.
That is, for any $c \in [0, 1]$, the proportion of integers $n \le N$ satisfying $\varphi(n)/n < c$
approaches a limit as $N \to \infty$. This limit function is the cumulative distribution function
of the values of $\varphi(n)/n$.
-/
theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, IsDistributionOfPhiRatio f := by
  sorry

end Erdos50
