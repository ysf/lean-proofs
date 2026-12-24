/-
SPDX-License-Identifier: Apache-2.0

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace Erdos1038` (`Erdos1038.erdos_1038.parts.ii`,
  `Erdos1038.erdos_1038.variants.inf_upperBound`):
  reused verbatim from `FormalConjectures/ErdosProblems/1038.lean`
  Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1038, Part (ii) & Infimum Upper Bound (Challenge Statements)

Verbatim statements of `Erdos1038.erdos_1038.parts.ii` and
`Erdos1038.erdos_1038.variants.inf_upperBound` from
`FormalConjectures/ErdosProblems/1038.lean` over pure Mathlib4.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjectures/ErdosProblems/1038.lean` (Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
namespace Erdos1038

/-- The supremum of `|{x ∈ ℝ : |f x| < 1}|` over all monic polynomials `f` such that
all of its roots are real and contained in `[-1,1]` is `2 * 2 ^ (1 / 2)`. This is proved in
[Tao25]. -/
theorem erdos_1038.parts.ii : 2 * 2 ^ (1 / 2 : ℝ) =
    ⨆ f : {f : Polynomial ℝ // f.Monic ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x | |f.1.eval x| < 1} := by
  sorry

/-- The infimum of `|{x ∈ ℝ : |f x| < 1}|` over all nonconstant monic polynomials `f` such that
all of its roots are real and contained in `[-1,1]` is `< 1.835`. -/
theorem erdos_1038.variants.inf_upperBound : ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x | |f.1.eval x| < 1} < 1.835 := by
  sorry

end Erdos1038
