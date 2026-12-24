/-
SPDX-License-Identifier: Apache-2.0

Portions of this file are reused from `google-deepmind/formal-conjectures`
(https://github.com/google-deepmind/formal-conjectures):
- `namespace Green82` (`Green82.green_82_upper_bound`):
  reused verbatim from `FormalConjectures/GreensOpenProblems/82.lean`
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
# Ben Green's Open Problem 82, Upper Bound (Challenge Statement)

Verbatim statement of `Green82.green_82_upper_bound` from
`FormalConjectures/GreensOpenProblems/82.lean` over pure Mathlib4.
-/

@[expose] public section

open Filter Real Set
open scoped Finset

-- Reused from `google-deepmind/formal-conjectures`,
-- `FormalConjectures/GreensOpenProblems/82.lean` (Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
namespace Green82

/-- Upper bound: there exists $A$ with at most $C(n \log n)^{2/3}$ zeros. -/
theorem green_82_upper_bound :
    ∃ C > 0, ∀ n ≥ 1, ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, cos (2 * π * a * θ) = 0} : Set ℝ).ncard ≤
      (⌊C * (n * Real.log n) ^ (2 / 3 : ℝ)⌋₊ : ℕ∞) := by
  sorry

end Green82
