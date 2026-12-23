/-
SPDX-License-Identifier: CC-BY-NC-4.0 AND Apache-2.0
Copyright (c) 2026 ysf

Original proofs and facade in this file are licensed under the Creative Commons
Attribution-NonCommercial 4.0 International License (CC-BY-NC-4.0); see LICENSE.

The theorem statement signatures `Erdos697.erdos_697.parts.i` and `Erdos697.erdos_697.parts.ii`
are reused from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/697.lean`,
Copyright 2026 The Formal Conjectures Authors) under the Apache License, Version 2.0; see
`THIRD_PARTY_LICENSES/APACHE-2.0.txt` (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import LeanProofs.Erdos697DeltaLt
public import LeanProofs.Erdos697.PartsI
public import LeanProofs.Erdos697.PartsII

/-!
# Erdős Problem 697 (Complete Solution)

Top-level facade re-exporting all theorems of `FormalConjectures/ErdosProblems/697.lean`
inside `namespace Erdos697`:
- `Erdos697.density_exists`
- `Erdos697.δ`, `Erdos697.hasDensity_δ`
- `Erdos697.erdos_697.variants.delta_lt`
- `Erdos697.erdos_697.parts.i` (R. R. Hall 1992, `α < 1 / log 2`)
- `Erdos697.erdos_697.parts.ii` (R. R. Hall 1992, `1 / log 2 < α`)
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Erdos697

/-- Let $\beta = \frac{1}{\log 2}$. Then $\lim_{m\to\infty} \delta(m, \alpha) = 0$ if
$\alpha < \beta$ (R. R. Hall 1992). -/
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / log (2 : ℝ)) :
    Tendsto (δ · α) atTop (𝓝 0) :=
  PartsI.erdos_697.parts.i hα

/-- $\lim_{m\to\infty} \delta(m, \alpha) = 1$ if $\beta < \alpha$ (R. R. Hall 1992). -/
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) :
    Tendsto (δ · α) atTop (𝓝 1) :=
  PartsII.erdos_697.parts.ii hα

end Erdos697
