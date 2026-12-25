# lean-proofs

[![Palomar](https://data.palomar-registry.org/badges/repo/ysf/lean-proofs.svg)](https://palomar-registry.org/?repo=ysf/lean-proofs)

Kernel-verified Lean 4 proofs targeting unformalized statements from `google-deepmind/formal-conjectures` and related open problem lists.

Every proof in this repository is checked by the official Lean 4 kernel with zero `sorry`s and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Proofs

| Theorem | Upstream Statement | Status | Lean Proof | Palomar / Walkthrough |
| --- | --- | --- | --- | --- |
| `WrittenOnTheWallII.GraphConjecture107.conjecture107` | [`FormalConjectures/WrittenOnTheWallII/GraphConjecture107.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture107.lean) | Disproved (10-vertex counterexample, 0 sorry) | [`LeanProofs/WOWII107.lean`](LeanProofs/WOWII107.lean) | [`proofs/WOWII107/PROOF.md`](proofs/WOWII107/PROOF.md) |
| `WrittenOnTheWallII.GraphConjecture111.conjecture111` | [`FormalConjectures/WrittenOnTheWallII/GraphConjecture111.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture111.lean) | Proved (open conjecture; 2-step connectivity + degree counting + concave quadratic closure, 0 sorry) | [`LeanProofs/WOWII111.lean`](LeanProofs/WOWII111.lean) | [`proofs/WOWII111/PROOF.md`](proofs/WOWII111/PROOF.md) |
| `WrittenOnTheWallII.GraphConjecture137.conjecture137` | [`FormalConjectures/WrittenOnTheWallII/GraphConjecture137.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture137.lean) | Proved (Seinsche's 1974 cograph theorem, 0 sorry) | [`LeanProofs/WOWII137.lean`](LeanProofs/WOWII137.lean) | [`proofs/WOWII137/PROOF.md`](proofs/WOWII137/PROOF.md) |
| `WrittenOnTheWallII.GraphConjecture157.conjecture157` | [`FormalConjectures/WrittenOnTheWallII/GraphConjecture157.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture157.lean) | Proved (BFS spanning tree rooted at optimal center, 0 sorry) | [`LeanProofs/WOWII157.lean`](LeanProofs/WOWII157.lean) | [`proofs/WOWII157/PROOF.md`](proofs/WOWII157/PROOF.md) |
| `Erdos23.erdos_23.variants.n5_tight` | [`FormalConjectures/ErdosProblems/23.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/23.lean) | Proved (`GF(5)` 25-cycle decomposition of `C_5[5]`, 0 sorry) | [`LeanProofs/Erdos23N5Tight.lean`](LeanProofs/Erdos23N5Tight.lean) | [`proofs/Erdos23/PROOF.md`](proofs/Erdos23/PROOF.md) |
| `Erdos697.density_exists`, `Erdos697.erdos_697.variants.delta_lt`, `Erdos697.erdos_697.parts.i`, `Erdos697.erdos_697.parts.ii` | [`FormalConjectures/ErdosProblems/697.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/697.lean) | Proved (R. R. Hall 1992 threshold `1 / log 2`, elementary zero-PNT proof, 0 sorry) | [`LeanProofs/Erdos697.lean`](LeanProofs/Erdos697.lean) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000047.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000047) · [`proofs/Erdos697/PROOF.md`](proofs/Erdos697/PROOF.md) |
| `Erdos1038.erdos_1038.parts.ii` | [`FormalConjectures/ErdosProblems/1038.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1038.lean) | Proved (supremum `2 * sqrt 2`, analytical convexity/tangent proof, 0 sorry) | [`LeanProofs/Erdos1038PartII.lean`](LeanProofs/Erdos1038PartII.lean) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000026.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000026) |
| `Erdos1038.erdos_1038.variants.inf_upperBound` | [`FormalConjectures/ErdosProblems/1038.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1038.lean) | Proved (infimum `< 1.835`, 9-nested-Chebyshev witness, 0 sorry) | [`LeanProofs/Erdos1038InfUpper.lean`](LeanProofs/Erdos1038InfUpper.lean) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000026.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000026) |
| `Green82.green_82_upper_bound` | [`FormalConjectures/GreensOpenProblems/82.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/82.lean) | Proved (`O((n log n)^(2/3))` zeros, elementary 1D Esseen proof, 0 sorry) | [`LeanProofs/Green82UpperBound.lean`](LeanProofs/Green82UpperBound.lean) | Ready for Palomar |
| `Erdos50.erdos_50` | [`FormalConjectures/ErdosProblems/50.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/50.lean) | Proved (Schoenberg 1928 continuous singular distribution of `phi(n)/n`, 0 sorry) | [`LeanProofs/Erdos50.lean`](LeanProofs/Erdos50.lean) | Ready for Palomar |
| `OverfullConjecture.overfull_conjecture.variants.vizing` | [`FormalConjectures/Wikipedia/OverfullConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/OverfullConjecture.lean) | Proved (Vizing 1964 edge-coloring theorem, 0 sorry) | [`LeanProofs/VizingTheorem.lean`](LeanProofs/VizingTheorem.lean) | Ready for Palomar |
| `ErdosHanani.erdos_hanani_packing`, `ErdosHanani.erdos_hanani_covering` | [`FormalConjectures/Wikipedia/ErdosHananiConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ErdosHananiConjecture.lean) | Proved (Rödl 1985 nibble theorem, elementary finite-space proof, 0 sorry) | [`LeanProofs/ErdosHanani.lean`](LeanProofs/ErdosHanani.lean) | Ready for Palomar |
| `LinearArboricityConjecture.linear_arboricity_conjecture.variants.alon` | [`FormalConjectures/Wikipedia/LinearArboricityConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LinearArboricityConjecture.lean) | Proved (Alon 1988 asymptotic linear arboricity `(1/2 + eps) * Delta`, finite-space LLL + Hall + Bertrand, 0 sorry) | [`LeanProofs/LinearArboricityAlon.lean`](LeanProofs/LinearArboricityAlon.lean) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000172.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000172) |

## Verification

```bash
lake exe cache get
lake build LeanProofs
```

Axiom audit for `WOWII107`:

```lean
import LeanProofs.WOWII107
#print axioms WrittenOnTheWallII.GraphConjecture107.conjecture107
-- 'WrittenOnTheWallII.GraphConjecture107.conjecture107' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

Creative Commons Attribution-NonCommercial 4.0 International (`CC-BY-NC-4.0`, `SPDX-License-Identifier: CC-BY-NC-4.0`). See [LICENSE](LICENSE).
