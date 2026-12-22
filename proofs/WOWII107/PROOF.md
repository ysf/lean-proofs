# WOWII Conjecture 107: Walkthrough

## Statement

Written on the Wall II (Conjecture 107) asks whether every finite connected simple graph $G$ on at least two vertices satisfies

$$\alpha(G) \le \max_{v \in V(G)} \mathrm{dist}_{\mathrm{even}}(v) \cdot \left\lceil \frac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$

where:
- $\alpha(G)$ is the independence number of $G$,
- $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of vertices at even distance from $v$ (including $v$ itself at distance $0$),
- $B$ is the periphery of $G$ (the set of vertices attaining maximum eccentricity, equal to the diameter), and
- $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the mean positive distance $d(b, v)$ over all ordered pairs $(b, v) \in B \times V$ with $b \ne v$.

## Counterexample

Consider the graph $G$ on $10$ vertices $\{0, 1, \dots, 9\}$ with $15$ edges:

$$\{0,6\}, \{1,6\}, \{2,7\}, \{2,8\}, \{2,9\}, \{3,7\}, \{3,8\}, \{3,9\}, \{4,7\}, \{4,8\}, \{4,9\}, \{5,9\}, \{6,7\}, \{6,8\}, \{6,9\}.$$

The proof proceeds in five elementary steps:

1. **Connectivity (`counterexampleGraph_connected`):**
   Every vertex is either $6$, adjacent to $6$ (namely $0, 1, 7, 8, 9$), or adjacent to $9$ which is adjacent to $6$ (namely $2, 3, 4, 5$). Hence every vertex reaches $6$ in at most $2$ steps, so $G$ is connected.

2. **Exact Distances via 3-Hop Characterization (`dist_eq_distFn`):**
   Because $G$ has diameter $3$, the shortest-path distance $d(u, v)$ is completely characterized by:
   - $0$ if $u = v$,
   - $1$ if $u$ and $v$ are adjacent,
   - $2$ if they share a common neighbor,
   - $3$ otherwise.
   Both inequalities $d(u, v) \le \mathrm{distFn}(u, v)$ and $\mathrm{distFn}(u, v) \le d(u, v)$ follow directly by exhibiting walks of length $\le 3$ and inspecting shortest walks of length $0, 1, 2, \ge 3$.

3. **Independence Number (`six_le_indepNum`):**
   Every edge of $G$ has at least one endpoint in $\{6, 7, 8, 9\}$. Therefore $S = \{0, 1, 2, 3, 4, 5\}$ is an independent set of size $6$, giving $\alpha(G) \ge 6$.

4. **Even-Distance Counts (`distEven_le_five`):**
   Using the exact distance table, every vertex $v \in \{0, \dots, 9\}$ has exactly $5$ vertices at even distance from $v$. Thus $\max_v \mathrm{dist}_{\mathrm{even}}(v) = 5$.

5. **Periphery Average Distance and Contradiction (`avgB_eq_two`, `conjecture107`):**
   Vertices $6$ and $9$ have eccentricity $2$, while all remaining $8$ vertices $B = \{0, 1, 2, 3, 4, 5, 7, 8\}$ have eccentricity $3 = \mathrm{diam}(G)$. Over the $8 \times 9 = 72$ ordered positive-distance pairs $(b, v) \in B \times V$, the sum of distances is $144$, so
   $$\mathrm{dist}_{\mathrm{avg}}(B, V) = \frac{144}{72} = 2, \qquad \left\lceil \frac{2}{2} \right\rceil = 1.$$
   The conjectured inequality would force $6 \le 5 \cdot 1 = 5$, a contradiction.

## Lean 4 Verification

- Lean file: [`LeanProofs/WOWII107.lean`](../../LeanProofs/WOWII107.lean)
- Toolchain: `leanprover/lean4:v4.35.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` (`0` sorries)
