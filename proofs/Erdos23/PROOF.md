# Erdős Problem 23 (`n = 5` Tightness):

## Statement

Erdős Problem 23 asks whether every triangle-free graph on $5n$ vertices can be made bipartite by deleting at most $n^2$ edges. The tightness theorem `Erdos23.erdos_23.variants.n5_tight` establishes that for $n = 5$ ($25$ vertices), the bound $25$ cannot be improved:

> There exists a triangle-free graph $G$ on $25$ vertices such that every bipartite subgraph $H \le G$ omits at least $25$ edges of $G$.

## Proof Idea (Explicit $\mathbb{F}_5$ 5-Cycle Decomposition)

1. **The Balanced Blow-Up $C_5[5]$ (`blowupC5_25`):**
   Partition the $25$ vertices into $5$ independent parts $V_0, V_1, V_2, V_3, V_4$ of size $5$ each, and connect every vertex of $V_p$ to every vertex of $V_{p+1 \bmod 5}$. The resulting graph has $5 \times 25 = 125$ edges.

2. **Triangle-Freeness (`blowupC5_25_cliqueFree`):**
   Any triangle in $C_5[5]$ would project to a triangle in the 5-cycle $C_5$, which does not exist.

3. **Partition into 25 Edge-Disjoint 5-Cycles (`cycleVert`, `cycleEdge_unique_cycle`):**
   Because $5$ is prime, the affine linear family indexed by $(a, b) \in \mathbb{F}_5^2$,
   $$(0, a) \to (1, b) \to (2, a + b) \to (3, a + 2b) \to (4, a + 3b) \to (0, a),$$
   yields $25$ pairwise edge-disjoint 5-cycles covering all $125$ edges of $C_5[5]$:
   - Between $V_0$ and $V_1$: $(a, b)$ is a bijection on $\mathbb{F}_5^2$.
   - Between $V_1$ and $V_2$: $(b, a+b)$ has determinant $-1 \not\equiv 0 \pmod 5$.
   - Between $V_2$ and $V_3$: $(a+b, a+2b)$ has determinant $1 \not\equiv 0 \pmod 5$.
   - Between $V_3$ and $V_4$: $(a+2b, a+3b)$ has determinant $1 \not\equiv 0 \pmod 5$.
   - Between $V_4$ and $V_0$: $(a+3b, a)$ has determinant $-3 \equiv 2 \not\equiv 0 \pmod 5$.

4. **Odd-Cycle Obstruction (`exists_monochromatic_cycleEdge`):**
   Every bipartite subgraph $H \le C_5[5]$ admits a proper 2-coloring $c : V \to \{0, 1\}$. No 5-cycle can be properly 2-colored, so each of the $25$ 5-cycles contains at least one edge absent from $H$.

5. **Counting (`erdos_23.variants.n5_tight`):**
   Because the $25$ 5-cycles are pairwise edge-disjoint, choosing one omitted edge per cycle yields an injection $\mathbb{F}_5^2 \hookrightarrow E(G) \setminus E(H)$, proving $|E(G) \setminus E(H)| \ge 25$.

## Lean 4 Verification

- Lean file: [`LeanProofs/Erdos23N5Tight.lean`](../../LeanProofs/Erdos23N5Tight.lean)
- Toolchain: `leanprover/lean4:v4.35.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` (`0` sorries)
