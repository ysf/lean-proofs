# WOWII Conjecture 157: Walkthrough

## Statement

Written on the Wall II (Conjecture 157, E. DeLaViña) asserts that every finite connected nonempty simple graph $G$ satisfies

$$L_s(G) \ge f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ is a center of } G \}},$$

where:
- $L_s(G)$ is the maximum number of leaves over all spanning trees of $G$,
- $f_1(G)$ is the number of pendant vertices (vertices of degree $1$) in $G$,
- a center is a vertex $v$ with eccentricity $\operatorname{ecc}(v) = \operatorname{rad}(G)$,
- $R(v) = \{ w \in V(G) : d_G(v, w) = \operatorname{rad}(G) \}$, and
- $E(R(v))$ is the set of edges of $G$ with both endpoints in $R(v)$.

## Proof Idea

The inequality is **true** and follows from a single breadth-first search (BFS) spanning tree rooted at an optimal center:

1. **One-vertex graph:** If $|V(G)| = 1$, then $f_1(G) = 0$, $E(R(v)) = \emptyset$, and $L_s(G) \ge 0$.
2. **BFS spanning tree (`bfsSubgraph`, `bfsSubgraph_isTree`):** When $|V(G)| \ge 2$, choose a center $v_0$ attaining $\max_v |E(R(v))|$. For each $w \ne v_0$, choose a neighbor $\mathrm{parent}(w)$ with $d_G(v_0, \mathrm{parent}(w)) = d_G(v_0, w) - 1$. The edges $\{w, \mathrm{parent}(w)\}$ form a spanning tree $T$ of $G$ (connected by distance induction, acyclic because a maximum-distance vertex on any cycle would need two distinct edges to strictly smaller distance, impossible since it has only one parent).
3. **Leaves of $T$ (`pendant_degree_eq_one`, `radius_vertex_bfs_degree_eq_one`):**
   - Every pendant vertex $y \in V(G)$ ($\deg_G(y) = 1$) satisfies $1 \le \deg_T(y) \le \deg_G(y) = 1$, so $y$ is a leaf of $T$.
   - Every vertex $x \in R(v_0)$ has maximum distance $\operatorname{rad}(G) \ge 1$ from $v_0$, so no vertex can have $x$ as its BFS parent. Thus $x$ is adjacent only to $\mathrm{parent}(x)$ in $T$, making $x$ a leaf of $T$.
4. **Disjointness & edge count (`two_mul_internalEdges_le_sq`):**
   Let $A = \{ x \in R(v_0) : \deg_G(x) \ge 2 \}$. Then $A$ is disjoint from the pendant vertices of $G$, and every edge $xy \in E(R(v_0))$ has both endpoints in $A$ (each endpoint has both the other endpoint in $R(v_0)$ and its BFS parent outside $R(v_0)$). Mapping each edge $\{x, y\} \in E(A)$ to its two ordered pairs $(x, y), (y, x) \in A \times A$ gives
   $$2 |E(R(v_0))| \le 2 |E(A)| \le |A \times A| = |A|^2 \implies \sqrt{2 |E(R(v_0))|} \le |A|.$$
5. **Conclusion:**
   $$f_1(G) + \sqrt{2 |E(R(v_0))|} \le f_1(G) + |A| \le |\operatorname{leaves}(T)| \le L_s(G).$$

## Lean 4 Verification

- Lean file: [`LeanProofs/WOWII157.lean`](../../LeanProofs/WOWII157.lean)
- Toolchain: `leanprover/lean4:v4.35.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` (`0` sorries)
