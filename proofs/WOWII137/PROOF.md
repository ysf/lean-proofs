# WOWII Conjecture 137: Walkthrough

## Statement

Written on the Wall II (Conjecture 137, E. DeLaViña) asserts that every finite connected simple graph $G$ on at least two vertices satisfies

$$\mathrm{path}(G) \ge \frac{4}{p(\overline{G})},$$

where:
- $\mathrm{path}(G)$ is the number of vertices of a largest induced path in $G$, and
- $p(\overline{G})$ is the path covering number of the complement $\overline{G}$ (the minimum number of vertex-disjoint paths in $\overline{G}$ needed to cover $V(G)$).

## Proof Idea

The inequality is **true** and follows from a clean dichotomy on $p(\overline{G})$ combined with Seinsche's 1974 theorem on cographs ($P_4$-free graphs):

1. **Trivial bounds (`one_le_pathCoverNumber`, `two_le_path`):**
   - Since $|V(G)| \ge 2$, the singleton cover $\{\{v\} : v \in V\}$ shows $p(\overline{G})$ is well-defined and at least $1$.
   - Since $G$ is connected with at least two vertices, it contains an edge $u v$, which forms an induced $P_2$, so $\mathrm{path}(G) \ge 2$.

2. **Case $p(\overline{G}) \ge 2$ (`conjecture137`):**
   Immediately,
   $$\frac{4}{p(\overline{G})} \le \frac{4}{2} = 2 \le \mathrm{path}(G).$$

3. **Case $p(\overline{G}) = 1$ (`connected_of_pathCoverNumber_eq_one`):**
   A single path in $\overline{G}$ covers all of $V(G)$, so $\overline{G}$ is **connected**.

4. **Seinsche's Theorem (`exists_induced_P4`):**
   *Every finite simple graph $G$ on $|V| \ge 2$ vertices with both $G$ and $\overline{G}$ connected contains an induced $P_4$.*

   We prove this by strong induction on $n = |V(G)|$:
   - **No $2$-vertex graph works (`three_le_card_of_connected_and_compl`):** If $G$ and $\overline{G}$ are both connected, then $|V| \ge 3$.
   - **Delete any vertex $x_0 \in V$:** Let $H = G - x_0$ on $n - 1 \ge 2$ vertices.
   - **Case 1 (Both $H$ and $\overline{H}$ are connected):** By the induction hypothesis, $H$ already contains an induced $P_4$, which is an induced $P_4$ in $G$.
   - **Case 2 ($\overline{H}$ is disconnected, `exists_induced_P4_of_compl_not_connected`):** Since $G$ is connected, $x_0$ has a neighbor $u \in V(H)$ in $G$. Pick $z \in V(H)$ in a different connected component of $\overline{H}$ than $u$. Because $\overline{G}$ is connected, any $\overline{G}$-walk from $u$ or $z$ to $x_0$ yields:
     - a vertex $w$ in the $\overline{H}$-component of $u$ that is non-adjacent to $x_0$ in $G$ (just before first hitting $x_0$);
     - a vertex $c$ in the $\overline{H}$-component of $z$ (hence outside $u$'s component) that is non-adjacent to $x_0$ in $G$;
     - along an $\overline{H}$-walk from $u$ ($G$-adjacent to $x_0$) to $w$ (not $G$-adjacent to $x_0$), a crossing edge $ab$ of $\overline{H}$ with $x_0 a \in E(G)$ and $x_0 b \notin E(G)$.
     Since $a, b$ lie in $u$'s $\overline{H}$-component while $c$ does not, neither $ac$ nor $bc$ is an edge of $\overline{H}$, so both $ac$ and $bc$ are edges of $G$. Thus $[x_0, a, c, b]$ is an induced $P_4$ in $G$.
   - **Case 3 ($H$ is disconnected):** Apply Case 2 to $\overline{G}$ to get an induced $P_4$ $[a, b, c, d]$ in $\overline{G}$; since $P_4$ is self-complementary, $[b, d, a, c]$ is an induced $P_4$ in $G$ (`isInducedPath_of_compl_P4`).

   Consequently $\mathrm{path}(G) \ge 4 = \frac{4}{1} = \frac{4}{p(\overline{G})}$.

## Lean 4 Verification

- Lean file: [`LeanProofs/WOWII137.lean`](../../LeanProofs/WOWII137.lean)
- Toolchain: `leanprover/lean4:v4.35.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` (`0` sorries)
