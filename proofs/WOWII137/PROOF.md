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

4. **Seinsche's Theorem (`exists_induced_P4_aux`):**
   *Every finite simple graph $G$ on $|V| \ge 2$ vertices with both $G$ and $\overline{G}$ connected contains an induced $P_4$.*

   We prove this by strong induction on $n = |V(G)|$:
   - **No $2$-vertex graph works (`three_le_card_of_connected_and_compl`):** If $G$ and $\overline{G}$ are both connected, then $|V| \ge 3$.
   - **Delete a non-cut-vertex (`exists_noncut_vertex`):** Fix any root $r \in V$ and choose $x_0$ maximizing the graph distance $d_G(r, x_0)$. Every shortest path from $r$ to any $y \ne x_0$ avoids $x_0$, so $H = G - x_0$ is connected on $n - 1 \ge 2$ vertices.
   - **Subcase A ($\overline{H}$ is connected):** By the induction hypothesis, $H$ already contains an induced $P_4$, which is an induced $P_4$ in $G$.
   - **Subcase B ($\overline{H}$ is disconnected):** Since $G$ is connected, $x_0$ has a neighbor $u \in V(H)$ in $G$. Pick $z \in V(H)$ in a different connected component of $\overline{H}$ than $u$. Because $\overline{G}$ is connected, any $\overline{G}$-walk from $u$ to $z$ must pass through $x_0$:
     - The vertex $w$ immediately before the first hit of $x_0$ lies in the $\overline{H}$-component of $u$ and is non-adjacent to $x_0$ in $G$.
     - Walking in reverse from $z$ to $u$, the vertex $c$ immediately before the first hit of $x_0$ lies outside the $\overline{H}$-component of $u$ and is non-adjacent to $x_0$ in $G$.
     - Along an $\overline{H}$-walk from $u$ (adjacent to $x_0$ in $G$) to $w$ (non-adjacent to $x_0$ in $G$), some edge $ab$ of $\overline{H}$ crosses from a $G$-neighbor $a$ of $x_0$ to a $G$-non-neighbor $b$ of $x_0$.
     - Since $a, b$ lie in the $\overline{H}$-component of $u$ while $c$ does not, neither $ac$ nor $bc$ is an edge of $\overline{H}$, so both $ac$ and $bc$ are edges of $G$.
     - Thus $[x_0, a, c, b]$ has edges $x_0 a, a c, c b$ and non-edges $x_0 c, x_0 b, a b$: an induced $P_4$ in $G$.

   Consequently $\mathrm{path}(G) \ge 4 = \frac{4}{1} = \frac{4}{p(\overline{G})}$.

## Lean 4 Verification

- Lean file: [`LeanProofs/WOWII137.lean`](../../LeanProofs/WOWII137.lean)
- Toolchain: `leanprover/lean4:v4.35.0`
- Axioms: `[propext, Classical.choice, Quot.sound]` (`0` sorries)
