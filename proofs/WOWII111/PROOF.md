# Walkthrough: Written on the Wall II, Conjecture 111

This walkthrough explains the proof of `WrittenOnTheWallII.GraphConjecture111.conjecture111`
formalized in [WOWII111.lean](../../LeanProofs/WOWII111.lean).

## Statement

Let $G$ be a finite, connected, nonempty simple graph on $n = |V(G)|$ vertices.

- $\alpha = \alpha(G)$ is the independence number of $G$.
- $S$ is the set of vertices of maximum degree in the complement $G^c$ (equivalently, vertices of
  minimum degree $d = \delta(G)$ in $G$).
- $\overline{N}(S)$ is the open neighborhood of $S$ in $G^c$, that is, all vertices $w$ that are
  distinct from and non-adjacent in $G$ to at least one vertex $v \in S$.
- For each vertex $v$, $l(v)$ is the independence number of the subgraph induced by the
  neighborhood $N_G(v)$, and $l(G) = \frac{1}{n} \sum_{v \in V(G)} l(v)$ is their average.

The theorem states:

$$\alpha(G) \le \left\lceil 1 + |\overline{N}(S)| \cdot (l(G) - 1) \right\rceil.$$

## Why the bound is tight

Take $k - 1$ triangles arranged in a chain by identifying consecutive vertices, and attach one
pendant leaf to an end vertex. This graph has $n = 2k$ vertices, $\alpha = k$, minimum degree
$d = 1$ (attained at the single leaf), $|\overline{N}(S)| = 2k - 2$, and
$\sum_v (l(v) - 1) = k - 1$. Then

$$1 + |\overline{N}(S)| \cdot (l(G) - 1) = 1 + (2k - 2)\frac{k - 1}{2k} = k - 1 + \frac{1}{k},$$

whose ceiling is $k = \alpha(G)$. As $k \to \infty$, the fractional part shrinks to $0$, so the
ceiling cannot be removed or tightened by any additive constant.

## Proof idea in four steps

If $\alpha \le 1$, the bound is immediate: when $n = 1$, $\overline{N}(S) = \emptyset$ and the
right-hand side is $\lceil 1 \rceil = 1$; when $n \ge 2$, connectedness gives every vertex at
least one neighbor, so $l(v) \ge 1$ and $l(G) \ge 1$.

Now assume $\alpha \ge 2$ (so $n \ge 3$ and $d \ge 1$), fix a maximum independent set $I$ of size
$\alpha$, and write

$$\Delta = \sum_{v \in V(G)} (l(v) - 1) = n \cdot (l(G) - 1).$$

Because $\alpha$ is an integer, $\alpha \le \lceil 1 + |\overline{N}(S)| \cdot \Delta / n \rceil$
follows from the strict integer inequality

$$n(\alpha - 2) < |\overline{N}(S)| \cdot \Delta.$$

We obtain this strict inequality by combining two lower bounds on $\Delta$ with a lower bound on
$|\overline{N}(S)|$.

### Step 1: A connectivity lower bound on $\Delta$

We prove $\sum_{v \in V(G)} (l(v) - 1) \ge |I| - 1$ for every connected graph $G$ and every
independent set $I \subseteq V(G)$, by strong induction on $n = |V(G)|$.

- If $|I| \le 1$, the left-hand side is non-negative and the right-hand side is $0$, so the
  inequality holds trivially.
- Otherwise $|I| \ge 2$. Pick two distinct vertices $a, b \in I$. Since $G$ is connected, there is
  a walk from $a$ to $b$; its first step moves to a neighbor $u$ of $a$, and because $I$ is
  independent we have $u \notin I$.
- Delete $u$ and decompose $H = G - u$ into its connected components. Let $\mathcal{A}$ be the
  family of $k = |\mathcal{A}| \ge 1$ connected components of $H$ that intersect $I$.
- Since $G$ is connected, every component $C \in \mathcal{A}$ contains at least one neighbor
  $w_C \in C$ of $u$ (take the last vertex before $u$ on a walk from any vertex of $C$ to $u$).
  Distinct components of $H$ have no edges between them, so $\{w_C : C \in \mathcal{A}\}$ is an
  independent subset of $N_G(u)$ of size $k$, giving $l(u) \ge k$.
- Each component $C \in \mathcal{A}$ induces a connected subgraph $H[C]$ with $|C| \le n - 1 < n$
  and independent set $I \cap C$ of size at least $1$. Moreover, restricting to an induced subgraph
  cannot increase neighborhood independence numbers, so $l_{H[C]}(v) \le l_G(v)$ for every
  $v \in C$. Applying the induction hypothesis to each $H[C]$ and summing with $u$ yields
  $$\sum_{v \in V(G)} (l(v) - 1) \ge (l(u) - 1) + \sum_{C \in \mathcal{A}} \sum_{v \in C} (l(v) - 1)
    \ge (k - 1) + \sum_{C \in \mathcal{A}} (|I \cap C| - 1) = |I| - 1.$$

Taking $I$ to be a maximum independent set gives $\Delta \ge \alpha - 1$.

### Step 2: A degree-counting lower bound on $\Delta$

Counting edges between $I$ and $V \setminus I$ in two ways, and using $l(v) \ge |N_I(v)|$ together
with $l(v) \ge 1$ for every $v \in V \setminus I$, gives

$$\sum_{u \in I} \deg_G(u) = \sum_{v \in V \setminus I} |N_I(v)| \le (n - \alpha) + \Delta.$$

- In general, every $u \in I$ has $\deg_G(u) \ge d$, so $\Delta \ge \alpha(d + 1) - n$.
- If $S$ is a clique in $G$, then $|I \cap S| \le 1$, while every vertex outside $S$ has degree at
  least $d + 1$. Hence $\sum_{u \in I} \deg_G(u) \ge \alpha(d + 1) - 1$, giving
  $$\Delta \ge \alpha(d + 2) - n - 1.$$

Also, any vertex $u \in I$ has all its neighbors in $V \setminus I$, so $\alpha + d \le n$.

### Step 3: Lower bound on $|\overline{N}(S)|$

Every vertex $v$ satisfies $\deg_G(v) + \deg_{G^c}(v) = n - 1$, so every $v \in S$ has
$\deg_{G^c}(v) = n - 1 - d$.

- **Case A ($S$ is not a clique):** Pick two distinct non-adjacent vertices $u, v \in S$. Then
  $u \in \overline{N}(S)$ (via $v$), and every vertex $w \notin \overline{N}(S)$ must satisfy
  $w \ne u$ and $uw \in E(G)$. Thus $|V \setminus \overline{N}(S)| \le \deg_G(u) = d$, so
  $$|\overline{N}(S)| \ge n - d.$$
- **Case B ($S$ is a clique):** Picking any $v_0 \in S$ immediately gives
  $N_{G^c}(v_0) \subseteq \overline{N}(S)$, so
  $$|\overline{N}(S)| \ge n - 1 - d.$$

### Step 4: Concave quadratic closure

Combining Steps 1 to 3 reduces both cases to elementary integer inequalities over
$\alpha \ge 2$, $d \ge 1$, $\alpha + d \le n$:

- **Case A:** $(n - d) \cdot \max(\alpha - 1,\; \alpha(d + 1) - n) > n(\alpha - 2)$.
  When $n > d(\alpha - 1)$, the first branch $\alpha - 1$ already suffices. Otherwise
  $n \in [\alpha + d,\; d(\alpha - 1)]$ (which forces $\alpha \ge 3$), and the second branch
  gives a concave quadratic in $n$ that is strictly positive at both endpoints:
  $(d - 1)\alpha(\alpha - 2) + 2d > 0$ at $n = \alpha + d$ and
  $d(\alpha - 2)(d + 1) > 0$ at $n = d(\alpha - 1)$.
- **Case B:** $(n - 1 - d) \cdot \max(\alpha - 1,\; \alpha(d + 2) - n - 1) > n(\alpha - 2)$.
  When $n > (d + 1)(\alpha - 1)$, the first branch $\alpha - 1$ suffices. Otherwise
  $n \in [\alpha + d,\; (d + 1)(\alpha - 1)]$ (again forcing $\alpha \ge 3$), and the concave
  quadratic in $n$ is strictly positive at both endpoints:
  $d((\alpha - 2)^2 + (\alpha - 1)) + 1 > 0$ at $n = \alpha + d$ and
  $(d + 1)^2(\alpha - 2) > 0$ at $n = (d + 1)(\alpha - 1)$.

Hence $n(\alpha - 2) < |\overline{N}(S)| \cdot \Delta$ in both cases, completing the proof.
