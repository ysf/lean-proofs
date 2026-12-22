# Erdős Problem 697 (`density_exists` and `variants.delta_lt`)

- **Upstream source:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/697.lean`)
- **Lean module:** `LeanProofs/Erdos697DeltaLt.lean`
- **Theorems proved:**
  1. `Erdos697.density_exists (m : ℕ) (α : ℝ)`
  2. `Erdos697.erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (0 sorries, 0 custom axioms, 0 `native_decide`)

## Proof Sketch

Let $D(m, \alpha) = \{d \in \mathbb{N} \mid d \equiv 1 \pmod m,\; 1 < d < \exp(m^\alpha)\}$ and let
$A(m, \alpha) = \{n \in \mathbb{N} \mid \exists d \in D(m, \alpha),\; d \mid n\}$.

1. **Existence of the natural density (`density_exists`):**
   Because every $d \in D(m, \alpha)$ satisfies $d < \exp(m^\alpha)$, the set $D(m, \alpha)$ is finite.
   Its product $L = \prod_{d \in D(m, \alpha)} d$ is strictly positive, and $n + L \in A(m, \alpha) \iff n \in A(m, \alpha)$
   for every $n \in \mathbb{N}$. Partitioning $[0, N)$ into $\lfloor N / L \rfloor$ complete blocks of length $L$
   plus a remainder of length $N \bmod L < L$ squeezes the partial density between $c / L - c / N$ and
   $c / L + L / N$, where $c = |A(m, \alpha) \cap [0, L)|$. Hence $A(m, \alpha)$ has exact natural density $c / L$.

2. **Strict upper bound (`erdos_697.variants.delta_lt`):**
   For every $N \ge 1$ and $d \in D(m, \alpha)$, the multiples of $d$ below $N$ inject via $n \mapsto n / d$
   into $\{0, \dots, \lfloor N / d \rfloor\}$, giving at most $N / d + 1$ elements. Summing over $D(m, \alpha)$
   and letting $N \to \infty$ yields the finite union bound
   $$\delta(m, \alpha) \le \sum_{d \in D(m, \alpha)} \frac{1}{d}.$$
   If $D(m, \alpha) = \emptyset$, then $\delta(m, \alpha) \le 0 < (m^\alpha + 1) / m$ since $m > 0$.
   Otherwise let $d_{\max} = \max D(m, \alpha)$ and $K = (d_{\max} - 1) / m \ge 1$.
   Every $d \in D(m, \alpha)$ has the form $d = k m + 1$ with $1 \le k \le K$, and
   $K \le K m < d_{\max} < \exp(m^\alpha)$ gives $\log K < m^\alpha$.
   By induction using $1 - 1 / (k + 1) \le \exp(-1 / (k + 1))$ (`Real.add_one_le_exp`),
   $\sum_{k=1}^{K} \frac{1}{k} \le 1 + \log K$. Therefore:
   $$\delta(m, \alpha) \le \sum_{k=1}^{K} \frac{1}{k m + 1} < \frac{1}{m} \sum_{k=1}^{K} \frac{1}{k} \le \frac{1 + \log K}{m} < \frac{m^\alpha + 1}{m}.$$
