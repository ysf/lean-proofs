# Erdős Problem 697 (Complete Solution)

- **Upstream source:** `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/697.lean`)
- **Lean entry point:** `LeanProofs/Erdos697.lean`
- **Theorems proved:**
  1. `Erdos697.density_exists (m : ℕ) (α : ℝ)`
  2. `Erdos697.erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m`
  3. `Erdos697.erdos_697.parts.i {α : ℝ} (hα : α < 1 / Real.log 2) : Tendsto (δ · α) atTop (𝓝 0)`
  4. `Erdos697.erdos_697.parts.ii {α : ℝ} (hα : 1 / Real.log 2 < α) : Tendsto (δ · α) atTop (𝓝 1)`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (0 sorries, 0 custom axioms, 0 `native_decide`)

## Proof walkthrough

For each modulus $m \ge 1$ and exponent $\alpha \in \mathbb{R}$, let
$$D(m, \alpha) = \{d \in \mathbb{N} \mid d \equiv 1 \pmod m,\; 1 < d < \exp(m^\alpha)\}$$
and let $\delta(m, \alpha)$ be the natural density of the set $A(m, \alpha)$ of integers divisible by at least one $d \in D(m, \alpha)$. R. R. Hall (1992) established a sharp threshold at $\alpha_0 = 1 / \log 2 \approx 1.4427$: as $m \to \infty$, $\delta(m, \alpha) \to 0$ whenever $\alpha < 1/\log 2$, and $\delta(m, \alpha) \to 1$ whenever $\alpha > 1/\log 2$.

The entire proof is elementary and self-contained over Mathlib4, requiring neither the Prime Number Theorem nor Siegel-Walfisz.

### 1. Existence of the density and the bound for $\alpha < 1$ (`Erdos697DeltaLt.lean`)

Because $D(m, \alpha)$ is finite, membership in $A(m, \alpha)$ is periodic modulo $L = \prod_{d \in D(m, \alpha)} d > 0$, so the natural density $\delta(m, \alpha)$ exists and equals $|A(m, \alpha) \cap [0, L)| / L$. A union bound over the multiples of each $d = k m + 1 \in D(m, \alpha)$ together with $\sum_{k=1}^{K} 1/k \le 1 + \log K$ yields $\delta(m, \alpha) < (m^\alpha + 1)/m$ for every $m > 0$, which immediately gives $\delta(m, \alpha) \to 0$ when $\alpha < 1$.

### 2. Below the threshold: $\alpha < 1/\log 2 \implies \delta(m, \alpha) \to 0$ (`PartsI.lean`)

When $1 \le \alpha < 1/\log 2$, a typical integer $n$ has roughly $\alpha \log m$ prime factors $p \in (m^2, \exp(m^\alpha)]$, and hence about $2^{\alpha \log m} = m^{\alpha \log 2}$ divisors built from those primes. Because $\alpha \log 2 < 1$, the expected number of such divisors landing in the single residue class $1 \pmod m$ (which has size $\approx 1/m$) decays as a negative power of $m$.

1. **Splitting by the number of prime factors (`ProbCRT.lean`, `Mertens.lean`):**
   Let $P$ be the set of primes in $(m^2, z]$ with $z = \lfloor \exp(m^\alpha) \rfloor$. Using exact Chinese Remainder Theorem independence modulo $Q = \prod_{p \in P} p$ and a Chebyshev-type Mertens estimate for $\sum_{p \in P} 1/p \approx \alpha \log m$, we bound the tail of integers $n$ having more than $K = \lfloor (1 - 3\eta/4) \log m / \log 2 \rfloor$ prime factors in $P$ via an exponential moment $\mathbb{E}[y^{\omega_P(n)}]$ with $y = 2$.
2. **Weighted union bound on the typical set (`PartsI.lean`, `APBounds.lean`):**
   Every remaining $n \in A(m, \alpha)$ has a divisor $d \in D(m, \alpha)$ with at most $K$ prime factors in $P$. Weighting each divisor by $2^{-\omega_P(d)}$ (and splitting out smooth divisors via Rankin's trick) bounds the density by
   $$2^K \prod_{p \in P} \left(1 - \frac{1}{2p}\right) \sum_{d \in D(m, \alpha)} \frac{2^{-\omega_P(d)}}{d}.$$
   Bounding the reciprocal sum in the arithmetic progression $d \equiv 1 \pmod m$ using elementary Brun-Titchmarsh / Selberg sieve bounds (`SelbergAP.lean`, `APBounds.lean`) yields $O((\log m)^2 / m^{3\eta/4}) \to 0$.

### 3. Above the threshold: $\alpha > 1/\log 2 \implies \delta(m, \alpha) \to 1$ (`PartsII.lean`)

When $\alpha > 1/\log 2$, choose an intermediate exponent $\beta \in (1/\log 2, \alpha)$ and split the primes into two disjoint ranges:
$$P_1 = \{p \text{ prime} : m^2 < p \le \exp(m^\beta)\}, \qquad P_2 = \{q \text{ prime} : \exp(m^\beta) < q \le \exp(m^\alpha / 2)\}.$$

1. **Subset products of $P_1$-factors fill almost all of $(\mathbb{Z}/m\mathbb{Z})^\times$ (`PartsII.lean`, `DirichletBound.lean`, `EulerPrimeSum.lean`):**
   For a typical integer $n$, its prime factors $S(n) = \{p \in P_1 : p \mid n\}$ have size $|S(n)| \approx \beta \log m$, giving $2^{|S(n)|} \approx m^{\beta \log 2} \gg m$ subset products modulo $m$. Let $A(n) \subseteq (\mathbb{Z}/m\mathbb{Z})^\times$ be the set of residue classes realized by products of subsets of $S(n)$.
   Applying Parseval's identity over all Dirichlet characters $\chi \pmod m$ relates the number of uncovered classes $|(\mathbb{Z}/m\mathbb{Z})^\times \setminus A(n)|$ to $\sum_{\chi \ne \chi_0} \prod_{p \in S(n)} |1 + \chi(p)|^2$. Averaging over $n \pmod{Q_1}$ turns the product into an Euler product bounded by $\exp(\sum_{p \in P_1} \mathrm{Re}(\chi(p)) / p)$, and an elementary Burgess-free character sum estimate (`DirichletBound.lean`, `EulerPrimeSum.lean`) shows that for all but a vanishing fraction of $n$, at most $m^{-\eta/4} \varphi(m)$ residue classes are missed.
2. **Closing the congruence with a single prime $q \in P_2$ (`PartsII.lean`, `SelbergAP.lean`):**
   For any good $n_1 \pmod{Q_1}$, let $B(n_1) = \{q \in P_2 : (q \bmod m)^{-1} \in A(n_1)\}$. Since $A(n_1)$ misses at most $m^{-\eta/4} \varphi(m)$ residue classes and the Selberg upper sieve (`SelbergAP.lean`) bounds the prime reciprocal sum in each single residue class by $O(((\alpha-\beta)\log m + 1)/\varphi(m))$, the omitted primes contribute $O(1)$ to $\sum_{q \in P_2} 1/q \approx (\alpha - \beta)\log m \to \infty$.
   By CRT independence between $Q_1$ and $Q_2$, almost all $n_2 \pmod{Q_2}$ are divisible by at least one $q \in B(n_1)$. Choosing $I \subseteq S(n_1)$ with $\prod_{p \in I} p \equiv q^{-1} \pmod m$ produces a divisor $d = q \prod_{p \in I} p \mid n$ satisfying $d \equiv 1 \pmod m$ and $1 < d < \exp(m^\alpha)$, proving $\delta(m, \alpha) \to 1$.

## Module map

| Module | Role |
|---|---|
| `LeanProofs/Defs.lean` | `Set.partialDensity`, `Set.HasDensity` matching `FormalConjecturesUtil` |
| `LeanProofs/Erdos697DeltaLt.lean` | `density_exists`, `δ`, `hasDensity_δ`, `erdos_697.variants.delta_lt` |
| `LeanProofs/Erdos697/Mertens.lean` | Elementary Chebyshev/Mertens prime bounds and shared helper lemmas |
| `LeanProofs/Erdos697/ProbCRT.lean` | Exact CRT multiplicativity, moments of $\omega_P(n)$, periodic density lower bounds |
| `LeanProofs/Erdos697/SelbergAP.lean` | Elementary Selberg upper-bound sieve in arithmetic progressions |
| `LeanProofs/Erdos697/DirichletBound.lean` | Non-principal Dirichlet character sum bounds via Pólya-Vinogradov / partial summation |
| `LeanProofs/Erdos697/EulerPrimeSum.lean` | Real-part prime reciprocal sum bounds $\sum \mathrm{Re}(\chi(p))/p$ |
| `LeanProofs/Erdos697/APBounds.lean` | Reciprocal sums of smooth and general divisors in $d \equiv 1 \pmod m$ |
| `LeanProofs/Erdos697/PartsI.lean` | Main theorem `erdos_697.parts.i` ($\alpha < 1/\log 2$) |
| `LeanProofs/Erdos697/PartsII.lean` | Main theorem `erdos_697.parts.ii` ($\alpha > 1/\log 2$) |
| `LeanProofs/Erdos697.lean` | Top-level facade in `namespace Erdos697` |
