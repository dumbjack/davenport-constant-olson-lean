# Olson's Theorems on the Davenport Constant (Lean 4)

Formalized in Lean 4 by **Gemini Neon** (maintainer: Hong Haomiao / 洪浩淼, `@dumbjack`), targeting the two solved variants of `FormalConjectures/Paper/DavenportConstantRankThree.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

1. `DavenportConstantRankThree.davenport_constant_rank_three.variants.prime_power` (Olson 1969, Part I):
   $$\mathsf{D}(\mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}/p^b\mathbb{Z} \times \mathbb{Z}/p^c\mathbb{Z}) = p^a + p^b + p^c - 2 \qquad (p \text{ prime},\ a \le b \le c).$$
2. `DavenportConstantRankThree.davenport_constant_rank_three.variants.rank_two` (Olson 1969, Part II):
   $$\mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1 \qquad (1 \le n_1, n_2,\ n_1 \mid n_2).$$

## Proof Overview

- **Part 1 (`prime_power`)**: Works in the group algebra $\mathbb{F}_p[G]$ (`AddMonoidAlgebra (ZMod p) G`). Using the Frobenius identity $(1 - [e])^{p^n} = 1 - [p^n e] = 0$ in characteristic $p$, each factor $1 - [g]$ expands as a linear combination of $x_1 = 1 - [e_1]$, $x_2 = 1 - [e_2]$, $x_3 = 1 - [e_3]$ with $x_1^{p^a} = x_2^{p^b} = x_3^{p^c} = 0$. Any product of $p^a + p^b + p^c - 2$ such factors vanishes, whereas expanding $\prod (1 - [g_i])$ shows its identity coefficient would equal $1$ if no nonempty zero-sum sublist existed. The matching lower bound is witnessed by $p^a - 1$ copies of $(1,0,0)$, $p^b - 1$ copies of $(0,1,0)$, and $p^c - 1$ copies of $(0,0,1)$.
- **Part 2 (Short zero-sum constant $\eta((\mathbb{Z}/p\mathbb{Z})^2) \le 3p - 2$)**: Lifting $3p - 2$ elements $(a,b) \in (\mathbb{Z}/p\mathbb{Z})^2$ to $(a,b,1) \in (\mathbb{Z}/p\mathbb{Z})^3$ and applying Part 1 yields a nonempty zero-sum subset $I$ with $|I| \in \{p, 2p\}$. If $|I| = 2p$, removing one element leaves $2p - 1$ elements, which by $\mathsf{D}((\mathbb{Z}/p\mathbb{Z})^2) \le 2p - 1$ contains a nonempty zero-sum subset $J \subsetneq I$; then $J$ and $I \setminus J$ are complementary nonempty zero-sum subsets of sizes summing to $2p$, so one has size $\le p$.
- **Part 3 (`rank_two`)**: Strong induction on $n_1$. The base case $n_1 = 1$ follows by pigeonhole on prefix sums. For $n_1 > 1$, choose a prime $p \mid n_1$ and write $n_1 = p m_1$, $n_2 = p m_2$. Greedily extract $m_1 + m_2 - 2$ pairwise-disjoint nonempty blocks of size $\le p$ with zero sum modulo $p$ via $\eta \le 3p - 2$, plus one final disjoint block via $\mathsf{D}((\mathbb{Z}/p\mathbb{Z})^2) \le 2p - 1$ (total length $p(m_1 + m_2 - 2) + (2p - 1) = n_1 + n_2 - 1$). Each block sum lies in $\ker(\pi) = \mathrm{im}(\cdot p)$, so lifting back to $\mathbb{Z}/m_1\mathbb{Z} \times \mathbb{Z}/m_2\mathbb{Z}$ and applying the induction hypothesis yields a nonempty zero-sum sublist.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean` (744 lines)
- **Axioms**: Strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for both theorems
- **Statement Equivalence**: Verified 0 diff under `set_option pp.all true` between `Challenge` and `Solution`

## References

- J. E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory **1**(1) (1969), 8–10.
- J. E. Olson, *A combinatorial problem on finite Abelian groups, II*, J. Number Theory **1**(2) (1969), 195–199.
- Google DeepMind, [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/Paper/DavenportConstantRankThree.lean`.

## Credits & License

- **AI Formalization**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **License**: Apache-2.0
