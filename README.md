# Formal Resolution of R. J. Mathar's Conjecture on OEIS A396574 and OEIS A144872

**Author:** Zongkai Lin (林宗恺)  
**Affiliation:** Shanghai Jiao Tong University School of Medicine (上海交通大学医学院)  
**Date:** December 2, 2026  
**Paper:** [PDF (`paper/paper.pdf`)](paper/paper.pdf) | [LaTeX Source (`paper/main.tex`)](paper/main.tex)

A machine-checked Lean 4 (`v4.33.1` + `Mathlib v4.33.1`) proof resolving **R. J. Mathar's conjecture** (July 21, 2026, [OEIS A396574](https://oeis.org/A396574)) and establishing the first explicit closed-form formula for [OEIS A144872](https://oeis.org/A144872) (Alois P. Heinz, 2008), the fundamental row periods of the Halbeisen–Hungerbühler shadow transform array [OEIS A144871](https://oeis.org/A144871).

---

## 1. Mathematical Statement

Let $n, k \ge 1$ be positive integers.

1. **Shadow Transform Array ([OEIS A144871](https://oeis.org/A144871), Heinz 2009):**
   Following Halbeisen and Hungerbühler (*Notes on Number Theory and Discrete Mathematics*, 1999), the $(n, k)$-entry of `A144871` is the $n$-th term of the shadow transform of $j \mapsto \binom{j + k - 1}{k}$:
   $$A_{144871}(n, k) = \#\left\{\, j \in \{0, 1, \dots, n - 1\} : n \;\Big|\; \binom{j + k - 1}{k} \,\right\}$$
   where at $j = 0$ and $k \ge 1$, $\binom{k - 1}{k} = 0$ is divisible by $n$.

2. **Fundamental Row Periods ([OEIS A144872](https://oeis.org/A144872), Heinz 2008):**
   $A_{144872}(n)$ denotes the least positive period $P \ge 1$ of the $n$-th row $k \mapsto A_{144871}(n, k)$ ($k \ge 1$):
   $$A_{144872}(n) = \min\left\{\, P \ge 1 : \forall k \ge 1,\; A_{144871}(n, k + P) = A_{144871}(n, k) \,\right\}.$$

3. **Simultaneous Binomial Divisibility Threshold ([OEIS A396574](https://oeis.org/A396574), Xie 2026):**
   $$A_{396574}(n) = \min\left\{\, k \ge 1 : \forall m \in \{1, \dots, n - 1\},\; n \;\Big|\; \binom{k}{m} \,\right\}.$$

4. **Conjecture (R. J. Mathar, July 21, 2026, [OEIS A396574](https://oeis.org/A396574)):**
   > *"Seems to differ from A144872 only at a(2)."*

### Main Theorem

Define the arithmetic function
$$L(n) = n \prod_{p \mid n} p^{\lfloor \log_p(n - 1) \rfloor} \qquad (n \ge 1).$$

We prove in Lean 4 without `sorry` or `native_decide`:
1. **Closed Form for `A396574`** (`A396574_eq_closedForm`): For every $n \ge 1$,
   $$A_{396574}(n) = L(n) = n \prod_{p \mid n} p^{\lfloor \log_p(n - 1) \rfloor}.$$
2. **Closed Form for `A144872`** (`A144872_formula`): For every $n \ge 1$,
   $$A_{144872}(n) = \begin{cases} 1, & n = 2, \\ n \displaystyle\prod_{p \mid n} p^{\lfloor \log_p(n - 1) \rfloor}, & n \ne 2. \end{cases}$$
3. **Resolution of Mathar's Conjecture** (`mathar_conjecture_A396574_A144872`): For every $n \ge 1$,
   $$A_{396574}(n) = A_{144872}(n) \iff n \ne 2, \qquad\text{with } A_{144872}(2) = 1 \text{ and } A_{396574}(2) = 2.$$

---

## 2. Proof Architecture

1. **Degenerate Boundary Cases ($n = 1, 2$):**
   - For $n = 1$, $A_{144871}(1, k) = 1$ identically, so $A_{144872}(1) = 1 = A_{396574}(1)$.
   - For $n = 2$, $j \in \{0, 1\}$ yields $\binom{k - 1}{k} = 0$ (even) and $\binom{k}{k} = 1$ (odd) for every $k \ge 1$, so $A_{144871}(2, k) = 1$ is constant of period $A_{144872}(2) = 1$, whereas $2 \mid \binom{k}{1} = k$ forces $A_{396574}(2) = 2$. This explains the unique discrepancy at $n = 2$.

2. **Logarithmic Invariance Across $[1, n - 2]$ and $[1, n - 1]$ for $n \ge 3$:**
   For $j \ge 1$, substituting $r = j - 1 \in \{0, \dots, n - 2\}$ rewrites $\binom{j + k - 1}{k} = \binom{k + r}{r}$. For every $n \ge 3$ and every prime $p \mid n$, $\gcd(p, n - 1) = 1$ prevents $n - 1$ from being a positive power of $p$, whence
   $$\lfloor \log_p(n - 2) \rfloor = \lfloor \log_p(n - 1) \rfloor \qquad (\forall n \ge 3,\; \forall p \mid n).$$

3. **Unified $p$-adic Valuation Equivalence:**
   From the paired identities
   $$r! \binom{K}{r} = K \prod_{i = 1}^{r - 1} (K - i), \qquad r! \binom{k + r}{r} = (k + 1) \prod_{i = 1}^{r - 1} ((k + 1) + i),$$
   ultrametric $p$-adic induction across prime powers $r = p^c \le M$ proves that for $n \ge 3$:
   $$\Big(\forall m \in [1, n - 1],\; n \mid \binom{K}{m}\Big) \iff L(n) \mid K \iff \Big(\forall r \in [1, n - 2],\; n \mid \binom{K - 1 + r}{r}\Big).$$

4. **Exact Periodicity and Minimality ($n \ge 3$):**
   - *Upper bound ($A_{144872}(n) \le L(n)$)*: By Vandermonde's convolution $\binom{L(n) + k + r}{r} = \sum_{u + v = r} \binom{L(n)}{u} \binom{k + r}{v}$ and $n \mid \binom{L(n)}{u}$ for $1 \le u \le n - 2$, each divisibility indicator is $L(n)$-periodic.
   - *Lower bound ($L(n) \le A_{144872}(n)$)*: For $n \ge 3$, $j = 1$ never contributes ($\binom{k}{k} = 1 \not\equiv 0 \pmod n$), so $A_{144871}(n, k) \le n - 1$ with equality if and only if $L(n) \mid (k + 1)$. Evaluating any positive row period $P$ at $k_0 = L(n) - 1 \ge 2$ forces $A_{144871}(n, L(n) - 1 + P) = n - 1$, hence $L(n) \mid (L(n) + P)$, so $L(n) \mid P$ and $P \ge L(n)$.

---

## 3. Repository Structure & Verification

- `paper/paper.pdf` & `paper/main.tex`: Self-contained mathematical paper presenting the human-readable proofs, OEIS background, and Lean 4 correspondence table.
- `ShadowBinomialPeriods/Basic.lean`: Definitions (`A144871`, `A144872`, `A396574`, `closedForm`), complete formal proofs, OEIS data sanity-check theorems (`A144871_table_check`, `oeis_initial_terms_check`), and `#print axioms` checks.
- `ShadowBinomialPeriods.lean`: Top-level library entrypoint.
- `lakefile.toml` & `lean-toolchain`: Reproducible Lake configuration pinned to `leanprover/lean4:v4.33.1` and `Mathlib v4.33.1`.

### Axiom Audit

All theorems depend solely on Lean 4's three standard foundational axioms:
```text
'ShadowBinomialPeriods.A396574_eq_closedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.A144872_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.A144872_eq_ite_A396574' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.mathar_conjecture_A396574_A144872' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide` is never used).

### Build Instructions

```bash
lake exe cache get
lake build
```

---

## 4. Citation & License

This project is released under the [MIT License](LICENSE). If you use or reference this formal proof, please cite:

```bibtex
@misc{lin2026oeisA396574,
  author       = {Lin, Zongkai},
  title        = {Formal Resolution of R. J. Mathar's Conjecture on OEIS A396574 and OEIS A144872},
  year         = {2026},
  month        = nov,
  howpublished = {\url{https://github.com/linzongkai78-blip/oeis-a396574-a144872-proof}},
  note         = {Lean 4 formalization, Shanghai Jiao Tong University School of Medicine}
}
```
