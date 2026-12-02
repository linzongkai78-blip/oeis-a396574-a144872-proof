# Shadow Binomial Periods: Closed Form for A144872 and Resolution of Mathar's Conjecture

[![Paper PDF](https://img.shields.io/badge/Paper-PDF-b31b1b.svg)](paper/paper.pdf)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](lean-toolchain)
[![Sorry-free](https://img.shields.io/badge/Sorry--free-verified-brightgreen.svg)](ShadowBinomialPeriods/Basic.lean)
[![OEIS A396574](https://img.shields.io/badge/OEIS-A396574-0055aa.svg)](https://oeis.org/A396574)
[![OEIS A144872](https://img.shields.io/badge/OEIS-A144872-0055aa.svg)](https://oeis.org/A144872)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Zongkai Lin (林宗恺)** · Shanghai Jiao Tong University School of Medicine  
**Manuscript:** [Read Paper (`paper/paper.pdf`)](paper/paper.pdf) · [LaTeX Source (`paper/main.tex`)](paper/main.tex)

---

> [!IMPORTANT]
> **Main Theorem (Machine-Checked in Lean 4 + Mathlib, Zero `sorry`, Zero `native_decide`)**  
> Define $L(n) = n \displaystyle\prod_{p \mid n} p^{\lfloor \log_p(n - 1) \rfloor}$ for $n \ge 1$. Then:
> 1. **Closed Form for [OEIS A396574](https://oeis.org/A396574):** $A_{396574}(n) = L(n)$ for all $n \ge 1$.
> 2. **First Explicit Closed Form for [OEIS A144872](https://oeis.org/A144872):** $A_{144872}(2) = 1$ and $A_{144872}(n) = L(n)$ for all $n \ne 2$.
> 3. **Resolution of R. J. Mathar's Conjecture (July 21, 2026):** $A_{396574}(n) = A_{144872}(n) \iff n \ne 2$.

| $n$ | 1 | **2** | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $A_{396574}(n)$ | 1 | **2** | 3 | 8 | 5 | 72 | 7 | 32 | 27 | 400 | 11 | 864 |
| $A_{144872}(n)$ | 1 | **1** | 3 | 8 | 5 | 72 | 7 | 32 | 27 | 400 | 11 | 864 |
| $L(n)$ | 1 | **2** | 3 | 8 | 5 | 72 | 7 | 32 | 27 | 400 | 11 | 864 |

---

## 1. Mathematical Definitions

For positive integers $n, k \ge 1$:

- **Shadow Transform Array ([OEIS A144871](https://oeis.org/A144871), Heinz 2009):** Following Halbeisen & Hungerbühler (*Notes on Number Theory and Discrete Mathematics*, 1999),
  $$A_{144871}(n, k) = \#\left\{\, j \in \{0, 1, \dots, n - 1\} : n \;\Big|\; \binom{j + k - 1}{k} \,\right\}.$$
- **Fundamental Row Periods ([OEIS A144872](https://oeis.org/A144872), Heinz 2008):**
  $$A_{144872}(n) = \min\left\{\, P \ge 1 : \forall k \ge 1,\; A_{144871}(n, k + P) = A_{144871}(n, k) \,\right\}.$$
- **Simultaneous Binomial Divisibility Threshold ([OEIS A396574](https://oeis.org/A396574), Xie 2026):**
  $$A_{396574}(n) = \min\left\{\, k \ge 1 : \forall m \in \{1, \dots, n - 1\},\; n \;\Big|\; \binom{k}{m} \,\right\}.$$

---

## 2. Proof Overview

1. **Unique Discrepancy at $n = 2$:** For $n = 2$, $j \in \{0, 1\}$ gives $\binom{k-1}{k} = 0$ (even) and $\binom{k}{k} = 1$ (odd), so $A_{144871}(2, k) \equiv 1$ has period $A_{144872}(2) = 1$, whereas $2 \mid \binom{k}{1} = k$ forces $A_{396574}(2) = 2$.
2. **Logarithmic Invariance ($n \ge 3$):** Re-indexing $r = j - 1 \in \{0, \dots, n - 2\}$ gives $\binom{j+k-1}{k} = \binom{k+r}{r}$. Because $\gcd(p, n - 1) = 1$ for every prime $p \mid n$, $n - 1$ is never a positive power of $p$, whence
   $$\lfloor \log_p(n - 2) \rfloor = \lfloor \log_p(n - 1) \rfloor \qquad (\forall n \ge 3,\; \forall p \mid n).$$
3. **Unified $p$-adic Valuation Characterization:** Using the paired identities $r!\binom{K}{r} = K\prod_{i=1}^{r-1}(K-i)$ and $r!\binom{k+r}{r} = (k+1)\prod_{i=1}^{r-1}((k+1)+i)$, ultrametric induction over prime powers $r = p^c \le M$ yields, for all $n \ge 3$,
   $$\Big(\forall m \in [1, n - 1],\; n \mid \binom{K}{m}\Big) \iff L(n) \mid K \iff \Big(\forall r \in [1, n - 2],\; n \mid \binom{K - 1 + r}{r}\Big).$$
4. **Exact Periodicity and Minimality ($n \ge 3$):**
   - *Upper bound ($A_{144872}(n) \le L(n)$):* Vandermonde's convolution $\binom{L(n)+k+r}{r} = \sum_{u+v=r}\binom{L(n)}{u}\binom{k+r}{v}$ shows each divisibility indicator is $L(n)$-periodic.
   - *Lower bound ($L(n) \le A_{144872}(n)$):* Since $j = 1$ never contributes ($\binom{k}{k} = 1$), $A_{144871}(n, k) \le n - 1$ with equality iff $L(n) \mid (k + 1)$. Evaluating any period $P \ge 1$ at $k_0 = L(n) - 1$ forces $L(n) \mid (L(n) + P)$, hence $L(n) \mid P$.

Full human-readable proofs are provided in [paper/paper.pdf](paper/paper.pdf).

---

## 3. Repository Structure & Verification

| File | Description |
| :--- | :--- |
| [`paper/paper.pdf`](paper/paper.pdf) | Complete 7-page mathematical manuscript (compiled PDF) |
| [`paper/main.tex`](paper/main.tex) | Self-contained LaTeX source of the manuscript |
| [`ShadowBinomialPeriods/Basic.lean`](ShadowBinomialPeriods/Basic.lean) | Complete Lean 4 formalization, OEIS sanity checks, and `#print axioms` audit |
| [`ShadowBinomialPeriods.lean`](ShadowBinomialPeriods.lean) | Top-level library entrypoint |
| [`lakefile.toml`](lakefile.toml) & [`lean-toolchain`](lean-toolchain) | Reproducible build configuration pinned to `leanprover/lean4:v4.33.1` & `Mathlib v4.33.1` |

### Axiom Audit & Local Build

All main theorems depend exclusively on Lean 4's three standard foundational axioms (`[propext, Classical.choice, Quot.sound]`):
```text
'ShadowBinomialPeriods.A396574_eq_closedForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.A144872_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.A144872_eq_ite_A396574' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShadowBinomialPeriods.mathar_conjecture_A396574_A144872' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```bash
lake exe cache get
lake build
```

---

## 4. Citation & License

Released under the [MIT License](LICENSE). If you reference this work, please use the GitHub *"Cite this repository"* button or the BibTeX entry below:

```bibtex
@misc{lin2026oeisA396574,
  author       = {Lin, Zongkai},
  title        = {Shadow Binomial Periods: Closed Form for A144872 and Resolution of Mathar's Conjecture},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/linzongkai78-blip/oeis-a396574-a144872-proof}},
  note         = {Lean 4 formalization and manuscript, Shanghai Jiao Tong University School of Medicine}
}
```
