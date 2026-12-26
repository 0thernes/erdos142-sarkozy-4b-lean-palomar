# Square-difference-free sets: unconditional exponent 0.758077360844 (Lean 4 + Mathlib)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

This repository proves a **general asymptotic interval-moment criterion** in Lean 4 (`v4.35.0-rc2` + Mathlib, module system) and specializes it to establish an unconditional lower bound in the **Furstenberg–Sárközy theorem** (constant **4b** of the [Tao–Davis–Ivanisvili optimization constants catalogue](https://github.com/teorth/optimizationproblems/blob/main/constants/4b.md)) with exact rational exponent:

$$\alpha = \frac{189{,}519{,}340{,}211}{250{,}000{,}000{,}000} = 0.758077360844.$$

For every $\varepsilon > 0$ and all sufficiently large $N$, there exists a square-difference-free subset $A \subseteq \{1,\dots,N\}$ with $|A| \ge N^{0.758077360844 - \varepsilon}$.

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648); `0_0@0thernes.art`)
- **Provenance & Attribution:** Built on and extending Eric Naslund's Apache-2.0 Lean 4 formalization [`enaslund/sarkozy-lower-bound-0.758`](https://github.com/enaslund/sarkozy-lower-bound-0.758) ([PALOMAR-2026-09-19-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-09-19-000006&version=2), exponent `0.7580758318008816`), retaining full Apache-2.0 attribution in [NOTICE](NOTICE). Zero code or data from unlicensed third-party repositories is used anywhere in this repository.
- **Improvement over prior bounds:**
  - `+1.529 × 10⁻⁶` over Naslund's unstarred Palomar-registered `0.7580758318` (`PALOMAR-2026-09-19-000006`).
  - `+7.64 × 10⁻⁷` over the previously merged starred `0.7580765968*` (`[Don2026-4b-allN]`).
- **Status:** Unrefereed research formalization prepared with AI assistance under human direction (see [formalization.yaml](formalization.yaml)). Not externally peer reviewed.

---

## Core Mathematical Innovation: Symbolic $K$-Level Linear-Hull Overlap Recursion

In the predecessor formalization (`0.7580758318`), the 3,645-row `(19,23)` outer schedule required strict disjointness $A_x + W_x \le A_y$ on *every* modular square-related pair, including pairs sharing the same base-19 low digit word (`same19` edges).

In [`Sarkozy/Odd437Overlap.lean`](Sarkozy/Odd437Overlap.lean), [`Sarkozy/Odd437StrictOrder.lean`](Sarkozy/Odd437StrictOrder.lean), and [`Sarkozy/OddOrderOverlap437.lean`](Sarkozy/OddOrderOverlap437.lean), we replace single-layer strict separation on `same19` pairs with a **symbolic $K$-level linear-hull overlap recursion** ($K = \text{odd437Depth} = 10^{15}$):

1. **Strict `diff19` separation:** Every square-related pair with distinct base-19 low words (`2,681,725` edges) satisfies $A_x + W_x \le A_y$.
2. **Controlled `same19` overlap:** Every distinct square-related pair sharing the same base-19 low word (`20,855` edges) satisfies the two boundary inequalities:
   $$A_x + \frac{187}{200} W_x \le A_y \qquad\text{and}\qquad A_x + W_x \le A_y + \frac{11}{200} W_y.$$
3. **Global base-19 linear-hull envelope:** Every `PrimeLowRelated 19 3` pair (`72,390` ordered pairs) satisfies:
   $$A_x + W_x \le \frac{187}{200} + \frac{13}{11} A_y.$$
4. **Inductive closure from singleton seed `[2/5, 3/5]`:** By convex combination with $t = \frac{200}{11} a_v$ when $a_v < \frac{11}{200}$ (and direct application of the second bound when $a_v \ge \frac{11}{200}$), iterating the single-layer schedule $K$ times produces a **strictly ordered** low support at restricted depths $(3K, 2K)$ with exact multiplicative moment $(1/5)^f \cdot Z_{\text{outer}}^{K-1}$. Because $K = 10^{15}$ stays completely symbolic, the expanded CRT alphabet modulo $(19^3 \cdot 23^2)^{2 \cdot 10^{15}} = 3{,}628{,}411^{2 \cdot 10^{15}}$ is proved without ever enumerating depth-$K$ words.

---

## Exported Submission Theorems (`Challenge.lean` / `Solution.lean`)

Both theorems in [`Solution.lean`](Solution.lean) match [`Challenge.lean`](Challenge.lean) via [`comparator.json`](comparator.json), with zero `sorry`, zero `native_decide`, zero custom axioms, and foundational dependencies restricted strictly to `[propext, Classical.choice, Quot.sound]`:

1. `SarkozySubmission.interval_moment_bound` — general finite interval-moment criterion for pairwise coprime square bases.
2. `SarkozySubmission.improved_bound` — unconditional all-large-$N$ lower bound:
   $$\forall \varepsilon > 0,\ \exists N_0,\ \forall N \ge N_0,\ \exists A \subseteq \{1,\dots,N\}\text{ square-difference-free},\ |A| \ge N^{189519340211/250000000000 - \varepsilon}.$$

### Nine Kernel-Checked Components

| Component | Base | Exponent $f_i$ (exact 25-decimal rational) | Certificate |
|---|---|---|---|
| Prime chains (6) | $3^2, 7^2, 11^2, 31^2, 59^2, 103^2$ | Sum $= 0.5297100745403283010620527$ | [`Sarkozy/PrimeChains.lean`](Sarkozy/PrimeChains.lean), [`Sarkozy/ChainMoments.lean`](Sarkozy/ChainMoments.lean) |
| Odd `(5,43)` | $215^6$ | `0.0264912018859118730058752` | 4,913 rows, 1,861 width powers ([`Sarkozy/Odd215Certificate.lean`](Sarkozy/Odd215Certificate.lean)) |
| Odd `(19,23)` overlap | $3628411^{2 \cdot 10^{15}}$ | `0.0681594816835784747804036` | 3,645 outer rows, $K=10^{15}$ symbolic overlap ([`Sarkozy/Odd437Overlap.lean`](Sarkozy/Odd437Overlap.lean), [`Sarkozy/Odd437Certificate.lean`](Sarkozy/Odd437Certificate.lean)) |
| Binary 25-state | $4^{10^{16}}$ | `0.1549215518965571548218437` | 25 states / 94 branches, symbolic depth $10^{16}$ ([`Sarkozy/BinaryRows.lean`](Sarkozy/BinaryRows.lean), [`Sarkozy/BinaryDepth.lean`](Sarkozy/BinaryDepth.lean)) |
| **Total surplus** | — | $\sum f_i - \alpha = 570{,}706{,}962{,}472{,}002 / 10^{25} > 0$ | [`Sarkozy/Parameters.lean`](Sarkozy/Parameters.lean) (`componentPowers_surplus`) |

---

## Independent Verification & Reproducibility

1. **Sequential Lean 4 build & axiom audit:**
   ```bash
   ./scripts/build-sequential.sh
   lake env leanchecker --fresh Solution
   ```
   All 119 proof `.lean` files use the Lean 4.35 module system (`module` on line 1), contain `<= 10,000` lines each, zero `sorry`, zero `native_decide`, and zero custom axioms (`Challenge.lean` contains only the two deliberate Palomar statement placeholders).
2. **Independent exact-integer Python witness replay (6/6 negative controls):**
   ```bash
   python3 scripts/verify_witnesses_independent.py
   ```
   Independently replays all 2,681,725 `diff19` edges, 20,855 `same19` edges, 72,390 `env19` pairs, all 4,913 `(5,43)` rows, the 25-state binary automaton, and exact rational exponent surplus, plus 6 deliberate tamper/negative controls.
3. **Official Palomar mechanical preflight:** Configured in [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) pinned to `PalomarRegistry/PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` (`palomar-standard-v1`).

---

## License & Citation

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE); see [NOTICE](NOTICE) for full upstream attribution to Eric Naslund, `PALOMAR-2026-09-19-000006`). Machine-readable citation metadata is provided in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).
