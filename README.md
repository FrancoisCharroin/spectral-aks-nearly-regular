# Breaking the $\varepsilon^2$ Barrier for Almost-Regular Induced Subgraphs via One-Sided Spectral Control

**Hereditary $\mathbf{1}^\perp$-Interlacing, Shifted Concave Peeling, and Non-Quasirandom Separation**

**Author:** François Charroin (December 2026)  
**Preprint:** [`paper.pdf`](paper.pdf) (19 pages; LaTeX source in [`paper/spectral_aks.tex`](paper/spectral_aks.tex) and [`paper/refs.bib`](paper/refs.bib))  
**MSC 2020:** 05C35, 05C50, 05C55, 05C80, 90C20

---

## Overview & Positioning

A nonempty finite simple graph $H$ is **$(1+\varepsilon)$-nearly regular** if $\Delta(H) \le (1+\varepsilon)\delta(H)$. Write $f(G, 1+\varepsilon)$ for the largest order of a $(1+\varepsilon)$-nearly regular induced subgraph of $G$, $f^+(G, 1+\varepsilon)$ for the largest order with $\delta(G[R]) \ge 1$, and $f(n, 1+\varepsilon) := \min_{|V(G)|=n} f(G, 1+\varepsilon)$.

- **Alon, Krivelevich, and Sudakov (2008)** proved $f(G, 1+\varepsilon) \ge 0.5\,p^{\frac{144\ln(6/\varepsilon)}{\varepsilon^2}} n$ (for combinatorial density $d(G) \ge p$), $f(n, 1+\varepsilon) \ge n^{\frac{\varepsilon^2}{250\ln(1/\varepsilon)}}$, and the upper bound $f(n, c) \le 7cn/\ln n$ ($c \ge 2$).
- **Companion Upper-Bound Manuscript — Charroin (2026)** simultaneously strengthened the upper bound for all $c \ge 1 + (\ln n)^{-1}$ to $f(n, c) \le (2 + o(1))\frac{\ln c}{\ln n} n$ via a universal rank-$1$ construction and analyzed the associated positive-degree graphon variational problem (including the bipartite geometric star $W_{\mathrm{bg}}$ and its clique-capped refinement $W_{\mathrm{bg}}^*$).
- **Improved AKS — Charroin (2026)** eliminated the $\ln(1/\varepsilon)$ factor and established the sharp density-increment constant $27/4$, giving $f^+(G, 1+\varepsilon) > (1-\varepsilon)\,p^{\frac{27/4 + O(\varepsilon)}{\varepsilon^2}} n$ and $f(n, 1+\varepsilon) \ge n^{\frac{4}{27 + O(\varepsilon)}\varepsilon^2}$, while proving that conditionally negative-definite (CND) graphons force a quadratic $\Theta(\varepsilon^2)$ barrier for every constant-fraction ($\alpha = \Omega(1)$) extraction from a one-sided density cap.
- **Erdős Problem #82 ($c = 1$):** On December 12, 2026, **Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer** had a Lean 4 kernel-verified proof (`Erdos82.erdos_82`) of the qualitative limit $f(n, 1)/\log n \to \infty$ accepted on `conjectures.io`; their certified theorem is strictly qualitative with no explicit quantitative rate, leaving quantitative lower bounds for $f(n, 1)$ (and constant-spread additive relaxations $f_{\mathrm{add}}(n, K)$) open. On the upper-bound side, Dyson and McKay (2026) proved $f(n, 1) \le (\sqrt{2e} + o(1))n^{1/2}$ (with Levy (2026) conjecturing a matching $(\sqrt{2e}-o(1))n^{1/2}$ lower bound in the type-based model and proving $n^{1/2-\varepsilon}$ conditionally), Dyson (2026) sharpened small-order Ramsey bounds ($N_{\ge 6} \le 29$, $N_6 \le 52$), and Ramos, Hulak, and de Queiroz (2026) developed modular pair-trace absorption certificates.
- **Orthogonality to bounded VC-dimension / bounded total rank:** Sun, Wang, and Zeng (2026) established a single-exponential Erdős–Hajnal bound $\max\{\omega(G), \alpha(G)\} \ge n^{(Cd)^{-d}}$ for graphs of VC-dimension at most $d$ (covering semialgebraic, bounded total adjacency-rank, and bounded sign-rank classes). By contrast, our strictly **one-sided** centered spectral cap $\lambda_{\max}(P_n A P_n) \le \Lambda$ ($\Lambda \le n^{1-\beta}$) permits $\lambda_{\min}(P_n A P_n) = -\Theta(n)$, unbounded negative rank (total adjacency rank $\Theta(n)$), unbounded VC-dimension $\Omega(\log n)$, $\max\{\omega(G), \alpha(G)\} = O(\log n)$, cut discrepancy $\Omega(n^2)$, and $4$-cycle excess $\Omega(n^4)$.

This paper **breaks the $\varepsilon^2$ barrier to $\varepsilon / \ln(1/\varepsilon)$** on finite simple $0/1$ graphs under $\lambda_{\max}(P_n A P_n) \le \Lambda$, where $P_n := I_n - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top$. In addition, Remark 4.1 gives a two-line proof that every non-increasing 1D min-index graphon $W_q(x, y) = q(\min(x, y))$ (including $W_{a(p)}$) is $100\%$ CND ($P W_q P \preceq 0$) and sits directly inside Theorem 1 (whereas rank-$1$ geometric hosts $G(n, w_i w_j)$ and $W_{\mathrm{bg}}/W_{\mathrm{bg}}^*$ have $\lambda_{\max}(P_n A P_n) = \Theta(n)$), and Remark 5.1 records the shrinking-$\varepsilon$ additive-spread corollary ($m_R = \tilde{\Omega}(n^{1-\beta/2})$ with spread $O(\frac{\ln\ln n}{\beta\ln n} m_R)$ and $f_{\mathrm{add}}(G, O(\sqrt{m\ln m})) = \tilde{\Omega}((\ln n)^2)$) alongside the matching $G_{\mathrm{DM}} / \overline{G}_{\mathrm{lin}}$ ceiling ($O(\sqrt{(K+1)n})$, $O(n^{2/3})$ at $\sqrt{m}$).

| $\varepsilon$ | Theorem 1(a) $C_{\mathrm{sp}}(\varepsilon)$ | Analytic UB $\frac{44\ln(17/\sqrt{\varepsilon})}{\varepsilon}$ | Improved AKS (2026) | AKS (2008) | Gain vs. Improved AKS | Gain vs. AKS (2008) |
|---:|---:|---:|---:|---:|---:|---:|
| $0.100$ | $1{,}701.31$ | $1{,}753.18$ | $869.51$ | $58{,}958.56$ | $0.51\times$ | $34.65\times$ |
| $0.050$ | $3{,}696.54$ | $3{,}811.35$ | $3{,}074.38$ | $275{,}759.52$ | $0.83\times$ | $74.60\times$ |
| $0.010$ | $21{,}907.91$ | $22{,}597.51$ | $69{,}314.28$ | $9{,}211{,}578.70$ | $3.16\times$ | $420.47\times$ |
| $0.001$ | $268{,}178.41$ | $276{,}632.00$ | $6{,}768{,}014.25$ | $1{,}252{,}730{,}123.74$ | $25.24\times$ | $4{,}671.26\times$ |
| $\to 0^+$ | $\sim \frac{64}{3\varepsilon}\ln\frac{1}{\varepsilon}$ | $\sim \frac{22}{\varepsilon}\ln\frac{1}{\varepsilon}$ | $\sim \frac{27}{4\varepsilon^2}$ | $\sim \frac{144}{\varepsilon^2}\ln\frac{6}{\varepsilon}$ | $\Theta\!\left(\frac{1}{\varepsilon\ln(1/\varepsilon)}\right)$ | $\Theta\!\left(\frac{1}{\varepsilon}\right)$ |

---

## Main Results

For $\varepsilon \in (0, 1]$, define

$$C_{\mathrm{sp}}(\varepsilon) := \frac{\ln\!\bigl(12\sqrt{2}/\sqrt{\varepsilon}\bigr)}{\ln\!\bigl(1 + \frac{3}{128}\varepsilon\bigr)} \le \frac{131}{3}\,\frac{\ln(17/\sqrt{\varepsilon})}{\varepsilon} < \frac{44\,\ln(17/\sqrt{\varepsilon})}{\varepsilon}, \qquad m_0(\varepsilon) := \frac{864}{\varepsilon}\ln\!\left(\frac{175}{\varepsilon}\right).$$

### Theorem 1 — One-Sided Spectral AKS on Finite $0/1$ Graphs ($\varepsilon^2 \to \varepsilon / \ln(1/\varepsilon)$)

Let $\varepsilon \in (0, 1]$ and let $G = ([n], E)$ ($n \ge 2$) be any finite simple $0/1$ graph with adjacency matrix $A$ obeying $\lambda_{\max}(P_n A P_n) \le \Lambda$.

- **Theorem 1(a) (Dense / fixed-$p$ regime, non-asymptotic):** Suppose $d(G) \ge p > 0$, set $m_{\mathrm{lb}} := p^{C_{\mathrm{sp}}(\varepsilon)} n$, and assume

  $$m_{\mathrm{lb}} \ge m_0(\varepsilon), \qquad \Lambda \le \frac{1}{340}\,\varepsilon^{3/2}(m_{\mathrm{lb}} - 1), \qquad m_{\mathrm{lb}} - 1 \ge \frac{3260}{\varepsilon^{5/2}}\ln(2n + 1).$$

  Then $G$ contains a $(1+\varepsilon)$-nearly regular induced subgraph $G[R]$ with $\delta(G[R]) \ge 1$ and

  $$|R| > \frac{1}{10}\sqrt{\varepsilon}\,p^{C_{\mathrm{sp}}(\varepsilon)} n \ge \frac{1}{10}\sqrt{\varepsilon}\,p^{\frac{44\ln(17/\sqrt{\varepsilon})}{\varepsilon}} n.$$

  In particular, whenever $\Lambda \le n^{1-\beta}$ ($\beta \in (0, 1]$), all three hypotheses hold for every

  $$n \ge n_0(p, \varepsilon, \beta) := \max\!\left\{\left(\frac{680}{\varepsilon^{3/2}\,p^{C_{\mathrm{sp}}(\varepsilon)}}\right)^{1/\beta},\;\; \frac{13040}{\varepsilon^{5/2}\,p^{C_{\mathrm{sp}}(\varepsilon)}}\ln\!\left(\frac{39120}{\varepsilon^{5/2}\,p^{C_{\mathrm{sp}}(\varepsilon)}}\right)\right\}.$$

- **Zero-Increment ($k = 0$) Refinement:** If $G$ already satisfies the discrete one-sided density cap $d(G[S]) \le \bigl(1 + \frac{3}{128}\varepsilon\bigr)d(G)$ for all $S \subseteq V$ with $|S| \ge \frac{1}{12\sqrt{2}}\sqrt{\varepsilon}\,n$, then density increment terminates immediately at $k = 0$: requiring only $n \ge m_0(\varepsilon)$, $\Lambda \le \frac{1}{340}\varepsilon^{3/2}(n - 1)p$, and $(n - 1)p \ge \frac{3260}{\varepsilon^{5/2}}\ln(2n + 1)$ yields a $(1+\varepsilon)$-nearly regular induced subgraph $G[R]$ with $\delta(G[R]) \ge 1$ and $|R| > \frac{1}{10}\sqrt{\varepsilon}\,n$ (zero $p^{C_{\mathrm{sp}}(\varepsilon)}$ loss).

- **Theorem 1(b) (General / sparse regime, arbitrary $p \in [0, 1]$, Spectral Dichotomy):** Fix $\beta \in (0, 1]$ and suppose $\lambda_{\max}(P_n A P_n) \le n^{1-\beta}$. Set

  $$a'(\varepsilon, \beta) := \frac{2\beta}{3\,C_{\mathrm{sp}}(\varepsilon)} \ge \frac{\beta\varepsilon}{66\ln(17/\sqrt{\varepsilon})}, \qquad n_1(\varepsilon, \beta) := \left[\frac{52160}{\beta\,\varepsilon^{5/2}}\ln\!\left(\frac{156480}{\beta\,\varepsilon^{5/2}}\right)\right]^{4/\beta}.$$

  For every $n \ge n_1(\varepsilon, \beta)$, $G$ satisfies the **Spectral Dichotomy**: either
  1. $\alpha(G) \ge n^{a'(\varepsilon, \beta)} \ge n^{\frac{\beta\varepsilon}{66\ln(17/\sqrt{\varepsilon})}}$, or
  2. $f^+(G, 1+\varepsilon) > \frac{1}{10}\sqrt{\varepsilon}\,n^{1 - \frac{3}{4}\beta} \ge \frac{1}{10}\sqrt{\varepsilon}\,n^{1/4} > n^{a'(\varepsilon, \beta)}$.

  Unconditionally, for all $n \ge n_1(\varepsilon, \beta)$, $f(G, 1+\varepsilon) \ge n^{\frac{2\beta}{3\,C_{\mathrm{sp}}(\varepsilon)}} \ge n^{\frac{\beta\varepsilon}{66\ln(17/\sqrt{\varepsilon})}}$ (explicitly $f(G, 1+\varepsilon) \ge n^{\frac{\varepsilon}{132\ln(17/\sqrt{\varepsilon})}}$ at $\beta = 1/2$).

### Theorem 2 — Sharpness, Essentiality of Sub-Constant Mass, and Non-Quasirandom Separation

- **Theorem 2(a) (Deterministic Paley join $G_{\mathrm{BP}}(q_1, q_2) := P(q_1) \vee P(q_2)$):** For any prime powers $q_1 < q_2$ with $q_1 \equiv q_2 \equiv 1 \pmod 4$ and $n = q_1 + q_2$, $G_{\mathrm{BP}}$ deterministically achieves:
  1. exact centered extremal eigenvalues $\lambda_{\max}(P_n A P_n) = \frac{\sqrt{q_2}-1}{2} < \frac{1}{2}\sqrt{n}$ and $\lambda_{\min}(P_n A P_n) = \min\!\bigl(-\frac{q_1 q_2}{n} - \frac{1}{2},\,-\frac{\sqrt{q_2}+1}{2}\bigr) = -\Theta(n)$ ($\Theta(\sqrt{n})$ spectral asymmetry);
  2. strict non-regularity $\Delta(G_{\mathrm{BP}}) - \delta(G_{\mathrm{BP}}) = \frac{q_2 - q_1}{2} = \Theta(n)$;
  3. edit distance $\ge \frac{(q_2-1)(\sqrt{q_2}-1)^2}{16} = \Omega(n^2)$ from every complete multipartite graph on $V$;
  4. failure of two-sided quasirandomness: cut discrepancy $e(A_1, A_2) - d(G_{\mathrm{BP}})q_1 q_2 = q_1 q_2\bigl(\frac{1}{2} - \frac{q_1 q_2}{n(n-1)}\bigr) > \frac{1}{5}q_1 q_2 = \Omega(n^2)$ and $4$-cycle excess $\#C_4(G_{\mathrm{BP}}) - \frac{1}{8}d(G_{\mathrm{BP}})^4 n(n-1)(n-2)(n-3) > \frac{1}{8}\bigl(\frac{q_1 q_2}{n}+\frac{1}{2}\bigr)^4 - \frac{1}{4}n^3 = \Omega(n^4)$.

- **Theorem 2(b) (Noisy unbalanced bipartite witness $G_{\mathrm{NM}} = K_{n_1, n_2} \triangle G(n, \eta)$):** With probability $1 - o(1)$, $\lambda_{\max}(P_n A P_n) \le 4\sqrt{n}$ while $\lambda_{\min}(P_n A P_n) = -\Theta(n)$; unweighted AKS trimming fails at every trim fraction and peeling threshold, whereas Theorem 1(a) (and its Zero-Increment Refinement when $\frac{4(1-2\eta)\delta^2}{1-4(1-2\eta)\delta^2} < \frac{3}{128}\varepsilon$) extracts a $(1+\varepsilon)$-nearly regular induced subgraph cleanly.

- **Theorem 2(c) (Finite-$0/1$ CND interval & periodic Riesz realizations):** Cell-averaged $W$-random graphs $G_n$ drawn from $W_{\mathrm{abs}, t}$ or $W_{s, t}^{\mathbb{T}}$ obey $P_n\mathbb{E}[A]P_n \preceq 0$, $\lambda_{\max}(P_n A P_n) \le 4\sqrt{n}$, $\lambda_{\min}(P_n A P_n) = -\Theta(n)$, and the discrete one-sided cap on $|S| \ge \gamma_0 n$ with probability $\ge 1 - 5e^{-n}$, while forbidding every $(1+\varepsilon)$-nearly regular induced subgraph of order $\ge \alpha_*(\varepsilon) n$ with $\alpha_*(\varepsilon) = o(1)$ (approaching $\Theta(\varepsilon^{1/4})$ for $W_{s, t}^{\mathbb{T}}$ and $\Theta(\varepsilon^{1/3})$ for $W_{\mathrm{abs}, t}$ at the matched cap scale $\gamma_0 = \frac{1}{12\sqrt{2}}\sqrt{\varepsilon}$) — even as the Zero-Increment Refinement simultaneously extracts $|R| > \frac{1}{10}\sqrt{\varepsilon}\,n$, proving that sub-constant output mass $\alpha = o(1)$ is essential.

---

## Lean 4 + Mathlib Formalization (`lean/`)

The complete proof of **Theorem 1** (Theorem 1(a) non-asymptotic & $n_0$ forms, Zero-Increment Refinement, Theorem 1(b) Spectral Dichotomy, unconditional bound, and $\beta = 1/2$ instantiation) together with the centered spectrum, non-regularity, and cut-discrepancy bounds of **Theorem 2(a)** is formally machine-checked end-to-end in **Lean 4 (`v4.33.1`)** + **Mathlib (`v4.33.1`)**.

- **Codebase size:** 10 `.lean` files totaling **5,972 lines** (`5,902` library lines + `70` lines in `SpectralAKS/VerifyAxioms.lean`).
- **Verification standard:** **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 errors**, **0 warnings**.
- **Axiom audit:** All **45 audited declarations** in [`lean/SpectralAKS/VerifyAxioms.lean`](lean/SpectralAKS/VerifyAxioms.lean) depend strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Unconditional probabilistic bridges:** Both finite-space concentration bridges — Hoeffding's inequality (Lemma 3.2) and multiplicative Chernoff bounds + zero-diagonal independence + weighted union bound (Lemma 3.3) — are proved **100% unconditionally** from first principles in [`lean/SpectralAKS/BernoulliBridges.lean`](lean/SpectralAKS/BernoulliBridges.lean) (`1,310` lines) using elementary finite product weights $\mu_U(R) := \bigl(\prod_{i\in R} w_i\bigr)\bigl(\prod_{i\in U\setminus R}(1-w_i)\bigr)$ on `U.powerset`, with no continuous measure theory and no axiomatized probability bridges.

| Module | Lines | Formalized Scope | Key Audited Declarations |
|---|---:|---|---|
| `lean/SpectralAKS.lean` | 8 | Root library import | — |
| `lean/SpectralAKS/Defs.lean` | 374 | Graph densities, Mathlib `SimpleGraph.induce` bridges, `CenteredSpectralCap`, locked constants | `degIn_eq_induce_degree`, `combDensity_inducedFinGraph`, `quadDensity_inducedFinGraph` |
| `lean/SpectralAKS/Interlacing.lean` | 372 | Lemma 2.1 hereditary $\mathbf{1}^\perp$-interlacing; Prop. 2.2 regular equality & $K_r \sqcup \overline{K}_r$ witness | `lemma1_1_hereditary_interlacing`, `prop1_2_regular_quad_bound`, `prop1_2_disconnected_counterexample` |
| `lean/SpectralAKS/ShiftedBW2.lean` | 575 | Lemma 2.3 negative-diagonal shifted B-W2 with exact $-\kappa/(1-\eta)$ shift cancellation | `quadForm_shiftedMat_nonpos_on_orth`, `lemma2_1_master_family`, `lemma2_1_unconditional_closed_form` |
| `lean/SpectralAKS/Peeling.lean` | 1,141 | Prop. 2.4 perturbed shifted B1c-SI (compactness, KKT, Case B elimination, decay, shift removal) | `exists_maximizer_F_sh`, `kkt_optimality`, `theorem2_2_peeling_halting`, `theorem2_2_shift_removal` |
| `lean/SpectralAKS/BernoulliBridges.lean` | 1,310 | Unconditional finite-space Hoeffding & multiplicative Chernoff bridges; Lemmas 3.2–3.3 | `hoeffding_bernoulli_mgf`, `lemma3_2_bernoulli_cap`, `bernWeightOn_chernoff_lower`, `lemma3_3_bernoulli_rounding` |
| `lean/SpectralAKS/DensityIncrement.lean` | 1,142 | Lemma 3.1 combinatorial-density increment, Turán's theorem, Claim 3.4, $n_0$ & $n_1$ thresholds | `lemma3_1_density_increment`, `turan_indep_set`, `C_sp_bounds`, `n0_implies_thm1a_hypotheses`, `n1_implies_thm1b_bounds` |
| `lean/SpectralAKS/Theorem1.lean` | 469 | End-to-end unconditional assembly of Theorem 1(a), $n_0$ regime, Zero-Increment, and Theorem 1(b) | `theorem1a_dense_nonasymptotic`, `theorem1a_dense_n0`, `theorem1a_zero_increment`, `theorem1b_spectral_dichotomy`, `theorem1b_unconditional_bound`, `theorem1b_beta_half` |
| `lean/SpectralAKS/PaleyJoin.lean` | 511 | Theorem 2(a) deterministic Paley join spectrum, non-regularity, and cut discrepancy | `paley_srg_spectrum_bounds`, `theorem2a_paley_join_spectrum` |
| `lean/SpectralAKS/VerifyAxioms.lean` | 70 | Automated `#print axioms` audit across all 45 verified declarations | All 45 declarations verified on `[propext, Classical.choice, Quot.sound]` |

*(Scope note, matching Section 5.1 of `paper.pdf`: the connected counterexample of Proposition 2.2(3), Frobenius edit distance and $C_4$ excess of Theorem 2(a), the $\varepsilon$-net lemma, and the random constructions of Theorem 2(b)–(c) are proved analytically in the paper and independently certified computationally by `scripts/certify_f3_spectral_aks.py`.)*

---

## Reproduction Instructions

All commands below use relative paths from the repository root.

### 1. Lean 4 Build & Axiom Verification

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs Lean `v4.33.1` from `lean/lean-toolchain`):

```bash
cd lean && lake exe cache get && lake build && lake env lean SpectralAKS/VerifyAxioms.lean
```

Every `#print axioms` line reports only standard axioms (`[propext, Classical.choice, Quot.sound]`).

### 2. Independent Computational Certification (Python)

Requires Python 3 with `numpy` and `scipy`:

```bash
python scripts/certify_f3_spectral_aks.py
```

Executes Suites 1–4 (1,120 hereditary $\mathbf{1}^\perp$-interlacing checks, 49 shifted peeling rounds, end-to-end finite-$0/1$ extraction vs. Modified AKS and sub-constant vs. constant-mass CND barriers, Theorem 2 spectral asymmetry & $C_4$ excess, and Theorem 1 analytic constant grids), writes `data/f3_cert_results.json`, and exits `0` with `0` violations.

### 3. Recompiling the PDF from LaTeX

Requires a standard TeX distribution (`pdflatex` + `bibtex`):

```bash
cd paper && pdflatex spectral_aks && bibtex spectral_aks && pdflatex spectral_aks && pdflatex spectral_aks
```

---

## Repository Layout

```text
.
├── paper.pdf                          # Compiled preprint (19 pages)
├── paper/
│   ├── spectral_aks.tex               # LaTeX manuscript source
│   └── refs.bib                       # BibTeX bibliography
├── lean/
│   ├── lakefile.toml                  # Lake project configuration (Mathlib v4.33.1)
│   ├── lake-manifest.json             # Pinned dependency manifest
│   ├── lean-toolchain                 # leanprover/lean4:v4.33.1
│   ├── SpectralAKS.lean               # Root library module
│   └── SpectralAKS/
│       ├── Defs.lean
│       ├── Interlacing.lean
│       ├── ShiftedBW2.lean
│       ├── Peeling.lean
│       ├── BernoulliBridges.lean
│       ├── DensityIncrement.lean
│       ├── Theorem1.lean
│       ├── PaleyJoin.lean
│       └── VerifyAxioms.lean
├── scripts/
│   └── certify_f3_spectral_aks.py     # Standalone 4-suite numerical certification script
├── README.md
├── LICENSE
└── .gitignore
```

---

## License

Released under the [MIT License](LICENSE). Copyright (c) 2026 François Charroin.
