# Breaking the $\gamma^{1/2}$ Graph-Blowup Lower-Bound Barrier: Explicit $\gamma^{1/3 + o(1)}$ Lower Bounds for Triangles and 3-Vertex Graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25640340.svg)](https://doi.org/10.5281/zenodo.25640340)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization improving upon the $c_H(\gamma) \ge \gamma^{1/2 + o(1)}$ lower bound of **Jacob Fox, Yuval Wigderson, and Yunkun Zhou** (*Finding blowups one vertex at a time*, [`arXiv:2605.23301`](https://arxiv.org/abs/2605.23301), May 2026, Theorems 1.2 and 6.2) on Nikiforov's graph-blowup constant by establishing **explicit $\gamma^{1/3 + o(1)}$ lower-bound coefficients** for triangles $K_3$ and every $3$-vertex simple graph $H$, together with an explicit **$a^{1/4 + o(1)}$ lower-bound coefficient** for codegree-cleaned tripartite edge bases of density $\ge a/4$ and common-neighbor density $\ge \sqrt{a}/4$ per edge.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **Trust Surface:** `Challenge.lean` imports only `Mathlib.Combinatorics.SimpleGraph.Clique`, `Log.Basic`, `Pow.Real`, `Sqrt`, and `Filter.AtTopBot.Basic`
- **License:** Apache-2.0

---

## Mathematical Background, Literature Comparison & Key Ideas

For an $h$-vertex simple graph $H$ and density $\gamma > 0$, **Vladimir Nikiforov** (*Combin. Probab. Comput.* 17 (2008), 685–709) proved that every sufficiently large $N$-vertex graph $G$ with at least $\gamma N^h$ copies of $H$ contains a vertex-disjoint $t$-blowup $H[t]$ of part size $t \ge c_H(\gamma)\log N$, establishing polynomial lower bounds $c_{K_h}(\gamma) = \Omega_h(\gamma^h)$ for cliques ($\gamma^3$ for $K_3$) and $c_H(\gamma) = \Omega_H(\gamma^{h^2})$ for general $h$-vertex graphs ($\gamma^9$ for $h = 3$). For nonempty $H$, random graphs $G(N, \gamma^{1/e(H)})$ give the upper bound $c_H(\gamma) = O_H(1/\log(1/\gamma))$; for the edgeless $3$-vertex graph $H = \bot$, every $N$-vertex graph already contains a blowup of part size $\lfloor N/3 \rfloor$, so no finite optimal logarithmic ceiling $c_H(\gamma)$ exists and all logarithmic lower bounds below are strictly lower guarantees on the blowup size rather than asymptotic equalities.

Subsequent work progressively improved the lower bound on $c_H(\gamma)$:
- **Rödl and Schacht** proved $c_H(\gamma) \ge \gamma^{1 + o(1)}$ for every graph $H$.
- **Fox, Luo, and Wigderson** improved this to $c_H(\gamma) \ge \gamma^{1 - 1/e(H) + o(1)}$, which specializes for triangles $H = K_3$ ($e(K_3) = 3$) to $c_{K_3}(\gamma) \ge \gamma^{2/3 + o(1)}$, while **Girão, Hunter, and Wigderson** established $c_H(\gamma) = \Theta_H(1/\log(1/\gamma))$ for nonempty triangle-free $H$.
- **Fox, Wigderson, and Zhou** ([`arXiv:2605.23301`](https://arxiv.org/abs/2605.23301), May 2026) introduced an iterative $R$-energy potential method that finds one blowup vertex at a time: their unswitched basic iteration (`Sections 2 and 4`, combined with `Lemma 6.1` giving $\tau \ge \gamma^{2/h}$ for $K_h$, i.e. $\tau \ge \gamma^{2/3}$ at $h = 3$) recovers $c_{K_3}(\gamma) \ge \gamma^{2/3 + o(1)}$ for triangles, and adding their `Section 5` subsample switching argument yields **$c_H(\gamma) \ge \gamma^{1/2 + o(1)}$** for every graph $H$ (`Theorem 1.2`; `Theorem 6.2` for $K_3$). They noted random tripartite graphs with pair densities $(1/2, \sqrt{\gamma}, \sqrt{\gamma})$ as a hard limit of their technique.

Relative to the cited $\gamma^{1/2 + o(1)}$ lower bound of Fox, Wigderson, and Zhou (`arXiv:2605.23301`), the theorems formalized here exhibit explicit closed-form lower-bound coefficients of order $\gamma^{1/3 + o(1)}$ for $K_3$ and all $3$-vertex graphs $H$ (broader literature novelty beyond the cited works has not been independently surveyed).

### Why the $\gamma^{1/2}$ Lower-Bound Barrier Falls Without Switching

In `Regularization.lean` (a self-contained cut-norm analog of `Lemma 6.1` of `arXiv:2605.23301`), permuting a regularized tripartite cut of triangle density $\kappa \ge a/2$ so that the base $(A_0, B_0)$ has minimum edge density $p \le (2\kappa)^{1/3}$ before pruning low-codegree edges yields an actual edge set $E \subseteq A_0 \times B_0$ of density $p_0 \ge a/4$ in which every edge $(u, v) \in E$ has at least $\tau |C|$ common $G$-neighbors in $C$ with $\tau = \kappa/(2p) \ge a^{2/3}/4$. (Note that raw pair densities $(1/2, \sqrt{a}, \sqrt{a})$ alone without regularity or triangle-density assumptions can occur in a triangle-free graph; what the core iteration uses is a cleaned base of actual edges $E \subseteq A_0 \times B_0$ of density $\ge p_0$ with $\ge \tau |C|$ common neighbors per edge, where $p_0 = a/4, \tau = \sqrt{a}/4$ arises after cleaning a random or cut-regular $(1/2, \sqrt{a}, \sqrt{a})$ tripartite graph of triangle density $\ge a/2$.)

Two elementary mechanisms in `RectLemma.lean` and `CoreIteration.lean` eliminate the symmetric complement loss:

1. **Asymmetric 2-Rectangle Complement Split (`RectLemma.lean`):**
   On a nonempty $R$-balanced bipartite rectangle $(A, B)$ with $R \ge 2$, $0 < b \le 1$, $L \ge \max(1, \log(1/b))$, and $R \ge 2L$, ordering the two neighborhood fractions $0 < x \le y \le 1$ ($xy \ge b = \tau/2$, with $2\log(1/x) \le 2L \le R$) and decomposing $(A \times B) \setminus (S \times T) = ((A \setminus S) \times B) \sqcup (S \times (B \setminus T))$ bounds the two normalized excess edge counts by $d(A, B)\!\left(1 - x + \frac{x}{R}\right)$ and $d(A, B)\,x\!\left(1 - y + \frac{y + 2\log(1/x)}{R}\right)$. Subtracting from $d(A, B)$ and dividing by $xy$ **cancels the smaller fraction $x$ identically**, yielding
   $$d(S, T) \;\ge\; d(A, B)\!\left(1 - \frac{4 L}{R \sqrt{b}}\right), \qquad b = \frac{\tau}{2} \ge \frac{a^{2/3}}{8},$$
   whose multiplicative step loss depends on $\sqrt{b} = \Omega(a^{1/3})$ rather than $p_0$.

2. **Unused Extension Vertex Selection via Used-Vertex Budget & Large-$R$ Split (`CoreIteration.lean`, `exists_unused_extension_vertex`):**
   At step $j \le t$ with currently $R$-balanced $(A, B)$, positive surviving edge count $e_E(A, B) > 0$, and $b = \tau/2$, double-counting triangles over $E|_{A \times B}$ gives
   $$\sum_{c \in C} e_E(N_A(c), N_B(c)) \;\ge\; 2b\,|C|\,e_E(A, B).$$
   Because already-chosen vertices $C_{\mathrm{used}} \subseteq C$ can contribute to this sum, the Lean proof splits $C = C_{\mathrm{used}} \sqcup (C \setminus C_{\mathrm{used}})$:
   - **Used-vertex budget:** every $c \in C_{\mathrm{used}}$ trivially satisfies $e_E(N_A(c), N_B(c)) \le e_E(A, B)$. The finite-size budget hypothesis $t \le (\tau/8)n$ ensures $|C_{\mathrm{used}}| = j \le (b/4)|C|$, bounding the used contribution by
     $$\sum_{c \in C_{\mathrm{used}}} e_E(N_A(c), N_B(c)) \;\le\; \frac{b}{4}\,|C|\,e_E(A, B).$$
   - **Large-$R$ bound on unused vertices:** if every unused vertex $c \in C \setminus C_{\mathrm{used}}$ had neighborhood-area fraction $w_c = x_c y_c < b$, then current $R$-balance $e_E(N_A(c), N_B(c))^R \le e_E(A, B)^R w_c^{R-1}$ combined with `small_area_pow_pred_le` ($w_c^{R-1} \le (\frac{3}{2}b)^R$ whenever $R \ge 3L \ge 3\log(1/b)$) would yield $e_E(N_A(c), N_B(c)) \le \frac{3}{2}b\,e_E(A, B)$ for all $c \in C \setminus C_{\mathrm{used}}$, bounding the remaining contribution by
     $$\sum_{c \in C \setminus C_{\mathrm{used}}} e_E(N_A(c), N_B(c)) \;\le\; \frac{3}{2}b\,|C|\,e_E(A, B).$$
   Adding the two bounds gives at most $(\frac{b}{4} + \frac{3}{2}b)|C|\,e_E(A, B) = \frac{7}{4}b\,|C|\,e_E(A, B)$, contradicting the $2b\,|C|\,e_E(A, B)$ codegree lower bound (after normalizing by the positive current factor $|C|\,e_E(A, B)$) and forcing an unused vertex $c \in C \setminus C_{\mathrm{used}}$ with $x_c y_c \ge b = \tau/2$.

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

With the explicit closed-form lower-bound coefficients
$$\mathrm{cK3Bound}(a) \;=\; \frac{a^{1/3}}{72\sqrt{2}\log(16/a)}, \qquad \mathrm{coreBlowupCoeff}(p_0, \tau) \;=\; \frac{\sqrt{\tau/2}}{36\log(4/\min(p_0, \tau))}:$$

1. **`NikiforovBlowupOneThird.cK3Bound_pos_and_beats_fwz_half`**:
   $\mathrm{cK3Bound}(a) > 0$ for all $a \in (0, 1]$, and for every $C > 0$ there exists $a_0 \in (0, 1)$ such that $C a^{1/2} < \mathrm{cK3Bound}(a)$ for all $a \in (0, a_0)$ (confirming that the exhibited lower-bound coefficient has exponent $1/3 + o(1)$ as $a \to 0^+$).
2. **`NikiforovBlowupOneThird.asymmetric_complement_density_bound`**:
   For any division-free $R$-balanced bipartite edge set $E$ on nonempty $(A, B)$ (`|A| > 0`, `|B| > 0`) and subsets $S \subseteq A$, $T \subseteq B$, under the explicit parameter conditions $R \ge 2$, $0 < b \le 1$, $L \ge \max(1, \log(1/b))$ (`1 ≤ L` and `log(1/b) ≤ L`), $R \ge 2L$, and $\frac{|S|}{|A|}\frac{|T|}{|B|} \ge b$, one has $d(S, T) \ge d(A, B)\!\left(1 - \frac{4L}{R\sqrt{b}}\right)$.
3. **`NikiforovBlowupOneThird.codegree_core_blowup_of_tau`**:
   Conditional finite-$n$ $K_{t, t, t}$ extraction theorem: given $0 < p_0 \le 1$, $0 < \tau \le 1/2$, pairwise disjoint $A_0, B_0, C$ with $|A_0|, |B_0|, |C| \ge n \ge 2$, and a set $E \subseteq A_0 \times B_0$ of actual $G$-edges of density $|E| \ge p_0 |A_0||B_0|$ such that every $(u, v) \in E$ has at least $\tau |C|$ common $G$-neighbors in $C$, $G$ contains $K_{t, t, t}$ of part size $t = \lfloor \mathrm{coreBlowupCoeff}(p_0, \tau)\log n \rfloor$ whenever $n$ and $t$ satisfy the three explicit finite-size inequalities:
   - $\dfrac{36(\log(4/\min(p_0, \tau)))^2}{\sqrt{\tau/2}} \le \log n$,
   - $t \le \dfrac{\tau}{8}\,n$, and
   - $t \le \sqrt{n}\!\left(\exp\!\left(-\tfrac{1}{12}\log n\right) - \dfrac{t^2}{\sqrt{n}}\right)$.
4. **`NikiforovBlowupOneThird.fwz_hard_profile_quarter_exponent`**:
   For every $a \in (0, 1]$, $\mathrm{coreBlowupCoeff}(a/4, \sqrt{a}/4) = c_{\mathrm{quarter}} := \frac{a^{1/4}}{72\sqrt{2}\log(16/a)}$, and for all sufficiently large $n$, any graph $G$ with pairwise disjoint $A_0, B_0, C$ of size $\ge n$ and a cleaned base $E \subseteq A_0 \times B_0$ of actual $G$-edges of density $|E| \ge (a/4)|A_0||B_0|$ in which every edge has at least $(\sqrt{a}/4)|C|$ common $G$-neighbors in $C$ contains $K_{t, t, t}$ of part size $t = \lfloor c_{\mathrm{quarter}}\log n \rfloor$. (No complete-graph witness clause is part of this conditional cleaned-base declaration.)
5. **`NikiforovBlowupOneThird.nikiforov_triangle_blowup_one_third_labeled`**:
   For every $a \in (0, 1)$ and $\varepsilon > 0$, proves an explicit complete-graph non-vacuity witness on $\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,N)$ together with a lower-bound guarantee $K_{t, t, t}$ of part size $t \ge (\mathrm{cK3Bound}(a) - \varepsilon)\log N$ for all sufficiently large $N$ and all $N$-vertex graphs with $\ge a N^3$ labeled triangles.
6. **`NikiforovBlowupOneThird.nikiforov_triangle_blowup_one_third_cliqueFinset`**:
   For every $\gamma \in (0, 1/6)$ and $\varepsilon > 0$, proves an explicit complete-graph non-vacuity witness on $\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,N)$ together with a lower-bound guarantee $K_{t, t, t}$ of part size $t \ge (\mathrm{cK3Bound}(6\gamma) - \varepsilon)\log N$ for all sufficiently large $N$ and all $N$-vertex graphs with `(G.cliqueFinset 3).card` $\ge \gamma N^3$.
7. **`NikiforovBlowupOneThird.nikiforov_three_vertex_blowup_one_third`**:
   For **every** 3-vertex simple graph `H : SimpleGraph (Fin 3)`, every $\gamma \in (0, 1)$, and $\varepsilon > 0$, proves an explicit complete-graph non-vacuity witness on $\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,N)$ together with a vertex-disjoint $t$-blowup $H[t]$ (`HasGraphBlowup H G t`) of part size $t \ge (\mathrm{cK3Bound}(\gamma) - \varepsilon)\log N$ for all sufficiently large $N$.

---

## Proof Architecture & Repository Map

- `Challenge.lean` — small, self-contained human-auditable statement surface.
- `Solution.lean` — connects all seven advertised theorem declarations in `comparator.json` to their machine-checked proofs.
- `NikiforovBlowupOneThird/Defs.lean` — shared definitions (`labeledTriangles`, `labeledCopies`, `HasEquipartiteTriangleBlowup`, `HasGraphBlowup`, `rectEdges`, division-free `IsRBalanced`, `coreBlowupCoeff`, `cK3Bound`).
- `NikiforovBlowupOneThird/RectLemma.lean` — division-free $(1 - 1/R)$-power elementary bounds (`one_add_mul_le_pow`, `Real.add_one_le_exp`, `small_area_pow_pred_le`) and the asymmetric 2-rectangle complement density lemma.
- `NikiforovBlowupOneThird/KST.lean` — self-contained finite-size Kővári–Sós–Turán biclique extraction (`exists_biclique_of_density`) via power-sum convexity.
- `NikiforovBlowupOneThird/CoreIteration.lean` — finite-maximizer $R$-balanced potential engine $\Phi(A, B) = \frac{|A||B|}{|A_0||B_0|} d_E(A, B)^R$, used/unused sum-split vertex selection (`exists_unused_extension_vertex`), and `codegree_core_blowup_of_tau`.
- `NikiforovBlowupOneThird/Regularization.lean` — self-contained $3^N$ coloring cut, simultaneous Venn $L^2$ cut-norm energy-increment regularization (`towerSize`), 2-step cut-norm triangle counting telescope, and pre-cleaning minimum-density base permutation (`exists_cleaned_min_density_base`).
- `NikiforovBlowupOneThird/MainTheorem.lean` — closed-form specializations, domination over $C a^{1/2}$, finite-size threshold assembly (`exists_core_threshold`), exact $6 : 1$ `cliqueFinset 3` bijection, and 3-colored non-edge completion / color-rigidity reduction for arbitrary 3-vertex graphs $H$.
- `comparator.json` — `lake comparator` verification contract for all seven theorems under `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.
- `docbuild/` — nested `doc-gen4` API documentation project.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The Linux CI workflow (`.github/workflows/ci.yml`) runs `check-lean-sources.py`, `validate-formalization.rb`, `lake build`, `doc-gen4`, and sandboxed `lake comparator` (`Lean` `v4.37.1`, `con-ron`, and `NanoDa`). Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
