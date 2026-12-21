# Breaking the $\gamma^{1/2}$ Graph-Blowup Barrier: $c_H(\gamma) = \gamma^{1/3 + o(1)}$ for Triangles and 3-Vertex Graphs

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization breaking the $\gamma^{1/2 + o(1)}$ barrier of **Jacob Fox, Yuval Wigderson, and Yunkun Zhou** ([`arXiv:2605.23301`](https://arxiv.org/abs/2605.23301), May 2026) on Nikiforov's graph-blowup constant $c_H(\gamma)$ down to **$\gamma^{1/3 + o(1)}$** for triangles $K_3$ and every $3$-vertex simple graph $H$, and down to **$a^{1/4 + o(1)}$** on the asymmetric $(1/2, \sqrt{a}, \sqrt{a})$ tripartite bottleneck profile.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **Trust Surface:** `Challenge.lean` imports only `Mathlib.Combinatorics.SimpleGraph.Clique`, `Log.Basic`, `Pow.Real`, `Sqrt`, and `Filter.AtTopBot.Basic`
- **License:** Apache-2.0

---

## Mathematical Background & Key Ideas

For an $h$-vertex simple graph $H$ and density $\gamma > 0$, **Vladimir Nikiforov** (*Combin. Probab. Comput.* 17 (2008), 685–709) proved that every sufficiently large $N$-vertex graph $G$ with at least $\gamma N^h$ copies of $H$ contains a vertex-disjoint $t$-blowup $H[t]$ of part size $t = \lfloor c_H(\gamma)\log N \rfloor$, with $c_H(\gamma) = \Omega(\gamma^{h^2})$ ($\gamma^9$ for $K_3$).

In May 2026, **Jacob Fox, Yuval Wigderson, and Yunkun Zhou** ([`arXiv:2605.23301`](https://arxiv.org/abs/2605.23301)) improved Nikiforov's polynomial exponent to $c_H(\gamma) = \gamma^{1 - 1/(h-1) + o(1)}$ ($\gamma^{2/3 + o(1)}$ for $K_3$) via potential-function density maintenance (`Section 4`), and then to **$c_H(\gamma) = \gamma^{1/2 + o(1)}$** via a subsample switching argument (`Section 5`) designed specifically around the asymmetric $(1/2, \sqrt{a}, \sqrt{a})$ tripartite profile.

### Why $\gamma^{1/2}$ Falls Without Switching

In `Lemma 6.1` of `arXiv:2605.23301`, permuting a regularized tripartite cut so that the base $(A_0, B_0)$ has minimum edge density $p \le (2\kappa)^{1/3}$ already yields a cleaned edge set $E \subseteq A_0 \times B_0$ of density $p_0 \ge a/4$ and minimum extension codegree $\tau = \kappa/(2p) \ge a^{2/3}/4$. The $\gamma^{2/3}$ and $\gamma^{1/2}$ barriers in `arXiv:2605.23301` arose from decomposing $(A \times B) \setminus (S \times T)$ into $4$ sub-rectangles with symmetric relative error.

Two elementary observations eliminate that loss completely:
1. **Asymmetric 2-Rectangle Complement Split (`RectLemma.lean`):** Ordering the two neighborhood fractions $0 < x \le y \le 1$ ($xy \ge b = \tau/2$) at each step and decomposing $(A \times B) \setminus (S \times T) = ((A \setminus S) \times B) \sqcup (S \times (B \setminus T))$ bounds the two excess terms on an $R$-balanced rectangle by $d \cdot \frac{x}{R}$ and $d \cdot \frac{x(y + 2\log(1/x))}{R}$. Dividing by $xy$ **cancels the smaller fraction $x$ identically**, yielding
   $$d(S, T) \;\ge\; d(A, B)\!\left(1 - \frac{4 L}{R \sqrt{b}}\right), \qquad b = \frac{\tau}{2} \ge \frac{a^{2/3}}{8},$$
   with multiplicative loss governed purely by $\sqrt{b} = \Omega(a^{1/3})$, independent of the base density!
2. **Current $R$-Balance Cancellation of $d(A, B)$ (`CoreIteration.lean`):** Because every surviving edge $e \in E \cap (A \times B)$ retains $\ge \tau |C|$ common neighbors in $C$, $\mathbb{E}_{c \in C}[e_E(N_A(c), N_B(c))/(|A||B|)] \ge d(A, B)\tau$. Simultaneously, current $R$-balance bounds the summand by $d(A, B)(x_c y_c)^{1 - 1/R}$. Canceling $d(A, B) > 0$ identically guarantees an unused vertex $c \in C \setminus C_{\mathrm{used}}$ with $x_c y_c \ge \tau/2$ at every step, without any density-maintenance constraint against the initial density $p_0$.

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

With the explicit closed-form constant
$$\mathrm{cK3Bound}(a) \;=\; \frac{a^{1/3}}{72\sqrt{2}\log(16/a)}, \qquad \mathrm{coreBlowupCoeff}(p_0, \tau) \;=\; \frac{\sqrt{\tau/2}}{36\log(4/\min(p_0, \tau))}:$$

1. **`NikiforovBlowupOneThird.cK3Bound_pos_and_beats_fwz_half`**:
   $\mathrm{cK3Bound}(a) > 0$ for all $a \in (0, 1]$, and for every $C > 0$ there exists $a_0 \in (0, 1)$ such that $C a^{1/2} < \mathrm{cK3Bound}(a)$ for all $a \in (0, a_0)$.
2. **`NikiforovBlowupOneThird.asymmetric_complement_density_bound`**:
   Division-free $R$-balanced asymmetric 2-rectangle density lower bound $d(S, T) \ge d(A, B)(1 - \frac{4L}{R\sqrt{b}})$ whenever $\frac{|S|}{|A|}\frac{|T|}{|B|} \ge b$.
3. **`NikiforovBlowupOneThird.codegree_core_blowup_of_tau`**:
   Universal finite-$n$ $K_{t, t, t}$ extraction theorem achieving $t = \lfloor \mathrm{coreBlowupCoeff}(p_0, \tau)\log n \rfloor$.
4. **`NikiforovBlowupOneThird.fwz_hard_profile_quarter_exponent`**:
   On the asymmetric Fox–Wigderson–Zhou bottleneck profile ($p_0 = a/4$, $\tau = \sqrt{a}/4$), $\mathrm{coreBlowupCoeff}(a/4, \sqrt{a}/4) = \frac{a^{1/4}}{72\sqrt{2}\log(16/a)}$ and yields $K_{t, t, t}$ at exponent $1/4$.
5. **`NikiforovBlowupOneThird.nikiforov_triangle_blowup_one_third_labeled`**:
   For every $a \in (0, 1)$ and $\varepsilon > 0$, explicit non-vacuity on $\top$ together with $K_{t, t, t}$ of part size $t \ge (\mathrm{cK3Bound}(a) - \varepsilon)\log N$ for all large $N$-vertex graphs with $\ge a N^3$ labeled triangles.
6. **`NikiforovBlowupOneThird.nikiforov_triangle_blowup_one_third_cliqueFinset`**:
   For every $\gamma \in (0, 1/6)$ and $\varepsilon > 0$, explicit non-vacuity on $\top$ together with $K_{t, t, t}$ of part size $t \ge (\mathrm{cK3Bound}(6\gamma) - \varepsilon)\log N$ for all large $N$-vertex graphs with `(G.cliqueFinset 3).card` $\ge \gamma N^3$.
7. **`NikiforovBlowupOneThird.nikiforov_three_vertex_blowup_one_third`**:
   For **every** 3-vertex simple graph `H : SimpleGraph (Fin 3)`, every $\gamma \in (0, 1)$, and $\varepsilon > 0$, explicit non-vacuity on $\top$ together with a vertex-disjoint $t$-blowup $H[t]$ (`HasGraphBlowup H G t`) of part size $t \ge (\mathrm{cK3Bound}(\gamma) - \varepsilon)\log N$.

---

## Proof Architecture & Repository Map

- `Challenge.lean` — small, self-contained human-auditable statement surface.
- `Solution.lean` — connects all seven advertised theorem declarations in `comparator.json` to their machine-checked proofs.
- `NikiforovBlowupOneThird/Defs.lean` — shared definitions (`labeledTriangles`, `labeledCopies`, `HasEquipartiteTriangleBlowup`, `HasGraphBlowup`, `rectEdges`, division-free `IsRBalanced`, `coreBlowupCoeff`, `cK3Bound`).
- `NikiforovBlowupOneThird/RectLemma.lean` — division-free $(1 - 1/R)$-power elementary bounds (`one_add_mul_le_pow`, `Real.add_one_le_exp`) and the asymmetric 2-rectangle complement density lemma.
- `NikiforovBlowupOneThird/KST.lean` — self-contained finite-size Kővári–Sós–Turán biclique extraction (`exists_biclique_of_density`) via power-sum convexity.
- `NikiforovBlowupOneThird/CoreIteration.lean` — finite-maximizer $R$-balanced potential engine $\Phi(A, B) = \frac{|A||B|}{|A_0||B_0|} d_E(A, B)^R$, current-$R$-balance unused extension vertex selection, and `codegree_core_blowup_of_tau`.
- `NikiforovBlowupOneThird/Regularization.lean` — self-contained $3^N$ coloring cut, simultaneous Venn $L^2$ cut-norm energy-increment regularization (`towerSize`), 2-step cut-norm triangle counting telescope, and pre-cleaning minimum-density base permutation (`exists_cleaned_min_density_base`).
- `NikiforovBlowupOneThird/MainTheorem.lean` — closed-form specializations, domination over $C a^{1/2}$, finite-size threshold assembly, exact $6 : 1$ `cliqueFinset 3` bijection, and 3-colored non-edge completion / color-rigidity reduction for arbitrary 3-vertex graphs $H$.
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

The Linux CI workflow (`.github/workflows/ci.yml`) runs `check-lean-sources.py`, `validate-formalization.rb`, `lake build`, `doc-gen4`, and sandboxed `lake comparator` (including the bundled `nanoda_bin` and `con-ron` independent proof kernels). Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
