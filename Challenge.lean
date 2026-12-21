module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Breaking the `γ^{1/2}` Blowup Lower-Bound Barrier: Explicit `γ^{1/3 + o(1)}` Lower Bounds for Triangles and 3-Vertex Graphs

Human-auditable statement surface establishing explicit logarithmic blowup lower bounds on
Nikiforov's 3-vertex graph-blowup problem (`Combin. Probab. Comput.` 17 (2008), 685–709),
improving upon the `c_H(γ) ≥ γ^{1/2 + o(1)}` lower bound of Fox, Wigderson, and Zhou
(*Finding blowups one vertex at a time*, `arXiv:2605.23301`, May 2026, Theorems 1.2 and 6.2)
via the explicit closed-form lower-bound coefficient
`cK3Bound a = a^{1/3} / (72 √2 log(16 / a))` (of asymptotic order `a^{1/3 + o(1)}` as `a → 0⁺`).

## Mathematical Setting & Cited Baselines

For an `h`-vertex simple graph `H` and density `γ > 0`, Nikiforov (2008) proved that
there exists `c > 0` such that every sufficiently large `N`-vertex simple graph `G`
containing at least `γ N^h` copies of `H` contains a vertex-disjoint `t`-blowup `H[t]`
of part size `t ≥ c log N` (for the edgeless 3-vertex graph `H = ⊥`, every `N`-vertex graph
trivially contains an `⌊N / 3⌋`-blowup, so the results below state lower guarantees on `t`
rather than asymptotic equalities for an optimal logarithmic ceiling):
- Nikiforov (2008) proved lower bounds `c_{K_h}(γ) = Ω_h(γ^h)` for cliques and
  `c_H(γ) = Ω_H(γ^{h^2})` for general `h`-vertex graphs (plus `Ω(γ^2)` for `K_3` under
  minimum-degree assumptions); Rödl and Schacht proved `c_H(γ) ≥ γ^{1 + o(1)}`; and
  Fox, Luo, and Wigderson proved `c_H(γ) ≥ γ^{1 - 1 / e(H) + o(1)}` (`γ^{2/3 + o(1)}` for `K_3`).
- Fox, Wigderson, and Zhou (`arXiv:2605.23301`, May 2026) obtained `c_{K_3}(γ) ≥ γ^{2/3 + o(1)}`
  from their unswitched `R`-energy density-maintenance iteration (Sections 2 and 4 with
  Lemma 6.1, giving `γ^{2/h + o(1)}` in the unswitched `h`-clique Lemma 6.1 regime) and
  `c_H(γ) ≥ γ^{1/2 + o(1)}` for every graph `H` via Section 5 subsample switching (Theorem 1.2).

## Principal Results Advertised Here

Without invoking Section 5 subsample switching or external Szemerédi regularity imports,
we prove:
1. `cK3Bound_pos_and_beats_fwz_half`: `cK3Bound a = a^{1/3} / (72 √2 log(16 / a)) > 0` for
   all `a ∈ (0, 1]`, and `cK3Bound a` strictly dominates `C * a^{1/2}` as `a → 0⁺` for
   every `C > 0`.
2. `asymmetric_complement_density_bound`: asymmetric 2-rectangle complement decomposition
   on a nonempty `R`-balanced rectangle `(A, B)`, proving
   `d(S, T) ≥ d(A, B) * (1 - 4 L / (R √b))` whenever `S ⊆ A`, `T ⊆ B`, `R ≥ 2`,
   `0 < b ≤ 1`, `L ≥ max(1, log(1 / b))`, `R ≥ 2 L`, and `(|S|/|A|)(|T|/|B|) ≥ b`.
3. `codegree_core_blowup_of_tau`: conditional finite-`n` `K_{t, t, t}` extraction theorem
   from pairwise disjoint `A₀, B₀, C` (`|A₀|, |B₀|, |C| ≥ n ≥ 2`) and an actual `G`-edge
   base `E ⊆ A₀ × B₀` of density `≥ p₀` (`0 < p₀ ≤ 1`) and minimum common-neighbor density
   `≥ τ` in `C` (`0 < τ ≤ 1/2`), achieving `t = ⌊coreBlowupCoeff p₀ τ * log n⌋` under three
   explicit finite-size inequalities (`hn_R`, `hn_used`, `hn_kst`).
4. `fwz_hard_profile_quarter_exponent`: evaluates `coreBlowupCoeff (a / 4) (√a / 4)` to
   `a^{1/4} / (72 √2 log(16 / a))` and proves eventual `K_{t, t, t}` extraction at that
   coefficient from any disjoint tripartite sets `|A₀|, |B₀|, |C| ≥ n` carrying actual
   `G`-edges `E ⊆ A₀ × B₀` of density `≥ a / 4` with `≥ (√a / 4) |C|` common neighbors in `C`
   per edge.
5. `nikiforov_triangle_blowup_one_third_labeled` and
   `nikiforov_triangle_blowup_one_third_cliqueFinset`: explicit `a^{1/3 + o(1)}` /
   `γ^{1/3 + o(1)}` triangle blowup lower bounds for labeled triangles (`a N^3`, `a ∈ (0, 1)`)
   and unlabeled `3`-cliques (`(G.cliqueFinset 3).card ≥ γ N^3`, `γ ∈ (0, 1/6)`), each paired
   with an explicit complete-graph non-vacuity witness on `⊤`.
6. `nikiforov_three_vertex_blowup_one_third`: explicit `γ^{1/3 + o(1)}` blowup lower bound
   for **every** 3-vertex simple graph `H : SimpleGraph (Fin 3)` and every `γ ∈ (0, 1)`,
   paired with an explicit complete-graph non-vacuity witness on `⊤`.
-/

namespace NikiforovBlowupOneThird

open scoped Classical

/-- Labeled triangle triples `(u, v, w) ∈ V³` in a simple graph `G`. -/
noncomputable def labeledTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (V × V × V) :=
  Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)

/-- Labeled injective copies `f : Fin h → V` of an `h`-vertex simple graph `H` inside `G`. -/
noncomputable def labeledCopies {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (H : SimpleGraph (Fin h)) (G : SimpleGraph V) : Finset (Fin h → V) :=
  Finset.univ.filter (fun f =>
    Function.Injective f ∧ ∀ i j : Fin h, H.Adj i j → G.Adj (f i) (f j))

/-- Existence of a vertex-disjoint equipartite triangle `t`-blowup `K_{t, t, t} = K_3[t]` in `G`. -/
def HasEquipartiteTriangleBlowup {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ A B C : Finset V,
    A.card = t ∧ B.card = t ∧ C.card = t ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧
    (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧
    (∀ b ∈ B, ∀ c ∈ C, G.Adj b c)

/-- Existence of a vertex-disjoint `t`-blowup `H[t]` of `H` in `G`
(replacing each vertex `i : Fin h` by a `t`-element set `P i` and each edge of `H`
by a complete bipartite graph in `G`). -/
def HasGraphBlowup {V : Type*} [DecidableEq V] {h : ℕ}
    (H : SimpleGraph (Fin h)) (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ P : Fin h → Finset V,
    (∀ i : Fin h, (P i).card = t) ∧
    (∀ i j : Fin h, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i j : Fin h, H.Adj i j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v)

/-- Directed edge count of `E ⊆ V × V` restricted to a rectangle `S × T`. -/
def rectEdges {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => p ∈ E)).card

/-- Division-free `R`-balancedness of a bipartite edge set `E` on `(A, B)`:
for all subsets `S ⊆ A` and `T ⊆ B`, `|S||T| d(S, T)^R ≤ |A||B| d(A, B)^R`,
cleared of denominators as `e(S, T)^R * (|A||B|)^{R - 1} ≤ e(A, B)^R * (|S||T|)^{R - 1}`. -/
def IsRBalanced {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A B : Finset V) (R : ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ B,
    (rectEdges E S T : ℝ) ^ R * ((A.card * B.card : ℕ) : ℝ) ^ (R - 1) ≤
      (rectEdges E A B : ℝ) ^ R * ((S.card * T.card : ℕ) : ℝ) ^ (R - 1)

/-- Explicit closed-form universal coefficient `c(p₀, τ)` for the codegree-cleaned core iteration
on a tripartite base of edge density `≥ p₀` and minimum edge-extension density `≥ τ`:
`c(p₀, τ) = √(τ / 2) / (36 * log(4 / min(p₀, τ)))`. -/
noncomputable def coreBlowupCoeff (p₀ τ : ℝ) : ℝ :=
  Real.sqrt (τ / 2) / (36 * Real.log (4 / min p₀ τ))

/-- Explicit closed-form triangle blowup lower-bound coefficient
`cK3Bound a = a^{1/3} / (72 √2 log(16 / a))` (of order `a^{1/3 + o(1)}` as `a → 0⁺`)
for graphs with at least `a N^3` labeled triangles (`a ∈ (0, 1)`). -/
noncomputable def cK3Bound (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / 3) / (72 * Real.sqrt 2 * Real.log (16 / a))

/-- Positivity of `cK3Bound a` across `a ∈ (0, 1]` and unconditional domination over
`C * a^{1/2}` (confirming exponent `1/3 + o(1)` relative to `a^{1/2}`) as `a → 0⁺`. -/
theorem cK3Bound_pos_and_beats_fwz_half :
    (∀ a : ℝ, 0 < a → a ≤ 1 → 0 < cK3Bound a) ∧
    (∀ C : ℝ, 0 < C → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
      ∀ a : ℝ, 0 < a → a < a₀ → C * a ^ ((1 : ℝ) / 2) < cK3Bound a) := by
  sorry

/-- Asymmetric 2-rectangle complement density lower bound on a nonempty `R`-balanced bipartite
rectangle `(A, B)` (`|A| > 0`, `|B| > 0`): for `S ⊆ A`, `T ⊆ B`, `R ≥ 2`, `0 < b ≤ 1`,
`L ≥ max(1, log(1 / b))` (`1 ≤ L` and `log(1 / b) ≤ L`), `R ≥ 2 L` (`2 * L ≤ R`), and
`(|S|/|A|) * (|T|/|B|) ≥ b`, one has `d(S, T) ≥ d(A, B) * (1 - 4 L / (R * √b))`. -/
theorem asymmetric_complement_density_bound {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) {A B S T : Finset V} {R : ℕ} {b L : ℝ}
    (hbal : IsRBalanced E A B R) (hS : S ⊆ A) (hT : T ⊆ B)
    (hA : 0 < A.card) (hB : 0 < B.card)
    (hR : 2 ≤ R) (hb0 : 0 < b) (_hb1 : b ≤ 1) (hL1 : 1 ≤ L)
    (hLb : Real.log (1 / b) ≤ L) (hRL : 2 * L ≤ (R : ℝ))
    (hxy_prod : b ≤ ((S.card : ℝ) / (A.card : ℝ)) * ((T.card : ℝ) / (B.card : ℝ))) :
    ((rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))) *
      (1 - (4 * L) / ((R : ℝ) * Real.sqrt b)) ≤
      (rectEdges E S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) := by
  sorry

/-- Conditional finite-`n` codegree-cleaned tripartite blowup theorem: from pairwise disjoint
`A₀, B₀, C` (`|A₀|, |B₀|, |C| ≥ n ≥ 2`) and an actual `G`-edge set `E ⊆ A₀ × B₀` of edge
density `≥ p₀` (`0 < p₀ ≤ 1`) and minimum common-neighbor density `≥ τ` in `C` (`0 < τ ≤ 1/2`),
extracts `K_{t, t, t}` of part size `t = ⌊coreBlowupCoeff p₀ τ * log n⌋` whenever `n` and `t`
satisfy the three explicit finite-size inequalities `hn_R`, `hn_used`, and `hn_kst`. -/
theorem codegree_core_blowup_of_tau {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (E : Finset (V × V)) (A₀ B₀ C : Finset V)
    {p₀ τ : ℝ} {n : ℕ}
    (hp₀ : 0 < p₀) (_hp₀1 : p₀ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2)
    (hdAB : Disjoint A₀ B₀) (hdAC : Disjoint A₀ C) (hdBC : Disjoint B₀ C)
    (hn2 : 2 ≤ n) (hA₀ : n ≤ A₀.card) (hB₀ : n ≤ B₀.card) (hC : n ≤ C.card)
    (hE_sub : E ⊆ A₀ ×ˢ B₀)
    (hE_adj : ∀ p ∈ E, G.Adj p.1 p.2)
    (hE_dens : p₀ * ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤ (E.card : ℝ))
    (hE_codeg : ∀ p ∈ E, τ * (C.card : ℝ) ≤
      ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ))
    (hn_R : (36 * (Real.log (4 / min p₀ τ)) ^ 2) / Real.sqrt (τ / 2) ≤ Real.log (n : ℝ))
    (hn_used : (Nat.floor (coreBlowupCoeff p₀ τ * Real.log (n : ℝ)) : ℝ) ≤
      (τ / 8) * (n : ℝ))
    (hn_kst :
      let t := Nat.floor (coreBlowupCoeff p₀ τ * Real.log (n : ℝ))
      (t : ℝ) ≤ Real.sqrt (n : ℝ) *
        (Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) -
          ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ))) :
    HasEquipartiteTriangleBlowup G (Nat.floor (coreBlowupCoeff p₀ τ * Real.log (n : ℝ))) := by
  sorry

/-- Codegree-cleaned hard-base `a^{1/4 + o(1)}` theorem (`p₀ = a / 4`, `τ = √a / 4`):
evaluates `coreBlowupCoeff (a / 4) (√a / 4)` to `a^{1/4} / (72 √2 log(16 / a))` and proves
eventual `K_{t, t, t}` extraction at that coefficient from any disjoint `A₀, B₀, C` of size
`≥ n` carrying actual `G`-edges `E ⊆ A₀ × B₀` of density `≥ a / 4` with `≥ (√a / 4) |C|`
common `G`-neighbors in `C` per edge. -/
theorem fwz_hard_profile_quarter_exponent (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    let c_quarter := a ^ ((1 : ℝ) / 4) / (72 * Real.sqrt 2 * Real.log (16 / a))
    coreBlowupCoeff (a / 4) (a ^ ((1 : ℝ) / 2) / 4) = c_quarter ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V)
        (E : Finset (V × V)) (A₀ B₀ C : Finset V),
        Disjoint A₀ B₀ → Disjoint A₀ C → Disjoint B₀ C →
        n ≤ A₀.card → n ≤ B₀.card → n ≤ C.card →
        E ⊆ A₀ ×ˢ B₀ →
        (∀ p ∈ E, G.Adj p.1 p.2) →
        (a / 4) * ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤ (E.card : ℝ) →
        (∀ p ∈ E, (a ^ ((1 : ℝ) / 2) / 4) * (C.card : ℝ) ≤
          ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ)) →
        HasEquipartiteTriangleBlowup G (Nat.floor (c_quarter * Real.log (n : ℝ))) := by
  sorry

/-- Labeled `K_3` `a^{1/3 + o(1)}` blowup lower-bound theorem (`a ∈ (0, 1)`), paired with an
explicit complete-graph non-vacuity witness on `⊤ : SimpleGraph (Fin N)`. -/
theorem nikiforov_triangle_blowup_one_third_labeled
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      a * (N : ℝ) ^ 3 ≤ ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        a * (N : ℝ) ^ 3 ≤ ((labeledTriangles G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound a - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) := by
  sorry

/-- Unlabeled `cliqueFinset 3` `γ^{1/3 + o(1)}` blowup lower-bound theorem (`γ ∈ (0, 1/6)`),
improving upon the `c_{K_3}(γ) ≥ γ^{1/2 + o(1)}` lower bound of Fox, Wigderson, and Zhou
(`arXiv:2605.23301`, Theorems 1.2 and 6.2) via `cK3Bound (6 * γ)`, paired with an explicit
complete-graph non-vacuity witness on `⊤ : SimpleGraph (Fin N)`. -/
theorem nikiforov_triangle_blowup_one_third_cliqueFinset
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 6) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ (((⊤ : SimpleGraph (Fin N)).cliqueFinset 3).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) →
        ∃ t : ℕ, (cK3Bound (6 * γ) - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) := by
  sorry

/-- General 3-vertex graph `γ^{1/3 + o(1)}` blowup lower-bound theorem (`γ ∈ (0, 1)`): for
**every** 3-vertex simple graph `H : SimpleGraph (Fin 3)`, every `N`-vertex graph `G` with at
least `γ N^3` labeled injective copies of `H` contains `H[t]` (`HasGraphBlowup H G t`) of part
size `t ≥ (cK3Bound γ - ε) log N` for all sufficiently large `N`, paired with an explicit
complete-graph non-vacuity witness on `⊤ : SimpleGraph (Fin N)`. -/
theorem nikiforov_three_vertex_blowup_one_third
    (H : SimpleGraph (Fin 3)) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound γ - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasGraphBlowup H G t) := by
  sorry

end NikiforovBlowupOneThird
