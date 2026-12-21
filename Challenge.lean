module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Breaking the `γ^{1/2}` Blowup Barrier: `c_H(γ) = γ^{1/3 + o(1)}` for Triangles and 3-Vertex Graphs

Human-auditable statement surface for the quantitative improvement of Nikiforov's
graph-blowup constant `c_H(γ)` (`Combin. Probab. Comput.` 17 (2008), 685–709) from the
`γ^{1/2 + o(1)}` barrier of Fox, Wigderson, and Zhou (`arXiv:2605.23301`, May 2026,
Theorems 1.1–1.2) down to `γ^{1/3 + o(1)}` for `K_3` and every 3-vertex simple graph `H`,
with explicit closed-form constant
`cK3Bound a = a^{1/3} / (72 √2 log(16 / a))`.

## Mathematical Setting

For an `h`-vertex simple graph `H` and density `γ > 0`, Nikiforov (2008) proved that
there exists `c_H(γ) > 0` such that every sufficiently large `N`-vertex simple graph `G`
containing at least `γ N^h` copies of `H` contains a vertex-disjoint `t`-blowup `H[t]`
of part size `t = ⌊c_H(γ) log N⌋`.
- Nikiforov (2008) proved `c_H(γ) = Ω(γ^{h^2})` (`γ^9` for `K_3`), and `γ^2` for `K_3`
  under minimum-degree assumptions (`Combin. Probab. Comput.` 17 (2008), 697–709).
- Fox, Wigderson, and Zhou (`arXiv:2605.23301`, May 2026) improved this to
  `c_H(γ) = γ^{1 - 1 / (h - 1) + o(1)}` (`γ^{2/3 + o(1)}` for `K_3`) via potential-function
  density control (Section 4), and further to `c_H(γ) = γ^{1/2 + o(1)}` via a subsample
  switching argument on the asymmetric `(1/2, √a, √a)` tripartite profile (Sections 5–6).

## Principal Results Advertised Here

Without invoking Section 5 subsample switching or external Szemerédi regularity imports,
we prove:
1. `cK3Bound_pos_and_beats_fwz_half`: `cK3Bound a = a^{1/3} / (72 √2 log(16 / a)) > 0` for
   all `a ∈ (0, 1]`, and `cK3Bound a` strictly dominates `C * a^{1/2}` as `a → 0⁺` for
   every `C > 0`.
2. `asymmetric_complement_density_bound`: asymmetric 2-rectangle complement decomposition
   `(A × B) \ (S × T) = ((A \ S) × B) ⊔ (S × (B \ T))` on an `R`-balanced rectangle,
   canceling the smaller relative side fraction `x = min(|S|/|A|, |T|/|B|)` so that
   `d(S, T) ≥ d(A, B) * (1 - 4 L / (R √b))` whenever `(|S|/|A|)(|T|/|B|) ≥ b`.
3. `codegree_core_blowup_of_tau`: universal finite-`n` `K_{t, t, t}` extraction theorem
   from any tripartite base `E ⊆ A₀ × B₀` of edge density `≥ p₀` and minimum codegree
   `≥ τ |C|`, achieving `t = ⌊coreBlowupCoeff p₀ τ * log n⌋` where
   `coreBlowupCoeff p₀ τ = √(τ / 2) / (36 log(4 / min(p₀, τ)))`.
4. `fwz_hard_profile_quarter_exponent`: on the asymmetric Fox–Wigderson–Zhou bottleneck
   profile (`p₀ = a / 4`, `τ = √a / 4`), `coreBlowupCoeff` evaluates identically to
   `a^{1/4} / (72 √2 log(16 / a))` and yields `K_{t, t, t}` at exponent `1 / 4`.
5. `nikiforov_triangle_blowup_one_third_labeled` and
   `nikiforov_triangle_blowup_one_third_cliqueFinset`: non-vacuous `a^{1/3 + o(1)}`
   triangle blowup theorems for both labeled triangles (`a N^3`, `a ∈ (0, 1)`) and
   unlabeled `3`-cliques (`(G.cliqueFinset 3).card ≥ γ N^3`, `γ ∈ (0, 1/6)`).
6. `nikiforov_three_vertex_blowup_one_third`: non-vacuous `γ^{1/3 + o(1)}` blowup theorem
   for **every** 3-vertex simple graph `H : SimpleGraph (Fin 3)` and every `γ ∈ (0, 1)`.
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

/-- Explicit closed-form triangle blowup constant `c_{K_3}(a) = a^{1/3} / (72 √2 log(16 / a))`
for graphs with at least `a N^3` labeled triangles (`a ∈ (0, 1)`). -/
noncomputable def cK3Bound (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / 3) / (72 * Real.sqrt 2 * Real.log (16 / a))

/-- Positivity of `cK3Bound a` across `a ∈ (0, 1]` and unconditional domination over
`C * a^{1/2}` (the Fox–Wigderson–Zhou `a^{1/2 + o(1)}` barrier) as `a → 0⁺`. -/
theorem cK3Bound_pos_and_beats_fwz_half :
    (∀ a : ℝ, 0 < a → a ≤ 1 → 0 < cK3Bound a) ∧
    (∀ C : ℝ, 0 < C → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
      ∀ a : ℝ, 0 < a → a < a₀ → C * a ^ ((1 : ℝ) / 2) < cK3Bound a) := by
  sorry

/-- Asymmetric 2-rectangle complement density lower bound on an `R`-balanced bipartite
rectangle `(A, B)`: for **any** `S ⊆ A`, `T ⊆ B` with `(|S|/|A|) * (|T|/|B|) ≥ b`,
`d(S, T) ≥ d(A, B) * (1 - 4 L / (R * √b))`. -/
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

/-- Core quantitative codegree-cleaned tripartite blowup theorem: from any tripartite base
`E ⊆ A₀ × B₀` (`|A₀|, |B₀|, |C| ≥ n ≥ 2`) of edge density `≥ p₀` and minimum common-neighbor
density `≥ τ` in `C`, extracts `K_{t, t, t}` of part size `t = ⌊coreBlowupCoeff p₀ τ * log n⌋`. -/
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

/-- Asymmetric Fox–Wigderson–Zhou hard-profile `a^{1/4}` theorem (`p₀ = a / 4`, `τ = √a / 4`):
evaluates `coreBlowupCoeff` identically to `a^{1/4} / (72 √2 log(16 / a))` and proves universal
`K_{t, t, t}` extraction at exponent `1 / 4` for all sufficiently large `n`. -/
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

/-- Main labeled `K_3` `a^{1/3}` blowup theorem (`a ∈ (0, 1)`), paired with an explicit
non-vacuity witness on `⊤ : SimpleGraph (Fin N)`. -/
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

/-- Main unlabeled `cliqueFinset 3` `γ^{1/3}` blowup theorem (`γ ∈ (0, 1/6)`), directly
improving Fox, Wigderson, and Zhou (`arXiv:2605.23301`, Theorem 1.1 / Theorem 6.2) from
`γ^{1/2 + o(1)}` to `γ^{1/3 + o(1)}` (`cK3Bound (6 * γ)`), paired with non-vacuity on `⊤`. -/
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

/-- Main 3-vertex graph `γ^{1/3}` blowup theorem (`γ ∈ (0, 1)`): for **every** 3-vertex simple
graph `H : SimpleGraph (Fin 3)`, every `N`-vertex graph `G` with at least `γ N^3` labeled
injective copies of `H` contains `H[t]` (`HasGraphBlowup H G t`) of part size
`t ≥ (cK3Bound γ - ε) log N` for all sufficiently large `N`, paired with non-vacuity on `⊤`. -/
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
