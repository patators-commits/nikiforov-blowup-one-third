module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Core Definitions for the `γ^{1/3 + o(1)}` Triangle and 3-Vertex Graph Blowup Lower Bounds

Definitions for the explicit lower-bound improvement on Nikiforov's blowup problem
relative to the `c_H(γ) ≥ γ^{1/2 + o(1)}` lower bound of Fox, Wigderson, and Zhou
(`arXiv:2605.23301`, May 2026): specifically the lower-bound coefficient
`cK3Bound a = a^{1/3} / (72 √2 log(16 / a))` (`a^{1/3 + o(1)}` as `a → 0⁺`) for labeled
triangle density `a ∈ (0, 1)` and `cK3Bound (6γ)` for unlabeled triangle count `γ N^3`
(`γ ∈ (0, 1/6)`), together with the `a^{1/4} / (72 √2 log(16 / a))` lower-bound coefficient
on codegree-cleaned `(a/4, √a/4)` tripartite bases and the extension to all 3-vertex
simple graphs `H`.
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
`cK3Bound a = a^{1/3} / (72 √2 log(16 / a))`
for graphs with at least `a N^3` labeled triangles (`a ∈ (0, 1)`). -/
noncomputable def cK3Bound (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / 3) / (72 * Real.sqrt 2 * Real.log (16 / a))

end NikiforovBlowupOneThird
