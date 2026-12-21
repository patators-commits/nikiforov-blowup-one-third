module

public import NikiforovBlowupOneThird

@[expose] public section

/-!
# Proved Solution Surface

Connects every declaration advertised in `Challenge.lean` to its complete
machine-checked proof in `NikiforovBlowupOneThird`, using only the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`.
-/

namespace NikiforovBlowupOneThird

open scoped Classical

theorem cK3Bound_pos_and_beats_fwz_half :
    (∀ a : ℝ, 0 < a → a ≤ 1 → 0 < cK3Bound a) ∧
    (∀ C : ℝ, 0 < C → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
      ∀ a : ℝ, 0 < a → a < a₀ → C * a ^ ((1 : ℝ) / 2) < cK3Bound a) :=
  cK3Bound_pos_and_beats_fwz_half_proof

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
        HasEquipartiteTriangleBlowup G (Nat.floor (c_quarter * Real.log (n : ℝ))) :=
  fwz_hard_profile_quarter_exponent_proof a ha0 ha1

theorem nikiforov_triangle_blowup_one_third_labeled
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      a * (N : ℝ) ^ 3 ≤ ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        a * (N : ℝ) ^ 3 ≤ ((labeledTriangles G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound a - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) :=
  nikiforov_triangle_blowup_one_third_labeled_proof a ha0 ha1 ε hε

theorem nikiforov_triangle_blowup_one_third_cliqueFinset
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 6) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ (((⊤ : SimpleGraph (Fin N)).cliqueFinset 3).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) →
        ∃ t : ℕ, (cK3Bound (6 * γ) - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) :=
  nikiforov_triangle_blowup_one_third_cliqueFinset_proof γ hγ0 hγ1 ε hε

theorem nikiforov_three_vertex_blowup_one_third
    (H : SimpleGraph (Fin 3)) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound γ - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasGraphBlowup H G t) :=
  nikiforov_three_vertex_blowup_one_third_proof H γ hγ0 hγ1 ε hε

end NikiforovBlowupOneThird
