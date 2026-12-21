module

public import NikiforovBlowupOneThird.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Self-Contained Cut-Norm Energy-Increment Regularization & Minimum-Base Cleaning (Steps 1–2)

Proves without external regularity-lemma dependencies:
1. `exists_tripartite_cut`: averaging over all `3^N` 3-colorings extracts pairwise disjoint
   `V₀, V₁, V₂` with `|V_i| ≥ (a / 27) N` and triangle density `κ_3(V₀, V₁, V₂) ≥ a`.
2. `exists_cut_regular_triple`: self-contained simultaneous Venn refinement (`M_{r+1} = M_r 2^{2 M_r}`)
   on `L^2` edge-density energy extracts `A₀ ⊆ V₀, B₀ ⊆ V₁, C₀ ⊆ V₂` of size `≥ ζ(a) N`
   with `κ_3(A₀, B₀, C₀) ≥ a / 2` and all three pairs `ε`-cut-regular (`ε = a / 24`).
3. `cut_regular_triangle_product_ub`: 2-step cut-norm telescope proving
   `d(A₀, B₀) d(A₀, C₀) d(B₀, C₀) ≤ κ_3(A₀, B₀, C₀) + 2 ε ≤ 2 κ_3(A₀, B₀, C₀)`.
4. `exists_cleaned_min_density_base`: permuting `(A₀, B₀, C₀)` **before** codegree cleaning
   so that the base `(A_base, B_base)` has minimum density `p ≤ (2 κ)^{1/3}` yields cleaned
   edge set `E ⊆ A_base × B_base` of density `p₀ ≥ a / 4` and minimum codegree
   `τ = κ / (2 p) ≥ a^{2/3} / 4` in `C_res`.
-/

namespace NikiforovBlowupOneThird

open scoped BigOperators Classical

/-- Sum-of-squares three-variable AM-GM inequality `27 x y z ≤ (x + y + z)^3` for `x, y, z ≥ 0`. -/
lemma am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have hid : (x + y + z) ^ 3 - 27 * x * y * z =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
        3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (by linarith)) ?_
    positivity
  have h2 : 0 ≤ 3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
    refine mul_nonneg (by norm_num) ?_
    exact add_nonneg (add_nonneg (mul_nonneg hx (sq_nonneg _)) (mul_nonneg hy (sq_nonneg _)))
      (mul_nonneg hz (sq_nonneg _))
  linarith

/-- Bipartite `G`-edge count between `P` and `Q`. -/
noncomputable def bipEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P Q : Finset V) : ℕ :=
  ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card

/-- Transversal triangle count of `G` across `(A, B, C)`. -/
noncomputable def triCount {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B C : Finset V) : ℕ :=
  ((A ×ˢ (B ×ˢ C)).filter (fun t =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).card

/-- Bipartite `ε`-cut-regularity of `(P, Q)` in `G`: for all `S ⊆ P` and `T ⊆ Q`,
`|e(S, T) - d(P, Q) |S||T|| ≤ ε |P||Q|`. -/
def IsCutRegular {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ε : ℝ) (P Q : Finset V) : Prop :=
  ∀ S ⊆ P, ∀ T ⊆ Q,
    |(bipEdges G S T : ℝ) -
      ((bipEdges G P Q : ℝ) / ((P.card : ℝ) * (Q.card : ℝ))) *
        ((S.card : ℝ) * (T.card : ℝ))| ≤
      ε * ((P.card : ℝ) * (Q.card : ℝ))

/-- Unnormalized cell squared-edge contribution `e(P, Q)^2 / (|P||Q|)` (`= 0` when `P` or `Q` is empty). -/
noncomputable def cellSq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P Q : Finset V) : ℝ :=
  ((bipEdges G P Q : ℝ) ^ 2) / ((P.card : ℝ) * (Q.card : ℝ))

lemma bipEdges_le_mul_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P Q : Finset V) :
    bipEdges G P Q ≤ P.card * Q.card := by
  unfold bipEdges
  calc
    ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card ≤ (P ×ˢ Q).card :=
      Finset.card_filter_le _ _
    _ = P.card * Q.card := Finset.card_product P Q

lemma cellSq_le_area {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P Q : Finset V) :
    cellSq G P Q ≤ (P.card : ℝ) * (Q.card : ℝ) := by
  unfold cellSq
  by_cases h0 : (P.card : ℝ) * (Q.card : ℝ) = 0
  · rw [h0, div_zero]
  · have hpos : 0 < (P.card : ℝ) * (Q.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    have hle : (bipEdges G P Q : ℝ) ≤ (P.card : ℝ) * (Q.card : ℝ) := by
      exact_mod_cast bipEdges_le_mul_card G P Q
    nlinarith [ (Nat.cast_nonneg (bipEdges G P Q) : (0 : ℝ) ≤ _) ]

/-- Two-term Sedrakyan / Cauchy–Schwarz inequality `(e₁ + e₂)^2 / (w₁ + w₂) ≤ e₁^2 / w₁ + e₂^2 / w₂`
valid even when `w₁ = 0` or `w₂ = 0` provided `w_i = 0 → e_i = 0`. -/
lemma sq_add_div_le {e₁ e₂ w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hz₁ : w₁ = 0 → e₁ = 0) (hz₂ : w₂ = 0 → e₂ = 0) :
    (e₁ + e₂) ^ 2 / (w₁ + w₂) ≤ e₁ ^ 2 / w₁ + e₂ ^ 2 / w₂ := by
  rcases eq_or_lt_of_le hw₁ with h1 | h1
  · rw [← h1, hz₁ h1.symm]; simp
  · rcases eq_or_lt_of_le hw₂ with h2 | h2
    · rw [← h2, hz₂ h2.symm]; simp
    · have hsum : 0 < w₁ + w₂ := add_pos h1 h2
      have hdiff : 0 ≤ (e₁ ^ 2 / w₁ + e₂ ^ 2 / w₂) - (e₁ + e₂) ^ 2 / (w₁ + w₂) := by
        have hid : (e₁ ^ 2 / w₁ + e₂ ^ 2 / w₂) - (e₁ + e₂) ^ 2 / (w₁ + w₂) =
            (e₁ * w₂ - e₂ * w₁) ^ 2 / (w₁ * w₂ * (w₁ + w₂)) := by
          field_simp; ring
        rw [hid]
        exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (mul_pos h1 h2) hsum))
      linarith

/-- Finite-sum Sedrakyan / Cauchy–Schwarz inequality `(∑ e_i)^2 / (∑ w_i) ≤ ∑ e_i^2 / w_i`. -/
lemma sum_sq_div_ge {ι : Type*} [DecidableEq ι] (I : Finset ι) (e w : ι → ℝ)
    (he : ∀ i ∈ I, 0 ≤ e i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, w i = 0 → e i = 0) :
    (∑ i ∈ I, e i) ^ 2 / (∑ i ∈ I, w i) ≤ ∑ i ∈ I, (e i) ^ 2 / (w i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have he_s : ∀ i ∈ s, 0 ≤ e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hw_s : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hz_s : ∀ i ∈ s, w i = 0 → e i = 0 := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hsum_w_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw_s
    have hz_sum : (∑ i ∈ s, w i) = 0 → (∑ i ∈ s, e i) = 0 := by
      intro h0
      have hall_w0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hw_s).mp h0
      exact Finset.sum_eq_zero fun i hi => hz_s i hi (hall_w0 i hi)
    have h2 := sq_add_div_le (hw a (Finset.mem_insert_self a s)) hsum_w_nn
      (hz a (Finset.mem_insert_self a s)) hz_sum
    linarith [ih he_s hw_s hz_s]

/-- **Step 1a (3-Coloring Extraction)**: if `G` on `V` (`|V| = N ≥ 3`) has at least
`a N^3` labeled triangles (`a > 0`), there exist pairwise disjoint `V₀, V₁, V₂`
with `|V_i| ≥ (a / 27) N` and `triCount G V₀ V₁ V₂ ≥ a |V₀||V₁||V₂|`. -/
lemma exists_tripartite_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : ℝ} (ha0 : 0 < a)
    (hN3 : 3 ≤ Fintype.card V)
    (htri : a * ((Fintype.card V : ℝ) ^ 3) ≤ ((labeledTriangles G).card : ℝ)) :
    ∃ V₀ V₁ V₂ : Finset V,
      Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₁ V₂ ∧
      (a / 27) * (Fintype.card V : ℝ) ≤ (V₀.card : ℝ) ∧
      (a / 27) * (Fintype.card V : ℝ) ≤ (V₁.card : ℝ) ∧
      (a / 27) * (Fintype.card V : ℝ) ≤ (V₂.card : ℝ) ∧
      a * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤
        (triCount G V₀ V₁ V₂ : ℝ) := by
  let N := Fintype.card V
  let Col := V → Fin 3
  let part : Col → Fin 3 → Finset V := fun χ i => Finset.univ.filter (fun v => χ v = i)
  -- Double count ∑_{χ : V → Fin 3} triCount G (part χ 0) (part χ 1) (part χ 2)
  have hdouble : (∑ χ : Col, triCount G (part χ 0) (part χ 1) (part χ 2)) =
      (labeledTriangles G).card * 3 ^ (N - 3) := by
    calc
      (∑ χ : Col, triCount G (part χ 0) (part χ 1) (part χ 2))
        = ∑ χ : Col, ∑ t ∈ labeledTriangles G,
            (if χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            unfold triCount labeledTriangles
            rw [← Finset.card_filter]
            congr 1
            ext ⟨u, v, w⟩
            simp only [part, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            tauto
      _ = ∑ t ∈ labeledTriangles G,
            ((Finset.univ : Finset Col).filter
              (fun χ => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
      _ = ∑ _t ∈ labeledTriangles G, 3 ^ (N - 3) := by
            refine Finset.sum_congr rfl fun ⟨u, v, w⟩ ht => ?_
            simp only [labeledTriangles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have huv : u ≠ v := G.ne_of_adj ht.1
            have huw : u ≠ w := G.ne_of_adj ht.2.1
            have hvw : v ≠ w := G.ne_of_adj ht.2.2
            let S3 : Finset V := {u, v, w}
            have hS3_card : S3.card = 3 := by
              dsimp [S3]
              rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
                Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
            let Rest := {x : V // x ∉ S3}
            have hRest_card : Fintype.card Rest = N - 3 := by
              dsimp [Rest, N]
              rw [Fintype.card_subtype_compl, Fintype.card_coe, hS3_card]
            have htarget_card : (Finset.univ : Finset (Rest → Fin 3)).card = 3 ^ (N - 3) := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hRest_card]
            rw [← htarget_card]
            refine Finset.card_bij
              (fun (χ : Col) _ => (fun r : Rest => χ r.1))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro χ1 h1 χ2 h2 heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              funext x
              by_cases hxu : x = u
              · subst hxu; rw [h1.1, h2.1]
              · by_cases hxv : x = v
                · subst hxv; rw [h1.2.1, h2.2.1]
                · by_cases hxw : x = w
                  · subst hxw; rw [h1.2.2, h2.2.2]
                  · have hxS : x ∉ S3 := by simp [S3, hxu, hxv, hxw]
                    exact congr_fun heq ⟨x, hxS⟩
            · intro g _
              let χ : Col := fun x =>
                if hxu : x = u then 0
                else if hxv : x = v then 1
                else if hxw : x = w then 2
                else g ⟨x, by simp [S3, hxu, hxv, hxw]⟩
              refine ⟨χ, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ]
                refine ⟨by simp, ?_, ?_⟩
                · simp [huv.symm]
                · simp [huw.symm, hvw.symm]
              · funext ⟨x, hxS⟩
                have hxu : x ≠ u := fun h => hxS (by simp [S3, h])
                have hxv : x ≠ v := fun h => hxS (by simp [S3, h])
                have hxw : x ≠ w := fun h => hxS (by simp [S3, h])
                dsimp [χ]
                simp [hxu, hxv, hxw]
      _ = (labeledTriangles G).card * 3 ^ (N - 3) := by rw [Finset.sum_const, smul_eq_mul]
  -- Pigeonhole over χ : Col (Fintype.card Col = 3^N = 27 * 3^(N - 3))
  have hCol_card : (Fintype.card Col : ℝ) = 27 * (3 : ℝ) ^ (N - 3) := by
    have hnat : Fintype.card Col = 3 ^ N := by
      dsimp [Col, N]; rw [Fintype.card_fun, Fintype.card_fin]
    have hsplit : (3 : ℕ) ^ N = 27 * 3 ^ (N - 3) := by
      have : N = 3 + (N - 3) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    rw [hnat, hsplit]; push_cast; rfl
  have hex_χ : ∃ χ : Col, (a / 27) * (N : ℝ) ^ 3 ≤
      (triCount G (part χ 0) (part χ 1) (part χ 2) : ℝ) := by
    by_contra hno
    have hall : ∀ χ : Col, (triCount G (part χ 0) (part χ 1) (part χ 2) : ℝ) <
        (a / 27) * (N : ℝ) ^ 3 :=
      fun χ => lt_of_not_ge fun hge => hno ⟨χ, hge⟩
    have hCol_ne : (Finset.univ : Finset Col).Nonempty :=
      ⟨fun _ => 0, Finset.mem_univ _⟩
    have hsum_lt : (∑ χ : Col, (triCount G (part χ 0) (part χ 1) (part χ 2) : ℝ)) <
        ∑ _χ : Col, (a / 27) * (N : ℝ) ^ 3 :=
      Finset.sum_lt_sum_of_nonempty hCol_ne fun χ _ => hall χ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCol_card] at hsum_lt
    have hsum_eq : (∑ χ : Col, (triCount G (part χ 0) (part χ 1) (part χ 2) : ℝ)) =
        ((labeledTriangles G).card : ℝ) * (3 : ℝ) ^ (N - 3) := by
      exact_mod_cast hdouble
    rw [hsum_eq] at hsum_lt
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (N - 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_right htri (le_of_lt hpow_pos)
    dsimp [N] at hsum_lt hmul
    linarith
  rcases hex_χ with ⟨χ, hχ⟩
  let V₀ := part χ 0
  let V₁ := part χ 1
  let V₂ := part χ 2
  have hd01 : Disjoint V₀ V₁ := by
    rw [Finset.disjoint_left]; intro v h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; revert e1; decide
  have hd02 : Disjoint V₀ V₂ := by
    rw [Finset.disjoint_left]; intro v h0 h2
    have e0 := (Finset.mem_filter.mp h0).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e0] at e2; revert e2; decide
  have hd12 : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; revert e2; decide
  have hsum_N : V₀.card + V₁.card + V₂.card = N := by
    have huniv : V₀ ∪ V₁ ∪ V₂ = Finset.univ := by
      ext v
      simp only [V₀, V₁, V₂, part, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv := (χ v).isLt
      have hval : (χ v).val = 0 ∨ (χ v).val = 1 ∨ (χ v).val = 2 := by omega
      rcases hval with h0 | h1 | h2
      · simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, h1]
      · simp [Fin.ext_iff, h2]
    have hd_u : Disjoint (V₀ ∪ V₁) V₂ := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hc := congr_arg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd_u, Finset.card_union_of_disjoint hd01,
      Finset.card_univ] at hc
    exact hc
  have htri_le_prod : (triCount G V₀ V₁ V₂ : ℝ) ≤
      (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) := by
    unfold triCount
    have h1 := Finset.card_filter_le (V₀ ×ˢ (V₁ ×ˢ V₂))
      (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
    rw [Finset.card_product, Finset.card_product, ← Nat.mul_assoc] at h1
    exact_mod_cast h1
  have hV_le_N : ∀ W : Finset V, (W.card : ℝ) ≤ (N : ℝ) :=
    fun W => Nat.cast_le.mpr (Finset.card_le_univ W)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]; exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hN3)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN_pos 2
  have hV0_lb : (a / 27) * (N : ℝ) ≤ (V₀.card : ℝ) := by
    have h1 : (a / 27) * (N : ℝ) ^ 3 ≤ (V₀.card : ℝ) * (N : ℝ) ^ 2 := by
      calc
        (a / 27) * (N : ℝ) ^ 3 ≤ (triCount G V₀ V₁ V₂ : ℝ) := hχ
        _ ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) := htri_le_prod
        _ ≤ (V₀.card : ℝ) * (N : ℝ) * (N : ℝ) := by
            have := mul_le_mul (hV_le_N V₁) (hV_le_N V₂) (Nat.cast_nonneg _) (le_of_lt hN_pos)
            nlinarith [ (Nat.cast_nonneg V₀.card : (0 : ℝ) ≤ _) ]
        _ = (V₀.card : ℝ) * (N : ℝ) ^ 2 := by ring
    have h2 : ((a / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ (V₀.card : ℝ) * (N : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 hN2_pos
  have hV1_lb : (a / 27) * (N : ℝ) ≤ (V₁.card : ℝ) := by
    have h1 : (a / 27) * (N : ℝ) ^ 3 ≤ (V₁.card : ℝ) * (N : ℝ) ^ 2 := by
      calc
        (a / 27) * (N : ℝ) ^ 3 ≤ (triCount G V₀ V₁ V₂ : ℝ) := hχ
        _ ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) := htri_le_prod
        _ = (V₁.card : ℝ) * ((V₀.card : ℝ) * (V₂.card : ℝ)) := by ring
        _ ≤ (V₁.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact mul_le_mul (hV_le_N V₀) (hV_le_N V₂) (Nat.cast_nonneg _) (le_of_lt hN_pos)
        _ = (V₁.card : ℝ) * (N : ℝ) ^ 2 := by ring
    have h2 : ((a / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ (V₁.card : ℝ) * (N : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 hN2_pos
  have hV2_lb : (a / 27) * (N : ℝ) ≤ (V₂.card : ℝ) := by
    have h1 : (a / 27) * (N : ℝ) ^ 3 ≤ (V₂.card : ℝ) * (N : ℝ) ^ 2 := by
      calc
        (a / 27) * (N : ℝ) ^ 3 ≤ (triCount G V₀ V₁ V₂ : ℝ) := hχ
        _ ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) := htri_le_prod
        _ = (V₂.card : ℝ) * ((V₀.card : ℝ) * (V₁.card : ℝ)) := by ring
        _ ≤ (V₂.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact mul_le_mul (hV_le_N V₀) (hV_le_N V₁) (Nat.cast_nonneg _) (le_of_lt hN_pos)
        _ = (V₂.card : ℝ) * (N : ℝ) ^ 2 := by ring
    have h2 : ((a / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ (V₂.card : ℝ) * (N : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 hN2_pos
  have hamgm : 27 * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤ (N : ℝ) ^ 3 := by
    have hsum_r : (V₀.card : ℝ) + (V₁.card : ℝ) + (V₂.card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_N
    rw [← hsum_r]
    have h := am_gm_three (Nat.cast_nonneg V₀.card) (Nat.cast_nonneg V₁.card) (Nat.cast_nonneg V₂.card)
    linarith
  have hkappa : a * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤
      (triCount G V₀ V₁ V₂ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hamgm (le_of_lt (div_pos ha0 (by norm_num : (0 : ℝ) < 27)))
    linarith
  exact ⟨V₀, V₁, V₂, hd01, hd02, hd12, hV0_lb, hV1_lb, hV2_lb, hkappa⟩

/-- Additive split of `bipEdges` across a disjoint partition of `P × Q`. -/
lemma bipEdges_split_2x2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {P Q S T : Finset V} (hS : S ⊆ P) (hT : T ⊆ Q) :
    bipEdges G P Q =
      bipEdges G S T + bipEdges G S (Q \ T) +
        bipEdges G (P \ S) T + bipEdges G (P \ S) (Q \ T) := by
  have hP : P = S ∪ (P \ S) := (Finset.union_sdiff_of_subset hS).symm
  have hQ : Q = T ∪ (Q \ T) := (Finset.union_sdiff_of_subset hT).symm
  have hdP : Disjoint S (P \ S) := Finset.disjoint_sdiff
  have hdQ : Disjoint T (Q \ T) := Finset.disjoint_sdiff
  have hrow : ∀ X : Finset V, bipEdges G X Q = bipEdges G X T + bipEdges G X (Q \ T) := by
    intro X
    unfold bipEdges
    conv_lhs => rw [hQ, Finset.product_union]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inr hdQ))
  have hcol : ∀ Y : Finset V, bipEdges G P Y = bipEdges G S Y + bipEdges G (P \ S) Y := by
    intro Y
    unfold bipEdges
    conv_lhs => rw [hP, Finset.union_product]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl hdP))
  rw [hcol Q, hrow S, hrow (P \ S)]
  omega

/-- Local 2×2 witness energy increment: if `(P, Q)` is not `ε`-cut-regular with witness
`S ⊆ P, T ⊆ Q` (`ε > 0`), then the 4 sub-cells of `(S, P \ S) × (T, Q \ T)` gain strictly
more than `ε^2 |P||Q|` in `cellSq`. -/
lemma cellSq_witness_increment {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {ε : ℝ} {P Q S T : Finset V}
    (hε : 0 < ε) (hS : S ⊆ P) (hT : T ⊆ Q)
    (hbad : ε * ((P.card : ℝ) * (Q.card : ℝ)) <
      |(bipEdges G S T : ℝ) -
        ((bipEdges G P Q : ℝ) / ((P.card : ℝ) * (Q.card : ℝ))) *
          ((S.card : ℝ) * (T.card : ℝ))|) :
    cellSq G P Q + ε ^ 2 * ((P.card : ℝ) * (Q.card : ℝ)) <
      cellSq G S T + cellSq G S (Q \ T) +
        cellSq G (P \ S) T + cellSq G (P \ S) (Q \ T) := by
  let w : ℝ := (P.card : ℝ) * (Q.card : ℝ)
  let w₁ : ℝ := (S.card : ℝ) * (T.card : ℝ)
  let e : ℝ := (bipEdges G P Q : ℝ)
  let e₁ : ℝ := (bipEdges G S T : ℝ)
  -- w > 0, w₁ > 0, and w₁ < w
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := le_antisymm (le_of_not_gt h0) (by positivity)
    have hP0Q0 : P.card = 0 ∨ Q.card = 0 := by
      have : (P.card * Q.card : ℕ) = 0 := by dsimp [w] at hw0; exact_mod_cast hw0
      exact Nat.mul_eq_zero.mp this
    have he10 : bipEdges G S T = 0 := by
      unfold bipEdges
      rcases hP0Q0 with hp0 | hq0
      · have hs0 : S = ∅ := Finset.subset_empty.mp (by rwa [Finset.card_eq_zero.mp hp0] at hS)
        rw [hs0]; simp
      · have ht0 : T = ∅ := Finset.subset_empty.mp (by rwa [Finset.card_eq_zero.mp hq0] at hT)
        rw [ht0]; simp
    dsimp [w] at hw0
    rw [hw0, he10] at hbad
    simp at hbad
  have hw₁_pos : 0 < w₁ := by
    by_contra h0
    have hw10 : w₁ = 0 := le_antisymm (le_of_not_gt h0) (by positivity)
    have hS0T0 : S.card = 0 ∨ T.card = 0 := by
      have : (S.card * T.card : ℕ) = 0 := by dsimp [w₁] at hw10; exact_mod_cast hw10
      exact Nat.mul_eq_zero.mp this
    have he10 : bipEdges G S T = 0 := by
      unfold bipEdges
      rcases hS0T0 with hs0 | ht0
      · rw [Finset.card_eq_zero.mp hs0]; simp
      · rw [Finset.card_eq_zero.mp ht0]; simp
    change ε * w < |((bipEdges G S T : ℝ)) - (e / w) * w₁| at hbad
    rw [hw10, he10, Nat.cast_zero, mul_zero, sub_zero, abs_zero] at hbad
    linarith [mul_pos hε hw_pos]
  have hw₁_lt_w : w₁ < w := by
    have hle : S.card * T.card ≤ P.card * Q.card :=
      Nat.mul_le_mul (Finset.card_le_card hS) (Finset.card_le_card hT)
    have hle_r : w₁ ≤ w := by dsimp [w₁, w]; exact_mod_cast hle
    rcases lt_or_eq_of_le hle_r with hlt | heq
    · exact hlt
    · -- If |S||T| = |P||Q| > 0, then S = P and T = Q, making the cut discrepancy 0!
      have hP_pos : 0 < P.card := by
        by_contra hp; have := Nat.eq_zero_of_not_pos hp; dsimp [w] at hw_pos; rw [this] at hw_pos; simp at hw_pos
      have hQ_pos : 0 < Q.card := by
        by_contra hq; have := Nat.eq_zero_of_not_pos hq; dsimp [w] at hw_pos; rw [this] at hw_pos; simp at hw_pos
      have hnat_eq : S.card * T.card = P.card * Q.card := by dsimp [w₁, w] at heq; exact_mod_cast heq
      have hSc_le : S.card ≤ P.card := Finset.card_le_card hS
      have hTc_le : T.card ≤ Q.card := Finset.card_le_card hT
      have hSP_card : S.card = P.card := by nlinarith
      have hTQ_card : T.card = Q.card := by nlinarith
      have hSP : S = P := Finset.eq_of_subset_of_card_le hS (le_of_eq hSP_card.symm)
      have hTQ : T = Q := Finset.eq_of_subset_of_card_le hT (le_of_eq hTQ_card.symm)
      subst hSP; subst hTQ
      change ε * w < |e - (e / w) * w| at hbad
      rw [div_mul_cancel₀ e (ne_of_gt hw_pos), sub_self, abs_zero] at hbad
      linarith [mul_pos hε hw_pos]
  -- Group the 3 complement sub-rectangles (S, Q \ T), (P \ S, T), (P \ S, Q \ T)
  let e₂ := (bipEdges G S (Q \ T) : ℝ)
  let e₃ := (bipEdges G (P \ S) T : ℝ)
  let e₄ := (bipEdges G (P \ S) (Q \ T) : ℝ)
  let w₂ := (S.card : ℝ) * ((Q \ T).card : ℝ)
  let w₃ := ((P \ S).card : ℝ) * (T.card : ℝ)
  let w₄ := ((P \ S).card : ℝ) * ((Q \ T).card : ℝ)
  have he_sum : e₁ + (e₂ + e₃ + e₄) = e := by
    have hsp := bipEdges_split_2x2 G hS hT
    dsimp [e, e₁, e₂, e₃, e₄]
    have hr : (bipEdges G P Q : ℝ) =
        (bipEdges G S T : ℝ) + (bipEdges G S (Q \ T) : ℝ) +
          (bipEdges G (P \ S) T : ℝ) + (bipEdges G (P \ S) (Q \ T) : ℝ) := by
      exact_mod_cast hsp
    linarith
  have hw_sum : w₁ + (w₂ + w₃ + w₄) = w := by
    have hcS : ((P \ S).card : ℝ) = (P.card : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS)]
    have hcT : ((Q \ T).card : ℝ) = (Q.card : ℝ) - (T.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT)]
    dsimp [w, w₁, w₂, w₃, w₄]
    rw [hcS, hcT]; ring
  have hz_sub : ∀ (X Y : Finset V), (X.card : ℝ) * (Y.card : ℝ) = 0 → (bipEdges G X Y : ℝ) = 0 := by
    intro X Y h0
    have hle : (bipEdges G X Y : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
      exact_mod_cast bipEdges_le_mul_card G X Y
    linarith [(Nat.cast_nonneg (bipEdges G X Y) : (0 : ℝ) ≤ _)]
  have hcomp_cs : (e₂ + e₃ + e₄) ^ 2 / (w₂ + w₃ + w₄) ≤
      e₂ ^ 2 / w₂ + e₃ ^ 2 / w₃ + e₄ ^ 2 / w₄ := by
    have h23 := sq_add_div_le (by positivity : 0 ≤ w₂) (by positivity : 0 ≤ w₃)
      (hz_sub S (Q \ T)) (hz_sub (P \ S) T)
    have hz23 : w₂ + w₃ = 0 → e₂ + e₃ = 0 := by
      intro h0
      have hw20 : w₂ = 0 := by linarith [(by positivity : 0 ≤ w₂), (by positivity : 0 ≤ w₃)]
      have hw30 : w₃ = 0 := by linarith [(by positivity : 0 ≤ w₂), (by positivity : 0 ≤ w₃)]
      dsimp [e₂, e₃]
      rw [hz_sub S (Q \ T) hw20, hz_sub (P \ S) T hw30]; ring
    have h234 := sq_add_div_le (by positivity : 0 ≤ w₂ + w₃) (by positivity : 0 ≤ w₄)
      hz23 (hz_sub (P \ S) (Q \ T))
    have hrew : e₂ + e₃ + e₄ = (e₂ + e₃) + e₄ := by ring
    have hrew_w : w₂ + w₃ + w₄ = (w₂ + w₃) + w₄ := by ring
    linarith
  have hw_comp_pos : 0 < w - w₁ := sub_pos.mpr hw₁_lt_w
  have h2term_id : e₁ ^ 2 / w₁ + (e - e₁) ^ 2 / (w - w₁) - e ^ 2 / w =
      w * (e₁ - (e / w) * w₁) ^ 2 / (w₁ * (w - w₁)) := by
    field_simp; ring
  have hsq_strict : (ε * w) ^ 2 < (e₁ - (e / w) * w₁) ^ 2 := by
    have habs : ε * w < |e₁ - (e / w) * w₁| := hbad
    have hnn : 0 ≤ ε * w := le_of_lt (mul_pos hε hw_pos)
    nlinarith [sq_abs (e₁ - (e / w) * w₁), abs_nonneg (e₁ - (e / w) * w₁)]
  have hdenom_le : w₁ * (w - w₁) ≤ w * w := by nlinarith
  have hgain : ε ^ 2 * w < w * (e₁ - (e / w) * w₁) ^ 2 / (w₁ * (w - w₁)) := by
    calc
      ε ^ 2 * w = w * (ε * w) ^ 2 / (w * w) := by
          have hw_ne : w ≠ 0 := ne_of_gt hw_pos
          field_simp
      _ < w * (e₁ - (e / w) * w₁) ^ 2 / (w * w) := by
          refine div_lt_div_of_pos_right ?_ (mul_pos hw_pos hw_pos)
          exact mul_lt_mul_of_pos_left hsq_strict hw_pos
      _ ≤ w * (e₁ - (e / w) * w₁) ^ 2 / (w₁ * (w - w₁)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hw₁_pos hw_comp_pos) hdenom_le
  have he_comp_eq : e₂ + e₃ + e₄ = e - e₁ := by linarith
  have hw_comp_eq : w₂ + w₃ + w₄ = w - w₁ := by linarith
  rw [he_comp_eq, hw_comp_eq] at hcomp_cs
  unfold cellSq
  change e ^ 2 / w + ε ^ 2 * w < e₁ ^ 2 / w₁ + e₂ ^ 2 / w₂ + e₃ ^ 2 / w₃ + e₄ ^ 2 / w₄
  linarith

/-- Refinement monotonicity for `cellSq`: splitting `P` along any fiber map `f : V → β`
and `Q` along `g : V → δ` never decreases total `cellSq`. -/
lemma cellSq_le_sum_fibers {V β δ : Type*} [DecidableEq V]
    [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (G : SimpleGraph V) (P Q : Finset V) (f : V → β) (g : V → δ) :
    cellSq G P Q ≤
      ∑ u : β, ∑ v : δ,
        cellSq G (P.filter (fun x => f x = u)) (Q.filter (fun y => g y = v)) := by
  let cellP : β → Finset V := fun u => P.filter (fun x => f x = u)
  let cellQ : δ → Finset V := fun v => Q.filter (fun y => g y = v)
  have hsum_P : (∑ u : β, (cellP u).card) = P.card := by
    calc
      (∑ u : β, (cellP u).card)
        = ∑ u : β, ∑ x ∈ P, (if f x = u then 1 else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
      _ = ∑ x ∈ P, ∑ u : β, (if f x = u then 1 else 0) := Finset.sum_comm
      _ = ∑ _x ∈ P, 1 := Finset.sum_congr rfl fun x _ => by simp
      _ = P.card := by simp
  have hsum_Q : (∑ v : δ, (cellQ v).card) = Q.card := by
    calc
      (∑ v : δ, (cellQ v).card)
        = ∑ v : δ, ∑ y ∈ Q, (if g y = v then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ y ∈ Q, ∑ v : δ, (if g y = v then 1 else 0) := Finset.sum_comm
      _ = ∑ _y ∈ Q, 1 := Finset.sum_congr rfl fun y _ => by simp
      _ = Q.card := by simp
  have hsum_e : (∑ p : β × δ, bipEdges G (cellP p.1) (cellQ p.2)) = bipEdges G P Q := by
    unfold bipEdges
    calc
      (∑ p : β × δ, ((cellP p.1 ×ˢ cellQ p.2).filter (fun xy => G.Adj xy.1 xy.2)).card)
        = ∑ p : β × δ, ∑ xy ∈ P ×ˢ Q,
            (if f xy.1 = p.1 ∧ g xy.2 = p.2 ∧ G.Adj xy.1 xy.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext ⟨x, y⟩
            simp only [cellP, cellQ, Finset.mem_filter, Finset.mem_product]
            tauto
      _ = ∑ xy ∈ P ×ˢ Q, ∑ p : β × δ,
            (if f xy.1 = p.1 ∧ g xy.2 = p.2 ∧ G.Adj xy.1 xy.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ xy ∈ P ×ˢ Q, (if G.Adj xy.1 xy.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
            by_cases hadj : G.Adj x y
            · simp only [hadj, and_true]
              rw [Fintype.sum_prod_type]
              have : ∀ u : β, (∑ v : δ, if f x = u ∧ g y = v then (1 : ℕ) else 0) =
                  if f x = u then 1 else 0 := by
                intro u
                by_cases hu : f x = u
                · simp [hu]
                · simp [hu]
              simp_rw [this]
              simp
            · simp [hadj]
      _ = ((P ×ˢ Q).filter (fun xy => G.Adj xy.1 xy.2)).card := (Finset.card_filter _ _).symm
  have hsum_w : (∑ p : β × δ, ((cellP p.1).card : ℝ) * ((cellQ p.2).card : ℝ)) =
      (P.card : ℝ) * (Q.card : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hP_r : (∑ u : β, ((cellP u).card : ℝ)) = (P.card : ℝ) := by exact_mod_cast hsum_P
    have hQ_r : (∑ v : δ, ((cellQ v).card : ℝ)) = (Q.card : ℝ) := by exact_mod_cast hsum_Q
    rw [hP_r, hQ_r]
  have hcs := sum_sq_div_ge (Finset.univ : Finset (β × δ))
    (fun p => (bipEdges G (cellP p.1) (cellQ p.2) : ℝ))
    (fun p => ((cellP p.1).card : ℝ) * ((cellQ p.2).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => by positivity)
    (fun p _ h0 => by
      have hle : (bipEdges G (cellP p.1) (cellQ p.2) : ℝ) ≤
          ((cellP p.1).card : ℝ) * ((cellQ p.2).card : ℝ) := by
        exact_mod_cast bipEdges_le_mul_card G (cellP p.1) (cellQ p.2)
      linarith [(Nat.cast_nonneg (bipEdges G (cellP p.1) (cellQ p.2)) : (0 : ℝ) ≤ _)])
  have hsum_e_r : (∑ p : β × δ, (bipEdges G (cellP p.1) (cellQ p.2) : ℝ)) =
      (bipEdges G P Q : ℝ) := by exact_mod_cast hsum_e
  rw [hsum_e_r, hsum_w] at hcs
  unfold cellSq at *
  rwa [Fintype.sum_prod_type] at hcs

/-- Witness-capturing fiber increment: if `f : V → β` refines `{S, P \ S}` via `pS : β → Bool`
(`∀ x ∈ P, pS (f x) = decide (x ∈ S)`) and `g : V → δ` refines `{T, Q \ T}` via `pT : δ → Bool`,
then for a witness `(S, T)` violating `ε`-cut-regularity, the fiber sum increases by
`> ε^2 |P||Q|`. -/
lemma cellSq_witness_fibers {V β δ : Type*} [DecidableEq V]
    [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (G : SimpleGraph V) {ε : ℝ} {P Q S T : Finset V}
    (f : V → β) (g : V → δ) (pS : β → Bool) (pT : δ → Bool)
    (hε : 0 < ε) (hS : S ⊆ P) (hT : T ⊆ Q)
    (hfS : ∀ x ∈ P, pS (f x) = decide (x ∈ S))
    (hgT : ∀ y ∈ Q, pT (g y) = decide (y ∈ T))
    (hbad : ε * ((P.card : ℝ) * (Q.card : ℝ)) <
      |(bipEdges G S T : ℝ) -
        ((bipEdges G P Q : ℝ) / ((P.card : ℝ) * (Q.card : ℝ))) *
          ((S.card : ℝ) * (T.card : ℝ))|) :
    cellSq G P Q + ε ^ 2 * ((P.card : ℝ) * (Q.card : ℝ)) <
      ∑ u : β, ∑ v : δ,
        cellSq G (P.filter (fun x => f x = u)) (Q.filter (fun y => g y = v)) := by
  -- First split P by Bool (x ∈ S) and Q by Bool (y ∈ T), then refine each Bool class by (f, g)!
  let subP : Bool → Finset V := fun b => if b then S else P \ S
  let subQ : Bool → Finset V := fun b => if b then T else Q \ T
  have hsubP_filter : ∀ (b : Bool) (u : β),
      (subP b).filter (fun x => f x = u) =
        if pS u = b then P.filter (fun x => f x = u) else ∅ := by
    intro b u
    ext x
    by_cases hpu : pS u = b
    · simp only [hpu, ↓reduceIte]
      simp only [subP, Finset.mem_filter]
      constructor
      · rintro ⟨hx, rfl⟩
        cases b <;> simp at hx ⊢
        · exact hx.1
        · exact hS hx
      · rintro ⟨hxP, rfl⟩
        have hdec := hfS x hxP
        rw [hpu] at hdec
        cases b
        · exact ⟨Finset.mem_sdiff.mpr ⟨hxP, of_decide_eq_false hdec.symm⟩, rfl⟩
        · exact ⟨of_decide_eq_true hdec.symm, rfl⟩
    · simp only [hpu, ↓reduceIte]
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro hx hfu
      apply hpu
      have hPx : x ∈ P := by
        cases b <;> dsimp [subP] at hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hS hx
      have hdec := hfS x hPx
      rw [hfu] at hdec
      rw [hdec]
      cases b <;> dsimp [subP] at hx
      · exact decide_eq_false (Finset.mem_sdiff.mp hx).2
      · exact decide_eq_true hx
  have hsubQ_filter : ∀ (b : Bool) (v : δ),
      (subQ b).filter (fun y => g y = v) =
        if pT v = b then Q.filter (fun y => g y = v) else ∅ := by
    intro b v
    ext y
    by_cases hpv : pT v = b
    · simp only [hpv, ↓reduceIte]
      simp only [subQ, Finset.mem_filter]
      constructor
      · rintro ⟨hy, rfl⟩
        cases b <;> simp at hy ⊢
        · exact hy.1
        · exact hT hy
      · rintro ⟨hyQ, rfl⟩
        have hdec := hgT y hyQ
        rw [hpv] at hdec
        cases b
        · exact ⟨Finset.mem_sdiff.mpr ⟨hyQ, of_decide_eq_false hdec.symm⟩, rfl⟩
        · exact ⟨of_decide_eq_true hdec.symm, rfl⟩
    · simp only [hpv, ↓reduceIte]
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro hy hgv
      apply hpv
      have hQy : y ∈ Q := by
        cases b <;> dsimp [subQ] at hy
        · exact (Finset.mem_sdiff.mp hy).1
        · exact hT hy
      have hdec := hgT y hQy
      rw [hgv] at hdec
      rw [hdec]
      cases b <;> dsimp [subQ] at hy
      · exact decide_eq_false (Finset.mem_sdiff.mp hy).2
      · exact decide_eq_true hy
  have hcell_empty_L : ∀ X : Finset V, cellSq G ∅ X = 0 := by
    intro X; unfold cellSq; simp
  have hcell_empty_R : ∀ X : Finset V, cellSq G X ∅ = 0 := by
    intro X; unfold cellSq; simp
  have hbool_univ : (Finset.univ : Finset Bool) = {true, false} := by
    ext b; cases b <;> simp
  have hsum_bool : ∀ w : Bool → ℝ, (∑ b : Bool, w b) = w true + w false := by
    intro w; rw [hbool_univ, Finset.sum_pair (by decide)]
  have h4_le_fib : cellSq G S T + cellSq G S (Q \ T) +
      cellSq G (P \ S) T + cellSq G (P \ S) (Q \ T) ≤
      ∑ u : β, ∑ v : δ,
        cellSq G (P.filter (fun x => f x = u)) (Q.filter (fun y => g y = v)) := by
    have h4_sum : cellSq G S T + cellSq G S (Q \ T) +
        cellSq G (P \ S) T + cellSq G (P \ S) (Q \ T) =
        ∑ b1 : Bool, ∑ b2 : Bool, cellSq G (subP b1) (subQ b2) := by
      simp_rw [hsum_bool]
      dsimp [subP, subQ]
      ring
    rw [h4_sum]
    calc
      (∑ b1 : Bool, ∑ b2 : Bool, cellSq G (subP b1) (subQ b2))
        ≤ ∑ b1 : Bool, ∑ b2 : Bool, ∑ u : β, ∑ v : δ,
            cellSq G ((subP b1).filter (fun x => f x = u)) ((subQ b2).filter (fun y => g y = v)) := by
          refine Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
          exact cellSq_le_sum_fibers G (subP b1) (subQ b2) f g
      _ = ∑ u : β, ∑ v : δ, ∑ b1 : Bool, ∑ b2 : Bool,
            cellSq G ((subP b1).filter (fun x => f x = u)) ((subQ b2).filter (fun y => g y = v)) := by
          simp_rw [hsum_bool, ← Finset.sum_add_distrib]
      _ = ∑ u : β, ∑ v : δ,
            cellSq G (P.filter (fun x => f x = u)) (Q.filter (fun y => g y = v)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp_rw [hsum_bool, hsubP_filter, hsubQ_filter]
          cases pS u <;> cases pT v <;> simp [hcell_empty_L, hcell_empty_R]
  exact lt_of_lt_of_le (cellSq_witness_increment G hε hS hT hbad) h4_le_fib

/-- Tower partition size recursion `M_0 = 1`, `M_{r+1} = M_r * 2^{2 M_r}` (Astra R3 Step 1). -/
def towerSize : ℕ → ℕ
  | 0 => 1
  | r + 1 => towerSize r * 2 ^ (2 * towerSize r)

lemma towerSize_pos (r : ℕ) : 0 < towerSize r := by
  induction r with
  | zero => decide
  | succ r ih =>
    unfold towerSize
    exact Nat.mul_pos ih (Nat.pow_pos (by decide))

/-- Partition fiber `W ∩ c⁻¹(i)`. -/
def partCell {V : Type*} (W : Finset V) {M : ℕ} (c : V → Fin M) (i : Fin M) : Finset V :=
  W.filter (fun x => c x = i)

/-- Fractional `L^2` bipartite partition energy `∈ [0, 1]`. -/
noncomputable def bipEnergy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (W₁ W₂ : Finset V) {M : ℕ} (c₁ c₂ : V → Fin M) : ℝ :=
  (1 / ((W₁.card : ℝ) * (W₂.card : ℝ))) *
    ∑ i : Fin M, ∑ j : Fin M, cellSq G (partCell W₁ c₁ i) (partCell W₂ c₂ j)

/-- Fractional measure of non-`ε`-cut-regular cell pairs between `(W₁, c₁)` and `(W₂, c₂)`. -/
noncomputable def badPairFrac {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ε : ℝ) (W₁ W₂ : Finset V) {M : ℕ} (c₁ c₂ : V → Fin M) : ℝ :=
  (1 / ((W₁.card : ℝ) * (W₂.card : ℝ))) *
    ∑ i : Fin M, ∑ j : Fin M,
      if IsCutRegular G ε (partCell W₁ c₁ i) (partCell W₂ c₂ j) then 0
      else ((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ)

lemma bipEnergy_le_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (W₁ W₂ : Finset V) {M : ℕ} (c₁ c₂ : V → Fin M)
    (hW₁ : 0 < W₁.card) (hW₂ : 0 < W₂.card) :
    bipEnergy G W₁ W₂ c₁ c₂ ≤ 1 := by
  unfold bipEnergy
  have hw_pos : 0 < (W₁.card : ℝ) * (W₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hW₁) (Nat.cast_pos.mpr hW₂)
  have hsum1 : (∑ i : Fin M, ((partCell W₁ c₁ i).card : ℝ)) = (W₁.card : ℝ) := by
    have hnat : (∑ i : Fin M, (partCell W₁ c₁ i).card) = W₁.card := by
      calc
        (∑ i : Fin M, (partCell W₁ c₁ i).card)
          = ∑ i : Fin M, ∑ x ∈ W₁, (if c₁ x = i then 1 else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
        _ = ∑ x ∈ W₁, ∑ i : Fin M, (if c₁ x = i then 1 else 0) := Finset.sum_comm
        _ = ∑ _x ∈ W₁, 1 := Finset.sum_congr rfl fun x _ => by simp
        _ = W₁.card := by simp
    exact_mod_cast hnat
  have hsum2 : (∑ j : Fin M, ((partCell W₂ c₂ j).card : ℝ)) = (W₂.card : ℝ) := by
    have hnat : (∑ j : Fin M, (partCell W₂ c₂ j).card) = W₂.card := by
      calc
        (∑ j : Fin M, (partCell W₂ c₂ j).card)
          = ∑ j : Fin M, ∑ y ∈ W₂, (if c₂ y = j then 1 else 0) :=
              Finset.sum_congr rfl fun j _ => Finset.card_filter _ _
        _ = ∑ y ∈ W₂, ∑ j : Fin M, (if c₂ y = j then 1 else 0) := Finset.sum_comm
        _ = ∑ _y ∈ W₂, 1 := Finset.sum_congr rfl fun y _ => by simp
        _ = W₂.card := by simp
    exact_mod_cast hnat
  have hle : (∑ i : Fin M, ∑ j : Fin M, cellSq G (partCell W₁ c₁ i) (partCell W₂ c₂ j)) ≤
      (W₁.card : ℝ) * (W₂.card : ℝ) := by
    calc
      (∑ i : Fin M, ∑ j : Fin M, cellSq G (partCell W₁ c₁ i) (partCell W₂ c₂ j))
        ≤ ∑ i : Fin M, ∑ j : Fin M,
            ((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact cellSq_le_area G _ _
      _ = (∑ i : Fin M, ((partCell W₁ c₁ i).card : ℝ)) *
            (∑ j : Fin M, ((partCell W₂ c₂ j).card : ℝ)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (W₁.card : ℝ) * (W₂.card : ℝ) := by rw [hsum1, hsum2]
  rw [one_div, inv_mul_le_iff₀ hw_pos, mul_one]
  exact hle

/-- Single-pair energy gain under any refinement `(c₁, f₁)` and `(c₂, f₂)` that captures
witnesses for every non-`ε`-cut-regular cell pair `(i, j)`. -/
lemma bipEnergy_refinement_gain {V β₁ β₂ : Type*} [DecidableEq V]
    [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (G : SimpleGraph V) {ε : ℝ} (hε : 0 < ε)
    (W₁ W₂ : Finset V) (hW₁ : 0 < W₁.card) (hW₂ : 0 < W₂.card)
    {M M' : ℕ} (c₁ c₂ : V → Fin M)
    (f₁ : V → β₁) (f₂ : V → β₂)
    (eqv₁ : (Fin M × β₁) ≃ Fin M') (eqv₂ : (Fin M × β₂) ≃ Fin M')
    (hcapt : ∀ i j : Fin M, ¬ IsCutRegular G ε (partCell W₁ c₁ i) (partCell W₂ c₂ j) →
      ∃ (S T : Finset V) (pS : β₁ → Bool) (pT : β₂ → Bool),
        S ⊆ partCell W₁ c₁ i ∧ T ⊆ partCell W₂ c₂ j ∧
        (∀ x ∈ partCell W₁ c₁ i, pS (f₁ x) = decide (x ∈ S)) ∧
        (∀ y ∈ partCell W₂ c₂ j, pT (f₂ y) = decide (y ∈ T)) ∧
        ε * (((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ)) <
          |(bipEdges G S T : ℝ) -
            ((bipEdges G (partCell W₁ c₁ i) (partCell W₂ c₂ j) : ℝ) /
              (((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ))) *
              ((S.card : ℝ) * (T.card : ℝ))|) :
    bipEnergy G W₁ W₂ c₁ c₂ + ε ^ 2 * badPairFrac G ε W₁ W₂ c₁ c₂ ≤
      bipEnergy G W₁ W₂ (fun x => eqv₁ (c₁ x, f₁ x)) (fun y => eqv₂ (c₂ y, f₂ y)) := by
  let c₁' : V → Fin M' := fun x => eqv₁ (c₁ x, f₁ x)
  let c₂' : V → Fin M' := fun y => eqv₂ (c₂ y, f₂ y)
  have hw_pos : 0 < (W₁.card : ℝ) * (W₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hW₁) (Nat.cast_pos.mpr hW₂)
  -- Reindex Fin M' sums back along eqv₁, eqv₂ to Fin M × β₁ and Fin M × β₂
  have hreindex : (∑ u' : Fin M', ∑ v' : Fin M', cellSq G (partCell W₁ c₁' u') (partCell W₂ c₂' v')) =
      ∑ i : Fin M, ∑ j : Fin M, ∑ u : β₁, ∑ v : β₂,
        cellSq G ((partCell W₁ c₁ i).filter (fun x => f₁ x = u))
                 ((partCell W₂ c₂ j).filter (fun y => f₂ y = v)) := by
    have h1 : (∑ u' : Fin M', ∑ v' : Fin M', cellSq G (partCell W₁ c₁' u') (partCell W₂ c₂' v')) =
        ∑ p1 : Fin M × β₁, ∑ p2 : Fin M × β₂,
          cellSq G (partCell W₁ c₁' (eqv₁ p1)) (partCell W₂ c₂' (eqv₂ p2)) := by
      rw [← Equiv.sum_comp eqv₁]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [← Equiv.sum_comp eqv₂]
    rw [h1]
    have hcell1 : ∀ (i : Fin M) (u : β₁),
        partCell W₁ c₁' (eqv₁ (i, u)) = (partCell W₁ c₁ i).filter (fun x => f₁ x = u) := by
      intro i u; ext x
      simp only [partCell, c₁', Finset.mem_filter, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      tauto
    have hcell2 : ∀ (j : Fin M) (v : β₂),
        partCell W₂ c₂' (eqv₂ (j, v)) = (partCell W₂ c₂ j).filter (fun y => f₂ y = v) := by
      intro j v; ext y
      simp only [partCell, c₂', Finset.mem_filter, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      tauto
    simp_rw [Fintype.sum_prod_type, hcell1, hcell2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  unfold bipEnergy badPairFrac
  change (1 / ((W₁.card : ℝ) * (W₂.card : ℝ))) * _ +
      ε ^ 2 * ((1 / ((W₁.card : ℝ) * (W₂.card : ℝ))) * _) ≤
    (1 / ((W₁.card : ℝ) * (W₂.card : ℝ))) *
      (∑ u' : Fin M', ∑ v' : Fin M', cellSq G (partCell W₁ c₁' u') (partCell W₂ c₂' v'))
  rw [hreindex]
  have hcell_each : ∀ i j : Fin M,
      cellSq G (partCell W₁ c₁ i) (partCell W₂ c₂ j) +
        ε ^ 2 * (if IsCutRegular G ε (partCell W₁ c₁ i) (partCell W₂ c₂ j) then 0
          else ((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ)) ≤
      ∑ u : β₁, ∑ v : β₂,
        cellSq G ((partCell W₁ c₁ i).filter (fun x => f₁ x = u))
                 ((partCell W₂ c₂ j).filter (fun y => f₂ y = v)) := by
    intro i j
    by_cases hreg : IsCutRegular G ε (partCell W₁ c₁ i) (partCell W₂ c₂ j)
    · simp only [hreg, ↓reduceIte, mul_zero, add_zero]
      exact cellSq_le_sum_fibers G _ _ f₁ f₂
    · simp only [hreg, ↓reduceIte]
      rcases hcapt i j hreg with ⟨S, T, pS, pT, hS, hT, hfS, hgT, hbad⟩
      exact le_of_lt (cellSq_witness_fibers G f₁ f₂ pS pT hε hS hT hfS hgT hbad)
  have hsum_le : (∑ i : Fin M, ∑ j : Fin M, cellSq G (partCell W₁ c₁ i) (partCell W₂ c₂ j)) +
      ε ^ 2 * (∑ i : Fin M, ∑ j : Fin M,
        if IsCutRegular G ε (partCell W₁ c₁ i) (partCell W₂ c₂ j) then 0
        else ((partCell W₁ c₁ i).card : ℝ) * ((partCell W₂ c₂ j).card : ℝ)) ≤
      ∑ i : Fin M, ∑ j : Fin M, ∑ u : β₁, ∑ v : β₂,
        cellSq G ((partCell W₁ c₁ i).filter (fun x => f₁ x = u))
                 ((partCell W₂ c₂ j).filter (fun y => f₂ y = v)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell_each i j
  have hinv_nn : 0 ≤ 1 / ((W₁.card : ℝ) * (W₂.card : ℝ)) := le_of_lt (div_pos one_pos hw_pos)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_nn
  linarith

/-- One simultaneous Venn refinement step on `(V₀, V₁, V₂)` (`M ↦ M * 2^{2 M}`):
increases total energy `J₀₁ + J₀₂ + J₁₂` by at least `ε^2` times the total bad-pair fraction. -/
lemma simultaneous_venn_step {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {ε : ℝ} (hε : 0 < ε)
    (V₀ V₁ V₂ : Finset V) (hV₀ : 0 < V₀.card) (hV₁ : 0 < V₁.card) (hV₂ : 0 < V₂.card)
    {M : ℕ} (c₀ c₁ c₂ : V → Fin M) :
    ∃ (c₀' c₁' c₂' : V → Fin (M * 2 ^ (2 * M))),
      (bipEnergy G V₀ V₁ c₀ c₁ + bipEnergy G V₀ V₂ c₀ c₂ + bipEnergy G V₁ V₂ c₁ c₂) +
        ε ^ 2 * (badPairFrac G ε V₀ V₁ c₀ c₁ + badPairFrac G ε V₀ V₂ c₀ c₂ +
          badPairFrac G ε V₁ V₂ c₁ c₂) ≤
      (bipEnergy G V₀ V₁ c₀' c₁' + bipEnergy G V₀ V₂ c₀' c₂' + bipEnergy G V₁ V₂ c₁' c₂') := by
  -- Witness extractor for any pair (P, Q)
  have hwit : ∀ (P Q : Finset V), ¬ IsCutRegular G ε P Q →
      ∃ S T : Finset V, S ⊆ P ∧ T ⊆ Q ∧
        ε * ((P.card : ℝ) * (Q.card : ℝ)) <
          |(bipEdges G S T : ℝ) -
            ((bipEdges G P Q : ℝ) / ((P.card : ℝ) * (Q.card : ℝ))) *
              ((S.card : ℝ) * (T.card : ℝ))| := by
    intro P Q hnot
    unfold IsCutRegular at hnot
    by_contra hno
    apply hnot
    intro S hS T hT
    by_contra hgt
    exact hno ⟨S, T, hS, hT, lt_of_not_ge hgt⟩
  let witS (W₁ W₂ : Finset V) (ca cb : V → Fin M) (i j : Fin M) : Finset V :=
    if h : ¬ IsCutRegular G ε (partCell W₁ ca i) (partCell W₂ cb j)
    then Classical.choose (hwit _ _ h) else ∅
  let witT (W₁ W₂ : Finset V) (ca cb : V → Fin M) (i j : Fin M) : Finset V :=
    if h : ¬ IsCutRegular G ε (partCell W₁ ca i) (partCell W₂ cb j)
    then Classical.choose (Classical.choose_spec (hwit _ _ h)) else ∅
  have hwit_spec : ∀ (W₁ W₂ : Finset V) (ca cb : V → Fin M) (i j : Fin M)
      (h : ¬ IsCutRegular G ε (partCell W₁ ca i) (partCell W₂ cb j)),
      witS W₁ W₂ ca cb i j ⊆ partCell W₁ ca i ∧
      witT W₁ W₂ ca cb i j ⊆ partCell W₂ cb j ∧
      ε * (((partCell W₁ ca i).card : ℝ) * ((partCell W₂ cb j).card : ℝ)) <
        |(bipEdges G (witS W₁ W₂ ca cb i j) (witT W₁ W₂ ca cb i j) : ℝ) -
          ((bipEdges G (partCell W₁ ca i) (partCell W₂ cb j) : ℝ) /
            (((partCell W₁ ca i).card : ℝ) * ((partCell W₂ cb j).card : ℝ))) *
            (((witS W₁ W₂ ca cb i j).card : ℝ) * ((witT W₁ W₂ ca cb i j).card : ℝ))| := by
    intro W₁ W₂ ca cb i j h
    dsimp [witS, witT]
    simp only [h]
    exact Classical.choose_spec (Classical.choose_spec (hwit _ _ h))
  let Beta := (Fin M → Bool) × (Fin M → Bool)
  have hcard_eq : Fintype.card (Fin M × Beta) = Fintype.card (Fin (M * 2 ^ (2 * M))) := by
    dsimp [Beta]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    rw [two_mul, pow_add]
  let eqv : (Fin M × Beta) ≃ Fin (M * 2 ^ (2 * M)) := Fintype.equivOfCardEq hcard_eq
  let f₀ : V → Beta := fun x =>
    (fun j => decide (x ∈ witS V₀ V₁ c₀ c₁ (c₀ x) j),
     fun k => decide (x ∈ witS V₀ V₂ c₀ c₂ (c₀ x) k))
  let f₁ : V → Beta := fun y =>
    (fun i => decide (y ∈ witT V₀ V₁ c₀ c₁ i (c₁ y)),
     fun k => decide (y ∈ witS V₁ V₂ c₁ c₂ (c₁ y) k))
  let f₂ : V → Beta := fun z =>
    (fun i => decide (z ∈ witT V₀ V₂ c₀ c₂ i (c₂ z)),
     fun j => decide (z ∈ witT V₁ V₂ c₁ c₂ j (c₂ z)))
  refine ⟨fun x => eqv (c₀ x, f₀ x), fun y => eqv (c₁ y, f₁ y), fun z => eqv (c₂ z, f₂ z), ?_⟩
  have hg01 := bipEnergy_refinement_gain G hε V₀ V₁ hV₀ hV₁ c₀ c₁ f₀ f₁ eqv eqv
    (fun i j h => by
      rcases hwit_spec V₀ V₁ c₀ c₁ i j h with ⟨hS, hT, hb⟩
      refine ⟨witS V₀ V₁ c₀ c₁ i j, witT V₀ V₁ c₀ c₁ i j,
        (fun b => b.1 j), (fun b => b.1 i), hS, hT, ?_, ?_, hb⟩
      · intro x hx; have hx_c : c₀ x = i := (Finset.mem_filter.mp hx).2; dsimp [f₀]; rw [hx_c]
      · intro y hy; have hy_c : c₁ y = j := (Finset.mem_filter.mp hy).2; dsimp [f₁]; rw [hy_c])
  have hg02 := bipEnergy_refinement_gain G hε V₀ V₂ hV₀ hV₂ c₀ c₂ f₀ f₂ eqv eqv
    (fun i k h => by
      rcases hwit_spec V₀ V₂ c₀ c₂ i k h with ⟨hS, hT, hb⟩
      refine ⟨witS V₀ V₂ c₀ c₂ i k, witT V₀ V₂ c₀ c₂ i k,
        (fun b => b.2 k), (fun b => b.1 i), hS, hT, ?_, ?_, hb⟩
      · intro x hx; have hx_c : c₀ x = i := (Finset.mem_filter.mp hx).2; dsimp [f₀]; rw [hx_c]
      · intro z hz; have hz_c : c₂ z = k := (Finset.mem_filter.mp hz).2; dsimp [f₂]; rw [hz_c])
  have hg12 := bipEnergy_refinement_gain G hε V₁ V₂ hV₁ hV₂ c₁ c₂ f₁ f₂ eqv eqv
    (fun j k h => by
      rcases hwit_spec V₁ V₂ c₁ c₂ j k h with ⟨hS, hT, hb⟩
      refine ⟨witS V₁ V₂ c₁ c₂ j k, witT V₁ V₂ c₁ c₂ j k,
        (fun b => b.2 k), (fun b => b.2 j), hS, hT, ?_, ?_, hb⟩
      · intro y hy; have hy_c : c₁ y = j := (Finset.mem_filter.mp hy).2; dsimp [f₁]; rw [hy_c]
      · intro z hz; have hz_c : c₂ z = k := (Finset.mem_filter.mp hz).2; dsimp [f₂]; rw [hz_c])
  linarith

/-- **Step 1b (Cut-Norm Regularized Cell Triple Extraction)**:
given `(V₀, V₁, V₂)` with `0 < |V_u|` and `triCount G V₀ V₁ V₂ ≥ a |V₀||V₁||V₂|` (`a ∈ (0, 1]`),
setting `ε = a / 24` and `M_max = towerSize (⌊3 / ε^3⌋ + 1)`, there exist subsets
`A₀ ⊆ V₀, B₀ ⊆ V₁, C₀ ⊆ V₂` with `|A₀| ≥ (a / (24 M_max)) |V₀|` (and analogously for `B₀, C₀`),
all three pairs `ε`-cut-regular, and `triCount G A₀ B₀ C₀ ≥ (a / 2) |A₀||B₀||C₀|`. -/
lemma exists_cut_regular_triple {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {a : ℝ} (ha0 : 0 < a) (_ha1 : a ≤ 1)
    (V₀ V₁ V₂ : Finset V) (hV₀ : 0 < V₀.card) (hV₁ : 0 < V₁.card) (hV₂ : 0 < V₂.card)
    (htri : a * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤
      (triCount G V₀ V₁ V₂ : ℝ)) :
    let ε := a / 24
    let K_max := Nat.floor (3 / ε ^ 3) + 1
    let M_max := towerSize K_max
    ∃ A₀ ⊆ V₀, ∃ B₀ ⊆ V₁, ∃ C₀ ⊆ V₂,
      (a / (24 * (M_max : ℝ))) * (V₀.card : ℝ) ≤ (A₀.card : ℝ) ∧
      (a / (24 * (M_max : ℝ))) * (V₁.card : ℝ) ≤ (B₀.card : ℝ) ∧
      (a / (24 * (M_max : ℝ))) * (V₂.card : ℝ) ≤ (C₀.card : ℝ) ∧
      IsCutRegular G ε A₀ B₀ ∧ IsCutRegular G ε A₀ C₀ ∧ IsCutRegular G ε B₀ C₀ ∧
      (a / 2) * ((A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ)) ≤
        (triCount G A₀ B₀ C₀ : ℝ) := by
  let ε : ℝ := a / 24
  have hε : 0 < ε := by dsimp [ε]; linarith
  let K_max : ℕ := Nat.floor (3 / ε ^ 3) + 1
  -- Build trajectory of partitions (c₀ r, c₁ r, c₂ r) for r : ℕ
  let Traj : ∀ r : ℕ, (V → Fin (towerSize r)) × (V → Fin (towerSize r)) × (V → Fin (towerSize r)) :=
    fun r => Nat.rec
      (motive := fun k => (V → Fin (towerSize k)) × (V → Fin (towerSize k)) × (V → Fin (towerSize k)))
      ((fun _ => ⟨0, towerSize_pos 0⟩), (fun _ => ⟨0, towerSize_pos 0⟩), (fun _ => ⟨0, towerSize_pos 0⟩))
      (fun k st =>
        let step_ex := simultaneous_venn_step G hε V₀ V₁ V₂ hV₀ hV₁ hV₂ st.1 st.2.1 st.2.2
        let c0' := Classical.choose step_ex
        let c1' := Classical.choose (Classical.choose_spec step_ex)
        let c2' := Classical.choose (Classical.choose_spec (Classical.choose_spec step_ex))
        (c0', c1', c2'))
      r
  let energyAt (r : ℕ) : ℝ :=
    bipEnergy G V₀ V₁ (Traj r).1 (Traj r).2.1 +
    bipEnergy G V₀ V₂ (Traj r).1 (Traj r).2.2 +
    bipEnergy G V₁ V₂ (Traj r).2.1 (Traj r).2.2
  let badAt (r : ℕ) : ℝ :=
    badPairFrac G ε V₀ V₁ (Traj r).1 (Traj r).2.1 +
    badPairFrac G ε V₀ V₂ (Traj r).1 (Traj r).2.2 +
    badPairFrac G ε V₁ V₂ (Traj r).2.1 (Traj r).2.2
  have hstep_gain : ∀ r : ℕ, energyAt r + ε ^ 2 * badAt r ≤ energyAt (r + 1) := by
    intro r
    dsimp [energyAt, badAt, Traj]
    let st := Traj r
    let step_ex := simultaneous_venn_step G hε V₀ V₁ V₂ hV₀ hV₁ hV₂ st.1 st.2.1 st.2.2
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec step_ex))
  -- There exists r < K_max with badAt r ≤ ε!
  have hex_r : ∃ r : ℕ, r < K_max ∧ badAt r ≤ ε := by
    by_contra hno
    have hall : ∀ r : ℕ, r < K_max → ε < badAt r :=
      fun r hr => lt_of_not_ge fun hle => hno ⟨r, hr, hle⟩
    have hrec : ∀ r : ℕ, r ≤ K_max → (r : ℝ) * ε ^ 3 ≤ energyAt r := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Nat.cast_zero, zero_mul]
        dsimp [energyAt]
        unfold bipEnergy cellSq
        positivity
      | succ r ih =>
        intro hr
        have hprev := ih (Nat.le_of_succ_le hr)
        have hbad_gt : ε < badAt r := hall r (Nat.lt_of_succ_le hr)
        have hgain := hstep_gain r
        have hε3 : ε ^ 3 < ε ^ 2 * badAt r := by
          have : ε ^ 3 = ε ^ 2 * ε := by ring
          rw [this]
          exact mul_lt_mul_of_pos_left hbad_gt (sq_pos_of_pos hε)
        push_cast
        linarith
    have hK := hrec K_max (le_refl K_max)
    have he_ub : energyAt K_max ≤ 3 := by
      dsimp [energyAt]
      linarith [bipEnergy_le_one G V₀ V₁ (Traj K_max).1 (Traj K_max).2.1 hV₀ hV₁,
                bipEnergy_le_one G V₀ V₂ (Traj K_max).1 (Traj K_max).2.2 hV₀ hV₂,
                bipEnergy_le_one G V₁ V₂ (Traj K_max).2.1 (Traj K_max).2.2 hV₁ hV₂]
    have hK_gt : 3 / ε ^ 3 < (K_max : ℝ) := by
      dsimp [K_max]
      push_cast
      exact Nat.lt_floor_add_one (3 / ε ^ 3)
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε 3
    have hK_mul : 3 < (K_max : ℝ) * ε ^ 3 := by
      have hm := mul_lt_mul_of_pos_right hK_gt hε3_pos
      rwa [div_mul_cancel₀ 3 (ne_of_gt hε3_pos)] at hm
    linarith
  rcases hex_r with ⟨r, hr_lt, hbad_r⟩
  let M := towerSize r
  have hM_le_max : M ≤ towerSize K_max := by
    have hmono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → towerSize k₁ ≤ towerSize k₂ := by
      intro k₁ k₂ hle
      induction hle with
      | refl => exact le_refl _
      | @step m _ ih =>
        refine le_trans ih ?_
        rw [towerSize]
        exact Nat.le_mul_of_pos_right (towerSize m) (Nat.pow_pos (by decide : 0 < 2))
    exact hmono r K_max (Nat.le_of_lt hr_lt)
  let c₀ := (Traj r).1
  let c₁ := (Traj r).2.1
  let c₂ := (Traj r).2.2
  -- Extract a good, large cell triple (i, j, k) : Fin M × Fin M × Fin M!
  let P : Fin M → Finset V := partCell V₀ c₀
  let Q : Fin M → Finset V := partCell V₁ c₁
  let R_cell : Fin M → Finset V := partCell V₂ c₂
  let M_max := towerSize K_max
  have hM_pos : 0 < M := towerSize_pos r
  have hMmax_pos : 0 < M_max := towerSize_pos K_max
  let thr : ℝ := a / (24 * (M : ℝ))
  let isGood (t : Fin M × Fin M × Fin M) : Prop :=
    thr * (V₀.card : ℝ) ≤ ((P t.1).card : ℝ) ∧
    thr * (V₁.card : ℝ) ≤ ((Q t.2.1).card : ℝ) ∧
    thr * (V₂.card : ℝ) ≤ ((R_cell t.2.2).card : ℝ) ∧
    IsCutRegular G ε (P t.1) (Q t.2.1) ∧
    IsCutRegular G ε (P t.1) (R_cell t.2.2) ∧
    IsCutRegular G ε (Q t.2.1) (R_cell t.2.2)
  -- Sum of |P i|, |Q j|, |R k| equals |V₀|, |V₁|, |V₂|
  have hsum_part : ∀ (W : Finset V) (c : V → Fin M),
      (∑ idx : Fin M, ((partCell W c idx).card : ℝ)) = (W.card : ℝ) := by
    intro W c
    have hnat : (∑ idx : Fin M, (partCell W c idx).card) = W.card := by
      calc
        (∑ idx : Fin M, (partCell W c idx).card)
          = ∑ idx : Fin M, ∑ x ∈ W, (if c x = idx then 1 else 0) :=
              Finset.sum_congr rfl fun idx _ => Finset.card_filter _ _
        _ = ∑ x ∈ W, ∑ idx : Fin M, (if c x = idx then 1 else 0) := Finset.sum_comm
        _ = ∑ _x ∈ W, 1 := Finset.sum_congr rfl fun x _ => by simp
        _ = W.card := by simp
    exact_mod_cast hnat
  -- Total triangles across (V₀, V₁, V₂) split over (i, j, k)
  have hsum_tri3 : (∑ t : Fin M × Fin M × Fin M, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) =
      (triCount G V₀ V₁ V₂ : ℝ) := by
    have hnat : (∑ t : Fin M × Fin M × Fin M, triCount G (P t.1) (Q t.2.1) (R_cell t.2.2)) =
        triCount G V₀ V₁ V₂ := by
      unfold triCount
      calc
        (∑ t : Fin M × Fin M × Fin M,
            (((P t.1 ×ˢ (Q t.2.1 ×ˢ R_cell t.2.2)).filter
              (fun x => G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2)).card))
          = ∑ t : Fin M × Fin M × Fin M, ∑ x ∈ V₀ ×ˢ (V₁ ×ˢ V₂),
              (if c₀ x.1 = t.1 ∧ c₁ x.2.1 = t.2.1 ∧ c₂ x.2.2 = t.2.2 ∧
                  (G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2) then 1 else 0) := by
              refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
              rw [← Finset.card_filter]
              congr 1; ext ⟨u, v, w⟩
              simp only [P, Q, R_cell, partCell, Finset.mem_filter, Finset.mem_product]
              tauto
        _ = ∑ x ∈ V₀ ×ˢ (V₁ ×ˢ V₂), ∑ t : Fin M × Fin M × Fin M,
              (if c₀ x.1 = t.1 ∧ c₁ x.2.1 = t.2.1 ∧ c₂ x.2.2 = t.2.2 ∧
                  (G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2) then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ x ∈ V₀ ×ˢ (V₁ ×ˢ V₂),
              (if G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2 then 1 else 0) := by
              refine Finset.sum_congr rfl fun ⟨u, v, w⟩ _ => ?_
              by_cases hadj : G.Adj u v ∧ G.Adj u w ∧ G.Adj v w
              · simp only [hadj, and_true]
                have huniq : (∑ t : Fin M × Fin M × Fin M,
                    if c₀ u = t.1 ∧ c₁ v = t.2.1 ∧ c₂ w = t.2.2 then (1 : ℕ) else 0) =
                    ∑ t : Fin M × Fin M × Fin M, if (c₀ u, c₁ v, c₂ w) = t then 1 else 0 := by
                  refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
                  simp [Prod.ext_iff]
                rw [huniq]; simp
              · simp [hadj]
        _ = ((V₀ ×ˢ (V₁ ×ˢ V₂)).filter _).card := (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  -- Bound non-good triples' total volume ≤ (a / 6) |V₀||V₁||V₂|
  let vol3 (t : Fin M × Fin M × Fin M) : ℝ :=
    ((P t.1).card : ℝ) * ((Q t.2.1).card : ℝ) * ((R_cell t.2.2).card : ℝ)
  let Vprod : ℝ := (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)
  have hVprod_pos : 0 < Vprod :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hV₀) (Nat.cast_pos.mpr hV₁)) (Nat.cast_pos.mpr hV₂)
  have hsum_prod3 : ∀ (f g h : Fin M → ℝ),
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, f i * g j * h k) =
        (∑ i : Fin M, f i) * (∑ j : Fin M, g j) * (∑ k : Fin M, h k) := by
    intro f g h
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
  have hbad_vol : (∑ t ∈ (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t => ¬ isGood t),
      vol3 t) ≤ (a / 6) * Vprod := by
    have hpt : ∀ t : Fin M × Fin M × Fin M,
        (if ¬ isGood t then vol3 t else 0) ≤
          (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) +
          (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) +
          (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) +
          (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) +
          (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) +
          (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by
      intro t
      have hv_nn : 0 ≤ vol3 t := by dsimp [vol3]; positivity
      by_cases hg : isGood t
      · simp only [hg, not_true_eq_false, ↓reduceIte]
        positivity
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        dsimp [isGood] at hg
        by_cases h1 : thr * (V₀.card : ℝ) ≤ ((P t.1).card : ℝ)
        · by_cases h2 : thr * (V₁.card : ℝ) ≤ ((Q t.2.1).card : ℝ)
          · by_cases h3 : thr * (V₂.card : ℝ) ≤ ((R_cell t.2.2).card : ℝ)
            · by_cases h4 : IsCutRegular G ε (P t.1) (Q t.2.1)
              · by_cases h5 : IsCutRegular G ε (P t.1) (R_cell t.2.2)
                · have h6 : ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) :=
                    fun h6 => hg ⟨h1, h2, h3, h4, h5, h6⟩
                  simp only [h6, not_false_eq_true, ↓reduceIte]
                  have : 0 ≤ (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) +
                    (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) +
                    (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) +
                    (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) +
                    (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
                  linarith
                · simp only [h5, not_false_eq_true, ↓reduceIte]
                  have : 0 ≤ (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) +
                    (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) +
                    (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) +
                    (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) := by positivity
                  have : 0 ≤ (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
                  linarith
              · simp only [h4, not_false_eq_true, ↓reduceIte]
                have : 0 ≤ (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) +
                  (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) +
                  (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) := by positivity
                have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
                have : 0 ≤ (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
                linarith
            · have h3' : ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) := lt_of_not_ge h3
              simp only [h3', ↓reduceIte]
              have : 0 ≤ (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) +
                (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) := by positivity
              have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) := by positivity
              have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
              have : 0 ≤ (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
              linarith
          · have h2' : ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) := lt_of_not_ge h2
            simp only [h2', ↓reduceIte]
            have : 0 ≤ (if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) := by positivity
            have : 0 ≤ (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) := by positivity
            have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) := by positivity
            have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
            have : 0 ≤ (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
            linarith
        · have h1' : ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) := lt_of_not_ge h1
          simp only [h1', ↓reduceIte]
          have : 0 ≤ (if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) := by positivity
          have : 0 ≤ (if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) := by positivity
          have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) := by positivity
          have : 0 ≤ (if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
          have : 0 ≤ (if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) := by positivity
          linarith
    have hS1 : (∑ t : Fin M × Fin M × Fin M, if ((P t.1).card : ℝ) < thr * (V₀.card : ℝ) then vol3 t else 0) ≤
        (a / 24) * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      calc
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
            if ((P i).card : ℝ) < thr * (V₀.card : ℝ) then
              ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0)
          ≤ ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              (thr * (V₀.card : ℝ)) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              split_ifs with hlt
              · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hlt) (by positivity)) (by positivity)
              · dsimp [thr]; positivity
        _ = ((M : ℝ) * (thr * (V₀.card : ℝ))) * (V₁.card : ℝ) * (V₂.card : ℝ) := by
              rw [hsum_prod3 (fun _ => thr * (V₀.card : ℝ)) (fun j => ((Q j).card : ℝ)) (fun k => ((R_cell k).card : ℝ))]
              dsimp [Q, R_cell]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hsum_part V₁ c₁, hsum_part V₂ c₂]
        _ = (a / 24) * Vprod := by
              dsimp [thr, Vprod]
              have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
              field_simp
    have hS2 : (∑ t : Fin M × Fin M × Fin M, if ((Q t.2.1).card : ℝ) < thr * (V₁.card : ℝ) then vol3 t else 0) ≤
        (a / 24) * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      calc
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
            if ((Q j).card : ℝ) < thr * (V₁.card : ℝ) then
              ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0)
          ≤ ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              ((P i).card : ℝ) * (thr * (V₁.card : ℝ)) * ((R_cell k).card : ℝ) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              split_ifs with hlt
              · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)) (by positivity)
              · dsimp [thr]; positivity
        _ = (V₀.card : ℝ) * ((M : ℝ) * (thr * (V₁.card : ℝ))) * (V₂.card : ℝ) := by
              rw [hsum_prod3 (fun i => ((P i).card : ℝ)) (fun _ => thr * (V₁.card : ℝ)) (fun k => ((R_cell k).card : ℝ))]
              dsimp [P, R_cell]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hsum_part V₀ c₀, hsum_part V₂ c₂]
        _ = (a / 24) * Vprod := by
              dsimp [thr, Vprod]
              have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
              field_simp
    have hS3 : (∑ t : Fin M × Fin M × Fin M, if ((R_cell t.2.2).card : ℝ) < thr * (V₂.card : ℝ) then vol3 t else 0) ≤
        (a / 24) * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      calc
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
            if ((R_cell k).card : ℝ) < thr * (V₂.card : ℝ) then
              ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0)
          ≤ ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              ((P i).card : ℝ) * ((Q j).card : ℝ) * (thr * (V₂.card : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              split_ifs with hlt
              · exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
              · dsimp [thr]; positivity
        _ = (V₀.card : ℝ) * (V₁.card : ℝ) * ((M : ℝ) * (thr * (V₂.card : ℝ))) := by
              rw [hsum_prod3 (fun i => ((P i).card : ℝ)) (fun j => ((Q j).card : ℝ)) (fun _ => thr * (V₂.card : ℝ))]
              dsimp [P, Q]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hsum_part V₀ c₀, hsum_part V₁ c₁]
        _ = (a / 24) * Vprod := by
              dsimp [thr, Vprod]
              have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
              field_simp
    have hB01 : (∑ t : Fin M × Fin M × Fin M, if ¬ IsCutRegular G ε (P t.1) (Q t.2.1) then vol3 t else 0) =
        badPairFrac G ε V₀ V₁ c₀ c₁ * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      have hpull : ∀ i j : Fin M,
          (∑ k : Fin M, if ¬ IsCutRegular G ε (P i) (Q j) then
            ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0) =
          (if IsCutRegular G ε (P i) (Q j) then 0 else ((P i).card : ℝ) * ((Q j).card : ℝ)) *
            (V₂.card : ℝ) := by
        intro i j
        by_cases hr : IsCutRegular G ε (P i) (Q j)
        · simp [hr]
        · dsimp [R_cell]
          simp only [hr, not_false_eq_true, ↓reduceIte, ← Finset.mul_sum, hsum_part V₂ c₂]
      simp_rw [hpull, ← Finset.sum_mul]
      unfold badPairFrac
      dsimp [P, Q, Vprod]
      have hne : (V₀.card : ℝ) * (V₁.card : ℝ) ≠ 0 :=
        ne_of_gt (mul_pos (Nat.cast_pos.mpr hV₀) (Nat.cast_pos.mpr hV₁))
      field_simp; ring
    have hB02 : (∑ t : Fin M × Fin M × Fin M, if ¬ IsCutRegular G ε (P t.1) (R_cell t.2.2) then vol3 t else 0) =
        badPairFrac G ε V₀ V₂ c₀ c₂ * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      have hcomm : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
          if ¬ IsCutRegular G ε (P i) (R_cell k) then
            ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0) =
          ∑ i : Fin M, ∑ k : Fin M, ∑ j : Fin M,
            if ¬ IsCutRegular G ε (P i) (R_cell k) then
              ((P i).card : ℝ) * ((R_cell k).card : ℝ) * ((Q j).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hcomm]
      have hpull : ∀ i k : Fin M,
          (∑ j : Fin M, if ¬ IsCutRegular G ε (P i) (R_cell k) then
            ((P i).card : ℝ) * ((R_cell k).card : ℝ) * ((Q j).card : ℝ) else 0) =
          (if IsCutRegular G ε (P i) (R_cell k) then 0 else ((P i).card : ℝ) * ((R_cell k).card : ℝ)) *
            (V₁.card : ℝ) := by
        intro i k
        by_cases hr : IsCutRegular G ε (P i) (R_cell k)
        · simp [hr]
        · dsimp [Q]
          simp only [hr, not_false_eq_true, ↓reduceIte, ← Finset.mul_sum, hsum_part V₁ c₁]
      simp_rw [hpull, ← Finset.sum_mul]
      unfold badPairFrac
      dsimp [P, R_cell, Vprod]
      have hne : (V₀.card : ℝ) * (V₂.card : ℝ) ≠ 0 :=
        ne_of_gt (mul_pos (Nat.cast_pos.mpr hV₀) (Nat.cast_pos.mpr hV₂))
      field_simp; ring
    have hB12 : (∑ t : Fin M × Fin M × Fin M, if ¬ IsCutRegular G ε (Q t.2.1) (R_cell t.2.2) then vol3 t else 0) =
        badPairFrac G ε V₁ V₂ c₁ c₂ * Vprod := by
      simp_rw [Fintype.sum_prod_type, vol3]
      rw [Finset.sum_comm]
      have hcomm : (∑ j : Fin M, ∑ i : Fin M, ∑ k : Fin M,
          if ¬ IsCutRegular G ε (Q j) (R_cell k) then
            ((P i).card : ℝ) * ((Q j).card : ℝ) * ((R_cell k).card : ℝ) else 0) =
          ∑ j : Fin M, ∑ k : Fin M, ∑ i : Fin M,
            if ¬ IsCutRegular G ε (Q j) (R_cell k) then
              ((Q j).card : ℝ) * ((R_cell k).card : ℝ) * ((P i).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hcomm]
      have hpull : ∀ j k : Fin M,
          (∑ i : Fin M, if ¬ IsCutRegular G ε (Q j) (R_cell k) then
            ((Q j).card : ℝ) * ((R_cell k).card : ℝ) * ((P i).card : ℝ) else 0) =
          (if IsCutRegular G ε (Q j) (R_cell k) then 0 else ((Q j).card : ℝ) * ((R_cell k).card : ℝ)) *
            (V₀.card : ℝ) := by
        intro j k
        by_cases hr : IsCutRegular G ε (Q j) (R_cell k)
        · simp [hr]
        · dsimp [P]
          simp only [hr, not_false_eq_true, ↓reduceIte, ← Finset.mul_sum, hsum_part V₀ c₀]
      simp_rw [hpull, ← Finset.sum_mul]
      unfold badPairFrac
      dsimp [Q, R_cell, Vprod]
      have hne : (V₁.card : ℝ) * (V₂.card : ℝ) ≠ 0 :=
        ne_of_gt (mul_pos (Nat.cast_pos.mpr hV₁) (Nat.cast_pos.mpr hV₂))
      field_simp; ring
    rw [Finset.sum_filter]
    have hsum6 := Finset.sum_le_sum (s := Finset.univ) fun t _ => hpt t
    simp_rw [Finset.sum_add_distrib] at hsum6
    rw [hB01, hB02, hB12] at hsum6
    have hbad_prod : (badPairFrac G ε V₀ V₁ c₀ c₁ + badPairFrac G ε V₀ V₂ c₀ c₂ +
        badPairFrac G ε V₁ V₂ c₁ c₂) * Vprod ≤ (a / 24) * Vprod := by
      have hr : badAt r ≤ a / 24 := hbad_r
      dsimp [badAt, c₀, c₁, c₂] at hr
      exact mul_le_mul_of_nonneg_right hr (le_of_lt hVprod_pos)
    linarith
  -- Good triples carry > (5a/6) Vprod ≥ (a/2) * ∑_{good} vol3
  let goodSet := (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter isGood
  let badSet := (Finset.univ : Finset (Fin M × Fin M × Fin M)).filter (fun t => ¬ isGood t)
  have htri_le_vol : ∀ t : Fin M × Fin M × Fin M,
      (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ) ≤ vol3 t := by
    intro t
    unfold triCount
    have h1 := Finset.card_filter_le ((P t.1) ×ˢ ((Q t.2.1) ×ˢ (R_cell t.2.2)))
      (fun x => G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2)
    rw [Finset.card_product, Finset.card_product, ← Nat.mul_assoc] at h1
    dsimp [vol3]
    exact_mod_cast h1
  have hgood_tri_lb : (5 * a / 6) * Vprod ≤
      ∑ t ∈ goodSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ) := by
    have hsplit : (∑ t : Fin M × Fin M × Fin M, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) =
        (∑ t ∈ goodSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) +
        (∑ t ∈ badSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ isGood _).symm
    have hbad_tri : (∑ t ∈ badSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) ≤
        (a / 6) * Vprod :=
      le_trans (Finset.sum_le_sum fun t _ => htri_le_vol t) hbad_vol
    rw [hsum_tri3] at hsplit
    dsimp [Vprod] at hsplit hbad_tri
    linarith
  have hgood_vol_ub : (∑ t ∈ goodSet, vol3 t) ≤ Vprod := by
    calc
      (∑ t ∈ goodSet, vol3 t) ≤ ∑ t : Fin M × Fin M × Fin M, vol3 t :=
        Finset.sum_le_univ_sum_of_nonneg fun t => by dsimp [vol3]; positivity
      _ = Vprod := by
        simp_rw [Fintype.sum_prod_type, vol3]
        rw [hsum_prod3]
        dsimp [P, Q, R_cell]
        rw [hsum_part V₀ c₀, hsum_part V₁ c₁, hsum_part V₂ c₂]
  have hex_good : ∃ t ∈ goodSet, (a / 2) * vol3 t ≤
      (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ) := by
    by_contra hno
    have hall : ∀ t ∈ goodSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ) < (a / 2) * vol3 t :=
      fun t ht => lt_of_not_ge fun hge => hno ⟨t, ht, hge⟩
    have hsum_le : (∑ t ∈ goodSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ)) ≤
        (a / 2) * Vprod := by
      calc
        (∑ t ∈ goodSet, (triCount G (P t.1) (Q t.2.1) (R_cell t.2.2) : ℝ))
          ≤ ∑ t ∈ goodSet, (a / 2) * vol3 t :=
              Finset.sum_le_sum fun t ht => le_of_lt (hall t ht)
        _ = (a / 2) * (∑ t ∈ goodSet, vol3 t) := (Finset.mul_sum _ _ _).symm
        _ ≤ (a / 2) * Vprod := mul_le_mul_of_nonneg_left hgood_vol_ub (by positivity)
    have : 0 < a * Vprod := mul_pos ha0 hVprod_pos
    linarith
  rcases hex_good with ⟨⟨i, j, k⟩, hmem_g, htri_g⟩
  have hg_prop : isGood (i, j, k) := (Finset.mem_filter.mp hmem_g).2
  rcases hg_prop with ⟨hP_sz, hQ_sz, hR_sz, hreg01, hreg02, hreg12⟩
  have hthr_ge : a / (24 * (M_max : ℝ)) ≤ thr := by
    dsimp [thr]
    refine div_le_div_of_nonneg_left (le_of_lt ha0) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM_le_max) (by norm_num)
  refine ⟨P i, Finset.filter_subset _ _, Q j, Finset.filter_subset _ _, R_cell k, Finset.filter_subset _ _,
    le_trans (mul_le_mul_of_nonneg_right hthr_ge (Nat.cast_nonneg _)) hP_sz,
    le_trans (mul_le_mul_of_nonneg_right hthr_ge (Nat.cast_nonneg _)) hQ_sz,
    le_trans (mul_le_mul_of_nonneg_right hthr_ge (Nat.cast_nonneg _)) hR_sz,
    hreg01, hreg02, hreg12, htri_g⟩

/-- **Step 1c (Cut-Norm Triangle Counting Telescope)**:
if `(A₀, B₀)`, `(A₀, C₀)`, `(B₀, C₀)` are nonempty and `ε`-cut-regular in `G`, then
`d(A₀, B₀) * d(A₀, C₀) * d(B₀, C₀) ≤ κ_3(A₀, B₀, C₀) + 2 ε`. -/
lemma cut_regular_triangle_product_ub {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {ε : ℝ} {A₀ B₀ C₀ : Finset V}
    (hA₀ : 0 < A₀.card) (hB₀ : 0 < B₀.card) (hC₀ : 0 < C₀.card)
    (hAB : IsCutRegular G ε A₀ B₀) (hAC : IsCutRegular G ε A₀ C₀) :
    let aR := (A₀.card : ℝ)
    let bR := (B₀.card : ℝ)
    let cR := (C₀.card : ℝ)
    ((bipEdges G A₀ B₀ : ℝ) / (aR * bR)) *
      ((bipEdges G A₀ C₀ : ℝ) / (aR * cR)) *
      ((bipEdges G B₀ C₀ : ℝ) / (bR * cR)) ≤
      ((triCount G A₀ B₀ C₀ : ℝ) / (aR * bR * cR)) + 2 * ε := by
  let aR : ℝ := (A₀.card : ℝ)
  let bR : ℝ := (B₀.card : ℝ)
  let cR : ℝ := (C₀.card : ℝ)
  have ha_pos : 0 < aR := Nat.cast_pos.mpr hA₀
  have hb_pos : 0 < bR := Nat.cast_pos.mpr hB₀
  have hc_pos : 0 < cR := Nat.cast_pos.mpr hC₀
  have habc_pos : 0 < aR * bR * cR := mul_pos (mul_pos ha_pos hb_pos) hc_pos
  let pAB : ℝ := (bipEdges G A₀ B₀ : ℝ) / (aR * bR)
  let pAC : ℝ := (bipEdges G A₀ C₀ : ℝ) / (aR * cR)
  let pBC : ℝ := (bipEdges G B₀ C₀ : ℝ) / (bR * cR)
  have hpAB_nn : 0 ≤ pAB := by dsimp [pAB]; positivity
  have hpAB_le1 : pAB ≤ 1 := by
    dsimp [pAB]
    rw [div_le_one (mul_pos ha_pos hb_pos)]
    dsimp [aR, bR]
    exact_mod_cast bipEdges_le_mul_card G A₀ B₀
  -- Telescope 1: fix c ∈ C₀
  let Sc : V → Finset V := fun c => A₀.filter (fun a => G.Adj a c)
  let Tc : V → Finset V := fun c => B₀.filter (fun b => G.Adj b c)
  have htri_sum_c : (∑ c ∈ C₀, (bipEdges G (Sc c) (Tc c) : ℝ)) = (triCount G A₀ B₀ C₀ : ℝ) := by
    have hnat : (∑ c ∈ C₀, bipEdges G (Sc c) (Tc c)) = triCount G A₀ B₀ C₀ := by
      unfold bipEdges triCount
      calc
        (∑ c ∈ C₀, (((Sc c ×ˢ Tc c).filter (fun xy => G.Adj xy.1 xy.2)).card))
          = ∑ c ∈ C₀, ∑ xy ∈ A₀ ×ˢ B₀,
              (if G.Adj xy.1 c ∧ G.Adj xy.2 c ∧ G.Adj xy.1 xy.2 then 1 else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← Finset.card_filter]
              congr 1; ext ⟨a, b⟩
              simp only [Sc, Tc, Finset.mem_filter, Finset.mem_product]
              tauto
        _ = ∑ a ∈ A₀, ∑ b ∈ B₀, ∑ c ∈ C₀,
              (if G.Adj a b ∧ G.Adj a c ∧ G.Adj b c then 1 else 0) := by
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
              by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c <;>
                simp [h1, h2, h3]
        _ = ((A₀ ×ˢ (B₀ ×ˢ C₀)).filter
              (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).card := by
              rw [Finset.card_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_product]
    exact_mod_cast hnat
  have hstep1 : pAB * (∑ c ∈ C₀, ((Sc c).card : ℝ) * ((Tc c).card : ℝ)) - ε * (aR * bR * cR) ≤
      (triCount G A₀ B₀ C₀ : ℝ) := by
    rw [← htri_sum_c]
    have heach : ∀ c ∈ C₀, pAB * (((Sc c).card : ℝ) * ((Tc c).card : ℝ)) - ε * (aR * bR) ≤
        (bipEdges G (Sc c) (Tc c) : ℝ) := by
      intro c _
      have hab_c := hAB (Sc c) (Finset.filter_subset _ _) (Tc c) (Finset.filter_subset _ _)
      have hleft := (abs_le.mp hab_c).1
      dsimp [pAB, aR, bR]
      linarith
    have hsum := Finset.sum_le_sum heach
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    dsimp [cR]
    linarith
  -- Telescope 2: rewrite ∑_{c ∈ C₀} |Sc c| * |Tc c| = ∑_{b ∈ B₀} bipEdges G A₀ (Ub b)
  let Ub : V → Finset V := fun b => C₀.filter (fun c => G.Adj b c)
  have hcherry_eq : (∑ c ∈ C₀, ((Sc c).card : ℝ) * ((Tc c).card : ℝ)) =
      ∑ b ∈ B₀, (bipEdges G A₀ (Ub b) : ℝ) := by
    have hnat : (∑ c ∈ C₀, (Sc c).card * (Tc c).card) = ∑ b ∈ B₀, bipEdges G A₀ (Ub b) := by
      calc
        (∑ c ∈ C₀, (Sc c).card * (Tc c).card)
          = ∑ c ∈ C₀, ∑ a ∈ A₀, ∑ b ∈ B₀,
              (if G.Adj a c ∧ G.Adj b c then 1 else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases h1 : G.Adj a c <;> by_cases h2 : G.Adj b c <;> simp [h1, h2]
        _ = ∑ b ∈ B₀, ∑ a ∈ A₀, ∑ c ∈ C₀, (if G.Adj a c ∧ G.Adj b c then 1 else 0) := by
              calc
                (∑ c ∈ C₀, ∑ a ∈ A₀, ∑ b ∈ B₀, if G.Adj a c ∧ G.Adj b c then 1 else 0)
                  = ∑ a ∈ A₀, ∑ c ∈ C₀, ∑ b ∈ B₀, if G.Adj a c ∧ G.Adj b c then 1 else 0 :=
                      Finset.sum_comm
                _ = ∑ a ∈ A₀, ∑ b ∈ B₀, ∑ c ∈ C₀, if G.Adj a c ∧ G.Adj b c then 1 else 0 :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ b ∈ B₀, ∑ a ∈ A₀, ∑ c ∈ C₀, if G.Adj a c ∧ G.Adj b c then 1 else 0 :=
                      Finset.sum_comm
        _ = ∑ b ∈ B₀, bipEdges G A₀ (Ub b) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              unfold bipEdges
              rw [Finset.card_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.card_filter, Finset.card_filter]
              -- match sum over Ub b vs C₀
              calc
                (∑ c ∈ C₀, if G.Adj a c ∧ G.Adj b c then 1 else 0)
                  = (C₀.filter (fun c => G.Adj a c ∧ G.Adj b c)).card := (Finset.card_filter _ _).symm
                _ = ((Ub b).filter (fun c => G.Adj a c)).card := by
                    congr 1; ext c; simp only [Ub, Finset.mem_filter]; tauto
                _ = ∑ c ∈ Ub b, if G.Adj a c then 1 else 0 := Finset.card_filter _ _
    exact_mod_cast hnat
  have hsum_Ub : (∑ b ∈ B₀, ((Ub b).card : ℝ)) = pBC * (bR * cR) := by
    have hnat : (∑ b ∈ B₀, (Ub b).card) = bipEdges G B₀ C₀ := by
      unfold bipEdges Ub
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun b _ => by
        dsimp
        exact Finset.card_filter (fun c => G.Adj b c) C₀
    have hr : (∑ b ∈ B₀, ((Ub b).card : ℝ)) = (bipEdges G B₀ C₀ : ℝ) := by exact_mod_cast hnat
    rw [hr]
    dsimp [pBC]
    rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hb_pos hc_pos))]
  have hstep2 : pAC * pBC * (aR * bR * cR) - ε * (aR * bR * cR) ≤
      ∑ c ∈ C₀, ((Sc c).card : ℝ) * ((Tc c).card : ℝ) := by
    rw [hcherry_eq]
    have heach : ∀ b ∈ B₀, pAC * (aR * ((Ub b).card : ℝ)) - ε * (aR * cR) ≤
        (bipEdges G A₀ (Ub b) : ℝ) := by
      intro b _
      have hac_b := hAC A₀ (Finset.Subset.refl A₀) (Ub b) (Finset.filter_subset _ _)
      have hleft := (abs_le.mp hac_b).1
      dsimp [pAC, aR, cR]
      linarith
    have hsum := Finset.sum_le_sum heach
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [hsum_Ub] at hsum
    dsimp [bR] at hsum ⊢
    linarith
  -- Combine Step 1 and Step 2 (noting 0 ≤ pAB ≤ 1)
  have hmul2 := mul_le_mul_of_nonneg_left hstep2 hpAB_nn
  have hpAB_eps : pAB * (ε * (aR * bR * cR)) ≤ ε * (aR * bR * cR) := by
    by_cases hε_nn : 0 ≤ ε
    · calc
        pAB * (ε * (aR * bR * cR)) ≤ 1 * (ε * (aR * bR * cR)) :=
          mul_le_mul_of_nonneg_right hpAB_le1 (mul_nonneg hε_nn (le_of_lt habc_pos))
        _ = ε * (aR * bR * cR) := one_mul _
    · -- Actually if ε < 0, IsCutRegular G ε A₀ B₀ is impossible since |0| ≤ ε * aR * bR < 0!
      have h0 := hAB ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _)
      unfold bipEdges at h0
      simp at h0
      have : 0 ≤ ε := nonneg_of_mul_nonneg_left h0 (mul_pos ha_pos hb_pos)
      exact (hε_nn this).elim
  have hcomb : (pAB * pAC * pBC - 2 * ε) * (aR * bR * cR) ≤ (triCount G A₀ B₀ C₀ : ℝ) := by
    linarith
  have hdiv := (le_div_iff₀ habc_pos).mpr hcomb
  dsimp [pAB, pAC, pBC, aR, bR, cR] at hdiv ⊢
  linarith

/-- Symmetry helpers for `triCount` under permuting the 3 vertex sets `(X, Y, Z)`. -/
lemma triCount_swap12 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X Y Z : Finset V) :
    triCount G Y X Z = triCount G X Y Z := by
  unfold triCount
  refine Finset.card_bij (fun t _ => (t.2.1, (t.1, t.2.2))) ?_ ?_ ?_
  · intro ⟨y, x, z⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ht.2.1.symm, ht.2.2.2, ht.2.2.1⟩
  · intro ⟨y1, x1, z1⟩ _ ⟨y2, x2, z2⟩ _ h; cases h; rfl
  · intro ⟨x, y, z⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨(y, x, z), ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ht.2.1.symm, ht.2.2.2, ht.2.2.1⟩, rfl⟩

lemma triCount_swap23 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X Y Z : Finset V) :
    triCount G X Z Y = triCount G X Y Z := by
  unfold triCount
  refine Finset.card_bij (fun t _ => (t.1, (t.2.2, t.2.1))) ?_ ?_ ?_
  · intro ⟨x, z, y⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩
  · intro ⟨x1, z1, y1⟩ _ ⟨x2, z2, y2⟩ _ h; cases h; rfl
  · intro ⟨x, y, z⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨(x, z, y), ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ht.2.2.1, ht.2.1, ht.2.2.2.symm⟩, rfl⟩

/-- **Step 2 (Minimum-Density Base Permutation and Codegree Cleaning)**:
given pairwise disjoint nonempty `(A₀, B₀, C₀)` of sizes `≥ n` (`n ≥ 1`), with
`κ = triCount G A₀ B₀ C₀ / (|A₀||B₀||C₀|) ≥ a / 2` (`a ∈ (0, 1]`) and
`d(A₀, B₀) * d(A₀, C₀) * d(B₀, C₀) ≤ 2 κ`, permuting `(A₀, B₀, C₀)` so that the base
`(X₀, Y₀)` has minimum bipartite density `p ≤ (2 κ)^{1/3}` and deleting edges with fewer
than `(κ / (2 p)) |Z₀|` common neighbors in `Z₀` produces `E ⊆ X₀ × Y₀` of density
`≥ a / 4` and minimum codegree `≥ (a^{2/3} / 4) |Z₀|`. -/
lemma exists_cleaned_min_density_base {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {a : ℝ} (ha0 : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    (A₀ B₀ C₀ : Finset V)
    (hdAB : Disjoint A₀ B₀) (hdAC : Disjoint A₀ C₀) (hdBC : Disjoint B₀ C₀)
    (hA₀ : n ≤ A₀.card) (hB₀ : n ≤ B₀.card) (hC₀ : n ≤ C₀.card)
    (hkappa : (a / 2) * ((A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ)) ≤
      (triCount G A₀ B₀ C₀ : ℝ))
    (hprod : ((bipEdges G A₀ B₀ : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ))) *
      ((bipEdges G A₀ C₀ : ℝ) / ((A₀.card : ℝ) * (C₀.card : ℝ))) *
      ((bipEdges G B₀ C₀ : ℝ) / ((B₀.card : ℝ) * (C₀.card : ℝ))) ≤
      2 * ((triCount G A₀ B₀ C₀ : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ)))) :
    ∃ (X₀ Y₀ Z₀ : Finset V) (E : Finset (V × V)) (τ : ℝ),
      Disjoint X₀ Y₀ ∧ Disjoint X₀ Z₀ ∧ Disjoint Y₀ Z₀ ∧
      n ≤ X₀.card ∧ n ≤ Y₀.card ∧ n ≤ Z₀.card ∧
      a ^ ((2 : ℝ) / 3) / 4 ≤ τ ∧ τ ≤ 1 / 2 ∧
      E ⊆ X₀ ×ˢ Y₀ ∧
      (∀ p ∈ E, G.Adj p.1 p.2) ∧
      (a / 4) * ((X₀.card : ℝ) * (Y₀.card : ℝ)) ≤ (E.card : ℝ) ∧
      (∀ p ∈ E, τ * (Z₀.card : ℝ) ≤
        ((Z₀.filter (fun z => G.Adj p.1 z ∧ G.Adj p.2 z)).card : ℝ)) := by
  -- First, permute (A₀, B₀, C₀) to (X₀, Y₀, Z₀) so d(X₀, Y₀) is the minimum of the 3 densities!
  let dAB : ℝ := (bipEdges G A₀ B₀ : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ))
  let dAC : ℝ := (bipEdges G A₀ C₀ : ℝ) / ((A₀.card : ℝ) * (C₀.card : ℝ))
  let dBC : ℝ := (bipEdges G B₀ C₀ : ℝ) / ((B₀.card : ℝ) * (C₀.card : ℝ))
  have hex_perm : ∃ (X₀ Y₀ Z₀ : Finset V),
      Disjoint X₀ Y₀ ∧ Disjoint X₀ Z₀ ∧ Disjoint Y₀ Z₀ ∧
      n ≤ X₀.card ∧ n ≤ Y₀.card ∧ n ≤ Z₀.card ∧
      (a / 2) * ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ)) ≤ (triCount G X₀ Y₀ Z₀ : ℝ) ∧
      ((bipEdges G X₀ Y₀ : ℝ) / ((X₀.card : ℝ) * (Y₀.card : ℝ))) ^ 3 ≤
        2 * ((triCount G X₀ Y₀ Z₀ : ℝ) / ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ))) := by
    have hd_nn : ∀ X Y : Finset V, 0 ≤ (bipEdges G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) :=
      fun _ _ => by positivity
    by_cases h1 : dAB ≤ dAC ∧ dAB ≤ dBC
    · refine ⟨A₀, B₀, C₀, hdAB, hdAC, hdBC, hA₀, hB₀, hC₀, hkappa, ?_⟩
      have hcube : dAB ^ 3 ≤ dAB * dAC * dBC := by
        have := mul_le_mul h1.1 h1.2 (hd_nn A₀ B₀) (hd_nn A₀ C₀)
        nlinarith [hd_nn A₀ B₀]
      exact le_trans hcube hprod
    · by_cases h2 : dAC ≤ dAB ∧ dAC ≤ dBC
      · refine ⟨A₀, C₀, B₀, hdAC, hdAB, hdBC.symm, hA₀, hC₀, hB₀, ?_, ?_⟩
        · rw [triCount_swap23]; linarith
        · rw [triCount_swap23]
          have hcube : dAC ^ 3 ≤ dAB * dAC * dBC := by
            have := mul_le_mul h2.1 h2.2 (hd_nn A₀ C₀) (hd_nn A₀ B₀)
            nlinarith [hd_nn A₀ C₀]
          have hvol : (A₀.card : ℝ) * (C₀.card : ℝ) * (B₀.card : ℝ) =
              (A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ) := by ring
          rw [hvol]
          exact le_trans hcube hprod
      · have h3 : dBC ≤ dAB ∧ dBC ≤ dAC := by
          constructor <;> by_contra hlt
          · have : dAB < dBC := lt_of_not_ge hlt
            by_cases hac : dAB ≤ dAC
            · exact h1 ⟨hac, le_of_lt this⟩
            · exact h2 ⟨le_of_lt (lt_of_not_ge hac), le_of_lt (lt_trans (lt_of_not_ge hac) this)⟩
          · have : dAC < dBC := lt_of_not_ge hlt
            by_cases hab : dAC ≤ dAB
            · exact h2 ⟨hab, le_of_lt this⟩
            · exact h1 ⟨le_of_lt (lt_of_not_ge hab), le_of_lt (lt_trans (lt_of_not_ge hab) this)⟩
        refine ⟨B₀, C₀, A₀, hdBC, hdAB.symm, hdAC.symm, hB₀, hC₀, hA₀, ?_, ?_⟩
        · rw [triCount_swap23 G B₀ A₀ C₀, triCount_swap12 G A₀ B₀ C₀]; linarith
        · rw [triCount_swap23 G B₀ A₀ C₀, triCount_swap12 G A₀ B₀ C₀]
          have hcube : dBC ^ 3 ≤ dAB * dAC * dBC := by
            have := mul_le_mul h3.1 h3.2 (hd_nn B₀ C₀) (hd_nn A₀ B₀)
            nlinarith [hd_nn B₀ C₀]
          have hvol : (B₀.card : ℝ) * (C₀.card : ℝ) * (A₀.card : ℝ) =
              (A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ) := by ring
          rw [hvol]
          exact le_trans hcube hprod
  rcases hex_perm with ⟨X₀, Y₀, Z₀, hdXY, hdXZ, hdYZ, hX, hY, hZ, hkap_raw, hp3_le⟩
  have hX_pos : 0 < (X₀.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hn hX))
  have hY_pos : 0 < (Y₀.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hn hY))
  have hZ_pos : 0 < (Z₀.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hn hZ))
  have hxyz_pos : 0 < (X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ) :=
    mul_pos (mul_pos hX_pos hY_pos) hZ_pos
  let κ : ℝ := (triCount G X₀ Y₀ Z₀ : ℝ) / ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ))
  let p : ℝ := (bipEdges G X₀ Y₀ : ℝ) / ((X₀.card : ℝ) * (Y₀.card : ℝ))
  have hκ_lb : a / 2 ≤ κ := (le_div_iff₀ hxyz_pos).mpr hkap_raw
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ_lb
  -- Every triangle uses an edge of X₀ × Y₀ and a vertex of Z₀, so triCount ≤ bipEdges * |Z₀|, i.e. κ ≤ p!
  let E_all := (X₀ ×ˢ Y₀).filter (fun xy => G.Adj xy.1 xy.2)
  have hE_all_card : E_all.card = bipEdges G X₀ Y₀ := rfl
  let extCount (xy : V × V) : ℕ := (Z₀.filter (fun z => G.Adj xy.1 z ∧ G.Adj xy.2 z)).card
  have htri_eq_sum_ext : triCount G X₀ Y₀ Z₀ = ∑ xy ∈ E_all, extCount xy := by
    unfold triCount extCount
    calc
      (((X₀ ×ˢ (Y₀ ×ˢ Z₀)).filter
          (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).card)
        = ∑ x ∈ X₀, ∑ y ∈ Y₀, ∑ z ∈ Z₀,
            (if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0) := by
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_product]
      _ = ∑ xy ∈ X₀ ×ˢ Y₀, if G.Adj xy.1 xy.2 then
            (Z₀.filter (fun z => G.Adj xy.1 z ∧ G.Adj xy.2 z)).card else 0 := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hxy : G.Adj x y
            · simp only [hxy, true_and, ↓reduceIte, Finset.card_filter]
            · simp [hxy]
      _ = ∑ xy ∈ E_all, (Z₀.filter (fun z => G.Adj xy.1 z ∧ G.Adj xy.2 z)).card := by
            dsimp [E_all]; rw [Finset.sum_filter]
  have hκ_le_p : κ ≤ p := by
    have h1 : triCount G X₀ Y₀ Z₀ ≤ E_all.card * Z₀.card := by
      rw [htri_eq_sum_ext]
      calc
        (∑ xy ∈ E_all, extCount xy) ≤ ∑ _xy ∈ E_all, Z₀.card :=
          Finset.sum_le_sum fun xy _ => Finset.card_filter_le _ _
        _ = E_all.card * Z₀.card := by rw [Finset.sum_const, smul_eq_mul]
    have h1r : (triCount G X₀ Y₀ Z₀ : ℝ) ≤ (bipEdges G X₀ Y₀ : ℝ) * (Z₀.card : ℝ) := by
      rw [hE_all_card] at h1; exact_mod_cast h1
    dsimp [κ, p]
    rw [div_le_div_iff₀ hxyz_pos (mul_pos hX_pos hY_pos)]
    have : (triCount G X₀ Y₀ Z₀ : ℝ) * ((X₀.card : ℝ) * (Y₀.card : ℝ)) ≤
        ((bipEdges G X₀ Y₀ : ℝ) * (Z₀.card : ℝ)) * ((X₀.card : ℝ) * (Y₀.card : ℝ)) :=
      mul_le_mul_of_nonneg_right h1r (le_of_lt (mul_pos hX_pos hY_pos))
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le hκ_pos hκ_le_p
  let τ : ℝ := κ / (2 * p)
  have hτ_pos : 0 < τ := div_pos hκ_pos (by linarith)
  have hτ_le12 : τ ≤ 1 / 2 := by
    dsimp [τ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hτ_lb : a ^ ((2 : ℝ) / 3) / 4 ≤ τ := by
    -- Compare cubes: (a^{2/3} / 4)^3 = a^2 / 64 ≤ κ^2 / 16 ≤ (κ / (2 p))^3 = τ^3!
    have hcube : (a ^ ((2 : ℝ) / 3) / 4) ^ 3 ≤ τ ^ 3 := by
      have ha_pow : (a ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = a ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]
        norm_num
      have hlhs : (a ^ ((2 : ℝ) / 3) / 4) ^ 3 = a ^ 2 / 64 := by
        rw [div_pow, ha_pow]; norm_num
      have hrhs : κ ^ 2 / 16 ≤ τ ^ 3 := by
        have hτ_pow : τ ^ 3 = κ ^ 3 / (2 * p) ^ 3 := div_pow κ (2 * p) 3
        rw [hτ_pow, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (pow_pos (by linarith : 0 < 2 * p) 3)]
        have hp3 : p ^ 3 ≤ 2 * κ := hp3_le
        nlinarith [sq_nonneg κ]
      have haκ : a ^ 2 / 64 ≤ κ ^ 2 / 16 := by nlinarith
      rw [hlhs]
      exact le_trans haκ hrhs
    by_contra hlt
    have hgt : τ < a ^ ((2 : ℝ) / 3) / 4 := lt_of_not_ge hlt
    have hcube_lt : τ ^ 3 < (a ^ ((2 : ℝ) / 3) / 4) ^ 3 :=
      pow_lt_pow_left₀ hgt (le_of_lt hτ_pos) (by decide : 3 ≠ 0)
    linarith
  -- Clean E_all by keeping edges with extCount xy ≥ τ |Z₀|!
  let E := E_all.filter (fun xy => τ * (Z₀.card : ℝ) ≤ (extCount xy : ℝ))
  let E_bad := E_all.filter (fun xy => ¬ (τ * (Z₀.card : ℝ) ≤ (extCount xy : ℝ)))
  have hE_dens : (a / 4) * ((X₀.card : ℝ) * (Y₀.card : ℝ)) ≤ (E.card : ℝ) := by
    have hsplit_sum : (triCount G X₀ Y₀ Z₀ : ℝ) =
        (∑ xy ∈ E, (extCount xy : ℝ)) + (∑ xy ∈ E_bad, (extCount xy : ℝ)) := by
      have hr : (triCount G X₀ Y₀ Z₀ : ℝ) = ∑ xy ∈ E_all, (extCount xy : ℝ) := by
        exact_mod_cast htri_eq_sum_ext
      rw [hr]
      exact (Finset.sum_filter_add_sum_filter_not E_all
        (fun xy => τ * (Z₀.card : ℝ) ≤ (extCount xy : ℝ)) (fun xy => (extCount xy : ℝ))).symm
    have hbad_ub : (∑ xy ∈ E_bad, (extCount xy : ℝ)) ≤
        (κ / 2) * ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ)) := by
      calc
        (∑ xy ∈ E_bad, (extCount xy : ℝ))
          ≤ ∑ _xy ∈ E_bad, τ * (Z₀.card : ℝ) := by
              refine Finset.sum_le_sum fun xy hxy => ?_
              exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hxy).2)
        _ = (E_bad.card : ℝ) * (τ * (Z₀.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E_all.card : ℝ) * (τ * (Z₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ = (p * ((X₀.card : ℝ) * (Y₀.card : ℝ))) * ((κ / (2 * p)) * (Z₀.card : ℝ)) := by
              rw [hE_all_card]; dsimp [p, τ]
              rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hX_pos hY_pos))]
        _ = (κ / 2) * ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ)) := by
              have hp_ne : p ≠ 0 := ne_of_gt hp_pos
              field_simp
    have hgood_ub : (∑ xy ∈ E, (extCount xy : ℝ)) ≤ (E.card : ℝ) * (Z₀.card : ℝ) := by
      calc
        (∑ xy ∈ E, (extCount xy : ℝ)) ≤ ∑ _xy ∈ E, (Z₀.card : ℝ) :=
          Finset.sum_le_sum fun xy _ => Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = (E.card : ℝ) * (Z₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have htri_val : (triCount G X₀ Y₀ Z₀ : ℝ) =
        κ * ((X₀.card : ℝ) * (Y₀.card : ℝ) * (Z₀.card : ℝ)) := by
      dsimp [κ]; rw [div_mul_cancel₀ _ (ne_of_gt hxyz_pos)]
    have hgood_lb : (κ / 2) * ((X₀.card : ℝ) * (Y₀.card : ℝ)) * (Z₀.card : ℝ) ≤
        (E.card : ℝ) * (Z₀.card : ℝ) := by
      linarith
    have hE_kap := le_of_mul_le_mul_right hgood_lb hZ_pos
    have ha4 : a / 4 ≤ κ / 2 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right ha4 (by positivity)) hE_kap
  refine ⟨X₀, Y₀, Z₀, E, τ, hdXY, hdXZ, hdYZ, hX, hY, hZ, hτ_lb, hτ_le12,
    fun xy hxy => (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).1,
    fun xy hxy => (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).2,
    hE_dens,
    fun xy hxy => (Finset.mem_filter.mp hxy).2⟩

end NikiforovBlowupOneThird
