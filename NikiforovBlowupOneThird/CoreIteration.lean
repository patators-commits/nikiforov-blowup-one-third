module

public import NikiforovBlowupOneThird.RectLemma
public import NikiforovBlowupOneThird.KST

@[expose] public section

/-!
# Codegree-Cleaned Iterative Energy Core (Steps 4–8)

Proves the quantitative finite-`n` core theorem `codegree_core_blowup_of_tau`:
given pairwise disjoint vertex sets `A₀, B₀, C` of size `≥ n`, a base edge set
`E ⊆ A₀ × B₀` of density `≥ p₀` consisting of edges of `G`, such that every
`(a, b) ∈ E` has at least `τ |C|` common neighbors in `C`, the graph `G` contains
an equipartite triangle blowup `K_{t, t, t}` of size
`t = ⌊coreBlowupCoeff p₀ τ * log n⌋` for all explicitly sufficiently large `n`.
-/

namespace NikiforovBlowupOneThird

open scoped BigOperators Classical

/-- Normalized `R`-energy potential `Φ(A, B) = (|A||B| / (|A₀||B₀|)) * d(A, B)^R`
for nonempty `A, B` (and `0` if either is empty). -/
noncomputable def phiVal {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ : Finset V) (R : ℕ) (A B : Finset V) : ℝ :=
  if A.card = 0 ∨ B.card = 0 then 0
  else
    (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) *
      ((rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))) ^ R

lemma phiVal_eq_of_pos {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ : Finset V) (R : ℕ) {A B : Finset V}
    (hA : 0 < A.card) (hB : 0 < B.card) :
    phiVal E A₀ B₀ R A B =
      (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) *
        ((rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))) ^ R := by
  unfold phiVal
  have hneA : A.card ≠ 0 := Nat.ne_of_gt hA
  have hneB : B.card ≠ 0 := Nat.ne_of_gt hB
  simp [hneA, hneB]

lemma phiVal_nonneg {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ : Finset V) (R : ℕ) (A B : Finset V) :
    0 ≤ phiVal E A₀ B₀ R A B := by
  unfold phiVal
  split_ifs
  · exact le_refl 0
  · positivity

/-- Passing any nonempty pair `(X, Y)` to an `R`-energy maximizer `(A*, B*)` inside `X × Y`
preserves/increases `phiVal` and produces a division-free `R`-balanced pair (`IsRBalanced`). -/
lemma exists_r_balanced_maximizer {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A₀ B₀ X Y : Finset V) {R : ℕ}
    (hA₀ : 0 < A₀.card) (hB₀ : 0 < B₀.card)
    (hX : 0 < X.card) (hY : 0 < Y.card) (hR : 1 ≤ R) :
    ∃ A ⊆ X, ∃ B ⊆ Y,
      0 < A.card ∧ 0 < B.card ∧
      phiVal E A₀ B₀ R X Y ≤ phiVal E A₀ B₀ R A B ∧
      IsRBalanced E A B R := by
  let P : Finset (Finset V × Finset V) :=
    (X.powerset.filter (fun S => 0 < S.card)) ×ˢ (Y.powerset.filter (fun T => 0 < T.card))
  have hXY_mem : (X, Y) ∈ P := by
    dsimp [P]
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨⟨Finset.Subset.refl X, hX⟩, ⟨Finset.Subset.refl Y, hY⟩⟩
  rcases Finset.exists_max_image P (fun p => phiVal E A₀ B₀ R p.1 p.2) ⟨(X, Y), hXY_mem⟩ with
    ⟨⟨A, B⟩, hAB_mem, hAB_max⟩
  dsimp [P] at hAB_mem
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_powerset] at hAB_mem
  rcases hAB_mem with ⟨⟨hAX, hA_pos⟩, ⟨hBY, hB_pos⟩⟩
  refine ⟨A, hAX, B, hBY, hA_pos, hB_pos, hAB_max (X, Y) hXY_mem, ?_⟩
  -- Prove IsRBalanced E A B R from maximality of phiVal
  intro S hSA T hTB
  by_cases hST0 : S.card = 0 ∨ T.card = 0
  · have he0 : rectEdges E S T = 0 := by
      unfold rectEdges
      rcases hST0 with hs0 | ht0
      · rw [Finset.card_eq_zero.mp hs0]; simp
      · rw [Finset.card_eq_zero.mp ht0]; simp
    rw [he0]
    have hR0 : R ≠ 0 := by omega
    rw [Nat.cast_zero, zero_pow hR0, zero_mul]
    positivity
  · have hS_pos : 0 < S.card := Nat.pos_of_ne_zero fun hs => hST0 (Or.inl hs)
    have hT_pos : 0 < T.card := Nat.pos_of_ne_zero fun ht => hST0 (Or.inr ht)
    have hST_mem : (S, T) ∈ P := by
      dsimp [P]
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨⟨Finset.Subset.trans hSA hAX, hS_pos⟩, ⟨Finset.Subset.trans hTB hBY, hT_pos⟩⟩
    have hle := hAB_max (S, T) hST_mem
    dsimp at hle
    rw [phiVal_eq_of_pos E A₀ B₀ R hS_pos hT_pos,
      phiVal_eq_of_pos E A₀ B₀ R hA_pos hB_pos] at hle
    let ab0 : ℝ := (A₀.card : ℝ) * (B₀.card : ℝ)
    let ab : ℝ := (A.card : ℝ) * (B.card : ℝ)
    let st : ℝ := (S.card : ℝ) * (T.card : ℝ)
    have hab0_pos : 0 < ab0 := mul_pos (Nat.cast_pos.mpr hA₀) (Nat.cast_pos.mpr hB₀)
    have hab_pos : 0 < ab := mul_pos (Nat.cast_pos.mpr hA_pos) (Nat.cast_pos.mpr hB_pos)
    have hst_pos : 0 < st := mul_pos (Nat.cast_pos.mpr hS_pos) (Nat.cast_pos.mpr hT_pos)
    have hab_split : ab ^ R = ab * ab ^ (R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ, mul_comm]
    have hst_split : st ^ R = st * st ^ (R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ, mul_comm]
    have hle1 : (st / ab0) * ((rectEdges E S T : ℝ) ^ R / st ^ R) ≤
        (ab / ab0) * ((rectEdges E A B : ℝ) ^ R / ab ^ R) := by
      simpa only [div_pow] using hle
    have hle2 : (rectEdges E S T : ℝ) ^ R / (ab0 * st ^ (R - 1)) ≤
        (rectEdges E A B : ℝ) ^ R / (ab0 * ab ^ (R - 1)) := by
      have hidL : (st / ab0) * ((rectEdges E S T : ℝ) ^ R / st ^ R) =
          (rectEdges E S T : ℝ) ^ R / (ab0 * st ^ (R - 1)) := by
        rw [hst_split]; field_simp
      have hidR : (ab / ab0) * ((rectEdges E A B : ℝ) ^ R / ab ^ R) =
          (rectEdges E A B : ℝ) ^ R / (ab0 * ab ^ (R - 1)) := by
        rw [hab_split]; field_simp
      rwa [hidL, hidR] at hle1
    have hpos_L : 0 < ab0 * st ^ (R - 1) := mul_pos hab0_pos (pow_pos hst_pos _)
    have hpos_R : 0 < ab0 * ab ^ (R - 1) := mul_pos hab0_pos (pow_pos hab_pos _)
    rw [div_le_div_iff₀ hpos_L hpos_R] at hle2
    have hcast_ab : ((A.card * B.card : ℕ) : ℝ) = ab := by push_cast; rfl
    have hcast_st : ((S.card * T.card : ℕ) : ℝ) = st := by push_cast; rfl
    rw [hcast_ab, hcast_st]
    have hrew : (rectEdges E S T : ℝ) ^ R * (ab0 * ab ^ (R - 1)) =
        ab0 * ((rectEdges E S T : ℝ) ^ R * ab ^ (R - 1)) := by ring
    have hrew2 : (rectEdges E A B : ℝ) ^ R * (ab0 * st ^ (R - 1)) =
        ab0 * ((rectEdges E A B : ℝ) ^ R * st ^ (R - 1)) := by ring
    rw [hrew, hrew2] at hle2
    exact le_of_mul_le_mul_left hle2 hab0_pos

/-- **Step 5 (Unused Extension Vertex Selection via Current `R`-Balance)**:
if `(A, B)` is `R`-balanced with `rectEdges E A B > 0`, every edge in `E` has `≥ 2 b |C|`
common `G`-neighbors in `C`, and `|C_used| ≤ (b / 4) |C|`, then there exists an unused
vertex `c ∈ C \ C_used` whose neighborhood fractions `x_c, y_c` satisfy `x_c * y_c ≥ b`. -/
lemma exists_unused_extension_vertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (E : Finset (V × V)) {A B C C_used : Finset V}
    {R : ℕ} {b L : ℝ}
    (hbal : IsRBalanced E A B R)
    (he_pos : 0 < rectEdges E A B)
    (hC_pos : 0 < C.card) (hused_sub : C_used ⊆ C)
    (hused_card : (C_used.card : ℝ) ≤ (b / 4) * (C.card : ℝ))
    (hcodeg : ∀ p ∈ E, (2 * b) * (C.card : ℝ) ≤
      ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ))
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hLb : Real.log (1 / b) ≤ L)
    (hR : 1 ≤ R) (hRL : 3 * L ≤ (R : ℝ)) :
    ∃ c ∈ C \ C_used,
      b ≤ (((A.filter (fun a => G.Adj a c)).card : ℝ) / (A.card : ℝ)) *
          (((B.filter (fun b' => G.Adj b' c)).card : ℝ) / (B.card : ℝ)) := by
  have hA_pos : 0 < A.card := by
    by_contra h0
    have ha0 : A.card = 0 := Nat.eq_zero_of_not_pos h0
    unfold rectEdges at he_pos
    rw [Finset.card_eq_zero.mp ha0] at he_pos
    simp at he_pos
  have hB_pos : 0 < B.card := by
    by_contra h0
    have hb0' : B.card = 0 := Nat.eq_zero_of_not_pos h0
    unfold rectEdges at he_pos
    rw [Finset.card_eq_zero.mp hb0'] at he_pos
    simp at he_pos
  let NA : V → Finset V := fun c => A.filter (fun a => G.Adj a c)
  let NB : V → Finset V := fun c => B.filter (fun b' => G.Adj b' c)
  -- Double-count triangles between E|_AB and C
  let E_AB := (A ×ˢ B).filter (fun p => p ∈ E)
  have hE_AB_card : E_AB.card = rectEdges E A B := rfl
  have hsum_tri : (2 * b) * (C.card : ℝ) * (rectEdges E A B : ℝ) ≤
      ∑ c ∈ C, (rectEdges E (NA c) (NB c) : ℝ) := by
    have hnat_eq : (∑ c ∈ C, rectEdges E (NA c) (NB c)) =
        ∑ p ∈ E_AB, (C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card := by
      calc
        (∑ c ∈ C, rectEdges E (NA c) (NB c))
          = ∑ c ∈ C, ∑ p ∈ E_AB, (if G.Adj p.1 c ∧ G.Adj p.2 c then 1 else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              unfold rectEdges
              rw [← Finset.card_filter]
              congr 1
              ext ⟨a, b'⟩
              simp only [E_AB, NA, NB, Finset.mem_filter, Finset.mem_product]
              tauto
        _ = ∑ p ∈ E_AB, ∑ c ∈ C, (if G.Adj p.1 c ∧ G.Adj p.2 c then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ E_AB, (C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card := by
              refine Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    have hsum_r : (∑ c ∈ C, (rectEdges E (NA c) (NB c) : ℝ)) =
        ∑ p ∈ E_AB, ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ) := by
      exact_mod_cast hnat_eq
    rw [hsum_r]
    calc
      (2 * b) * (C.card : ℝ) * (rectEdges E A B : ℝ)
        = (E_AB.card : ℝ) * ((2 * b) * (C.card : ℝ)) := by rw [hE_AB_card]; ring
      _ = ∑ _p ∈ E_AB, (2 * b) * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ E_AB, ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact hcodeg p (Finset.mem_filter.mp hp).2
  -- Suppose no unused c has x_c * y_c ≥ b
  by_contra hnone
  have hall_lt : ∀ c ∈ C \ C_used,
      (((NA c).card : ℝ) / (A.card : ℝ)) * (((NB c).card : ℝ) / (B.card : ℝ)) < b :=
    fun c hc => lt_of_not_ge fun hge => hnone ⟨c, hc, hge⟩
  -- Bound each c ∈ C \ C_used via R-balance + small_area_pow_pred_le
  have h_unused_each : ∀ c ∈ C \ C_used,
      (rectEdges E (NA c) (NB c) : ℝ) ≤ ((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ) := by
    intro c hc
    let ab : ℝ := (A.card : ℝ) * (B.card : ℝ)
    let w : ℝ := (((NA c).card : ℝ) / (A.card : ℝ)) * (((NB c).card : ℝ) / (B.card : ℝ))
    have hab_pos : 0 < ab := mul_pos (Nat.cast_pos.mpr hA_pos) (Nat.cast_pos.mpr hB_pos)
    have hw0 : 0 ≤ w := by positivity
    have hwb : w ≤ b := le_of_lt (hall_lt c hc)
    have hbal_c := hbal (NA c) (Finset.filter_subset _ _) (NB c) (Finset.filter_subset _ _)
    have hpow_le : (rectEdges E (NA c) (NB c) : ℝ) ^ R ≤
        (((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ)) ^ R := by
      have hcast_ab : ((A.card * B.card : ℕ) : ℝ) = ab := by push_cast; rfl
      have hcast_n : (((NA c).card * (NB c).card : ℕ) : ℝ) = w * ab := by
        dsimp [w, ab]
        push_cast
        field_simp
      rw [hcast_ab, hcast_n, mul_pow w ab (R - 1)] at hbal_c
      have hab_pred_pos : 0 < ab ^ (R - 1) := pow_pos hab_pos _
      have hrew : (rectEdges E A B : ℝ) ^ R * (w ^ (R - 1) * ab ^ (R - 1)) =
          ((rectEdges E A B : ℝ) ^ R * w ^ (R - 1)) * ab ^ (R - 1) := by ring
      rw [hrew] at hbal_c
      have h1 : (rectEdges E (NA c) (NB c) : ℝ) ^ R ≤ (rectEdges E A B : ℝ) ^ R * w ^ (R - 1) :=
        le_of_mul_le_mul_right hbal_c hab_pred_pos
      have h2 := small_area_pow_pred_le hw0 hwb hb0 hb1 hLb hR hRL
      calc
        (rectEdges E (NA c) (NB c) : ℝ) ^ R ≤ (rectEdges E A B : ℝ) ^ R * w ^ (R - 1) := h1
        _ ≤ (rectEdges E A B : ℝ) ^ R * ((3 / 2 : ℝ) * b) ^ R :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) R)
        _ = (((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ)) ^ R := by
            rw [mul_comm ((rectEdges E A B : ℝ) ^ R), ← mul_pow]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by omega : R ≠ 0)).mp hpow_le
  -- Bound each c ∈ C_used trivially by rectEdges E A B
  have h_used_each : ∀ c ∈ C_used,
      (rectEdges E (NA c) (NB c) : ℝ) ≤ (rectEdges E A B : ℝ) := by
    intro c _
    unfold rectEdges
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨(Finset.mem_filter.mp hp.1.1).1, (Finset.mem_filter.mp hp.1.2).1⟩, hp.2⟩
  -- Split C = C_used ∪ (C \ C_used)
  have hC_split : (∑ c ∈ C, (rectEdges E (NA c) (NB c) : ℝ)) =
      (∑ c ∈ C_used, (rectEdges E (NA c) (NB c) : ℝ)) +
        (∑ c ∈ C \ C_used, (rectEdges E (NA c) (NB c) : ℝ)) := by
    have hun : C_used ∪ (C \ C_used) = C := Finset.union_sdiff_of_subset hused_sub
    conv_lhs => rw [← hun]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hsum_used : (∑ c ∈ C_used, (rectEdges E (NA c) (NB c) : ℝ)) ≤
      (b / 4) * (C.card : ℝ) * (rectEdges E A B : ℝ) := by
    calc
      (∑ c ∈ C_used, (rectEdges E (NA c) (NB c) : ℝ))
        ≤ ∑ _c ∈ C_used, (rectEdges E A B : ℝ) := Finset.sum_le_sum h_used_each
      _ = (C_used.card : ℝ) * (rectEdges E A B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b / 4) * (C.card : ℝ)) * (rectEdges E A B : ℝ) :=
          mul_le_mul_of_nonneg_right hused_card (Nat.cast_nonneg _)
      _ = (b / 4) * (C.card : ℝ) * (rectEdges E A B : ℝ) := by ring
  have hsum_unused : (∑ c ∈ C \ C_used, (rectEdges E (NA c) (NB c) : ℝ)) ≤
      ((3 / 2 : ℝ) * b) * (C.card : ℝ) * (rectEdges E A B : ℝ) := by
    have hsub_card : ((C \ C_used).card : ℝ) ≤ (C.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    calc
      (∑ c ∈ C \ C_used, (rectEdges E (NA c) (NB c) : ℝ))
        ≤ ∑ _c ∈ C \ C_used, ((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ) :=
            Finset.sum_le_sum h_unused_each
      _ = ((C \ C_used).card : ℝ) * (((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.card : ℝ) * (((3 / 2 : ℝ) * b) * (rectEdges E A B : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub_card (by positivity)
      _ = ((3 / 2 : ℝ) * b) * (C.card : ℝ) * (rectEdges E A B : ℝ) := by ring
  have hpos_prod : 0 < b * (C.card : ℝ) * (rectEdges E A B : ℝ) :=
    mul_pos (mul_pos hb0 (Nat.cast_pos.mpr hC_pos)) (Nat.cast_pos.mpr he_pos)
  linarith

set_option maxHeartbeats 800000 in
/-- **Core Quantitative Codegree-Cleaned Tripartite Blowup Theorem (Steps 4–8)**:
for any `p₀ ∈ (0, 1]` and `τ ∈ (0, 1/2]`, if `A₀, B₀, C` are pairwise disjoint vertex sets
of size `≥ n` (`n ≥ 2`), `E ⊆ A₀ × B₀` consists of `G`-edges with `|E| ≥ p₀ |A₀||B₀|`,
every `(a, b) ∈ E` has at least `τ |C|` common `G`-neighbors in `C`, and `log n` exceeds
the explicit finite-size threshold `36 L^2 / √(τ/2)`, where `L = log(4 / min(p₀, τ))`,
together with the finite-size KST margin `(t : ℝ) ≤ (τ / 8) * n` and
`(t : ℝ) ≤ √n * (exp(-(1/12) * log n) - t^2 / √n)`,
then `G` contains `K_{t, t, t}` for `t = ⌊coreBlowupCoeff p₀ τ * log n⌋`. -/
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
  let t : ℕ := Nat.floor (coreBlowupCoeff p₀ τ * Real.log (n : ℝ))
  -- Handle t = 0 trivially via empty sets
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [show Nat.floor (coreBlowupCoeff p₀ τ * Real.log (n : ℝ)) = 0 from ht0]
    exact ⟨∅, ∅, ∅, by simp, by simp, by simp,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      by simp, by simp, by simp⟩
  -- Basic parameter setup: b = τ / 2, m0 = min p₀ τ, L = log(4 / m0), R = ⌊log n / (4 L)⌋
  let b : ℝ := τ / 2
  let m0 : ℝ := min p₀ τ
  let L : ℝ := Real.log (4 / m0)
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb_le14 : b ≤ 1 / 4 := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by linarith
  have hm0_pos : 0 < m0 := lt_min hp₀ hτ0
  have hm0_le12 : m0 ≤ 1 / 2 := le_trans (min_le_right _ _) hτ1
  have h4m0_ge8 : (8 : ℝ) ≤ 4 / m0 := by
    rw [le_div_iff₀ hm0_pos]
    linarith
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hexp1 : Real.exp 1 ≤ 8 := by
      have h := exp_le_one_add_two_mul (u := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 8 := Real.log_le_log (Real.exp_pos 1) hexp1
      _ ≤ Real.log (4 / m0) := Real.log_le_log (by norm_num) h4m0_ge8
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hLb : Real.log (1 / b) ≤ L := by
    dsimp [L]
    refine Real.log_le_log (div_pos one_pos hb0) ?_
    calc
      1 / b = 2 / τ := by dsimp [b]; ring
      _ ≤ 4 / τ := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hτ0)
      _ ≤ 4 / m0 := div_le_div_of_nonneg_left (by norm_num) hm0_pos (min_le_right _ _)
  have hLp : Real.log (1 / p₀) ≤ L := by
    dsimp [L]
    refine Real.log_le_log (div_pos one_pos hp₀) ?_
    calc
      1 / p₀ ≤ 4 / p₀ := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp₀)
      _ ≤ 4 / m0 := div_le_div_of_nonneg_left (by norm_num) hm0_pos (min_le_left _ _)
  have hsqrtb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsqrtb_le12 : Real.sqrt b ≤ 1 / 2 := by
    calc
      Real.sqrt b ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hb_le14
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hn_pos : 0 < n := by omega
  have hA₀_pos : 0 < A₀.card := lt_of_lt_of_le hn_pos hA₀
  have hB₀_pos : 0 < B₀.card := lt_of_lt_of_le hn_pos hB₀
  have hC_pos : 0 < C.card := lt_of_lt_of_le hn_pos hC
  let R : ℕ := Nat.floor (Real.log (n : ℝ) / (4 * L))
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hR_ub : (R : ℝ) ≤ Real.log (n : ℝ) / (4 * L) :=
    Nat.floor_le (div_nonneg hlogn_nn (by positivity))
  have hR_lb_raw : Real.log (n : ℝ) / (4 * L) - 1 < (R : ℝ) :=
    Nat.sub_one_lt_floor _
  have hdiv_ge9 : (9 * L) / Real.sqrt b ≤ Real.log (n : ℝ) / (4 * L) := by
    have h1 : 36 * L ^ 2 ≤ Real.log (n : ℝ) * Real.sqrt b :=
      (div_le_iff₀ hsqrtb_pos).mp hn_R
    rw [div_le_div_iff₀ hsqrtb_pos (by positivity)]
    linarith [show 9 * L * (4 * L) = 36 * L ^ 2 by ring]
  have h8L_le_R : (8 * L) / Real.sqrt b ≤ (R : ℝ) := by
    have h1_le : (1 : ℝ) ≤ L / Real.sqrt b := by
      rw [one_le_div hsqrtb_pos]
      linarith
    have h89 : (8 * L) / Real.sqrt b = (9 * L) / Real.sqrt b - L / Real.sqrt b := by ring
    linarith
  have hRL_16 : 16 * L ≤ (R : ℝ) := by
    have h16 : 16 * L ≤ (8 * L) / Real.sqrt b := by
      rw [le_div_iff₀ hsqrtb_pos]
      linarith [mul_le_mul_of_nonneg_left hsqrtb_le12 (show 0 ≤ 16 * L by positivity)]
    exact le_trans h16 h8L_le_R
  have hR_ge16 : 16 ≤ R := by
    have : (16 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hR_ge2 : 2 ≤ R := by omega
  have hR_ge1 : 1 ≤ R := by omega
  -- Initial potential lower bound: phiVal E A₀ B₀ R A₀ B₀ ≥ exp(-log n / 4)
  have hrect_A₀B₀ : rectEdges E A₀ B₀ = E.card := by
    unfold rectEdges
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE_sub h, h⟩⟩
  have hphi0 : Real.exp (-(Real.log (n : ℝ)) / 4) ≤ phiVal E A₀ B₀ R A₀ B₀ := by
    rw [phiVal_eq_of_pos E A₀ B₀ R hA₀_pos hB₀_pos,
      div_self (ne_of_gt (mul_pos (Nat.cast_pos.mpr hA₀_pos) (Nat.cast_pos.mpr hB₀_pos))),
      one_mul, hrect_A₀B₀]
    have hd0 : p₀ ≤ (E.card : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ)) := by
      rwa [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hA₀_pos) (Nat.cast_pos.mpr hB₀_pos))]
    have hexp_p0 : Real.exp (-L) ≤ p₀ := by
      have h1 : -L ≤ Real.log p₀ := by
        have hlog_inv : Real.log (1 / p₀) = -Real.log p₀ := by rw [one_div, Real.log_inv]
        linarith
      calc
        Real.exp (-L) ≤ Real.exp (Real.log p₀) := Real.exp_le_exp.mpr h1
        _ = p₀ := Real.exp_log hp₀
    have hLR_le : -((R : ℝ) * L) ≥ -(Real.log (n : ℝ)) / 4 := by
      have := mul_le_mul_of_nonneg_right hR_ub (le_of_lt hL_pos)
      have hid : (Real.log (n : ℝ) / (4 * L)) * L = Real.log (n : ℝ) / 4 := by field_simp
      linarith
    calc
      Real.exp (-(Real.log (n : ℝ)) / 4)
        ≤ Real.exp (-((R : ℝ) * L)) := Real.exp_le_exp.mpr hLR_le
      _ = Real.exp ((R : ℝ) * (-L)) := by ring_nf
      _ = (Real.exp (-L)) ^ R := Real.exp_natCast_mul R (-L)
      _ ≤ p₀ ^ R := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_p0 R
      _ ≤ ((E.card : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ))) ^ R :=
          pow_le_pow_left₀ (le_of_lt hp₀) hd0 R
  -- Inductive step invariant for j = 0 .. t
  have hiter : ∀ j : ℕ, j ≤ t →
      ∃ (A B Cs : Finset V),
        A ⊆ A₀ ∧ B ⊆ B₀ ∧ Cs ⊆ C ∧ Cs.card = j ∧
        0 < A.card ∧ 0 < B.card ∧
        IsRBalanced E A B R ∧
        Real.exp (-(Real.log (n : ℝ)) / 4 - (9 * L * (j : ℝ)) / Real.sqrt b) ≤
          phiVal E A₀ B₀ R A B ∧
        (∀ c ∈ Cs, (∀ a ∈ A, G.Adj a c) ∧ (∀ b' ∈ B, G.Adj b' c)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rcases exists_r_balanced_maximizer E A₀ B₀ A₀ B₀ hA₀_pos hB₀_pos hA₀_pos hB₀_pos hR_ge1 with
        ⟨A, hA_sub, B, hB_sub, hA_p, hB_p, hphi_max, hbal⟩
      refine ⟨A, B, ∅, hA_sub, hB_sub, Finset.empty_subset _, Finset.card_empty,
        hA_p, hB_p, hbal, ?_, by simp⟩
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
      exact le_trans hphi0 hphi_max
    | succ j ih =>
      intro hjt
      have hj_le : j ≤ t := Nat.le_of_succ_le hjt
      rcases ih hj_le with ⟨A, B, Cs, hA_sub, hB_sub, hCs_sub, hCs_card,
        hA_p, hB_p, hbal, hphi_j, hadj_Cs⟩
      -- From phiVal > 0 deduce rectEdges E A B > 0
      have hphi_pos : 0 < phiVal E A₀ B₀ R A B :=
        lt_of_lt_of_le (Real.exp_pos _) hphi_j
      have he_pos : 0 < rectEdges E A B := by
        by_contra h0
        have he0 : rectEdges E A B = 0 := Nat.eq_zero_of_not_pos h0
        rw [phiVal_eq_of_pos E A₀ B₀ R hA_p hB_p, he0, Nat.cast_zero, zero_div,
          zero_pow (by omega : R ≠ 0), mul_zero] at hphi_pos
        exact lt_irrefl 0 hphi_pos
      -- Bound |Cs| ≤ (b / 4) |C|
      have hCs_bound : (Cs.card : ℝ) ≤ (b / 4) * (C.card : ℝ) := by
        rw [hCs_card]
        have h1 : (j : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hj_le
        have h2 : (n : ℝ) ≤ (C.card : ℝ) := Nat.cast_le.mpr hC
        have h3 : (t : ℝ) ≤ (b / 4) * (n : ℝ) := by
          dsimp [b]; linarith [hn_used]
        calc
          (j : ℝ) ≤ (t : ℝ) := h1
          _ ≤ (b / 4) * (n : ℝ) := h3
          _ ≤ (b / 4) * (C.card : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      -- Select unused extension vertex c ∈ C \ Cs
      have hcodeg_2b : ∀ p ∈ E, (2 * b) * (C.card : ℝ) ≤
          ((C.filter (fun c => G.Adj p.1 c ∧ G.Adj p.2 c)).card : ℝ) := by
        intro p hp
        have : 2 * b = τ := by dsimp [b]; ring
        rw [this]
        exact hE_codeg p hp
      rcases exists_unused_extension_vertex G E hbal he_pos hC_pos hCs_sub hCs_bound
        hcodeg_2b hb0 hb1 hLb hR_ge1 (by linarith : 3 * L ≤ (R : ℝ)) with ⟨c, hc_mem, hc_prod⟩
      let A_plus := A.filter (fun a => G.Adj a c)
      let B_plus := B.filter (fun b' => G.Adj b' c)
      -- Density lower bound on (A_plus, B_plus) via asymmetric_complement_density_bound
      have hAp_pos : 0 < A_plus.card := by
        by_contra h0
        have ha0 : A_plus.card = 0 := Nat.eq_zero_of_not_pos h0
        dsimp [A_plus] at ha0
        rw [ha0] at hc_prod; norm_num at hc_prod; linarith
      have hBp_pos : 0 < B_plus.card := by
        by_contra h0
        have hb0' : B_plus.card = 0 := Nat.eq_zero_of_not_pos h0
        dsimp [B_plus] at hb0'
        rw [hb0'] at hc_prod; norm_num at hc_prod; linarith
      let u : ℝ := (4 * L) / ((R : ℝ) * Real.sqrt b)
      have hu0 : 0 ≤ u := by dsimp [u]; positivity
      have hu12 : u ≤ 1 / 2 := by
        dsimp [u]
        rw [div_le_iff₀ (mul_pos (by exact_mod_cast (by omega : 0 < R)) hsqrtb_pos)]
        have := (div_le_iff₀ hsqrtb_pos).mp h8L_le_R
        linarith
      have hd_plus := asymmetric_complement_density_bound E hbal
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA_p hB_p
        hR_ge2 hb0 hb1 hL1 hLb (by linarith : 2 * L ≤ (R : ℝ)) hc_prod
      -- Potential drop on (A_plus, B_plus)
      have hphi_plus : phiVal E A₀ B₀ R A B * Real.exp (-(9 * L) / Real.sqrt b) ≤
          phiVal E A₀ B₀ R A_plus B_plus := by
        rw [phiVal_eq_of_pos E A₀ B₀ R hA_p hB_p,
          phiVal_eq_of_pos E A₀ B₀ R hAp_pos hBp_pos]
        let dAB : ℝ := (rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))
        let dPl : ℝ := (rectEdges E A_plus B_plus : ℝ) / ((A_plus.card : ℝ) * (B_plus.card : ℝ))
        have hdAB_nn : 0 ≤ dAB := by positivity
        have h1u_nn : 0 ≤ 1 - u := by linarith
        have hdPl_pow : (dAB * (1 - u)) ^ R ≤ dPl ^ R :=
          pow_le_pow_left₀ (mul_nonneg hdAB_nn h1u_nn) hd_plus R
        have harea_plus : ((A_plus.card : ℝ) * (B_plus.card : ℝ)) /
            ((A₀.card : ℝ) * (B₀.card : ℝ)) ≥
            (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * b := by
          have hab_pos : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
          have hab0_pos : 0 < (A₀.card : ℝ) * (B₀.card : ℝ) := by positivity
          have hxy : b * ((A.card : ℝ) * (B.card : ℝ)) ≤ (A_plus.card : ℝ) * (B_plus.card : ℝ) := by
            have hdiv_mul : (((A_plus.card : ℝ) / (A.card : ℝ)) *
                ((B_plus.card : ℝ) / (B.card : ℝ))) =
                ((A_plus.card : ℝ) * (B_plus.card : ℝ)) / ((A.card : ℝ) * (B.card : ℝ)) :=
              div_mul_div_comm _ _ _ _
            rw [hdiv_mul, le_div_iff₀ hab_pos] at hc_prod
            exact hc_prod
          calc
            (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * b
              = (b * ((A.card : ℝ) * (B.card : ℝ))) / ((A₀.card : ℝ) * (B₀.card : ℝ)) := by ring
            _ ≤ ((A_plus.card : ℝ) * (B_plus.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ)) :=
                div_le_div_of_nonneg_right hxy (le_of_lt hab0_pos)
        have hexp_1u : Real.exp (-(8 * L) / Real.sqrt b) ≤ (1 - u) ^ R := by
          have h1 := exp_neg_two_mul_le_one_sub_pow hu0 hu12 R
          have hid : -2 * (R : ℝ) * u = -(8 * L) / Real.sqrt b := by
            dsimp [u]
            have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : 0 < R))
            have hs_ne : Real.sqrt b ≠ 0 := ne_of_gt hsqrtb_pos
            field_simp
            ring
          rwa [hid] at h1
        have hexp_b : Real.exp (-L / Real.sqrt b) ≤ b := by
          have h1 : -L / Real.sqrt b ≤ -Real.log (1 / b) := by
            have hLs : L ≤ L / Real.sqrt b := by
              rw [le_div_iff₀ hsqrtb_pos]
              linarith [mul_le_mul_of_nonneg_left hsqrtb_le12 (le_of_lt hL_pos)]
            have hneg_div : -L / Real.sqrt b = -(L / Real.sqrt b) := neg_div _ _
            linarith
          calc
            Real.exp (-L / Real.sqrt b) ≤ Real.exp (-Real.log (1 / b)) := Real.exp_le_exp.mpr h1
            _ = Real.exp (Real.log b) := by rw [one_div, Real.log_inv, neg_neg]
            _ = b := Real.exp_log hb0
        have hb1u : Real.exp (-(9 * L) / Real.sqrt b) ≤ b * (1 - u) ^ R := by
          calc
            Real.exp (-(9 * L) / Real.sqrt b)
              = Real.exp (-L / Real.sqrt b + -(8 * L) / Real.sqrt b) := by
                  congr 1; ring
            _ = Real.exp (-L / Real.sqrt b) * Real.exp (-(8 * L) / Real.sqrt b) :=
                  Real.exp_add _ _
            _ ≤ b * (1 - u) ^ R :=
                  mul_le_mul hexp_b hexp_1u (Real.exp_nonneg _) (le_of_lt hb0)
        calc
          (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ)) * dAB ^ R) *
              Real.exp (-(9 * L) / Real.sqrt b)
            ≤ (((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ)) * dAB ^ R) *
                (b * (1 - u) ^ R) :=
              mul_le_mul_of_nonneg_left hb1u (by positivity)
          _ = ((((A.card : ℝ) * (B.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * b) *
                (dAB * (1 - u)) ^ R := by rw [mul_pow]; ring
          _ ≤ (((A_plus.card : ℝ) * (B_plus.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) *
                dPl ^ R :=
              mul_le_mul harea_plus hdPl_pow (pow_nonneg (mul_nonneg hdAB_nn h1u_nn) R)
                (by positivity)
      -- Maximize inside (A_plus, B_plus)
      rcases exists_r_balanced_maximizer E A₀ B₀ A_plus B_plus hA₀_pos hB₀_pos
        hAp_pos hBp_pos hR_ge1 with ⟨A_star, hAs_sub, B_star, hBs_sub, hAs_p, hBs_p, hphi_max, hbal_s⟩
      have hc_in_C : c ∈ C := (Finset.mem_sdiff.mp hc_mem).1
      have hc_not_Cs : c ∉ Cs := (Finset.mem_sdiff.mp hc_mem).2
      refine ⟨A_star, B_star, insert c Cs,
        Finset.Subset.trans hAs_sub (Finset.Subset.trans (Finset.filter_subset _ _) hA_sub),
        Finset.Subset.trans hBs_sub (Finset.Subset.trans (Finset.filter_subset _ _) hB_sub),
        Finset.insert_subset_iff.mpr ⟨hc_in_C, hCs_sub⟩,
        by rw [Finset.card_insert_of_notMem hc_not_Cs, hCs_card],
        hAs_p, hBs_p, hbal_s, ?_, ?_⟩
      · calc
          Real.exp (-(Real.log (n : ℝ)) / 4 - (9 * L * ((j + 1 : ℕ) : ℝ)) / Real.sqrt b)
            = Real.exp (-(Real.log (n : ℝ)) / 4 - (9 * L * (j : ℝ)) / Real.sqrt b +
                -(9 * L) / Real.sqrt b) := by
                congr 1; push_cast; ring
          _ = Real.exp (-(Real.log (n : ℝ)) / 4 - (9 * L * (j : ℝ)) / Real.sqrt b) *
                Real.exp (-(9 * L) / Real.sqrt b) := Real.exp_add _ _
          _ ≤ phiVal E A₀ B₀ R A B * Real.exp (-(9 * L) / Real.sqrt b) :=
                mul_le_mul_of_nonneg_right hphi_j (Real.exp_nonneg _)
          _ ≤ phiVal E A₀ B₀ R A_plus B_plus := hphi_plus
          _ ≤ phiVal E A₀ B₀ R A_star B_star := hphi_max
      · intro c' hc'
        rcases Finset.mem_insert.mp hc' with rfl | hc_old
        · exact ⟨fun a ha => (Finset.mem_filter.mp (hAs_sub ha)).2,
                 fun b' hb' => (Finset.mem_filter.mp (hBs_sub hb')).2⟩
        · exact ⟨fun a ha => (hadj_Cs c' hc_old).1 a ((Finset.filter_subset _ _) (hAs_sub ha)),
                 fun b' hb' => (hadj_Cs c' hc_old).2 b' ((Finset.filter_subset _ _) (hBs_sub hb'))⟩
  -- Extract Step t state (A_*, B_*, C_*)
  rcases hiter t (le_refl t) with
    ⟨A_end, B_end, C_end, hAe_sub, hBe_sub, hCe_sub, hCe_card,
     hAe_p, hBe_p, _hbal_e, hphi_t, hadj_Ce⟩
  -- Lower bound phiVal at step t: phiVal ≥ exp(-log n / 2) = 1 / √n
  have ht_ub : (t : ℝ) ≤ (Real.sqrt b * Real.log (n : ℝ)) / (36 * L) := by
    have h := Nat.floor_le (a := coreBlowupCoeff p₀ τ * Real.log (n : ℝ))
      (mul_nonneg (by unfold coreBlowupCoeff; dsimp [L, m0, b] at *; positivity) hlogn_nn)
    calc
      (t : ℝ) ≤ coreBlowupCoeff p₀ τ * Real.log (n : ℝ) := h
      _ = (Real.sqrt b * Real.log (n : ℝ)) / (36 * L) := by
          unfold coreBlowupCoeff; dsimp [L, m0, b]; ring
  have hphi_half : Real.exp (-(Real.log (n : ℝ)) / 2) ≤ phiVal E A₀ B₀ R A_end B_end := by
    have h9Lt : (9 * L * (t : ℝ)) / Real.sqrt b ≤ Real.log (n : ℝ) / 4 := by
      rw [div_le_iff₀ hsqrtb_pos]
      have h1 := mul_le_mul_of_nonneg_left ht_ub (by positivity : 0 ≤ 9 * L)
      have hid : 9 * L * ((Real.sqrt b * Real.log (n : ℝ)) / (36 * L)) =
          (Real.log (n : ℝ) / 4) * Real.sqrt b := by field_simp; ring
      linarith
    refine le_trans (Real.exp_le_exp.mpr ?_) hphi_t
    linarith
  -- Deduce |A_end| ≥ √n, |B_end| ≥ √n, and d(A_end, B_end)^t ≥ exp(-(1/12) log n)
  rw [phiVal_eq_of_pos E A₀ B₀ R hAe_p hBe_p] at hphi_half
  let d_end : ℝ := (rectEdges E A_end B_end : ℝ) / ((A_end.card : ℝ) * (B_end.card : ℝ))
  have hd_end_le1 : d_end ≤ 1 := by
    dsimp [d_end]
    rw [div_le_one (by positivity)]
    have hsub_prod : (A_end ×ˢ B_end).filter (fun p => p ∈ E) ⊆ A_end ×ˢ B_end :=
      Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub_prod
    rw [Finset.card_product] at hcard
    unfold rectEdges
    exact_mod_cast hcard
  have hd_end_nn : 0 ≤ d_end := by positivity
  have hd_pow_le1 : d_end ^ R ≤ 1 := pow_le_one₀ hd_end_nn hd_end_le1
  have hexp_half_sqrt : Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ) = Real.sqrt (n : ℝ) := by
    have hsq_lhs : (Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ)) ^ 2 = (n : ℝ) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      have hid : (2 : ℕ) * (-(Real.log (n : ℝ)) / 2) = -Real.log (n : ℝ) := by push_cast; ring
      rw [hid, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hn_pos)]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn_pos)
      field_simp
    calc
      Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ)
        = Real.sqrt ((Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt (n : ℝ) := by rw [hsq_lhs]
  have hAe_sqrt : Real.sqrt (n : ℝ) ≤ (A_end.card : ℝ) := by
    have hB_frac : (B_end.card : ℝ) / (B₀.card : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hBe_sub)) (by positivity)
    have hA_frac : Real.exp (-(Real.log (n : ℝ)) / 2) ≤ (A_end.card : ℝ) / (A₀.card : ℝ) := by
      calc
        Real.exp (-(Real.log (n : ℝ)) / 2)
          ≤ (((A_end.card : ℝ) * (B_end.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * d_end ^ R :=
              hphi_half
        _ ≤ (((A_end.card : ℝ) / (A₀.card : ℝ)) * ((B_end.card : ℝ) / (B₀.card : ℝ))) * 1 := by
              rw [div_mul_div_comm]
              exact mul_le_mul_of_nonneg_left hd_pow_le1 (by positivity)
        _ ≤ ((A_end.card : ℝ) / (A₀.card : ℝ)) * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hB_frac (by positivity)
        _ = (A_end.card : ℝ) / (A₀.card : ℝ) := mul_one _
    have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hA₀_pos)).mp hA_frac
    calc
      Real.sqrt (n : ℝ) = Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ) := hexp_half_sqrt.symm
      _ ≤ Real.exp (-(Real.log (n : ℝ)) / 2) * (A₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hA₀) (Real.exp_nonneg _)
      _ ≤ (A_end.card : ℝ) := hmul
  have hBe_sqrt : Real.sqrt (n : ℝ) ≤ (B_end.card : ℝ) := by
    have hA_frac : (A_end.card : ℝ) / (A₀.card : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hAe_sub)) (by positivity)
    have hB_frac : Real.exp (-(Real.log (n : ℝ)) / 2) ≤ (B_end.card : ℝ) / (B₀.card : ℝ) := by
      calc
        Real.exp (-(Real.log (n : ℝ)) / 2)
          ≤ (((A_end.card : ℝ) * (B_end.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * d_end ^ R :=
              hphi_half
        _ ≤ (((A_end.card : ℝ) / (A₀.card : ℝ)) * ((B_end.card : ℝ) / (B₀.card : ℝ))) * 1 := by
              rw [div_mul_div_comm]
              exact mul_le_mul_of_nonneg_left hd_pow_le1 (by positivity)
        _ ≤ 1 * ((B_end.card : ℝ) / (B₀.card : ℝ)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right hA_frac (by positivity)
        _ = (B_end.card : ℝ) / (B₀.card : ℝ) := one_mul _
    have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hB₀_pos)).mp hB_frac
    calc
      Real.sqrt (n : ℝ) = Real.exp (-(Real.log (n : ℝ)) / 2) * (n : ℝ) := hexp_half_sqrt.symm
      _ ≤ Real.exp (-(Real.log (n : ℝ)) / 2) * (B₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB₀) (Real.exp_nonneg _)
      _ ≤ (B_end.card : ℝ) := hmul
  -- Density lower bound d_end ≥ exp(-3 L) (since R ≥ 16 and log n < 4 L (R + 1) ≤ 6 L R)
  have hd_end_lb : Real.exp (-3 * L) ≤ d_end := by
    have harea_le1 : ((A_end.card : ℝ) * (B_end.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤ 1 := by
      rw [← div_mul_div_comm]
      have h1 : (A_end.card : ℝ) / (A₀.card : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hAe_sub)) (by positivity)
      have h2 : (B_end.card : ℝ) / (B₀.card : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hBe_sub)) (by positivity)
      nlinarith [show 0 ≤ (B_end.card : ℝ) / (B₀.card : ℝ) by positivity]
    have hdR_lb : Real.exp (-(Real.log (n : ℝ)) / 2) ≤ d_end ^ R := by
      calc
        Real.exp (-(Real.log (n : ℝ)) / 2)
          ≤ (((A_end.card : ℝ) * (B_end.card : ℝ)) / ((A₀.card : ℝ) * (B₀.card : ℝ))) * d_end ^ R :=
              hphi_half
        _ ≤ 1 * d_end ^ R := mul_le_mul_of_nonneg_right harea_le1 (pow_nonneg hd_end_nn R)
        _ = d_end ^ R := one_mul _
    have hlog_le_6LR : -(3 * L * (R : ℝ)) ≤ -(Real.log (n : ℝ)) / 2 := by
      have h1 : Real.log (n : ℝ) < 4 * L * ((R : ℝ) + 1) := by
        have := (sub_lt_iff_lt_add.mp hR_lb_raw)
        have hmul := mul_lt_mul_of_pos_right this (by positivity : 0 < 4 * L)
        have hid : (Real.log (n : ℝ) / (4 * L)) * (4 * L) = Real.log (n : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 4 * L))
        linarith
      have hR1_le : (R : ℝ) + 1 ≤ (3 / 2 : ℝ) * (R : ℝ) := by
        have : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge16
        linarith
      nlinarith
    have hpow : (Real.exp (-3 * L)) ^ R ≤ d_end ^ R := by
      calc
        (Real.exp (-3 * L)) ^ R = Real.exp ((R : ℝ) * (-3 * L)) :=
          (Real.exp_natCast_mul R (-3 * L)).symm
        _ = Real.exp (-(3 * L * (R : ℝ))) := by ring_nf
        _ ≤ Real.exp (-(Real.log (n : ℝ)) / 2) := Real.exp_le_exp.mpr hlog_le_6LR
        _ ≤ d_end ^ R := hdR_lb
    exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) hd_end_nn (by omega : R ≠ 0)).mp hpow
  -- Hence d_end ^ t ≥ exp(-(1/12) log n) (since 3 L t ≤ (3 / 36) √b log n ≤ (1/24) log n ≤ (1/12) log n!)
  have hdt_lb : Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) ≤ d_end ^ t := by
    have h3Lt : -(1 / 12 : ℝ) * Real.log (n : ℝ) ≤ (t : ℝ) * (-3 * L) := by
      have h1 := mul_le_mul_of_nonneg_left ht_ub (by positivity : 0 ≤ 3 * L)
      have hid : 3 * L * ((Real.sqrt b * Real.log (n : ℝ)) / (36 * L)) =
          (Real.sqrt b / 12) * Real.log (n : ℝ) := by
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        calc
          3 * L * ((Real.sqrt b * Real.log (n : ℝ)) / (36 * L))
            = (L / L) * ((Real.sqrt b / 12) * Real.log (n : ℝ)) := by ring
          _ = 1 * ((Real.sqrt b / 12) * Real.log (n : ℝ)) := by rw [div_self hL_ne]
          _ = (Real.sqrt b / 12) * Real.log (n : ℝ) := one_mul _
      have hsb_12 : (Real.sqrt b / 12) * Real.log (n : ℝ) ≤ (1 / 12 : ℝ) * Real.log (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlogn_nn
        linarith
      linarith
    calc
      Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ))
        ≤ Real.exp ((t : ℝ) * (-3 * L)) := Real.exp_le_exp.mpr h3Lt
      _ = (Real.exp (-3 * L)) ^ t := Real.exp_natCast_mul t (-3 * L)
      _ ≤ d_end ^ t := pow_le_pow_left₀ (Real.exp_nonneg _) hd_end_lb t
  -- Apply Step 8 (KST): exists_biclique_of_density
  have hkst_cond : (t : ℝ) ≤ (B_end.card : ℝ) * (d_end ^ t - ((t : ℝ) ^ 2) / (A_end.card : ℝ)) := by
    have hfrac_le : ((t : ℝ) ^ 2) / (A_end.card : ℝ) ≤ ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) hAe_sqrt
    have hdiff_lb : Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) -
        ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ) ≤ d_end ^ t - ((t : ℝ) ^ 2) / (A_end.card : ℝ) := by
      linarith
    have hdiff_nn : 0 ≤ Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) -
        ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
      have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      by_contra hneg
      have : Real.sqrt (n : ℝ) *
          (Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) - ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg hsqrt_pos (lt_of_not_ge hneg)
      dsimp [t] at hn_kst ht_pos_r
      linarith
    calc
      (t : ℝ) ≤ Real.sqrt (n : ℝ) *
          (Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) - ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ)) := hn_kst
      _ ≤ (B_end.card : ℝ) * (d_end ^ t - ((t : ℝ) ^ 2) / (A_end.card : ℝ)) :=
          mul_le_mul hBe_sqrt hdiff_lb hdiff_nn (by positivity)
  rcases exists_biclique_of_density E A_end B_end ht_pos hAe_p hBe_p hkst_cond with
    ⟨S, hS_sub, T, hT_sub, hS_card, hT_card, hST_E⟩
  -- Assemble K_{t, t, t} = (S, T, C_end)!
  refine ⟨S, T, C_end, hS_card, hT_card, hCe_card,
    Disjoint.mono (Finset.Subset.trans hS_sub hAe_sub) (Finset.Subset.trans hT_sub hBe_sub) hdAB,
    Disjoint.mono (Finset.Subset.trans hS_sub hAe_sub) hCe_sub hdAC,
    Disjoint.mono (Finset.Subset.trans hT_sub hBe_sub) hCe_sub hdBC,
    fun a ha b' hb' => hE_adj (a, b') (hST_E a ha b' hb'),
    fun a ha c hc => (hadj_Ce c hc).1 a (hS_sub ha),
    fun b' hb' c hc => (hadj_Ce c hc).2 b' (hT_sub hb')⟩

end NikiforovBlowupOneThird
