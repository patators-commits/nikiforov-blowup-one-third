module

public import NikiforovBlowupOneThird.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finite Double-Counting Kővári–Sós–Turán Closure (Step 8)

Self-contained, probability-free finite double-counting proof that any bipartite graph
`(A, B)` of edge density `d = e(A, B) / (|A||B|)` satisfying
`|B| * (d^t - t^2 / |A|) ≥ t` contains a complete `t × t` biclique `S × T ⊆ E`.
-/

namespace NikiforovBlowupOneThird

open scoped BigOperators

/-- Self-contained power-sum inequality `(∑_{b ∈ B} g(b))^k ≤ |B|^{k - 1} * ∑_{b ∈ B} g(b)^k`
for `k ≥ 1` and nonnegative `g`, proved via Chebyshev's monotone pairing on `B × B`. -/
lemma sum_pow_le_card_pow_mul_sum_pow {α : Type*} (B : Finset α) (g : α → ℝ)
    (hg : ∀ b ∈ B, 0 ≤ g b) :
    ∀ {k : ℕ}, 1 ≤ k →
      (∑ b ∈ B, g b) ^ k ≤ (B.card : ℝ) ^ (k - 1) * ∑ b ∈ B, (g b) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hih := ih hm_pos
      -- Chebyshev pairing: (g b1 - g b2) * (g b1 ^ m - g b2 ^ m) ≥ 0
      have hpair : ∀ b1 ∈ B, ∀ b2 ∈ B,
          g b1 * (g b2) ^ m + g b2 * (g b1) ^ m ≤
            (g b1) ^ (m + 1) + (g b2) ^ (m + 1) := by
        intro b1 hb1 b2 hb2
        have h1 := hg b1 hb1
        have h2 := hg b2 hb2
        have hprod : 0 ≤ (g b1 - g b2) * ((g b1) ^ m - (g b2) ^ m) := by
          rcases le_total (g b1) (g b2) with hle | hge
          · have hpow : (g b1) ^ m ≤ (g b2) ^ m := pow_le_pow_left₀ h1 hle m
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hpow)
          · have hpow : (g b2) ^ m ≤ (g b1) ^ m := pow_le_pow_left₀ h2 hge m
            exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hpow)
        have hexp : (g b1 - g b2) * ((g b1) ^ m - (g b2) ^ m) =
            (g b1) ^ (m + 1) + (g b2) ^ (m + 1) -
              (g b1 * (g b2) ^ m + g b2 * (g b1) ^ m) := by
          simp only [pow_succ]; ring
        linarith
      have hsum2 : ∑ b1 ∈ B, ∑ b2 ∈ B, (g b1 * (g b2) ^ m + g b2 * (g b1) ^ m) ≤
          ∑ b1 ∈ B, ∑ b2 ∈ B, ((g b1) ^ (m + 1) + (g b2) ^ (m + 1)) := by
        refine Finset.sum_le_sum fun b1 hb1 => ?_
        exact Finset.sum_le_sum fun b2 hb2 => hpair b1 hb1 b2 hb2
      have hlhs : ∑ b1 ∈ B, ∑ b2 ∈ B, (g b1 * (g b2) ^ m + g b2 * (g b1) ^ m) =
          2 * (∑ b ∈ B, g b) * (∑ b ∈ B, (g b) ^ m) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
        ring
      have hrhs : ∑ b1 ∈ B, ∑ b2 ∈ B, ((g b1) ^ (m + 1) + (g b2) ^ (m + 1)) =
          2 * (B.card : ℝ) * (∑ b ∈ B, (g b) ^ (m + 1)) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      rw [hlhs, hrhs] at hsum2
      have hcheb : (∑ b ∈ B, g b) * (∑ b ∈ B, (g b) ^ m) ≤
          (B.card : ℝ) * (∑ b ∈ B, (g b) ^ (m + 1)) := by linarith
      have hsum_nn : 0 ≤ ∑ b ∈ B, g b := Finset.sum_nonneg hg
      have hB_pow_nn : 0 ≤ (B.card : ℝ) ^ (m - 1) := by positivity
      calc
        (∑ b ∈ B, g b) ^ (m + 1)
          = (∑ b ∈ B, g b) ^ m * (∑ b ∈ B, g b) := pow_succ _ _
        _ ≤ ((B.card : ℝ) ^ (m - 1) * ∑ b ∈ B, (g b) ^ m) * (∑ b ∈ B, g b) :=
            mul_le_mul_of_nonneg_right hih hsum_nn
        _ = (B.card : ℝ) ^ (m - 1) * ((∑ b ∈ B, g b) * ∑ b ∈ B, (g b) ^ m) := by ring
        _ ≤ (B.card : ℝ) ^ (m - 1) * ((B.card : ℝ) * ∑ b ∈ B, (g b) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hcheb hB_pow_nn
        _ = ((B.card : ℝ) ^ (m - 1) * (B.card : ℝ)) * ∑ b ∈ B, (g b) ^ (m + 1) := by ring
        _ = (B.card : ℝ) ^ m * ∑ b ∈ B, (g b) ^ (m + 1) := by
            congr 1
            conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]

/-- Exact cardinality of `{f : Fin t → α | f i = f j}` for `i ≠ j`: fixing `f i` to equal `f j`
gives `|α|^{t - 1}` functions. -/
lemma card_eq_at_pair {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (i j : Fin t) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin t → α)).filter (fun f => f i = f j)).card ≤
      (Fintype.card α) ^ (t - 1) := by
  have ht : 1 ≤ t := Fin.pos i
  -- Map f ↦ restriction to {k : Fin t // k ≠ i}
  let SubIdx := {k : Fin t // k ≠ i}
  have hcard_sub : Fintype.card SubIdx = t - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let restrict : (Fin t → α) → (SubIdx → α) := fun f k => f k.1
  have hinj : Set.InjOn restrict ↑((Finset.univ : Finset (Fin t → α)).filter (fun f => f i = f j)) := by
    intro f1 hf1 f2 hf2 heq
    have hf1' : f1 i = f1 j := (Finset.mem_filter.mp hf1).2
    have hf2' : f2 i = f2 j := (Finset.mem_filter.mp hf2).2
    funext k
    by_cases hki : k = i
    · subst hki
      have hji : j ≠ k := hij.symm
      have hj_eq := congr_fun heq ⟨j, hji⟩
      dsimp [restrict] at hj_eq
      rw [hf1', hj_eq, hf2']
    · exact congr_fun heq ⟨k, hki⟩
  calc
    ((Finset.univ : Finset (Fin t → α)).filter (fun f => f i = f j)).card
      ≤ (Finset.univ : Finset (SubIdx → α)).card :=
        Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card (SubIdx → α) := Finset.card_univ
    _ = (Fintype.card α) ^ (Fintype.card SubIdx) := Fintype.card_fun
    _ = (Fintype.card α) ^ (t - 1) := by rw [hcard_sub]

/-- Upper bound on non-injective `t`-tuples in `A`: at most `t^2 * |A|^{t - 1}`. -/
lemma card_not_injective_le {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) :
    ((Finset.univ : Finset (Fin t → α)).filter
      (fun f => ¬ (∀ i j : Fin t, f i = f j → i = j))).card ≤
      t ^ 2 * (Fintype.card α) ^ (t - 1) := by
  let pairs := (Finset.univ : Finset (Fin t × Fin t)).filter (fun p => p.1 ≠ p.2)
  have hsub : (Finset.univ : Finset (Fin t → α)).filter
      (fun f => ¬ (∀ i j : Fin t, f i = f j → i = j)) ⊆
      pairs.biUnion (fun p => (Finset.univ : Finset (Fin t → α)).filter (fun f => f p.1 = f p.2)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hex : ∃ i j : Fin t, f i = f j ∧ i ≠ j := by
      by_contra hno
      apply hf
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hij, hne⟩
    rcases hex with ⟨i, j, heq, hij⟩
    rw [Finset.mem_biUnion]
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  calc
    ((Finset.univ : Finset (Fin t → α)).filter
      (fun f => ¬ (∀ i j : Fin t, f i = f j → i = j))).card
      ≤ (pairs.biUnion (fun p =>
          (Finset.univ : Finset (Fin t → α)).filter (fun f => f p.1 = f p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs,
          ((Finset.univ : Finset (Fin t → α)).filter (fun f => f p.1 = f p.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, (Fintype.card α) ^ (t - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact card_eq_at_pair p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = pairs.card * (Fintype.card α) ^ (t - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ t ^ 2 * (Fintype.card α) ^ (t - 1) := by
        refine Nat.mul_le_mul_right _ ?_
        calc
          pairs.card ≤ (Finset.univ : Finset (Fin t × Fin t)).card :=
            Finset.card_filter_le _ _
          _ = t * t := by simp
          _ = t ^ 2 := (sq t).symm

/-- **Finite Double-Counting Kővári–Sós–Turán Biclique Lemma (Step 8)**:
if `A, B` are nonempty finite vertex sets, `t ≥ 1`, `d = e(A, B) / (|A||B|)`, and
`t ≤ |B| * (d^t - t^2 / |A|)`, then there exist `S ⊆ A` and `T ⊆ B` with
`|S| = t`, `|T| = t`, and `S × T ⊆ E`. -/
theorem exists_biclique_of_density {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (A B : Finset V) {t : ℕ}
    (ht : 1 ≤ t) (hA : 0 < A.card) (hB : 0 < B.card)
    (hbound : (t : ℝ) ≤ (B.card : ℝ) *
      (((rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))) ^ t -
        ((t : ℝ) ^ 2) / (A.card : ℝ))) :
    ∃ S ⊆ A, ∃ T ⊆ B, S.card = t ∧ T.card = t ∧ ∀ a ∈ S, ∀ b ∈ T, (a, b) ∈ E := by
  let Ω := Fin t → ↥A
  have hcard_A_sub : Fintype.card ↥A = A.card := Fintype.card_coe A
  have hcard_Ω : Fintype.card Ω = A.card ^ t := by
    dsimp [Ω]; rw [Fintype.card_fun, Fintype.card_fin, hcard_A_sub]
  let commonNbrs : Ω → Finset V :=
    fun f => B.filter (fun b => ∀ i : Fin t, ((f i : V), b) ∈ E)
  let degA : V → ℕ := fun b => (A.filter (fun a => (a, b) ∈ E)).card
  -- Fubini identity: ∑_{f : Ω} |commonNbrs f| = ∑_{b ∈ B} degA(b)^t
  have hfubini : (∑ f : Ω, (commonNbrs f).card) = ∑ b ∈ B, (degA b) ^ t := by
    calc
      (∑ f : Ω, (commonNbrs f).card)
        = ∑ f : Ω, ∑ b ∈ B, (if ∀ i : Fin t, ((f i : V), b) ∈ E then 1 else 0) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            dsimp [commonNbrs]
            rw [Finset.card_filter]
      _ = ∑ b ∈ B, ∑ f : Ω, (if ∀ i : Fin t, ((f i : V), b) ∈ E then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ b ∈ B, (degA b) ^ t := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.card_filter]
            let N_b := A.filter (fun a => (a, b) ∈ E)
            have hbij : ((Finset.univ : Finset Ω).filter
                (fun f => ∀ i : Fin t, ((f i : V), b) ∈ E)).card =
                (Finset.univ : Finset (Fin t → ↥N_b)).card := by
              refine Finset.card_bij
                (fun f hf i => ⟨(f i : V), Finset.mem_filter.mpr
                  ⟨(f i).2, (Finset.mem_filter.mp hf).2 i⟩⟩)
                (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro f1 _ f2 _ heq
                funext i
                exact Subtype.ext (congr_arg (Subtype.val : ↥N_b → V) (congr_fun heq i))
              · intro g _
                refine ⟨fun i => ⟨(g i : V), (Finset.mem_filter.mp (g i).2).1⟩, ?_, ?_⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun i => (Finset.mem_filter.mp (g i).2).2⟩
                · funext i; apply Subtype.ext; rfl
            rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  -- Sum of degA(b) over b ∈ B equals rectEdges E A B
  have hsum_deg : (∑ b ∈ B, degA b) = rectEdges E A B := by
    unfold rectEdges degA
    symm
    calc
      ((A ×ˢ B).filter (fun p => p ∈ E)).card
        = ∑ p ∈ A ×ˢ B, (if p ∈ E then 1 else 0) := Finset.card_filter _ _
      _ = ∑ a ∈ A, ∑ b ∈ B, (if (a, b) ∈ E then 1 else 0) :=
            Finset.sum_product (s := A) (t := B) (f := fun p => if p ∈ E then 1 else 0)
      _ = ∑ b ∈ B, ∑ a ∈ A, (if (a, b) ∈ E then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ B, (A.filter (fun a => (a, b) ∈ E)).card := by
            refine Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
  -- Power-mean lower bound on ∑_f |commonNbrs f|
  let aR : ℝ := (A.card : ℝ)
  let bR : ℝ := (B.card : ℝ)
  let d : ℝ := (rectEdges E A B : ℝ) / (aR * bR)
  have haR_pos : 0 < aR := Nat.cast_pos.mpr hA
  have hbR_pos : 0 < bR := Nat.cast_pos.mpr hB
  have htotal_lb : bR * d ^ t * aR ^ t ≤ ∑ f : Ω, ((commonNbrs f).card : ℝ) := by
    have hfub_r : (∑ f : Ω, ((commonNbrs f).card : ℝ)) = ∑ b ∈ B, ((degA b : ℝ)) ^ t := by
      exact_mod_cast hfubini
    rw [hfub_r]
    have hpm := sum_pow_le_card_pow_mul_sum_pow B (fun b => (degA b : ℝ))
      (fun _ _ => Nat.cast_nonneg _) ht
    have hsum_deg_r : (∑ b ∈ B, (degA b : ℝ)) = (rectEdges E A B : ℝ) := by
      exact_mod_cast hsum_deg
    rw [hsum_deg_r] at hpm
    have hd_eq : (rectEdges E A B : ℝ) = d * aR * bR := by
      dsimp [d]; field_simp
    have hb_split : bR ^ t = bR ^ (t - 1) * bR := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    have hmul_b := mul_le_mul_of_nonneg_left hpm (le_of_lt hbR_pos)
    have hlhs_id : bR * (rectEdges E A B : ℝ) ^ t = bR ^ (t - 1) * (bR * (bR * d ^ t * aR ^ t)) := by
      rw [hd_eq, mul_pow, mul_pow, hb_split]; ring
    rw [hlhs_id] at hmul_b
    have hpos_pref : 0 < bR ^ (t - 1) * bR := mul_pos (pow_pos hbR_pos _) hbR_pos
    have hrew : bR * (bR ^ (t - 1) * ∑ b ∈ B, ((degA b : ℝ)) ^ t) =
        (bR ^ (t - 1) * bR) * ∑ b ∈ B, ((degA b : ℝ)) ^ t := by ring
    have hrew2 : bR ^ (t - 1) * (bR * (bR * d ^ t * aR ^ t)) =
        (bR ^ (t - 1) * bR) * (bR * d ^ t * aR ^ t) := by ring
    rw [hrew, hrew2] at hmul_b
    exact le_of_mul_le_mul_left hmul_b hpos_pref
  -- Separate injective vs non-injective tuples (computable predicate on Fin t → ↥A)
  let isInj : Ω → Prop := fun f => ∀ i j : Fin t, f i = f j → i = j
  let injSet := (Finset.univ : Finset Ω).filter isInj
  let nonInjSet := (Finset.univ : Finset Ω).filter (fun f => ¬ isInj f)
  have hsplit_sum : (∑ f : Ω, ((commonNbrs f).card : ℝ)) =
      (∑ f ∈ injSet, ((commonNbrs f).card : ℝ)) +
        (∑ f ∈ nonInjSet, ((commonNbrs f).card : ℝ)) := by
    dsimp [injSet, nonInjSet]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ isInj
      (fun f => ((commonNbrs f).card : ℝ))).symm
  have hnoninj_ub : (∑ f ∈ nonInjSet, ((commonNbrs f).card : ℝ)) ≤
      bR * ((t : ℝ) ^ 2) * aR ^ (t - 1) := by
    have hcard_ni : (nonInjSet.card : ℝ) ≤ ((t : ℝ) ^ 2) * aR ^ (t - 1) := by
      have hnat := card_not_injective_le (α := ↥A) t
      rw [hcard_A_sub] at hnat
      dsimp [nonInjSet, isInj, aR]
      exact_mod_cast hnat
    calc
      (∑ f ∈ nonInjSet, ((commonNbrs f).card : ℝ))
        ≤ ∑ _f ∈ nonInjSet, bR := by
            refine Finset.sum_le_sum fun f _ => ?_
            exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ = (nonInjSet.card : ℝ) * bR := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((t : ℝ) ^ 2) * aR ^ (t - 1)) * bR := mul_le_mul_of_nonneg_right hcard_ni (le_of_lt hbR_pos)
      _ = bR * ((t : ℝ) ^ 2) * aR ^ (t - 1) := by ring
  have hinj_lb : (t : ℝ) * aR ^ t ≤ ∑ f ∈ injSet, ((commonNbrs f).card : ℝ) := by
    have ha_split : aR ^ t = aR ^ (t - 1) * aR := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    have hmul_a := mul_le_mul_of_nonneg_right hbound (pow_nonneg (le_of_lt haR_pos) t)
    have hrhs_id : bR * (d ^ t - ((t : ℝ) ^ 2) / aR) * aR ^ t =
        bR * d ^ t * aR ^ t - bR * ((t : ℝ) ^ 2) * aR ^ (t - 1) := by
      rw [mul_sub, sub_mul]
      congr 1
      rw [ha_split]; field_simp
    rw [hrhs_id] at hmul_a
    linarith
  -- Pigeonhole over injSet: cannot have all f ∈ injSet with |commonNbrs f| ≤ t - 1!
  have hex_f : ∃ f ∈ injSet, t ≤ (commonNbrs f).card := by
    by_contra hall
    have hall' : ∀ f ∈ injSet, (commonNbrs f).card < t :=
      fun f hf => lt_of_not_ge fun hge => hall ⟨f, hf, hge⟩
    have hub : (∑ f ∈ injSet, ((commonNbrs f).card : ℝ)) ≤ ((t - 1 : ℕ) : ℝ) * aR ^ t := by
      have hcard_inj : (injSet.card : ℝ) ≤ aR ^ t := by
        have h1 : injSet.card ≤ Fintype.card Ω := Finset.card_le_univ _
        rw [hcard_Ω] at h1
        dsimp [aR]
        exact_mod_cast h1
      calc
        (∑ f ∈ injSet, ((commonNbrs f).card : ℝ))
          ≤ ∑ _f ∈ injSet, ((t - 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun f hf => ?_
              have hlt : (commonNbrs f).card < t := hall' f hf
              exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt)
        _ = (injSet.card : ℝ) * ((t - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ aR ^ t * ((t - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcard_inj (Nat.cast_nonneg _)
        _ = ((t - 1 : ℕ) : ℝ) * aR ^ t := by ring
    have hstrict : ((t - 1 : ℕ) : ℝ) * aR ^ t < (t : ℝ) * aR ^ t := by
      refine mul_lt_mul_of_pos_right ?_ (pow_pos haR_pos t)
      exact_mod_cast Nat.sub_one_lt (by omega : t ≠ 0)
    linarith
  rcases hex_f with ⟨f, hf_inj_mem, hf_card⟩
  have hf_inj : Function.Injective f := (Finset.mem_filter.mp hf_inj_mem).2
  -- Extract S = image of f in V, and T ⊆ commonNbrs f of card t!
  let S : Finset V := Finset.univ.image (fun i : Fin t => (f i : V))
  have hS_sub : S ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (f i).2
  have hS_card : S.card = t := by
    dsimp [S]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j heq
      exact hf_inj (Subtype.ext heq)
  rcases Finset.exists_subset_card_eq hf_card with ⟨T, hT_sub, hT_card⟩
  have hTB : T ⊆ B := fun b hb => (Finset.mem_filter.mp (hT_sub hb)).1
  refine ⟨S, hS_sub, T, hTB, hS_card, hT_card, ?_⟩
  intro a ha b hb
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  exact (Finset.mem_filter.mp (hT_sub hb)).2 i

end NikiforovBlowupOneThird
