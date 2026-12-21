module

public import NikiforovBlowupOneThird.Defs
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# Asymmetric Two-Rectangle Complement Lemma and Division-Free `R`-Balance Bounds

Proves the key analytic estimates breaking the `a^{1/2}` barrier without fractional-exponent
calculus (`Real.rpow` derivatives), using only natural-number powers `^ R`, Bernoulli's
inequality (`one_add_mul_le_pow`), and `Real.add_one_le_exp`.
-/

namespace NikiforovBlowupOneThird

/-- Elementary upper bound `exp u ≤ 1 + 2 u` valid for all `u ∈ [0, 1/2]`. -/
lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hneg : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have hpoly : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h12 : 0 ≤ 1 + 2 * u := by linarith
  have hmul : (1 - u) * (1 + 2 * u) ≤ Real.exp (-u) * (1 + 2 * u) :=
    mul_le_mul_of_nonneg_right hneg h12
  have hexp_pos : 0 ≤ Real.exp u := Real.exp_nonneg u
  calc
    Real.exp u = Real.exp u * 1 := (mul_one _).symm
    _ ≤ Real.exp u * ((1 - u) * (1 + 2 * u)) := mul_le_mul_of_nonneg_left hpoly hexp_pos
    _ ≤ Real.exp u * (Real.exp (-u) * (1 + 2 * u)) := mul_le_mul_of_nonneg_left hmul hexp_pos
    _ = (Real.exp u * Real.exp (-u)) * (1 + 2 * u) := by ring
    _ = Real.exp (u + -u) * (1 + 2 * u) := by rw [← Real.exp_add]
    _ = 1 + 2 * u := by simp

/-- Elementary lower bound `exp (-2 R u) ≤ (1 - u)^R` valid for all `u ∈ [0, 1/2]` and `R : ℕ`. -/
lemma exp_neg_two_mul_le_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (R : ℕ) :
    Real.exp (-2 * (R : ℝ) * u) ≤ (1 - u) ^ R := by
  have h1 : 1 + u ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    linarith
  have h1_nn : 0 ≤ 1 + u := by linarith
  have hsq : (1 + u) ^ 2 ≤ Real.exp (2 * u) := by
    calc
      (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ h1_nn h1 2
      _ = Real.exp u * Real.exp u := sq _
      _ = Real.exp (u + u) := (Real.exp_add u u).symm
      _ = Real.exp (2 * u) := by ring_nf
  have hpoly : (1 : ℝ) ≤ (1 - u) * (1 + u) ^ 2 := by
    have hquad : 0 ≤ 1 - u - u ^ 2 := by nlinarith
    have hprod : 0 ≤ u * (1 - u - u ^ 2) := mul_nonneg hu0 hquad
    linarith [show (1 - u) * (1 + u) ^ 2 = 1 + u * (1 - u - u ^ 2) by ring]
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hmul : (1 - u) * (1 + u) ^ 2 ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left hsq h1u_nn
  have hstep : Real.exp (-2 * u) ≤ 1 - u := by
    have hexp_nn : 0 ≤ Real.exp (-2 * u) := Real.exp_nonneg _
    calc
      Real.exp (-2 * u) = Real.exp (-2 * u) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-2 * u) * ((1 - u) * (1 + u) ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly hexp_nn
      _ ≤ Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u)) :=
        mul_le_mul_of_nonneg_left hmul hexp_nn
      _ = (1 - u) * (Real.exp (-2 * u) * Real.exp (2 * u)) := by ring
      _ = (1 - u) * Real.exp (-2 * u + 2 * u) := by rw [← Real.exp_add]
      _ = 1 - u := by simp
  calc
    Real.exp (-2 * (R : ℝ) * u) = Real.exp ((R : ℝ) * (-2 * u)) := by ring_nf
    _ = (Real.exp (-2 * u)) ^ R := Real.exp_natCast_mul R (-2 * u)
    _ ≤ (1 - u) ^ R := pow_le_pow_left₀ (Real.exp_nonneg _) hstep R

/-- Core natural-power Bernoulli inequality `(1 - x)^{R - 1} ≤ (1 - x + x / R)^R` for `R ≥ 2` and `x ∈ [0, 1]`. -/
lemma one_sub_pow_pred_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {R : ℕ} (hR : 2 ≤ R) :
    (1 - x) ^ (R - 1) ≤ (1 - x + x / (R : ℝ)) ^ R := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hR)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · have hpred_ne : R - 1 ≠ 0 := by omega
    rw [sub_self, zero_pow hpred_ne]
    positivity
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr hlt
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x_pos
    let z : ℝ := x / ((R : ℝ) * (1 - x))
    have hz_nn : -2 ≤ z := by
      have : 0 ≤ z := div_nonneg hx0 (mul_nonneg (le_of_lt hR_pos) (le_of_lt h1x_pos))
      linarith
    have hbern : 1 + (R : ℝ) * z ≤ (1 + z) ^ R := one_add_mul_le_pow hz_nn R
    have hid1 : 1 + (R : ℝ) * z = 1 / (1 - x) := by
      dsimp [z]
      field_simp
      ring
    have hid2 : (1 - x) * (1 + z) = 1 - x + x / (R : ℝ) := by
      dsimp [z]
      field_simp
    rw [hid1] at hbern
    have hR_split : (1 - x) ^ R = (1 - x) ^ (R - 1) * (1 - x) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ R), pow_succ]
    calc
      (1 - x) ^ (R - 1) = (1 - x) ^ (R - 1) * ((1 - x) * (1 / (1 - x))) := by
        field_simp
      _ = (1 - x) ^ R * (1 / (1 - x)) := by rw [hR_split]; ring
      _ ≤ (1 - x) ^ R * (1 + z) ^ R :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (le_of_lt h1x_pos) R)
      _ = ((1 - x) * (1 + z)) ^ R := (mul_pow (1 - x) (1 + z) R).symm
      _ = (1 - x + x / (R : ℝ)) ^ R := by rw [hid2]

/-- Core natural-power product bound `(x (1 - y))^{R - 1} ≤ (x (1 - y + (y + 2 log(1/x))/R))^R`
for `R ≥ 2`, `x ∈ (0, 1]`, `y ∈ [0, 1]`, and `2 log(1/x) ≤ R`. -/
lemma prod_one_sub_pow_pred_le {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {R : ℕ} (hR : 2 ≤ R)
    (hlog : 2 * Real.log (1 / x) ≤ (R : ℝ)) :
    (x * (1 - y)) ^ (R - 1) ≤
      (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ))) ^ R := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hR)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hy_part : (1 - y) ^ (R - 1) ≤ (1 - y + y / (R : ℝ)) ^ R :=
    one_sub_pow_pred_le hy0 hy1 hR
  let u : ℝ := Real.log (1 / x) / (R : ℝ)
  have h1x_ge : (1 : ℝ) ≤ 1 / x := one_le_div hx0 |>.mpr hx1
  have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg h1x_ge
  have hu0 : 0 ≤ u := div_nonneg hlog_nn (le_of_lt hR_pos)
  have hu1 : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_iff₀ hR_pos]
    linarith
  have hexp_u : Real.exp u ≤ 1 + 2 * u := exp_le_one_add_two_mul hu0 hu1
  have hx_part : x ^ (R - 1) ≤ (x * (1 + 2 * u)) ^ R := by
    have hpow : (Real.exp u) ^ R ≤ (1 + 2 * u) ^ R :=
      pow_le_pow_left₀ (Real.exp_nonneg u) hexp_u R
    have hexp_id : (Real.exp u) ^ R = 1 / x := by
      rw [← Real.exp_natCast_mul]
      have hmul_u : (R : ℝ) * u = Real.log (1 / x) := by
        dsimp [u]
        field_simp
      rw [hmul_u, Real.exp_log (div_pos one_pos hx0)]
    rw [hexp_id] at hpow
    have hxR_split : x ^ R = x ^ (R - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ R), pow_succ]
    calc
      x ^ (R - 1) = x ^ (R - 1) * (x * (1 / x)) := by field_simp
      _ = x ^ R * (1 / x) := by rw [hxR_split]; ring
      _ ≤ x ^ R * (1 + 2 * u) ^ R := mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_of_lt hx0) R)
      _ = (x * (1 + 2 * u)) ^ R := (mul_pow x (1 + 2 * u) R).symm
  have hcomb : (x * (1 - y)) ^ (R - 1) ≤ (x * (1 + 2 * u) * (1 - y + y / (R : ℝ))) ^ R := by
    rw [mul_pow x (1 - y) (R - 1), mul_pow (x * (1 + 2 * u)) (1 - y + y / (R : ℝ)) R]
    exact mul_le_mul hx_part hy_part (pow_nonneg (sub_nonneg.mpr hy1) _)
      (pow_nonneg (mul_nonneg (le_of_lt hx0) (by linarith)) _)
  have hbase_nn : 0 ≤ x * (1 + 2 * u) * (1 - y + y / (R : ℝ)) := by
    refine mul_nonneg (mul_nonneg (le_of_lt hx0) (by linarith)) ?_
    have : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    have : 0 ≤ y / (R : ℝ) := div_nonneg hy0 (le_of_lt hR_pos)
    linarith
  have hbase_le : x * (1 + 2 * u) * (1 - y + y / (R : ℝ)) ≤
      x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ)) := by
    have hyR_le : y / (R : ℝ) ≤ y := div_le_self hy0 hR1
    have h1y_le1 : 1 - y + y / (R : ℝ) ≤ 1 := by linarith
    have h2u_nn : 0 ≤ x * (2 * u) := mul_nonneg (le_of_lt hx0) (by linarith)
    calc
      x * (1 + 2 * u) * (1 - y + y / (R : ℝ))
        = x * (1 - y + y / (R : ℝ)) + x * (2 * u) * (1 - y + y / (R : ℝ)) := by ring
      _ ≤ x * (1 - y + y / (R : ℝ)) + x * (2 * u) * 1 := by
        linarith [mul_le_mul_of_nonneg_left h1y_le1 h2u_nn]
      _ = x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ)) := by
        dsimp [u]
        field_simp
        ring
  exact le_trans hcomb (pow_le_pow_left₀ hbase_nn hbase_le R)

/-- Step 5 threshold helper: if `0 ≤ w ≤ b`, `0 < b ≤ 1`, `log(1/b) ≤ L`, and `3 L ≤ R`,
then `w^{R - 1} ≤ ((3/2) b)^R` (eliminating fractional exponents in vertex selection). -/
lemma small_area_pow_pred_le {w b L : ℝ} {R : ℕ}
    (hw0 : 0 ≤ w) (hwb : w ≤ b) (hb0 : 0 < b) (_hb1 : b ≤ 1)
    (hL : Real.log (1 / b) ≤ L) (hR : 1 ≤ R) (hRL : 3 * L ≤ (R : ℝ)) :
    w ^ (R - 1) ≤ ((3 / 2 : ℝ) * b) ^ R := by
  have hw_le : w ^ (R - 1) ≤ b ^ (R - 1) := pow_le_pow_left₀ hw0 hwb (R - 1)
  have hexp13 : Real.exp ((1 : ℝ) / 3) ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-(1 : ℝ) / 3)
    have h23 : (2 / 3 : ℝ) ≤ Real.exp (-(1 : ℝ) / 3) := by linarith
    have hexp_pos : 0 < Real.exp ((1 : ℝ) / 3) := Real.exp_pos _
    calc
      Real.exp ((1 : ℝ) / 3) = Real.exp ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by ring
      _ ≤ Real.exp ((1 : ℝ) / 3) * (Real.exp (-(1 : ℝ) / 3) * (3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hexp_pos)
        linarith
      _ = (Real.exp ((1 : ℝ) / 3) * Real.exp (-(1 : ℝ) / 3)) * (3 / 2 : ℝ) := by ring
      _ = Real.exp ((1 : ℝ) / 3 + -(1 : ℝ) / 3) * (3 / 2 : ℝ) := by rw [← Real.exp_add]
      _ = 3 / 2 := by rw [show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by ring, Real.exp_zero, one_mul]
  have h1b : 1 / b ≤ (3 / 2 : ℝ) ^ R := by
    have hlog_le : Real.log (1 / b) ≤ (R : ℝ) * ((1 : ℝ) / 3) := by linarith
    calc
      1 / b = Real.exp (Real.log (1 / b)) := (Real.exp_log (div_pos one_pos hb0)).symm
      _ ≤ Real.exp ((R : ℝ) * ((1 : ℝ) / 3)) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.exp ((1 : ℝ) / 3)) ^ R := Real.exp_natCast_mul R ((1 : ℝ) / 3)
      _ ≤ (3 / 2 : ℝ) ^ R := pow_le_pow_left₀ (Real.exp_nonneg _) hexp13 R
  have hbR_split : b ^ R = b ^ (R - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ]
  have hb_step : b ^ (R - 1) ≤ ((3 / 2 : ℝ) * b) ^ R := by
    calc
      b ^ (R - 1) = b ^ (R - 1) * (b * (1 / b)) := by field_simp
      _ = b ^ R * (1 / b) := by rw [hbR_split]; ring
      _ ≤ b ^ R * (3 / 2 : ℝ) ^ R := mul_le_mul_of_nonneg_left h1b (pow_nonneg (le_of_lt hb0) R)
      _ = ((3 / 2 : ℝ) * b) ^ R := by rw [mul_comm (b ^ R), ← mul_pow]
  exact le_trans hw_le hb_step

/-- Exact Finset rectangle complement partition:
`e(A, B) = e(S, T) + e(A \ S, B) + e(S, B \ T)` whenever `S ⊆ A` and `T ⊆ B`. -/
lemma rectEdges_split {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) {A B S T : Finset V} (hS : S ⊆ A) (hT : T ⊆ B) :
    rectEdges E A B = rectEdges E S T + rectEdges E (A \ S) B + rectEdges E S (B \ T) := by
  unfold rectEdges
  have hdisj1 : Disjoint (S ×ˢ T) ((A \ S) ×ˢ B) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    exact (Finset.mem_sdiff.mp hp2.1).2 hp1.1
  have hdisj2 : Disjoint (S ×ˢ T ∪ (A \ S) ×ˢ B) (S ×ˢ (B \ T)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product] at hp2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · rw [Finset.mem_product] at h1
      exact (Finset.mem_sdiff.mp hp2.2).2 h1.2
    · rw [Finset.mem_product] at h2
      exact (Finset.mem_sdiff.mp h2.1).2 hp2.1
  have hunion : A ×ˢ B = (S ×ˢ T ∪ (A \ S) ×ˢ B) ∪ (S ×ˢ (B \ T)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨ha, hb⟩
      by_cases haS : a ∈ S
      · by_cases hbT : b ∈ T
        · exact Or.inl (Or.inl ⟨haS, hbT⟩)
        · exact Or.inr ⟨haS, hb, hbT⟩
      · exact Or.inl (Or.inr ⟨⟨ha, haS⟩, hb⟩)
    · rintro ((⟨haS, hbT⟩ | ⟨⟨ha, _⟩, hb⟩) | ⟨haS, hb, _⟩)
      · exact ⟨hS haS, hT hbT⟩
      · exact ⟨ha, hb⟩
      · exact ⟨hS haS, hb⟩
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1)]

/-- **Asymmetric Two-Rectangle Complement Density Bound** (the key analytic step breaking `a^{1/2}`):
if `(A, B)` is `R`-balanced (`R ≥ 2`) of density `d = e(A, B) / (|A||B|)` and `S ⊆ A`, `T ⊆ B`
have relative sizes `x = |S|/|A|`, `y = |T|/|B|` satisfying `0 < x ≤ y` and `x y ≥ b`
(with `0 < b ≤ 1`, `1 ≤ L`, `log(1/b) ≤ L`, `2 L ≤ R`), then
`d(S, T) ≥ d * (1 - 4 L / (R * √b))`. -/
theorem asymmetric_complement_density_bound_ordered {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) {A B S T : Finset V} {R : ℕ} {b L : ℝ}
    (hbal : IsRBalanced E A B R) (hS : S ⊆ A) (hT : T ⊆ B)
    (hA : 0 < A.card) (hB : 0 < B.card) (hSc : 0 < S.card) (hTc : 0 < T.card)
    (hR : 2 ≤ R) (hb0 : 0 < b) (_hb1 : b ≤ 1) (hL1 : 1 ≤ L)
    (hLb : Real.log (1 / b) ≤ L) (hRL : 2 * L ≤ (R : ℝ))
    (hxy_ord : (S.card : ℝ) / (A.card : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ))
    (hxy_prod : b ≤ ((S.card : ℝ) / (A.card : ℝ)) * ((T.card : ℝ) / (B.card : ℝ))) :
    ((rectEdges E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))) *
      (1 - (4 * L) / ((R : ℝ) * Real.sqrt b)) ≤
      (rectEdges E S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) := by
  let aN : ℝ := (A.card : ℝ)
  let bN : ℝ := (B.card : ℝ)
  let x : ℝ := (S.card : ℝ) / aN
  let y : ℝ := (T.card : ℝ) / bN
  let d : ℝ := (rectEdges E A B : ℝ) / (aN * bN)
  have haN_pos : 0 < aN := Nat.cast_pos.mpr hA
  have hbN_pos : 0 < bN := Nat.cast_pos.mpr hB
  have hab_pos : 0 < aN * bN := mul_pos haN_pos hbN_pos
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hSc) haN_pos
  have hy_pos : 0 < y := div_pos (Nat.cast_pos.mpr hTc) hbN_pos
  have hx_le1 : x ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hS)) (le_of_lt haN_pos)
  have hy_le1 : y ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hT)) (le_of_lt hbN_pos)
  have hd_nn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (le_of_lt hab_pos)
  have hR_ne : R ≠ 0 := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  -- Relative sizes of A \ S and B \ T
  have hcard_AS : ((A \ S).card : ℝ) / aN = 1 - x := by
    rw [Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS)]
    dsimp [x, aN]; field_simp
  have hcard_BT : ((B \ T).card : ℝ) / bN = 1 - y := by
    rw [Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT)]
    dsimp [y, bN]; field_simp
  -- Box 1: (A \ S) × B
  have hbox1 : (rectEdges E (A \ S) B : ℝ) / (aN * bN) ≤ d * (1 - x + x / (R : ℝ)) := by
    have hb1_raw := hbal (A \ S) Finset.sdiff_subset B (Finset.Subset.refl B)
    have hpow : ((rectEdges E (A \ S) B : ℝ) / (aN * bN)) ^ R ≤
        (d * (1 - x + x / (R : ℝ))) ^ R := by
      have hdiv : ((rectEdges E (A \ S) B : ℝ) / (aN * bN)) ^ R ≤ d ^ R * (1 - x) ^ (R - 1) := by
        rw [div_pow, div_pow, ← hcard_AS, div_pow]
        rw [div_le_iff₀ (pow_pos hab_pos R)]
        have hcast_AB : ((A.card * B.card : ℕ) : ℝ) = aN * bN := by push_cast; rfl
        have hcast_ASB : (((A \ S).card * B.card : ℕ) : ℝ) = ((A \ S).card : ℝ) * bN := by
          push_cast; rfl
        rw [hcast_AB, hcast_ASB] at hb1_raw
        have hab_split : (aN * bN) ^ R = (aN * bN) ^ (R - 1) * (aN * bN) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ R), pow_succ]
        have hGoal : (rectEdges E (A \ S) B : ℝ) ^ R * (aN * bN) ^ (R - 1) ≤
            (rectEdges E A B : ℝ) ^ R * (((A \ S).card : ℝ) * bN) ^ (R - 1) := hb1_raw
        have hmul_ab := mul_le_mul_of_nonneg_right hGoal (le_of_lt hab_pos)
        calc
          (rectEdges E (A \ S) B : ℝ) ^ R
            = ((rectEdges E (A \ S) B : ℝ) ^ R * (aN * bN) ^ (R - 1)) * (aN * bN) / (aN * bN) ^ R := by
              rw [hab_split]; field_simp
          _ ≤ ((rectEdges E A B : ℝ) ^ R * (((A \ S).card : ℝ) * bN) ^ (R - 1)) * (aN * bN) / (aN * bN) ^ R :=
              div_le_div_of_nonneg_right hmul_ab (le_of_lt (pow_pos hab_pos R))
          _ = (rectEdges E A B : ℝ) ^ R / (aN * bN) ^ R * (((A \ S).card : ℝ) ^ (R - 1) / aN ^ (R - 1)) *
              (aN * bN) ^ R := by
              rw [mul_pow ((A \ S).card : ℝ) bN (R - 1), hab_split, mul_pow aN bN (R - 1)]
              field_simp
      calc
        ((rectEdges E (A \ S) B : ℝ) / (aN * bN)) ^ R ≤ d ^ R * (1 - x) ^ (R - 1) := hdiv
        _ ≤ d ^ R * (1 - x + x / (R : ℝ)) ^ R :=
          mul_le_mul_of_nonneg_left (one_sub_pow_pred_le (le_of_lt hx_pos) hx_le1 hR) (pow_nonneg hd_nn R)
        _ = (d * (1 - x + x / (R : ℝ))) ^ R := (mul_pow _ _ R).symm
    exact (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hab_pos))
      (mul_nonneg hd_nn (by linarith [sub_nonneg.mpr hx_le1, div_nonneg (le_of_lt hx_pos) (le_of_lt hR_pos)]))
      hR_ne).mp hpow
  -- Box 2: S × (B \ T)
  have hlog_x : Real.log (1 / x) ≤ L := by
    have hxb : b ≤ x := by
      calc b ≤ x * y := hxy_prod
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left hy_le1 (le_of_lt hx_pos)
        _ = x := mul_one x
    have h1x_le : 1 / x ≤ 1 / b := one_div_le_one_div_of_le hb0 hxb
    exact le_trans (Real.log_le_log (div_pos one_pos hx_pos) h1x_le) hLb
  have hbox2 : (rectEdges E S (B \ T) : ℝ) / (aN * bN) ≤
      d * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ))) := by
    have hb2_raw := hbal S hS (B \ T) Finset.sdiff_subset
    have h2logR : 2 * Real.log (1 / x) ≤ (R : ℝ) := by linarith
    have hpow : ((rectEdges E S (B \ T) : ℝ) / (aN * bN)) ^ R ≤
        (d * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ)))) ^ R := by
      have hdiv : ((rectEdges E S (B \ T) : ℝ) / (aN * bN)) ^ R ≤
          d ^ R * (x * (1 - y)) ^ (R - 1) := by
        rw [div_pow, div_pow, ← hcard_BT]
        dsimp [x]
        rw [div_mul_div_comm, div_pow, div_le_iff₀ (pow_pos hab_pos R)]
        have hcast_AB : ((A.card * B.card : ℕ) : ℝ) = aN * bN := by push_cast; rfl
        have hcast_SBT : ((S.card * (B \ T).card : ℕ) : ℝ) = (S.card : ℝ) * ((B \ T).card : ℝ) := by
          push_cast; rfl
        rw [hcast_AB, hcast_SBT] at hb2_raw
        have hab_split : (aN * bN) ^ R = (aN * bN) ^ (R - 1) * (aN * bN) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ R), pow_succ]
        have hmul_ab := mul_le_mul_of_nonneg_right hb2_raw (le_of_lt hab_pos)
        calc
          (rectEdges E S (B \ T) : ℝ) ^ R
            = ((rectEdges E S (B \ T) : ℝ) ^ R * (aN * bN) ^ (R - 1)) * (aN * bN) / (aN * bN) ^ R := by
              rw [hab_split]; field_simp
          _ ≤ ((rectEdges E A B : ℝ) ^ R * ((S.card : ℝ) * ((B \ T).card : ℝ)) ^ (R - 1)) * (aN * bN) / (aN * bN) ^ R :=
              div_le_div_of_nonneg_right hmul_ab (le_of_lt (pow_pos hab_pos R))
          _ = (rectEdges E A B : ℝ) ^ R / (aN * bN) ^ R *
              (((S.card : ℝ) * ((B \ T).card : ℝ)) ^ (R - 1) / (aN * bN) ^ (R - 1)) * (aN * bN) ^ R := by
              rw [hab_split]
              field_simp
      calc
        ((rectEdges E S (B \ T) : ℝ) / (aN * bN)) ^ R ≤ d ^ R * (x * (1 - y)) ^ (R - 1) := hdiv
        _ ≤ d ^ R * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ))) ^ R :=
          mul_le_mul_of_nonneg_left
            (prod_one_sub_pow_pred_le hx_pos hx_le1 (le_of_lt hy_pos) hy_le1 hR h2logR)
            (pow_nonneg hd_nn R)
        _ = (d * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ)))) ^ R := (mul_pow _ _ R).symm
    have hrhs_nn : 0 ≤ d * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ))) := by
      refine mul_nonneg hd_nn (mul_nonneg (le_of_lt hx_pos) ?_)
      have h1x_ge : (1 : ℝ) ≤ 1 / x := one_le_div hx_pos |>.mpr hx_le1
      have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg h1x_ge
      have hdiv_nn : 0 ≤ (y + 2 * Real.log (1 / x)) / (R : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hR_pos)
      linarith [sub_nonneg.mpr hy_le1]
    exact (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hab_pos)) hrhs_nn hR_ne).mp hpow
  -- Combine via exact complement split!
  have hsplit := rectEdges_split E hS hT
  have hsplit_r : (rectEdges E A B : ℝ) =
      (rectEdges E S T : ℝ) + (rectEdges E (A \ S) B : ℝ) + (rectEdges E S (B \ T) : ℝ) := by
    exact_mod_cast hsplit
  have hd_eq : d = (rectEdges E S T : ℝ) / (aN * bN) +
      (rectEdges E (A \ S) B : ℝ) / (aN * bN) + (rectEdges E S (B \ T) : ℝ) / (aN * bN) := by
    dsimp [d]; rw [hsplit_r]; ring
  have heST_lb : d * (x * y - x * (1 + y + 2 * Real.log (1 / x)) / (R : ℝ)) ≤
      (rectEdges E S T : ℝ) / (aN * bN) := by
    have hsum := add_le_add hbox1 hbox2
    have hid : d - (d * (1 - x + x / (R : ℝ)) + d * (x * (1 - y + (y + 2 * Real.log (1 / x)) / (R : ℝ)))) =
        d * (x * y - x * (1 + y + 2 * Real.log (1 / x)) / (R : ℝ)) := by ring
    linarith
  have hdST_rel : (rectEdges E S T : ℝ) / (aN * bN) =
      (x * y) * ((rectEdges E S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ))) := by
    dsimp [x, y, aN, bN]
    have hSc_ne : (S.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hSc)
    have hTc_ne : (T.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hTc)
    field_simp
  rw [hdST_rel] at heST_lb
  have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
  have hdST_lb1 : d * (1 - (1 + y + 2 * Real.log (1 / x)) / ((R : ℝ) * y)) ≤
      (rectEdges E S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) := by
    have hrew : d * (x * y - x * (1 + y + 2 * Real.log (1 / x)) / (R : ℝ)) =
        (x * y) * (d * (1 - (1 + y + 2 * Real.log (1 / x)) / ((R : ℝ) * y))) := by
      field_simp
    rw [hrew] at heST_lb
    exact le_of_mul_le_mul_left heST_lb hxy_pos
  -- Bound (1 + y + 2 log(1/x)) / (R y) ≤ 4 L / (R √b)
  have hy_ge_sqrt : Real.sqrt b ≤ y := by
    have hysq : b ≤ y ^ 2 := by
      calc b ≤ x * y := hxy_prod
        _ ≤ y * y := mul_le_mul_of_nonneg_right hxy_ord (le_of_lt hy_pos)
        _ = y ^ 2 := (sq y).symm
    calc
      Real.sqrt b ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hysq
      _ = y := Real.sqrt_sq (le_of_lt hy_pos)
  have hnum_le : 1 + y + 2 * Real.log (1 / x) ≤ 4 * L := by linarith
  have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hfrac_le : (1 + y + 2 * Real.log (1 / x)) / ((R : ℝ) * y) ≤
      (4 * L) / ((R : ℝ) * Real.sqrt b) := by
    have hden_le : (R : ℝ) * Real.sqrt b ≤ (R : ℝ) * y :=
      mul_le_mul_of_nonneg_left hy_ge_sqrt (le_of_lt hR_pos)
    have hnum_nn : 0 ≤ 4 * L := by linarith
    calc
      (1 + y + 2 * Real.log (1 / x)) / ((R : ℝ) * y)
        ≤ (4 * L) / ((R : ℝ) * y) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hR_pos hy_pos))
      _ ≤ (4 * L) / ((R : ℝ) * Real.sqrt b) :=
          div_le_div_of_nonneg_left hnum_nn (mul_pos hR_pos hsqrt_pos) hden_le
  have hfinal : d * (1 - (4 * L) / ((R : ℝ) * Real.sqrt b)) ≤
      d * (1 - (1 + y + 2 * Real.log (1 / x)) / ((R : ℝ) * y)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd_nn
  exact le_trans hfinal hdST_lb1

/-- Symmetric wrapper around `asymmetric_complement_density_bound_ordered` removing the
`x ≤ y` ordering assumption: for **any** `S ⊆ A`, `T ⊆ B` with `(|S|/|A|) * (|T|/|B|) ≥ b`,
ordering the two sides automatically yields `d(S, T) ≥ d(A, B) * (1 - 4 L / (R * √b))`. -/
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
  -- Both S and T must be nonempty since b > 0 and b ≤ (|S|/|A|)*(|T|/|B|)
  have hSc : 0 < S.card := by
    by_contra h0
    have hs0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0] at hxy_prod
    norm_num at hxy_prod
    linarith
  have hTc : 0 < T.card := by
    by_contra h0
    have ht0 : T.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [ht0] at hxy_prod
    norm_num at hxy_prod
    linarith
  rcases le_total ((S.card : ℝ) / (A.card : ℝ)) ((T.card : ℝ) / (B.card : ℝ)) with hle | hge
  · exact asymmetric_complement_density_bound_ordered E hbal hS hT hA hB hSc hTc
      hR hb0 _hb1 hL1 hLb hRL hle hxy_prod
  · -- Swap roles of A and B via transposed edge set E_swap!
    let E_swap : Finset (V × V) := E.image Prod.swap
    have hrect_swap : ∀ (X Y : Finset V), rectEdges E_swap Y X = rectEdges E X Y := by
      intro X Y
      unfold rectEdges E_swap
      refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
      · intro ⟨y, x⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        rcases hp with ⟨⟨hy, hx⟩, ⟨⟨x', y'⟩, hmem, hswap⟩⟩
        cases hswap
        exact ⟨⟨hx, hy⟩, hmem⟩
      · intro ⟨y1, x1⟩ _ ⟨y2, x2⟩ _ heq
        cases heq
        rfl
      · intro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        refine ⟨(y, x), ⟨⟨hp.1.2, hp.1.1⟩, ⟨(x, y), hp.2, rfl⟩⟩, rfl⟩
    have hbal_swap : IsRBalanced E_swap B A R := by
      intro T' hT' S' hS'
      rw [hrect_swap S' T', hrect_swap A B, Nat.mul_comm B.card A.card, Nat.mul_comm T'.card S'.card]
      exact hbal S' hS' T' hT'
    have hprod_swap : b ≤ ((T.card : ℝ) / (B.card : ℝ)) * ((S.card : ℝ) / (A.card : ℝ)) := by
      linarith [mul_comm ((S.card : ℝ) / (A.card : ℝ)) ((T.card : ℝ) / (B.card : ℝ))]
    have hres := asymmetric_complement_density_bound_ordered E_swap hbal_swap hT hS hB hA hTc hSc
      hR hb0 _hb1 hL1 hLb hRL hge hprod_swap
    rw [hrect_swap A B, hrect_swap S T, mul_comm (B.card : ℝ) (A.card : ℝ),
      mul_comm (T.card : ℝ) (S.card : ℝ)] at hres
    exact hres

end NikiforovBlowupOneThird
