module

public import NikiforovBlowupOneThird.Defs
public import NikiforovBlowupOneThird.RectLemma
public import NikiforovBlowupOneThird.KST
public import NikiforovBlowupOneThird.CoreIteration
public import NikiforovBlowupOneThird.Regularization

@[expose] public section

/-!
# Breaking the `γ^{1/2}` Blowup Lower-Bound Barrier: Explicit `γ^{1/3 + o(1)}` Lower Bounds for Triangles and 3-Vertex Graphs

Main theorem assembly connecting:
1. `cK3Bound_pos_and_beats_fwz_half`: strict positivity of `cK3Bound a = a^{1/3} / (72 √2 log(16 / a))`
   on `(0, 1]` and unconditional domination over `C * a^{1/2}` as `a → 0⁺`.
2. `fwz_hard_profile_quarter_exponent`: exact specialization of `codegree_core_blowup_of_tau`
   to a codegree-cleaned tripartite edge base (`p₀ = a / 4`, `τ = √a / 4`),
   achieving eventual `K_{t, t, t}` extraction with coefficient `a^{1/4} / (72 √2 log(16 / a))`.
3. `nikiforov_triangle_blowup_one_third_labeled`: complete-graph non-vacuity on `⊤` and existence
   of `K_{t, t, t}` with `t ≥ (cK3Bound a - ε) log N` for every `N`-vertex graph with
   at least `a N^3` labeled triangles (`a ∈ (0, 1)`).
4. `nikiforov_triangle_blowup_one_third_cliqueFinset`: exact `6 : 1` bijection
   `6 * (G.cliqueFinset 3).card = (labeledTriangles G).card` yielding the unlabeled
   `K_3` lower bound for every `γ ∈ (0, 1/6)` with coefficient `cK3Bound (6 * γ)`.
5. `nikiforov_three_vertex_blowup_one_third`: 3-partite non-edge completion and color-rigidity
   reduction proving `HasGraphBlowup H G t` with `t ≥ (cK3Bound γ - ε) log N` for **every**
   3-vertex simple graph `H : SimpleGraph (Fin 3)` and every `γ ∈ (0, 1)`.
-/

namespace NikiforovBlowupOneThird

open scoped BigOperators Classical

/-! ### Section 1: Closed-Form Constant Identities & Domination over `C * a^{1/2}` -/

lemma log_sixteen_div_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    0 < Real.log (16 / a) := by
  refine Real.log_pos ?_
  rw [lt_div_iff₀ ha0]
  linarith

/-- Exact algebraic specialization `coreBlowupCoeff (a / 4) (a^{2/3} / 4) = cK3Bound a`
for all `a ∈ (0, 1]`. -/
lemma coreBlowupCoeff_eq_cK3Bound {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    coreBlowupCoeff (a / 4) (a ^ ((2 : ℝ) / 3) / 4) = cK3Bound a := by
  let w : ℝ := a ^ ((1 : ℝ) / 3)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos ha0 _
  have hw3 : w ^ (3 : ℕ) = a := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]
    norm_num
  have hw2 : w ^ (2 : ℕ) = a ^ ((2 : ℝ) / 3) := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]
    norm_num
  have hw_le1 : w ≤ 1 := by
    by_contra hgt
    have hlt : (1 : ℝ) ^ (3 : ℕ) < w ^ (3 : ℕ) :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) zero_le_one (by decide : 3 ≠ 0)
    linarith
  have ha_le_a23 : a ≤ a ^ ((2 : ℝ) / 3) := by
    calc
      a = w ^ (3 : ℕ) := hw3.symm
      _ ≤ w ^ (2 : ℕ) := by nlinarith [sq_nonneg w]
      _ = a ^ ((2 : ℝ) / 3) := hw2
  have hmin : min (a / 4) (a ^ ((2 : ℝ) / 3) / 4) = a / 4 :=
    min_eq_left (by linarith)
  have hdiv : 4 / (a / 4) = 16 / a := by ring
  have hsqrt : Real.sqrt ((a ^ ((2 : ℝ) / 3) / 4) / 2) = w / (2 * Real.sqrt 2) := by
    have hsq : (w / (2 * Real.sqrt 2)) ^ 2 = (a ^ ((2 : ℝ) / 3) / 4) / 2 := by
      rw [div_pow, hw2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  unfold coreBlowupCoeff cK3Bound
  rw [hmin, hdiv, hsqrt]
  dsimp [w]
  ring

/-- Exact algebraic specialization `coreBlowupCoeff (a / 4) (a^{1/2} / 4) = a^{1/4} / (72 √2 log(16 / a))`
on the asymmetric Fox–Wigderson–Zhou bottleneck profile for all `a ∈ (0, 1]`. -/
lemma coreBlowupCoeff_hard_profile {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    coreBlowupCoeff (a / 4) (a ^ ((1 : ℝ) / 2) / 4) =
      a ^ ((1 : ℝ) / 4) / (72 * Real.sqrt 2 * Real.log (16 / a)) := by
  let w : ℝ := a ^ ((1 : ℝ) / 4)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos ha0 _
  have hw4 : w ^ (4 : ℕ) = a := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]
    norm_num
  have hw2 : w ^ (2 : ℕ) = a ^ ((1 : ℝ) / 2) := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]
    norm_num
  have hw_le1 : w ≤ 1 := by
    by_contra hgt
    have hlt : (1 : ℝ) ^ (4 : ℕ) < w ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) zero_le_one (by decide : 4 ≠ 0)
    linarith
  have ha_le_a12 : a ≤ a ^ ((1 : ℝ) / 2) := by
    calc
      a = w ^ (4 : ℕ) := hw4.symm
      _ ≤ w ^ (2 : ℕ) := by
        have hw2_le1 : w ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg w]
      _ = a ^ ((1 : ℝ) / 2) := hw2
  have hmin : min (a / 4) (a ^ ((1 : ℝ) / 2) / 4) = a / 4 :=
    min_eq_left (by linarith)
  have hdiv : 4 / (a / 4) = 16 / a := by ring
  have hsqrt : Real.sqrt ((a ^ ((1 : ℝ) / 2) / 4) / 2) = w / (2 * Real.sqrt 2) := by
    have hsq : (w / (2 * Real.sqrt 2)) ^ 2 = (a ^ ((1 : ℝ) / 2) / 4) / 2 := by
      rw [div_pow, hw2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  unfold coreBlowupCoeff
  rw [hmin, hdiv, hsqrt]
  dsimp [w]
  ring

/-- Positivity of `cK3Bound a` across `a ∈ (0, 1]` and unconditional domination over
`C * a^{1/2}` (the Fox–Wigderson–Zhou `a^{1/2 + o(1)}` barrier) as `a → 0⁺`. -/
theorem cK3Bound_pos_and_beats_fwz_half_proof :
    (∀ a : ℝ, 0 < a → a ≤ 1 → 0 < cK3Bound a) ∧
    (∀ C : ℝ, 0 < C → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
      ∀ a : ℝ, 0 < a → a < a₀ → C * a ^ ((1 : ℝ) / 2) < cK3Bound a) := by
  refine ⟨?_, ?_⟩
  · intro a ha0 ha1
    unfold cK3Bound
    have hnum : 0 < a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ha0 _
    have hlog : 0 < Real.log (16 / a) := log_sixteen_div_pos ha0 ha1
    positivity
  · intro C hC
    let M : ℝ := 3000 * C + 2
    have hM_gt1 : 1 < M := by dsimp [M]; linarith
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt1
    let a₀ : ℝ := (1 / M) ^ (12 : ℕ)
    have ha₀_pos : 0 < a₀ := pow_pos (div_pos one_pos hM_pos) 12
    have ha₀_lt1 : a₀ < 1 := by
      have h1M : 1 / M < 1 := (div_lt_one hM_pos).mpr hM_gt1
      calc
        a₀ = (1 / M) ^ (12 : ℕ) := rfl
        _ < (1 : ℝ) ^ (12 : ℕ) :=
          pow_lt_pow_left₀ h1M (le_of_lt (div_pos one_pos hM_pos)) (by decide : 12 ≠ 0)
        _ = 1 := one_pow 12
    refine ⟨a₀, ha₀_pos, ha₀_lt1, fun a ha0 ha_lt => ?_⟩
    have ha1 : a ≤ 1 := le_of_lt (lt_trans ha_lt ha₀_lt1)
    let w : ℝ := a ^ ((1 : ℝ) / 12)
    have hw_pos : 0 < w := Real.rpow_pos_of_pos ha0 _
    have hw12 : w ^ (12 : ℕ) = a := by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]; norm_num
    have hw4 : w ^ (4 : ℕ) = a ^ ((1 : ℝ) / 3) := by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]; norm_num
    have hw6 : w ^ (6 : ℕ) = a ^ ((1 : ℝ) / 2) := by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]; norm_num
    have hw_lt : w < 1 / M := by
      by_contra hge
      have hpow : (1 / M) ^ (12 : ℕ) ≤ w ^ (12 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (div_pos one_pos hM_pos)) (le_of_not_gt hge) 12
      rw [hw12] at hpow
      dsimp [a₀] at ha_lt
      linarith
    -- Bound log(16 / a) ≤ 24 / w using 16 / w^12 ≤ (2 / w)^12 and log(2 / w) ≤ 2 / w
    have hlog_ub : Real.log (16 / a) ≤ 24 / w := by
      have h16_le : 16 / a ≤ (2 / w) ^ (12 : ℕ) := by
        rw [← hw12, div_pow]
        refine div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 2 ^ 12) (by positivity)
      have hlog_pow : Real.log (16 / a) ≤ (12 : ℝ) * Real.log (2 / w) := by
        calc
          Real.log (16 / a) ≤ Real.log ((2 / w) ^ (12 : ℕ)) :=
            Real.log_le_log (div_pos (by norm_num) ha0) h16_le
          _ = (12 : ℝ) * Real.log (2 / w) := by rw [Real.log_pow]; norm_num
      have hlog_lin : Real.log (2 / w) ≤ 2 / w := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hw_pos)
        linarith
      calc
        Real.log (16 / a) ≤ (12 : ℝ) * (2 / w) :=
          le_trans hlog_pow (mul_le_mul_of_nonneg_left hlog_lin (by norm_num))
        _ = 24 / w := by ring
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      have hsq : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      calc
        Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hdenom_pos : 0 < 72 * Real.sqrt 2 * Real.log (16 / a) := by
      have := log_sixteen_div_pos ha0 ha1
      positivity
    unfold cK3Bound
    rw [lt_div_iff₀ hdenom_pos, ← hw4, ← hw6]
    have hprod_ub : C * w ^ 6 * (72 * Real.sqrt 2 * Real.log (16 / a)) ≤
        (2592 * C * w) * w ^ 4 := by
      have h1 : 72 * Real.sqrt 2 * Real.log (16 / a) ≤ 72 * (3 / 2) * (24 / w) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2_le (by norm_num)) hlog_ub
          (le_of_lt (log_sixteen_div_pos ha0 ha1)) (by norm_num)
      calc
        C * w ^ 6 * (72 * Real.sqrt 2 * Real.log (16 / a))
          ≤ C * w ^ 6 * (72 * (3 / 2) * (24 / w)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2592 * C * w) * w ^ 4 := by
            have hw_ne : w ≠ 0 := ne_of_gt hw_pos
            field_simp; ring
    have hcoeff_lt1 : 2592 * C * w < 1 := by
      have hmul := mul_lt_mul_of_pos_left hw_lt (by positivity : 0 < 2592 * C)
      have hdiv_lt : (2592 * C) * (1 / M) < 1 := by
        dsimp [M]
        rw [mul_one_div, div_lt_one hM_pos]
        linarith
      exact lt_trans hmul hdiv_lt
    have hstrict : (2592 * C * w) * w ^ 4 < 1 * w ^ 4 :=
      mul_lt_mul_of_pos_right hcoeff_lt1 (pow_pos hw_pos 4)
    linarith

/-! ### Section 2: Asymptotic Threshold Engine (`Filter.atTop`, Zero External Calculus) -/

/-- Purely algebraic eventual threshold helper: for any `p₀ ∈ (0, 1]` and `τ₀ ∈ (0, 1/2]`,
as `n → ∞`, the finite-size conditions `hn_R`, `hn_used`, and `hn_kst` of
`codegree_core_blowup_of_tau` hold for all `n ≥ N_core(p₀, τ₀)`. -/
lemma exists_core_threshold {p₀ τ₀ : ℝ}
    (hp₀ : 0 < p₀) (_hp₀1 : p₀ ≤ 1) (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1 / 2) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (36 * (Real.log (4 / min p₀ τ₀)) ^ 2) / Real.sqrt (τ₀ / 2) ≤ Real.log (n : ℝ) ∧
      (Nat.floor (coreBlowupCoeff p₀ τ₀ * Real.log (n : ℝ)) : ℝ) ≤ (τ₀ / 8) * (n : ℝ) ∧
      (let t := Nat.floor (coreBlowupCoeff p₀ τ₀ * Real.log (n : ℝ))
       (t : ℝ) ≤ Real.sqrt (n : ℝ) *
         (Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) - ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ))) := by
  let c : ℝ := coreBlowupCoeff p₀ τ₀
  have hm0_pos : 0 < min p₀ τ₀ := lt_min hp₀ hτ0
  have hm0_le : min p₀ τ₀ ≤ 1 / 2 := le_trans (min_le_right _ _) hτ1
  have hlog_pos : 0 < Real.log (4 / min p₀ τ₀) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hm0_pos]
    linarith
  have hc_pos : 0 < c := by
    dsimp [c]; unfold coreBlowupCoeff; positivity
  let R_thr : ℝ := (36 * (Real.log (4 / min p₀ τ₀)) ^ 2) / Real.sqrt (τ₀ / 2)
  let X_thr : ℝ := max ((24 * c) / (τ₀ / 8) + 2) (24 * c + (24 * c) ^ 2 + 2)
  have hX_gt1 : 1 < X_thr := by
    have : 1 < 24 * c + (24 * c) ^ 2 + 2 := by nlinarith [sq_nonneg (24 * c)]
    exact lt_of_lt_of_le this (le_max_right _ _)
  let log_thr : ℝ := max (max R_thr 2) (24 * Real.log X_thr)
  let n₀ : ℕ := max 2 (Nat.ceil (Real.exp log_thr) + 1)
  refine ⟨n₀, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge_exp : Real.exp log_thr ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp log_thr) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlog_ge : log_thr ≤ Real.log (n : ℝ) := by
    calc
      log_thr = Real.log (Real.exp log_thr) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hn_ge_exp
  have hR_cond : R_thr ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_ge
  -- Set x = exp((1 / 24) * log n) ≥ X_thr > 1
  let x : ℝ := Real.exp ((1 / 24 : ℝ) * Real.log (n : ℝ))
  have hx_ge_X : X_thr ≤ x := by
    have h1 : 24 * Real.log X_thr ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) hlog_ge
    have h2 : Real.log X_thr ≤ (1 / 24 : ℝ) * Real.log (n : ℝ) := by linarith
    calc
      X_thr = Real.exp (Real.log X_thr) := (Real.exp_log (lt_trans zero_lt_one hX_gt1)).symm
      _ ≤ x := Real.exp_le_exp.mpr h2
  have hx_ge1 : 1 ≤ x := le_trans (le_of_lt hX_gt1) hx_ge_X
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  -- Key identities: log n ≤ 24 x, x^24 = n, x^12 = √n, x^2 * exp(-(1/12) log n) = 1
  have hlog_le_24x : Real.log (n : ℝ) ≤ 24 * x := by
    have h := Real.add_one_le_exp ((1 / 24 : ℝ) * Real.log (n : ℝ))
    dsimp [x] at *
    linarith
  have hx24 : x ^ (24 : ℕ) = (n : ℝ) := by
    dsimp [x]
    rw [← Real.exp_natCast_mul]
    have : (24 : ℕ) * ((1 / 24 : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by push_cast; ring
    rw [this, Real.exp_log hn_pos]
  have hx12 : x ^ (12 : ℕ) = Real.sqrt (n : ℝ) := by
    have hsq : (x ^ (12 : ℕ)) ^ 2 = (n : ℝ) := by
      rw [← pow_mul, show 12 * 2 = 24 by decide, hx24]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hexp_m12 : Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) = 1 / (x ^ (2 : ℕ)) := by
    have hx2 : x ^ (2 : ℕ) = Real.exp ((1 / 12 : ℝ) * Real.log (n : ℝ)) := by
      dsimp [x]
      rw [← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hx2, eq_div_iff (ne_of_gt (Real.exp_pos _)), ← Real.exp_add]
    have h0 : -(1 / 12 : ℝ) * Real.log (n : ℝ) + (1 / 12 : ℝ) * Real.log (n : ℝ) = 0 := by ring
    rw [h0, Real.exp_zero]
  let t : ℕ := Nat.floor (c * Real.log (n : ℝ))
  have ht_ub : (t : ℝ) ≤ 24 * c * x := by
    have hfl : (t : ℝ) ≤ c * Real.log (n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt hc_pos) (Real.log_nonneg hn1))
    calc
      (t : ℝ) ≤ c * (24 * x) := le_trans hfl (mul_le_mul_of_nonneg_left hlog_le_24x (le_of_lt hc_pos))
      _ = 24 * c * x := by ring
  -- (ii) hn_used: (t : ℝ) ≤ (τ₀ / 8) * n
  have hused_cond : (t : ℝ) ≤ (τ₀ / 8) * (n : ℝ) := by
    have hx23_ge : x ≤ x ^ (23 : ℕ) := by
      calc
        x = x ^ (1 : ℕ) := (pow_one x).symm
        _ ≤ x ^ (23 : ℕ) := pow_le_pow_right₀ hx_ge1 (by decide : 1 ≤ 23)
    have hX1 : (24 * c) / (τ₀ / 8) ≤ x := by
      have := le_trans (le_max_left _ _) hx_ge_X
      linarith
    have hcoeff : 24 * c ≤ (τ₀ / 8) * x ^ (23 : ℕ) := by
      have h1 : 24 * c ≤ (τ₀ / 8) * x := by
        have := (div_le_iff₀ (by positivity : 0 < τ₀ / 8)).mp hX1
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hx23_ge (by positivity))
    calc
      (t : ℝ) ≤ (24 * c) * x := ht_ub
      _ ≤ ((τ₀ / 8) * x ^ (23 : ℕ)) * x := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hx_pos)
      _ = (τ₀ / 8) * x ^ (24 : ℕ) := by ring
      _ = (τ₀ / 8) * (n : ℝ) := by rw [hx24]
  -- (iii) hn_kst: (t : ℝ) ≤ √n * (exp(-(1/12) log n) - t^2 / √n)
  have hkst_cond : (t : ℝ) ≤ Real.sqrt (n : ℝ) *
      (Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) - ((t : ℝ) ^ 2) / Real.sqrt (n : ℝ)) := by
    rw [← hx12, hexp_m12]
    have hrhs_id : x ^ (12 : ℕ) * (1 / x ^ (2 : ℕ) - ((t : ℝ) ^ 2) / x ^ (12 : ℕ)) =
        x ^ (10 : ℕ) - (t : ℝ) ^ 2 := by
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      field_simp
    rw [hrhs_id]
    have hx_le_x2 : x ≤ x ^ (2 : ℕ) := by nlinarith
    have ht2_ub : (t : ℝ) ^ 2 ≤ (24 * c) ^ 2 * x ^ (2 : ℕ) := by
      have hsq := mul_le_mul ht_ub ht_ub (Nat.cast_nonneg t) (by positivity)
      linarith [show (24 * c * x) * (24 * c * x) = (24 * c) ^ 2 * x ^ (2 : ℕ) by ring]
    have hsum_ub : (t : ℝ) + (t : ℝ) ^ 2 ≤ (24 * c + (24 * c) ^ 2) * x ^ (2 : ℕ) := by
      have h1 : (t : ℝ) ≤ 24 * c * x ^ (2 : ℕ) :=
        le_trans ht_ub (mul_le_mul_of_nonneg_left hx_le_x2 (by positivity))
      linarith
    have hx8_ge : x ≤ x ^ (8 : ℕ) := by
      calc
        x = x ^ (1 : ℕ) := (pow_one x).symm
        _ ≤ x ^ (8 : ℕ) := pow_le_pow_right₀ hx_ge1 (by decide : 1 ≤ 8)
    have hX2 : 24 * c + (24 * c) ^ 2 ≤ x ^ (8 : ℕ) := by
      have := le_trans (le_max_right _ _) hx_ge_X
      linarith
    have hprod_x10 : (24 * c + (24 * c) ^ 2) * x ^ (2 : ℕ) ≤ x ^ (10 : ℕ) := by
      calc
        (24 * c + (24 * c) ^ 2) * x ^ (2 : ℕ)
          ≤ x ^ (8 : ℕ) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hX2 (by positivity)
        _ = x ^ (10 : ℕ) := by ring
    linarith
  exact ⟨hR_cond, hused_cond, hkst_cond⟩

/-- **Codegree-Cleaned Hard-Base `a^{1/4 + o(1)}` Lower-Bound Theorem**:
for any `a ∈ (0, 1]`, on any disjoint tripartite configuration `(A₀, B₀, C)` (`|A₀|, |B₀|, |C| ≥ n`)
carrying a cleaned base `E ⊆ A₀ × B₀` of actual `G`-edges of density `≥ a / 4` and minimum
common-neighbor count `≥ (√a / 4) |C|` in `C` per edge (as supplied after codegree pruning of a
cut-regular or random `(1/2, √a, √a)` tripartite graph of triangle density `≥ a / 2`),
`coreBlowupCoeff (a / 4) (√a / 4)` equals `a^{1/4} / (72 √2 log(16 / a))`, and for all
sufficiently large `n`, `G` contains an equipartite triangle blowup `K_{t, t, t}` of part size
`t = ⌊(a^{1/4} / (72 √2 log(16 / a))) * log n⌋`. -/
theorem fwz_hard_profile_quarter_exponent_proof (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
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
  have hid := coreBlowupCoeff_hard_profile ha0 ha1
  refine ⟨hid, ?_⟩
  let p₀ : ℝ := a / 4
  let τ₀ : ℝ := a ^ ((1 : ℝ) / 2) / 4
  have hp₀ : 0 < p₀ := by dsimp [p₀]; linarith
  have hp₀1 : p₀ ≤ 1 := by dsimp [p₀]; linarith
  have hτ0 : 0 < τ₀ := by
    dsimp [τ₀]; exact div_pos (Real.rpow_pos_of_pos ha0 _) (by norm_num)
  have hτ1 : τ₀ ≤ 1 / 2 := by
    dsimp [τ₀]
    have hw_le1 : a ^ ((1 : ℝ) / 2) ≤ 1 := by
      have hpow : (a ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]; norm_num
      by_contra hgt
      have hsq : (1 : ℝ) ^ (2 : ℕ) < (a ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ (lt_of_not_ge hgt) zero_le_one (by decide : 2 ≠ 0)
      rw [one_pow, hpow] at hsq
      linarith
    linarith
  rcases exists_core_threshold hp₀ hp₀1 hτ0 hτ1 with ⟨n₀, hn₀2, hthr⟩
  rw [Filter.eventually_atTop]
  refine ⟨n₀, fun n hn => ?_⟩
  intro V _ G E A₀ B₀ C hdAB hdAC hdBC hA₀ hB₀ hC hE_sub hE_adj hE_dens hE_codeg
  rcases hthr n hn with ⟨hR, hused, hkst⟩
  have hblow := codegree_core_blowup_of_tau G E A₀ B₀ C hp₀ hp₀1 hτ0 hτ1
    hdAB hdAC hdBC (le_trans hn₀2 hn) hA₀ hB₀ hC hE_sub hE_adj hE_dens hE_codeg hR hused hkst
  rwa [hid] at hblow

/-! ### Section 3: Master Tripartite-Cut-to-Blowup Pipeline & Non-Vacuity on `⊤` -/

/-- Master pipeline from a dense tripartite cut `(V₀, V₁, V₂)` (`|V_i| ≥ (a / 27) N`,
`triCount G V₀ V₁ V₂ ≥ a |V₀||V₁||V₂|`) to `HasEquipartiteTriangleBlowup G t`
with `t ≥ (cK3Bound a - ε) log N` for all sufficiently large `N`. -/
lemma tripartite_cut_to_blowup_atTop {a ε : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = N →
      ∀ (G : SimpleGraph V) (V₀ V₁ V₂ : Finset V),
        Disjoint V₀ V₁ → Disjoint V₀ V₂ → Disjoint V₁ V₂ →
        (a / 27) * (N : ℝ) ≤ (V₀.card : ℝ) →
        (a / 27) * (N : ℝ) ≤ (V₁.card : ℝ) →
        (a / 27) * (N : ℝ) ≤ (V₂.card : ℝ) →
        a * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤ (triCount G V₀ V₁ V₂ : ℝ) →
        ∃ t : ℕ, (cK3Bound a - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t := by
  let ε_reg : ℝ := a / 24
  let K_max : ℕ := Nat.floor (3 / ε_reg ^ 3) + 1
  let M_max : ℕ := towerSize K_max
  have hM_pos : 0 < M_max := towerSize_pos K_max
  let ζ : ℝ := (a / 27) * (a / (24 * (M_max : ℝ)))
  have hζ_pos : 0 < ζ := by dsimp [ζ]; positivity
  have hζ_lt1 : ζ < 1 := by
    have hM1 : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hM_pos
    have h1 : a / 27 ≤ 1 / 27 := by linarith
    have h2 : a / (24 * (M_max : ℝ)) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have := mul_le_mul h1 h2 (by positivity) (by norm_num)
    dsimp [ζ]; linarith
  let p₀ : ℝ := a / 4
  let τ₀ : ℝ := a ^ ((2 : ℝ) / 3) / 4
  have hp₀ : 0 < p₀ := by dsimp [p₀]; linarith
  have hp₀1 : p₀ ≤ 1 := by dsimp [p₀]; linarith
  have hτ0 : 0 < τ₀ := by
    dsimp [τ₀]; exact div_pos (Real.rpow_pos_of_pos ha0 _) (by norm_num)
  have hτ1 : τ₀ ≤ 1 / 2 := by
    dsimp [τ₀]
    have hw_le1 : a ^ ((2 : ℝ) / 3) ≤ 1 := by
      have hpow : (a ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = a ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha0)]; norm_num
      by_contra hgt
      have h3 : (1 : ℝ) ^ (3 : ℕ) < (a ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ (lt_of_not_ge hgt) zero_le_one (by decide : 3 ≠ 0)
      rw [one_pow, hpow] at h3
      nlinarith
    linarith
  have hc_id : coreBlowupCoeff p₀ τ₀ = cK3Bound a := coreBlowupCoeff_eq_cK3Bound ha0 ha1
  have hc_pos : 0 < cK3Bound a := cK3Bound_pos_and_beats_fwz_half_proof.1 a ha0 ha1
  rcases exists_core_threshold hp₀ hp₀1 hτ0 hτ1 with ⟨n₀, hn₀2, hthr⟩
  -- Choose N₀ large enough that n := ⌊ζ * N⌋₊ ≥ max n₀ 2, ζ * N ≥ 2, and
  -- ε * log N ≥ cK3Bound a * log(2 / ζ) + 1
  let logN_thr : ℝ := (cK3Bound a * Real.log (2 / ζ) + 1) / ε
  let N_real_thr : ℝ := max (((n₀ : ℝ) + 2) / ζ) (Real.exp (max logN_thr 2))
  let N₀ : ℕ := max 3 (Nat.ceil N_real_thr + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN V _ _ hcardV G V₀ V₁ V₂
    hd01 hd02 hd12 hV0 hV1 hV2 htri => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_thr : N_real_thr ≤ (N : ℝ) := by
    have h1 : Nat.ceil N_real_thr ≤ N :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hζN_ge : (n₀ : ℝ) + 2 ≤ ζ * (N : ℝ) := by
    have h1 : ((n₀ : ℝ) + 2) / ζ ≤ (N : ℝ) := le_trans (le_max_left _ _) hN_ge_thr
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hζ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hζ_pos)] at this
  let n : ℕ := Nat.floor (ζ * (N : ℝ))
  have hn_ge_n₀ : n₀ ≤ n := by
    have h1 : (n₀ : ℝ) ≤ ζ * (N : ℝ) := by linarith
    have hfl := Nat.floor_mono h1
    rwa [Nat.floor_natCast] at hfl
  have hn2 : 2 ≤ n := le_trans hn₀2 hn_ge_n₀
  have hV0_pos : 0 < V₀.card := by
    have : 0 < (a / 27) * (N : ℝ) := mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < N))
    exact Nat.cast_pos.mp (lt_of_lt_of_le this hV0)
  have hV1_pos : 0 < V₁.card := by
    have : 0 < (a / 27) * (N : ℝ) := mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < N))
    exact Nat.cast_pos.mp (lt_of_lt_of_le this hV1)
  have hV2_pos : 0 < V₂.card := by
    have : 0 < (a / 27) * (N : ℝ) := mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < N))
    exact Nat.cast_pos.mp (lt_of_lt_of_le this hV2)
  -- Step 1b: Cut-regular cell triple extraction
  rcases exists_cut_regular_triple G ha0 ha1 V₀ V₁ V₂ hV0_pos hV1_pos hV2_pos htri with
    ⟨A₀, hA₀_sub, B₀, hB₀_sub, C₀, hC₀_sub, hA₀_sz, hB₀_sz, hC₀_sz,
     hregAB, hregAC, _hregBC, htri_cell⟩
  have hA₀_n : n ≤ A₀.card := by
    have h1 : ζ * (N : ℝ) ≤ (A₀.card : ℝ) := by
      calc
        ζ * (N : ℝ) = (a / (24 * (M_max : ℝ))) * ((a / 27) * (N : ℝ)) := by dsimp [ζ]; ring
        _ ≤ (a / (24 * (M_max : ℝ))) * (V₀.card : ℝ) :=
            mul_le_mul_of_nonneg_left hV0 (by positivity)
        _ ≤ (A₀.card : ℝ) := hA₀_sz
    have hfl := Nat.floor_mono h1
    rwa [Nat.floor_natCast] at hfl
  have hB₀_n : n ≤ B₀.card := by
    have h1 : ζ * (N : ℝ) ≤ (B₀.card : ℝ) := by
      calc
        ζ * (N : ℝ) = (a / (24 * (M_max : ℝ))) * ((a / 27) * (N : ℝ)) := by dsimp [ζ]; ring
        _ ≤ (a / (24 * (M_max : ℝ))) * (V₁.card : ℝ) :=
            mul_le_mul_of_nonneg_left hV1 (by positivity)
        _ ≤ (B₀.card : ℝ) := hB₀_sz
    have hfl := Nat.floor_mono h1
    rwa [Nat.floor_natCast] at hfl
  have hC₀_n : n ≤ C₀.card := by
    have h1 : ζ * (N : ℝ) ≤ (C₀.card : ℝ) := by
      calc
        ζ * (N : ℝ) = (a / (24 * (M_max : ℝ))) * ((a / 27) * (N : ℝ)) := by dsimp [ζ]; ring
        _ ≤ (a / (24 * (M_max : ℝ))) * (V₂.card : ℝ) :=
            mul_le_mul_of_nonneg_left hV2 (by positivity)
        _ ≤ (C₀.card : ℝ) := hC₀_sz
    have hfl := Nat.floor_mono h1
    rwa [Nat.floor_natCast] at hfl
  have hA₀_pos : 0 < A₀.card := lt_of_lt_of_le (by omega : 0 < n) hA₀_n
  have hB₀_pos : 0 < B₀.card := lt_of_lt_of_le (by omega : 0 < n) hB₀_n
  have hC₀_pos : 0 < C₀.card := lt_of_lt_of_le (by omega : 0 < n) hC₀_n
  -- Step 1c: Cut-regular triangle counting telescope
  have htel := cut_regular_triangle_product_ub G hA₀_pos hB₀_pos hC₀_pos hregAB hregAC
  have hprod_2kap :
      ((bipEdges G A₀ B₀ : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ))) *
      ((bipEdges G A₀ C₀ : ℝ) / ((A₀.card : ℝ) * (C₀.card : ℝ))) *
      ((bipEdges G B₀ C₀ : ℝ) / ((B₀.card : ℝ) * (C₀.card : ℝ))) ≤
      2 * ((triCount G A₀ B₀ C₀ : ℝ) / ((A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ))) := by
    have habc_pos : 0 < (A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ) := by positivity
    have hkap_lb : a / 2 ≤ (triCount G A₀ B₀ C₀ : ℝ) /
        ((A₀.card : ℝ) * (B₀.card : ℝ) * (C₀.card : ℝ)) :=
      (le_div_iff₀ habc_pos).mpr htri_cell
    dsimp at htel
    linarith
  -- Step 2: Minimum-density base permutation and codegree cleaning
  rcases exists_cleaned_min_density_base G ha0 (by omega : 1 ≤ n) A₀ B₀ C₀
    (Disjoint.mono hA₀_sub hB₀_sub hd01)
    (Disjoint.mono hA₀_sub hC₀_sub hd02)
    (Disjoint.mono hB₀_sub hC₀_sub hd12)
    hA₀_n hB₀_n hC₀_n htri_cell hprod_2kap with
    ⟨X₀, Y₀, Z₀, E, τ, hdXY, hdXZ, hdYZ, hX, hY, hZ, hτ_lb, _hτ_ub,
     hE_sub, hE_adj, hE_dens, hE_codeg⟩
  have hE_codeg₀ : ∀ p ∈ E, τ₀ * (Z₀.card : ℝ) ≤
      ((Z₀.filter (fun z => G.Adj p.1 z ∧ G.Adj p.2 z)).card : ℝ) :=
    fun p hp => le_trans (mul_le_mul_of_nonneg_right hτ_lb (Nat.cast_nonneg _)) (hE_codeg p hp)
  -- Steps 4–8: Core iteration
  rcases hthr n hn_ge_n₀ with ⟨hR, hused, hkst⟩
  let t : ℕ := Nat.floor (coreBlowupCoeff p₀ τ₀ * Real.log (n : ℝ))
  have hblow : HasEquipartiteTriangleBlowup G t :=
    codegree_core_blowup_of_tau G E X₀ Y₀ Z₀ hp₀ hp₀1 hτ0 hτ1
      hdXY hdXZ hdYZ hn2 hX hY hZ hE_sub hE_adj hE_dens hE_codeg₀ hR hused hkst
  refine ⟨t, ?_, hblow⟩
  -- Lower bound (t : ℝ) ≥ (cK3Bound a - ε) * log N
  have hn_lb : (ζ / 2) * (N : ℝ) ≤ (n : ℝ) := by
    have hfl_gt : ζ * (N : ℝ) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ ζ * (N : ℝ) := by
      have : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
      linarith
    linarith
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_n_lb : Real.log (N : ℝ) - Real.log (2 / ζ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((ζ / 2) * (N : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_lb
    have h2 : Real.log ((ζ / 2) * (N : ℝ)) = Real.log (N : ℝ) - Real.log (2 / ζ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)]
      have hinv : Real.log (ζ / 2) = -Real.log (2 / ζ) := by
        rw [← Real.log_inv, inv_div]
      linarith
    linarith
  have ht_gt : cK3Bound a * Real.log (n : ℝ) - 1 < (t : ℝ) := by
    dsimp [t]; rw [hc_id]; exact Nat.sub_one_lt_floor _
  have hlogN_ge : logN_thr ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (max logN_thr 2) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN_ge_thr
    have h2 : max logN_thr 2 ≤ Real.log (N : ℝ) := by
      calc
        max logN_thr 2 = Real.log (Real.exp (max logN_thr 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    exact le_trans (le_max_left _ _) h2
  have hε_margin : cK3Bound a * Real.log (2 / ζ) + 1 ≤ ε * Real.log (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hlogN_ge (le_of_lt hε)
    dsimp [logN_thr] at hm
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hm
    linarith
  have hmul_log := mul_le_mul_of_nonneg_left hlog_n_lb (le_of_lt hc_pos)
  linarith

/-- Non-vacuity lower bound on the number of distinct labeled triples in `Fin N`:
`(N : ℝ)^3 - 3 * (N : ℝ)^2 ≤ ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ)`. -/
lemma card_labeledTriangles_top_lb (N : ℕ) :
    (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 ≤
      ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ) := by
  let U := (Finset.univ : Finset (Fin N × Fin N × Fin N))
  let D12 := U.filter (fun t => t.1 = t.2.1)
  let D13 := U.filter (fun t => t.1 = t.2.2)
  let D23 := U.filter (fun t => t.2.1 = t.2.2)
  have hU_card : U.card = N ^ 3 := by
    dsimp [U]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hsub : U \ labeledTriangles (⊤ : SimpleGraph (Fin N)) ⊆ D12 ∪ D13 ∪ D23 := by
    intro ⟨x, y, z⟩ h
    dsimp [U] at h
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, labeledTriangles,
      Finset.mem_filter, SimpleGraph.top_adj, ne_eq] at h
    simp only [D12, D13, D23, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hD12_card : D12.card ≤ N ^ 2 := by
    have hbij : D12.card = (Finset.univ : Finset (Fin N × Fin N)).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
        simp only [D12, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases heq
        subst h1; subst h2; rfl
      · intro ⟨x, z⟩ _
        refine ⟨(x, x, z), ?_, rfl⟩
        simp [D12, U]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring_nf; exact le_refl _
  have hD13_card : D13.card ≤ N ^ 2 := by
    have hbij : D13.card = (Finset.univ : Finset (Fin N × Fin N)).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
        simp only [D13, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases heq
        subst h1; subst h2; rfl
      · intro ⟨x, y⟩ _
        refine ⟨(x, y, x), ?_, rfl⟩
        simp [D13, U]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring_nf; exact le_refl _
  have hD23_card : D23.card ≤ N ^ 2 := by
    have hbij : D23.card = (Finset.univ : Finset (Fin N × Fin N)).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
        simp only [D23, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases heq
        subst h1; subst h2; rfl
      · intro ⟨x, y⟩ _
        refine ⟨(x, y, y), ?_, rfl⟩
        simp [D23, U]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring_nf; exact le_refl _
  have hcomp_le : (U \ labeledTriangles (⊤ : SimpleGraph (Fin N))).card ≤ 3 * N ^ 2 := by
    calc
      (U \ labeledTriangles (⊤ : SimpleGraph (Fin N))).card
        ≤ (D12 ∪ D13 ∪ D23).card := Finset.card_le_card hsub
      _ ≤ (D12 ∪ D13).card + D23.card := Finset.card_union_le _ _
      _ ≤ D12.card + D13.card + D23.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ N ^ 2 + N ^ 2 + N ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hD12_card hD13_card) hD23_card
      _ = 3 * N ^ 2 := by ring
  have hpart : (U \ labeledTriangles (⊤ : SimpleGraph (Fin N))).card +
      (labeledTriangles (⊤ : SimpleGraph (Fin N))).card = N ^ 3 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), hU_card]
  have hpart_r : ((U \ labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ) +
      ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ) = (N : ℝ) ^ 3 := by
    exact_mod_cast hpart
  have hcomp_r : ((U \ labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ) ≤
      3 * (N : ℝ) ^ 2 := by exact_mod_cast hcomp_le
  linarith

/-- **Main Labeled `K_3` `a^{1/3}` Blowup Theorem**:
for every `a ∈ (0, 1)` and `ε > 0`, the hypothesis `|T(G)| ≥ a N^3` is non-vacuous for all
sufficiently large `N`, and every `N`-vertex simple graph `G` with `|T(G)| ≥ a N^3` contains
an equipartite triangle blowup `K_{t, t, t}` of part size `t ≥ (cK3Bound a - ε) log N`. -/
theorem nikiforov_triangle_blowup_one_third_labeled_proof
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      a * (N : ℝ) ^ 3 ≤ ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        a * (N : ℝ) ^ 3 ≤ ((labeledTriangles G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound a - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) := by
  refine ⟨?_, ?_⟩
  · rw [Filter.eventually_atTop]
    let N_nv : ℕ := Nat.ceil (3 / (1 - a)) + 1
    refine ⟨N_nv, fun N hN => ?_⟩
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have hN_ge : 3 / (1 - a) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (Nat.le_succ _) hN))
    have hmul : 3 ≤ (1 - a) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_ge (le_of_lt h1a)
      rwa [mul_div_cancel₀ _ (ne_of_gt h1a)] at this
    have hN2_nn : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
    have hcube : a * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 - 3 * (N : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmul hN2_nn
      linarith [show (1 - a) * (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 - a * (N : ℝ) ^ 3 by ring]
    exact le_trans hcube (card_labeledTriangles_top_lb N)
  · rcases tripartite_cut_to_blowup_atTop ha0 (le_of_lt ha1) hε with ⟨N₀, hN₀3, hpipe⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN G htri => ?_⟩
    have hN3 : 3 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact le_trans hN₀3 hN
    have htri' : a * ((Fintype.card (Fin N) : ℝ) ^ 3) ≤ ((labeledTriangles G).card : ℝ) := by
      rwa [Fintype.card_fin]
    rcases exists_tripartite_cut G ha0 hN3 htri' with
      ⟨V₀, V₁, V₂, hd01, hd02, hd12, hV0, hV1, hV2, hkap⟩
    rw [Fintype.card_fin] at hV0 hV1 hV2
    exact hpipe N hN (Fin N) (Fintype.card_fin N) G V₀ V₁ V₂ hd01 hd02 hd12 hV0 hV1 hV2 hkap

/-! ### Section 4: Exact `6 : 1` `cliqueFinset 3` Bijection & Unlabeled `K_3` Theorem -/

/-- The 6 permutations of a triple `(u, v, w)`. -/
def permTriple {α : Type*} (k : Fin 6) (t : α × α × α) : α × α × α :=
  if k.val = 0 then (t.1, t.2.1, t.2.2)
  else if k.val = 1 then (t.1, t.2.2, t.2.1)
  else if k.val = 2 then (t.2.1, t.1, t.2.2)
  else if k.val = 3 then (t.2.1, t.2.2, t.1)
  else if k.val = 4 then (t.2.2, t.1, t.2.1)
  else (t.2.2, t.2.1, t.1)

/-- Every pairwise-distinct triple `(a, b, c)` in `Fin N` arises as `permTriple k (u, v, w)`
for some `k : Fin 6` and strictly sorted `u < v < w`, with `{u, v, w} = {a, b, c}`. -/
lemma exists_sorted_permTriple {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (k : Fin 6) (u v w : Fin N),
      u < v ∧ v < w ∧
      permTriple k (u, v, w) = (a, b, c) ∧
      ({u, v, w} : Finset (Fin N)) = {a, b, c} := by
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt <;>
  rcases lt_or_gt_of_ne hac with hac_lt | hca_lt <;>
  rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
  · refine ⟨⟨0, by decide⟩, a, b, c, hab_lt, hbc_lt, rfl, rfl⟩
  · refine ⟨⟨1, by decide⟩, a, c, b, hac_lt, hcb_lt, rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd (lt_trans hab_lt hbc_lt) (not_lt.mpr (le_of_lt hca_lt))
  · refine ⟨⟨3, by decide⟩, c, a, b, hca_lt, hab_lt, rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨⟨2, by decide⟩, b, a, c, hba_lt, hac_lt, rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd (lt_trans hba_lt hac_lt) (not_lt.mpr (le_of_lt hcb_lt))
  · refine ⟨⟨4, by decide⟩, b, c, a, hbc_lt, hca_lt, rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨⟨5, by decide⟩, c, b, a, hcb_lt, hba_lt, rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Exact `6 : 1` identity `6 * (G.cliqueFinset 3).card = (labeledTriangles G).card`
for every simple graph `G` on `Fin N` (parametric over any `[DecidableRel G.Adj]` instance). -/
lemma six_mul_card_cliqueFinset_three {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    6 * (G.cliqueFinset 3).card = (labeledTriangles G).card := by
  let ordTri := (labeledTriangles G).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  -- Step A: ordTri.card = (G.cliqueFinset 3).card
  have hord_eq : ordTri.card = (G.cliqueFinset 3).card := by
    refine Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro ⟨u, v, w⟩ ht
      simp only [ordTri, labeledTriangles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [SimpleGraph.mem_cliqueFinset_iff, G.is3Clique_triple_iff]
      exact ht.1
    · intro ⟨u1, v1, w1⟩ h1 ⟨u2, v2, w2⟩ h2 heq
      simp only [ordTri, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨huv1, hvw1⟩
      rcases h2.2 with ⟨huv2, hvw2⟩
      have huw1 : u1 < w1 := lt_trans huv1 hvw1
      have huw2 : u2 < w2 := lt_trans huv2 hvw2
      have hm_u1 : u1 ∈ ({u2, v2, w2} : Finset (Fin N)) := by rw [← heq]; simp
      have hm_u2 : u2 ∈ ({u1, v1, w1} : Finset (Fin N)) := by rw [heq]; simp
      have hm_w1 : w1 ∈ ({u2, v2, w2} : Finset (Fin N)) := by rw [← heq]; simp
      have hm_w2 : w2 ∈ ({u1, v1, w1} : Finset (Fin N)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_u1 hm_u2 hm_w1 hm_w2
      have hu_le1 : u2 ≤ u1 := by
        rcases hm_u1 with rfl | rfl | rfl
        · exact le_refl _
        · exact le_of_lt huv2
        · exact le_of_lt huw2
      have hu_le2 : u1 ≤ u2 := by
        rcases hm_u2 with rfl | rfl | rfl
        · exact le_refl _
        · exact le_of_lt huv1
        · exact le_of_lt huw1
      have hu_eq : u1 = u2 := le_antisymm hu_le2 hu_le1
      have hw_le1 : w1 ≤ w2 := by
        rcases hm_w1 with rfl | rfl | rfl
        · exact le_of_lt huw2
        · exact le_of_lt hvw2
        · exact le_refl _
      have hw_le2 : w2 ≤ w1 := by
        rcases hm_w2 with rfl | rfl | rfl
        · exact le_of_lt huw1
        · exact le_of_lt hvw1
        · exact le_refl _
      have hw_eq : w1 = w2 := le_antisymm hw_le1 hw_le2
      have hm_v1 : v1 ∈ ({u2, v2, w2} : Finset (Fin N)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_v1
      have hv_eq : v1 = v2 := by
        rcases hm_v1 with h | h | h
        · exfalso; rw [← hu_eq] at h; exact ne_of_gt huv1 h
        · exact h
        · exfalso; rw [← hw_eq] at h; exact ne_of_lt hvw1 h
      rw [hu_eq, hv_eq, hw_eq]
    · intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff, G.is3Clique_iff] at hs
      rcases hs with ⟨a, b, c, hab_adj, hac_adj, hbc_adj, rfl⟩
      rcases exists_sorted_permTriple (G.ne_of_adj hab_adj) (G.ne_of_adj hac_adj)
        (G.ne_of_adj hbc_adj) with ⟨_k, u, v, w, huv, hvw, _hperm, hset⟩
      have hadj_uvw : G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
        have hcl : G.IsNClique 3 {a, b, c} :=
          G.is3Clique_triple_iff.mpr ⟨hab_adj, hac_adj, hbc_adj⟩
        rw [← hset] at hcl
        exact G.is3Clique_triple_iff.mp hcl
      refine ⟨(u, v, w), ?_, hset⟩
      simp only [ordTri, labeledTriangles, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj_uvw, huv, hvw⟩
  -- Step B: ((Finset.univ : Finset (Fin 6)) ×ˢ ordTri).card = (labeledTriangles G).card
  have hprod_eq : ((Finset.univ : Finset (Fin 6)) ×ˢ ordTri).card = (labeledTriangles G).card := by
    refine Finset.card_bij (fun p _ => permTriple p.1 p.2) ?_ ?_ ?_
    · intro ⟨k, u, v, w⟩ hp
      simp only [ordTri, labeledTriangles, Finset.mem_product, Finset.mem_univ,
        Finset.mem_filter, true_and] at hp ⊢
      rcases hp.1 with ⟨huv, huw, hvw⟩
      have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by
        have := k.isLt; omega
      rcases hk with h0 | h1 | h2 | h3 | h4 | h5
      · simp [permTriple, h0, huv, huw, hvw]
      · simp [permTriple, h1, huv, huw, hvw.symm]
      · simp [permTriple, h2, huv.symm, huw, hvw]
      · simp [permTriple, h3, huv.symm, huw.symm, hvw]
      · simp [permTriple, h4, huv, huw.symm, hvw.symm]
      · have h5' : ¬ k.val = 0 ∧ ¬ k.val = 1 ∧ ¬ k.val = 2 ∧ ¬ k.val = 3 ∧ ¬ k.val = 4 := by omega
        simp [permTriple, h5'.1, h5'.2.1, h5'.2.2.1, h5'.2.2.2.1, h5'.2.2.2.2,
          huv.symm, huw.symm, hvw.symm]
    · intro ⟨k1, u1, v1, w1⟩ h1 ⟨k2, u2, v2, w2⟩ h2 heq
      simp only [ordTri, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at h1 h2
      have ho1 : u1.val < v1.val ∧ v1.val < w1.val := h1.2
      have ho2 : u2.val < v2.val ∧ v2.val < w2.val := h2.2
      have hk1 := k1.isLt
      have hk2 := k2.isLt
      have h1_cases : k1.val = 0 ∨ k1.val = 1 ∨ k1.val = 2 ∨ k1.val = 3 ∨ k1.val = 4 ∨ k1.val = 5 := by omega
      have h2_cases : k2.val = 0 ∨ k2.val = 1 ∨ k2.val = 2 ∨ k2.val = 3 ∨ k2.val = 4 ∨ k2.val = 5 := by omega
      -- Extract coordinate equalities in ℕ and solve all 36 (k1, k2) pairs via omega!
      have hval_eq : (permTriple k1 (u1, v1, w1)).1.val = (permTriple k2 (u2, v2, w2)).1.val ∧
          (permTriple k1 (u1, v1, w1)).2.1.val = (permTriple k2 (u2, v2, w2)).2.1.val ∧
          (permTriple k1 (u1, v1, w1)).2.2.val = (permTriple k2 (u2, v2, w2)).2.2.val := by
        rw [heq]; exact ⟨rfl, rfl, rfl⟩
      unfold permTriple at hval_eq
      rcases h1_cases with c1 | c1 | c1 | c1 | c1 | c1 <;>
      rcases h2_cases with c2 | c2 | c2 | c2 | c2 | c2 <;>
      simp only [c1, c2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hval_eq
      all_goals
        first
        | omega
        | (have hk_eq : k1 = k2 := Fin.ext (by omega)
           have hu_eq : u1 = u2 := Fin.ext (by omega)
           have hv_eq : v1 = v2 := Fin.ext (by omega)
           have hw_eq : w1 = w2 := Fin.ext (by omega)
           rw [hk_eq, hu_eq, hv_eq, hw_eq])
    · intro ⟨a, b, c⟩ ht
      simp only [labeledTriangles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hab_adj, hac_adj, hbc_adj⟩
      rcases exists_sorted_permTriple (G.ne_of_adj hab_adj) (G.ne_of_adj hac_adj)
        (G.ne_of_adj hbc_adj) with ⟨k, u, v, w, huv, hvw, hperm, hset⟩
      have hadj_uvw : G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
        have hcl : G.IsNClique 3 {a, b, c} :=
          G.is3Clique_triple_iff.mpr ⟨hab_adj, hac_adj, hbc_adj⟩
        rw [← hset] at hcl
        exact G.is3Clique_triple_iff.mp hcl
      refine ⟨(k, (u, v, w)), ?_, hperm⟩
      simp only [ordTri, labeledTriangles, Finset.mem_product, Finset.mem_univ,
        Finset.mem_filter, true_and]
      exact ⟨hadj_uvw, huv, hvw⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hord_eq] at hprod_eq
  exact hprod_eq

/-- **Main Unlabeled `cliqueFinset 3` `γ^{1/3}` Blowup Theorem**
(directly improving Fox, Wigderson, and Zhou, `arXiv:2605.23301`, Theorem 1.1 / Theorem 6.2
from `γ^{1/2 + o(1)}` to `γ^{1/3 + o(1)}`):
for every `γ ∈ (0, 1 / 6)` and `ε > 0`, the hypothesis `(G.cliqueFinset 3).card ≥ γ N^3` is
non-vacuous for all sufficiently large `N`, and every `N`-vertex simple graph `G` with at least
`γ N^3` triangles contains `K_{t, t, t}` of part size `t ≥ (cK3Bound (6 * γ) - ε) log N`. -/
theorem nikiforov_triangle_blowup_one_third_cliqueFinset_proof
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 6) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ (((⊤ : SimpleGraph (Fin N)).cliqueFinset 3).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) →
        ∃ t : ℕ, (cK3Bound (6 * γ) - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasEquipartiteTriangleBlowup G t) := by
  have ha0 : 0 < 6 * γ := by linarith
  have ha1 : 6 * γ < 1 := by linarith
  rcases nikiforov_triangle_blowup_one_third_labeled_proof (6 * γ) ha0 ha1 ε hε with ⟨hnv, hmain⟩
  refine ⟨?_, ?_⟩
  · refine hnv.mono fun N hN => ?_
    have h6 : (6 : ℝ) * (((⊤ : SimpleGraph (Fin N)).cliqueFinset 3).card : ℝ) =
        ((labeledTriangles (⊤ : SimpleGraph (Fin N))).card : ℝ) := by
      exact_mod_cast six_mul_card_cliqueFinset_three (⊤ : SimpleGraph (Fin N))
    linarith
  · refine hmain.mono fun N hN G hcl => ?_
    have h6 : (6 : ℝ) * ((G.cliqueFinset 3).card : ℝ) = ((labeledTriangles G).card : ℝ) := by
      exact_mod_cast six_mul_card_cliqueFinset_three G
    exact hN G (by linarith)

/-! ### Section 5: Monotonicity & Color-Rigidity Extension to All 3-Vertex Graphs `H` -/

/-- **Main 3-Vertex Graph `γ^{1/3}` Blowup Theorem** (improving Fox, Wigderson, and Zhou,
`arXiv:2605.23301`, Theorem 1.2 / Proposition 6.4 for every 3-vertex graph `H`):
for **every** 3-vertex simple graph `H : SimpleGraph (Fin 3)`, every `γ ∈ (0, 1)`, and `ε > 0`,
the hypothesis `(labeledCopies H G).card ≥ γ N^3` is non-vacuous for all sufficiently large `N`,
and every `N`-vertex simple graph `G` with at least `γ N^3` labeled injective copies of `H`
contains a vertex-disjoint `t`-blowup `H[t]` (`HasGraphBlowup H G t`) with
`t ≥ (cK3Bound γ - ε) log N`. -/
theorem nikiforov_three_vertex_blowup_one_third_proof
    (H : SimpleGraph (Fin 3)) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ N : ℕ in Filter.atTop,
      γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H (⊤ : SimpleGraph (Fin N))).card : ℝ)) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin N),
        γ * (N : ℝ) ^ 3 ≤ ((labeledCopies H G).card : ℝ) →
        ∃ t : ℕ, (cK3Bound γ - ε) * Real.log (N : ℝ) ≤ (t : ℝ) ∧
          HasGraphBlowup H G t) := by
  refine ⟨?_, ?_⟩
  · -- Non-vacuity: every distinct triple (u, v, w) ∈ labeledTriangles ⊤ embeds H into ⊤!
    rcases nikiforov_triangle_blowup_one_third_labeled_proof γ hγ0 hγ1 ε hε with ⟨hnv, _⟩
    refine hnv.mono fun N hN => ?_
    have hle : (labeledTriangles (⊤ : SimpleGraph (Fin N))).card ≤
        (labeledCopies H (⊤ : SimpleGraph (Fin N))).card := by
      refine Finset.card_le_card_of_injOn
        (fun t : Fin N × Fin N × Fin N =>
          fun i : Fin 3 => if i.val = 0 then t.1 else if i.val = 1 then t.2.1 else t.2.2)
        ?_ ?_
      · intro ⟨u, v, w⟩ ht
        simp only [Finset.mem_coe, labeledTriangles, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.top_adj, ne_eq] at ht
        simp only [Finset.mem_coe, labeledCopies, Finset.mem_filter, Finset.mem_univ, true_and]
        have hinj : Function.Injective
            (fun i : Fin 3 => if i.val = 0 then u else if i.val = 1 then v else w) := by
          intro i j hij
          have hi := i.isLt; have hj := j.isLt
          have hic : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          have hjc : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
          rcases hic with ci | ci | ci <;> rcases hjc with cj | cj | cj <;>
            simp only [ci, cj, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hij
          · exact Fin.ext (by omega)
          · exact (ht.1 hij).elim
          · exact (ht.2.1 hij).elim
          · exact (ht.1 hij.symm).elim
          · exact Fin.ext (by omega)
          · exact (ht.2.2 hij).elim
          · exact (ht.2.1 hij.symm).elim
          · exact (ht.2.2 hij.symm).elim
          · exact Fin.ext (by omega)
        refine ⟨hinj, fun i j hij => ?_⟩
        rw [SimpleGraph.top_adj]
        exact fun hfeq => (H.ne_of_adj hij) (hinj hfeq)
      · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ heq
        have h0 := congr_fun heq (0 : Fin 3)
        have h1 := congr_fun heq (1 : Fin 3)
        have h2 := congr_fun heq (2 : Fin 3)
        simp at h0 h1 h2
        rw [h0, h1, h2]
    exact le_trans hN (by exact_mod_cast hle)
  · -- Universal H[t] blowup via 3-coloring + tripartite non-edge completion G''
    rcases tripartite_cut_to_blowup_atTop hγ0 (le_of_lt hγ1) hε with ⟨N₀, hN₀3, hpipe⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN G hcopies => ?_⟩
    have hN3 : 3 ≤ N := le_trans hN₀3 hN
    let Col := Fin N → Fin 3
    let part : Col → Fin 3 → Finset (Fin N) :=
      fun χ i => Finset.univ.filter (fun v => χ v = i)
    let alignedCopies (χ : Col) : Finset (Fin 3 → Fin N) :=
      (labeledCopies H G).filter (fun f => χ (f 0) = 0 ∧ χ (f 1) = 1 ∧ χ (f 2) = 2)
    -- Double count ∑_{χ} (alignedCopies χ).card = (labeledCopies H G).card * 3^(N - 3)
    have hdouble : (∑ χ : Col, (alignedCopies χ).card) =
        (labeledCopies H G).card * 3 ^ (N - 3) := by
      calc
        (∑ χ : Col, (alignedCopies χ).card)
          = ∑ χ : Col, ∑ f ∈ labeledCopies H G,
              (if χ (f 0) = 0 ∧ χ (f 1) = 1 ∧ χ (f 2) = 2 then 1 else 0) :=
              Finset.sum_congr rfl fun χ _ => Finset.card_filter _ _
        _ = ∑ f ∈ labeledCopies H G,
              ((Finset.univ : Finset Col).filter
                (fun χ => χ (f 0) = 0 ∧ χ (f 1) = 1 ∧ χ (f 2) = 2)).card := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun f _ => (Finset.card_filter _ _).symm
        _ = ∑ _f ∈ labeledCopies H G, 3 ^ (N - 3) := by
              refine Finset.sum_congr rfl fun f hf => ?_
              simp only [labeledCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              have h01 : f 0 ≠ f 1 := fun h => by have := hf.1 h; revert this; decide
              have h02 : f 0 ≠ f 2 := fun h => by have := hf.1 h; revert this; decide
              have h12 : f 1 ≠ f 2 := fun h => by have := hf.1 h; revert this; decide
              let S3 : Finset (Fin N) := {f 0, f 1, f 2}
              have hS3_card : S3.card = 3 := by
                dsimp [S3]
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                  Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
              let Rest := {x : Fin N // x ∉ S3}
              have hRest_card : Fintype.card Rest = N - 3 := by
                dsimp [Rest]
                rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS3_card]
              have htarget_card : (Finset.univ : Finset (Rest → Fin 3)).card = 3 ^ (N - 3) := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hRest_card]
              rw [← htarget_card]
              refine Finset.card_bij
                (fun (χ : Col) _ => (fun r : Rest => χ r.1))
                (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro χ1 h1 χ2 h2 heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                funext x
                by_cases hx0 : x = f 0
                · subst hx0; rw [h1.1, h2.1]
                · by_cases hx1 : x = f 1
                  · subst hx1; rw [h1.2.1, h2.2.1]
                  · by_cases hx2 : x = f 2
                    · subst hx2; rw [h1.2.2, h2.2.2]
                    · exact congr_fun heq ⟨x, by simp [S3, hx0, hx1, hx2]⟩
              · intro g _
                let χ : Col := fun x =>
                  if hx0 : x = f 0 then 0
                  else if hx1 : x = f 1 then 1
                  else if hx2 : x = f 2 then 2
                  else g ⟨x, by simp [S3, hx0, hx1, hx2]⟩
                refine ⟨χ, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, χ]
                  exact ⟨by simp, by simp [h01.symm], by simp [h02.symm, h12.symm]⟩
                · funext ⟨x, hxS⟩
                  have hx0 : x ≠ f 0 := fun h => hxS (by simp [S3, h])
                  have hx1 : x ≠ f 1 := fun h => hxS (by simp [S3, h])
                  have hx2 : x ≠ f 2 := fun h => hxS (by simp [S3, h])
                  dsimp [χ]; simp [hx0, hx1, hx2]
        _ = (labeledCopies H G).card * 3 ^ (N - 3) := by rw [Finset.sum_const, smul_eq_mul]
    have hCol_card : (Fintype.card Col : ℝ) = 27 * (3 : ℝ) ^ (N - 3) := by
      have hnat : Fintype.card Col = 3 ^ N := by
        dsimp [Col]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hsplit : (3 : ℕ) ^ N = 27 * 3 ^ (N - 3) := by
        have : N = 3 + (N - 3) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      rw [hnat, hsplit]; push_cast; rfl
    have hex_χ : ∃ χ : Col, (γ / 27) * (N : ℝ) ^ 3 ≤ ((alignedCopies χ).card : ℝ) := by
      by_contra hno
      have hall : ∀ χ : Col, ((alignedCopies χ).card : ℝ) < (γ / 27) * (N : ℝ) ^ 3 :=
        fun χ => lt_of_not_ge fun hge => hno ⟨χ, hge⟩
      have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hCol_ne fun χ _ => hall χ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCol_card] at hsum_lt
      have hsum_eq : (∑ χ : Col, ((alignedCopies χ).card : ℝ)) =
          ((labeledCopies H G).card : ℝ) * (3 : ℝ) ^ (N - 3) := by exact_mod_cast hdouble
      rw [hsum_eq] at hsum_lt
      have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (N - 3) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcopies (le_of_lt hpow_pos)
      linarith
    rcases hex_χ with ⟨χ, hχ⟩
    let V₀ := part χ 0
    let V₁ := part χ 1
    let V₂ := part χ 2
    -- Construct the 3-colorable non-edge completed graph G''!
    let G'' : SimpleGraph (Fin N) :=
      { Adj := fun u v => χ u ≠ χ v ∧ (G.Adj u v ∨ ¬ H.Adj (χ u) (χ v))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun hg => hg.symm) (fun hnh hh => hnh hh.symm)⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hd01 : Disjoint V₀ V₁ := by
      rw [Finset.disjoint_left]; intro v h0 h1
      have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; revert e1; decide
    have hd02 : Disjoint V₀ V₂ := by
      rw [Finset.disjoint_left]; intro v h0 h2
      have e0 := (Finset.mem_filter.mp h0).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e0] at e2; revert e2; decide
    have hd12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; revert e2; decide
    have hsum_N : V₀.card + V₁.card + V₂.card = N := by
      have huniv : V₀ ∪ V₁ ∪ V₂ = Finset.univ := by
        ext v
        simp only [V₀, V₁, V₂, part, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := (χ v).isLt
        have hval : (χ v).val = 0 ∨ (χ v).val = 1 ∨ (χ v).val = 2 := by omega
        rcases hval with h0 | h1 | h2 <;> simp [Fin.ext_iff, *]
      have hd_u : Disjoint (V₀ ∪ V₁) V₂ := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hc := congr_arg Finset.card huniv
      rw [Finset.card_union_of_disjoint hd_u, Finset.card_union_of_disjoint hd01,
        Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    -- Every aligned H-copy embeds injectively into triCount G'' V₀ V₁ V₂!
    have halign_le_tri : (alignedCopies χ).card ≤ triCount G'' V₀ V₁ V₂ := by
      unfold triCount
      refine Finset.card_le_card_of_injOn (fun f => (f 0, (f 1, f 2))) ?_ ?_
      · intro f hf
        simp only [Finset.mem_coe, alignedCopies, labeledCopies, Finset.mem_filter,
          Finset.mem_univ, true_and] at hf
        rcases hf with ⟨⟨_hinj, hadjH⟩, hc0, hc1, hc2⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, V₀, V₁, V₂, part,
          Finset.mem_univ, true_and]
        have hadj_pair : ∀ (i j : Fin 3), i ≠ j → χ (f i) = i → χ (f j) = j → G''.Adj (f i) (f j) := by
          intro i j hij hci hcj
          dsimp [G'']
          rw [hci, hcj]
          refine ⟨hij, ?_⟩
          by_cases hh : H.Adj i j
          · exact Or.inl (hadjH i j hh)
          · exact Or.inr hh
        exact ⟨⟨hc0, hc1, hc2⟩,
          hadj_pair 0 1 (by decide) hc0 hc1,
          hadj_pair 0 2 (by decide) hc0 hc2,
          hadj_pair 1 2 (by decide) hc1 hc2⟩
      · intro f1 _ f2 _ heq
        simp only [Prod.mk.injEq] at heq
        funext i
        have hi := i.isLt
        have hic : i = 0 ∨ i = 1 ∨ i = 2 := by
          have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h | h | h <;> simp [Fin.ext_iff, h]
        rcases hic with rfl | rfl | rfl
        · exact heq.1
        · exact heq.2.1
        · exact heq.2.2
    have htri_lb : (γ / 27) * (N : ℝ) ^ 3 ≤ (triCount G'' V₀ V₁ V₂ : ℝ) :=
      le_trans hχ (by exact_mod_cast halign_le_tri)
    have htri_le_prod : (triCount G'' V₀ V₁ V₂ : ℝ) ≤
        (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) := by
      have hgen : ∀ (H' : SimpleGraph (Fin N)),
          triCount H' V₀ V₁ V₂ ≤ V₀.card * V₁.card * V₂.card := by
        intro H'
        unfold triCount
        have h1 := Finset.card_filter_le (V₀ ×ˢ (V₁ ×ˢ V₂))
          (fun t => H'.Adj t.1 t.2.1 ∧ H'.Adj t.1 t.2.2 ∧ H'.Adj t.2.1 t.2.2)
        rwa [Finset.card_product, Finset.card_product, ← Nat.mul_assoc] at h1
      exact_mod_cast hgen G''
    have hV_le_N : ∀ W : Finset (Fin N), (W.card : ℝ) ≤ (N : ℝ) := fun W => by
      have := Finset.card_le_univ W
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN_pos 2
    have hV0_lb : (γ / 27) * (N : ℝ) ≤ (V₀.card : ℝ) := by
      have h1 : (γ / 27) * (N : ℝ) ^ 3 ≤ (V₀.card : ℝ) * (N : ℝ) ^ 2 := by
        calc
          (γ / 27) * (N : ℝ) ^ 3 ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) :=
            le_trans htri_lb htri_le_prod
          _ ≤ (V₀.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hV_le_N V₁) (hV_le_N V₂) (Nat.cast_nonneg _) (le_of_lt hN_pos)
          _ = (V₀.card : ℝ) * (N : ℝ) ^ 2 := by ring
      exact le_of_mul_le_mul_right (by linarith : ((γ / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ _) hN2_pos
    have hV1_lb : (γ / 27) * (N : ℝ) ≤ (V₁.card : ℝ) := by
      have h1 : (γ / 27) * (N : ℝ) ^ 3 ≤ (V₁.card : ℝ) * (N : ℝ) ^ 2 := by
        calc
          (γ / 27) * (N : ℝ) ^ 3 ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) :=
            le_trans htri_lb htri_le_prod
          _ = (V₁.card : ℝ) * ((V₀.card : ℝ) * (V₂.card : ℝ)) := by ring
          _ ≤ (V₁.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hV_le_N V₀) (hV_le_N V₂) (Nat.cast_nonneg _) (le_of_lt hN_pos)
          _ = (V₁.card : ℝ) * (N : ℝ) ^ 2 := by ring
      exact le_of_mul_le_mul_right (by linarith : ((γ / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ _) hN2_pos
    have hV2_lb : (γ / 27) * (N : ℝ) ≤ (V₂.card : ℝ) := by
      have h1 : (γ / 27) * (N : ℝ) ^ 3 ≤ (V₂.card : ℝ) * (N : ℝ) ^ 2 := by
        calc
          (γ / 27) * (N : ℝ) ^ 3 ≤ (V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ) :=
            le_trans htri_lb htri_le_prod
          _ = (V₂.card : ℝ) * ((V₀.card : ℝ) * (V₁.card : ℝ)) := by ring
          _ ≤ (V₂.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul (hV_le_N V₀) (hV_le_N V₁) (Nat.cast_nonneg _) (le_of_lt hN_pos)
          _ = (V₂.card : ℝ) * (N : ℝ) ^ 2 := by ring
      exact le_of_mul_le_mul_right (by linarith : ((γ / 27) * (N : ℝ)) * (N : ℝ) ^ 2 ≤ _) hN2_pos
    have hamgm : 27 * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤ (N : ℝ) ^ 3 := by
      have hsum_r : (V₀.card : ℝ) + (V₁.card : ℝ) + (V₂.card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum_N
      rw [← hsum_r]
      have h := am_gm_three (Nat.cast_nonneg V₀.card) (Nat.cast_nonneg V₁.card) (Nat.cast_nonneg V₂.card)
      linarith
    have hkap : γ * ((V₀.card : ℝ) * (V₁.card : ℝ) * (V₂.card : ℝ)) ≤
        (triCount G'' V₀ V₁ V₂ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ γ / 27)
      linarith
    -- Run master tripartite pipeline on G''!
    rcases hpipe N hN (Fin N) (Fintype.card_fin N) G'' V₀ V₁ V₂
      hd01 hd02 hd12 hV0_lb hV1_lb hV2_lb hkap with ⟨t, ht_lb, hblow⟩
    refine ⟨t, ht_lb, ?_⟩
    -- Color-rigidity projection: K_{t, t, t} in 3-colored G'' projects to HasGraphBlowup H G t!
    rcases hblow with ⟨A, B, C, hAc, hBc, hCc, _hdAB, _hdAC, _hdBC, hAB, hAC, hBC⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine ⟨fun _ => ∅, fun _ => Finset.card_empty,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ _ _ hu => (Finset.notMem_empty _ hu).elim⟩
    · rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a₀, ha₀⟩
      rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨b₀, hb₀⟩
      rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨c₀, hc₀⟩
      have hcab : χ a₀ ≠ χ b₀ := (hAB a₀ ha₀ b₀ hb₀).1
      have hcac : χ a₀ ≠ χ c₀ := (hAC a₀ ha₀ c₀ hc₀).1
      have hcbc : χ b₀ ≠ χ c₀ := (hBC b₀ hb₀ c₀ hc₀).1
      have hfin3_cover : ∀ i : Fin 3, i = χ a₀ ∨ i = χ b₀ ∨ i = χ c₀ := by
        intro i
        have := i.isLt; have := (χ a₀).isLt; have := (χ b₀).isLt; have := (χ c₀).isLt
        have : (χ a₀).val ≠ (χ b₀).val := fun h => hcab (Fin.ext h)
        have : (χ a₀).val ≠ (χ c₀).val := fun h => hcac (Fin.ext h)
        have : (χ b₀).val ≠ (χ c₀).val := fun h => hcbc (Fin.ext h)
        have : i.val = (χ a₀).val ∨ i.val = (χ b₀).val ∨ i.val = (χ c₀).val := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hA_col : ∀ a ∈ A, χ a = χ a₀ := by
        intro a ha
        have h1 : χ a ≠ χ b₀ := (hAB a ha b₀ hb₀).1
        have h2 : χ a ≠ χ c₀ := (hAC a ha c₀ hc₀).1
        rcases hfin3_cover (χ a) with h | h | h
        · exact h
        · exact (h1 h).elim
        · exact (h2 h).elim
      have hB_col : ∀ b ∈ B, χ b = χ b₀ := by
        intro b hb
        have h1 : χ b ≠ χ a₀ := (hAB a₀ ha₀ b hb).1.symm
        have h2 : χ b ≠ χ c₀ := (hBC b hb c₀ hc₀).1
        rcases hfin3_cover (χ b) with h | h | h
        · exact (h1 h).elim
        · exact h
        · exact (h2 h).elim
      have hC_col : ∀ c ∈ C, χ c = χ c₀ := by
        intro c hc
        have h1 : χ c ≠ χ a₀ := (hAC a₀ ha₀ c hc).1.symm
        have h2 : χ c ≠ χ b₀ := (hBC b₀ hb₀ c hc).1.symm
        rcases hfin3_cover (χ c) with h | h | h
        · exact (h1 h).elim
        · exact (h2 h).elim
        · exact h
      let P : Fin 3 → Finset (Fin N) :=
        fun i => if i = χ a₀ then A else if i = χ b₀ then B else C
      have hP_card : ∀ i : Fin 3, (P i).card = t := by
        intro i; dsimp [P]; split_ifs <;> assumption
      have hP_col : ∀ (i : Fin 3), ∀ u ∈ P i, χ u = i := by
        intro i u hu
        rcases hfin3_cover i with rfl | rfl | rfl
        · dsimp [P] at hu; simp only [↓reduceIte] at hu; exact hA_col u hu
        · dsimp [P] at hu; simp only [hcab.symm, ↓reduceIte] at hu; exact hB_col u hu
        · dsimp [P] at hu; simp only [hcac.symm, hcbc.symm, ↓reduceIte] at hu; exact hC_col u hu
      have hP_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (P i) (P j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro u hui huj
        exact hij ((hP_col i u hui).symm.trans (hP_col j u huj))
      have hP_G'' : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G''.Adj u v := by
        intro i j hij u hui v hvj
        rcases hfin3_cover i with rfl | rfl | rfl <;>
        rcases hfin3_cover j with rfl | rfl | rfl
        · exact (hij rfl).elim
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcab.symm] at hui hvj
          exact hAB u hui v hvj
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcac.symm, hcbc.symm] at hui hvj
          exact hAC u hui v hvj
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcab.symm] at hui hvj
          exact (hAB v hvj u hui).symm
        · exact (hij rfl).elim
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcab.symm, hcac.symm, hcbc.symm] at hui hvj
          exact hBC u hui v hvj
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcac.symm, hcbc.symm] at hui hvj
          exact (hAC v hvj u hui).symm
        · dsimp [P] at hui hvj
          simp only [↓reduceIte, hcab.symm, hcac.symm, hcbc.symm] at hui hvj
          exact (hBC v hvj u hui).symm
        · exact (hij rfl).elim
      refine ⟨P, hP_card, hP_disj, fun i j hij u hui v hvj => ?_⟩
      have hadj'' := hP_G'' i j (H.ne_of_adj hij) u hui v hvj
      dsimp [G''] at hadj''
      rw [hP_col i u hui, hP_col j v hvj] at hadj''
      rcases hadj''.2 with hg | hnh
      · exact hg
      · exact (hnh hij).elim

end NikiforovBlowupOneThird
