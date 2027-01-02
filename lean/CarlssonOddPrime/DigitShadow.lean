-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Base-`p` Digit Sums, Shadow Layer Bounds, and Uniform `p^{4/3}` / `p^{3/2}` Criteria

This module proves the combinatorial, algebraic, and asymptotic cores of Section 5.3--5.4:
1. **Lemma 5.5 (`ax:digits:layers`)** equality realization: for `p ≥ 2`, `h ≥ 1`, `m ≤ p^h`,
   the initial lex segment `D_m = {α ∈ {0,...,p-1}^h : boxVal h p α < m}` is a box down-set
   of size `m` whose degree-`≥ t` count equals `#{0 ≤ j < m : σ_p(j) ≥ t}` for every `t`.
2. **Theorem 5.6 (`ax:digits:main`)**:
   - Exact closed-form binomial identity for `m = u * p + r < p^2` (`0 ≤ u < p`, `0 ≤ r < p`):
     `digitExcessSum p (u * p + r) = Nat.choose (u + 2) 3 + Nat.choose (r + u + 2 - p) 2`.
   - Asymptotic `p^{4/3}` threshold: for every `0 < η < 6^(1/3)`, for all sufficiently large
     `p` and every `m ≤ (6^(1/3) - η) * p^(4/3)`, `digitExcessSum p m ≤ p - 2`.
3. **Theorem 5.7 (`ax:joint:main`)**:
   - Layer dimension test: `m < jointLayerSum p q a` combined with the Green/Greco layer
     bound implies `g_{p - 2q} < a`.
   - Radical annihilation `I_H^{2q} (J^{p-1-2q} V) = 0` from `I_H^2 (J^t V) ⊆ J^{t+3} V`
     and `J^{p-1+q} V = 0`.
   - Simultaneous norm-weight counting contradiction: `k_0 (p - 2q) ≤ d(p - 1) + 2e`
     is impossible when `d < ⌈p / q⌉ - 2` and `4q < p`.
   - Asymptotic `(1 - η) p^{3/2}` threshold: for every `0 < η < 1`, for all sufficiently
     large `p` and every `1 ≤ m ≤ (1 - η) * p^{3/2}`, setting `q = ⌈m/p⌉` and `a = ⌈p/q⌉ - 2`,
     we have `4q < p` and `m < jointLayerSum p q a`.
-/

namespace CarlssonOddPrime

/-! ### Part 1: Exact base-`p` digit sums and Theorem 5.6 binomial formula -/

/-- For `2 ≤ p`, `u < p`, `r < p`, the base-`p` digit sum of `u * p + r` is `u + r`. -/
theorem digitSum_mul_add {p u r : ℕ} (hp : 2 ≤ p) (hu : u < p) (hr : r < p) :
    digitSum p (u * p + r) = u + r := by
  unfold digitSum
  by_cases hu0 : u = 0
  · subst hu0
    simp only [zero_mul, zero_add]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.digits_of_lt p r hr0 hr]; simp
  · have hpos : 0 < u * p + r := by
      have : 1 ≤ u := Nat.pos_of_ne_zero hu0
      nlinarith
    have hmod : (u * p + r) % p = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (u * p + r) / p = u := by
      rw [mul_comm u p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hr, add_zero]
    rw [Nat.digits_def' (by omega : 1 < p) hpos, hmod, hdiv]
    rw [Nat.digits_of_lt p u hu0 hu]
    simp [add_comm]

/-- Partial block sum: for `2 ≤ p`, `u < p`, `r ≤ p`,
`∑_{k=0}^{r-1} max(0, u + k + 2 - p) = Nat.choose (r + u + 2 - p) 2`. -/
theorem partial_block_excess_sum {p u r : ℕ} (_hp : 2 ≤ p) (hu : u < p) (_hr : r ≤ p) :
    ∑ k ∈ Finset.range r, (u + k + 2 - p) = Nat.choose (r + u + 2 - p) 2 := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    have hle : u + 2 - p ≤ 1 := by omega
    interval_cases (u + 2 - p) <;> rfl
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hlt : r + u + 2 ≤ p
    · have h1 : r + u + 2 - p = 0 := by omega
      have h2 : u + r + 2 - p = 0 := by omega
      have h3 : r + 1 + u + 2 - p ≤ 1 := by omega
      rw [h1, h2]
      have hch0 : Nat.choose 0 2 = 0 := rfl
      have hch1 : Nat.choose (r + 1 + u + 2 - p) 2 = 0 := by
        interval_cases (r + 1 + u + 2 - p) <;> rfl
      omega
    · have hstep : r + 1 + u + 2 - p = (r + u + 2 - p) + 1 := by omega
      have hterm : u + r + 2 - p = r + u + 2 - p := by omega
      rw [hstep, hterm, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Full blocks sum: for `2 ≤ p` and `u ≤ p`,
`digitExcessSum p (u * p) = Nat.choose (u + 2) 3`. -/
theorem full_blocks_excess_sum {p u : ℕ} (hp : 2 ≤ p) (hu : u ≤ p) :
    digitExcessSum p (u * p) = Nat.choose (u + 2) 3 := by
  induction u with
  | zero =>
    simp [digitExcessSum]
  | succ u ih =>
    unfold digitExcessSum
    have hmul : (u + 1) * p = u * p + p := by ring
    rw [hmul, Finset.sum_range_add]
    have hprev : ∑ j ∈ Finset.range (u * p), (digitSum p j + 2 - p) = Nat.choose (u + 2) 3 :=
      ih (by omega)
    rw [hprev]
    have hblock : ∑ k ∈ Finset.range p, (digitSum p (u * p + k) + 2 - p) = Nat.choose (u + 2) 2 := by
      have hcongr : ∑ k ∈ Finset.range p, (digitSum p (u * p + k) + 2 - p) =
          ∑ k ∈ Finset.range p, (u + k + 2 - p) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [digitSum_mul_add hp (by omega) (Finset.mem_range.mp hk)]
      rw [hcongr, partial_block_excess_sum hp (by omega) le_rfl]
      have heq : p + u + 2 - p = u + 2 := by omega
      rw [heq]
    rw [hblock, show u + 1 + 2 = (u + 2) + 1 by omega, Nat.choose_succ_succ (u + 2) 2, add_comm]

/-- **Theorem 5.6 (`ax:digits:main`), exact closed-form binomial identity**:
For `m = u * p + r < p^2` with `2 ≤ p`, `u < p`, `r < p`,
`∑_{j=0}^{m-1} max(0, σ_p(j) - p + 2) = C(u + 2, 3) + C(max(0, r + u - p + 2), 2)`. -/
theorem digitExcessSum_eq_choose {p u r : ℕ} (hp : 2 ≤ p) (hu : u < p) (hr : r < p) :
    digitExcessSum p (u * p + r) =
      Nat.choose (u + 2) 3 + Nat.choose (r + u + 2 - p) 2 := by
  unfold digitExcessSum
  rw [Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range (u * p), (digitSum p j + 2 - p) = Nat.choose (u + 2) 3 :=
    full_blocks_excess_sum hp (by omega)
  have h2 : ∑ k ∈ Finset.range r, (digitSum p (u * p + k) + 2 - p) =
      Nat.choose (r + u + 2 - p) 2 := by
    have hcongr : ∑ k ∈ Finset.range r, (digitSum p (u * p + k) + 2 - p) =
        ∑ k ∈ Finset.range r, (u + k + 2 - p) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [digitSum_mul_add hp hu (lt_trans (Finset.mem_range.mp hk) hr)]
    rw [hcongr, partial_block_excess_sum hp hu (by omega)]
  rw [h1, h2]

/-- Completing the partial block gives `digitExcessSum p m ≤ C(m / p + 3, 3)` for `m < p^2`. -/
theorem digitExcessSum_le_choose_cube {p m : ℕ} (hp : 2 ≤ p) (hm : m < p ^ 2) :
    digitExcessSum p m ≤ Nat.choose (m / p + 3) 3 := by
  set u := m / p
  set r := m % p
  have hr : r < p := Nat.mod_lt m (by omega)
  have hu : u < p := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    simpa [pow_two] using hm
  have hdecomp : m = u * p + r := by
    have h := Nat.div_add_mod m p
    rw [mul_comm] at h; exact h.symm
  have h1 : digitExcessSum p m = Nat.choose (u + 2) 3 + Nat.choose (r + u + 2 - p) 2 := by
    conv_lhs => rw [hdecomp]
    exact digitExcessSum_eq_choose hp hu hr
  rw [h1]
  have hle : r + u + 2 - p ≤ u + 2 := Nat.sub_le_of_le_add (by linarith)
  have hch : Nat.choose (r + u + 2 - p) 2 ≤ Nat.choose (u + 2) 2 :=
    Nat.choose_le_choose 2 hle
  have hstep : Nat.choose (u + 3) 3 = Nat.choose (u + 2) 2 + Nat.choose (u + 2) 3 := by
    rw [show u + 3 = (u + 2) + 1 by omega, Nat.choose_succ_succ]
  omega

/-- Exact identity `6 * Nat.choose (u + 3) 3 = (u + 3) * (u + 2) * (u + 1)`. -/
theorem six_mul_choose_three (u : ℕ) :
    6 * Nat.choose (u + 3) 3 = (u + 3) * (u + 2) * (u + 1) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ u + 3 by omega)
  have hsub : u + 3 - 3 = u := by omega
  rw [hsub] at h
  have hfac : (u + 3).factorial = (u + 3) * (u + 2) * (u + 1) * u.factorial := by
    simp [Nat.factorial_succ]
    ring
  rw [hfac] at h
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  have hpos : 0 < u.factorial := Nat.factorial_pos u
  have hmul : (6 * Nat.choose (u + 3) 3) * u.factorial =
      ((u + 3) * (u + 2) * (u + 1)) * u.factorial := by linarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- **Theorem 5.6 (`ax:digits:main`), asymptotic `p^{4/3}` threshold**:
For any fixed `0 < η < 6^(1/3)`, there exists `P0 : ℕ` such that for all `p ≥ P0`
and all `m : ℕ` with `(m : ℝ) ≤ (6^(1/3) - η) * p^(4/3)`, we have
`digitExcessSum p m ≤ p - 2`. -/
theorem theorem_digits_asymptotic {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < (6 : ℝ) ^ ((1 : ℝ) / 3)) :
    ∃ P0 : ℕ, ∀ p ≥ P0, ∀ m : ℕ,
      (m : ℝ) ≤ ((6 : ℝ) ^ ((1 : ℝ) / 3) - η) * (p : ℝ) ^ ((4 : ℝ) / 3) →
      digitExcessSum p m ≤ p - 2 := by
  set c : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3) - η
  have hc_pos : 0 < c := by linarith
  have hc_lt : c < (6 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hc3_lt : c ^ 3 < 6 := by
    have h1 : c ^ (3 : ℕ) < ((6 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hc_lt (le_of_lt hc_pos) (by norm_num)
    have h2 : ((6 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    linarith
  set δ : ℝ := 6 - c ^ 3
  have hδ : 0 < δ := by linarith
  -- Choose M : ℕ large enough that for all p ≥ M^3:
  -- 1. c * p^(1/3) < p (so m < p^2)
  -- 2. (c * p^(1/3) + 3)^3 ≤ 6 * (p - 2)
  -- Since (c * t + 3)^3 = c^3 t^3 + 9 c^2 t^2 + 27 c t + 27,
  -- we need (9 c^2 + 27 c + 27 + 12) ≤ δ * t (for t = p^(1/3) ≥ 1)!
  let T : ℕ := max 2 (Nat.ceil ((9 * c ^ 2 + 27 * c + 39) / δ) + Nat.ceil c + 2)
  refine ⟨T ^ 3, ?_⟩
  intro p hp m hm
  have hT2 : 2 ≤ T := le_max_left _ _
  have hp8 : 8 ≤ p := by
    have : 2 ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hT2 3
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  set t : ℝ := (p : ℝ) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos _
  have ht3 : t ^ 3 = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    norm_num
  have ht4 : (p : ℝ) ^ ((4 : ℝ) / 3) = t * (p : ℝ) := by
    have h4 : (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 := by norm_num
    rw [h4, Real.rpow_add hp_pos, Real.rpow_one]
  have ht_ge_T : (T : ℝ) ≤ t := by
    have hTp : ((T : ℝ) ^ (3 : ℕ)) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpow : (T : ℝ) ^ (3 : ℕ) ≤ t ^ (3 : ℕ) := by rw [ht3]; exact hTp
    by_contra hlt
    push Not at hlt
    have hlt3 : t ^ (3 : ℕ) < (T : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num)
    linarith
  have ht2_ge : 2 ≤ t := le_trans (by exact_mod_cast hT2) ht_ge_T
  have ht1 : 1 ≤ t := by linarith
  have hT_big : (9 * c ^ 2 + 27 * c + 39) / δ ≤ (T : ℝ) := by
    have h1 : Nat.ceil ((9 * c ^ 2 + 27 * c + 39) / δ) ≤ T := by
      have : Nat.ceil ((9 * c ^ 2 + 27 * c + 39) / δ) + Nat.ceil c + 2 ≤ T := le_max_right _ _
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hc_le_T : c < (T : ℝ) := by
    have h1 : Nat.ceil c + 1 ≤ T := by
      have : Nat.ceil ((9 * c ^ 2 + 27 * c + 39) / δ) + Nat.ceil c + 2 ≤ T := le_max_right _ _
      omega
    have h2 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h3 : (Nat.ceil c : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast h1
    linarith
  -- Step 1: m < p^2
  have hm_lt : m < p ^ 2 := by
    have hm_le' : (m : ℝ) ≤ c * t * (p : ℝ) := by rw [ht4] at hm; linarith
    have hct_lt_p : c * t < (p : ℝ) := by
      rw [← ht3]
      have hc_lt_t : c < t := lt_of_lt_of_le hc_le_T ht_ge_T
      have ht2 : t < t ^ 2 := by nlinarith
      nlinarith
    have hmp2 : (m : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hmp2
  -- Step 2: u = m / p satisfies (u : ℝ) ≤ c * t
  set u := m / p
  have hu_le : (u : ℝ) ≤ c * t := by
    have hup : u * p ≤ m := Nat.div_mul_le_self m p
    have hupR : (u : ℝ) * (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hup
    have hle : (u : ℝ) * (p : ℝ) ≤ (c * t) * (p : ℝ) := by rw [ht4] at hm; linarith
    nlinarith
  -- Step 3: 6 * C(u + 3, 3) ≤ (c * t + 3)^3 ≤ 6 * (p - 2)
  have hbound_real : ((6 * Nat.choose (u + 3) 3 : ℕ) : ℝ) ≤ 6 * ((p - 2 : ℕ) : ℝ) := by
    rw [six_mul_choose_three u]
    push_cast
    have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    rw [hp2]
    have hcube : ((u : ℝ) + 3) * ((u : ℝ) + 2) * ((u : ℝ) + 1) ≤ (c * t + 3) ^ 3 := by
      have h1 : (u : ℝ) + 3 ≤ c * t + 3 := by linarith
      have h2 : (u : ℝ) + 2 ≤ c * t + 3 := by linarith
      have h3 : (u : ℝ) + 1 ≤ c * t + 3 := by linarith
      have h0 : 0 ≤ (u : ℝ) := by positivity
      have hct0 : 0 ≤ c * t + 3 := by positivity
      have hm1 : ((u : ℝ) + 3) * ((u : ℝ) + 2) ≤ (c * t + 3) * (c * t + 3) := mul_le_mul h1 h2 (by linarith) hct0
      have hm2 : ((u : ℝ) + 3) * ((u : ℝ) + 2) * ((u : ℝ) + 1) ≤ ((c * t + 3) * (c * t + 3)) * (c * t + 3) :=
        mul_le_mul hm1 h3 (by linarith) (by positivity)
      linarith [show ((c * t + 3) * (c * t + 3)) * (c * t + 3) = (c * t + 3) ^ 3 by ring]
    have hpoly : (c * t + 3) ^ 3 = c ^ 3 * t ^ 3 + 9 * c ^ 2 * t ^ 2 + 27 * c * t + 27 := by ring
    have herr : 9 * c ^ 2 * t ^ 2 + 27 * c * t + 39 ≤ δ * t ^ 3 := by
      have hmul : 9 * c ^ 2 + 27 * c + 39 ≤ δ * t := by
        have h1 : (9 * c ^ 2 + 27 * c + 39) / δ ≤ t := le_trans hT_big ht_ge_T
        linarith [(div_le_iff₀ hδ).mp h1]
      have ht2_pos : 0 < t ^ 2 := by positivity
      have h2 : (9 * c ^ 2 + 27 * c + 39) * t ^ 2 ≤ (δ * t) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt ht2_pos)
      have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
      have h1_le_t2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
    have hfinal : (c * t + 3) ^ 3 ≤ 6 * ((p : ℝ) - 2) := by
      rw [hpoly, ← ht3]
      have : δ = 6 - c ^ 3 := rfl
      nlinarith
    linarith
  have hbound_nat : 6 * Nat.choose (u + 3) 3 ≤ 6 * (p - 2) := by
    exact_mod_cast hbound_real
  have hchoose_le : Nat.choose (u + 3) 3 ≤ p - 2 := by omega
  exact le_trans (digitExcessSum_le_choose_cube (by omega) hm_lt) hchoose_le

/-! ### Part 2: Lemma 5.5 (`ax:digits:layers`) equality witness for `m ≤ p^h` -/

/-- Decoding a natural number `j < p^h` to its `h`-tuple of base-`p` digits. -/
def natToBox (h p j : ℕ) : Fin h → ℕ :=
  fun i => (j / p ^ i.1) % p

theorem natToBox_lt {h p j : ℕ} (hp : 0 < p) (i : Fin h) :
    natToBox h p j i < p :=
  Nat.mod_lt _ hp

theorem boxVal_natToBox {h p : ℕ} (hp : 0 < p) :
    ∀ j < p ^ h, boxVal h p (natToBox h p j) = j := by
  induction h with
  | zero =>
    intro j hj
    simp only [pow_zero] at hj
    have hj0 : j = 0 := by omega
    subst hj0; simp [boxVal]
  | succ h ih =>
    intro j hj
    unfold boxVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have htail : ∑ i : Fin h, natToBox (h + 1) p j i.succ * (p * p ^ i.1) =
        p * boxVal h p (natToBox h p (j / p)) := by
      unfold boxVal
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [natToBox, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [htail]
    have hdiv_lt : j / p < p ^ h := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ] using hj
    rw [ih (j / p) hdiv_lt]
    simp only [natToBox, Fin.val_zero, pow_zero, Nat.div_one]
    have h := Nat.div_add_mod j p
    linarith

theorem natToBox_boxVal {h p : ℕ} (hp : 0 < p) (α : Fin h → ℕ)
    (hα : ∀ i, α i < p) :
    natToBox h p (boxVal h p α) = α := by
  induction h with
  | zero => ext i; exact Fin.elim0 i
  | succ h ih =>
    have hval : boxVal (h + 1) p α = α 0 + p * boxVal h p (fun i => α i.succ) := by
      unfold boxVal
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; ring
    have hdiv : boxVal (h + 1) p α / p = boxVal h p (fun i => α i.succ) := by
      rw [hval, add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hα 0), add_zero]
    have hmod : boxVal (h + 1) p α % p = α 0 := by
      rw [hval, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hα 0)]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [natToBox, hmod]
    · intro k
      have hk := congrFun (ih (fun j => α j.succ) (fun j => hα j.succ)) k
      simpa [natToBox, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hk

theorem boxDeg_natToBox_eq_digitSum {h p : ℕ} (hp : 2 ≤ p) :
    ∀ j < p ^ h, boxDeg h (natToBox h p j) = digitSum p j := by
  induction h with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0; simp [boxDeg, digitSum]
  | succ h ih =>
    intro j hj
    unfold boxDeg
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin h, natToBox (h + 1) p j i.succ =
        boxDeg h (natToBox h p (j / p)) := by
      unfold boxDeg
      apply Finset.sum_congr rfl
      intro i _
      simp [natToBox, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [htail]
    have hdiv_lt : j / p < p ^ h := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      simpa [pow_succ] using hj
    rw [ih (j / p) hdiv_lt]
    simp only [natToBox, Fin.val_zero, pow_zero, Nat.div_one]
    by_cases hj0 : j = 0
    · subst hj0; simp [digitSum]
    · unfold digitSum
      rw [Nat.digits_def' (by omega : 1 < p) (Nat.pos_of_ne_zero hj0)]
      simp

/-- **Lemma 5.5 (`ax:digits:layers`), equality realization for `m ≤ p^h`**:
For `2 ≤ p` and `m ≤ p^h`, the initial box segment `D_m = {α : boxVal h p α < m}`
is a box down-set of size `m` attaining equality
`#(D_m ∩ {deg ≥ t}) = #{0 ≤ j < m : σ_p(j) ≥ t}` for every `t` simultaneously. -/
theorem lemma_digits_layers_equality_witness {h p m : ℕ} (hp : 2 ≤ p) (hm : m ≤ p ^ h) :
    ∃ D : Finset (Fin h → ℕ),
      IsBoxDownSet h p D ∧
      D.card = m ∧
      ∀ t : ℕ, (D.filter (fun α => t ≤ boxDeg h α)).card =
        ((Finset.range m).filter (fun j => t ≤ digitSum p j)).card := by
  let D : Finset (Fin h → ℕ) := (Finset.range m).image (natToBox h p)
  have hinj : Set.InjOn (natToBox h p) (Finset.range m : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < p ^ h := lt_of_lt_of_le (Finset.mem_range.mp hj1) hm
    have h2 : j2 < p ^ h := lt_of_lt_of_le (Finset.mem_range.mp hj2) hm
    have hv := congrArg (boxVal h p) heq
    rwa [boxVal_natToBox (by omega) j1 h1, boxVal_natToBox (by omega) j2 h2] at hv
  refine ⟨D, ?_, ?_, ?_⟩
  · constructor
    · intro α hα i
      rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩
      exact natToBox_lt (by omega) i
    · intro α hα β hβα
      rcases Finset.mem_image.mp hα with ⟨j, hj, rfl⟩
      have hjlt : j < p ^ h := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
      have hβlt : ∀ i, β i < p := fun i => lt_of_le_of_lt (hβα i) (natToBox_lt (by omega) i)
      have hval_le : boxVal h p β ≤ j := by
        calc
          boxVal h p β ≤ boxVal h p (natToBox h p j) := by
            unfold boxVal
            exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hβα i))
          _ = j := boxVal_natToBox (by omega) j hjlt
      refine Finset.mem_image.mpr ⟨boxVal h p β, ?_, natToBox_boxVal (by omega) β hβlt⟩
      exact Finset.mem_range.mpr (lt_of_le_of_lt hval_le (Finset.mem_range.mp hj))
  · exact Finset.card_image_of_injOn hinj |>.trans (Finset.card_range m)
  · intro t
    symm
    refine Finset.card_bij (fun j _ => natToBox h p j) ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjlt : j < p ^ h := lt_of_lt_of_le (Finset.mem_range.mp hj'.1) hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hj'.1, rfl⟩, ?_⟩
      rw [boxDeg_natToBox_eq_digitSum hp j hjlt]
      exact hj'.2
    · intro j1 hj1 j2 hj2 heq
      exact hinj (Finset.mem_filter.mp hj1).1 (Finset.mem_filter.mp hj2).1 heq
    · intro α hα
      have hα' := Finset.mem_filter.mp hα
      rcases Finset.mem_image.mp hα'.1 with ⟨j, hj, rfl⟩
      have hjlt : j < p ^ h := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
      refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
      rw [← boxDeg_natToBox_eq_digitSum hp j hjlt]
      exact hα'.2

/-! ### Part 3: Theorem 5.7 (`ax:joint:main`) — Layer test, radical killing, norm counting, and `p^{3/2}` bound -/

/-- **Theorem 5.7 (`ax:joint:main`), dimension criterion**:
If `g : ℕ → ℕ` satisfies `∑_{i=0}^{p-2q} g i ≤ m` and the Green/Greco layer bound
`∀ i ≤ p - 2q, min (i + 1) (g (p - 2q)) ≤ g i`, then `m < jointLayerSum p q a`
forces `g (p - 2q) < a`. -/
theorem theorem_joint_layer_dim_criterion {p q a m : ℕ} (g : ℕ → ℕ)
    (hsum : ∑ i ∈ Finset.range (p - 2 * q + 1), g i ≤ m)
    (hgreco : ∀ i ≤ p - 2 * q, min (i + 1) (g (p - 2 * q)) ≤ g i)
    (hm : m < jointLayerSum p q a) :
    g (p - 2 * q) < a := by
  by_contra hge
  push Not at hge
  have hle : jointLayerSum p q a ≤ ∑ i ∈ Finset.range (p - 2 * q + 1), g i := by
    unfold jointLayerSum
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ p - 2 * q := by
      have := Finset.mem_range.mp hi; omega
    exact le_trans (min_le_min_left (i + 1) hge) (hgreco i hi')
  omega

/-- **Theorem 5.7 (`ax:joint:main`), `I_H^{2q} (J^{p-1-2q} V) = 0`**:
If `H ≤ M.genSpan` satisfies `I_H^2 (J^t V) ≤ J^{t+3} V`, then iterating yields
`I_H^{2r} (J^t V) ≤ J^{t + 3r} V` for all `r`, and hence `I_H^{2q} (J^{p-1-2q} V) = ⊥`
whenever `J^{p-1+q} V = ⊥`. -/
theorem theorem_joint_radical_kill {k : Type*} [Field k] {h p : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] (M : TruncatedPolyModule k h p V)
    (H : Submodule k (Module.End k V)) (hH : H ≤ M.genSpan)
    (t : ℕ) (hstep : TruncatedPolyModule.subspacePow H (M.radPow t) 2 ≤ M.radPow (t + 3)) :
    ∀ r : ℕ, TruncatedPolyModule.subspacePow H (M.radPow t) (2 * r) ≤ M.radPow (t + 3 * r) := by
  -- Helper: every element of M.genSpan commutes with every M.act i
  have hcomm_gen : ∀ f ∈ M.genSpan, ∀ i : Fin h, f * M.act i = M.act i * f := by
    intro f hf i
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨j, rfl⟩
      exact M.comm j i
    | zero => simp
    | add f1 f2 _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
    | smul c f1 _ h1 => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h1]
  -- Helper: subspacePow is monotone in W
  have hmono : ∀ (m : ℕ) {W1 W2 : Submodule k V}, W1 ≤ W2 →
      TruncatedPolyModule.subspacePow H W1 m ≤ TruncatedPolyModule.subspacePow H W2 m := by
    intro m
    induction m with
    | zero => intro _ _ h; exact h
    | succ m ih =>
      intro W1 W2 h
      exact iSup_le fun f => le_iSup_of_le f (Submodule.map_mono (ih h))
  -- Helper: subspacePow H (W.map (M.act i)) m ≤ (subspacePow H W m).map (M.act i)
  have hcomm_sub : ∀ (m : ℕ) (W : Submodule k V) (i : Fin h),
      TruncatedPolyModule.subspacePow H (W.map (M.act i)) m ≤
        (TruncatedPolyModule.subspacePow H W m).map (M.act i) := by
    intro m
    induction m with
    | zero => intro _ _; exact le_rfl
    | succ m ih =>
      intro W i
      refine iSup_le fun f => ?_
      calc
        (TruncatedPolyModule.subspacePow H (W.map (M.act i)) m).map f.1
            ≤ ((TruncatedPolyModule.subspacePow H W m).map (M.act i)).map f.1 :=
          Submodule.map_mono (ih W i)
        _ = ((TruncatedPolyModule.subspacePow H W m).map f.1).map (M.act i) := by
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          have hc := hcomm_gen f.1 (hH f.2) i
          change Submodule.map (f.1 * M.act i) _ = Submodule.map (M.act i * f.1) _
          rw [hc]
        _ ≤ (TruncatedPolyModule.subspacePow H W (m + 1)).map (M.act i) :=
          Submodule.map_mono (le_iSup (fun g : H => (TruncatedPolyModule.subspacePow H W m).map g.1) f)
  -- Helper: subspacePow H (M.radPow (t + d)) 2 ≤ M.radPow (t + d + 3) by induction on d
  have hshift : ∀ d : ℕ,
      TruncatedPolyModule.subspacePow H (M.radPow (t + d)) 2 ≤ M.radPow (t + d + 3) := by
    intro d
    induction d with
    | zero => exact hstep
    | succ d ih =>
      -- radPow (t + d + 1) = ⨆ i, (radPow (t + d)).map (act i)
      -- subspacePow distributes over iSup!
      have hsup : ∀ (m : ℕ) (S : Fin h → Submodule k V),
          TruncatedPolyModule.subspacePow H (⨆ i, S i) m ≤
            ⨆ i, TruncatedPolyModule.subspacePow H (S i) m := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ihm =>
          intro S
          refine iSup_le fun f => ?_
          calc
            (TruncatedPolyModule.subspacePow H (⨆ i, S i) m).map f.1
                ≤ (⨆ i, TruncatedPolyModule.subspacePow H (S i) m).map f.1 :=
              Submodule.map_mono (ihm S)
            _ = ⨆ i, (TruncatedPolyModule.subspacePow H (S i) m).map f.1 := Submodule.map_iSup _ _
            _ ≤ ⨆ i, TruncatedPolyModule.subspacePow H (S i) (m + 1) :=
              iSup_mono fun i => le_iSup (fun g : H => (TruncatedPolyModule.subspacePow H (S i) m).map g.1) f
      calc
        TruncatedPolyModule.subspacePow H (M.radPow (t + (d + 1))) 2
            = TruncatedPolyModule.subspacePow H (⨆ i, (M.radPow (t + d)).map (M.act i)) 2 := rfl
        _ ≤ ⨆ i, TruncatedPolyModule.subspacePow H ((M.radPow (t + d)).map (M.act i)) 2 := hsup 2 _
        _ ≤ ⨆ i, (TruncatedPolyModule.subspacePow H (M.radPow (t + d)) 2).map (M.act i) :=
          iSup_mono fun i => hcomm_sub 2 _ i
        _ ≤ ⨆ i, (M.radPow (t + d + 3)).map (M.act i) :=
          iSup_mono fun i => Submodule.map_mono ih
        _ = M.radPow (t + (d + 1) + 3) := by
          have heq : t + (d + 1) + 3 = (t + d + 3) + 1 := by omega
          rw [heq]; rfl
  -- Helper: subspacePow H W (a + b) = subspacePow H (subspacePow H W a) b
  have hadd : ∀ (a b : ℕ) (W : Submodule k V),
      TruncatedPolyModule.subspacePow H W (a + b) =
        TruncatedPolyModule.subspacePow H (TruncatedPolyModule.subspacePow H W a) b := by
    intro a b
    induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro W
      show ⨆ f : H, (TruncatedPolyModule.subspacePow H W (a + b)).map f.1 = _
      rw [ih W]
      rfl
  intro r
  induction r with
  | zero => simp [TruncatedPolyModule.subspacePow]
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2, hadd (2 * r) 2]
    calc
      TruncatedPolyModule.subspacePow H (TruncatedPolyModule.subspacePow H (M.radPow t) (2 * r)) 2
          ≤ TruncatedPolyModule.subspacePow H (M.radPow (t + 3 * r)) 2 := hmono 2 ih
      _ ≤ M.radPow (t + 3 * r + 3) := hshift (3 * r)
      _ = M.radPow (t + 3 * (r + 1)) := by rfl

/-- **Theorem 5.7 (`ax:joint:main`), simultaneous norm-weight counting contradiction**:
In a nonzero term of the diagonal norm expansion on `s ≤ h - 1` slots with slot degrees
`b_i ≤ (p - 1) + q` and `∑ b_i ≥ h(p - 1)`, letting `k_0` count slots with `b_i ≥ p` and
`e = (∑ b_i) - h(p - 1)`, the outside-`H` budget `k_0 (p - 2q) ≤ d(p - 1) + 2e`
is impossible whenever `4q < p` and `d < ⌈p / q⌉ - 2`. -/
theorem theorem_joint_norm_counting {h p q d s : ℕ}
    (hh : 1 ≤ h) (hp : 3 ≤ p) (hq1 : 1 ≤ q) (h4q : 4 * q < p)
    (hd : d < ceilDiv p q - 2) (hs : s ≤ h - 1)
    (b : Fin s → ℕ) (hb_le : ∀ i, b i ≤ p - 1 + q)
    (hsum_ge : h * (p - 1) ≤ ∑ i : Fin s, b i) :
    let k0 := (Finset.univ.filter (fun i : Fin s => p ≤ b i)).card
    let e := (∑ i : Fin s, b i) - h * (p - 1)
    (e + (p - 1) ≤ k0 * q ∧ 0 < k0) ∧
    ¬ (k0 * (p - 2 * q) ≤ d * (p - 1) + 2 * e) := by
  intro k0 e
  -- Split ∑ b i into slots with b i ≥ p (at most p - 1 + q each) and slots with b i ≤ p - 1
  have hsum_le : ∑ i : Fin s, b i ≤ s * (p - 1) + k0 * q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s => p ≤ b i)]
    have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin s => p ≤ b i), b i ≤
        k0 * (p - 1 + q) := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => p ≤ b i), b i
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s => p ≤ b i), (p - 1 + q) :=
          Finset.sum_le_sum (fun i _ => hb_le i)
        _ = k0 * (p - 1 + q) := by simp [k0]
    have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ p ≤ b i), b i ≤
        (s - k0) * (p - 1) := by
      have hcard_lo : (Finset.univ.filter (fun i : Fin s => ¬ p ≤ b i)).card = s - k0 := by
        have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin s)))
          (p := fun i : Fin s => p ≤ b i) (f := fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
        omega
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ p ≤ b i), b i
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s => ¬ p ≤ b i), (p - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          omega
        _ = (s - k0) * (p - 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_lo]
    have hk0_le_s : k0 ≤ s := by
      simpa [k0, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun i => p ≤ b i)
    have hcombine : k0 * (p - 1 + q) + (s - k0) * (p - 1) = s * (p - 1) + k0 * q := by
      calc
        k0 * (p - 1 + q) + (s - k0) * (p - 1) = (k0 + (s - k0)) * (p - 1) + k0 * q := by ring
        _ = s * (p - 1) + k0 * q := by rw [Nat.add_sub_of_le hk0_le_s]
    omega
  have hsP : s * (p - 1) + (p - 1) ≤ h * (p - 1) := by
    have hs1 : s + 1 ≤ h := by omega
    calc
      s * (p - 1) + (p - 1) = (s + 1) * (p - 1) := by ring
      _ ≤ h * (p - 1) := Nat.mul_le_mul_right (p - 1) hs1
  have he_le : e + (p - 1) ≤ k0 * q := by omega
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk0z : k0 = 0 := by omega
    rw [hk0z, zero_mul] at he_le
    omega
  refine ⟨⟨he_le, hk0_pos⟩, ?_⟩
  intro hbudget
  -- From hbudget: k0 * (p - 2q) ≤ d * (p - 1) + 2 * e
  -- and 2 * e + 2 * (p - 1) ≤ 2 * k0 * q
  -- Thus k0 * (p - 4q) + 2 * (p - 1) ≤ d * (p - 1)
  -- Wait: check carefully!
  -- k0 * (p - 2q) + 2 * (p - 1) ≤ d * (p - 1) + 2 * (e + (p - 1)) ≤ d * (p - 1) + 2 * k0 * q
  -- => k0 * (p - 4q) + 2 * (p - 1) ≤ d * (p - 1) (so d ≥ 2 and k0 * (p - 4q) ≤ (d - 2) * (p - 1))!
  -- Wait: check the paper's sign!
  -- Paper: k0 (p - 2q) ≤ dP + 2e ≤ (d - 2)P + 2 k0 q (Wait: 2e ≤ 2 k0 q - 2P, so dP + 2e ≤ (d - 2)P + 2 k0 q!)
  -- WAIT A SECOND! Look at paper line 2388:
  -- k0 (p - 2q) ≤ d P + 2 e ≤ (d - 2) P + 2 k0 q
  -- => k0 (p - 4q) ≤ (d - 2) P
  -- Since k0 q ≥ P:
  -- (p - 4q) * P ≤ (p - 4q) * k0 * q = q * (k0 * (p - 4q)) ≤ q * (d - 2) * P
  -- => p - 4q ≤ q * (d - 2) => p ≤ (d + 2) * q!
  -- Check: if d < ceilDiv p q - 2, then d + 2 < ceilDiv p q = (p + q - 1) / q,
  -- so (d + 2) * q < p!! CONTRADICTION!
  -- Wait: what if d < 2? Then k0 * (p - 4q) + 2 * (p - 1) ≤ d * (p - 1) < 2 * (p - 1), impossible since k0*(p-4q) ≥ 0!
  have h1 : k0 * (p - 4 * q) + 2 * (p - 1) ≤ d * (p - 1) := by
    have hsplit : k0 * (p - 2 * q) = k0 * (p - 4 * q) + 2 * (k0 * q) := by
      have : p - 2 * q = (p - 4 * q) + 2 * q := by omega
      rw [this]; ring
    omega
  have h2 : 2 ≤ d := by
    by_contra hlt2
    have hle1 : d ≤ 1 := by omega
    have hmul : d * (p - 1) ≤ 1 * (p - 1) := Nat.mul_le_mul_right (p - 1) hle1
    omega
  have h3 : k0 * (p - 4 * q) ≤ (d - 2) * (p - 1) := by
    have : d * (p - 1) = (d - 2) * (p - 1) + 2 * (p - 1) := by
      have hd2 : d = (d - 2) + 2 := by omega
      conv_lhs => rw [hd2]
      ring
    omega
  have h4 : (p - 4 * q) * (p - 1) ≤ ((d - 2) * q) * (p - 1) := by
    calc
      (p - 4 * q) * (p - 1) ≤ (p - 4 * q) * (k0 * q) :=
        Nat.mul_le_mul_left (p - 4 * q) (by omega)
      _ = q * (k0 * (p - 4 * q)) := by ring
      _ ≤ q * ((d - 2) * (p - 1)) := Nat.mul_le_mul_left q h3
      _ = ((d - 2) * q) * (p - 1) := by ring
  have h5 : p - 4 * q ≤ (d - 2) * q :=
    Nat.le_of_mul_le_mul_right h4 (by omega : 0 < p - 1)
  have h6 : p ≤ (d + 2) * q := by
    have : (d + 2) * q = (d - 2) * q + 4 * q := by
      have hd2 : d + 2 = (d - 2) + 4 := by omega
      rw [hd2]; ring
    omega
  -- But d < ceilDiv p q - 2 implies (d + 2) * q < p!
  have hceil : d + 2 < ceilDiv p q := by omega
  unfold ceilDiv at hceil
  have hdiv : (d + 2) * q < p := by
    have hle : d + 3 ≤ (p + q - 1) / q := by omega
    have hmul := Nat.mul_le_mul_right q hle
    have hdiv_mul := Nat.div_mul_le_self (p + q - 1) q
    have h7 : (d + 3) * q ≤ p + q - 1 := le_trans hmul hdiv_mul
    have h8 : (d + 3) * q = (d + 2) * q + q := by ring
    omega
  omega

/-- Pure real arithmetic core for the `(1 - η) p^{3/2}` lower bound in Theorem 5.7. -/
theorem joint_asymptotic_real_ineq {c s Q0 A0 : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hs20 : 20 ≤ s)
    (h10c : 10 / c ≤ s) (h10c2g : 10 / (c ^ 2 * (1 / c - c)) ≤ s)
    (hQ0_lt : Q0 < c * s + 1) (hA0_nonneg : 0 ≤ A0)
    (hA0_lb : s / c - (1 / c ^ 2 + 2) ≤ A0) (hA0_ub : A0 ≤ s / c) :
    c * s ^ 3 < (s ^ 2 - 2 * Q0 + 1 - A0) * A0 := by
  have hcne : c ≠ 0 := ne_of_gt hc0
  have hγ : 0 < 1 / c - c := by
    have : 1 / c - c = (1 - c ^ 2) / c := by field_simp [hcne]
    rw [this]; exact div_pos (by nlinarith) hc0
  have hloss1 : (2 * Q0 + A0 - 1) * A0 ≤ (2 * c * s + s / c + 1) * (s / c) := by
    have h1 : 2 * Q0 + A0 - 1 ≤ 2 * c * s + s / c + 1 := by linarith
    have h2 : 0 ≤ 2 * c * s + s / c + 1 := by positivity
    exact mul_le_mul h1 hA0_ub hA0_nonneg h2
  have hsc_le : s / c ≤ s ^ 2 / c ^ 2 := by
    rw [div_le_div_iff₀ hc0 (by positivity : (0 : ℝ) < c ^ 2)]
    have hcs10 : 10 ≤ s * c := (div_le_iff₀ hc0).mp h10c
    nlinarith
  have hloss1_s2 : (2 * c * s + s / c + 1) * (s / c) ≤ (3 / c ^ 2 + 2) * s ^ 2 := by
    have h1 : (2 * c * s + s / c + 1) * (s / c) = 2 * s ^ 2 + s ^ 2 / c ^ 2 + s / c := by
      field_simp [hcne]
    have h3 : (3 / c ^ 2 + 2) * s ^ 2 = 2 * s ^ 2 + 3 * (s ^ 2 / c ^ 2) := by ring
    have hpos : 0 ≤ s ^ 2 / c ^ 2 := by positivity
    linarith
  have hmain : s ^ 3 / c - (1 / c ^ 2 + 2) * s ^ 2 ≤ s ^ 2 * A0 := by
    have h1 : s ^ 2 * (s / c - (1 / c ^ 2 + 2)) ≤ s ^ 2 * A0 :=
      mul_le_mul_of_nonneg_left hA0_lb (by positivity)
    have h2 : s ^ 2 * (s / c - (1 / c ^ 2 + 2)) = s ^ 3 / c - (1 / c ^ 2 + 2) * s ^ 2 := by ring
    linarith
  have hc2_le1 : c ^ 2 ≤ 1 := by nlinarith
  have h4_le : 4 ≤ 4 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 2)]; linarith
  have hγs : 10 / c ^ 2 ≤ (1 / c - c) * s := by
    have h1 : 10 ≤ s * (c ^ 2 * (1 / c - c)) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2 * (1 / c - c))).mp h10c2g
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)]
    linarith [show (1 / c - c) * s * c ^ 2 = s * (c ^ 2 * (1 / c - c)) by ring]
  have hgap : (4 / c ^ 2 + 4) * s ^ 2 < (1 / c - c) * s ^ 3 := by
    have h1 : 4 / c ^ 2 + 4 < 10 / c ^ 2 := by
      have hpos : 0 < 1 / c ^ 2 := by positivity
      have h4eq : 4 / c ^ 2 = 4 * (1 / c ^ 2) := by ring
      have h10eq : 10 / c ^ 2 = 10 * (1 / c ^ 2) := by ring
      linarith
    have h2 : (4 / c ^ 2 + 4) * s ^ 2 < (10 / c ^ 2) * s ^ 2 :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : (10 / c ^ 2) * s ^ 2 ≤ ((1 / c - c) * s) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hγs (by positivity)
    have h4 : ((1 / c - c) * s) * s ^ 2 = (1 / c - c) * s ^ 3 := by ring
    linarith
  have hexp : (s ^ 2 - 2 * Q0 + 1 - A0) * A0 = s ^ 2 * A0 - (2 * Q0 + A0 - 1) * A0 := by ring
  have htot : (3 / c ^ 2 + 2) * s ^ 2 + (1 / c ^ 2 + 2) * s ^ 2 = (4 / c ^ 2 + 4) * s ^ 2 := by ring
  have hγ_def : s ^ 3 / c - c * s ^ 3 = (1 / c - c) * s ^ 3 := by ring
  linarith

/-- **Theorem 5.7 (`ax:joint:main`), asymptotic uniform `(1 - η) p^{3/2}` threshold**:
For any fixed `0 < η < 1`, there exists `P0 : ℕ` such that for all `p ≥ P0` and all
`1 ≤ m` with `(m : ℝ) ≤ (1 - η) * p^(3/2)`, setting `q = ⌈m / p⌉` and `a = ⌈p / q⌉ - 2`,
we have `4 * q < p` and `m < jointLayerSum p q a`. -/
theorem theorem_joint_asymptotic {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ P0 : ℕ, ∀ p ≥ P0, ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ≤ (1 - η) * (p : ℝ) ^ ((3 : ℝ) / 2) →
      let q := ceilDiv m p
      let a := ceilDiv p q - 2
      4 * q < p ∧ m < jointLayerSum p q a := by
  set c : ℝ := 1 - η
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  -- Note 1/c - c > 0!
  set γ : ℝ := 1 / c - c
  have hγ : 0 < γ := by
    have h1 : c ^ 2 < 1 := by nlinarith
    have hγeq : γ = (1 - c ^ 2) / c := by
      have hcne : c ≠ 0 := ne_of_gt hc0
      change 1 / c - c = (1 - c ^ 2) / c
      field_simp [hcne]
    rw [hγeq]
    exact div_pos (by linarith) hc0
  -- Choose S : ℕ large enough that for all p ≥ S^2 (so s = √p ≥ S):
  -- (1) Q0 = ⌈c * s⌉ ≤ c * s + 1 < s (in fact 4 * Q0 < s^2 = p)
  -- (2) A0 = ⌈p / Q0⌉ - 2 satisfies m < (p - 2 * Q0 - A0) * A0 ≤ jointLayerSum p Q0 A0 ≤ jointLayerSum p q a!
  -- Specifically let c' = (1 + c) / 2 ∈ (c, 1), or just bound Q0 ≤ c * s + 1 directly:
  -- For s ≥ max (10 / c) (20 / (c * γ)) + 20:
  have hexS : ∃ S : ℕ, 20 ≤ S ∧ 10 / c ≤ (S : ℝ) ∧ 10 / (c ^ 2 * γ) ≤ (S : ℝ) := by
    refine ⟨max 20 (Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20), le_max_left _ _, ?_, ?_⟩
    · have h1 : Nat.ceil (10 / c) ≤ max 20 (Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20) := by
        have : Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20 ≤
            max 20 (Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20) := le_max_right _ _
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    · have h1 : Nat.ceil (10 / (c ^ 2 * γ)) ≤ max 20 (Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20) := by
        have : Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20 ≤
            max 20 (Nat.ceil (10 / (c ^ 2 * γ)) + Nat.ceil (10 / c) + 20) := le_max_right _ _
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  obtain ⟨S, hS20, hS10c, hS10c2g⟩ := hexS
  refine ⟨S ^ 2, ?_⟩
  intro p hp m hm1 hm q a
  have hp400 : 400 ≤ p := by
    have : 20 ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hS20 2
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
  have hs2 : s ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  have hp32 : (p : ℝ) ^ ((3 : ℝ) / 2) = s * (p : ℝ) := by
    have h1 : (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
    rw [h1, Real.rpow_add hp_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs_ge_S : (S : ℝ) ≤ s := by
    have hSp : (S : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp
    rw [← hs2] at hSp
    nlinarith
  have hs20 : 20 ≤ s := le_trans (by exact_mod_cast hS20) hs_ge_S
  have hQ0_ex : ∃ Q0 : ℕ, 1 ≤ Q0 ∧ c * s ≤ (Q0 : ℝ) ∧ (Q0 : ℝ) < c * s + 1 := by
    refine ⟨Nat.ceil (c * s), ?_, Nat.le_ceil _, Nat.ceil_lt_add_one (le_of_lt (mul_pos hc0 hs_pos))⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc0 hs_pos)).ne'
  obtain ⟨Q0, hQ0_pos, hQ0_ge_cs, hQ0_lt⟩ := hQ0_ex
  have hq_le_Q0 : q ≤ Q0 := by
    have hm_le : (m : ℝ) ≤ (Q0 : ℝ) * (p : ℝ) := by
      rw [hp32] at hm
      nlinarith
    have hm_nat : m ≤ Q0 * p := by exact_mod_cast hm_le
    have hlt : (m + p - 1) / p < Q0 + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      have : (Q0 + 1) * p = Q0 * p + p := by ring
      omega
    unfold q ceilDiv; omega
  have hq_pos : 1 ≤ q := by
    unfold q ceilDiv
    have : p ≤ m + p - 1 := by omega
    exact Nat.div_pos this (by omega)
  have h4Q0 : 4 * Q0 < p := by
    have h1 : (4 * Q0 : ℝ) < (p : ℝ) := by
      rw [← hs2]
      nlinarith
    exact_mod_cast h1
  have h4q : 4 * q < p := by omega
  set A0 : ℕ := ceilDiv p Q0 - 2
  have hA0_le_a : A0 ≤ a := by
    unfold A0 a ceilDiv
    have hdiv : (p + Q0 - 1) / Q0 ≤ (p + q - 1) / q := by
      set K := (p + q - 1) / q
      have hmul_le : p ≤ K * q := by
        have hrem := Nat.mod_lt (p + q - 1) (by omega : 0 < q)
        have hdm : K * q + (p + q - 1) % q = p + q - 1 := by
          have h := Nat.div_add_mod (p + q - 1) q; rw [mul_comm] at h; exact h
        omega
      have hK : p ≤ K * Q0 := le_trans hmul_le (Nat.mul_le_mul_left K hq_le_Q0)
      have hlt : (p + Q0 - 1) / Q0 < K + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < Q0)]
        have : (K + 1) * Q0 = K * Q0 + Q0 := by ring
        omega
      omega
    omega
  have hsum_mono : jointLayerSum p Q0 A0 ≤ jointLayerSum p q a := by
    unfold jointLayerSum
    calc
      ∑ i ∈ Finset.range (p - 2 * Q0 + 1), min (i + 1) A0
          ≤ ∑ i ∈ Finset.range (p - 2 * Q0 + 1), min (i + 1) a :=
        Finset.sum_le_sum (fun i _ => min_le_min_left (i + 1) hA0_le_a)
      _ ≤ ∑ i ∈ Finset.range (p - 2 * q + 1), min (i + 1) a := by
        apply Finset.sum_le_sum_of_subset
        exact Finset.range_mono (by omega)
  -- 3. Lower bound jointLayerSum p Q0 A0 ≥ (p - 2 * Q0 + 1 - A0) * A0
  have hA0_ge : (p : ℝ) / (Q0 : ℝ) - 2 ≤ (A0 : ℝ) := by
    have hceil : (p : ℝ) / (Q0 : ℝ) ≤ ((ceilDiv p Q0 : ℕ) : ℝ) := by
      have h1 : p ≤ ceilDiv p Q0 * Q0 := by
        unfold ceilDiv
        have hdm := Nat.div_add_mod (p + Q0 - 1) Q0
        rw [mul_comm] at hdm
        have hrem := Nat.mod_lt (p + Q0 - 1) (by omega : 0 < Q0)
        omega
      have h1R : (p : ℝ) ≤ (ceilDiv p Q0 : ℝ) * (Q0 : ℝ) := by exact_mod_cast h1
      exact (div_le_iff₀ (by exact_mod_cast (show 0 < Q0 by omega))).mpr h1R
    have hceil2 : 2 ≤ ceilDiv p Q0 := by
      unfold ceilDiv
      have : 2 * Q0 ≤ p + Q0 - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < Q0)).mpr this
    have hsub : (A0 : ℝ) = (ceilDiv p Q0 : ℝ) - 2 := by
      unfold A0
      rw [Nat.cast_sub hceil2]; norm_num
    linarith
  have hA0_le : (A0 : ℝ) ≤ (p : ℝ) / (Q0 : ℝ) := by
    have h1 : A0 ≤ p / Q0 := by
      have hle : p + Q0 - 1 ≤ p + Q0 := by omega
      have hdiv1 : (p + Q0 - 1) / Q0 ≤ (p + Q0) / Q0 := Nat.div_le_div_right hle
      have hdiv2 : (p + Q0) / Q0 = p / Q0 + 1 := Nat.add_div_right p (by omega : 0 < Q0)
      have hdiv3 : (p + Q0 - 1) / Q0 ≤ p / Q0 + 1 := hdiv2 ▸ hdiv1
      change (p + Q0 - 1) / Q0 - 2 ≤ p / Q0
      exact Nat.sub_le_of_le_add (le_trans hdiv3 (by omega))
    have h2 : (p / Q0 : ℕ) * Q0 ≤ p := Nat.div_mul_le_self p Q0
    have h2R : ((p / Q0 : ℕ) : ℝ) * (Q0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
    have h3 : ((p / Q0 : ℕ) : ℝ) ≤ (p : ℝ) / (Q0 : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast (show 0 < Q0 by omega))).mpr h2R
    exact le_trans (by exact_mod_cast h1) h3
  have h10c : 10 / c ≤ s := le_trans hS10c hs_ge_S
  have h10c2g : 10 / (c ^ 2 * γ) ≤ s := le_trans hS10c2g hs_ge_S
  have hcs10 : 10 ≤ c * s := by linarith [(div_le_iff₀ hc0).mp h10c]
  have hQ0_posR : (0 : ℝ) < (Q0 : ℝ) := by linarith
  -- Bound (p / Q0) ≤ s / c
  have hpQ0_le : (p : ℝ) / (Q0 : ℝ) ≤ s / c := by
    rw [div_le_div_iff₀ hQ0_posR hc0, ← hs2]
    nlinarith
  -- Bound (p / Q0) ≥ s / c - 1 / c^2 (Wait: p / (c s + 1) = s^2 / (c s + 1) ≥ s/c - 1/c^2!)
  have hpQ0_ge : s / c - 1 / c ^ 2 ≤ (p : ℝ) / (Q0 : ℝ) := by
    rw [le_div_iff₀ hQ0_posR, ← hs2]
    have h1 : (s / c - 1 / c ^ 2) * (c * s + 1) = s ^ 2 - 1 / c ^ 2 := by
      have hcne : c ≠ 0 := ne_of_gt hc0
      field_simp [hcne]; ring
    have h2 : 0 ≤ s / c - 1 / c ^ 2 := by
      have : 1 / c ^ 2 ≤ s / c := by
        rw [div_le_div_iff₀ (by positivity) hc0]
        nlinarith
      linarith
    have h3 : (s / c - 1 / c ^ 2) * (Q0 : ℝ) ≤ (s / c - 1 / c ^ 2) * (c * s + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hQ0_lt) h2
    have h4 : 0 < 1 / c ^ 2 := by positivity
    linarith
  have hA0_le_bound : A0 ≤ p - 2 * Q0 := by
    have hR : (A0 : ℝ) ≤ (p : ℝ) - 2 * (Q0 : ℝ) := by
      have h1 : (A0 : ℝ) ≤ s / c := le_trans hA0_le hpQ0_le
      have h2 : 2 * (Q0 : ℝ) < 2 * c * s + 2 := by linarith
      have h3 : s / c + 2 * c * s + 2 ≤ s ^ 2 := by
        -- s ≥ 10/c and s ≥ 20, so s/c ≤ s^2/10, 2cs ≤ 2s ≤ s^2/10, 2 ≤ s^2/10
        have hsc : s / c ≤ s ^ 2 / 10 := by
          rw [div_le_div_iff₀ hc0 (by norm_num : (0 : ℝ) < 10)]
          nlinarith
        nlinarith
      rw [← hs2]; linarith
    have hR2 : (A0 : ℝ) + 2 * (Q0 : ℝ) ≤ (p : ℝ) := by linarith
    have hN : A0 + 2 * Q0 ≤ p := by exact_mod_cast hR2
    omega
  -- Drop the first A0 terms of jointLayerSum p Q0 A0:
  have hsum_lb : (p - 2 * Q0 + 1 - A0) * A0 ≤ jointLayerSum p Q0 A0 := by
    unfold jointLayerSum
    have hsplit_r : p - 2 * Q0 + 1 = A0 + (p - 2 * Q0 + 1 - A0) := by omega
    conv_rhs => rw [hsplit_r, Finset.sum_range_add]
    have htail : (p - 2 * Q0 + 1 - A0) * A0 ≤
        ∑ k ∈ Finset.range (p - 2 * Q0 + 1 - A0), min (A0 + k + 1) A0 := by
      calc
        (p - 2 * Q0 + 1 - A0) * A0 = ∑ _k ∈ Finset.range (p - 2 * Q0 + 1 - A0), A0 := by simp
        _ ≤ ∑ k ∈ Finset.range (p - 2 * Q0 + 1 - A0), min (A0 + k + 1) A0 :=
          Finset.sum_le_sum (fun k _ => le_min (by omega) le_rfl)
    omega
  refine ⟨h4q, lt_of_lt_of_le ?_ (le_trans hsum_lb hsum_mono)⟩
  have hm_lt_prod : (m : ℝ) < (((p - 2 * Q0 + 1 - A0) * A0 : ℕ) : ℝ) := by
    have hcast : (((p - 2 * Q0 + 1 - A0) * A0 : ℕ) : ℝ) =
        ((p : ℝ) - 2 * (Q0 : ℝ) + 1 - (A0 : ℝ)) * (A0 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hcast, ← hs2]
    have hm_s3 : (m : ℝ) ≤ c * s ^ 3 := by
      have h1 : s * (p : ℝ) = s ^ 3 := by rw [← hs2]; ring
      rw [hp32, h1] at hm
      exact hm
    have hstrict := joint_asymptotic_real_ineq hc0 hc1 hs20 h10c h10c2g hQ0_lt
      (Nat.cast_nonneg A0) (by linarith) (le_trans hA0_le hpQ0_le)
    exact lt_of_le_of_lt hm_s3 hstrict
  exact Nat.cast_lt.mp hm_lt_prod

end CarlssonOddPrime
