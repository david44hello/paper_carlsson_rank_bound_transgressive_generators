-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Splitting Gap and Prime-Independent Uniform Run Thresholds

This module proves the arithmetic and run-vanishing theorems of:
1. **Theorem 4.6 (`ax:split:main`)**: Given a direct summand product
   `m = ∏_{i=1}^q (a_i + 1)` with `q ≥ h` and `a_i ≥ 1`, and the dichotomy
   `b = m ∨ b ≥ m + p^{h/(p-1)}`, the strict gap
   `b = 2^h ∨ b ≥ 2^h + min(2^{h-1}, p^{h/(p-1)})` holds, and `b < 3 · 2^{h-1}`
   forces `q = h` and `a_i = 1` for every `i`.
2. **Theorem 10.3 (`aw:unif:main`)**: Prime-independent quadratic comparison
   `q t + B(q) + max(0, t - q + 1) ≤ b^2 + B(b) + 1` for `1 ≤ q ≤ b`, `0 ≤ t ≤ b`,
   and global run vanishing whenever `r > b^2 + B(b) + 1`.
3. **Theorem 10.4 (`aw:cost:main`)**: Sharpened action bound
   `(q - j)(t + j) + k_0 + max(0, t - q + 1) ≤ b^2 + b + 1` for `1 ≤ q ≤ b`,
   `0 ≤ t ≤ b`, `j ≤ q`, `k_0 ≤ q`, and global run vanishing whenever `r > b^2 + b + 1`.
-/

namespace CarlssonOddPrime

/-! ### Part 1: Theorem 4.6 (`ax:split:main`) — Splitting strict gap and rigidity -/

section SplittingGap

/-- If `q ≥ h` and `a_i ≥ 1` for all `i : Fin q`, then `2^h ≤ ∏ i, (a i + 1)`. -/
theorem two_pow_le_prod_succ {h q : ℕ} (hq : h ≤ q) (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i) :
    2 ^ h ≤ ∏ i : Fin q, (a i + 1) := by
  calc
    2 ^ h ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    _ = ∏ _i : Fin q, 2 := by simp
    _ ≤ ∏ i : Fin q, (a i + 1) :=
      Finset.prod_le_prod (fun i _ => by have := ha i; omega)

/-- If `h ≥ 1`, `q ≥ h`, `a_i ≥ 1`, and either `q > h` or some `a_i ≥ 2`,
then `3 * 2^(h - 1) ≤ ∏ i, (a i + 1)` (equivalently `2^h + 2^(h-1) ≤ ∏ i, (a i + 1)`). -/
theorem three_mul_two_pow_pred_le_prod_succ {h q : ℕ} (hh : 1 ≤ h) (hq : h ≤ q)
    (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hstrict : h < q ∨ ∃ i : Fin q, 2 ≤ a i) :
    3 * 2 ^ (h - 1) ≤ ∏ i : Fin q, (a i + 1) := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
    ring
  rcases hstrict with hqgt | ⟨i0, hi0⟩
  · have h1 : 2 ^ (h + 1) ≤ ∏ i : Fin q, (a i + 1) := two_pow_le_prod_succ (by omega) a ha
    have h2 : 2 ^ (h + 1) = 4 * 2 ^ (h - 1) := by
      rw [pow_succ, hpow]; ring
    omega
  · have hsplit : ∏ i : Fin q, (a i + 1) =
        (a i0 + 1) * ∏ i ∈ Finset.univ.erase i0, (a i + 1) :=
      (Finset.mul_prod_erase Finset.univ (fun i => a i + 1) (Finset.mem_univ i0)).symm
    have hrest : 2 ^ (q - 1) ≤ ∏ i ∈ Finset.univ.erase i0, (a i + 1) := by
      calc
        2 ^ (q - 1) = ∏ _i ∈ Finset.univ.erase i0, 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
        _ ≤ ∏ i ∈ Finset.univ.erase i0, (a i + 1) :=
          Finset.prod_le_prod (fun i _ => by have := ha i; omega)
    have hpow_le : 2 ^ (h - 1) ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hsplit]
    calc
      3 * 2 ^ (h - 1) ≤ (a i0 + 1) * 2 ^ (q - 1) := Nat.mul_le_mul (by omega) hpow_le
      _ ≤ (a i0 + 1) * ∏ i ∈ Finset.univ.erase i0, (a i + 1) :=
        Nat.mul_le_mul_left _ hrest

/-- **Theorem 4.6 (`ax:split:main`), strict Betti-number gap**:
Under the direct-summand dichotomy `b = m ∨ b ≥ m + p^{h/(p-1)}` with
`m = ∏_{i=1}^q (a_i + 1)`, `q ≥ h ≥ 1`, `a_i ≥ 1`, we have
`b = 2^h ∨ (b : ℝ) ≥ 2^h + min (2^{h-1}) (p^{h/(p-1)})`. -/
theorem splitting_strict_gap {h p q b : ℕ} (hh : 1 ≤ h) (hq : h ≤ q)
    (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hdich : b = (∏ i : Fin q, (a i + 1)) ∨
      ((∏ i : Fin q, (a i + 1) : ℕ) : ℝ) + (p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (b : ℝ)) :
    b = 2 ^ h ∨
      ((2 ^ h : ℕ) : ℝ) + min ((2 ^ (h - 1) : ℕ) : ℝ) ((p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤
        (b : ℝ) := by
  have hm_ge : 2 ^ h ≤ ∏ i : Fin q, (a i + 1) := two_pow_le_prod_succ hq a ha
  by_cases hstrict : h < q ∨ ∃ i : Fin q, 2 ≤ a i
  · right
    have hm3 : 3 * 2 ^ (h - 1) ≤ ∏ i : Fin q, (a i + 1) :=
      three_mul_two_pow_pred_le_prod_succ hh hq a ha hstrict
    have hm_split : 2 ^ h + 2 ^ (h - 1) ≤ ∏ i : Fin q, (a i + 1) := by
      have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
        ring
      omega
    have hm_le_b : ((∏ i : Fin q, (a i + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by
      rcases hdich with rfl | hge
      · exact le_rfl
      · have hpos : (0 : ℝ) ≤ (p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          Real.rpow_nonneg (Nat.cast_nonneg p) _
        linarith
    have hm_split_r : ((2 ^ h : ℕ) : ℝ) + ((2 ^ (h - 1) : ℕ) : ℝ) ≤
        ((∏ i : Fin q, (a i + 1) : ℕ) : ℝ) := by
      exact_mod_cast hm_split
    have hmin : min ((2 ^ (h - 1) : ℕ) : ℝ) ((p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤
        ((2 ^ (h - 1) : ℕ) : ℝ) := min_le_left _ _
    linarith
  · push Not at hstrict
    obtain ⟨hq_le, ha_le⟩ := hstrict
    have hq_eq : q = h := by omega
    have ha_eq : ∀ i : Fin q, a i = 1 := fun i => by have := ha i; have := ha_le i; omega
    have hm_eq : ∏ i : Fin q, (a i + 1) = 2 ^ h := by
      calc
        ∏ i : Fin q, (a i + 1) = ∏ _i : Fin q, 2 := Finset.prod_congr rfl (fun i _ => by rw [ha_eq i])
        _ = 2 ^ q := by simp
        _ = 2 ^ h := by rw [hq_eq]
    rcases hdich with rfl | hge
    · left; exact hm_eq
    · right
      rw [hm_eq] at hge
      have hmin : min ((2 ^ (h - 1) : ℕ) : ℝ) ((p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤
          (p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ)) := min_le_right _ _
      linarith

/-- **Theorem 4.6 (`ax:split:main`), rigidity below `3 · 2^{h-1}`**:
If `1 ≤ h ≤ q`, `a_i ≥ 1`, `∏ i, (a i + 1) ≤ b`, and `b < 3 * 2^(h - 1)`,
then `q = h` and `a i = 1` for every `i` (so the direct summand is the tensor
of `h` odd-letter two-cell objects). -/
theorem splitting_rigidity_lt_three_halves {h q b : ℕ} (hh : 1 ≤ h) (hq : h ≤ q)
    (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hmb : ∏ i : Fin q, (a i + 1) ≤ b) (hb : b < 3 * 2 ^ (h - 1)) :
    q = h ∧ ∀ i : Fin q, a i = 1 := by
  by_contra hnot
  have hstrict : h < q ∨ ∃ i : Fin q, 2 ≤ a i := by
    by_cases hqeq : q = h
    · right
      by_contra hall
      push Not at hall
      exact hnot ⟨hqeq, fun i => by have := ha i; have := hall i; omega⟩
    · left; omega
  have hge := three_mul_two_pow_pred_le_prod_succ hh hq a ha hstrict
  omega

end SplittingGap

/-! ### Part 2: Theorems 10.3 & 10.4 (`aw:unif:main`, `aw:cost:main`) — Prime-independent run bounds -/

section UniformRunBounds

/-- **Theorem 10.3 (`aw:unif:main`), local-to-global inequality**:
For `1 ≤ q ≤ b` and `0 ≤ t ≤ b`,
`q * t + B(q) + max(0, t - q + 1) ≤ b^2 + B(b) + 1`. -/
theorem uniform_local_le_global {b q t : ℕ} (hq1 : 1 ≤ q) (hqb : q ≤ b) (htb : t ≤ b) :
    q * t + quadBound q + (t + 1 - q) ≤ b ^ 2 + quadBound b + 1 := by
  have ht_step : q * t + (t + 1 - q) ≤ q * b + (b + 1 - q) := by
    have hmul : q * t ≤ q * b := Nat.mul_le_mul_left q htb
    have hsub : t + 1 - q ≤ b + 1 - q := Nat.sub_le_sub_right (by omega) q
    omega
  have hqb_step : q * b + (b + 1 - q) ≤ b ^ 2 + 1 := by
    have h1 : q * b + (b + 1 - q) = q * b + b + 1 - q := by omega
    rw [h1]
    have h2 : q * b + b ≤ b ^ 2 + q := by
      have hdiff : (b - q) * (b - 1) ≥ 0 := Nat.zero_le _
      have hb1 : 1 ≤ b := by omega
      zify [hqb, hb1] at hdiff ⊢
      nlinarith
    omega
  have hB_mono : quadBound q ≤ quadBound b := by
    unfold quadBound
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  omega

/-- **Theorem 10.4 (`aw:cost:main`), sharpened local-to-global inequality**:
For `1 ≤ q ≤ b`, `0 ≤ t ≤ b`, `j ≤ q`, `k0 ≤ q`,
`(q - j) * (t + j) + k0 + max(0, t - q + 1) ≤ b^2 + b + 1`. -/
theorem cost_local_le_global {b q t j k0 : ℕ} (_hq1 : 1 ≤ q) (hqb : q ≤ b) (htb : t ≤ b)
    (hj : j ≤ q) (hk0 : k0 ≤ q) :
    (q - j) * (t + j) + k0 + (t + 1 - q) ≤ b ^ 2 + b + 1 := by
  have hprod : (q - j) * (t + j) ≤ b ^ 2 := by
    have h1 : (q - j) * (t + j) ≤ (b - j) * (b + j) :=
      Nat.mul_le_mul (Nat.sub_le_sub_right hqb j) (Nat.add_le_add_right htb j)
    have h2 : (b - j) * (b + j) ≤ b ^ 2 := by
      have hjb : j ≤ b := le_trans hj hqb
      zify [hjb]
      nlinarith
    exact le_trans h1 h2
  have hlin : k0 + (t + 1 - q) ≤ b + 1 := by omega
  omega

/-- Helper: any finitely supported function `f : ℤ → ℕ` that is not identically zero
has a start of a positive run in step `n > 0` (some `d` with `f (d - n) = 0` and `f d > 0`). -/
theorem exists_run_start_of_ne_zero {f : ℤ → ℕ} {supp : Finset ℤ}
    (hsupp : ∀ d, d ∉ supp → f d = 0) {n : ℤ} (hn : 0 < n)
    (hne : ∃ d : ℤ, 0 < f d) :
    ∃ d : ℤ, f (d - n) = 0 ∧ 0 < f d := by
  classical
  let posSet : Finset ℤ := supp.filter (fun d => 0 < f d)
  have hne_pos : posSet.Nonempty := by
    obtain ⟨d0, hd0⟩ := hne
    have hmem : d0 ∈ supp := by
      by_contra hnot
      have := hsupp d0 hnot
      omega
    exact ⟨d0, Finset.mem_filter.mpr ⟨hmem, hd0⟩⟩
  let dmin : ℤ := posSet.min' hne_pos
  have hdmin_mem : dmin ∈ posSet := Finset.min'_mem posSet hne_pos
  have hdmin_pos : 0 < f dmin := (Finset.mem_filter.mp hdmin_mem).2
  refine ⟨dmin, ?_, hdmin_pos⟩
  by_contra hprev
  have hprev_pos : 0 < f (dmin - n) := Nat.pos_of_ne_zero hprev
  have hprev_supp : dmin - n ∈ supp := by
    by_contra hnot
    have := hsupp (dmin - n) hnot
    omega
  have hprev_mem : dmin - n ∈ posSet := Finset.mem_filter.mpr ⟨hprev_supp, hprev_pos⟩
  have hle : dmin ≤ dmin - n := Finset.min'_le posSet (dmin - n) hprev_mem
  linarith

/-- **Theorem 10.3 (`aw:unif:main`), global vanishing of full-block counts**:
If `b_fn : ℤ → ℕ` has finite support, is uniformly bounded by `b ≥ 1`, satisfies the
local run-start bound `r ≤ q t + B(q) + max(0, t - q + 1)` at every run start `d`,
and `r > b^2 + B(b) + 1`, then `b_fn d = 0` for all `d : ℤ`. -/
theorem uniform_threshold_vanishing {b r : ℕ} {n : ℤ} {b_fn : ℤ → ℕ} {supp : Finset ℤ}
    (hn : 0 < n)
    (hsupp : ∀ d, d ∉ supp → b_fn d = 0)
    (hb_bound : ∀ d, b_fn d ≤ b)
    (hlocal : ∀ d, b_fn (d - n) = 0 → 0 < b_fn d →
      r ≤ b_fn d * b_fn (d + n) + quadBound (b_fn d) + (b_fn (d + n) + 1 - b_fn d))
    (hr : b ^ 2 + quadBound b + 1 < r) :
    ∀ d : ℤ, b_fn d = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨d0, hd0⟩ := hnot
  obtain ⟨d, hd_prev, hd_pos⟩ := exists_run_start_of_ne_zero hsupp hn ⟨d0, Nat.pos_of_ne_zero hd0⟩
  have hloc := hlocal d hd_prev hd_pos
  have hglob := uniform_local_le_global (by omega) (hb_bound d) (hb_bound (d + n))
  omega

/-- **Theorem 10.4 (`aw:cost:main`), sharpened global vanishing of full-block counts**:
If `b_fn : ℤ → ℕ` has finite support, is uniformly bounded by `b ≥ 1`, satisfies the
action-cost local run-start bound `r ≤ (q - j)(t + j) + k_0 + max(0, t - q + 1)`
with `j ≤ q` and `k_0 ≤ q` at every run start `d`, and `r > b^2 + b + 1`,
then `b_fn d = 0` for all `d : ℤ`. -/
theorem cost_threshold_vanishing {b r : ℕ} {n : ℤ} {b_fn : ℤ → ℕ} {supp : Finset ℤ}
    (hn : 0 < n)
    (hsupp : ∀ d, d ∉ supp → b_fn d = 0)
    (hb_bound : ∀ d, b_fn d ≤ b)
    (hlocal : ∀ d, b_fn (d - n) = 0 → 0 < b_fn d →
      ∃ j k0 : ℕ, j ≤ b_fn d ∧ k0 ≤ b_fn d ∧
        r ≤ (b_fn d - j) * (b_fn (d + n) + j) + k0 + (b_fn (d + n) + 1 - b_fn d))
    (hr : b ^ 2 + b + 1 < r) :
    ∀ d : ℤ, b_fn d = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨d0, hd0⟩ := hnot
  obtain ⟨d, hd_prev, hd_pos⟩ := exists_run_start_of_ne_zero hsupp hn ⟨d0, Nat.pos_of_ne_zero hd0⟩
  obtain ⟨j, k0, hj, hk0, hloc⟩ := hlocal d hd_prev hd_pos
  have hglob := cost_local_le_global (by omega) (hb_bound d) (hb_bound (d + n)) hj hk0
  omega

end UniformRunBounds

end CarlssonOddPrime
