-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import CarlssonOddPrime.UniformThresholds
public import CarlssonOddPrime.CyclicNorm
public import CarlssonOddPrime.ExteriorFreeness
public import CarlssonOddPrime.DigitShadow
public import CarlssonOddPrime.RadicalDepth
public import CarlssonOddPrime.FiltrationWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Paper Statement Interface

This module exports the 14 formalized theorems, propositions, corollaries, and
lemmas from Sections 4, 5, 7, and 10 in the namespace `CarlssonOddPrime.Paper`.
Each comment above a compared theorem names all hypotheses of its Lean statement.
-/

namespace CarlssonOddPrime.Paper

open TruncatedPolyModule FilteredGradedAlgebra CyclicComplex ExteriorGradedModule

/-- **Corollary 4.2** (Radical-depth dimension bound for truncated polynomial modules).
Hypotheses: `k` is a field, `h p a : ℕ` with `2 ≤ p`, `V` is a finite-dimensional
`k`-vector space, `M : TruncatedPolyModule k h p V` is a module over
`k[x_1, ..., x_h] / (x_1^p, ..., x_h^p)`, and `M.radPow (a * (p - 1)) ≠ ⊥`.
Conclusion: `p ^ a ≤ Module.finrank k V`. -/
theorem corollary_4_2_deep_module {k : Type*} [Field k] {h p a : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (hp : 2 ≤ p)
    (hne : M.radPow (a * (p - 1)) ≠ ⊥) :
    p ^ a ≤ Module.finrank k V :=
  CarlssonOddPrime.corollary_deep_module M hp hne

/-- **Theorem 4.3** (Penultimate-degree Loewy criteria).
Hypotheses: `k` is a field, `h p b s_d s_D : ℕ` with `2 ≤ p`, `Md` is a `k`-vector space,
`M_d : TruncatedPolyModule k h p Md`, `Bd : Submodule k Md`, `M_d.radPow s_d = ⊥`
(Loewy length bound at degree `d`), and `hdeficit`: under `b < 2 ^ h`, the radical-depth
deficit inclusion `2 ≤ h + 1 - Nat.log 2 b` and
`Bd ≤ M_d.radPow ((h + 1 - Nat.log 2 b) * (p - 1) - (s_D + p - 2))` holds
(supplied in the paper by Theorem 4.1 and companion Proposition 3.4).
Conclusion:
(1) if `Bd ≠ ⊥` and `s_d + s_D ≤ p`, then `2 ^ h ≤ b`;
(2) if `¬ (Bd ≤ M_d.radPow 1)` and `s_D < p`, then `2 ^ h ≤ b`. -/
theorem theorem_4_3_upper_penultimate {k : Type*} [Field k] {h p b s_d s_D : ℕ}
    {Md : Type*} [AddCommGroup Md] [Module k Md]
    (M_d : TruncatedPolyModule k h p Md) (Bd : Submodule k Md)
    (hp : 2 ≤ p)
    (hsd : M_d.radPow s_d = ⊥)
    (hdeficit : b < 2 ^ h →
      2 ≤ h + 1 - Nat.log 2 b ∧
        Bd ≤ M_d.radPow ((h + 1 - Nat.log 2 b) * (p - 1) - (s_D + p - 2))) :
    (Bd ≠ ⊥ → s_d + s_D ≤ p → 2 ^ h ≤ b) ∧
    (¬ (Bd ≤ M_d.radPow 1) → s_D < p → 2 ^ h ≤ b) :=
  CarlssonOddPrime.theorem_upper_main_penultimate M_d Bd hp hsd hdeficit

/-- **Theorem 4.4** (Augmentation-filtration weight bound and Betti bound).
Hypotheses: `k` is a field, `h p : ℕ` with `3 ≤ p`, `M` is a finite-dimensional
`k`-algebra equipped with `A : FilteredGradedAlgebra k h p M` satisfying
`A.EvenPowPStable` (stability of positive-degree even weight-1 classes under
`p`-th powers, established in Lemma 4.5 from Hatcher's reduced power identities).
Conclusion: for `Asub = A.genSubalgebra (A.oddWt (p - 1))`,
(1) `Asub.toSubmodule ≤ A.F ((p - 1) * Nat.log 2 (Module.finrank k Asub))`;
(2) if `¬ (Asub.toSubmodule ≤ A.F (h * (p - 1) - (p - 1)))`, then
`2 ^ h ≤ Module.finrank k Asub`. -/
theorem theorem_4_4_weight_bound {k : Type*} [Field k] {h p : ℕ} {M : Type*}
    [Ring M] [Algebra k M] [Module.Finite k M]
    (A : FilteredGradedAlgebra k h p M) (hp : 3 ≤ p) (hPow : A.EvenPowPStable) :
    (A.genSubalgebra (A.oddWt (p - 1))).toSubmodule ≤
      A.F ((p - 1) * Nat.log 2 (Module.finrank k (A.genSubalgebra (A.oddWt (p - 1))))) ∧
    (¬ ((A.genSubalgebra (A.oddWt (p - 1))).toSubmodule ≤ A.F (h * (p - 1) - (p - 1))) →
      2 ^ h ≤ Module.finrank k (A.genSubalgebra (A.oddWt (p - 1)))) :=
  CarlssonOddPrime.theorem_wt_main A hp hPow

/-- **Theorem 4.6** (Splitting strict Betti gap and rigidity below `3 · 2^(h - 1)`).
Hypotheses: `h p q b : ℕ` with `1 ≤ h` and `h ≤ q`, `a : Fin q → ℕ` with `∀ i, 1 ≤ a i`,
and `hdich`: the direct-summand dichotomy
`b = ∏ i, (a i + 1) ∨ (∏ i, (a i + 1) : ℝ) + p ^ (h / (p - 1)) ≤ b`
(supplied in the paper by the derived direct-summand splitting and the companion
lower bound on any nonzero complement).
Conclusion:
(1) `b = 2 ^ h ∨ (2 ^ h : ℝ) + min (2 ^ (h - 1) : ℝ) (p ^ (h / (p - 1))) ≤ b`;
(2) if `∏ i, (a i + 1) ≤ b` and `b < 3 * 2 ^ (h - 1)`, then `q = h` and `∀ i, a i = 1`. -/
theorem theorem_4_6_splitting_gap {h p q b : ℕ} (hh : 1 ≤ h) (hq : h ≤ q)
    (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hdich : b = (∏ i : Fin q, (a i + 1)) ∨
      ((∏ i : Fin q, (a i + 1) : ℕ) : ℝ) + (p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (b : ℝ)) :
    (b = 2 ^ h ∨
      ((2 ^ h : ℕ) : ℝ) + min ((2 ^ (h - 1) : ℕ) : ℝ) ((p : ℝ) ^ ((h : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤
        (b : ℝ)) ∧
    (∏ i : Fin q, (a i + 1) ≤ b → b < 3 * 2 ^ (h - 1) → q = h ∧ ∀ i : Fin q, a i = 1) :=
  ⟨CarlssonOddPrime.splitting_strict_gap hh hq a ha hdich,
   fun hmb hb => CarlssonOddPrime.splitting_rigidity_lt_three_halves hh hq a ha hmb hb⟩

/-- **Corollary 5.2** (Generation by a single odd degree of filtration weight `≤ p - 1`).
Hypotheses: `k` is a field, `h p n : ℕ` with `3 ≤ p` and `Odd n`, `M` is a
finite-dimensional `k`-algebra with `A : FilteredGradedAlgebra k h p M` satisfying
`A.EvenPowPStable`, `A.grade n ≤ A.F (p - 1)`, `Algebra.adjoin k (A.grade n : Set M) = ⊤`,
and `¬ ((⊤ : Submodule k M) ≤ A.F (h * (p - 1) - (p - 1)))`.
Conclusion: `2 ^ h ≤ Module.finrank k M`. -/
theorem corollary_5_2_module_one {k : Type*} [Field k] {h p n : ℕ} {M : Type*}
    [Ring M] [Algebra k M] [Module.Finite k M]
    (A : FilteredGradedAlgebra k h p M) (hp : 3 ≤ p) (hPow : A.EvenPowPStable)
    (hn : Odd n) (hMn_F : A.grade n ≤ A.F (p - 1))
    (hgen : Algebra.adjoin k (A.grade n : Set M) = ⊤)
    (htransfer : ¬ ((⊤ : Submodule k M) ≤ A.F (h * (p - 1) - (p - 1)))) :
    2 ^ h ≤ Module.finrank k M :=
  CarlssonOddPrime.corollary_module_one A hp hPow hn hMn_F hgen htransfer

/-- **Theorem 5.4** (Excess filtration weight bound and dual radical-layer criterion).
Hypotheses: `k` is a field, `h p : ℕ` with `3 ≤ p`, `M` is a finite-dimensional
`k`-algebra with `A : FilteredGradedAlgebra k h p M` satisfying `A.EvenPowPStable`,
`U : Submodule k M` is a graded-odd subspace (`A.IsGradedOdd U`), and for Part 3,
`n : ℕ` and `MV : TruncatedPolyModule k h p (A.grade n)` satisfy
`(MV.radAnn r).map (A.grade n).subtype ≤ A.F r` for `p - 1 ≤ r ≤ 2 * (p - 1)`
(supplied by Lemma 5.3 for the first positive odd degree).
Conclusion:
(1) `(A.genSubalgebra U).toSubmodule ≤ A.F ((p - 1) * Nat.log 2 (Module.finrank k (A.genSubalgebra U)) + A.excessWeight U)`;
(2) if `A.excessWeight U ≤ p - 2` and
`¬ ((A.genSubalgebra U).toSubmodule ≤ A.F (h * (p - 1) - (p - 1 - A.excessWeight U)))`,
then `2 ^ h ≤ Module.finrank k (A.genSubalgebra U)`;
(3) if `∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)), Module.finrank k (MV.dual.radPow r) ≤ p - 2`,
then `A.excessWeight (A.grade n) ≤ p - 2`. -/
theorem theorem_5_4_excess_weight {k : Type*} [Field k] {h p : ℕ} {M : Type*}
    [Ring M] [Algebra k M] [Module.Finite k M]
    (A : FilteredGradedAlgebra k h p M) (hp : 3 ≤ p) (hPow : A.EvenPowPStable)
    (U : Submodule k M) (hU : A.IsGradedOdd U) :
    ((A.genSubalgebra U).toSubmodule ≤
        A.F ((p - 1) * Nat.log 2 (Module.finrank k (A.genSubalgebra U)) + A.excessWeight U) ∧
      (A.excessWeight U ≤ p - 2 →
        ¬ ((A.genSubalgebra U).toSubmodule ≤ A.F (h * (p - 1) - (p - 1 - A.excessWeight U))) →
        2 ^ h ≤ Module.finrank k (A.genSubalgebra U))) ∧
    (∀ (n : ℕ) (MV : TruncatedPolyModule k h p (A.grade n)),
      (∀ r : ℕ, p - 1 ≤ r → r ≤ 2 * (p - 1) →
        (MV.radAnn r).map (A.grade n).subtype ≤ A.F r) →
      (∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)), Module.finrank k (MV.dual.radPow r) ≤ p - 2) →
      A.excessWeight (A.grade n) ≤ p - 2) :=
  ⟨CarlssonOddPrime.theorem_excess_main A hp hPow U hU,
   fun _ MV hprim hsum => CarlssonOddPrime.theorem_excess_dual_criterion A hp MV hprim hsum⟩

/-- **Lemma 5.5** (Base-`p` digit-sum upper bound on radical powers and sharpness witness).
Hypotheses: `k` is a field, `h p : ℕ` with `2 ≤ p`, `V` is a finite-dimensional
`k`-vector space, `M : TruncatedPolyModule k h p V`, and `hBD : BeelenDattaShadowHyp p`
is the cited Beelen--Datta shadow theorem for box down-sets.
Conclusion:
(1) for every `t : ℕ`,
`Module.finrank k (M.radPow t) ≤ ((Finset.range (Module.finrank k V)).filter (fun j => t ≤ digitSum p j)).card`;
(2) for every `m ≤ p ^ h`, there exists a box down-set `D ⊆ {0, ..., p - 1}^h` of
cardinality `m` attaining equality for every `t : ℕ`. -/
theorem lemma_5_5_digits_layers {k : Type*} [Field k] {h p : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (hp : 2 ≤ p)
    (hBD : BeelenDattaShadowHyp p) :
    (∀ t : ℕ, Module.finrank k (M.radPow t) ≤
      ((Finset.range (Module.finrank k V)).filter (fun j => t ≤ digitSum p j)).card) ∧
    (∀ m : ℕ, m ≤ p ^ h →
      ∃ D : Finset (Fin h → ℕ),
        IsBoxDownSet h p D ∧
        D.card = m ∧
        ∀ t : ℕ, (D.filter (fun α => t ≤ boxDeg h α)).card =
          ((Finset.range m).filter (fun j => t ≤ digitSum p j)).card) :=
  ⟨fun t => CarlssonOddPrime.lemma_digits_layers M hp hBD t,
   fun _ hm => CarlssonOddPrime.lemma_digits_layers_equality_witness hp hm⟩

/-- **Theorem 5.6** (Base-`p` digit-sum finite test, closed-form binomial formula, and `p^(4/3)` threshold).
Hypotheses: `k` is a field, `h p n : ℕ` with `3 ≤ p` and `Odd n`, `M` is a
finite-dimensional `k`-algebra with `A : FilteredGradedAlgebra k h p M` satisfying
`A.EvenPowPStable`, `MV : TruncatedPolyModule k h p (A.grade n)` satisfies
`(MV.radAnn r).map (A.grade n).subtype ≤ A.F r` for `p - 1 ≤ r ≤ 2 * (p - 1)`
(Lemma 5.3), and `hBD : BeelenDattaShadowHyp p` (Beelen--Datta shadow theorem).
Conclusion:
(1) if `digitExcessSum p (Module.finrank k (A.grade n)) ≤ p - 2` and
`¬ ((A.genSubalgebra (A.grade n)).toSubmodule ≤ A.F (h * (p - 1) - (p - 1 - A.excessWeight (A.grade n))))`,
then `2 ^ h ≤ Module.finrank k (A.genSubalgebra (A.grade n))`;
(2) for all `u < p` and `r < p`,
`digitExcessSum p (u * p + r) = Nat.choose (u + 2) 3 + Nat.choose (r + u + 2 - p) 2`;
(3) for every `0 < η < 6^(1/3)`, there exists `P0 : ℕ` such that for all `p' ≥ P0` and
`m ≤ (6^(1/3) - η) * p'^(4/3)`, `digitExcessSum p' m ≤ p' - 2`. -/
theorem theorem_5_6_digits_main {k : Type*} [Field k] {h p n : ℕ} {M : Type*}
    [Ring M] [Algebra k M] [Module.Finite k M]
    (A : FilteredGradedAlgebra k h p M) (hp : 3 ≤ p) (hPow : A.EvenPowPStable)
    (hn : Odd n) (MV : TruncatedPolyModule k h p (A.grade n))
    (hprim : ∀ r : ℕ, p - 1 ≤ r → r ≤ 2 * (p - 1) →
      (MV.radAnn r).map (A.grade n).subtype ≤ A.F r)
    (hBD : BeelenDattaShadowHyp p) :
    (digitExcessSum p (Module.finrank k (A.grade n)) ≤ p - 2 →
      ¬ ((A.genSubalgebra (A.grade n)).toSubmodule ≤
          A.F (h * (p - 1) - (p - 1 - A.excessWeight (A.grade n)))) →
      2 ^ h ≤ Module.finrank k (A.genSubalgebra (A.grade n))) ∧
    (∀ u r : ℕ, u < p → r < p →
      digitExcessSum p (u * p + r) =
        Nat.choose (u + 2) 3 + Nat.choose (r + u + 2 - p) 2) ∧
    (∀ η : ℝ, 0 < η → η < (6 : ℝ) ^ ((1 : ℝ) / 3) →
      ∃ P0 : ℕ, ∀ p' ≥ P0, ∀ m : ℕ,
        (m : ℝ) ≤ ((6 : ℝ) ^ ((1 : ℝ) / 3) - η) * (p' : ℝ) ^ ((4 : ℝ) / 3) →
        digitExcessSum p' m ≤ p' - 2) := by
  refine ⟨?_, fun u r hu hr => CarlssonOddPrime.digitExcessSum_eq_choose (by omega) hu hr,
    fun η hη0 hη1 => CarlssonOddPrime.theorem_digits_asymptotic hη0 hη1⟩
  intro hdig hnot_le
  have hsum_dual :
      ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)), Module.finrank k (MV.dual.radPow r) ≤ p - 2 := by
    have hdual_dim : Module.finrank k (Module.Dual k (A.grade n)) = Module.finrank k (A.grade n) :=
      Subspace.dual_finrank_eq
    have hstep1 :
        ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)), Module.finrank k (MV.dual.radPow r) ≤
        ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)),
          ((Finset.range (Module.finrank k (A.grade n))).filter (fun j => r ≤ digitSum p j)).card := by
      apply Finset.sum_le_sum
      intro r _
      have hL := CarlssonOddPrime.lemma_digits_layers MV.dual (by omega) hBD r
      rwa [hdual_dim] at hL
    have hstep2 :
        ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)),
          ((Finset.range (Module.finrank k (A.grade n))).filter (fun j => r ≤ digitSum p j)).card ≤
        digitExcessSum p (Module.finrank k (A.grade n)) := by
      unfold digitExcessSum
      calc
        ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)),
            ((Finset.range (Module.finrank k (A.grade n))).filter (fun j => r ≤ digitSum p j)).card
            = ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)),
                ∑ j ∈ Finset.range (Module.finrank k (A.grade n)),
                  if r ≤ digitSum p j then 1 else 0 := by
              apply Finset.sum_congr rfl; intro r _; simp [Finset.sum_boole]
        _ = ∑ j ∈ Finset.range (Module.finrank k (A.grade n)),
                ∑ r ∈ Finset.Ico (p - 1) (h * (p - 1)),
                  if r ≤ digitSum p j then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ j ∈ Finset.range (Module.finrank k (A.grade n)), (digitSum p j + 2 - p) := by
              apply Finset.sum_le_sum
              intro j _
              simp only [Finset.sum_boole, Nat.cast_id]
              have hsub :
                  (Finset.Ico (p - 1) (h * (p - 1))).filter (fun r => r ≤ digitSum p j) ⊆
                  Finset.Ico (p - 1) (digitSum p j + 1) := by
                intro r hr
                have h1 := Finset.mem_filter.mp hr
                exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp h1.1).1, by omega⟩
              calc
                ((Finset.Ico (p - 1) (h * (p - 1))).filter (fun r => r ≤ digitSum p j)).card
                    ≤ (Finset.Ico (p - 1) (digitSum p j + 1)).card := Finset.card_le_card hsub
                _ = digitSum p j + 1 - (p - 1) := Nat.card_Ico _ _
                _ ≤ digitSum p j + 2 - p := by omega
    exact le_trans (le_trans hstep1 hstep2) hdig
  have hex : A.excessWeight (A.grade n) ≤ p - 2 :=
    CarlssonOddPrime.theorem_excess_dual_criterion A hp MV hprim hsum_dual
  have hoddU : A.IsGradedOdd (A.grade n) := by
    unfold FilteredGradedAlgebra.IsGradedOdd
    apply le_antisymm
    · exact le_iSup_of_le n (le_iSup_of_le hn (le_inf le_rfl le_rfl))
    · exact iSup_le fun _ => iSup_le fun _ => inf_le_left
  exact (CarlssonOddPrime.theorem_excess_main A hp hPow (A.grade n) hoddU).2 hex hnot_le

/-- **Theorem 5.7** (Joint single-layer dimension criterion, radical killing, norm-weight
counting contradiction, and uniform `(1 - η) p^(3/2)` asymptotic threshold).
Hypotheses:
(1) `p q a m : ℕ`, `g : ℕ → ℕ` with `∑_{i ≤ p - 2q} g i ≤ m`, the Green hyperplane
restriction lower bound `∀ i ≤ p - 2q, min (i + 1) (g (p - 2q)) ≤ g i`, and
`m < jointLayerSum p q a`;
(2) `M : TruncatedPolyModule k h p V`, `H ≤ M.genSpan`, `t : ℕ`, and the two-step
radical killing hypothesis `subspacePow H (M.radPow t) 2 ≤ M.radPow (t + 3)`;
(3) `1 ≤ h`, `3 ≤ p`, `1 ≤ q`, `4 * q < p`, `d < ceilDiv p q - 2`, `s ≤ h - 1`,
`b : Fin s → ℕ` with `∀ i, b i ≤ p - 1 + q` and `h * (p - 1) ≤ ∑ i, b i`;
(4) `0 < η < 1`.
Conclusions:
(1) `g (p - 2 * q) < a`;
(2) `∀ r, subspacePow H (M.radPow t) (2 * r) ≤ M.radPow (t + 3 * r)`;
(3) letting `k0 = #{i | p ≤ b i}` and `e = (∑ i, b i) - h * (p - 1)`,
`e + (p - 1) ≤ k0 * q ∧ 0 < k0 ∧ ¬ (k0 * (p - 2 * q) ≤ d * (p - 1) + 2 * e)`;
(4) there exists `P0 : ℕ` such that for all `p' ≥ P0` and `1 ≤ m ≤ (1 - η) * p'^(3/2)`,
`4 * ceilDiv m p' < p'` and `m < jointLayerSum p' (ceilDiv m p') (ceilDiv p' (ceilDiv m p') - 2)`. -/
theorem theorem_5_7_joint_main :
    (∀ {p q a m : ℕ} (g : ℕ → ℕ),
      (∑ i ∈ Finset.range (p - 2 * q + 1), g i ≤ m) →
      (∀ i ≤ p - 2 * q, min (i + 1) (g (p - 2 * q)) ≤ g i) →
      m < jointLayerSum p q a →
      g (p - 2 * q) < a) ∧
    (∀ {k : Type*} [Field k] {h p : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
      (M : TruncatedPolyModule k h p V) (H : Submodule k (Module.End k V)),
      H ≤ M.genSpan →
      ∀ t : ℕ, TruncatedPolyModule.subspacePow H (M.radPow t) 2 ≤ M.radPow (t + 3) →
      ∀ r : ℕ, TruncatedPolyModule.subspacePow H (M.radPow t) (2 * r) ≤ M.radPow (t + 3 * r)) ∧
    (∀ {h p q d s : ℕ},
      1 ≤ h → 3 ≤ p → 1 ≤ q → 4 * q < p → d < ceilDiv p q - 2 → s ≤ h - 1 →
      ∀ b : Fin s → ℕ, (∀ i, b i ≤ p - 1 + q) → h * (p - 1) ≤ ∑ i : Fin s, b i →
      ((∑ i : Fin s, b i) - h * (p - 1) + (p - 1) ≤
          (Finset.univ.filter (fun i : Fin s => p ≤ b i)).card * q ∧
        0 < (Finset.univ.filter (fun i : Fin s => p ≤ b i)).card) ∧
      ¬ ((Finset.univ.filter (fun i : Fin s => p ≤ b i)).card * (p - 2 * q) ≤
          d * (p - 1) + 2 * ((∑ i : Fin s, b i) - h * (p - 1)))) ∧
    (∀ {η : ℝ}, 0 < η → η < 1 →
      ∃ P0 : ℕ, ∀ p' ≥ P0, ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) ≤ (1 - η) * (p' : ℝ) ^ ((3 : ℝ) / 2) →
        4 * ceilDiv m p' < p' ∧
          m < jointLayerSum p' (ceilDiv m p') (ceilDiv p' (ceilDiv m p') - 2)) :=
  ⟨fun g hsum hgreco hm => CarlssonOddPrime.theorem_joint_layer_dim_criterion g hsum hgreco hm,
   fun M H hH t hstep => CarlssonOddPrime.theorem_joint_radical_kill M H hH t hstep,
   fun hh hp hq1 h4q hd hs b hb hsum =>
     CarlssonOddPrime.theorem_joint_norm_counting hh hp hq1 h4q hd hs b hb hsum,
   fun hη0 hη1 => CarlssonOddPrime.theorem_joint_asymptotic hη0 hη1⟩

/-- **Theorem 7.1** (Exterior-algebra freeness from universal-degree or paired-degree exactness).
Hypotheses: `k` is an algebraically closed field, `n : ℤ`, `V` and `M` are `k`-vector
spaces with `Module.Finite k M`, `E : ExteriorGradedModule k n V M`, `b : Fin s → V` is
linearly independent, `B : ℤ → Submodule k (Module.Dual k V)` satisfies `hB_exact`:
whenever `φ ∈ B j` and `φ y ≠ 0`, `E.IsExactAt y j`, and `hcond`: either every occupied
degree `j` detects every nonzero `y ∈ span b`, or `Odd n`, `E.eulerChar = 0`, and every
even-odd pair `(d, e)` of occupied degrees jointly detects every nonzero `y ∈ span b`.
Conclusion: `E.IsFreeOverExterior b`. -/
theorem theorem_7_1_exterior_freeness {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℤ} {V M : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    {s : ℕ} (E : ExteriorGradedModule k n V M)
    (b : Fin s → V) (hlin : LinearIndependent k b)
    (B : ℤ → Submodule k (Module.Dual k V))
    (hB_exact : ∀ j : ℤ, ∀ y : V, (∃ φ ∈ B j, φ y ≠ 0) → E.IsExactAt y j)
    (hcond :
      (∀ j : ℤ, E.grade j ≠ ⊥ → ∀ y ∈ Submodule.span k (Set.range b), y ≠ 0 →
        ∃ φ ∈ B j, φ y ≠ 0) ∨
      (Odd n ∧ E.eulerChar = 0 ∧
        ∀ d e : ℤ, Even d → Odd e → E.grade d ≠ ⊥ → E.grade e ≠ ⊥ →
          ∀ y ∈ Submodule.span k (Set.range b), y ≠ 0 →
            ∃ φ ∈ B d ⊔ B e, φ y ≠ 0)) :
    E.IsFreeOverExterior b :=
  CarlssonOddPrime.theorem_split_main E b hlin B hB_exact hcond

/-- **Corollary 7.4** (Exactness at degrees where the cyclic norm operator `X^(p - 1)` vanishes).
Hypotheses: `k` is a field, `p : ℕ`, `n : ℤ`, `M` is a `k`-vector space,
`C : CyclicComplex k p n M`, `hd : NormHomotopyData C`, `j : ℤ`, and
`∀ v ∈ C.grade j, (C.X ^ (p - 1)) v = 0`.
Conclusion: `C.IsExactAt j`. -/
theorem corollary_7_4_shifted_degree {k : Type*} [Field k] {p : ℕ} {n : ℤ}
    {M : Type*} [AddCommGroup M] [Module k M]
    (C : CyclicComplex k p n M) (hd : NormHomotopyData C) {j : ℤ}
    (hXj : ∀ v ∈ C.grade j, (C.X ^ (p - 1)) v = 0) :
    C.IsExactAt j :=
  CarlssonOddPrime.exactAt_of_norm_vanishes C hd hXj

/-- **Proposition 7.5** (Cyclic norm homology bound, exactness equivalence, and short-block
contractibility).
Hypotheses: `k` is a field, `p : ℕ` with `2 ≤ p`, `n : ℤ` with `0 < n`, `M` is a
finite-dimensional `k`-vector space, `C : CyclicComplex k p n M`, and
`hd : NormHomotopyData C`.
Conclusion:
(1) for every `j : ℤ`, `C.homologyDim j ≤ p * C.normHomologyDim j`;
(2) `C.IsExact ↔ C.IsNormExact`;
(3) for every `1 ≤ a < p`, the length-`a` Jordan-block subquotient `blockNum a / blockDen a`
admits an explicit `k`-linear contracting homotopy `K`. -/
theorem proposition_7_5_cyclic_norm {k : Type*} [Field k] {p : ℕ} {n : ℤ}
    {M : Type*} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (C : CyclicComplex k p n M) (hd : NormHomotopyData C)
    (hp : 2 ≤ p) (hn : 0 < n) :
    (∀ j : ℤ, C.homologyDim j ≤ p * C.normHomologyDim j) ∧
    (C.IsExact ↔ C.IsNormExact) ∧
    (∀ a : ℕ, 1 ≤ a → a < p →
      ∃ K : Module.End k M,
        (∀ v ∈ C.blockNum a, K v ∈ C.blockNum a) ∧
        (∀ v ∈ C.blockDen a, K v ∈ C.blockDen a) ∧
        (∀ v ∈ C.blockNum a, (K * C.d + C.d * K) v - v ∈ C.blockDen a)) :=
  CarlssonOddPrime.prop_block_main C hd hp hn

/-- **Theorem 10.3** (Prime-independent quadratic comparison and global run vanishing).
Hypotheses:
(1) `b q t : ℕ` with `1 ≤ q ≤ b` and `t ≤ b`;
(2) `b r : ℕ`, `n : ℤ` with `0 < n`, `b_fn : ℤ → ℕ` supported in `supp : Finset ℤ`
with uniform bound `∀ d, b_fn d ≤ b`, local run-start bound
`∀ d, b_fn (d - n) = 0 → 0 < b_fn d → r ≤ b_fn d * b_fn (d + n) + quadBound (b_fn d) + (b_fn (d + n) + 1 - b_fn d)`,
and `b ^ 2 + quadBound b + 1 < r`.
Conclusions:
(1) `q * t + quadBound q + (t + 1 - q) ≤ b ^ 2 + quadBound b + 1`;
(2) `∀ d : ℤ, b_fn d = 0`. -/
theorem theorem_10_3_uniform_threshold :
    (∀ {b q t : ℕ}, 1 ≤ q → q ≤ b → t ≤ b →
      q * t + quadBound q + (t + 1 - q) ≤ b ^ 2 + quadBound b + 1) ∧
    (∀ {b r : ℕ} {n : ℤ} {b_fn : ℤ → ℕ} {supp : Finset ℤ},
      0 < n →
      (∀ d, d ∉ supp → b_fn d = 0) →
      (∀ d, b_fn d ≤ b) →
      (∀ d, b_fn (d - n) = 0 → 0 < b_fn d →
        r ≤ b_fn d * b_fn (d + n) + quadBound (b_fn d) + (b_fn (d + n) + 1 - b_fn d)) →
      b ^ 2 + quadBound b + 1 < r →
      ∀ d : ℤ, b_fn d = 0) :=
  ⟨fun hq1 hqb htb => CarlssonOddPrime.uniform_local_le_global hq1 hqb htb,
   fun hn hsupp hb hloc hr => CarlssonOddPrime.uniform_threshold_vanishing hn hsupp hb hloc hr⟩

/-- **Theorem 10.4** (Sharpened action-cost quadratic comparison and `b^2 + b + 1` run vanishing).
Hypotheses:
(1) `b q t j k0 : ℕ` with `1 ≤ q ≤ b`, `t ≤ b`, `j ≤ q`, `k0 ≤ q`;
(2) `b r : ℕ`, `n : ℤ` with `0 < n`, `b_fn : ℤ → ℕ` supported in `supp : Finset ℤ`
with uniform bound `∀ d, b_fn d ≤ b`, local action-cost run-start bound
`∀ d, b_fn (d - n) = 0 → 0 < b_fn d → ∃ j k0, j ≤ b_fn d ∧ k0 ≤ b_fn d ∧ r ≤ (b_fn d - j) * (b_fn (d + n) + j) + k0 + (b_fn (d + n) + 1 - b_fn d)`,
and `b ^ 2 + b + 1 < r`.
Conclusions:
(1) `(q - j) * (t + j) + k0 + (t + 1 - q) ≤ b ^ 2 + b + 1`;
(2) `∀ d : ℤ, b_fn d = 0`. -/
theorem theorem_10_4_cost_threshold :
    (∀ {b q t j k0 : ℕ}, 1 ≤ q → q ≤ b → t ≤ b → j ≤ q → k0 ≤ q →
      (q - j) * (t + j) + k0 + (t + 1 - q) ≤ b ^ 2 + b + 1) ∧
    (∀ {b r : ℕ} {n : ℤ} {b_fn : ℤ → ℕ} {supp : Finset ℤ},
      0 < n →
      (∀ d, d ∉ supp → b_fn d = 0) →
      (∀ d, b_fn d ≤ b) →
      (∀ d, b_fn (d - n) = 0 → 0 < b_fn d →
        ∃ j k0 : ℕ, j ≤ b_fn d ∧ k0 ≤ b_fn d ∧
          r ≤ (b_fn d - j) * (b_fn (d + n) + j) + k0 + (b_fn (d + n) + 1 - b_fn d)) →
      b ^ 2 + b + 1 < r →
      ∀ d : ℤ, b_fn d = 0) :=
  ⟨fun hq1 hqb htb hj hk0 => CarlssonOddPrime.cost_local_le_global hq1 hqb htb hj hk0,
   fun hn hsupp hb hloc hr => CarlssonOddPrime.cost_threshold_vanishing hn hsupp hb hloc hr⟩

end CarlssonOddPrime.Paper
