-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Compiled Non-Vacuous Witnesses for All Core Structures

This module constructs concrete, compiled non-vacuous instances of every
mathematical structure introduced in `CarlssonOddPrime.Defs`, demonstrating that
all hypotheses in our formal theorems are simultaneously satisfiable on nontrivial
finite-dimensional objects over `ZMod 3`:
1. `truncatedPolyWitness`: a 5-dimensional module over `𝔽_3[x]/(x^3)` with
   `J^2 V ≠ 0` and `J^3 V = 0`.
2. `cyclicComplexWitness` and `normHomotopyWitness`: a 5-dimensional `ℤ`-graded
   complex over `𝔽_3[t]/(t^3)` combining a full length-3 Jordan block (nonzero
   norm homology) with a paired length-2 acyclic summand, satisfying the exact
   cyclic norm homotopy identity `B d + d B = 1 + N_X(H)`.
3. `filteredGradedAlgebraWitness`: a 2-dimensional graded-commutative filtered
   algebra `𝔽_3[e]/(e^2)` (`deg e = 1`) with `F_0 = 𝔽_3`, `F_1 = F_2 = M`,
   satisfying `EvenPowPStable`.
4. `exteriorGradedModuleWitness`: a 2-dimensional `ℤ`-graded free exterior module
   over `Λ(𝔽_3)` (`n = 1`), with `IsAcyclic` on every nonzero vector.
-/

namespace CarlssonOddPrime

instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Non-vacuous `TruncatedPolyModule` witness over `ZMod 3` -/

section TruncatedPolyWitness

/-- Shift endomorphism on `(Fin 5 → ZMod 3)` consisting of a length-3 Jordan block
on coordinates `(0, 1, 2)` and a length-2 Jordan block on coordinates `(3, 4)`. -/
def witnessShift : Module.End (ZMod 3) (Fin 5 → ZMod 3) where
  toFun v i :=
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => v 0
    | ⟨2, _⟩ => v 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => v 3
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem witnessShift_pow_three : witnessShift ^ 3 = 0 := by
  ext v i
  fin_cases i <;> simp [pow_succ, witnessShift]

/-- Non-vacuous `TruncatedPolyModule (ZMod 3) 1 3 (Fin 5 → ZMod 3)`. -/
def truncatedPolyWitness : TruncatedPolyModule (ZMod 3) 1 3 (Fin 5 → ZMod 3) where
  act _ := witnessShift
  comm _ _ := rfl
  nilp _ := witnessShift_pow_three

theorem truncatedPolyWitness_radPow_two_ne_bot :
    truncatedPolyWitness.radPow 2 ≠ ⊥ := by
  intro hbot
  let e0 : Fin 5 → ZMod 3 := fun i => if i = 0 then 1 else 0
  have h1 : witnessShift e0 ∈ truncatedPolyWitness.radPow 1 :=
    Submodule.mem_iSup_of_mem 0 ⟨e0, trivial, rfl⟩
  have h2 : witnessShift (witnessShift e0) ∈ truncatedPolyWitness.radPow 2 :=
    Submodule.mem_iSup_of_mem 0 ⟨witnessShift e0, h1, rfl⟩
  rw [hbot] at h2
  have hzero : witnessShift (witnessShift e0) = 0 := h2
  have h2val := congrFun hzero 2
  simp [witnessShift, e0] at h2val

end TruncatedPolyWitness

/-! ### 2. Non-vacuous `CyclicComplex` and `NormHomotopyData` witness over `ZMod 3` -/

section CyclicComplexWitness

/-- Degree `0` subspace: coordinates `0, 1, 2, 3`. Degree `1` subspace: coordinate `4`. -/
def witnessGrade (j : ℤ) : Submodule (ZMod 3) (Fin 5 → ZMod 3) :=
  if j = 0 then
    { carrier := {v | v 4 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
  else if j = 1 then
    { carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0}
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        exact ⟨by rw [ha.1, hb.1, add_zero], by rw [ha.2.1, hb.2.1, add_zero],
               by rw [ha.2.2.1, hb.2.2.1, add_zero], by rw [ha.2.2.2, hb.2.2.2, add_zero]⟩
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
        exact ⟨by rw [ha.1, mul_zero], by rw [ha.2.1, mul_zero],
               by rw [ha.2.2.1, mul_zero], by rw [ha.2.2.2, mul_zero]⟩ }
  else ⊥

/-- Cyclic operator `X`: length-3 Jordan shift on `(0, 1, 2)`, zero on `(3, 4)`. -/
def witnessX : Module.End (ZMod 3) (Fin 5 → ZMod 3) where
  toFun v i :=
    if i = 1 then v 0 else if i = 2 then v 1 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Degree `+1` differential `d`: maps `e_3 ↦ e_4`, zero elsewhere. -/
def witnessD : Module.End (ZMod 3) (Fin 5 → ZMod 3) where
  toFun v i := if i = 4 then v 3 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Degree `-1` homotopy `B`: maps `e_4 ↦ e_3`, zero elsewhere. -/
def witnessB : Module.End (ZMod 3) (Fin 5 → ZMod 3) where
  toFun v i := if i = 3 then v 4 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Degree `0` norm input `H`: maps `e_2 ↦ -e_0`, zero elsewhere, so
`N_X(H) = -1` on `(0, 1, 2)` and `0` on `(3, 4)`. -/
def witnessH : Module.End (ZMod 3) (Fin 5 → ZMod 3) where
  toFun v i := if i = 0 then -v 2 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem witnessGrade_internal : DirectSum.IsInternal witnessGrade := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro j
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    by_cases hj0 : j = 0
    · subst hj0
      have hv4 : v 4 = 0 := hv1
      have hsup : (⨆ (k : ℤ) (_ : k ≠ 0), witnessGrade k) ≤ witnessGrade 1 := by
        refine iSup₂_le fun k hk => ?_
        by_cases hk1 : k = 1
        · subst hk1; exact le_rfl
        · simp [witnessGrade, hk, hk1]
      have hv_in1 := hsup hv2
      simp only [witnessGrade, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hv_in1
      ext i; fin_cases i
      · exact hv_in1.1
      · exact hv_in1.2.1
      · exact hv_in1.2.2.1
      · exact hv_in1.2.2.2
      · exact hv4
    · by_cases hj1 : j = 1
      · subst hj1
        have hv_in1 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
          simpa [witnessGrade] using hv1
        have hsup : (⨆ (k : ℤ) (_ : k ≠ 1), witnessGrade k) ≤ witnessGrade 0 := by
          refine iSup₂_le fun k hk => ?_
          by_cases hk0 : k = 0
          · subst hk0; exact le_rfl
          · simp [witnessGrade, hk0, hk]
        have hv4 : v 4 = 0 := hsup hv2
        ext i; fin_cases i
        · exact hv_in1.1
        · exact hv_in1.2.1
        · exact hv_in1.2.2.1
        · exact hv_in1.2.2.2
        · exact hv4
      · simp [witnessGrade, hj0, hj1] at hv1
        exact hv1
  · rw [eq_top_iff]
    intro v _
    let v0 : Fin 5 → ZMod 3 := fun i => if i = 4 then 0 else v i
    let v1 : Fin 5 → ZMod 3 := fun i => if i = 4 then v 4 else 0
    have hv0 : v0 ∈ witnessGrade 0 := by simp [witnessGrade, v0]
    have hv1 : v1 ∈ witnessGrade 1 := by simp [witnessGrade, v1]
    have hsum : v = v0 + v1 := by ext i; fin_cases i <;> simp [v0, v1]
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hv0) (Submodule.mem_iSup_of_mem 1 hv1)

/-- Non-vacuous `CyclicComplex (ZMod 3) 3 1 (Fin 5 → ZMod 3)`. -/
def cyclicComplexWitness : CyclicComplex (ZMod 3) 3 1 (Fin 5 → ZMod 3) where
  grade := witnessGrade
  grade_internal := witnessGrade_internal
  supp := {0, 1}
  grade_eq_bot := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [witnessGrade, hj.1, hj.2]
  X := witnessX
  X_grade := by
    intro j v hv
    by_cases hj0 : j = 0
    · subst hj0; simp [witnessGrade, witnessX]
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [witnessGrade, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hv ⊢
        simp [witnessX, hv.1, hv.2.1]
      · simp [witnessGrade, hj0, hj1] at hv; subst hv; simp
  X_nilp := by
    ext v i; fin_cases i <;> simp [pow_succ, witnessX]
  d := witnessD
  d_grade := by
    intro j v hv
    by_cases hj0 : j = 0
    · subst hj0; simp [witnessGrade, witnessD]
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [witnessGrade, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hv
        have hd0 : witnessD v = 0 := by ext i; fin_cases i <;> simp [witnessD, hv.2.2.2]
        rw [hd0]; exact Submodule.zero_mem _
      · simp [witnessGrade, hj0, hj1] at hv; subst hv; simp
  d_sq := by
    ext v i; fin_cases i <;> simp [witnessD]
  X_comm_d := by
    ext v i; fin_cases i <;> simp [witnessX, witnessD]

/-- Non-vacuous `NormHomotopyData` on `cyclicComplexWitness`. -/
def normHomotopyWitness : CyclicComplex.NormHomotopyData cyclicComplexWitness where
  B := witnessB
  B_grade := by
    intro j v hv
    by_cases hj0 : j = 0
    · subst hj0
      have hv4 : v 4 = 0 := hv
      have hb0 : witnessB v = 0 := by ext i; fin_cases i <;> simp [witnessB, hv4]
      rw [hb0]; exact Submodule.zero_mem _
    · by_cases hj1 : j = 1
      · subst hj1; change witnessB v ∈ witnessGrade (1 - 1); simp [witnessGrade, witnessB]
      · simp [cyclicComplexWitness, witnessGrade, hj0, hj1] at hv; subst hv; simp
  X_comm_B := by
    ext v i; fin_cases i <;> simp [cyclicComplexWitness, witnessX, witnessB]
  H := witnessH
  H_grade := by
    intro j v hv
    by_cases hj0 : j = 0
    · subst hj0; change witnessH v ∈ witnessGrade 0; simp [witnessGrade, witnessH]
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [cyclicComplexWitness, witnessGrade, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hv
        have hh0 : witnessH v = 0 := by ext i; fin_cases i <;> simp [witnessH, hv.2.2.1]
        rw [hh0]; exact Submodule.zero_mem _
      · simp [cyclicComplexWitness, witnessGrade, hj0, hj1] at hv; subst hv; simp
  c := 1
  hc := one_ne_zero
  homotopy_eq := by
    ext v i
    simp only [CyclicComplex.cyclicNormOp, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, one_smul, pow_zero, pow_succ]
    fin_cases i <;> simp [cyclicComplexWitness, witnessX, witnessD, witnessB, witnessH]

end CyclicComplexWitness

/-! ### 3. Non-vacuous `FilteredGradedAlgebra` witness over `ZMod 3` -/

section FilteredGradedAlgebraWitness

/-- The dual-numbers exterior algebra `𝔽_3[e]/(e^2)` with `deg e = 1`. -/
@[ext]
structure DualNum3 where
  re : ZMod 3
  im : ZMod 3
deriving DecidableEq

namespace DualNum3

instance : Zero DualNum3 := ⟨⟨0, 0⟩⟩
instance : One DualNum3 := ⟨⟨1, 0⟩⟩
instance : Add DualNum3 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg DualNum3 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub DualNum3 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul DualNum3 := ⟨fun x y => ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩
instance : SMul (ZMod 3) DualNum3 := ⟨fun c x => ⟨c * x.re, c * x.im⟩⟩

@[simp] theorem zero_re : (0 : DualNum3).re = 0 := rfl
@[simp] theorem zero_im : (0 : DualNum3).im = 0 := rfl
@[simp] theorem one_re : (1 : DualNum3).re = 1 := rfl
@[simp] theorem one_im : (1 : DualNum3).im = 0 := rfl
@[simp] theorem add_re (x y : DualNum3) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : DualNum3) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : DualNum3) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : DualNum3) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : DualNum3) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : DualNum3) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : DualNum3) : (x * y).re = x.re * y.re := rfl
@[simp] theorem mul_im (x y : DualNum3) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem smul_re (c : ZMod 3) (x : DualNum3) : (c • x).re = c * x.re := rfl
@[simp] theorem smul_im (c : ZMod 3) (x : DualNum3) : (c • x).im = c * x.im := rfl

instance : CommRing DualNum3 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm, add_comm]

instance : Algebra (ZMod 3) DualNum3 where
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by ext <;> simp
      map_zero' := rfl
      map_add' := fun a b => by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by ext <;> simp

def gradeDual (d : ℕ) : Submodule (ZMod 3) DualNum3 :=
  match d with
  | 0 =>
    { carrier := {x | x.im = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, add_im] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, smul_im] at ha ⊢; rw [ha, mul_zero] }
  | 1 =>
    { carrier := {x | x.re = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, add_re] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, smul_re] at ha ⊢; rw [ha, mul_zero] }
  | _ + 2 => ⊥

theorem gradeDual_internal : DirectSum.IsInternal gradeDual := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    cases d with
    | zero =>
      have hsup : (⨆ (k : ℕ) (_ : k ≠ 0), gradeDual k) ≤ gradeDual 1 := by
        refine iSup₂_le fun k hk => ?_
        cases k with
        | zero => exact (hk rfl).elim
        | succ k' =>
          cases k' with
          | zero => exact le_rfl
          | succ _ => exact bot_le
      exact DualNum3.ext (hsup hx2) hx1
    | succ d' =>
      cases d' with
      | zero =>
        have hsup : (⨆ (k : ℕ) (_ : k ≠ 1), gradeDual k) ≤ gradeDual 0 := by
          refine iSup₂_le fun k hk => ?_
          cases k with
          | zero => exact le_rfl
          | succ k' =>
            cases k' with
            | zero => exact (hk rfl).elim
            | succ _ => exact bot_le
        exact DualNum3.ext hx1 (hsup hx2)
      | succ _ => exact hx1
  · rw [eq_top_iff]
    intro x _
    have hsum : x = ⟨x.re, 0⟩ + ⟨0, x.im⟩ := by ext <;> simp
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 rfl)
      (Submodule.mem_iSup_of_mem 1 rfl)

/-- Non-vacuous `FilteredGradedAlgebra (ZMod 3) 1 3 DualNum3`. -/
def filteredGradedAlgebraWitness : FilteredGradedAlgebra (ZMod 3) 1 3 DualNum3 where
  grade := gradeDual
  grade_internal := gradeDual_internal
  one_mem_grade := rfl
  grade_mul := by
    intro i j a b ha hb
    match i, j with
    | 0, 0 =>
      show (a * b).im = 0
      simp only [mul_im]
      rw [show a.im = 0 from ha, show b.im = 0 from hb]; ring
    | 0, 1 =>
      show (a * b).re = 0
      simp only [mul_re]
      rw [show b.re = 0 from hb, mul_zero]
    | 1, 0 =>
      show (a * b).re = 0
      simp only [mul_re]
      rw [show a.re = 0 from ha, zero_mul]
    | 1, 1 =>
      show a * b = 0
      ext
      · simp only [mul_re, zero_re]; rw [show a.re = 0 from ha, zero_mul]
      · simp only [mul_im, zero_im]; rw [show a.re = 0 from ha, show b.re = 0 from hb]; ring
    | _ + 2, _ =>
      have : a = 0 := ha
      subst this; simp
    | _, _ + 2 =>
      have : b = 0 := hb
      subst this; simp
  even_comm := fun _ _ a b _ _ _ => mul_comm a b
  odd_anticomm := by
    intro i j a b hi hj ha hb
    match i, j with
    | 1, 1 =>
      ext
      · simp only [mul_re, neg_re]; rw [show a.re = 0 from ha, show b.re = 0 from hb]; ring
      · simp only [mul_im, neg_im]; rw [show a.re = 0 from ha, show b.re = 0 from hb]; ring
    | 0, _ => exact (Nat.not_odd_zero hi).elim
    | _, 0 => exact (Nat.not_odd_zero hj).elim
    | _ + 2, _ => have : a = 0 := ha; subst this; simp
    | _, _ + 2 => have : b = 0 := hb; subst this; simp
  odd_sq_zero := by
    intro i a hi ha
    match i with
    | 0 => exact (Nat.not_odd_zero hi).elim
    | 1 =>
      ext
      · simp only [mul_re, zero_re]; rw [show a.re = 0 from ha, zero_mul]
      · simp only [mul_im, zero_im]; rw [show a.re = 0 from ha]; ring
    | _ + 2 => have : a = 0 := ha; subst this; simp
  F := fun i => if i = 0 then gradeDual 0 else ⊤
  F_mono := by
    intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0 <;> simp [hi, hj]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  one_mem_F := rfl
  F_mul := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj
        show (a * b).im = 0
        simp only [mul_im]
        rw [show a.im = 0 from ha, show b.im = 0 from hb]; ring
      · simp [hi, hj]
    · simp [hi]
  F_top := by simp
  F_graded := by
    intro i
    by_cases hi : i = 0
    · subst hi
      apply le_antisymm
      · exact le_iSup_of_le 0 (le_inf le_rfl le_rfl)
      · exact iSup_le fun _ => inf_le_left
    · simp only [hi, ↓reduceIte, top_inf_eq]
      exact ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp gradeDual_internal).2.symm

theorem filteredGradedAlgebraWitness_evenPowPStable :
    filteredGradedAlgebraWitness.EvenPowPStable := by
  intro d hd hdpos z hz
  have hbot : gradeDual d = ⊥ := by
    match d with
    | 0 => omega
    | 1 => exact (Nat.not_even_one hd).elim
    | _ + 2 => rfl
  have hz0 : z = 0 := by
    have := hz.2
    change z ∈ gradeDual d at this
    rwa [hbot] at this
  subst hz0
  exact Submodule.zero_mem _

end DualNum3

end FilteredGradedAlgebraWitness

/-! ### 4. Non-vacuous `ExteriorGradedModule` witness over `ZMod 3` -/

section ExteriorGradedModuleWitness

/-- Grade `0` is `{(a, 0)}`, grade `1` is `{(0, b)}` inside `ZMod 3 × ZMod 3`. -/
def extGrade (j : ℤ) : Submodule (ZMod 3) (ZMod 3 × ZMod 3) :=
  if j = 0 then
    { carrier := {x | x.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Prod.snd_add] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, Prod.smul_snd, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
  else if j = 1 then
    { carrier := {x | x.1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Prod.fst_add] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, Prod.smul_fst, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
  else ⊥

theorem extGrade_internal : DirectSum.IsInternal extGrade := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro j
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    by_cases hj0 : j = 0
    · subst hj0
      have hsup : (⨆ (k : ℤ) (_ : k ≠ 0), extGrade k) ≤ extGrade 1 := by
        refine iSup₂_le fun k hk => ?_
        by_cases hk1 : k = 1
        · subst hk1; exact le_rfl
        · simp [extGrade, hk, hk1]
      have hx1' : x.1 = 0 := by simpa [extGrade] using hsup hx2
      exact Prod.ext hx1' hx1
    · by_cases hj1 : j = 1
      · subst hj1
        have hsup : (⨆ (k : ℤ) (_ : k ≠ 1), extGrade k) ≤ extGrade 0 := by
          refine iSup₂_le fun k hk => ?_
          by_cases hk0 : k = 0
          · subst hk0; exact le_rfl
          · simp [extGrade, hk0, hk]
        have hx2' : x.2 = 0 := hsup hx2
        have hx1' : x.1 = 0 := by simpa [extGrade] using hx1
        exact Prod.ext hx1' hx2'
      · simp [extGrade, hj0, hj1] at hx1; exact hx1
  · rw [eq_top_iff]
    intro x _
    have hsum : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 rfl)
      (Submodule.mem_iSup_of_mem 1 (by simp [extGrade]))

/-- Non-vacuous free rank-one `ExteriorGradedModule (ZMod 3) 1 (ZMod 3) (ZMod 3 × ZMod 3)`. -/
def exteriorGradedModuleWitness :
    ExteriorGradedModule (ZMod 3) 1 (ZMod 3) (ZMod 3 × ZMod 3) where
  grade := extGrade
  grade_internal := extGrade_internal
  supp := {0, 1}
  grade_eq_bot := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [extGrade, hj.1, hj.2]
  act :=
    { toFun := fun y =>
        { toFun := fun x => (0, y * x.1)
          map_add' := fun a b => Prod.ext (by simp) (by simp [mul_add])
          map_smul' := fun c a => Prod.ext (by simp) (by simp; ring) }
      map_add' := fun y1 y2 => LinearMap.ext fun x => Prod.ext (by simp) (by simp [add_mul])
      map_smul' := fun c y => LinearMap.ext fun x => Prod.ext (by simp) (by simp; ring) }
  act_grade := by
    intro y j x hx
    by_cases hj0 : j = 0
    · subst hj0; simp [extGrade]
    · by_cases hj1 : j = 1
      · subst hj1
        have hx1 : x.1 = 0 := by simpa [extGrade] using hx
        have h0 : (0, y * x.1) = (0 : ZMod 3 × ZMod 3) := by ext <;> simp [hx1]
        show (0, y * x.1) ∈ extGrade (1 + 1)
        rw [h0]; exact Submodule.zero_mem _
      · simp [extGrade, hj0, hj1] at hx; subst hx; exact Submodule.zero_mem _
  act_sq_zero := by
    intro y
    exact LinearMap.ext fun x => Prod.ext rfl (by simp)

theorem exteriorGradedModuleWitness_acyclic (y : ZMod 3) (hy : y ≠ 0) :
    exteriorGradedModuleWitness.IsAcyclic y := by
  intro x hx
  have hker : y * x.1 = 0 := by
    have := congrArg Prod.snd hx
    simpa [exteriorGradedModuleWitness] using this
  have hx1 : x.1 = 0 := (mul_eq_zero.mp hker).resolve_left hy
  refine ⟨(y⁻¹ * x.2, 0), ?_⟩
  exact Prod.ext (by simp [exteriorGradedModuleWitness, hx1])
    (by simp [exteriorGradedModuleWitness, ← mul_assoc, mul_inv_cancel₀ hy])

end ExteriorGradedModuleWitness

end CarlssonOddPrime
