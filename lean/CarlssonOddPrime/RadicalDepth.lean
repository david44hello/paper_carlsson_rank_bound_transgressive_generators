-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import CarlssonOddPrime.DigitShadow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Radical Depth, Associated-Graded Down-Sets, and Upper-Degree Loewy Bounds

This module proves:
1. **Associated-graded lexicographic down-set decomposition** for any finite-dimensional
   module `M : TruncatedPolyModule k h p V` over `R = k[x_1, ..., x_h] / (x_1^p, ..., x_h^p)`.
2. **Corollary 4.2 (`ax:deep:module`)**: Unconditional convexity bound:
   if `J^{a(p - 1)} V ≠ 0` (`p ≥ 2`), then `p^a ≤ dim_k V`.
3. **Lemma 5.5 (`ax:digits:layers`)** (full module statement): given the cited shadow
   theorem of Beelen and Datta (`BeelenDattaShadowHyp p`), every finite-dimensional
   `R`-module `V` of dimension `m` satisfies
   `dim_k (J^t V) ≤ #{0 ≤ j < m : σ_p(j) ≥ t}` for every `t : ℕ`.
4. **Contragredient annihilator duality** (used in Theorem 5.4 / `ax:excess:main`):
   `dim_k (J^r V^∨) = dim_k V - dim_k (0 :_V J^r)`.
5. **Theorem 4.3 (`ax:upper:main`)**: Upper-degree radical inclusion and both
   penultimate-degree Loewy criteria.
-/

namespace CarlssonOddPrime

open TruncatedPolyModule

/-! ### Part 0: Generic greedy basis lemma for any finite linearly ordered spanning family -/

section GreedyBasis

variable {k : Type*} [Field k] {E : Type*} [AddCommGroup E] [Module k E]

/-- Given a finite linearly ordered index type `ι` and a family `f : ι → E` spanning `E`,
the greedily retained subset `R = {x | f x ∉ span {f y | y < x}}` forms a basis of `E`,
and hence `R.card = Module.finrank k E`. -/
theorem greedy_retained_card_eq_finrank [Module.Finite k E]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (f : ι → E) (hspan : Submodule.span k (Set.range f) = ⊤) :
    letI := Classical.decPred (fun x : ι => f x ∉ Submodule.span k (f '' {y : ι | y < x}))
    (Finset.univ.filter (fun x : ι => f x ∉ Submodule.span k (f '' {y : ι | y < x}))).card =
      Module.finrank k E := by
  classical
  set R : Finset ι := Finset.univ.filter (fun x : ι => f x ∉ Submodule.span k (f '' {y : ι | y < x}))
  -- 1. f restricted to R is linearly independent
  have hli : LinearIndependent k (fun x : R => f x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S : Finset R := Finset.univ.filter (fun x : R => c x ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨x0, hx0⟩ := hne
      exact ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    -- Take the maximum element x_max of S in the linear order on ι
    let Sι : Finset ι := S.image Subtype.val
    have hSι : Sι.Nonempty := hS.image _
    let xmax_val : ι := Sι.max' hSι
    have hxmax_mem : xmax_val ∈ Sι := Finset.max'_mem Sι hSι
    obtain ⟨xmax, hxmax_S, hxmax_eq⟩ := Finset.mem_image.mp hxmax_mem
    have hcmax : c xmax ≠ 0 := (Finset.mem_filter.mp hxmax_S).2
    -- Express f xmax.1 as a linear combination of f y for y < xmax.1
    have hsum_split : c xmax • f xmax.1 + ∑ x ∈ Finset.univ.erase xmax, c x • f x.1 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun x : R => c x • f x.1) (Finset.mem_univ xmax)]
      exact hc
    have hfx : f xmax.1 = -(c xmax)⁻¹ • ∑ x ∈ Finset.univ.erase xmax, c x • f x.1 := by
      have h1 : c xmax • f xmax.1 = -(∑ x ∈ Finset.univ.erase xmax, c x • f x.1) :=
        eq_neg_of_add_eq_zero_left hsum_split
      calc
        f xmax.1 = (c xmax)⁻¹ • (c xmax • f xmax.1) := by rw [smul_smul, inv_mul_cancel₀ hcmax, one_smul]
        _ = (c xmax)⁻¹ • (-(∑ x ∈ Finset.univ.erase xmax, c x • f x.1)) := by rw [h1]
        _ = -(c xmax)⁻¹ • ∑ x ∈ Finset.univ.erase xmax, c x • f x.1 := by rw [smul_neg, neg_smul]
    have hmem_span : f xmax.1 ∈ Submodule.span k (f '' {y : ι | y < xmax.1}) := by
      rw [hfx]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro x hx
      by_cases hcx : c x = 0
      · rw [hcx, zero_smul]; exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨x.1, ?_, rfl⟩
        have hxS : x.1 ∈ Sι := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩, rfl⟩
        have hle : x.1 ≤ xmax.1 := by
          rw [hxmax_eq]
          exact Finset.le_max' Sι x.1 hxS
        have hne_val : x.1 ≠ xmax.1 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        exact lt_of_le_of_ne hle hne_val
    have hnot := (Finset.mem_filter.mp xmax.2).2
    exact hnot hmem_span
  -- 2. f restricted to R spans E (by strong induction on ι)
  have hsp : Submodule.span k (Set.range (fun x : R => f x.1)) = ⊤ := by
    rw [← hspan]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      -- Strong induction on the well-founded linear order on finite ι
      have hind : ∀ y : ι, f y ∈ Submodule.span k (Set.range (fun z : R => f z.1)) := by
        intro y
        induction y using WellFoundedLT.induction with
        | ind y ih =>
          by_cases hy : y ∈ R
          · exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
          · have hmem : f y ∈ Submodule.span k (f '' {z : ι | z < y}) := by
              by_contra hnot
              exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot⟩)
            have hle : Submodule.span k (f '' {z : ι | z < y}) ≤
                Submodule.span k (Set.range (fun z : R => f z.1)) := by
              rw [Submodule.span_le]
              rintro _ ⟨z, hz, rfl⟩
              exact ih z hz
            exact hle hmem
      exact hind x
  -- 3. Hence R forms a Basis of E!
  let B : Module.Basis R k E := Module.Basis.mk hli hsp.ge
  have hcard := Module.finrank_eq_card_basis B
  have hR_eq : R =
      @Finset.filter ι (fun x : ι => f x ∉ Submodule.span k (f '' {y : ι | y < x}))
        (Classical.decPred _) Finset.univ := by
    ext x; simp [R]
  rw [← hR_eq]
  simpa using hcard.symm

end GreedyBasis

/-! ### Part 1: Monomial operators and associated-graded down-set decomposition -/

section AssocGraded

variable {k : Type*} [Field k] {h p : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Ordered monomial operator `∏_{i : Fin h} x_i^{α i}` on a `TruncatedPolyModule`. -/
def monomialOp (M : TruncatedPolyModule k h p V) (α : Fin h → ℕ) : Module.End k V :=
  (List.finRange h).foldr (fun i acc => (M.act i ^ α i) * acc) 1

theorem monomialOp_comm_act (M : TruncatedPolyModule k h p V) (α : Fin h → ℕ) (j : Fin h) :
    monomialOp M α * M.act j = M.act j * monomialOp M α := by
  have hpow_comm : ∀ (i : Fin h) (e : ℕ), M.act i ^ e * M.act j = M.act j * M.act i ^ e := by
    intro i e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, mul_assoc, M.comm i j, ← mul_assoc, ih, mul_assoc]
  have hlist : ∀ L : List (Fin h),
      (L.foldr (fun i acc => M.act i ^ α i * acc) 1) * M.act j =
      M.act j * (L.foldr (fun i acc => M.act i ^ α i * acc) 1) := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.foldr_cons]
      rw [mul_assoc, ih, ← mul_assoc, hpow_comm i (α i), mul_assoc]
  exact hlist (List.finRange h)

theorem monomialOp_add (M : TruncatedPolyModule k h p V) (α β : Fin h → ℕ) :
    monomialOp M (fun i => α i + β i) = monomialOp M α * monomialOp M β := by
  have hact_pow_comm : ∀ (i j : Fin h) (b : ℕ),
      M.act i * M.act j ^ b = M.act j ^ b * M.act i := by
    intro i j b
    induction b with
    | zero => simp
    | succ b ihb => rw [pow_succ, ← mul_assoc, ihb, mul_assoc, M.comm i j, ← mul_assoc]
  have hpow_comm : ∀ (i j : Fin h) (a b : ℕ),
      M.act i ^ a * M.act j ^ b = M.act j ^ b * M.act i ^ a := by
    intro i j a b
    induction a with
    | zero => simp
    | succ a iha =>
      rw [pow_succ', mul_assoc, iha, ← mul_assoc, hact_pow_comm i j b, mul_assoc]
  have hcomm_L : ∀ (L : List (Fin h)) (i : Fin h),
      M.act i ^ β i * (L.foldr (fun j acc => M.act j ^ α j * acc) 1) =
      (L.foldr (fun j acc => M.act j ^ α j * acc) 1) * M.act i ^ β i := by
    intro L i
    induction L with
    | nil => simp
    | cons j L' ih' =>
      simp only [List.foldr_cons]
      rw [← mul_assoc, hpow_comm i j (β i) (α j), mul_assoc, ih', ← mul_assoc]
  have hlist : ∀ L : List (Fin h),
      L.foldr (fun i acc => M.act i ^ (α i + β i) * acc) 1 =
      (L.foldr (fun i acc => M.act i ^ α i * acc) 1) *
      (L.foldr (fun i acc => M.act i ^ β i * acc) 1) := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.foldr_cons]
      rw [ih, pow_add]
      calc
        M.act i ^ α i * M.act i ^ β i *
            (L.foldr (fun j acc => M.act j ^ α j * acc) 1 *
             L.foldr (fun j acc => M.act j ^ β j * acc) 1)
            = M.act i ^ α i * ((M.act i ^ β i * L.foldr (fun j acc => M.act j ^ α j * acc) 1) *
              L.foldr (fun j acc => M.act j ^ β j * acc) 1) := by simp only [mul_assoc]
        _ = M.act i ^ α i * ((L.foldr (fun j acc => M.act j ^ α j * acc) 1 * M.act i ^ β i) *
              L.foldr (fun j acc => M.act j ^ β j * acc) 1) := by rw [hcomm_L L i]
        _ = M.act i ^ α i * L.foldr (fun j acc => M.act j ^ α j * acc) 1 *
            (M.act i ^ β i * L.foldr (fun j acc => M.act j ^ β j * acc) 1) := by simp only [mul_assoc]
  exact hlist (List.finRange h)

theorem monomialOp_zero (M : TruncatedPolyModule k h p V) :
    monomialOp M (fun _ => 0) = 1 := by
  have hlist : ∀ L : List (Fin h), L.foldr (fun i acc => M.act i ^ 0 * acc) 1 = 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [List.foldr_cons]
      rw [pow_zero, one_mul, ih]
  exact hlist (List.finRange h)

theorem monomialOp_eq_zero_of_ge_p (M : TruncatedPolyModule k h p V) (α : Fin h → ℕ)
    {i0 : Fin h} (hi0 : p ≤ α i0) :
    monomialOp M α = 0 := by
  have hpow0 : M.act i0 ^ α i0 = 0 := by
    have hsplit : α i0 = p + (α i0 - p) := by omega
    rw [hsplit, pow_add, M.nilp i0, zero_mul]
  have hlist : ∀ L : List (Fin h), i0 ∈ L →
      L.foldr (fun i acc => M.act i ^ α i * acc) 1 = 0 := by
    intro L hmem
    induction L with
    | nil => simp at hmem
    | cons i L ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [hpow0, zero_mul]
      · rw [ih htail, mul_zero]
  exact hlist (List.finRange h) (List.mem_finRange i0)

theorem monomialOp_single (M : TruncatedPolyModule k h p V) (i0 : Fin h) :
    monomialOp M (fun i => if i = i0 then 1 else 0) = M.act i0 := by
  have hlist : ∀ L : List (Fin h), L.Nodup →
      L.foldr (fun i acc => M.act i ^ (if i = i0 then 1 else 0) * acc) 1 =
      if i0 ∈ L then M.act i0 else 1 := by
    intro L hnodup
    induction L with
    | nil => simp
    | cons i L ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnot, hnodup'⟩
      simp only [List.foldr_cons, List.mem_cons]
      rw [ih hnodup']
      by_cases hi : i = i0
      · subst hi; simp [hnot]
      · have hne : i0 ≠ i := fun h => hi h.symm
        simp [hi, hne]
  have h := hlist (List.finRange h) (List.nodup_finRange h)
  simpa [monomialOp, List.mem_finRange] using h

theorem radPow_antitone (M : TruncatedPolyModule k h p V) :
    Antitone M.radPow := by
  have hstep : ∀ t, M.radPow (t + 1) ≤ M.radPow t := by
    intro t
    induction t with
    | zero => exact le_top
    | succ t ih => refine iSup_le fun i => le_iSup_of_le i (Submodule.map_mono ih)
  exact antitone_nat_of_succ_le hstep

theorem radPow_map_act_le (M : TruncatedPolyModule k h p V) (t : ℕ) (i : Fin h) :
    (M.radPow t).map (M.act i) ≤ M.radPow (t + 1) :=
  le_iSup (fun j : Fin h => (M.radPow t).map (M.act j)) i

theorem radPow_map_monomialOp_le (M : TruncatedPolyModule k h p V) (α : Fin h → ℕ) (t : ℕ) :
    (M.radPow t).map (monomialOp M α) ≤ M.radPow (t + boxDeg h α) := by
  have hpow : ∀ (i : Fin h) (e s : ℕ),
      (M.radPow s).map (M.act i ^ e) ≤ M.radPow (s + e) := by
    intro i e
    induction e with
    | zero => intro s; rintro _ ⟨v, hv, rfl⟩; exact hv
    | succ e ih =>
      intro s
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      calc
        ((M.radPow s).map (M.act i ^ e)).map (M.act i)
            ≤ (M.radPow (s + e)).map (M.act i) := Submodule.map_mono (ih s)
        _ ≤ M.radPow (s + e + 1) := radPow_map_act_le M (s + e) i
  have hlist : ∀ (L : List (Fin h)) (s : ℕ),
      (M.radPow s).map (L.foldr (fun i acc => M.act i ^ α i * acc) 1) ≤
        M.radPow (s + (L.map α).sum) := by
    intro L
    induction L with
    | nil => intro s; rintro _ ⟨v, hv, rfl⟩; exact hv
    | cons i L ih =>
      intro s
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Module.End.mul_eq_comp, Submodule.map_comp]
      calc
        ((M.radPow s).map (L.foldr (fun j acc => M.act j ^ α j * acc) 1)).map (M.act i ^ α i)
            ≤ (M.radPow (s + (L.map α).sum)).map (M.act i ^ α i) := Submodule.map_mono (ih s)
        _ ≤ M.radPow (s + (L.map α).sum + α i) := hpow i (α i) (s + (L.map α).sum)
        _ = M.radPow (s + (α i + (L.map α).sum)) := by congr 1; omega
  have hsum : ((List.finRange h).map α).sum = boxDeg h α := by
    unfold boxDeg
    exact (Fin.sum_univ_def α).symm
  simpa [monomialOp, hsum] using hlist (List.finRange h) t

theorem radPow_eq_span_monomials (M : TruncatedPolyModule k h p V) (hp : 1 ≤ p)
    {r : ℕ} (v : Fin r → V) (hspan : Submodule.span k (Set.range v) = ⊤) (m : ℕ) :
    M.radPow m = Submodule.span k
      {x : V | ∃ (j : Fin r) (α : Fin h → Fin p),
        boxDeg h (fun i => (α i).1) = m ∧ x = monomialOp M (fun i => (α i).1) (v j)} := by
  induction m with
  | zero =>
    apply le_antisymm
    · dsimp only [TruncatedPolyModule.radPow]
      rw [← hspan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      refine ⟨j, fun _ => ⟨0, hp⟩, by simp [boxDeg], ?_⟩
      rw [monomialOp_zero]; rfl
    · exact le_top
  | succ m ih =>
    apply le_antisymm
    · refine iSup_le fun i0 => ?_
      rw [ih, Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨j, α, hdeg, rfl⟩, rfl⟩
      let βNat : Fin h → ℕ := fun i => (α i).1 + (if i = i0 then 1 else 0)
      have hcomp : M.act i0 (monomialOp M (fun i => (α i).1) (v j)) = monomialOp M βNat (v j) := by
        have h1 : monomialOp M βNat =
            monomialOp M (fun i => (α i).1) * monomialOp M (fun i => if i = i0 then 1 else 0) :=
          monomialOp_add M (fun i => (α i).1) _
        rw [h1, monomialOp_single M i0, monomialOp_comm_act M _ i0, mul_apply_eq_comp]
      rw [hcomp]
      by_cases hlt : βNat i0 < p
      · apply Submodule.subset_span
        let β : Fin h → Fin p := fun i =>
          if hi : i = i0 then ⟨βNat i, hi ▸ hlt⟩ else ⟨(α i).1, (α i).2⟩
        have hβ_eq : (fun i => (β i).1) = βNat := by
          ext i; by_cases hi : i = i0 <;> simp [β, βNat, hi]
        refine ⟨j, β, ?_, by rw [hβ_eq]⟩
        rw [hβ_eq]
        unfold boxDeg at hdeg ⊢
        calc
          ∑ i : Fin h, ((α i).1 + if i = i0 then 1 else 0)
              = (∑ i : Fin h, (α i).1) + ∑ i : Fin h, (if i = i0 then 1 else 0) := Finset.sum_add_distrib
          _ = m + 1 := by rw [hdeg]; simp
      · have hge : p ≤ βNat i0 := by omega
        rw [monomialOp_eq_zero_of_ge_p M βNat hge]
        exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, α, hdeg, rfl⟩
      have hmem := radPow_map_monomialOp_le M (fun i => (α i).1) 0 ⟨v j, trivial, rfl⟩
      simpa [hdeg] using hmem

theorem radPow_eq_bot_of_gt (M : TruncatedPolyModule k h p V) [Module.Finite k V]
    (hp : 1 ≤ p) {m : ℕ} (hm : h * (p - 1) < m) : M.radPow m = ⊥ := by
  let b := Module.finBasis k V
  rw [radPow_eq_span_monomials M hp b b.span_eq m]
  rw [Submodule.span_eq_bot]
  rintro x ⟨j, α, hdeg, rfl⟩
  exfalso
  have hle : boxDeg h (fun i => (α i).1) ≤ h * (p - 1) := by
    unfold boxDeg
    calc
      ∑ i : Fin h, (α i).1 ≤ ∑ _i : Fin h, (p - 1) :=
        Finset.sum_le_sum (fun i _ => by have := (α i).2; omega)
      _ = h * (p - 1) := by simp
  omega

/-- Associated-graded lexicographic down-set decomposition:
for any finite-dimensional `TruncatedPolyModule k h p V` (`1 ≤ p`), there exists `r : ℕ`
and a family of box down-sets `D : Fin r → Finset (Fin h → ℕ)` such that for every `t : ℕ`,
`∑ j, (D j).filter (fun α => t ≤ boxDeg h α) |>.card = Module.finrank k (M.radPow t)`. -/
theorem exists_assoc_graded_downsets (M : TruncatedPolyModule k h p V) [Module.Finite k V]
    (hp : 1 ≤ p) :
    ∃ (r : ℕ) (D : Fin r → Finset (Fin h → ℕ)),
      (∀ j, IsBoxDownSet h p (D j)) ∧
      (∀ t : ℕ, ∑ j : Fin r, ((D j).filter (fun α => t ≤ boxDeg h α)).card =
        Module.finrank k (M.radPow t)) := by
  classical
  let r := Module.finrank k V
  let v : Fin r → V := Module.finBasis k V
  have hspan : Submodule.span k (Set.range v) = ⊤ := (Module.finBasis k V).span_eq
  -- Use `Lex (Fin r × Lex (Fin h → Fin p))` with its standard lexicographic LinearOrder!
  let Idx := Lex (Fin r × Lex (Fin h → Fin p))
  let degOf : Idx → ℕ := fun x => boxDeg h (fun i => (ofLex (ofLex x).2 i).1)
  let elemOf : Idx → V := fun x => monomialOp M (fun i => (ofLex (ofLex x).2 i).1) (v (ofLex x).1)
  -- For each degree d, define the finite linearly ordered subtype S d = {x : Idx // degOf x = d}
  -- and retain x iff its class in M.radPow d / M.radPow (d+1) is not in span of earlier classes!
  let retained (x : Idx) : Prop :=
    elemOf x ∉ M.radPow (degOf x + 1) ⊔
      Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = degOf x) (_ : y < x)}
  -- 1. Show retained is a down-set in the second coordinate for each fixed j : Fin r!
  have hdown : ∀ (j : Fin r) (α γ : Fin h → Fin p),
      retained (toLex (j, toLex α)) → (∀ i, (γ i).1 ≤ (α i).1) →
        retained (toLex (j, toLex γ)) := by
    intro j α γ hret hγα hnot
    -- elemOf (j, γ) ∈ radPow (deg γ + 1) ⊔ span {elemOf y | deg y = deg γ ∧ y < (j, γ)}
    have hmem : elemOf (toLex (j, toLex γ)) ∈ M.radPow (degOf (toLex (j, toLex γ)) + 1) ⊔
        Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = degOf (toLex (j, toLex γ)))
          (_ : y < toLex (j, toLex γ))} := hnot
    -- Apply monomialOp M (α - γ)!
    let δ : Fin h → ℕ := fun i => (α i).1 - (γ i).1
    have hα_eq : (fun i => (α i).1) = (fun i => δ i + (γ i).1) := by
      ext i; have := hγα i; simp [δ]; omega
    have hdeg_add : degOf (toLex (j, toLex α)) = degOf (toLex (j, toLex γ)) + boxDeg h δ := by
      unfold degOf boxDeg
      simp only [ofLex_toLex]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; have := hγα i; simp [δ]; omega
    have hmap_elem : monomialOp M δ (elemOf (toLex (j, toLex γ))) = elemOf (toLex (j, toLex α)) := by
      simp only [elemOf, ofLex_toLex]
      rw [← mul_apply_eq_comp, ← monomialOp_add, ← hα_eq]
    apply hret
    rw [← hmap_elem]
    have hmap_mem : monomialOp M δ (elemOf (toLex (j, toLex γ))) ∈
        (M.radPow (degOf (toLex (j, toLex γ)) + 1) ⊔
          Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = degOf (toLex (j, toLex γ)))
            (_ : y < toLex (j, toLex γ))}).map (monomialOp M δ) :=
      ⟨elemOf (toLex (j, toLex γ)), hmem, rfl⟩
    rw [Submodule.map_sup] at hmap_mem
    have hle_sup :
        (M.radPow (degOf (toLex (j, toLex γ)) + 1)).map (monomialOp M δ) ⊔
          (Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = degOf (toLex (j, toLex γ)))
            (_ : y < toLex (j, toLex γ))}).map (monomialOp M δ) ≤
        M.radPow (degOf (toLex (j, toLex α)) + 1) ⊔
          Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = degOf (toLex (j, toLex α)))
            (_ : y < toLex (j, toLex α))} := by
      refine sup_le ?_ ?_
      · refine le_sup_of_le_left ?_
        have h1 := radPow_map_monomialOp_le M δ (degOf (toLex (j, toLex γ)) + 1)
        have h2 : degOf (toLex (j, toLex γ)) + 1 + boxDeg h δ = degOf (toLex (j, toLex α)) + 1 := by omega
        rwa [h2] at h1
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨y, hdegβ, hlt, rfl⟩, rfl⟩
        let l := (ofLex y).1
        let βlex := (ofLex y).2
        let β := ofLex βlex
        let ηNat : Fin h → ℕ := fun i => δ i + (β i).1
        have hcomp : monomialOp M δ (elemOf y) = monomialOp M ηNat (v l) := by
          simp only [elemOf, l]
          rw [← mul_apply_eq_comp, ← monomialOp_add]
        rw [hcomp]
        by_cases hall : ∀ i, ηNat i < p
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          let η : Fin h → Fin p := fun i => ⟨ηNat i, hall i⟩
          refine ⟨toLex (l, toLex η), ?_, ?_, rfl⟩
          · show boxDeg h (fun i => (η i).1) = degOf (toLex (j, toLex α))
            rw [hdeg_add, ← hdegβ]
            unfold degOf boxDeg
            simp only [η, ηNat, βlex, β]
            rw [Finset.sum_add_distrib, add_comm]
          · -- Show toLex (l, toLex η) < toLex (j, toLex α) from y < toLex (j, toLex γ)
            rcases Prod.Lex.lt_iff.mp hlt with hlj | ⟨hlj_eq, hβγ⟩
            · exact Prod.Lex.lt_iff.mpr (Or.inl hlj)
            · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨hlj_eq, ?_⟩)
              -- β <_{lex} γ implies δ + β <_{lex} δ + γ = α!
              rcases hβγ with ⟨i0, heq, hlt_i0⟩
              refine ⟨i0, ?_, ?_⟩
              · intro i hi
                have hei : β i = γ i := heq i hi
                apply Fin.ext
                change δ i + (β i).1 = (α i).1
                have hαi : (α i).1 = δ i + (γ i).1 := congrFun hα_eq i
                rw [hαi, hei]
              · change δ i0 + (β i0).1 < (α i0).1
                have hlt' : (β i0).1 < (γ i0).1 := hlt_i0
                have hαi0 : (α i0).1 = δ i0 + (γ i0).1 := by
                  have := congrFun hα_eq i0; exact this
                omega
        · push Not at hall
          obtain ⟨i0, hi0⟩ := hall
          rw [monomialOp_eq_zero_of_ge_p M ηNat hi0]
          exact Submodule.zero_mem _
    exact hle_sup hmap_mem
  -- 2. For each degree d, the number of retained x with degOf x = d equals
  --    finrank (M.radPow d) - finrank (M.radPow (d + 1))!
  have hlayer_card : ∀ d : ℕ,
      (Finset.univ.filter (fun x : Idx => degOf x = d ∧ retained x)).card =
        Module.finrank k (M.radPow d) - Module.finrank k (M.radPow (d + 1)) := by
    intro d
    let Q := M.radPow d ⧸ (M.radPow (d + 1)).comap (M.radPow d).subtype
    let Sd := {x : Idx // degOf x = d}
    have hmem_d : ∀ x : Sd, elemOf x.1 ∈ M.radPow d := by
      intro x
      have h1 := radPow_map_monomialOp_le M (fun i => (ofLex (ofLex x.1).2 i).1) 0
        ⟨v (ofLex x.1).1, trivial, rfl⟩
      simp only [zero_add] at h1
      have hx2 : boxDeg h (fun i => (ofLex (ofLex x.1).2 i).1) = d := x.2
      rwa [hx2] at h1
    let fQ : Sd → Q := fun x =>
      Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype) ⟨elemOf x.1, hmem_d x⟩
    have hfQ_span : Submodule.span k (Set.range fQ) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      have hspan_w : w ∈ Submodule.span k
          {x : V | ∃ (j : Fin r) (α : Fin h → Fin p),
            boxDeg h (fun i => (α i).1) = d ∧ x = monomialOp M (fun i => (α i).1) (v j)} := by
        rwa [← radPow_eq_span_monomials M hp v hspan d]
      have hgen : ∀ u ∈ Submodule.span k
          {x : V | ∃ (j : Fin r) (α : Fin h → Fin p),
            boxDeg h (fun i => (α i).1) = d ∧ x = monomialOp M (fun i => (α i).1) (v j)},
          ∀ hu : u ∈ M.radPow d,
            Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype) ⟨u, hu⟩ ∈
              Submodule.span k (Set.range fQ) := by
        intro u hu_sp
        induction hu_sp using Submodule.span_induction with
        | mem u0 hu0 =>
          intro _
          rcases hu0 with ⟨j, α, hdeg, rfl⟩
          exact Submodule.subset_span ⟨⟨toLex (j, toLex α), hdeg⟩, rfl⟩
        | zero => intro _; exact Submodule.zero_mem _
        | add u1 u2 hu1 hu2 ih1 ih2 =>
          intro _
          have h1d : u1 ∈ M.radPow d := by rwa [radPow_eq_span_monomials M hp v hspan d]
          have h2d : u2 ∈ M.radPow d := by rwa [radPow_eq_span_monomials M hp v hspan d]
          exact Submodule.add_mem _ (ih1 h1d) (ih2 h2d)
        | smul c u0 hu0 ih =>
          intro _
          have h0d : u0 ∈ M.radPow d := by rwa [radPow_eq_span_monomials M hp v hspan d]
          exact Submodule.smul_mem _ c (ih h0d)
      exact hgen w hspan_w hw
    have hcard_Q := greedy_retained_card_eq_finrank fQ hfQ_span
    -- Match finrank Q = finrank (M.radPow d) - finrank (M.radPow (d + 1))
    have hfinQ : Module.finrank k Q =
        Module.finrank k (M.radPow d) - Module.finrank k (M.radPow (d + 1)) := by
      have h1 := Submodule.finrank_quotient_add_finrank ((M.radPow (d + 1)).comap (M.radPow d).subtype)
      have hle_fin : Module.finrank k (M.radPow (d + 1)) ≤ Module.finrank k (M.radPow d) :=
        Submodule.finrank_mono (radPow_antitone M (Nat.le_succ d))
      have hcomap : Module.finrank k ((M.radPow (d + 1)).comap (M.radPow d).subtype) =
          Module.finrank k (M.radPow (d + 1)) := by
        have hle := radPow_antitone M (Nat.le_succ d)
        let e : ((M.radPow (d + 1)).comap (M.radPow d).subtype) ≃ₗ[k] M.radPow (d + 1) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [hcomap] at h1
      change Module.finrank k Q + Module.finrank k (M.radPow (d + 1)) = Module.finrank k (M.radPow d) at h1
      omega
    -- Match the filtered sets via Subtype.val bijection
    have hbij : (Finset.univ.filter (fun x : Idx => degOf x = d ∧ retained x)).card =
        (Finset.univ.filter (fun x : Sd => fQ x ∉ Submodule.span k (fQ '' {y : Sd | y < x}))).card := by
      symm
      refine Finset.card_bij (fun (x : Sd) _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩
        intro hmem
        apply hx'
        rw [x.2] at hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨u, hu, w, hw, heq⟩ := hmem
        -- u ∈ radPow (d+1) ≤ radPow d, w ∈ span {elemOf y | deg y = d ∧ y < x.1} ≤ radPow d
        have hu_d : u ∈ M.radPow d := radPow_antitone M (Nat.le_succ d) hu
        have hw_d : w ∈ M.radPow d := by
          have hsub : Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = d) (_ : y < x.1)} ≤ M.radPow d := by
            rw [Submodule.span_le]
            rintro _ ⟨y, hy, _, rfl⟩
            exact hmem_d ⟨y, hy⟩
          exact hsub hw
        have hfQ_eq : fQ x = Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype) ⟨w, hw_d⟩ := by
          have hsub_eq : (⟨elemOf x.1, hmem_d x⟩ : M.radPow d) - ⟨w, hw_d⟩ = ⟨u, hu_d⟩ := by
            apply Subtype.ext; change elemOf x.1 - w = u; rw [← heq]; abel
          have hker : (⟨elemOf x.1, hmem_d x⟩ : M.radPow d) - ⟨w, hw_d⟩ ∈
              (M.radPow (d + 1)).comap (M.radPow d).subtype := by
            rw [hsub_eq]; exact hu
          exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr hker)
        rw [hfQ_eq]
        -- Induction on w ∈ span {elemOf y | deg y = d ∧ y < x.1}
        have hlift : ∀ z ∈ Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = d) (_ : y < x.1)},
            ∀ hz : z ∈ M.radPow d,
              Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype) ⟨z, hz⟩ ∈
                Submodule.span k (fQ '' {y : Sd | y < x}) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z0 hz0 =>
            intro _
            rcases hz0 with ⟨y, hy, hlt, rfl⟩
            exact Submodule.subset_span ⟨⟨y, hy⟩, hlt, rfl⟩
          | zero => intro _; exact Submodule.zero_mem _
          | add z1 z2 hz1 hz2 ih1 ih2 =>
            intro hz12
            have h1d : z1 ∈ M.radPow d := (Submodule.span_le.mpr (by rintro _ ⟨y, hy, _, rfl⟩; exact hmem_d ⟨y, hy⟩)) hz1
            have h2d : z2 ∈ M.radPow d := (Submodule.span_le.mpr (by rintro _ ⟨y, hy, _, rfl⟩; exact hmem_d ⟨y, hy⟩)) hz2
            exact Submodule.add_mem _ (ih1 h1d) (ih2 h2d)
          | smul c z0 hz0 ih =>
            intro _
            have h0d : z0 ∈ M.radPow d := (Submodule.span_le.mpr (by rintro _ ⟨y, hy, _, rfl⟩; exact hmem_d ⟨y, hy⟩)) hz0
            exact Submodule.smul_mem _ c (ih h0d)
        exact hlift w hw hw_d
      · intro x1 _ x2 _ heq; exact Subtype.ext heq
      · intro x hx
        obtain ⟨_, hdeg, hret⟩ := Finset.mem_filter.mp hx
        refine ⟨⟨x, hdeg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        intro hmem
        apply hret
        rw [hdeg]
        -- Lift span element back from Q to radPow (d + 1) ⊔ span {elemOf y | deg y = d ∧ y < x}
        have hlift_back : ∀ q ∈ Submodule.span k (fQ '' {y : Sd | y < ⟨x, hdeg⟩}),
            ∃ w ∈ Submodule.span k {elemOf y | (y : Idx) (_ : degOf y = d) (_ : y < x)},
              ∃ hw : w ∈ M.radPow d,
                q = Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype) ⟨w, hw⟩ := by
          intro q hq
          induction hq using Submodule.span_induction with
          | mem q0 hq0 =>
            rcases hq0 with ⟨y, hlt, rfl⟩
            exact ⟨elemOf y.1, Submodule.subset_span ⟨y.1, y.2, hlt, rfl⟩, hmem_d y, rfl⟩
          | zero => exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, rfl⟩
          | add q1 q2 _ _ ih1 ih2 =>
            obtain ⟨w1, hw1, hw1d, rfl⟩ := ih1
            obtain ⟨w2, hw2, hw2d, rfl⟩ := ih2
            exact ⟨w1 + w2, Submodule.add_mem _ hw1 hw2, Submodule.add_mem _ hw1d hw2d, rfl⟩
          | smul c q0 _ ih =>
            obtain ⟨w0, hw0, hw0d, rfl⟩ := ih
            exact ⟨c • w0, Submodule.smul_mem _ c hw0, Submodule.smul_mem _ c hw0d, rfl⟩
        obtain ⟨w, hw, hwd, hq_eq⟩ := hlift_back (fQ ⟨x, hdeg⟩) hmem
        have hdiff_ker : (⟨elemOf x, hmem_d ⟨x, hdeg⟩⟩ : M.radPow d) - ⟨w, hwd⟩ ∈
            (M.radPow (d + 1)).comap (M.radPow d).subtype := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change Submodule.mkQ ((M.radPow (d + 1)).comap (M.radPow d).subtype)
            ((⟨elemOf x, hmem_d ⟨x, hdeg⟩⟩ : M.radPow d) - ⟨w, hwd⟩) = 0
          rw [map_sub, sub_eq_zero]
          exact hq_eq
        have hdiff_mem : elemOf x - w ∈ M.radPow (d + 1) := hdiff_ker
        have hsum : (elemOf x - w) + w = elemOf x := sub_add_cancel _ _
        rw [← hsum]
        exact Submodule.add_mem_sup hdiff_mem hw
    rw [hbij]
    convert hcard_Q.trans hfinQ
  -- 3. Define D j as the image of retained tuples at position j
  let D : Fin r → Finset (Fin h → ℕ) := fun j =>
    (Finset.univ.filter (fun α : Fin h → Fin p => retained (toLex (j, toLex α)))).image
      (fun α => fun i => (α i).1)
  refine ⟨r, D, ?_, ?_⟩
  · intro j
    constructor
    · intro α hα i
      rcases Finset.mem_image.mp hα with ⟨α', _, rfl⟩
      exact (α' i).2
    · intro α hα β hβα
      rcases Finset.mem_image.mp hα with ⟨α', hα', rfl⟩
      have hret := (Finset.mem_filter.mp hα').2
      let β' : Fin h → Fin p := fun i => ⟨β i, lt_of_le_of_lt (hβα i) (α' i).2⟩
      refine Finset.mem_image.mpr ⟨β', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact hdown j α' β' hret hβα
  · -- Telescope ∑_{d ≥ t} layer card = finrank (M.radPow t)
    intro t
    have hsum_eq : ∑ j : Fin r, ((D j).filter (fun α => t ≤ boxDeg h α)).card =
        (Finset.univ.filter (fun x : Idx => t ≤ degOf x ∧ retained x)).card := by
      have heach : ∀ j : Fin r, ((D j).filter (fun α => t ≤ boxDeg h α)).card =
          (Finset.univ.filter (fun α : Fin h → Fin p =>
            t ≤ boxDeg h (fun i => (α i).1) ∧ retained (toLex (j, toLex α)))).card := by
        intro j
        symm
        refine Finset.card_bij (fun α _ => fun i => (α i).1) ?_ ?_ ?_
        · intro α hα
          have hα' := (Finset.mem_filter.mp hα).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα'.2⟩, rfl⟩, hα'.1⟩
        · intro α1 _ α2 _ heq
          ext i; exact congrFun heq i
        · intro α hα
          have hα' := Finset.mem_filter.mp hα
          rcases Finset.mem_image.mp hα'.1 with ⟨α', hα'', rfl⟩
          exact ⟨α', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα'.2, (Finset.mem_filter.mp hα'').2⟩, rfl⟩
      simp_rw [heach]
      -- Sum over j : Fin r of fiber cards equals total card on Idx
      have hcard_idx : (Finset.univ.filter (fun x : Idx => t ≤ degOf x ∧ retained x)).card =
          ∑ j : Fin r, (Finset.univ.filter (fun α : Fin h → Fin p =>
            t ≤ boxDeg h (fun i => (α i).1) ∧ retained (toLex (j, toLex α)))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => ⟨(ofLex x).1, ofLex (ofLex x).2⟩) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩⟩
        · intro x1 _ x2 _ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨h1, h2⟩ := heq
          have h2' : ofLex (ofLex x1).2 = ofLex (ofLex x2).2 := eq_of_heq h2
          exact ofLex.injective (Prod.ext h1 (ofLex.injective h2'))
        · intro y hy
          rcases y with ⟨j, α⟩
          have hy' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
          exact ⟨toLex (j, toLex α), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, rfl⟩
      exact hcard_idx.symm
    rw [hsum_eq]
    -- Partition by degree d ∈ Finset.Ico t (h * (p - 1) + 1)
    by_cases ht_gt : h * (p - 1) < t
    · rw [radPow_eq_bot_of_gt M hp ht_gt, finrank_bot]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro x _ ⟨hdeg_ge, _⟩
      have hle : degOf x ≤ h * (p - 1) := by
        unfold degOf boxDeg
        calc
          ∑ i : Fin h, (ofLex (ofLex x).2 i).1 ≤ ∑ _i : Fin h, (p - 1) :=
            Finset.sum_le_sum (fun i _ => by have := (ofLex (ofLex x).2 i).2; omega)
          _ = h * (p - 1) := by simp
      omega
    · have hpart : (Finset.univ.filter (fun x : Idx => t ≤ degOf x ∧ retained x)).card =
          ∑ d ∈ Finset.Ico t (h * (p - 1) + 1),
            (Finset.univ.filter (fun x : Idx => degOf x = d ∧ retained x)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
          constructor
          · intro ⟨htx, hret⟩
            have hle : degOf x ≤ h * (p - 1) := by
              unfold degOf boxDeg
              calc
                ∑ i : Fin h, (ofLex (ofLex x).2 i).1 ≤ ∑ _i : Fin h, (p - 1) :=
                  Finset.sum_le_sum (fun i _ => by have := (ofLex (ofLex x).2 i).2; omega)
                _ = h * (p - 1) := by simp
            exact ⟨degOf x, ⟨htx, by omega⟩, rfl, hret⟩
          · rintro ⟨d, ⟨htd, _⟩, rfl, hret⟩
            exact ⟨htd, hret⟩
        · intro d1 _ d2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2.1
          have h2 := (Finset.mem_filter.mp hx2).2.1
          exact hne (h1.symm.trans h2)
      rw [hpart]
      simp_rw [hlayer_card]
      -- Telescope ∑_{d = t}^{N} (finrank (radPow d) - finrank (radPow (d + 1))) = finrank (radPow t)
      have htele : ∀ a b : ℕ, a ≤ b →
          ∑ d ∈ Finset.Ico a b,
            (Module.finrank k (M.radPow d) - Module.finrank k (M.radPow (d + 1))) =
            Module.finrank k (M.radPow a) - Module.finrank k (M.radPow b) := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; simp
        | succ b ih =>
          by_cases hab' : a ≤ b
          · rw [Finset.sum_Ico_succ_top hab', ih hab']
            have h1 : Module.finrank k (M.radPow (b + 1)) ≤ Module.finrank k (M.radPow b) :=
              Submodule.finrank_mono (radPow_antitone M (Nat.le_succ b))
            have h2 : Module.finrank k (M.radPow b) ≤ Module.finrank k (M.radPow a) :=
              Submodule.finrank_mono (radPow_antitone M hab')
            omega
          · have hab_eq : a = b + 1 := by omega
            subst hab_eq; simp
      rw [htele t (h * (p - 1) + 1) (by omega),
        radPow_eq_bot_of_gt M hp (Nat.lt_succ_self _), finrank_bot, Nat.sub_zero]

end AssocGraded

/-! ### Part 2: Corollary 4.2 (`ax:deep:module`) — Exact convexity bound `J^{a(p-1)} V ≠ 0 → p^a ≤ dim V` -/

section DeepModule

/-- Concavity inequality on `[1, p]`: for `2 ≤ p` and `d ≤ p - 1`,
`p ^ d ≤ (d + 1) ^ (p - 1)`. -/
theorem pow_le_succ_pow_pred {p d : ℕ} (hp : 2 ≤ p) (hd : d ≤ p - 1) :
    p ^ d ≤ (d + 1) ^ (p - 1) := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hp1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
  let t : ℝ := (d : ℝ) / ((p - 1 : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have hle : (d : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hd
    have : t ≤ 1 := (div_le_one hp1).mpr hle
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) • (1 : ℝ) + t • (p : ℝ) = ((d + 1 : ℕ) : ℝ) := by
    have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    simp only [smul_eq_mul, mul_one, t]
    rw [hp_sub]
    have hne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    field_simp [hne]
    push_cast; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) < (p : ℝ) by exact_mod_cast (show 0 < p by omega))
    ht1 ht0 hsum
  rw [hcomb, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconc
  -- hconc : t * Real.log p ≤ Real.log (d + 1)
  have hmul : (d : ℝ) * Real.log (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hconc (le_of_lt hp1)
    have h2 : ((p - 1 : ℕ) : ℝ) * (t * Real.log (p : ℝ)) = (d : ℝ) * Real.log (p : ℝ) := by
      simp only [t]; field_simp [ne_of_gt hp1]
    linarith
  have hlog_pow : Real.log ((p ^ d : ℕ) : ℝ) ≤ Real.log (((d + 1) ^ (p - 1) : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow]
    simpa [Nat.cast_add, Nat.cast_one] using hmul
  have hreal : ((p ^ d : ℕ) : ℝ) ≤ (((d + 1) ^ (p - 1) : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by exact_mod_cast (Nat.pow_pos (show 0 < p by omega)))
      (by exact_mod_cast (Nat.pow_pos (Nat.succ_pos d)))).mp hlog_pow
  exact_mod_cast hreal

/-- **Corollary 4.2 (`ax:deep:module`)**:
For any finite-dimensional module `M : TruncatedPolyModule k h p V` (`2 ≤ p`),
if `J^{a(p - 1)} V ≠ 0`, then `p ^ a ≤ dim_k V`. -/
theorem corollary_deep_module {k : Type*} [Field k] {h p a : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (hp : 2 ≤ p)
    (hne : M.radPow (a * (p - 1)) ≠ ⊥) :
    p ^ a ≤ Module.finrank k V := by
  obtain ⟨r, D, hdown, hcount⟩ := exists_assoc_graded_downsets M (by omega)
  -- Since radPow (a * (p - 1)) ≠ ⊥, its finrank is positive!
  have hpos : 0 < Module.finrank k (M.radPow (a * (p - 1))) := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hne
  rw [← hcount (a * (p - 1))] at hpos
  obtain ⟨j, _, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hjpos)
  have hα := Finset.mem_filter.mp hα_mem
  have hαD : α ∈ D j := hα.1
  have hαdeg : a * (p - 1) ≤ boxDeg h α := hα.2
  -- Every divisor β ≤ α lies in D j!
  let Divs : Finset (Fin h → ℕ) :=
    (Fintype.piFinset (fun i : Fin h => Finset.range (α i + 1)))
  have hDivs_sub : Divs ⊆ D j := by
    intro β hβ
    have hle : ∀ i, β i ≤ α i := by
      intro i
      have hi := Fintype.mem_piFinset.mp hβ i
      have := Finset.mem_range.mp hi
      omega
    exact (hdown j).2 α hαD β hle
  have hDivs_card : Divs.card = ∏ i : Fin h, (α i + 1) := by
    simp [Divs, Fintype.card_piFinset]
  have hDj_le_V : (D j).card ≤ Module.finrank k V := by
    have h0 := hcount 0
    have htop : Module.finrank k (M.radPow 0) = Module.finrank k V := finrank_top k V
    rw [htop] at h0
    have hfilt0 : ∀ l, ((D l).filter (fun β => 0 ≤ boxDeg h β)).card = (D l).card := by
      intro l; simp
    simp_rw [hfilt0] at h0
    rw [← h0]
    exact Finset.single_le_sum (f := fun l => (D l).card) (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
  have hprod_le : ∏ i : Fin h, (α i + 1) ≤ Module.finrank k V := by
    rw [← hDivs_card]
    exact le_trans (Finset.card_le_card hDivs_sub) hDj_le_V
  -- Apply concavity: p^{a(p-1)} ≤ p^{∑ α_i} = ∏ p^{α_i} ≤ ∏ (α_i + 1)^{p-1} ≤ (finrank V)^{p-1}
  have hpow_le : (p ^ a) ^ (p - 1) ≤ (Module.finrank k V) ^ (p - 1) := by
    calc
      (p ^ a) ^ (p - 1) = p ^ (a * (p - 1)) := (pow_mul p a (p - 1)).symm
      _ ≤ p ^ (boxDeg h α) := Nat.pow_le_pow_right (by omega) hαdeg
      _ = ∏ i : Fin h, p ^ (α i) := by unfold boxDeg; rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i : Fin h, (α i + 1) ^ (p - 1) := by
        apply Finset.prod_le_prod
        intro i _
        have hlt : α i < p := (hdown j).1 α hαD i
        exact pow_le_succ_pow_pred hp (by omega)
      _ = (∏ i : Fin h, (α i + 1)) ^ (p - 1) := by rw [Finset.prod_pow]
      _ ≤ (Module.finrank k V) ^ (p - 1) := Nat.pow_le_pow_left hprod_le (p - 1)
  exact (Nat.pow_le_pow_iff_left (by omega : p - 1 ≠ 0)).mp hpow_le

end DeepModule

/-! ### Part 3: Full Lemma 5.5 (`ax:digits:layers`) from Beelen--Datta shadow hypothesis -/

section FullDigitsLayers

/-- **Lemma 5.5 (`ax:digits:layers`)**:
Given the cited shadow theorem of Beelen and Datta (`BeelenDattaShadowHyp p`),
for any finite-dimensional module `M : TruncatedPolyModule k h p V` (`2 ≤ p`) of
dimension `m = dim_k V` and any `t : ℕ`,
`dim_k (J^t V) ≤ #{0 ≤ j < m : σ_p(j) ≥ t}`. -/
theorem lemma_digits_layers {k : Type*} [Field k] {h p : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (hp : 2 ≤ p)
    (hBD : BeelenDattaShadowHyp p) (t : ℕ) :
    Module.finrank k (M.radPow t) ≤
      ((Finset.range (Module.finrank k V)).filter (fun j => t ≤ digitSum p j)).card := by
  classical
  obtain ⟨r, D, hdown, hcount⟩ := exists_assoc_graded_downsets M (by omega)
  -- Pick s : ℕ such that r ≤ p ^ s
  let s := r
  have hr_le_ps : r ≤ p ^ s := by
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2p : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp s
    omega
  -- For each α : Fin h → ℕ, let pos α = {j : Fin r | α ∈ D j}, and rank j α = #{l ∈ pos α | l < j}
  let pos (α : Fin h → ℕ) : Finset (Fin r) := Finset.univ.filter (fun j => α ∈ D j)
  let posRank (α : Fin h → ℕ) (j : Fin r) : ℕ :=
    ((pos α).filter (fun l => l < j)).card
  -- Pairs P = {(j, α) | α ∈ D j}
  let pairs : Finset (Σ _ : Fin r, Fin h → ℕ) := Finset.univ.sigma D
  -- Map each (j, α) ∈ pairs to Fin.append α (natToBox s p (posRank α j)) : Fin (h + s) → ℕ
  let merge : (Σ _ : Fin r, Fin h → ℕ) → (Fin (h + s) → ℕ) :=
    fun x => Fin.append x.2 (natToBox s p (posRank x.2 x.1))
  let Dbig : Finset (Fin (h + s) → ℕ) := pairs.image merge
  -- 1. merge is injective on pairs
  have hmerge_inj : Set.InjOn merge (pairs : Set (Σ _ : Fin r, Fin h → ℕ)) := by
    intro x hx y hy heq
    have hα : x.2 = y.2 := by
      ext i
      have h1 := congrFun heq (Fin.castAdd s i)
      simpa [merge, Fin.append_left] using h1
    have hbox : natToBox s p (posRank x.2 x.1) = natToBox s p (posRank y.2 y.1) := by
      ext i
      have h1 := congrFun heq (Fin.natAdd h i)
      simpa [merge, Fin.append_right] using h1
    have hlt_x : posRank x.2 x.1 < p ^ s := by
      have h2 : (pos x.2).card ≤ r := by simpa using Finset.card_le_univ (pos x.2)
      -- Strictly less because x.1 ∈ pos x.2 and ¬ (x.1 < x.1)!
      have hx_in : x.1 ∈ pos x.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hx).2⟩
      have hstrict : ((pos x.2).filter (fun l => l < x.1)).card < (pos x.2).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro hEq
        have : x.1 ∈ (pos x.2).filter (fun l => l < x.1) := by rw [hEq]; exact hx_in
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
      change ((pos x.2).filter (fun l => l < x.1)).card < p ^ s
      omega
    have hlt_y : posRank y.2 y.1 < p ^ s := by
      have hy_in : y.1 ∈ pos y.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hy).2⟩
      have h2 : (pos y.2).card ≤ r := by simpa using Finset.card_le_univ (pos y.2)
      have hstrict : ((pos y.2).filter (fun l => l < y.1)).card < (pos y.2).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro hEq
        have : y.1 ∈ (pos y.2).filter (fun l => l < y.1) := by rw [hEq]; exact hy_in
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
      change ((pos y.2).filter (fun l => l < y.1)).card < p ^ s
      omega
    have hrank_eq : posRank x.2 x.1 = posRank y.2 y.1 := by
      have h1 := congrArg (boxVal s p) hbox
      rwa [boxVal_natToBox (by omega) _ hlt_x, boxVal_natToBox (by omega) _ hlt_y] at h1
    rw [hα] at hrank_eq
    -- On pos y.2, posRank y.2 is strictly monotone, hence injective!
    have hj : x.1 = y.1 := by
      have hx_in : x.1 ∈ pos y.2 := by
        rw [← hα]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hx).2⟩
      have hy_in : y.1 ∈ pos y.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hy).2⟩
      dsimp only [posRank] at hrank_eq
      rcases lt_trichotomy x.1 y.1 with hlt | heq' | hgt
      · exfalso
        have hsub : (pos y.2).filter (fun l => l < x.1) ⊂ (pos y.2).filter (fun l => l < y.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, lt_trans (Finset.mem_filter.mp hl).2 hlt⟩, ?_⟩
          intro hEq
          have : x.1 ∈ (pos y.2).filter (fun l => l < x.1) := by
            rw [hEq]; exact Finset.mem_filter.mpr ⟨hx_in, hlt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hsub
        omega
      · exact heq'
      · exfalso
        have hsub : (pos y.2).filter (fun l => l < y.1) ⊂ (pos y.2).filter (fun l => l < x.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, lt_trans (Finset.mem_filter.mp hl).2 hgt⟩, ?_⟩
          intro hEq
          have : y.1 ∈ (pos y.2).filter (fun l => l < y.1) := by
            rw [hEq]; exact Finset.mem_filter.mpr ⟨hy_in, hgt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hsub
        omega
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    simp only at hj hα; subst hj; subst hα; rfl
  -- 2. Dbig is a box down-set of cardinality Module.finrank k V!
  have hDbig_down : IsBoxDownSet (h + s) p Dbig := by
    constructor
    · intro γ hγ i
      rcases Finset.mem_image.mp hγ with ⟨x, hx, rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro i1; simpa [merge, Fin.append_left] using (hdown x.1).1 x.2 (Finset.mem_sigma.mp hx).2 i1
      · intro i2; simpa [merge, Fin.append_right] using natToBox_lt (by omega : 0 < p) i2
    · intro γ hγ δ hδγ
      rcases Finset.mem_image.mp hγ with ⟨x, hx, rfl⟩
      let δ1 : Fin h → ℕ := fun i => δ (Fin.castAdd s i)
      let δ2 : Fin s → ℕ := fun i => δ (Fin.natAdd h i)
      have hδ1_le : ∀ i, δ1 i ≤ x.2 i := fun i => by
        simpa [δ1, merge, Fin.append_left] using hδγ (Fin.castAdd s i)
      have hδ2_le : ∀ i, δ2 i ≤ natToBox s p (posRank x.2 x.1) i := fun i => by
        simpa [δ2, merge, Fin.append_right] using hδγ (Fin.natAdd h i)
      have hδ2_lt : ∀ i, δ2 i < p := fun i =>
        lt_of_le_of_lt (hδ2_le i) (natToBox_lt (by omega : 0 < p) i)
      -- pos x.2 ⊆ pos δ1 because each D j is a down-set!
      have hpos_sub : pos x.2 ⊆ pos δ1 := by
        intro j hj
        have hjD := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdown j).2 x.2 hjD δ1 hδ1_le⟩
      have hval_le : boxVal s p δ2 < (pos δ1).card := by
        have hx_in : x.1 ∈ pos x.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hx).2⟩
        have hrx_lt : posRank x.2 x.1 < (pos x.2).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro hEq
          have : x.1 ∈ (pos x.2).filter (fun l => l < x.1) := by rw [hEq]; exact hx_in
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have hrx_lt_ps : posRank x.2 x.1 < p ^ s := by
          have : (pos x.2).card ≤ r := by simpa using Finset.card_le_univ (pos x.2)
          omega
        have hv1 : boxVal s p δ2 ≤ posRank x.2 x.1 := by
          calc
            boxVal s p δ2 ≤ boxVal s p (natToBox s p (posRank x.2 x.1)) := by
              unfold boxVal
              exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hδ2_le i))
            _ = posRank x.2 x.1 := boxVal_natToBox (by omega) _ hrx_lt_ps
        have hcard_le : (pos x.2).card ≤ (pos δ1).card := Finset.card_le_card hpos_sub
        omega
      -- Since boxVal s p δ2 < (pos δ1).card, there is a unique j' ∈ pos δ1 with posRank δ1 j' = boxVal s p δ2!
      let k0 := boxVal s p δ2
      let j' : Fin r := (pos δ1).orderEmbOfFin rfl ⟨k0, hval_le⟩
      have hj'_in : j' ∈ pos δ1 := Finset.orderEmbOfFin_mem (pos δ1) rfl ⟨k0, hval_le⟩
      have hj'_rank : posRank δ1 j' = k0 := by
        -- orderEmbOfFin is strictly monotone, so the elements of pos δ1 strictly less than j'
        -- are precisely the image of {m : Fin (pos δ1).card | m.1 < k0}!
        let emb := (pos δ1).orderEmbOfFin rfl
        have hset : (pos δ1).filter (fun l => l < j') =
            (Finset.univ.filter (fun m : Fin (pos δ1).card => m.1 < k0)).image emb := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hl_pos, hl_lt⟩
            have hmem_range : l ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]; exact hl_pos
            rcases hmem_range with ⟨m, rfl⟩
            refine ⟨m, ?_, rfl⟩
            have : m < ⟨k0, hval_le⟩ := emb.lt_iff_lt.mp hl_lt
            exact this
          · rintro ⟨m, hm_lt, rfl⟩
            refine ⟨Finset.orderEmbOfFin_mem _ rfl m, emb.lt_iff_lt.mpr hm_lt⟩
        dsimp only [posRank]
        rw [hset, Finset.card_image_of_injective _ emb.injective]
        have hcard_fin : (Finset.univ.filter (fun m : Fin (pos δ1).card => m.1 < k0)).card = k0 := by
          trans (Finset.range k0).card
          · refine Finset.card_bij (fun (m : Fin (pos δ1).card) _ => m.1) ?_ ?_ ?_
            · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
            · intro m1 _ m2 _ h; exact Fin.ext h
            · intro n hn
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, lt_trans hn' hval_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
          · exact Finset.card_range k0
        exact hcard_fin
      refine Finset.mem_image.mpr ⟨⟨j', δ1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj'_in).2⟩, ?_⟩
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro i1; simp [merge, δ1, Fin.append_left]
      · intro i2
        simp only [merge, Fin.append_right, hj'_rank, k0]
        rw [natToBox_boxVal (by omega) δ2 hδ2_lt]
  -- 3. Card of Dbig = finrank V
  have hDbig_card : Dbig.card = Module.finrank k V := by
    rw [Finset.card_image_of_injOn hmerge_inj, Finset.card_sigma]
    have h0 := hcount 0
    have htop : Module.finrank k (M.radPow 0) = Module.finrank k V := finrank_top k V
    rw [htop] at h0
    simpa using h0
  -- 4. Degree only increases under merge: finrank (radPow t) ≤ #(Dbig.filter (t ≤ boxDeg))
  have hdeg_le : Module.finrank k (M.radPow t) ≤
      (Dbig.filter (fun γ => t ≤ boxDeg (h + s) γ)).card := by
    rw [← hcount t]
    -- Biject pairs with deg ≥ t into Dbig.filter (t ≤ boxDeg)
    let pairs_t := pairs.filter (fun x => t ≤ boxDeg h x.2)
    have hpairs_t_card : pairs_t.card = ∑ j : Fin r, ((D j).filter (fun α => t ≤ boxDeg h α)).card := by
      rw [← Finset.card_sigma]
      congr 1; ext ⟨j, α⟩; simp [pairs_t, pairs]
    rw [← hpairs_t_card]
    have himg_sub : pairs_t.image merge ⊆ Dbig.filter (fun γ => t ≤ boxDeg (h + s) γ) := by
      intro γ hγ
      rcases Finset.mem_image.mp hγ with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩, ?_⟩
      have hdeg_split : boxDeg (h + s) (merge x) = boxDeg h x.2 + boxDeg s (natToBox s p (posRank x.2 x.1)) := by
        unfold boxDeg merge
        rw [Fin.sum_univ_add]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.append_left, Fin.append_right]
      omega
    calc
      pairs_t.card = (pairs_t.image merge).card :=
        (Finset.card_image_of_injOn (hmerge_inj.mono (Finset.filter_subset _ _))).symm
      _ ≤ (Dbig.filter (fun γ => t ≤ boxDeg (h + s) γ)).card := Finset.card_le_card himg_sub
  -- 5. Apply Beelen--Datta shadow hypothesis!
  have hshadow := hBD (h + s) t Dbig hDbig_down
  rw [hDbig_card] at hshadow
  exact le_trans hdeg_le hshadow

end FullDigitsLayers

/-! ### Part 4: Contragredient annihilator duality and Theorem 4.3 (`ax:upper:main`) -/

section DualityAndUpper

variable {k : Type*} [Field k] {h p : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Contragredient annihilator identity: `M.dual.radPow r = (M.radAnn r).dualAnnihilator`. -/
theorem dual_radPow_eq_dualAnnihilator [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (r : ℕ) :
    M.dual.radPow r = (M.radAnn r).dualAnnihilator := by
  induction r with
  | zero =>
    simp [TruncatedPolyModule.radPow, TruncatedPolyModule.radAnn]
  | succ r ih =>
    -- M.dual.radPow (r + 1) = ⨆ i, (M.dual.radPow r).map (M.act i).dualMap
    -- (M.radAnn (r + 1)).dualAnnihilator = (⨅ i, (M.radAnn r).comap (M.act i)).dualAnnihilator
    have hmap : ∀ i : Fin h,
        ((M.radAnn r).dualAnnihilator).map (M.act i).dualMap =
          ((M.radAnn r).comap (M.act i)).dualAnnihilator := by
      intro i
      -- Prove by showing ≤ and equal finrank (or dualCoannihilator)!
      have hle : ((M.radAnn r).dualAnnihilator).map (M.act i).dualMap ≤
          ((M.radAnn r).comap (M.act i)).dualAnnihilator := by
        rintro _ ⟨φ, hφ, rfl⟩
        rw [Submodule.mem_dualAnnihilator]
        intro v hv
        exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (M.act i v) hv
      apply Submodule.eq_of_le_of_finrank_eq hle
      have hco : (((M.radAnn r).dualAnnihilator).map (M.act i).dualMap).dualCoannihilator =
          (M.radAnn r).comap (M.act i) := by
        ext v
        simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, Submodule.mem_comap]
        constructor
        · intro hv
          rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := M.radAnn r)]
          rw [Submodule.mem_dualCoannihilator]
          intro φ hφ
          exact hv ((M.act i).dualMap φ) ⟨φ, hφ, rfl⟩
        · rintro hv _ ⟨φ, hφ, rfl⟩
          exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (M.act i v) hv
      have hfin1 := Subspace.finrank_add_finrank_dualCoannihilator_eq
        (((M.radAnn r).dualAnnihilator).map (M.act i).dualMap)
      have hfin2 := Subspace.finrank_add_finrank_dualAnnihilator_eq
        ((M.radAnn r).comap (M.act i))
      rw [hco] at hfin1
      omega
    show ⨆ i : Fin h, (M.dual.radPow r).map (M.act i).dualMap =
      (⨅ i : Fin h, (M.radAnn r).comap (M.act i)).dualAnnihilator
    simp_rw [ih, hmap]
    -- Show ⨆ i, (S i).dualAnnihilator = (⨅ i, S i).dualAnnihilator via dualCoannihilator!
    have hsup_le : (⨆ i : Fin h, ((M.radAnn r).comap (M.act i)).dualAnnihilator) ≤
        (⨅ i : Fin h, (M.radAnn r).comap (M.act i)).dualAnnihilator :=
      iSup_le fun i => Submodule.dualAnnihilator_anti (iInf_le _ i)
    apply Submodule.eq_of_le_of_finrank_eq hsup_le
    have hco : (⨆ i : Fin h, ((M.radAnn r).comap (M.act i)).dualAnnihilator).dualCoannihilator =
        ⨅ i : Fin h, (M.radAnn r).comap (M.act i) := by
      ext v
      simp only [Submodule.mem_dualCoannihilator, Submodule.mem_iInf]
      constructor
      · intro hv i
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := (M.radAnn r).comap (M.act i))]
        rw [Submodule.mem_dualCoannihilator]
        intro φ hφ
        exact hv φ (Submodule.mem_iSup_of_mem i hφ)
      · intro hv φ hφ
        induction hφ using Submodule.iSup_induction' with
        | mem i ψ hψ => exact ((Submodule.mem_dualAnnihilator ψ).mp hψ) v (hv i)
        | zero => simp
        | add ψ1 ψ2 _ _ h1 h2 => simp [h1, h2]
    have hfin1 := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (⨆ i : Fin h, ((M.radAnn r).comap (M.act i)).dualAnnihilator)
    have hfin2 := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (⨅ i : Fin h, (M.radAnn r).comap (M.act i))
    rw [hco] at hfin1
    omega

/-- Contragredient dimension formula: `dim_k (J^r V^∨) = dim_k V - dim_k (0 :_V J^r)`. -/
theorem finrank_dual_radPow_eq_codim_radAnn [Module.Finite k V]
    (M : TruncatedPolyModule k h p V) (r : ℕ) :
    Module.finrank k (M.dual.radPow r) = Module.finrank k V - Module.finrank k (M.radAnn r) := by
  rw [dual_radPow_eq_dualAnnihilator M r]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (M.radAnn r)
  omega

/-- **Theorem 4.3 (`ax:upper:main`), penultimate-degree Loewy tests**:
Let `d < D` be the two highest occupied degrees with Loewy lengths `s_d, s_D`
(`J^{s_d} M^d = 0`, `J^{s_D} M^D = 0`). Assuming the radical-depth bound under a deficit
`b < 2^h` gives `B^d ≤ J^{a(p - 1) - (s_D + p - 2)} M^d` with `a = h + 1 - ⌊log_2 b⌋ ≥ 2`
(from Theorem 4.1 and companion Proposition 3.4):
1. If `B^d ≠ ⊥` and `s_d + s_D ≤ p`, then `2^h ≤ b`.
2. If `¬ (B^d ≤ J M^d)` and `s_D < p`, then `2^h ≤ b`. -/
theorem theorem_upper_main_penultimate {h p b s_d s_D : ℕ}
    {Md : Type*} [AddCommGroup Md] [Module k Md]
    (M_d : TruncatedPolyModule k h p Md) (Bd : Submodule k Md)
    (hp : 2 ≤ p)
    (hsd : M_d.radPow s_d = ⊥)
    (hdeficit : b < 2 ^ h →
      let a := h + 1 - Nat.log 2 b
      2 ≤ a ∧ Bd ≤ M_d.radPow (a * (p - 1) - (s_D + p - 2))) :
    (Bd ≠ ⊥ → s_d + s_D ≤ p → 2 ^ h ≤ b) ∧
    (¬ (Bd ≤ M_d.radPow 1) → s_D < p → 2 ^ h ≤ b) := by
  constructor
  · intro hne hs
    by_contra hlt
    push Not at hlt
    obtain ⟨ha2, hinc⟩ := hdeficit hlt
    have hexp : s_d ≤ (h + 1 - Nat.log 2 b) * (p - 1) - (s_D + p - 2) := by
      have h1 : 2 * (p - 1) ≤ (h + 1 - Nat.log 2 b) * (p - 1) :=
        Nat.mul_le_mul_right (p - 1) ha2
      omega
    have hbot : Bd ≤ ⊥ := le_trans hinc (le_trans (radPow_antitone M_d hexp) hsd.le)
    exact hne (le_bot_iff.mp hbot)
  · intro hnot hsD
    by_contra hlt
    push Not at hlt
    obtain ⟨ha2, hinc⟩ := hdeficit hlt
    have hexp : 1 ≤ (h + 1 - Nat.log 2 b) * (p - 1) - (s_D + p - 2) := by
      have h1 : 2 * (p - 1) ≤ (h + 1 - Nat.log 2 b) * (p - 1) :=
        Nat.mul_le_mul_right (p - 1) ha2
      omega
    exact hnot (le_trans hinc (radPow_antitone M_d hexp))

end DualityAndUpper

end CarlssonOddPrime
