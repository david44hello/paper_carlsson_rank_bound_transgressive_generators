-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cyclic Norm Exactness and Reduction to Full Jordan Blocks (Section 7.2--7.3)

This module proves:
1. **Corollary 7.4 (`au:shifted:degree`)**: Under the cyclic norm homotopy identity
   `B d + d B = c · 1 + ∑_{i=0}^{p-1} X^i H X^{p-1-i}` (`c ≠ 0`), if `X^{p-1}` vanishes on
   `M^j`, then `(M, d)` is exact at degree `j` (`C.IsExactAt j`).
2. **Proposition 7.5 (`au:block:main`)**: For any finite-dimensional bounded graded
   `k[t]/(t^p)`-module complex `(M, X, d)` (`p ≥ 2`, `n > 0`) satisfying `NormHomotopyData C`:
   - (a) `C.homologyDim j ≤ p * C.normHomologyDim j` for every `j : ℤ`;
   - (b) `C.IsExact ↔ C.IsNormExact`;
   - (c) for every `1 ≤ a < p`, the induced complex on `(ker X ∩ X^{a-1} M) / (ker X ∩ X^a M)`
         is contractible.
-/

namespace CarlssonOddPrime

open CyclicComplex

section Helpers

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

theorem commute_pow_left {f g : Module.End k M} (h : f * g = g * f) :
    ∀ m : ℕ, f ^ m * g = g * f ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, mul_assoc, h, ← mul_assoc, commute_pow_left h m, mul_assoc]

theorem pow_apply_comm {f g : Module.End k M} (h : f * g = g * f) (m : ℕ) (v : M) :
    (f ^ m) (g v) = g ((f ^ m) v) := by
  have hc := LinearMap.congr_fun (commute_pow_left h m) v
  simpa [mul_apply_eq_comp] using hc

theorem pow_mem_of_maps {f : Module.End k M} {W : Submodule k M}
    (hf : ∀ v ∈ W, f v ∈ W) : ∀ (m : ℕ) {v : M}, v ∈ W → (f ^ m) v ∈ W
  | 0, _, hv => hv
  | m + 1, v, hv => by
    rw [pow_succ, mul_apply_eq_comp]
    exact pow_mem_of_maps hf m (hf v hv)

def nilpShiftInv (c : k) (T : Module.End k M) (r : ℕ) : Module.End k M :=
  c⁻¹ • ∑ i ∈ Finset.range r, ((-c⁻¹) • T) ^ i

theorem mul_nilpShiftInv_apply {c : k} (hc : c ≠ 0) {T : Module.End k M} {W : Submodule k M}
    (_hT : ∀ v ∈ W, T v ∈ W) {r : ℕ} (hr : ∀ v ∈ W, (T ^ r) v = 0)
    {v : M} (hv : v ∈ W) :
    (c • (1 : Module.End k M) + T) (nilpShiftInv c T r v) = v := by
  set U : Module.End k M := (-c⁻¹) • T
  have h1 : c • (1 : Module.End k M) + T = c • ((1 : Module.End k M) - U) := by
    ext x
    simp [U, smul_smul, mul_inv_cancel₀ hc, sub_neg_eq_add]
  have hgeom_all : ∀ m : ℕ, ((1 : Module.End k M) - U) * (∑ i ∈ Finset.range m, U ^ i) =
      (1 : Module.End k M) - U ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hgeom := hgeom_all r
  have hUr : (U ^ r) v = 0 := by
    have hpow : U ^ r = ((-c⁻¹) ^ r) • (T ^ r) := by
      show ((-c⁻¹) • T) ^ r = ((-c⁻¹) ^ r) • (T ^ r)
      rw [smul_pow]
    rw [hpow, LinearMap.smul_apply, hr v hv, smul_zero]
  have hcomp : ((c • (1 : Module.End k M) + T) * nilpShiftInv c T r) v = v := by
    rw [h1, nilpShiftInv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hgeom,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
    simp [LinearMap.sub_apply, hUr]
  simpa [mul_apply_eq_comp] using hcomp

theorem nilpShiftInv_mem {c : k} {T : Module.End k M} {W : Submodule k M}
    (hT : ∀ v ∈ W, T v ∈ W) (r : ℕ) {v : M} (hv : v ∈ W) :
    nilpShiftInv c T r v ∈ W := by
  unfold nilpShiftInv
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  have hU : ∀ w ∈ W, ((-c⁻¹) • T) w ∈ W := fun w hw => Submodule.smul_mem _ _ (hT w hw)
  exact pow_mem_of_maps hU i hv

theorem fitting_stabilizes [Module.Finite k M] (S : Module.End k M) :
    let N := Module.finrank k M
    LinearMap.ker (S ^ N) = LinearMap.ker (S ^ (N + 1)) ∧
    LinearMap.range (S ^ N) = LinearMap.range (S ^ (N + 1)) := by
  intro N
  have hker_mono : ∀ m, LinearMap.ker (S ^ m) ≤ LinearMap.ker (S ^ (m + 1)) := by
    intro m v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
  have hstep : ∀ m, LinearMap.ker (S ^ m) = LinearMap.ker (S ^ (m + 1)) →
      LinearMap.ker (S ^ (m + 1)) = LinearMap.ker (S ^ (m + 2)) := by
    intro m hm
    apply le_antisymm (hker_mono (m + 1))
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv' : S v ∈ LinearMap.ker (S ^ (m + 1)) := by
      rw [LinearMap.mem_ker]
      simpa [pow_succ, mul_apply_eq_comp] using hv
    rw [← hm, LinearMap.mem_ker] at hv'
    simpa [pow_succ, mul_apply_eq_comp] using hv'
  have hge : ∀ m, LinearMap.ker (S ^ m) = LinearMap.ker (S ^ (m + 1)) →
      ∀ r, m ≤ r → LinearMap.ker (S ^ r) = LinearMap.ker (S ^ (r + 1)) := by
    intro m hm r hr
    induction r with
    | zero =>
      have : m = 0 := by omega
      subst this; exact hm
    | succ r ih =>
      by_cases hmr : m ≤ r
      · exact hstep r (ih hmr)
      · have : m = r + 1 := by omega
        subst this; exact hm
  have hex : ∃ m ≤ N, LinearMap.ker (S ^ m) = LinearMap.ker (S ^ (m + 1)) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ m ≤ N + 1, m ≤ Module.finrank k (LinearMap.ker (S ^ m)) := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : LinearMap.ker (S ^ m) < LinearMap.ker (S ^ (m + 1)) :=
          lt_of_le_of_ne (hker_mono m) (hno m (by omega))
        have hfin := Submodule.finrank_lt_finrank_of_lt hlt
        have ihm := ih (by omega)
        omega
    have hbig := hstrict (N + 1) le_rfl
    have hle : Module.finrank k (LinearMap.ker (S ^ (N + 1))) ≤ N :=
      Submodule.finrank_le _
    omega
  obtain ⟨m, hmle, hm⟩ := hex
  have hker : LinearMap.ker (S ^ N) = LinearMap.ker (S ^ (N + 1)) := hge m hm N hmle
  refine ⟨hker, ?_⟩
  have hrange_le : LinearMap.range (S ^ (N + 1)) ≤ LinearMap.range (S ^ N) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨S v, by rw [pow_succ, mul_apply_eq_comp]⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq hrange_le
  have h1 := LinearMap.finrank_range_add_finrank_ker (S ^ N)
  have h2 := LinearMap.finrank_range_add_finrank_ker (S ^ (N + 1))
  rw [hker] at h1
  omega

theorem fitting_isCompl [Module.Finite k M] (S : Module.End k M) :
    IsCompl (LinearMap.range (S ^ Module.finrank k M))
      (LinearMap.ker (S ^ Module.finrank k M)) := by
  set N := Module.finrank k M
  have hstab := fitting_stabilizes S
  have hker_dbl : LinearMap.ker (S ^ N) = LinearMap.ker (S ^ (N + N)) := by
    have hstep : ∀ r, LinearMap.ker (S ^ (N + r)) = LinearMap.ker (S ^ (N + r + 1)) := by
      intro r
      induction r with
      | zero => exact hstab.1
      | succ r ih =>
        apply le_antisymm
        · intro v hv
          rw [LinearMap.mem_ker] at hv ⊢
          rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
        · intro v hv
          rw [LinearMap.mem_ker] at hv ⊢
          have hv' : S v ∈ LinearMap.ker (S ^ (N + r + 1)) := by
            change (S ^ (N + r + 1)) (S v) = 0
            rwa [← mul_apply_eq_comp, ← pow_succ]
          rw [← ih] at hv'
          change (S ^ (N + r)) (S v) = 0 at hv'
          rwa [← mul_apply_eq_comp, ← pow_succ] at hv'
    have hall : ∀ r, LinearMap.ker (S ^ N) = LinearMap.ker (S ^ (N + r)) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => exact ih.trans (hstep r)
    exact hall N
  have hdisj : Disjoint (LinearMap.range (S ^ N)) (LinearMap.ker (S ^ N)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hv
    rw [LinearMap.mem_ker] at hv
    have hv2 : v ∈ LinearMap.ker (S ^ (N + N)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
      exact hv
    rw [← hker_dbl, LinearMap.mem_ker] at hv2
    exact hv2
  rw [isCompl_iff]
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (S ^ N)) (LinearMap.ker (S ^ N))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
  have hrk := LinearMap.finrank_range_add_finrank_ker (S ^ N)
  omega

end Helpers

/-! ### Grading projections on a `CyclicComplex` -/

section GradeProj

variable {k : Type*} [Field k] {p : ℕ} {n : ℤ} {M : Type*} [AddCommGroup M] [Module k M]

/-- Equivalence `⨁_j M^j ≃ₗ[k] M` from `C.grade_internal`. -/
noncomputable def gradeEquiv (C : CyclicComplex k p n M) :
    (DirectSum ℤ (fun j => C.grade j)) ≃ₗ[k] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap C.grade) C.grade_internal

/-- Projection onto the degree-`j` component `M^j` inside `M`. -/
noncomputable def gradeProj (C : CyclicComplex k p n M) (j : ℤ) : Module.End k M :=
  (C.grade j).subtype.comp
    ((DirectSum.component k ℤ (fun i => C.grade i) j).comp
      (gradeEquiv C).symm.toLinearMap)

theorem gradeProj_mem (C : CyclicComplex k p n M) (j : ℤ) (v : M) :
    gradeProj C j v ∈ C.grade j :=
  (DirectSum.component k ℤ (fun i => C.grade i) j ((gradeEquiv C).symm v)).2

theorem gradeProj_of_mem_same (C : CyclicComplex k p n M) {j : ℤ} {v : M}
    (hv : v ∈ C.grade j) : gradeProj C j v = v := by
  have heq : gradeEquiv C (DirectSum.of (fun i => C.grade i) j ⟨v, hv⟩) = v :=
    DirectSum.coeLinearMap_of C.grade j ⟨v, hv⟩
  have hsymm : (gradeEquiv C).symm v = DirectSum.of (fun i => C.grade i) j ⟨v, hv⟩ := by
    conv_lhs => rw [← heq]
    exact (gradeEquiv C).symm_apply_apply _
  change (((gradeEquiv C).symm v j : C.grade j) : M) = v
  rw [hsymm, DirectSum.of_eq_same]

theorem gradeProj_of_mem_ne (C : CyclicComplex k p n M) {i j : ℤ} {v : M}
    (hv : v ∈ C.grade i) (hne : i ≠ j) : gradeProj C j v = 0 := by
  have heq : gradeEquiv C (DirectSum.of (fun r => C.grade r) i ⟨v, hv⟩) = v :=
    DirectSum.coeLinearMap_of C.grade i ⟨v, hv⟩
  have hsymm : (gradeEquiv C).symm v = DirectSum.of (fun r => C.grade r) i ⟨v, hv⟩ := by
    conv_lhs => rw [← heq]
    exact (gradeEquiv C).symm_apply_apply _
  change (((gradeEquiv C).symm v j : C.grade j) : M) = 0
  rw [hsymm, DirectSum.of_eq_of_ne i j _ hne.symm]; rfl

theorem sum_gradeProj (C : CyclicComplex k p n M) (v : M) :
    ∑ j ∈ C.supp, gradeProj C j v = v := by
  classical
  have h1 : (gradeEquiv C) ((gradeEquiv C).symm v) = v := (gradeEquiv C).apply_symm_apply v
  set x := (gradeEquiv C).symm v
  have hx_supp : x.support ⊆ C.supp := by
    intro j hj
    by_contra hnot
    have hbot : C.grade j = ⊥ := C.grade_eq_bot j hnot
    have hxj : x j = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot k).mp (hbot ▸ (x j).2)
    exact (DFinsupp.mem_support_iff.mp hj) hxj
  have hsum_x : ∑ j ∈ C.supp, DirectSum.of (fun i => C.grade i) j (x j) = x := by
    rw [← Finset.sum_subset hx_supp]
    · exact DirectSum.sum_support_of x
    · intro j _ hnot
      have h0 : x j = 0 := by simpa [DFinsupp.mem_support_iff] using hnot
      rw [h0, map_zero]
  have hmap := congrArg (gradeEquiv C) hsum_x
  rw [map_sum, h1] at hmap
  conv_rhs => rw [← hmap]
  apply Finset.sum_congr rfl
  intro j _
  exact (DirectSum.coeLinearMap_of C.grade j (x j)).symm

theorem gradeProj_comm_of_grade (C : CyclicComplex k p n M) (f : Module.End k M)
    (hf : ∀ i v, v ∈ C.grade i → f v ∈ C.grade i) (j : ℤ) (v : M) :
    gradeProj C j (f v) = f (gradeProj C j v) := by
  conv_lhs => rw [← sum_gradeProj C v, map_sum, map_sum]
  by_cases hjs : j ∈ C.supp
  · rw [Finset.sum_eq_single j]
    · exact gradeProj_of_mem_same C (hf j _ (gradeProj_mem C j v))
    · intro i _ hij
      exact gradeProj_of_mem_ne C (hf i _ (gradeProj_mem C i v)) hij
    · intro hnot; exact absurd hjs hnot
  · have hbot : C.grade j = ⊥ := C.grade_eq_bot j hjs
    have h0 : gradeProj C j v = 0 := by
      have hm := gradeProj_mem C j v; rw [hbot] at hm; exact hm
    rw [h0, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun h => hjs (h ▸ hi)
    exact gradeProj_of_mem_ne C (hf i _ (gradeProj_mem C i v)) hij

theorem gradeProj_d (C : CyclicComplex k p n M) (j : ℤ) (v : M) :
    gradeProj C j (C.d v) = C.d (gradeProj C (j - n) v) := by
  conv_lhs => rw [← sum_gradeProj C v, map_sum, map_sum]
  by_cases hjs : j - n ∈ C.supp
  · rw [Finset.sum_eq_single (j - n)]
    · have hdg : C.d (gradeProj C (j - n) v) ∈ C.grade j := by
        simpa [sub_add_cancel] using C.d_grade (j - n) _ (gradeProj_mem C (j - n) v)
      exact gradeProj_of_mem_same C hdg
    · intro i _ hij
      have hne : i + n ≠ j := by omega
      exact gradeProj_of_mem_ne C (C.d_grade i _ (gradeProj_mem C i v)) hne
    · intro hnot; exact absurd hjs hnot
  · have hbot : C.grade (j - n) = ⊥ := C.grade_eq_bot (j - n) hjs
    have h0 : gradeProj C (j - n) v = 0 := by
      have hm := gradeProj_mem C (j - n) v; rw [hbot] at hm; exact hm
    rw [h0, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i + n ≠ j := by
      intro heq
      apply hjs
      have : i = j - n := by omega
      rwa [← this]
    exact gradeProj_of_mem_ne C (C.d_grade i _ (gradeProj_mem C i v)) hne

def IsGradedSubmodule (C : CyclicComplex k p n M) (W : Submodule k M) : Prop :=
  ∀ j v, v ∈ W → gradeProj C j v ∈ W

theorem isGraded_top (C : CyclicComplex k p n M) :
    IsGradedSubmodule C (⊤ : Submodule k M) :=
  fun _ _ _ => trivial

theorem isGraded_of_ker_grade_preserving (C : CyclicComplex k p n M)
    (f : Module.End k M) (hf : ∀ i v, v ∈ C.grade i → f v ∈ C.grade i) :
    IsGradedSubmodule C (LinearMap.ker f) := by
  intro j v hv
  change f (gradeProj C j v) = 0
  rw [← gradeProj_comm_of_grade C f hf j v]
  have hv0 : f v = 0 := hv
  rw [hv0, map_zero]

theorem isGraded_of_range_grade_preserving (C : CyclicComplex k p n M)
    (f : Module.End k M) (hf : ∀ i v, v ∈ C.grade i → f v ∈ C.grade i) :
    IsGradedSubmodule C (LinearMap.range f) := by
  rintro j _ ⟨v, rfl⟩
  rw [gradeProj_comm_of_grade C f hf j v]
  exact ⟨gradeProj C j v, rfl⟩

theorem isGraded_map_of_grade_preserving (C : CyclicComplex k p n M)
    {W : Submodule k M} (hW : IsGradedSubmodule C W)
    (f : Module.End k M) (hf : ∀ i v, v ∈ C.grade i → f v ∈ C.grade i) :
    IsGradedSubmodule C (W.map f) := by
  rintro j _ ⟨v, hv, rfl⟩
  rw [gradeProj_comm_of_grade C f hf j v]
  exact ⟨gradeProj C j v, hW j v hv, rfl⟩

end GradeProj

/-! ### Part 1: Corollary 7.4 (`au:shifted:degree`) -/

section ShiftedDegree

variable {k : Type*} [Field k] {p : ℕ} {n : ℤ} {M : Type*} [AddCommGroup M] [Module k M]

theorem cyclicNormOp_raises_filtration (C : CyclicComplex k p n M)
    (H : Module.End k M) (hH : ∀ j v, v ∈ C.grade j → H v ∈ C.grade j)
    {d : ℤ} (hXd : ∀ v ∈ C.grade d, (C.X ^ (p - 1)) v = 0)
    (j : ℕ) {w : M} (hw : w ∈ C.grade d) :
    ∃ u ∈ C.grade d, cyclicNormOp C.X H p ((C.X ^ j) w) = (C.X ^ (j + 1)) u := by
  unfold cyclicNormOp
  rw [LinearMap.sum_apply]
  suffices h : ∀ s : Finset ℕ, s ⊆ Finset.range p →
      ∃ u ∈ C.grade d,
        ∑ i ∈ s, (C.X ^ i * H * C.X ^ (p - 1 - i)) ((C.X ^ j) w) = (C.X ^ (j + 1)) u from
    h (Finset.range p) (Finset.Subset.refl _)
  intro s
  classical
  induction s using Finset.induction with
  | empty => intro _; exact ⟨0, Submodule.zero_mem _, by simp⟩
  | @insert i s hi ih =>
    intro hsub
    have hip : i < p := Finset.mem_range.mp (hsub (Finset.mem_insert_self i s))
    obtain ⟨u, hu, hsum⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert hi, hsum]
    by_cases hij : i ≤ j
    · have hexp : p - 1 - i + j = (j - i) + (p - 1) := by omega
      have hzero : (C.X ^ i * H * C.X ^ (p - 1 - i)) ((C.X ^ j) w) = 0 := by
        simp only [mul_apply_eq_comp]
        have h1 : (C.X ^ (p - 1 - i)) ((C.X ^ j) w) = (C.X ^ (p - 1 - i + j)) w := by
          rw [pow_add, mul_apply_eq_comp]
        rw [h1, hexp, pow_add, mul_apply_eq_comp, hXd w hw, map_zero, map_zero, map_zero]
      exact ⟨u, hu, by rw [hzero, zero_add]⟩
    · let u1 : M := (C.X ^ (i - (j + 1))) (H ((C.X ^ (p - 1 - i)) ((C.X ^ j) w)))
      have hu1 : u1 ∈ C.grade d := by
        apply pow_mem_of_maps (C.X_grade d)
        apply hH d
        apply pow_mem_of_maps (C.X_grade d)
        exact pow_mem_of_maps (C.X_grade d) j hw
      have hterm : (C.X ^ i * H * C.X ^ (p - 1 - i)) ((C.X ^ j) w) = (C.X ^ (j + 1)) u1 := by
        simp only [mul_apply_eq_comp, u1]
        have hpow : C.X ^ i = C.X ^ (j + 1) * C.X ^ (i - (j + 1)) := by
          rw [← pow_add, show (j + 1) + (i - (j + 1)) = i by omega]
        rw [hpow, mul_apply_eq_comp]
      exact ⟨u1 + u, Submodule.add_mem _ hu1 hu, by rw [hterm, map_add]⟩

theorem cyclicNormOp_pow_eq_zero_on_grade (C : CyclicComplex k p n M)
    (H : Module.End k M) (hH : ∀ j v, v ∈ C.grade j → H v ∈ C.grade j)
    {d : ℤ} (hXd : ∀ v ∈ C.grade d, (C.X ^ (p - 1)) v = 0) :
    ∀ v ∈ C.grade d, (cyclicNormOp C.X H p ^ (p - 1)) v = 0 := by
  have him : ∀ m : ℕ, ∀ v ∈ C.grade d,
      ∃ w ∈ C.grade d, (cyclicNormOp C.X H p ^ m) v = (C.X ^ m) w := by
    intro m
    induction m with
    | zero => intro v hv; exact ⟨v, hv, by simp⟩
    | succ m ih =>
      intro v hv
      obtain ⟨w, hw, hwm⟩ := ih v hv
      rw [pow_succ', mul_apply_eq_comp, hwm]
      exact cyclicNormOp_raises_filtration C H hH hXd m hw
  intro v hv
  obtain ⟨w, hw, hwm⟩ := him (p - 1) v hv
  rw [hwm, hXd w hw]

/-- **Corollary 7.4 (`au:shifted:degree`)**:
Under the cyclic norm homotopy identity `B d + d B = c · 1 + N_X(H)` with `c ≠ 0`,
if `X^{p-1}` vanishes on `M^j`, then `(M, d)` is exact at degree `j`. -/
theorem exactAt_of_norm_vanishes (C : CyclicComplex k p n M)
    (hd : NormHomotopyData C) {j : ℤ}
    (hXj : ∀ v ∈ C.grade j, (C.X ^ (p - 1)) v = 0) :
    C.IsExactAt j := by
  set S : Module.End k M := hd.B * C.d + C.d * hd.B
  set T : Module.End k M := cyclicNormOp C.X hd.H p
  have hS_eq : S = hd.c • (1 : Module.End k M) + T := hd.homotopy_eq
  have hS_comm_d : S * C.d = C.d * S := by
    calc
      S * C.d = hd.B * (C.d * C.d) + C.d * hd.B * C.d := by
        simp only [S, add_mul, mul_assoc]
      _ = C.d * hd.B * C.d := by rw [C.d_sq, mul_zero, zero_add]
      _ = C.d * (hd.B * C.d) + (C.d * C.d) * hd.B := by
        rw [C.d_sq, zero_mul, add_zero, mul_assoc]
      _ = C.d * S := by simp only [S, mul_add, mul_assoc]
  have hT_comm_d : T * C.d = C.d * T := by
    have h1 : (hd.c • (1 : Module.End k M) + T) * C.d =
        C.d * (hd.c • (1 : Module.End k M) + T) := by
      rw [← hS_eq]; exact hS_comm_d
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one] at h1
    exact add_left_cancel h1
  have hT_grade : ∀ v ∈ C.grade j, T v ∈ C.grade j := by
    intro v hv
    unfold T cyclicNormOp
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    simp only [mul_apply_eq_comp]
    exact pow_mem_of_maps (C.X_grade j) i (hd.H_grade j _ (pow_mem_of_maps (C.X_grade j) _ hv))
  have hT_cycles : ∀ v ∈ C.cyclesIn j, T v ∈ C.cyclesIn j := by
    intro v hv
    have hker : C.d v = 0 := hv.1
    refine ⟨?_, hT_grade v hv.2⟩
    change C.d (T v) = 0
    have hc := LinearMap.congr_fun hT_comm_d v
    simp only [mul_apply_eq_comp] at hc
    rw [← hc, hker, map_zero]
  have hT_nilp : ∀ v ∈ C.cyclesIn j, (T ^ (p - 1)) v = 0 :=
    fun v hv => cyclicNormOp_pow_eq_zero_on_grade C hd.H hd.H_grade hXj v hv.2
  intro z hz
  let w : M := nilpShiftInv hd.c T (p - 1) z
  have hw_cyc : w ∈ C.cyclesIn j := nilpShiftInv_mem hT_cycles (p - 1) hz
  have hSw : S w = z := by
    rw [hS_eq]
    exact mul_nilpShiftInv_apply hd.hc hT_cycles hT_nilp hz
  have hdw : C.d w = 0 := hw_cyc.1
  have hBw : C.d (hd.B w) = z := by
    have h1 : S w = hd.B (C.d w) + C.d (hd.B w) := rfl
    rw [hSw, hdw, map_zero, zero_add] at h1
    exact h1.symm
  exact ⟨⟨hd.B w, hBw⟩, hz.2⟩

end ShiftedDegree

/-! ### Part 2: Proposition 7.5 (`au:block:main`) -/

section BlockMain

variable {k : Type*} [Field k] {p : ℕ} {n : ℤ} {M : Type*} [AddCommGroup M] [Module k M]

noncomputable def subCycles (C : CyclicComplex k p n M) (W : Submodule k M) (j : ℤ) :
    Submodule k M :=
  LinearMap.ker C.d ⊓ W ⊓ C.grade j

noncomputable def subBoundaries (C : CyclicComplex k p n M) (W : Submodule k M) (j : ℤ) :
    Submodule k M :=
  W.map C.d ⊓ C.grade j

noncomputable def subHomDim (C : CyclicComplex k p n M) (W : Submodule k M) (j : ℤ) : ℕ :=
  Module.finrank k (subCycles C W j) - Module.finrank k (subBoundaries C W j)

theorem subBoundaries_le_subCycles (C : CyclicComplex k p n M)
    {W : Submodule k M} (hWd : W.map C.d ≤ W) (j : ℤ) :
    subBoundaries C W j ≤ subCycles C W j := by
  rintro x ⟨hxmap, hxgr⟩
  refine ⟨⟨?_, hWd hxmap⟩, hxgr⟩
  rcases hxmap with ⟨y, _, rfl⟩
  change C.d (C.d y) = 0
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun C.d_sq y

theorem mem_subBoundaries_iff (C : CyclicComplex k p n M)
    {W : Submodule k M} (hW : IsGradedSubmodule C W) (j : ℤ) (x : M) :
    x ∈ subBoundaries C W j ↔ ∃ w ∈ W ⊓ C.grade (j - n), C.d w = x := by
  constructor
  · rintro ⟨⟨v, hvW, rfl⟩, hgr⟩
    refine ⟨gradeProj C (j - n) v, ⟨hW (j - n) v hvW, gradeProj_mem C (j - n) v⟩, ?_⟩
    rw [← gradeProj_d C j v, gradeProj_of_mem_same C hgr]
  · rintro ⟨w, ⟨hwW, hwgr⟩, rfl⟩
    exact ⟨⟨w, hwW, rfl⟩, by simpa [sub_add_cancel] using C.d_grade (j - n) w hwgr⟩

theorem subHomDim_le_of_exact_seq [Module.Finite k M]
    (C : CyclicComplex k p n M)
    {W₀ W₁ Q : Submodule k M}
    (hW₀g : IsGradedSubmodule C W₀) (hW₁g : IsGradedSubmodule C W₁) (hQg : IsGradedSubmodule C Q)
    (_hW₀d : W₀.map C.d ≤ W₀) (hW₁d : W₁.map C.d ≤ W₁) (hQd : Q.map C.d ≤ Q)
    (hW₁₀ : W₁ ≤ W₀)
    (f : Module.End k M) (hf_comm : f * C.d = C.d * f)
    (hf_grade : ∀ i v, v ∈ C.grade i → f v ∈ C.grade i)
    (hf_surj : ∀ i, (W₀ ⊓ C.grade i).map f = Q ⊓ C.grade i)
    (hf_ker : ∀ i, LinearMap.ker f ⊓ (W₀ ⊓ C.grade i) = W₁ ⊓ C.grade i)
    (j : ℤ) :
    subHomDim C W₀ j ≤ subHomDim C W₁ j + subHomDim C Q j := by
  set C₀ := subCycles C W₀ j
  set B₀ := subBoundaries C W₀ j
  set C₁ := subCycles C W₁ j
  set B₁ := subBoundaries C W₁ j
  set CQ := subCycles C Q j
  set BQ := subBoundaries C Q j
  have hrn : ∀ S : Submodule k M,
      Module.finrank k S = Module.finrank k (S ⊓ LinearMap.ker f : Submodule k M) +
        Module.finrank k (S.map f) := by
    intro S
    have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
    have hrange : LinearMap.range (f.domRestrict S) = S.map f := by
      ext x; simp [Submodule.mem_map]
    have hker_eq : Module.finrank k (LinearMap.ker (f.domRestrict S)) =
        Module.finrank k (S ⊓ LinearMap.ker f : Submodule k M) := by
      let e : LinearMap.ker (f.domRestrict S) ≃ₗ[k] (S ⊓ LinearMap.ker f : Submodule k M) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    rw [hrange, hker_eq] at h1
    omega
  have hC_ker : C₀ ⊓ LinearMap.ker f = C₁ := by
    ext x
    simp only [C₀, C₁, subCycles, Submodule.mem_inf]
    have hk := SetLike.ext_iff.mp (hf_ker j) x
    simp only [Submodule.mem_inf] at hk
    tauto
  have hC_map : C₀.map f ≤ CQ := by
    rintro _ ⟨x, ⟨⟨hxker, hxW₀⟩, hxgr⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hf_grade j x hxgr⟩
    · change C.d (f x) = 0
      have hx0 : C.d x = 0 := hxker
      have hc := LinearMap.congr_fun hf_comm x
      simp only [mul_apply_eq_comp] at hc
      rw [← hc, hx0, map_zero]
    · have hm : f x ∈ (W₀ ⊓ C.grade j).map f := ⟨x, ⟨hxW₀, hxgr⟩, rfl⟩
      rw [hf_surj j] at hm
      exact hm.1
  have hB_ker : B₁ ≤ B₀ ⊓ LinearMap.ker f := by
    intro x hx
    have hx' : x ∈ subBoundaries C W₁ j := hx
    rw [mem_subBoundaries_iff C hW₁g] at hx'
    obtain ⟨w, ⟨hwW₁, hwgr⟩, rfl⟩ := hx'
    refine ⟨?_, ?_⟩
    · exact (mem_subBoundaries_iff C hW₀g j (C.d w)).mpr ⟨w, ⟨hW₁₀ hwW₁, hwgr⟩, rfl⟩
    · have hwk : f w = 0 :=
        ((SetLike.ext_iff.mp (hf_ker (j - n)) w).mpr
          (show w ∈ W₁ ⊓ C.grade (j - n) from ⟨hwW₁, hwgr⟩)).1
      change f (C.d w) = 0
      have hc := LinearMap.congr_fun hf_comm w
      simp only [mul_apply_eq_comp] at hc
      rw [hc, hwk, map_zero]
  have hB_map : B₀.map f = BQ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ subBoundaries C W₀ j := hy
      rw [mem_subBoundaries_iff C hW₀g] at hy'
      obtain ⟨w, ⟨hwW₀, hwgr⟩, rfl⟩ := hy'
      change f (C.d w) ∈ subBoundaries C Q j
      rw [mem_subBoundaries_iff C hQg]
      have hfw : f w ∈ Q ⊓ C.grade (j - n) := by
        rw [← hf_surj (j - n)]
        exact ⟨w, ⟨hwW₀, hwgr⟩, rfl⟩
      refine ⟨f w, hfw, ?_⟩
      have hc := LinearMap.congr_fun hf_comm w
      simp only [mul_apply_eq_comp] at hc
      exact hc.symm
    · intro hx
      rw [mem_subBoundaries_iff C hQg] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [← hf_surj (j - n)] at hq
      obtain ⟨w, ⟨hwW₀, hwgr⟩, rfl⟩ := hq
      refine ⟨C.d w, ?_, ?_⟩
      · exact (mem_subBoundaries_iff C hW₀g j (C.d w)).mpr ⟨w, ⟨hwW₀, hwgr⟩, rfl⟩
      · have hc := LinearMap.congr_fun hf_comm w
        simp only [mul_apply_eq_comp] at hc
        exact hc
  have hC₀ := hrn C₀
  rw [hC_ker] at hC₀
  have hB₀ := hrn B₀
  rw [hB_map] at hB₀
  have hle_Cmap : Module.finrank k (C₀.map f) ≤ Module.finrank k CQ :=
    Submodule.finrank_mono hC_map
  have hle_Bker : Module.finrank k B₁ ≤ Module.finrank k (B₀ ⊓ LinearMap.ker f : Submodule k M) :=
    Submodule.finrank_mono hB_ker
  have hB₁C₁ : Module.finrank k B₁ ≤ Module.finrank k C₁ :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hW₁d j)
  have hBQCQ : Module.finrank k BQ ≤ Module.finrank k CQ :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hQd j)
  change Module.finrank k C₀ - Module.finrank k B₀ ≤
    (Module.finrank k C₁ - Module.finrank k B₁) + (Module.finrank k CQ - Module.finrank k BQ)
  omega

theorem subHomDim_top_eq_add [Module.Finite k M]
    (C : CyclicComplex k p n M)
    {U F : Submodule k M} (hcompl : IsCompl U F)
    (hUg : IsGradedSubmodule C U) (hFg : IsGradedSubmodule C F)
    (hUd : U.map C.d ≤ U) (hFd : F.map C.d ≤ F) (j : ℤ) :
    C.homologyDim j = subHomDim C U j + subHomDim C F j := by
  have htop_C : C.cyclesIn j = subCycles C U j ⊔ subCycles C F j := by
    apply le_antisymm
    · intro x ⟨hxker, hxgr⟩
      have hxUF : x ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hxUF
      obtain ⟨u, huU, v, hvF, rfl⟩ := hxUF
      have hsum_j : gradeProj C j u + gradeProj C j v = u + v := by
        rw [← map_add, gradeProj_of_mem_same C hxgr]
      have hdu_dv : C.d (gradeProj C j u) + C.d (gradeProj C j v) = 0 := by
        rw [← map_add, hsum_j]; exact hxker
      have hduU : C.d (gradeProj C j u) ∈ U := hUd ⟨_, hUg j u huU, rfl⟩
      have hdvF : C.d (gradeProj C j v) ∈ F := hFd ⟨_, hFg j v hvF, rfl⟩
      have hdu0 : C.d (gradeProj C j u) = 0 := by
        have hmemF : C.d (gradeProj C j u) ∈ F := by
          rw [eq_neg_of_add_eq_zero_left hdu_dv]; exact Submodule.neg_mem F hdvF
        exact Submodule.disjoint_def.mp hcompl.disjoint _ hduU hmemF
      have hdv0 : C.d (gradeProj C j v) = 0 := by
        rw [hdu0, zero_add] at hdu_dv; exact hdu_dv
      rw [← hsum_j]
      exact Submodule.add_mem_sup
        ⟨⟨hdu0, hUg j u huU⟩, gradeProj_mem C j u⟩
        ⟨⟨hdv0, hFg j v hvF⟩, gradeProj_mem C j v⟩
    · refine sup_le ?_ ?_
      · intro x ⟨⟨hk, _⟩, hg⟩; exact ⟨hk, hg⟩
      · intro x ⟨⟨hk, _⟩, hg⟩; exact ⟨hk, hg⟩
  have hdisj_C : Disjoint (subCycles C U j) (subCycles C F j) := by
    rw [Submodule.disjoint_def]
    intro x hxU hxF
    exact Submodule.disjoint_def.mp hcompl.disjoint x hxU.1.2 hxF.1.2
  have htop_B : C.boundariesIn j = subBoundaries C U j ⊔ subBoundaries C F j := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ subBoundaries C ⊤ j := by
        rcases hx with ⟨⟨v, rfl⟩, hgr⟩
        exact ⟨⟨v, trivial, rfl⟩, hgr⟩
      rw [mem_subBoundaries_iff C (isGraded_top C)] at hx'
      obtain ⟨y, ⟨_, hygr⟩, rfl⟩ := hx'
      have hyUF : y ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hyUF
      obtain ⟨u, huU, w, hwF, rfl⟩ := hyUF
      have hsum : gradeProj C (j - n) u + gradeProj C (j - n) w = u + w := by
        rw [← map_add, gradeProj_of_mem_same C hygr]
      rw [← hsum, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [mem_subBoundaries_iff C hUg]
        exact ⟨gradeProj C (j - n) u, ⟨hUg (j - n) u huU, gradeProj_mem C (j - n) u⟩, rfl⟩
      · rw [mem_subBoundaries_iff C hFg]
        exact ⟨gradeProj C (j - n) w, ⟨hFg (j - n) w hwF, gradeProj_mem C (j - n) w⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro x ⟨⟨v, _, rfl⟩, hg⟩; exact ⟨⟨v, rfl⟩, hg⟩
      · rintro x ⟨⟨v, _, rfl⟩, hg⟩; exact ⟨⟨v, rfl⟩, hg⟩
  have hdisj_B : Disjoint (subBoundaries C U j) (subBoundaries C F j) := by
    rw [Submodule.disjoint_def]
    intro x hxU hxF
    exact Submodule.disjoint_def.mp hcompl.disjoint x (hUd hxU.1) (hFd hxF.1)
  have hfinC : Module.finrank k (C.cyclesIn j) =
      Module.finrank k (subCycles C U j) + Module.finrank k (subCycles C F j) := by
    rw [htop_C]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (subCycles C U j) (subCycles C F j)
    rw [hdisj_C.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hfinB : Module.finrank k (C.boundariesIn j) =
      Module.finrank k (subBoundaries C U j) + Module.finrank k (subBoundaries C F j) := by
    rw [htop_B]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (subBoundaries C U j) (subBoundaries C F j)
    rw [hdisj_B.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hBU : Module.finrank k (subBoundaries C U j) ≤ Module.finrank k (subCycles C U j) :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hUd j)
  have hBF : Module.finrank k (subBoundaries C F j) ≤ Module.finrank k (subCycles C F j) :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hFd j)
  unfold CyclicComplex.homologyDim subHomDim
  omega

theorem normHomologyDim_eq_add [Module.Finite k M]
    (C : CyclicComplex k p n M)
    {U F : Submodule k M} (hcompl : IsCompl U F)
    (hUg : IsGradedSubmodule C U) (hFg : IsGradedSubmodule C F)
    (hUX : ∀ v ∈ U, C.X v ∈ U) (hFX : ∀ v ∈ F, C.X v ∈ F)
    (hUd : U.map C.d ≤ U) (hFd : F.map C.d ≤ F) (j : ℤ) :
    C.normHomologyDim j =
      subHomDim C (U.map (C.X ^ (p - 1))) j + subHomDim C (F.map (C.X ^ (p - 1))) j := by
  set UN := U.map (C.X ^ (p - 1))
  set FN := F.map (C.X ^ (p - 1))
  have hUN_le : UN ≤ U := by
    rintro _ ⟨u, hu, rfl⟩; exact pow_mem_of_maps hUX (p - 1) hu
  have hFN_le : FN ≤ F := by
    rintro _ ⟨v, hv, rfl⟩; exact pow_mem_of_maps hFX (p - 1) hv
  have hUN_d : UN.map C.d ≤ UN := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨C.d u, hUd ⟨u, hu, rfl⟩, pow_apply_comm C.X_comm_d (p - 1) u⟩
  have hFN_d : FN.map C.d ≤ FN := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨C.d v, hFd ⟨v, hv, rfl⟩, pow_apply_comm C.X_comm_d (p - 1) v⟩
  have hnorm_sup : C.normImage = UN ⊔ FN := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hvUF
      obtain ⟨u, hu, w, hw, rfl⟩ := hvUF
      rw [map_add]
      exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
      · rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hXp_gr : ∀ i v, v ∈ C.grade i → (C.X ^ (p - 1)) v ∈ C.grade i :=
    fun i _ hv => pow_mem_of_maps (C.X_grade i) (p - 1) hv
  have hUN_g : IsGradedSubmodule C UN := isGraded_map_of_grade_preserving C hUg _ hXp_gr
  have hFN_g : IsGradedSubmodule C FN := isGraded_map_of_grade_preserving C hFg _ hXp_gr
  have hnorm_g : IsGradedSubmodule C C.normImage :=
    isGraded_of_range_grade_preserving C (C.X ^ (p - 1)) hXp_gr
  have hC_sup : C.normCyclesIn j = subCycles C UN j ⊔ subCycles C FN j := by
    apply le_antisymm
    · intro x ⟨⟨hxker, hxN⟩, hxgr⟩
      have hxN' : x ∈ UN ⊔ FN := by rwa [← hnorm_sup]
      rw [Submodule.mem_sup] at hxN'
      obtain ⟨u, hu, w, hw, rfl⟩ := hxN'
      have hsum : gradeProj C j u + gradeProj C j w = u + w := by
        rw [← map_add, gradeProj_of_mem_same C hxgr]
      have hdu_dw : C.d (gradeProj C j u) + C.d (gradeProj C j w) = 0 := by
        rw [← map_add, hsum]; exact hxker
      have hduU : C.d (gradeProj C j u) ∈ U := hUN_le (hUN_d ⟨_, hUN_g j u hu, rfl⟩)
      have hdwF : C.d (gradeProj C j w) ∈ F := hFN_le (hFN_d ⟨_, hFN_g j w hw, rfl⟩)
      have hdu0 : C.d (gradeProj C j u) = 0 := by
        have hmemF : C.d (gradeProj C j u) ∈ F := by
          rw [eq_neg_of_add_eq_zero_left hdu_dw]; exact Submodule.neg_mem F hdwF
        exact Submodule.disjoint_def.mp hcompl.disjoint _ hduU hmemF
      have hdw0 : C.d (gradeProj C j w) = 0 := by
        rw [hdu0, zero_add] at hdu_dw; exact hdu_dw
      rw [← hsum]
      exact Submodule.add_mem_sup
        ⟨⟨hdu0, hUN_g j u hu⟩, gradeProj_mem C j u⟩
        ⟨⟨hdw0, hFN_g j w hw⟩, gradeProj_mem C j w⟩
    · refine sup_le ?_ ?_
      · intro x ⟨⟨hk, hu⟩, hg⟩; exact ⟨⟨hk, by rw [hnorm_sup]; exact Submodule.mem_sup_left hu⟩, hg⟩
      · intro x ⟨⟨hk, hw⟩, hg⟩; exact ⟨⟨hk, by rw [hnorm_sup]; exact Submodule.mem_sup_right hw⟩, hg⟩
  have hB_sup : C.normBoundariesIn j = subBoundaries C UN j ⊔ subBoundaries C FN j := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ subBoundaries C C.normImage j := hx
      rw [mem_subBoundaries_iff C hnorm_g] at hx'
      obtain ⟨y, ⟨hyN, hygr⟩, rfl⟩ := hx'
      have hyN' : y ∈ UN ⊔ FN := by rwa [← hnorm_sup]
      rw [Submodule.mem_sup] at hyN'
      obtain ⟨u, hu, w, hw, rfl⟩ := hyN'
      have hsum : gradeProj C (j - n) u + gradeProj C (j - n) w = u + w := by
        rw [← map_add, gradeProj_of_mem_same C hygr]
      rw [← hsum, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [mem_subBoundaries_iff C hUN_g]
        exact ⟨gradeProj C (j - n) u, ⟨hUN_g (j - n) u hu, gradeProj_mem C (j - n) u⟩, rfl⟩
      · rw [mem_subBoundaries_iff C hFN_g]
        exact ⟨gradeProj C (j - n) w, ⟨hFN_g (j - n) w hw, gradeProj_mem C (j - n) w⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro x ⟨⟨v, hv, rfl⟩, hg⟩
        exact ⟨⟨v, by rw [hnorm_sup]; exact Submodule.mem_sup_left hv, rfl⟩, hg⟩
      · rintro x ⟨⟨v, hv, rfl⟩, hg⟩
        exact ⟨⟨v, by rw [hnorm_sup]; exact Submodule.mem_sup_right hv, rfl⟩, hg⟩
  have hdisj_C : Disjoint (subCycles C UN j) (subCycles C FN j) := by
    rw [Submodule.disjoint_def]
    intro x hxU hxF
    exact Submodule.disjoint_def.mp hcompl.disjoint x (hUN_le hxU.1.2) (hFN_le hxF.1.2)
  have hdisj_B : Disjoint (subBoundaries C UN j) (subBoundaries C FN j) := by
    rw [Submodule.disjoint_def]
    intro x hxU hxF
    exact Submodule.disjoint_def.mp hcompl.disjoint x (hUN_le (hUN_d hxU.1)) (hFN_le (hFN_d hxF.1))
  have hfinC : Module.finrank k (C.normCyclesIn j) =
      Module.finrank k (subCycles C UN j) + Module.finrank k (subCycles C FN j) := by
    rw [hC_sup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (subCycles C UN j) (subCycles C FN j)
    rw [hdisj_C.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hfinB : Module.finrank k (C.normBoundariesIn j) =
      Module.finrank k (subBoundaries C UN j) + Module.finrank k (subBoundaries C FN j) := by
    rw [hB_sup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (subBoundaries C UN j) (subBoundaries C FN j)
    rw [hdisj_B.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hBU : Module.finrank k (subBoundaries C UN j) ≤ Module.finrank k (subCycles C UN j) :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hUN_d j)
  have hBF : Module.finrank k (subBoundaries C FN j) ≤ Module.finrank k (subCycles C FN j) :=
    Submodule.finrank_mono (subBoundaries_le_subCycles C hFN_d j)
  unfold CyclicComplex.normHomologyDim subHomDim
  omega

theorem fitting_F_ker_eq_range [Module.Finite k M]
    (C : CyclicComplex k p n M) (hd : NormHomotopyData C)
    (_hp : 2 ≤ p) :
    let S : Module.End k M := hd.B * C.d + C.d * hd.B
    let F : Submodule k M := LinearMap.ker (S ^ Module.finrank k M)
    ∀ a : ℕ, a ≤ p → ∀ z ∈ F, (C.X ^ a) z = 0 →
      ∃ w ∈ F, (C.X ^ (p - a)) w = z := by
  intro S F a ha z hzF hXa
  set N := Module.finrank k M
  set U : Submodule k M := LinearMap.range (S ^ N)
  have hcompl : IsCompl U F := fitting_isCompl S
  have hS_comm_X : S * C.X = C.X * S := by
    have h1 : hd.B * C.d * C.X = C.X * (hd.B * C.d) := by
      calc hd.B * C.d * C.X = hd.B * (C.d * C.X) := mul_assoc _ _ _
        _ = hd.B * (C.X * C.d) := by rw [C.X_comm_d]
        _ = (hd.B * C.X) * C.d := (mul_assoc _ _ _).symm
        _ = (C.X * hd.B) * C.d := by rw [hd.X_comm_B]
        _ = C.X * (hd.B * C.d) := mul_assoc _ _ _
    have h2 : C.d * hd.B * C.X = C.X * (C.d * hd.B) := by
      calc C.d * hd.B * C.X = C.d * (hd.B * C.X) := mul_assoc _ _ _
        _ = C.d * (C.X * hd.B) := by rw [hd.X_comm_B]
        _ = (C.d * C.X) * hd.B := (mul_assoc _ _ _).symm
        _ = (C.X * C.d) * hd.B := by rw [C.X_comm_d]
        _ = C.X * (C.d * hd.B) := mul_assoc _ _ _
    simp only [S, add_mul, mul_add, h1, h2]
  have hFX : ∀ v ∈ F, C.X v ∈ F := by
    intro v hv
    change (S ^ N) (C.X v) = 0
    have hv0 : (S ^ N) v = 0 := hv
    rw [pow_apply_comm hS_comm_X N v, hv0, map_zero]
  have hUX : ∀ v ∈ U, C.X v ∈ U := by
    rintro _ ⟨v, rfl⟩
    exact ⟨C.X v, pow_apply_comm hS_comm_X N v⟩
  let πF : M →ₗ[k] M := F.subtype.comp (F.projectionOnto U hcompl.symm)
  have hπF_mem : ∀ v, πF v ∈ F := fun v => (F.projectionOnto U hcompl.symm v).2
  have hπF_id : ∀ v ∈ F, πF v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl.symm ⟨v, hv⟩)
  have hπF_U : ∀ v ∈ U, πF v = 0 := fun v hv => by
    simp [πF, Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hv⟩]
  have hπF_comm_X : ∀ v, C.X (πF v) = πF (C.X v) := by
    intro v
    have hvUF : v ∈ F ⊔ U := by rw [hcompl.symm.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hvUF
    obtain ⟨vf, hvf, vu, hvu, rfl⟩ := hvUF
    rw [map_add, hπF_id vf hvf, hπF_U vu hvu, add_zero, map_add, map_add,
      hπF_id (C.X vf) (hFX vf hvf), hπF_U (C.X vu) (hUX vu hvu), add_zero]
  have hπF_comm_Xpow : ∀ m v, (C.X ^ m) (πF v) = πF ((C.X ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hπF_comm_X]
  have hFS : ∀ v ∈ F, S v ∈ F := by
    intro v hv
    change (S ^ N) (S v) = 0
    have hv0 : (S ^ N) v = 0 := hv
    rw [pow_apply_comm (rfl : S * S = S * S) N v, hv0, map_zero]
  have hFS_nilp : ∀ v ∈ F, (S ^ N) v = 0 := fun v hv => hv
  let invF : Module.End k M := nilpShiftInv (-hd.c) S N
  have hinvF_mem : ∀ v ∈ F, invF v ∈ F := fun v hv => nilpShiftInv_mem hFS N hv
  have hinvF_comm_X : ∀ v, invF (C.X v) = C.X (invF v) := by
    intro v
    unfold invF nilpShiftInv
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hsm : ((-(-hd.c)⁻¹) • S) * C.X = C.X * ((-(-hd.c)⁻¹) • S) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hS_comm_X]
    exact pow_apply_comm hsm i v
  have hnorm_eq : cyclicNormOp C.X hd.H p = (-hd.c) • (1 : Module.End k M) + S := by
    rw [neg_smul]
    change cyclicNormOp C.X hd.H p = -(hd.c • (1 : Module.End k M)) + (hd.B * C.d + C.d * hd.B)
    rw [hd.homotopy_eq]
    abel
  let y : M := invF z
  have hNy : cyclicNormOp C.X hd.H p y = z := by
    rw [hnorm_eq]
    exact mul_nilpShiftInv_apply (neg_ne_zero.mpr hd.hc) hFS hFS_nilp hzF
  have hXay : (C.X ^ a) y = 0 := by
    have hcomm : ∀ m, (C.X ^ m) (invF z) = invF ((C.X ^ m) z) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, ← hinvF_comm_X]
    rw [hcomm a, hXa, map_zero]
  let w0 : M := ∑ i ∈ (Finset.range p).filter (fun i => p - a ≤ i),
    (C.X ^ (i - (p - a))) (hd.H ((C.X ^ (p - 1 - i)) y))
  refine ⟨πF w0, hπF_mem w0, ?_⟩
  rw [hπF_comm_Xpow]
  have hXw0 : (C.X ^ (p - a)) w0 = z := by
    rw [← hNy]
    unfold cyclicNormOp
    rw [LinearMap.sum_apply]
    unfold w0
    rw [map_sum]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun i => p - a ≤ i)]
    have hzero_rest : ∑ i ∈ (Finset.range p).filter (fun i => ¬ p - a ≤ i),
        (C.X ^ i * hd.H * C.X ^ (p - 1 - i)) y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hexp : p - 1 - i = (p - 1 - i - a) + a := by omega
      simp only [mul_apply_eq_comp]
      rw [hexp, pow_add, mul_apply_eq_comp, hXay, map_zero, map_zero, map_zero]
    rw [hzero_rest, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [mul_apply_eq_comp]
    have hsplit : (p - a) + (i - (p - a)) = i := by omega
    have hpow : C.X ^ i = C.X ^ (p - a) * C.X ^ (i - (p - a)) := by rw [← pow_add, hsplit]
    rw [hpow, mul_apply_eq_comp]
  rw [hXw0, hπF_id z hzF]

/-- **Proposition 7.5 (`au:block:main`)**:
For a finite-dimensional bounded graded `k[t]/(t^p)`-module complex `(M, X, d)` (`2 ≤ p`, `0 < n`)
satisfying `B d + d B = c · 1 + ∑_{i=0}^{p-1} X^i H X^{p-1-i}` with `c ≠ 0`:
1. For every `j : ℤ`, `dim_k H^j(M, d) ≤ p · dim_k H^j(X^{p-1} M, d)`.
2. `(M, d)` is exact if and only if `(X^{p-1} M, d)` is exact.
3. For every `1 ≤ a < p`, the induced complex on `(ker X ∩ X^{a-1} M) / (ker X ∩ X^a M)`
   is contractible. -/
theorem prop_block_main [Module.Finite k M]
    (C : CyclicComplex k p n M) (hd : NormHomotopyData C)
    (hp : 2 ≤ p) (hn : 0 < n) :
    (∀ j : ℤ, C.homologyDim j ≤ p * C.normHomologyDim j) ∧
    (C.IsExact ↔ C.IsNormExact) ∧
    (∀ a : ℕ, 1 ≤ a → a < p →
      ∃ K : Module.End k M,
        (∀ v ∈ C.blockNum a, K v ∈ C.blockNum a) ∧
        (∀ v ∈ C.blockDen a, K v ∈ C.blockDen a) ∧
        (∀ v ∈ C.blockNum a, (K * C.d + C.d * K) v - v ∈ C.blockDen a)) := by
  set S : Module.End k M := hd.B * C.d + C.d * hd.B
  set N := Module.finrank k M
  set U : Submodule k M := LinearMap.range (S ^ N)
  set F : Submodule k M := LinearMap.ker (S ^ N)
  have hcompl : IsCompl U F := fitting_isCompl S
  have hstab := fitting_stabilizes S
  have hS_comm_X : S * C.X = C.X * S := by
    have h1 : hd.B * C.d * C.X = C.X * (hd.B * C.d) := by
      calc hd.B * C.d * C.X = hd.B * (C.d * C.X) := mul_assoc _ _ _
        _ = hd.B * (C.X * C.d) := by rw [C.X_comm_d]
        _ = (hd.B * C.X) * C.d := (mul_assoc _ _ _).symm
        _ = (C.X * hd.B) * C.d := by rw [hd.X_comm_B]
        _ = C.X * (hd.B * C.d) := mul_assoc _ _ _
    have h2 : C.d * hd.B * C.X = C.X * (C.d * hd.B) := by
      calc C.d * hd.B * C.X = C.d * (hd.B * C.X) := mul_assoc _ _ _
        _ = C.d * (C.X * hd.B) := by rw [hd.X_comm_B]
        _ = (C.d * C.X) * hd.B := (mul_assoc _ _ _).symm
        _ = (C.X * C.d) * hd.B := by rw [C.X_comm_d]
        _ = C.X * (C.d * hd.B) := mul_assoc _ _ _
    simp only [S, add_mul, mul_add, h1, h2]
  have hS_comm_d : S * C.d = C.d * S := by
    calc
      S * C.d = hd.B * (C.d * C.d) + C.d * hd.B * C.d := by simp only [S, add_mul, mul_assoc]
      _ = C.d * hd.B * C.d := by rw [C.d_sq, mul_zero, zero_add]
      _ = C.d * (hd.B * C.d) + (C.d * C.d) * hd.B := by rw [C.d_sq, zero_mul, add_zero, mul_assoc]
      _ = C.d * S := by simp only [S, mul_add, mul_assoc]
  have hS_grade : ∀ j v, v ∈ C.grade j → S v ∈ C.grade j := by
    intro j v hv
    have h1 : hd.B (C.d v) ∈ C.grade j := by
      simpa [add_sub_cancel_right] using hd.B_grade (j + n) (C.d v) (C.d_grade j v hv)
    have h2 : C.d (hd.B v) ∈ C.grade j := by
      simpa [sub_add_cancel] using C.d_grade (j - n) (hd.B v) (hd.B_grade j v hv)
    exact Submodule.add_mem _ h1 h2
  have hUg : IsGradedSubmodule C U :=
    isGraded_of_range_grade_preserving C (S ^ N) (fun j _ hv => pow_mem_of_maps (hS_grade j) N hv)
  have hFg : IsGradedSubmodule C F :=
    isGraded_of_ker_grade_preserving C (S ^ N) (fun j _ hv => pow_mem_of_maps (hS_grade j) N hv)
  have hUX : ∀ v ∈ U, C.X v ∈ U := by
    rintro _ ⟨v, rfl⟩; exact ⟨C.X v, pow_apply_comm hS_comm_X N v⟩
  have hFX : ∀ v ∈ F, C.X v ∈ F := by
    intro v hv; change (S ^ N) (C.X v) = 0; have hv0 : (S ^ N) v = 0 := hv
    rw [pow_apply_comm hS_comm_X N v, hv0, map_zero]
  have hUd : U.map C.d ≤ U := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨C.d v, pow_apply_comm hS_comm_d N v⟩
  have hFd : F.map C.d ≤ F := by
    rintro _ ⟨v, hv, rfl⟩; change (S ^ N) (C.d v) = 0; have hv0 : (S ^ N) v = 0 := hv
    rw [pow_apply_comm hS_comm_d N v, hv0, map_zero]
  let πU : M →ₗ[k] M := U.subtype.comp (U.projectionOnto F hcompl)
  have hπU_mem : ∀ v, πU v ∈ U := fun v => (U.projectionOnto F hcompl v).2
  have hπU_id : ∀ v ∈ U, πU v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩)
  have hπU_F : ∀ v ∈ F, πU v = 0 := fun v hv => by
    simp [πU, Submodule.projectionOnto_apply_right hcompl ⟨v, hv⟩]
  have hπU_comm_X : ∀ v, C.X (πU v) = πU (C.X v) := by
    intro v
    have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hvUF
    obtain ⟨vu, hvu, vf, hvf, rfl⟩ := hvUF
    rw [map_add, hπU_id vu hvu, hπU_F vf hvf, add_zero, map_add, map_add,
      hπU_id (C.X vu) (hUX vu hvu), hπU_F (C.X vf) (hFX vf hvf), add_zero]
  have hπU_comm_d : ∀ v, C.d (πU v) = πU (C.d v) := by
    intro v
    have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hvUF
    obtain ⟨vu, hvu, vf, hvf, rfl⟩ := hvUF
    rw [map_add, hπU_id vu hvu, hπU_F vf hvf, add_zero, map_add, map_add,
      hπU_id (C.d vu) (hUd ⟨vu, hvu, rfl⟩), hπU_F (C.d vf) (hFd ⟨vf, hvf, rfl⟩), add_zero]
  have hUS : ∀ v ∈ U, S v ∈ U := by
    rintro _ ⟨v, rfl⟩; exact ⟨S v, pow_apply_comm (rfl : S * S = S * S) N v⟩
  let SU : Module.End k U := S.restrict hUS
  have hSU_surj : Function.Surjective SU := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range (S ^ (N + 1)) := by rwa [← hstab.2]
    rcases hy' with ⟨v, rfl⟩
    refine ⟨⟨(S ^ N) v, ⟨v, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp [SU, pow_succ', mul_apply_eq_comp]
  have hSU_bij : Function.Bijective SU :=
    ⟨LinearMap.injective_iff_surjective.mpr hSU_surj, hSU_surj⟩
  let eU : U ≃ₗ[k] U := LinearEquiv.ofBijective SU hSU_bij
  let SinvU : Module.End k M :=
    (U.subtype.comp eU.symm.toLinearMap).comp (U.projectionOnto F hcompl)
  have hSinvU_mem : ∀ v, SinvU v ∈ U := fun v => (eU.symm _).2
  have hSinvU_S : ∀ v ∈ U, SinvU (S v) = v := by
    intro v hv
    have h1 : U.projectionOnto F hcompl (S v) = eU ⟨v, hv⟩ := by
      apply Subtype.ext; exact hπU_id (S v) (hUS v hv)
    change (eU.symm (U.projectionOnto F hcompl (S v)) : M) = v
    rw [h1, eU.symm_apply_apply]
  have hS_SinvU : ∀ v ∈ U, S (SinvU v) = v := by
    intro v hv
    have h1 : U.projectionOnto F hcompl v = ⟨v, hv⟩ := by
      apply Subtype.ext; exact hπU_id v hv
    change S (eU.symm (U.projectionOnto F hcompl v) : M) = v
    rw [h1]
    exact congrArg Subtype.val (eU.apply_symm_apply ⟨v, hv⟩)
  have hS_SinvU_all : ∀ v, S (SinvU v) = πU v := by
    intro v
    have hmem : πU v ∈ U := hπU_mem v
    have hSinv_eq : SinvU v = SinvU (πU v) := by
      simp only [SinvU, πU, LinearMap.comp_apply, Submodule.coe_subtype]
      congr 2; apply Subtype.ext; exact (hπU_id (πU v) hmem).symm
    rw [hSinv_eq, hS_SinvU (πU v) hmem]
  have hSinvU_comm_X : ∀ v, C.X (SinvU v) = SinvU (C.X v) := by
    intro v
    have h1 : S (C.X (SinvU v)) = S (SinvU (C.X v)) := by
      have hcomm : S (C.X (SinvU v)) = C.X (S (SinvU v)) := by
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun hS_comm_X (SinvU v)
      rw [hcomm, hS_SinvU_all v, hS_SinvU_all (C.X v), hπU_comm_X]
    have hsub : SU ⟨C.X (SinvU v), hUX _ (hSinvU_mem v)⟩ = SU ⟨SinvU (C.X v), hSinvU_mem (C.X v)⟩ :=
      Subtype.ext h1
    exact congrArg Subtype.val (hSU_bij.1 hsub)
  have hSinvU_comm_d : ∀ v, C.d (SinvU v) = SinvU (C.d v) := by
    intro v
    have h1 : S (C.d (SinvU v)) = S (SinvU (C.d v)) := by
      have hcomm : S (C.d (SinvU v)) = C.d (S (SinvU v)) := by
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun hS_comm_d (SinvU v)
      rw [hcomm, hS_SinvU_all v, hS_SinvU_all (C.d v), hπU_comm_d]
    have hsub : SU ⟨C.d (SinvU v), hUd ⟨_, hSinvU_mem v, rfl⟩⟩ =
        SU ⟨SinvU (C.d v), hSinvU_mem (C.d v)⟩ := Subtype.ext h1
    exact congrArg Subtype.val (hSU_bij.1 hsub)
  let K : Module.End k M := SinvU * hd.B
  have hK_comm_X : K * C.X = C.X * K := by
    ext v
    simp only [K, mul_apply_eq_comp]
    have hBX : hd.B (C.X v) = C.X (hd.B v) := by
      simpa [mul_apply_eq_comp] using (LinearMap.congr_fun hd.X_comm_B v).symm
    rw [hBX, ← hSinvU_comm_X]
  have hK_contr : ∀ v, (K * C.d + C.d * K) v = πU v := by
    intro v
    simp only [K, LinearMap.add_apply, mul_apply_eq_comp]
    rw [hSinvU_comm_d, ← map_add]
    have hSv : hd.B (C.d v) + C.d (hd.B v) = S v := rfl
    rw [hSv]
    have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hvUF
    obtain ⟨vu, hvu, vf, hvf, rfl⟩ := hvUF
    have hFS : S vf ∈ F := by
      change (S ^ N) (S vf) = 0; have hv0 : (S ^ N) vf = 0 := hvf
      rw [pow_apply_comm (rfl : S * S = S * S) N vf, hv0, map_zero]
    have hSinvF : SinvU (S vf) = 0 := by
      simp only [SinvU, LinearMap.comp_apply, Submodule.coe_subtype]
      have h0 : U.projectionOnto F hcompl (S vf) = 0 :=
        Submodule.projectionOnto_apply_right hcompl ⟨S vf, hFS⟩
      rw [h0, map_zero]; rfl
    rw [map_add, map_add, map_add, hSinvU_S vu hvu, hSinvF, add_zero,
      hπU_id vu hvu, hπU_F vf hvf, add_zero]
  have hU_exact : ∀ j, subHomDim C U j = 0 := by
    intro j
    have hle : subCycles C U j ≤ subBoundaries C U j := by
      intro v ⟨⟨hvker, hvU⟩, hvgr⟩
      have h1 := hK_contr v
      simp only [LinearMap.add_apply, mul_apply_eq_comp] at h1
      have hv0 : C.d v = 0 := hvker
      rw [hv0, map_zero, zero_add, hπU_id v hvU] at h1
      exact ⟨⟨K v, hSinvU_mem (hd.B v), h1⟩, hvgr⟩
    have hfin := Submodule.finrank_mono hle
    unfold subHomDim; omega
  have hUN_exact : ∀ j, subHomDim C (U.map (C.X ^ (p - 1))) j = 0 := by
    intro j
    have hle : subCycles C (U.map (C.X ^ (p - 1))) j ≤
        subBoundaries C (U.map (C.X ^ (p - 1))) j := by
      rintro v ⟨⟨hvker, ⟨u, huU, rfl⟩⟩, hvgr⟩
      have h1 := hK_contr ((C.X ^ (p - 1)) u)
      simp only [LinearMap.add_apply, mul_apply_eq_comp] at h1
      have hv0 : C.d ((C.X ^ (p - 1)) u) = 0 := hvker
      rw [hv0, map_zero, zero_add, hπU_id _ (pow_mem_of_maps hUX (p - 1) huU)] at h1
      have hKX : K ((C.X ^ (p - 1)) u) = (C.X ^ (p - 1)) (K u) :=
        (pow_apply_comm hK_comm_X.symm (p - 1) u).symm
      rw [hKX] at h1
      exact ⟨⟨(C.X ^ (p - 1)) (K u), ⟨K u, hSinvU_mem (hd.B u), rfl⟩, h1⟩, hvgr⟩
    have hfin := Submodule.finrank_mono hle
    unfold subHomDim; omega
  have hF_free := fitting_F_ker_eq_range C hd hp
  -- Part 1
  have hPart1 : ∀ j : ℤ, C.homologyDim j ≤ p * C.normHomologyDim j := by
    intro j
    rw [subHomDim_top_eq_add C hcompl hUg hFg hUd hFd j, hU_exact j, zero_add,
      normHomologyDim_eq_add C hcompl hUg hFg hUX hFX hUd hFd j, hUN_exact j, zero_add]
    let Fr : ℕ → Submodule k M := fun r => F.map (C.X ^ r)
    have hFr_g : ∀ r, IsGradedSubmodule C (Fr r) := fun r =>
      isGraded_map_of_grade_preserving C hFg (C.X ^ r) (fun i _ hv => pow_mem_of_maps (C.X_grade i) r hv)
    have hFr_d : ∀ r, (Fr r).map C.d ≤ Fr r := by
      intro r; rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨C.d w, hFd ⟨w, hw, rfl⟩, pow_apply_comm C.X_comm_d r w⟩
    have hFr_anti : ∀ r, Fr (r + 1) ≤ Fr r := by
      intro r; rintro _ ⟨w, hw, rfl⟩
      exact ⟨C.X w, hFX w hw, by rw [pow_succ, mul_apply_eq_comp]⟩
    have hFr_step : ∀ r < p, subHomDim C (Fr r) j ≤ subHomDim C (Fr (r + 1)) j + subHomDim C (Fr (p - 1)) j := by
      intro r hr
      refine subHomDim_le_of_exact_seq C (hFr_g r) (hFr_g (r + 1)) (hFr_g (p - 1))
        (hFr_d r) (hFr_d (r + 1)) (hFr_d (p - 1)) (hFr_anti r)
        (C.X ^ (p - 1 - r)) (commute_pow_left C.X_comm_d (p - 1 - r))
        (fun i _ hv => pow_mem_of_maps (C.X_grade i) (p - 1 - r) hv) ?_ ?_ j
      · intro i
        ext x
        constructor
        · rintro ⟨_, ⟨⟨w, hwF, rfl⟩, hgr⟩, rfl⟩
          refine ⟨⟨w, hwF, ?_⟩, pow_mem_of_maps (C.X_grade i) (p - 1 - r) hgr⟩
          have hexp : (p - 1 - r) + r = p - 1 := by omega
          rw [← mul_apply_eq_comp, ← pow_add, hexp]
        · rintro ⟨⟨w, hwF, rfl⟩, hgr⟩
          have hXw_i : (C.X ^ (p - 1)) (gradeProj C i w) = (C.X ^ (p - 1)) w := by
            rw [← gradeProj_comm_of_grade C (C.X ^ (p - 1))
              (fun m _ hv => pow_mem_of_maps (C.X_grade m) (p - 1) hv) i w,
              gradeProj_of_mem_same C hgr]
          refine ⟨(C.X ^ r) (gradeProj C i w),
            ⟨⟨_, hFg i w hwF, rfl⟩, pow_mem_of_maps (C.X_grade i) r (gradeProj_mem C i w)⟩, ?_⟩
          have hexp : (p - 1 - r) + r = p - 1 := by omega
          rw [← mul_apply_eq_comp, ← pow_add, hexp, hXw_i]
      · intro i
        ext x
        constructor
        · rintro ⟨hxker, ⟨w, hwF, rfl⟩, hxgr⟩
          refine ⟨?_, hxgr⟩
          have hmemF : (C.X ^ r) w ∈ F := pow_mem_of_maps hFX r hwF
          obtain ⟨u, huF, hu_eq⟩ := hF_free (p - 1 - r) (by omega) ((C.X ^ r) w) hmemF hxker
          have hexp : p - (p - 1 - r) = r + 1 := by omega
          rw [hexp] at hu_eq
          exact ⟨u, huF, hu_eq⟩
        · rintro ⟨⟨u, huF, rfl⟩, hxgr⟩
          refine ⟨?_, ⟨C.X u, hFX u huF, by rw [pow_succ, mul_apply_eq_comp]⟩, hxgr⟩
          change (C.X ^ (p - 1 - r)) ((C.X ^ (r + 1)) u) = 0
          have hexp : (p - 1 - r) + (r + 1) = p := by omega
          rw [← mul_apply_eq_comp, ← pow_add, hexp, C.X_nilp]; rfl
    have hFr_ind : ∀ m ≤ p, subHomDim C (Fr (p - m)) j ≤ m * subHomDim C (Fr (p - 1)) j := by
      intro m
      induction m with
      | zero =>
        intro _
        have hFp : Fr p = ⊥ := by rw [eq_bot_iff]; rintro _ ⟨w, _, rfl⟩; change (C.X ^ p) w = 0; rw [C.X_nilp]; rfl
        have h0 : subHomDim C (Fr p) j = 0 := by
          unfold subHomDim subCycles subBoundaries
          rw [hFp, inf_bot_eq, bot_inf_eq, Submodule.map_bot, bot_inf_eq, finrank_bot]
        simpa using h0.le
      | succ m ih =>
        intro hm
        have hstep := hFr_step (p - (m + 1)) (by omega)
        have hidx : p - (m + 1) + 1 = p - m := by omega
        rw [hidx] at hstep
        have ihm := ih (by omega)
        linarith
    have hfinal := hFr_ind p le_rfl
    have hF0 : Fr 0 = F := by ext x; simp [Fr, Submodule.mem_map]
    simpa [hF0] using hfinal
  -- Part 2
  have hPart2 : C.IsExact ↔ C.IsNormExact := by
    constructor
    · intro hexact
      have hF_exact : LinearMap.ker C.d ⊓ F ≤ F.map C.d := by
        intro v ⟨hvker, hvF⟩
        obtain ⟨w, rfl⟩ := hexact hvker
        have hwUF : w ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hwUF
        obtain ⟨wu, hwu, wf, hwf, rfl⟩ := hwUF
        rw [map_add] at hvF ⊢
        have hdwu_U : C.d wu ∈ U := hUd ⟨wu, hwu, rfl⟩
        have hdwu_F : C.d wu ∈ F := by
          have : C.d wu = (C.d wu + C.d wf) - C.d wf := by abel
          rw [this]; exact Submodule.sub_mem F hvF (hFd ⟨wf, hwf, rfl⟩)
        have hdwu0 : C.d wu = 0 := Submodule.disjoint_def.mp hcompl.disjoint _ hdwu_U hdwu_F
        rw [hdwu0, zero_add]
        exact ⟨wf, hwf, rfl⟩
      let topDeg : ℤ := if hne : C.supp.Nonempty then C.supp.max' hne + 1 else 0
      have hvanish : ∀ j : ℤ, topDeg ≤ j → C.grade j = ⊥ := by
        intro j hj
        apply C.grade_eq_bot
        intro hmem
        have hne : C.supp.Nonempty := ⟨j, hmem⟩
        have hmax : j ≤ C.supp.max' hne := Finset.le_max' C.supp j hmem
        simp only [topDeg, hne, ↓reduceDIte] at hj
        omega
      have hind : ∀ dist : ℕ, ∀ j : ℤ, topDeg - (dist : ℤ) ≤ j →
          (∀ a ≤ p, ∀ z ∈ LinearMap.ker C.d ⊓ F ⊓ C.grade j, (C.X ^ a) z = 0 →
            ∃ w ∈ LinearMap.ker C.d ⊓ F ⊓ C.grade j, (C.X ^ (p - a)) w = z) ∧
          (∀ z ∈ LinearMap.ker C.d ⊓ F.map (C.X ^ (p - 1)) ⊓ C.grade j,
            z ∈ (F.map (C.X ^ (p - 1))).map C.d) := by
        intro dist
        induction dist with
        | zero =>
          intro j hj
          have hbot : C.grade j = ⊥ := hvanish j (by omega)
          constructor
          · intro a _ z hz _
            have hz0 : z = 0 := by rw [hbot] at hz; exact hz.2
            exact ⟨0, ⟨⟨by simp, Submodule.zero_mem F⟩, Submodule.zero_mem _⟩, by rw [hz0, map_zero]⟩
          · intro z hz
            have hz0 : z = 0 := by rw [hbot] at hz; exact hz.2
            rw [hz0]; exact Submodule.zero_mem _
        | succ m ih =>
          intro j hj
          have hnext := ih (j + n) (by omega)
          constructor
          · intro a ha z ⟨⟨hzker, hzF⟩, hzgr⟩ hXa
            obtain ⟨v0, hv0F, hv0_eq⟩ := hF_free a ha z hzF hXa
            let v : M := gradeProj C j v0
            have hvF : v ∈ F := hFg j v0 hv0F
            have hvgr : v ∈ C.grade j := gradeProj_mem C j v0
            have hv_eq : (C.X ^ (p - a)) v = z := by
              rw [← gradeProj_comm_of_grade C (C.X ^ (p - a))
                (fun i _ hv => pow_mem_of_maps (C.X_grade i) (p - a) hv) j v0,
                hv0_eq, gradeProj_of_mem_same C hzgr]
            have hdv_mem : C.d v ∈ LinearMap.ker C.d ⊓ F ⊓ C.grade (j + n) := by
              refine ⟨⟨?_, hFd ⟨v, hvF, rfl⟩⟩, C.d_grade j v hvgr⟩
              change C.d (C.d v) = 0
              simpa [mul_apply_eq_comp] using LinearMap.congr_fun C.d_sq v
            have hXdv : (C.X ^ (p - a)) (C.d v) = 0 := by
              rw [pow_apply_comm C.X_comm_d (p - a) v, hv_eq]; exact hzker
            obtain ⟨u, ⟨⟨huker, huF⟩, hugr⟩, hu_eq⟩ := hnext.1 (p - a) (by omega) (C.d v) hdv_mem hXdv
            have hpa : p - (p - a) = a := by omega
            rw [hpa] at hu_eq
            have hu_bd : u ∈ subBoundaries C F (j + n) := ⟨hF_exact ⟨huker, huF⟩, hugr⟩
            rw [mem_subBoundaries_iff C hFg] at hu_bd
            obtain ⟨v', ⟨hv'F, hv'gr⟩, hv'_eq⟩ := hu_bd
            have hv'gr' : v' ∈ C.grade j := by simpa [add_sub_cancel_right] using hv'gr
            let w : M := v - (C.X ^ a) v'
            refine ⟨w, ⟨⟨?_, Submodule.sub_mem F hvF (pow_mem_of_maps hFX a hv'F)⟩,
              Submodule.sub_mem _ hvgr (pow_mem_of_maps (C.X_grade j) a hv'gr')⟩, ?_⟩
            · change C.d (v - (C.X ^ a) v') = 0
              rw [map_sub, ← pow_apply_comm C.X_comm_d a v', hv'_eq, hu_eq, sub_self]
            · rw [map_sub, hv_eq, ← mul_apply_eq_comp, ← pow_add]
              have hpp : (p - a) + a = p := by omega
              rw [hpp, C.X_nilp]; simp
          · rintro _ ⟨⟨hzker, ⟨v0, hv0F, rfl⟩⟩, hzgr⟩
            let v : M := gradeProj C j v0
            have hvF : v ∈ F := hFg j v0 hv0F
            have hvgr : v ∈ C.grade j := gradeProj_mem C j v0
            have hv_eq : (C.X ^ (p - 1)) v = (C.X ^ (p - 1)) v0 := by
              rw [← gradeProj_comm_of_grade C (C.X ^ (p - 1))
                (fun i _ hv => pow_mem_of_maps (C.X_grade i) (p - 1) hv) j v0,
                gradeProj_of_mem_same C hzgr]
            have hdv_mem : C.d v ∈ LinearMap.ker C.d ⊓ F ⊓ C.grade (j + n) := by
              refine ⟨⟨?_, hFd ⟨v, hvF, rfl⟩⟩, C.d_grade j v hvgr⟩
              change C.d (C.d v) = 0
              simpa [mul_apply_eq_comp] using LinearMap.congr_fun C.d_sq v
            have hXdv : (C.X ^ (p - 1)) (C.d v) = 0 := by
              rw [pow_apply_comm C.X_comm_d (p - 1) v, hv_eq]; exact hzker
            obtain ⟨u, ⟨⟨huker, huF⟩, hugr⟩, hu_eq⟩ := hnext.1 (p - 1) (by omega) (C.d v) hdv_mem hXdv
            have h1 : p - (p - 1) = 1 := by omega
            rw [h1, pow_one] at hu_eq
            have hu_bd : u ∈ subBoundaries C F (j + n) := ⟨hF_exact ⟨huker, huF⟩, hugr⟩
            rw [mem_subBoundaries_iff C hFg] at hu_bd
            obtain ⟨v', ⟨hv'F, _⟩, hv'_eq⟩ := hu_bd
            have hker_diff : v - C.X v' ∈ LinearMap.ker C.d ⊓ F := by
              refine ⟨?_, Submodule.sub_mem F hvF (hFX v' hv'F)⟩
              change C.d (v - C.X v') = 0
              rw [map_sub]
              have hcomm : C.d (C.X v') = C.X (C.d v') := by
                simpa [mul_apply_eq_comp] using (LinearMap.congr_fun C.X_comm_d v').symm
              rw [hcomm, hv'_eq, hu_eq, sub_self]
            obtain ⟨w, hwF, hw_eq⟩ := hF_exact hker_diff
            refine ⟨(C.X ^ (p - 1)) w, ⟨w, hwF, rfl⟩, ?_⟩
            rw [← pow_apply_comm C.X_comm_d (p - 1) w, hw_eq, map_sub, hv_eq]
            have hXp : (C.X ^ (p - 1)) (C.X v') = 0 := by
              have hpow : (C.X ^ (p - 1)) (C.X v') = (C.X ^ p) v' := by
                have hp' : (p - 1) + 1 = p := by omega
                have h1' : C.X ^ p = C.X ^ (p - 1) * C.X := by rw [← pow_succ, hp']
                rw [h1', mul_apply_eq_comp]
              rw [hpow, C.X_nilp]; rfl
            rw [hXp, sub_zero]
      rintro _ ⟨hzker, ⟨v, rfl⟩⟩
      have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hvUF
      obtain ⟨vu, hvu, vf, hvf, rfl⟩ := hvUF
      rw [map_add] at hzker ⊢
      have hdu : C.d ((C.X ^ (p - 1)) vu) ∈ U := hUd ⟨_, pow_mem_of_maps hUX (p - 1) hvu, rfl⟩
      have hdf : C.d ((C.X ^ (p - 1)) vf) ∈ F := hFd ⟨_, pow_mem_of_maps hFX (p - 1) hvf, rfl⟩
      have hdu0 : C.d ((C.X ^ (p - 1)) vu) = 0 := by
        have hz0 : C.d ((C.X ^ (p - 1)) vu) + C.d ((C.X ^ (p - 1)) vf) = 0 := by
          rw [← map_add]; exact hzker
        have hmemF : C.d ((C.X ^ (p - 1)) vu) ∈ F := by
          rw [eq_neg_of_add_eq_zero_left hz0]; exact Submodule.neg_mem F hdf
        exact Submodule.disjoint_def.mp hcompl.disjoint _ hdu hmemF
      have hdf0 : C.d ((C.X ^ (p - 1)) vf) = 0 := by
        have hz0 : C.d ((C.X ^ (p - 1)) vu) + C.d ((C.X ^ (p - 1)) vf) = 0 := by
          rw [← map_add]; exact hzker
        rw [hdu0, zero_add] at hz0; exact hz0
      apply Submodule.add_mem
      · have h1 := hK_contr ((C.X ^ (p - 1)) vu)
        simp only [LinearMap.add_apply, mul_apply_eq_comp] at h1
        rw [hdu0, map_zero, zero_add, hπU_id _ (pow_mem_of_maps hUX (p - 1) hvu)] at h1
        have hKX : K ((C.X ^ (p - 1)) vu) = (C.X ^ (p - 1)) (K vu) :=
          (pow_apply_comm hK_comm_X.symm (p - 1) vu).symm
        rw [hKX] at h1
        exact ⟨(C.X ^ (p - 1)) (K vu), ⟨K vu, rfl⟩, h1⟩
      · rw [← sum_gradeProj C ((C.X ^ (p - 1)) vf)]
        apply Submodule.sum_mem
        intro j _
        have hFN_g : IsGradedSubmodule C (F.map (C.X ^ (p - 1))) :=
          isGraded_map_of_grade_preserving C hFg (C.X ^ (p - 1))
            (fun i _ hv => pow_mem_of_maps (C.X_grade i) (p - 1) hv)
        have hcj_ker : C.d (gradeProj C j ((C.X ^ (p - 1)) vf)) = 0 := by
          have h1 := gradeProj_d C (j + n) ((C.X ^ (p - 1)) vf)
          rw [add_sub_cancel_right] at h1
          rw [← h1, hdf0, map_zero]
        have hdist : ∃ dist : ℕ, topDeg - (dist : ℤ) ≤ j :=
          ⟨Int.toNat (topDeg - j), by omega⟩
        obtain ⟨dist, hdist⟩ := hdist
        have hmem_bd := (hind dist j hdist).2 (gradeProj C j ((C.X ^ (p - 1)) vf))
          ⟨⟨hcj_ker, hFN_g j _ ⟨vf, hvf, rfl⟩⟩, gradeProj_mem C j _⟩
        rcases hmem_bd with ⟨w, ⟨u, _, rfl⟩, hw_eq⟩
        exact ⟨(C.X ^ (p - 1)) u, ⟨u, rfl⟩, hw_eq⟩
    · intro hnorm_ex z hzker
      rw [← sum_gradeProj C z]
      apply Submodule.sum_mem
      intro j _
      have hcj_ker : C.d (gradeProj C j z) = 0 := by
        have h1 := gradeProj_d C (j + n) z
        rw [add_sub_cancel_right] at h1
        have hz0 : C.d z = 0 := hzker
        rw [← h1, hz0, map_zero]
      have hnorm0 : C.normHomologyDim j = 0 := by
        have hle : C.normCyclesIn j ≤ C.normBoundariesIn j := fun x ⟨hx, hgr⟩ => ⟨hnorm_ex hx, hgr⟩
        have hfin := Submodule.finrank_mono hle
        unfold CyclicComplex.normHomologyDim; omega
      have hhom0 : C.homologyDim j = 0 := by
        have h := hPart1 j
        rw [hnorm0, mul_zero] at h; omega
      have hB_le_C : C.boundariesIn j ≤ C.cyclesIn j := by
        rintro x ⟨⟨v, rfl⟩, hgr⟩
        refine ⟨?_, hgr⟩
        change C.d (C.d v) = 0
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun C.d_sq v
      have hfin_eq : Module.finrank k (C.boundariesIn j) = Module.finrank k (C.cyclesIn j) := by
        have hle := Submodule.finrank_mono hB_le_C
        unfold CyclicComplex.homologyDim at hhom0; omega
      have hBC : C.boundariesIn j = C.cyclesIn j :=
        Submodule.eq_of_le_of_finrank_eq hB_le_C hfin_eq
      have hmem : gradeProj C j z ∈ C.boundariesIn j := by
        rw [hBC]; exact ⟨hcj_ker, gradeProj_mem C j z⟩
      exact hmem.1
  -- Part 3
  have hPart3 : ∀ a : ℕ, 1 ≤ a → a < p →
      ∃ K' : Module.End k M,
        (∀ v ∈ C.blockNum a, K' v ∈ C.blockNum a) ∧
        (∀ v ∈ C.blockDen a, K' v ∈ C.blockDen a) ∧
        (∀ v ∈ C.blockNum a, (K' * C.d + C.d * K') v - v ∈ C.blockDen a) := by
    intro a ha1 hap
    refine ⟨K, ?_, ?_, ?_⟩
    · rintro _ ⟨hvX, ⟨w, rfl⟩⟩
      refine ⟨?_, ⟨K w, pow_apply_comm hK_comm_X.symm (a - 1) w⟩⟩
      change C.X (K ((C.X ^ (a - 1)) w)) = 0
      have hv0 : C.X ((C.X ^ (a - 1)) w) = 0 := hvX
      have h1 : C.X (K ((C.X ^ (a - 1)) w)) = K (C.X ((C.X ^ (a - 1)) w)) := by
        simpa [mul_apply_eq_comp] using (LinearMap.congr_fun hK_comm_X _).symm
      rw [h1, hv0, map_zero]
    · rintro _ ⟨hvX, ⟨w, rfl⟩⟩
      refine ⟨?_, ⟨K w, pow_apply_comm hK_comm_X.symm a w⟩⟩
      change C.X (K ((C.X ^ a) w)) = 0
      have hv0 : C.X ((C.X ^ a) w) = 0 := hvX
      have h1 : C.X (K ((C.X ^ a) w)) = K (C.X ((C.X ^ a) w)) := by
        simpa [mul_apply_eq_comp] using (LinearMap.congr_fun hK_comm_X _).symm
      rw [h1, hv0, map_zero]
    · intro v ⟨hvX, _⟩
      rw [hK_contr v]
      have hv_sub_F : πU v - v ∈ F := by
        have hvUF : v ∈ U ⊔ F := by rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hvUF
        obtain ⟨vu, hvu, vf, hvf, rfl⟩ := hvUF
        rw [map_add, hπU_id vu hvu, hπU_F vf hvf, add_zero]
        have : vu - (vu + vf) = -vf := by abel
        rw [this]; exact Submodule.neg_mem F hvf
      have hv0 : C.X v = 0 := hvX
      have hv_sub_kerX : C.X (πU v - v) = 0 := by
        rw [map_sub, hπU_comm_X, hv0, map_zero, sub_self]
      have hX1 : (C.X ^ 1) (πU v - v) = 0 := by simpa using hv_sub_kerX
      obtain ⟨w, _, hw_eq⟩ := hF_free 1 (by omega) (πU v - v) hv_sub_F hX1
      refine ⟨hv_sub_kerX, ?_⟩
      have hexp : p - 1 = a + (p - 1 - a) := by omega
      rw [← hw_eq, hexp, pow_add, mul_apply_eq_comp]
      exact ⟨(C.X ^ (p - 1 - a)) w, rfl⟩
  exact ⟨hPart1, hPart2, hPart3⟩

end BlockMain

end CarlssonOddPrime
