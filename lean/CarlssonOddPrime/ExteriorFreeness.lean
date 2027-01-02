-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonOddPrime.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cyclic Subgroups, Paired Degrees, and Rank-One Exterior Freeness (Theorem 7.1)

This module proves **Theorem 7.1 (`au:split:main`)**:
1. Euler characteristic parity cancellation: for an odd degree `n`, any `y ∈ V`
   satisfies `∑_{j ∈ supp} (-1)^j dim_k H^j(M, m_y) = χ(M)`. Consequently, when
   `χ(M) = 0`, paired-degree exactness `(B_d + B_e)|_V = V^*` implies global
   acyclicity of every nonzero `y ∈ V`.
2. Rank-one detection of exterior freeness over an algebraically closed field `k`:
   if `b : Fin s → V` is linearly independent and every nonzero `y ∈ span(b)` acts
   acyclically on a finite-dimensional graded `Λ V`-module `M`, then `M` is free over
   `Λ (span b)` (`E.IsFreeOverExterior b`), and hence `2^s ∣ dim_k M`.
-/

namespace CarlssonOddPrime

open ExteriorGradedModule

section GradingHelpers

variable {k : Type*} [Field k] {n : ℤ} {V M : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

/-- Equivalence `⨁_j M^j ≃ₗ[k] M` from `E.grade_internal`. -/
noncomputable def extGradeEquiv (E : ExteriorGradedModule k n V M) :
    (DirectSum ℤ (fun j => E.grade j)) ≃ₗ[k] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap E.grade) E.grade_internal

/-- Projection onto the degree-`j` component `M^j` inside `M`. -/
noncomputable def extGradeProj (E : ExteriorGradedModule k n V M) (j : ℤ) : Module.End k M :=
  (E.grade j).subtype.comp
    ((DirectSum.component k ℤ (fun i => E.grade i) j).comp
      (extGradeEquiv E).symm.toLinearMap)

theorem extGradeProj_mem (E : ExteriorGradedModule k n V M) (j : ℤ) (v : M) :
    extGradeProj E j v ∈ E.grade j :=
  (DirectSum.component k ℤ (fun i => E.grade i) j ((extGradeEquiv E).symm v)).2

theorem extGradeProj_of_mem_same (E : ExteriorGradedModule k n V M) {j : ℤ} {v : M}
    (hv : v ∈ E.grade j) : extGradeProj E j v = v := by
  have heq : extGradeEquiv E (DirectSum.of (fun i => E.grade i) j ⟨v, hv⟩) = v := by
    exact DirectSum.coeLinearMap_of E.grade j ⟨v, hv⟩
  have hsymm : (extGradeEquiv E).symm v = DirectSum.of (fun i => E.grade i) j ⟨v, hv⟩ := by
    conv_lhs => rw [← heq]
    exact (extGradeEquiv E).symm_apply_apply _
  change (((extGradeEquiv E).symm v j : E.grade j) : M) = v
  rw [hsymm, DirectSum.of_eq_same]

theorem extGradeProj_of_mem_ne (E : ExteriorGradedModule k n V M) {i j : ℤ} {v : M}
    (hv : v ∈ E.grade i) (hne : i ≠ j) : extGradeProj E j v = 0 := by
  have heq : extGradeEquiv E (DirectSum.of (fun r => E.grade r) i ⟨v, hv⟩) = v := by
    exact DirectSum.coeLinearMap_of E.grade i ⟨v, hv⟩
  have hsymm : (extGradeEquiv E).symm v = DirectSum.of (fun r => E.grade r) i ⟨v, hv⟩ := by
    conv_lhs => rw [← heq]
    exact (extGradeEquiv E).symm_apply_apply _
  change (((extGradeEquiv E).symm v j : E.grade j) : M) = 0
  rw [hsymm, DirectSum.of_eq_of_ne i j _ hne.symm]; rfl

theorem sum_extGradeProj (E : ExteriorGradedModule k n V M) (v : M) :
    ∑ j ∈ E.supp, extGradeProj E j v = v := by
  classical
  have h1 : (extGradeEquiv E) ((extGradeEquiv E).symm v) = v := (extGradeEquiv E).apply_symm_apply v
  set x := (extGradeEquiv E).symm v
  have hx_supp : x.support ⊆ E.supp := by
    intro j hj
    by_contra hnot
    have hbot : E.grade j = ⊥ := E.grade_eq_bot j hnot
    have hxj : x j = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot k).mp (hbot ▸ (x j).2)
    exact (DFinsupp.mem_support_iff.mp hj) hxj
  have hsum_x : ∑ j ∈ E.supp, DirectSum.of (fun i => E.grade i) j (x j) = x := by
    rw [← Finset.sum_subset hx_supp]
    · exact DirectSum.sum_support_of x
    · intro j _ hnot
      have h0 : x j = 0 := by simpa [DFinsupp.mem_support_iff] using hnot
      rw [h0, map_zero]
  have hmap := congrArg (extGradeEquiv E) hsum_x
  rw [map_sum, h1] at hmap
  conv_rhs => rw [← hmap]
  apply Finset.sum_congr rfl
  intro j _
  exact (DirectSum.coeLinearMap_of E.grade j (x j)).symm

theorem extGradeProj_act (E : ExteriorGradedModule k n V M) (y : V) (j : ℤ) (v : M) :
    extGradeProj E j (E.act y v) = E.act y (extGradeProj E (j - n) v) := by
  conv_lhs => rw [← sum_extGradeProj E v, map_sum, map_sum]
  by_cases hjs : j - n ∈ E.supp
  · rw [Finset.sum_eq_single (j - n)]
    · have hdg : E.act y (extGradeProj E (j - n) v) ∈ E.grade j := by
        simpa [sub_add_cancel] using E.act_grade y (j - n) _ (extGradeProj_mem E (j - n) v)
      exact extGradeProj_of_mem_same E hdg
    · intro i _ hij
      have hne : i + n ≠ j := by omega
      exact extGradeProj_of_mem_ne E (E.act_grade y i _ (extGradeProj_mem E i v)) hne
    · intro hnot; exact absurd hjs hnot
  · have hbot : E.grade (j - n) = ⊥ := E.grade_eq_bot (j - n) hjs
    have h0 : extGradeProj E (j - n) v = 0 := by
      have hm := extGradeProj_mem E (j - n) v; rw [hbot] at hm; exact hm
    rw [h0, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i + n ≠ j := by
      intro heq; apply hjs
      have : i = j - n := by omega
      rwa [← this]
    exact extGradeProj_of_mem_ne E (E.act_grade y i _ (extGradeProj_mem E i v)) hne

/-- Anticommutation `m_y m_z + m_z m_y = 0` from `m_{y+z}^2 = 0`. -/
theorem act_anticomm (E : ExteriorGradedModule k n V M) (y z : V) :
    E.act y * E.act z + E.act z * E.act y = 0 := by
  have h := E.act_sq_zero (y + z)
  rw [map_add, add_mul, mul_add, mul_add, E.act_sq_zero y, E.act_sq_zero z,
    zero_add, add_zero] at h
  exact h

/-- `range (m_y) ∩ M^j = m_y (M^{j - n})`. -/
theorem range_act_inf_grade (E : ExteriorGradedModule k n V M) (y : V) (j : ℤ) :
    LinearMap.range (E.act y) ⊓ E.grade j = (E.grade (j - n)).map (E.act y) := by
  ext x
  constructor
  · rintro ⟨⟨v, rfl⟩, hgr⟩
    refine ⟨extGradeProj E (j - n) v, extGradeProj_mem E (j - n) v, ?_⟩
    rw [← extGradeProj_act E y j v, extGradeProj_of_mem_same E hgr]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, rfl⟩, by simpa [sub_add_cancel] using E.act_grade y (j - n) v hv⟩

/-- Acyclicity is equivalent to exactness in every degree `j ∈ E.supp`. -/
theorem isAcyclic_iff_forall_isExactAt (E : ExteriorGradedModule k n V M) (y : V) :
    E.IsAcyclic y ↔ ∀ j ∈ E.supp, E.IsExactAt y j := by
  constructor
  · intro h j _ x ⟨hxker, hxgr⟩
    exact ⟨h hxker, hxgr⟩
  · intro h x hxker
    rw [← sum_extGradeProj E x]
    apply Submodule.sum_mem
    intro j hj
    have hkerj : E.act y (extGradeProj E j x) = 0 := by
      have h1 := extGradeProj_act E y (j + n) x
      rw [add_sub_cancel_right] at h1
      have hx0 : E.act y x = 0 := hxker
      rw [← h1, hx0, map_zero]
    exact (h j hj ⟨hkerj, extGradeProj_mem E j x⟩).1

end GradingHelpers

/-! ### Part 1: Euler characteristic cancellation and paired-degree acyclicity -/

section EulerCancellation

variable {k : Type*} [Field k] {n : ℤ} {V M : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

/-- Alternating sum of homology dimensions equals the Euler characteristic when `n` is odd. -/
theorem sum_homology_sign_eq_eulerChar [Module.Finite k M]
    (E : ExteriorGradedModule k n V M) (hn : Odd n) (y : V) :
    ∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) *
      ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
       (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) =
      E.eulerChar := by
  -- Rank-nullity on each grade j
  have hrn : ∀ j : ℤ,
      (Module.finrank k (E.grade j) : ℤ) =
        (Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) +
        (Module.finrank k ((E.grade j).map (E.act y)) : ℤ) := by
    intro j
    have h1 := LinearMap.finrank_range_add_finrank_ker ((E.act y).domRestrict (E.grade j))
    have hrange : LinearMap.range ((E.act y).domRestrict (E.grade j)) = (E.grade j).map (E.act y) := by
      ext x; simp [Submodule.mem_map]
    have hker : Module.finrank k (LinearMap.ker ((E.act y).domRestrict (E.grade j))) =
        Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) := by
      let e : LinearMap.ker ((E.act y).domRestrict (E.grade j)) ≃ₗ[k]
          (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) :=
        { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    rw [hrange, hker] at h1
    omega
  -- Sign flip under shifting by odd n
  have hsign_flip : ∀ j : ℤ,
      (if Even (j + n) then (1 : ℤ) else -1) = -(if Even j then (1 : ℤ) else -1) := by
    intro j
    rcases hn with ⟨m, rfl⟩
    by_cases hj : Even j
    · rcases hj with ⟨a, rfl⟩
      have hodd : ¬ Even (a + a + (2 * m + 1)) := by
        intro ⟨b, hb⟩; omega
      have hev : Even (a + a) := ⟨a, rfl⟩
      simp [hev, hodd]
    · have hodd_j : Odd j := Int.not_even_iff_odd.mp hj
      rcases hodd_j with ⟨a, rfl⟩
      have hev : Even (2 * a + 1 + (2 * m + 1)) := ⟨a + m + 1, by ring⟩
      simp [hj, hev]
  -- Reindex the image sum: ∑_{j ∈ supp} (-1)^j finrank (M^j.map m_y)
  -- = - ∑_{i ∈ supp} (-1)^i finrank (range m_y ⊓ M^i)
  have hmap_sum :
      ∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) *
        (Module.finrank k ((E.grade j).map (E.act y)) : ℤ) =
      - ∑ i ∈ E.supp, (if Even i then (1 : ℤ) else -1) *
        (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ) := by
    -- Extend both sums to S = supp ∪ supp.image (· + n)
    classical
    let S : Finset ℤ := E.supp ∪ E.supp.image (· + n)
    have h1 : ∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) *
        (Module.finrank k ((E.grade j).map (E.act y)) : ℤ) =
        ∑ i ∈ E.supp.image (· + n), -(if Even i then (1 : ℤ) else -1) *
          (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsign_flip j, neg_neg, range_act_inf_grade E y (j + n), add_sub_cancel_right]
    rw [h1, ← Finset.sum_neg_distrib]
    have hS1 : ∑ i ∈ E.supp.image (· + n), -(if Even i then (1 : ℤ) else -1) *
        (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ) =
        ∑ i ∈ S, -(if Even i then (1 : ℤ) else -1) *
          (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ) := by
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro i _ hnot
      have hbot : E.grade (i - n) = ⊥ := by
        apply E.grade_eq_bot
        intro hmem
        exact hnot (Finset.mem_image.mpr ⟨i - n, hmem, sub_add_cancel i n⟩)
      rw [range_act_inf_grade, hbot, Submodule.map_bot, finrank_bot]
      simp
    have hS2 : ∑ i ∈ E.supp, -((if Even i then (1 : ℤ) else -1) *
        (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ)) =
        ∑ i ∈ S, -((if Even i then (1 : ℤ) else -1) *
          (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade i : Submodule k M) : ℤ)) := by
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro i _ hnot
      have hbot : E.grade i = ⊥ := E.grade_eq_bot i hnot
      rw [hbot, inf_bot_eq, finrank_bot]; simp
    rw [hS1, hS2]
    apply Finset.sum_congr rfl
    intro i _; ring
  unfold ExteriorGradedModule.eulerChar
  have hsplit :
      ∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) * (Module.finrank k (E.grade j) : ℤ) =
      (∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) *
        (Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) +
      (∑ j ∈ E.supp, (if Even j then (1 : ℤ) else -1) *
        (Module.finrank k ((E.grade j).map (E.act y)) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hrn j, mul_add]
  rw [hsplit, hmap_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

/-- If `n` is odd, `χ(M) = 0`, and `y` cannot fail exactness simultaneously in an even
and an odd degree, then `y` is acyclic on `M`. -/
theorem isAcyclic_of_eulerChar_zero_of_paired [Module.Finite k M]
    (E : ExteriorGradedModule k n V M) (hn : Odd n) (hchi : E.eulerChar = 0)
    (y : V)
    (hpair : ∀ d e : ℤ, Even d → Odd e → E.grade d ≠ ⊥ → E.grade e ≠ ⊥ →
      E.IsExactAt y d ∨ E.IsExactAt y e) :
    E.IsAcyclic y := by
  have hB_le_C : ∀ j, LinearMap.range (E.act y) ⊓ E.grade j ≤
      LinearMap.ker (E.act y) ⊓ E.grade j := by
    rintro j _ ⟨⟨v, rfl⟩, hgr⟩
    refine ⟨?_, hgr⟩
    change E.act y (E.act y v) = 0
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero y) v
  have hhom_nonneg : ∀ j,
      (0 : ℤ) ≤ (Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
        (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) := by
    intro j
    have h := Submodule.finrank_mono (hB_le_C j)
    omega
  have hexact_iff_zero : ∀ j, E.IsExactAt y j ↔
      (Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
        (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) = 0 := by
    intro j
    constructor
    · intro h
      have h1 := Submodule.finrank_mono h
      have h2 := Submodule.finrank_mono (hB_le_C j)
      omega
    · intro h
      have hfin : Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) =
          Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) := by omega
      have heq := Submodule.eq_of_le_of_finrank_eq (hB_le_C j) hfin
      exact heq.symm.le
  have hsum := sum_homology_sign_eq_eulerChar E hn y
  rw [hchi] at hsum
  -- Split E.supp into even and odd degrees
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not E.supp (fun j => Even j)
    (fun j => (if Even j then (1 : ℤ) else -1) *
      ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
       (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)))
  rw [hsum] at hsplit
  have heven_sum : ∑ j ∈ E.supp.filter (fun j => Even j),
      ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
       (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) =
      ∑ j ∈ E.supp.filter (fun j => ¬ Even j),
      ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
       (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) := by
    have h1 : ∑ j ∈ E.supp.filter (fun j => Even j), (if Even j then (1 : ℤ) else -1) *
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) =
        ∑ j ∈ E.supp.filter (fun j => Even j),
          ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
           (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj; simp [(Finset.mem_filter.mp hj).2]
    have h2 : ∑ j ∈ E.supp.filter (fun j => ¬ Even j), (if Even j then (1 : ℤ) else -1) *
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) =
        - ∑ j ∈ E.supp.filter (fun j => ¬ Even j),
          ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
           (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj; simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2] at hsplit
    linarith
  have hall_even_or_odd :
      (∀ d ∈ E.supp, Even d → E.IsExactAt y d) ∨
      (∀ e ∈ E.supp, ¬ Even e → E.IsExactAt y e) := by
    by_cases h : ∀ d ∈ E.supp, Even d → E.IsExactAt y d
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨d, _, hd_ev, hd_not⟩ := h
      have hd_ne : E.grade d ≠ ⊥ := by
        intro hbot; apply hd_not
        intro x ⟨_, hx⟩; rw [hbot] at hx; rw [hx]; exact Submodule.zero_mem _
      intro e _ he_not_ev
      by_cases he_bot : E.grade e = ⊥
      · intro x ⟨_, hx⟩; rw [he_bot] at hx; rw [hx]; exact Submodule.zero_mem _
      · have hor := hpair d e hd_ev (Int.not_even_iff_odd.mp he_not_ev) hd_ne he_bot
        exact hor.resolve_left hd_not
  rw [isAcyclic_iff_forall_isExactAt]
  rcases hall_even_or_odd with hall_ev | hall_odd
  · have hzero_ev : ∑ j ∈ E.supp.filter (fun j => Even j),
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact (hexact_iff_zero j).mp (hall_ev j hj'.1 hj'.2)
    rw [hzero_ev] at heven_sum
    have hzero_odd : ∀ j ∈ E.supp.filter (fun j => ¬ Even j),
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hhom_nonneg j)).mp heven_sum.symm
    intro j hj
    by_cases hev : Even j
    · exact hall_ev j hj hev
    · exact (hexact_iff_zero j).mpr (hzero_odd j (Finset.mem_filter.mpr ⟨hj, hev⟩))
  · have hzero_odd : ∑ j ∈ E.supp.filter (fun j => ¬ Even j),
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact (hexact_iff_zero j).mp (hall_odd j hj'.1 hj'.2)
    rw [hzero_odd] at heven_sum
    have hzero_ev : ∀ j ∈ E.supp.filter (fun j => Even j),
        ((Module.finrank k (LinearMap.ker (E.act y) ⊓ E.grade j : Submodule k M) : ℤ) -
         (Module.finrank k (LinearMap.range (E.act y) ⊓ E.grade j : Submodule k M) : ℤ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hhom_nonneg j)).mp heven_sum
    intro j hj
    by_cases hev : Even j
    · exact (hexact_iff_zero j).mpr (hzero_ev j (Finset.mem_filter.mpr ⟨hj, hev⟩))
    · exact hall_odd j hj hev

end EulerCancellation

/-! ### Part 2: Rank-one detection of exterior freeness over an algebraically closed field -/

section RankOneDetection

variable {k : Type*} [Field k] {n : ℤ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Helper: graded complement to a graded submodule `W ≤ M` inside `M`. -/
theorem exists_graded_compl {M : Type*} [AddCommGroup M] [Module k M]
    (E : ExteriorGradedModule k n V M) (W : Submodule k M)
    (hWg : ∀ j v, v ∈ W → extGradeProj E j v ∈ W) :
    ∃ Q : Submodule k M,
      (∀ j v, v ∈ Q → extGradeProj E j v ∈ Q) ∧
      IsCompl Q W := by
  -- For each j, choose a complement Q_j of (W ⊓ E.grade j) inside E.grade j
  have hex : ∀ j : ℤ, ∃ Qj : Submodule k M,
      Qj ≤ E.grade j ∧ Disjoint Qj (W ⊓ E.grade j) ∧ Qj ⊔ (W ⊓ E.grade j) = E.grade j := by
    intro j
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((W ⊓ E.grade j).comap (E.grade j).subtype)
    refine ⟨C.map (E.grade j).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, huC, rfl⟩ hxW
      have h0 : u = 0 := Submodule.disjoint_def.mp hC.symm.disjoint u huC hxW
      rw [h0, map_zero]
    · apply le_antisymm
      · exact sup_le (Submodule.map_subtype_le _ _) inf_le_right
      · intro x hx
        have hmem : (⟨x, hx⟩ : E.grade j) ∈ C ⊔ (W ⊓ E.grade j).comap (E.grade j).subtype :=
          hC.symm.sup_eq_top.symm ▸ trivial
        rw [Submodule.mem_sup] at hmem
        obtain ⟨u, huC, v, hvW, huv⟩ := hmem
        have hsum : (u : M) + (v : M) = x := congrArg Subtype.val huv
        rw [← hsum]
        exact Submodule.add_mem_sup ⟨u, huC, rfl⟩ hvW
  choose Qj hQj_le hQj_disj hQj_sup using hex
  let Q : Submodule k M := ⨆ j : ℤ, Qj j
  have hQ_proj : ∀ j v, v ∈ Q → extGradeProj E j v ∈ Qj j := by
    intro j v hv
    induction hv using Submodule.iSup_induction' with
    | mem i x hx =>
      by_cases hij : i = j
      · subst hij; rw [extGradeProj_of_mem_same E (hQj_le i hx)]; exact hx
      · rw [extGradeProj_of_mem_ne E (hQj_le i hx) hij]; exact Submodule.zero_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  refine ⟨Q, fun j v hv => Submodule.mem_iSup_of_mem j (hQ_proj j v hv), ?_⟩
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxQ hxW
    rw [← sum_extGradeProj E x]
    apply Finset.sum_eq_zero
    intro j _
    have h1 : extGradeProj E j x ∈ Qj j := hQ_proj j x hxQ
    have h2 : extGradeProj E j x ∈ W ⊓ E.grade j := ⟨hWg j x hxW, extGradeProj_mem E j x⟩
    exact Submodule.disjoint_def.mp (hQj_disj j) _ h1 h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← sum_extGradeProj E x]
    apply Submodule.sum_mem
    intro j _
    have hmem : extGradeProj E j x ∈ Qj j ⊔ (W ⊓ E.grade j) := by
      rw [hQj_sup j]; exact extGradeProj_mem E j x
    rw [Submodule.mem_sup] at hmem
    obtain ⟨u, hu, w, hw, hsum⟩ := hmem
    rw [← hsum]
    exact Submodule.add_mem_sup (Submodule.mem_iSup_of_mem j hu) hw.1

/-- **Rank-one detection of exterior freeness (Theorem 7.1, core induction)**:
Over an algebraically closed field `k`, if `b : Fin s → V` is linearly independent and
every nonzero `y ∈ span(b)` acts acyclically on a finite-dimensional graded `Λ V`-module `M`,
then `M` is free over `Λ (span b)` (`E.IsFreeOverExterior b`). -/
theorem exterior_free_of_rank_one_acyclic [IsAlgClosed k] :
    ∀ {s : ℕ} {M : Type*} [AddCommGroup M] [Module k M] [Module.Finite k M]
      (E : ExteriorGradedModule k n V M) (b : Fin s → V),
      LinearIndependent k b →
      (∀ y ∈ Submodule.span k (Set.range b), y ≠ 0 → E.IsAcyclic y) →
      E.IsFreeOverExterior b
  | 0, M, _, _, _, E, b, _, _ => by
    refine ⟨⊤, ?_, ?_, ?_⟩
    · apply le_antisymm
      · intro x _
        rw [← sum_extGradeProj E x]
        apply Submodule.sum_mem
        intro j _
        exact Submodule.mem_iSup_of_mem j ⟨trivial, extGradeProj_mem E j x⟩
      · exact le_top
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · rw [iSupIndep_def]
        intro S
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        have hrest : (⨆ T ≠ S, (⊤ : Submodule k M).map (E.wordOp b T)) = ⊥ := by
          apply iSup_eq_bot.mpr
          intro T
          apply iSup_eq_bot.mpr
          intro hne
          exact absurd (Finset.eq_empty_of_isEmpty T ▸ hS.symm) hne
        rw [hrest]; exact disjoint_bot_right
      · rw [eq_top_iff]
        intro x _
        apply Submodule.mem_iSup_of_mem (∅ : Finset (Fin 0))
        exact ⟨x, trivial, by simp [ExteriorGradedModule.wordOp]⟩
    · intro S q _ hq
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simpa [ExteriorGradedModule.wordOp] using hq
  | s + 1, M, _, _, _, E, b, hlin, hacyc => by
    let y1 : V := b 0
    let b' : Fin s → V := fun i => b i.succ
    have hy1_mem : y1 ∈ Submodule.span k (Set.range b) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hy1_ne : y1 ≠ 0 := hlin.ne_zero 0
    have hy1_acyc : E.IsAcyclic y1 := hacyc y1 hy1_mem hy1_ne
    have hker_eq_range : LinearMap.ker (E.act y1) = LinearMap.range (E.act y1) := by
      apply le_antisymm hy1_acyc
      rintro _ ⟨v, rfl⟩
      change E.act y1 (E.act y1 v) = 0
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero y1) v
    -- Range of m_{y1} is graded
    have hR_gr : ∀ j v, v ∈ LinearMap.range (E.act y1) →
        extGradeProj E j v ∈ LinearMap.range (E.act y1) := by
      rintro j _ ⟨v, rfl⟩
      rw [extGradeProj_act E y1 j v]
      exact ⟨extGradeProj E (j - n) v, rfl⟩
    obtain ⟨Q0, hQ0_gr, hcompl⟩ := exists_graded_compl E (LinearMap.range (E.act y1)) hR_gr
    -- Projection π : M →ₗ[k] Q0 along range (m_{y1})
    let πQ : M →ₗ[k] Q0 := Q0.projectionOnto (LinearMap.range (E.act y1)) hcompl
    -- m_{y1} maps Q0 bijectively onto range (m_{y1})
    have hmy1_inj : ∀ q : Q0, E.act y1 q.1 = 0 → q = 0 := by
      intro q hq
      apply Subtype.ext
      have hmemR : q.1 ∈ LinearMap.range (E.act y1) := hy1_acyc hq
      exact Submodule.disjoint_def.mp hcompl.disjoint q.1 q.2 hmemR
    have hmy1_surj : ∀ r ∈ LinearMap.range (E.act y1), ∃ q : Q0, E.act y1 q.1 = r := by
      rintro _ ⟨v, rfl⟩
      have hv : v ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hv
      obtain ⟨q, hq, w, hw, rfl⟩ := hv
      refine ⟨⟨q, hq⟩, ?_⟩
      have hw0 : E.act y1 w = 0 := by rw [← hker_eq_range] at hw; exact hw
      rw [map_add, hw0, add_zero]
    -- Linear equivalence Q0 ≃ₗ[k] range (m_{y1})
    let φ1 : Q0 →ₗ[k] LinearMap.range (E.act y1) :=
      (E.act y1).codRestrict (LinearMap.range (E.act y1)) (fun v => ⟨v, rfl⟩) ∘ₗ Q0.subtype
    have hφ1_bij : Function.Bijective φ1 := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hsub : E.act y1 (a.1 - b.1) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
        exact sub_eq_zero.mp (hmy1_inj (a - b) hsub)
      · rintro ⟨r, hr⟩
        obtain ⟨q, hq⟩ := hmy1_surj r hr
        exact ⟨q, Subtype.ext hq⟩
    let e1 : Q0 ≃ₗ[k] LinearMap.range (E.act y1) := LinearEquiv.ofBijective φ1 hφ1_bij
    -- Define the quotient exterior module structure on Q0 (for all of V, using d_z = πQ ∘ m_z|_{Q0})
    have hπQ_gr : ∀ j v, v ∈ E.grade j → (πQ v : M) ∈ E.grade j := by
      intro j v hv
      have hv2 : v ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hv2
      obtain ⟨q, hq, r, hr, rfl⟩ := hv2
      have hsum : extGradeProj E j q + extGradeProj E j r = q + r := by
        rw [← map_add, extGradeProj_of_mem_same E hv]
      have hπ : (πQ (q + r) : M) = extGradeProj E j q := by
        rw [← hsum, map_add, Submodule.projectionOnto_apply_left hcompl ⟨_, hQ0_gr j q hq⟩,
          Submodule.projectionOnto_apply_right hcompl ⟨_, hR_gr j r hr⟩, add_zero]
      rw [hπ]
      exact extGradeProj_mem E j q
    let dMap : V →ₗ[k] Module.End k Q0 :=
      { toFun := fun z => πQ ∘ₗ (E.act z ∘ₗ Q0.subtype)
        map_add' := fun z1 z2 => by ext q; simp [map_add]
        map_smul' := fun c z => by ext q; simp [map_smul] }
    -- Off-diagonal map a_z : Q0 →ₗ[k] Q0 with m_z q = d_z q + m_{y1} (a_z q)
    let πR : M →ₗ[k] LinearMap.range (E.act y1) :=
      (LinearMap.range (E.act y1)).projectionOnto Q0 hcompl.symm
    let aMap : V → Module.End k Q0 := fun z =>
      e1.symm.toLinearMap ∘ₗ πR ∘ₗ (E.act z ∘ₗ Q0.subtype)
    have hsplit_act : ∀ z (q : Q0),
        E.act z q.1 = (dMap z q : M) + E.act y1 (aMap z q : M) := by
      intro z q
      have hmem : E.act z q.1 ∈ Q0 ⊔ LinearMap.range (E.act y1) := by
        rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, hu, r, hr, heq⟩ := hmem
      have hdq : (dMap z q : M) = u := by
        change (πQ (E.act z q.1) : M) = u
        rw [← heq, map_add, Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩,
          Submodule.projectionOnto_apply_right hcompl ⟨r, hr⟩, add_zero]
      have haq : E.act y1 (aMap z q : M) = r := by
        have hπr : πR (E.act z q.1) = ⟨r, hr⟩ := by
          rw [← heq, map_add, Submodule.projectionOnto_apply_right hcompl.symm ⟨u, hu⟩,
            Submodule.projectionOnto_apply_left hcompl.symm ⟨r, hr⟩, zero_add]
        have happly := congrArg Subtype.val (e1.apply_symm_apply ⟨r, hr⟩)
        change E.act y1 (e1.symm (πR (E.act z q.1)) : M) = r
        rw [hπr]
        exact happly
      rw [hdq, haq, heq]
    -- On range (m_{y1}): m_z (m_{y1} q) = - m_{y1} (d_z q)
    have hact_on_R : ∀ z (q : Q0),
        E.act z (E.act y1 q.1) = - E.act y1 (dMap z q : M) := by
      intro z q
      have hanti := LinearMap.congr_fun (act_anticomm E z y1) q.1
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at hanti
      have h1 : E.act z (E.act y1 q.1) = - E.act y1 (E.act z q.1) :=
        eq_neg_of_add_eq_zero_left hanti
      rw [h1, hsplit_act z q, map_add]
      have hsq : E.act y1 (E.act y1 (aMap z q : M)) = 0 := by
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero y1) (aMap z q : M)
      rw [hsq, add_zero]
    -- Deduce d_z^2 = 0 and a_z * d_z = d_z * a_z
    have hd_sq : ∀ z, dMap z * dMap z = 0 := by
      intro z
      ext q
      have hsq0 : E.act z (E.act z q.1) = 0 := by
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero z) q.1
      rw [hsplit_act z q, map_add, hsplit_act z (dMap z q), hact_on_R z (aMap z q)] at hsq0
      have hmemQ : (dMap z (dMap z q) : M) ∈ Q0 := (dMap z (dMap z q)).2
      have hmemR : E.act y1 (aMap z (dMap z q) : M) + (- E.act y1 (dMap z (aMap z q) : M)) ∈
          LinearMap.range (E.act y1) :=
        Submodule.add_mem _ ⟨_, rfl⟩ (Submodule.neg_mem _ ⟨_, rfl⟩)
      have hmemR' : (dMap z (dMap z q) : M) ∈ LinearMap.range (E.act y1) := by
        have : (dMap z (dMap z q) : M) =
            -(E.act y1 (aMap z (dMap z q) : M) + -E.act y1 (dMap z (aMap z q) : M)) := by
          rw [add_assoc] at hsq0
          exact eq_neg_of_add_eq_zero_left hsq0
        rw [this]
        exact Submodule.neg_mem _ hmemR
      exact Submodule.disjoint_def.mp hcompl.disjoint _ hmemQ hmemR'
    have ha_comm_d : ∀ z, aMap z * dMap z = dMap z * aMap z := by
      intro z
      ext q
      have hsq0 : E.act z (E.act z q.1) = 0 := by
        simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero z) q.1
      rw [hsplit_act z q, map_add, hsplit_act z (dMap z q), hact_on_R z (aMap z q)] at hsq0
      have hd2 : (dMap z (dMap z q) : M) = 0 := by
        have h := LinearMap.congr_fun (hd_sq z) q
        exact congrArg Subtype.val h
      rw [hd2, zero_add] at hsq0
      have hsub : E.act y1 ((aMap z (dMap z q) : M) - (dMap z (aMap z q) : M)) = 0 := by
        rw [map_sub]
        simpa [sub_eq_add_neg] using hsq0
      have hdiff0 := hmy1_inj (aMap z (dMap z q) - dMap z (aMap z q)) hsub
      exact congrArg Subtype.val (sub_eq_zero.mp hdiff0)
    -- Construct the ExteriorGradedModule on Q0
    let Q0grade : ℤ → Submodule k Q0 := fun j => (E.grade j).comap Q0.subtype
    have hQ0grade_int : DirectSum.IsInternal Q0grade := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · rw [iSupIndep_def]
        intro j
        rw [Submodule.disjoint_def]
        intro q hqj hqrest
        apply Subtype.ext
        have h1 : (q : M) ∈ E.grade j := hqj
        have h2 : (q : M) ∈ ⨆ i ≠ j, E.grade i := by
          have hle : (⨆ i ≠ j, Q0grade i).map Q0.subtype ≤ ⨆ i ≠ j, E.grade i := by
            rw [Submodule.map_iSup]
            refine iSup_le fun i => ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hi => ?_
            exact le_iSup_of_le i (le_iSup_of_le hi (Submodule.map_comap_le _ _))
          exact hle ⟨q, hqrest, rfl⟩
        have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
          E.grade_internal).1
        exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind j) q.1 h1 h2
      · rw [eq_top_iff]
        intro q _
        have hsum : ∑ j ∈ E.supp, (⟨extGradeProj E j q.1, hQ0_gr j q.1 q.2⟩ : Q0) = q := by
          apply Subtype.ext
          simp [sum_extGradeProj E q.1]
        rw [← hsum]
        apply Submodule.sum_mem
        intro j _
        exact Submodule.mem_iSup_of_mem j (extGradeProj_mem E j q.1)
    let EQ0 : ExteriorGradedModule k n V Q0 :=
      { grade := Q0grade
        grade_internal := hQ0grade_int
        supp := E.supp
        grade_eq_bot := fun j hj => by
          rw [eq_bot_iff]; intro q hq; apply Subtype.ext
          have hbot := E.grade_eq_bot j hj; exact (Submodule.mem_bot k).mp (hbot ▸ hq)
        act := dMap
        act_grade := fun z j q hq => hπQ_gr (j + n) (E.act z q.1) (E.act_grade z j q.1 hq)
        act_sq_zero := hd_sq }
    -- Prove every nonzero z ∈ span (range b') is acyclic on EQ0 via eigenvalue test!
    have hacyc' : ∀ z ∈ Submodule.span k (Set.range b'), z ≠ 0 → EQ0.IsAcyclic z := by
      intro z hz_mem hz_ne
      by_contra hnot_acyc
      -- Form the homology quotient H = ker (dMap z) ⧸ (range (dMap z)).comap (ker (dMap z)).subtype
      set Kz := LinearMap.ker (dMap z)
      set Bz := (LinearMap.range (dMap z)).comap Kz.subtype
      have hH_nontriv : Nontrivial (Kz ⧸ Bz) := by
        have hnot_le : ¬ Kz ≤ LinearMap.range (dMap z) := hnot_acyc
        have hnot_top : Bz ≠ ⊤ := by
          intro htop
          apply hnot_le
          intro x hx
          have hmem : (⟨x, hx⟩ : Kz) ∈ Bz := by rw [htop]; trivial
          exact hmem
        exact Submodule.Quotient.nontrivial_iff.mpr hnot_top
      -- aMap z preserves Kz and Bz, hence induces aBar : End_k (Kz ⧸ Bz)
      have ha_Kz : ∀ x ∈ Kz, aMap z x ∈ Kz := by
        intro x hx
        change dMap z (aMap z x) = 0
        have hc := LinearMap.congr_fun (ha_comm_d z) x
        simp only [mul_apply_eq_comp] at hc
        have hx0 : dMap z x = 0 := hx
        rw [← hc, hx0, map_zero]
      let aK : Module.End k Kz := (aMap z).restrict ha_Kz
      have ha_Bz : Bz ≤ Bz.comap aK := by
        rintro ⟨x, hx⟩ ⟨u, hu⟩
        change aMap z x ∈ LinearMap.range (dMap z)
        refine ⟨aMap z u, ?_⟩
        have hc := LinearMap.congr_fun (ha_comm_d z) u
        simp only [mul_apply_eq_comp] at hc
        rw [← hc, hu]; rfl
      let aBar : Module.End k (Kz ⧸ Bz) :=
        Submodule.mapQ Bz Bz aK ha_Bz
      -- Over algebraically closed k, aBar has an eigenvalue μ!
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue aBar
      obtain ⟨vH, hvH⟩ := hμ.exists_hasEigenvector
      have hvH_ne : vH ≠ 0 := hvH.2
      have hvH_eig : aBar vH = μ • vH := hvH.apply_eq_smul
      -- Lift vH to q ∈ Kz \ range (dMap z)
      obtain ⟨⟨q, hqK⟩, rfl⟩ := Submodule.mkQ_surjective Bz vH
      have hq_not_range : q ∉ LinearMap.range (dMap z) := by
        intro hmem
        apply hvH_ne
        exact (Submodule.Quotient.mk_eq_zero Bz).mpr hmem
      have hq_eig : aMap z q - μ • q ∈ LinearMap.range (dMap z) := by
        have h1 : aBar (Submodule.mkQ Bz ⟨q, hqK⟩) - μ • Submodule.mkQ Bz ⟨q, hqK⟩ = 0 :=
          sub_eq_zero.mpr hvH_eig
        have h2 : Submodule.mkQ Bz (aK ⟨q, hqK⟩ - μ • ⟨q, hqK⟩) = 0 := by
          rw [map_sub, map_smul]; exact h1
        exact (Submodule.Quotient.mk_eq_zero Bz).mp h2
      obtain ⟨r, hr_eq⟩ := hq_eig
      -- Set t = -μ; then z + t • y1 ≠ 0 and m_{z + t • y1} kills q + m_{y1} r!
      let t : k := -μ
      have hzty_mem : z + t • y1 ∈ Submodule.span k (Set.range b) := by
        have hsub : Submodule.span k (Set.range b') ≤ Submodule.span k (Set.range b) := by
          apply Submodule.span_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨i.succ, rfl⟩
        exact Submodule.add_mem _ (hsub hz_mem) (Submodule.smul_mem _ t hy1_mem)
      have hzty_ne : z + t • y1 ≠ 0 := by
        intro hzero
        have hy_in_b' : t • y1 ∈ Submodule.span k (Set.range b') := by
          have : t • y1 = -z := eq_neg_of_add_eq_zero_right hzero
          rw [this]; exact Submodule.neg_mem _ hz_mem
        by_cases ht0 : t = 0
        · rw [ht0, zero_smul, add_zero] at hzero
          exact hz_ne hzero
        · have hy1_in : y1 ∈ Submodule.span k (Set.range b') := by
            have := Submodule.smul_mem _ t⁻¹ hy_in_b'
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
          have hdisj := hlin.notMem_span_image (show (0 : Fin (s + 1)) ∉ ({i : Fin (s + 1) | i ≠ 0} : Set (Fin (s + 1))) by simp)
          apply hdisj
          have hrange_eq : Set.range b' = b '' {i : Fin (s + 1) | i ≠ 0} := by
            ext x; constructor
            · rintro ⟨i, rfl⟩; exact ⟨i.succ, Fin.succ_ne_zero i, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              refine ⟨i.pred hi, ?_⟩
              simp [b']
          rwa [← hrange_eq]
      let v : M := q.1 + E.act y1 r.1
      have hv_ker : E.act (z + t • y1) v = 0 := by
        simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        rw [hsplit_act z q, hact_on_R z r]
        have hdq0 : (dMap z q : M) = 0 := congrArg Subtype.val hqK
        have hsq_r : E.act y1 (E.act y1 r.1) = 0 := by
          simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero y1) r.1
        rw [hdq0, zero_add, hsq_r, smul_zero, add_zero]
        have hcomb : E.act y1 (aMap z q : M) + t • E.act y1 q.1 + -(E.act y1 (dMap z r : M)) =
            E.act y1 ((aMap z q - μ • q - dMap z r : Q0) : M) := by
          simp only [Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul, t, neg_smul]
          abel
        calc
          E.act y1 (aMap z q : M) + t • E.act y1 q.1 + -(E.act y1 (dMap z r : M)) =
            E.act y1 ((aMap z q - μ • q - dMap z r : Q0) : M) := hcomb
          _ = 0 := by rw [hr_eq, sub_self, Submodule.coe_zero, map_zero]
      -- By acyclicity of z + t • y1, v = m_{z + t • y1} w for some w ∈ M!
      obtain ⟨w, hw_eq⟩ := hacyc (z + t • y1) hzty_mem hzty_ne hv_ker
      have hwUF : w ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hwUF
      obtain ⟨u, hu, wR, hwR, rfl⟩ := hwUF
      obtain ⟨w0, rfl⟩ := hmy1_surj wR hwR
      -- Apply πQ to hw_eq: Q0-component of m_{z + t • y1}(u + m_{y1} w0) is dMap z u!
      have hact_w : E.act (z + t • y1) (u + E.act y1 w0.1) =
          (dMap z ⟨u, hu⟩ : M) +
          (E.act y1 (aMap z ⟨u, hu⟩ : M) + (-E.act y1 (dMap z w0 : M)) + t • E.act y1 u) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        have hsq_w : E.act y1 (E.act y1 w0.1) = 0 := by
          simpa [mul_apply_eq_comp] using LinearMap.congr_fun (E.act_sq_zero y1) w0.1
        rw [hsplit_act z ⟨u, hu⟩, hact_on_R z w0, hsq_w, smul_zero, add_zero]
        abel
      have hπ_lhs : πQ (E.act (z + t • y1) (u + E.act y1 w0.1)) = dMap z ⟨u, hu⟩ := by
        rw [hact_w, map_add, Submodule.projectionOnto_apply_left hcompl (dMap z ⟨u, hu⟩)]
        have hmemR : E.act y1 (aMap z ⟨u, hu⟩ : M) + (-E.act y1 (dMap z w0 : M)) +
            t • E.act y1 u ∈ LinearMap.range (E.act y1) :=
          Submodule.add_mem _ (Submodule.add_mem _ ⟨_, rfl⟩ (Submodule.neg_mem _ ⟨_, rfl⟩))
            (Submodule.smul_mem _ _ ⟨_, rfl⟩)
        rw [Submodule.projectionOnto_apply_right hcompl ⟨_, hmemR⟩, add_zero]
      have hπ_rhs : πQ v = q := by
        change πQ (q.1 + E.act y1 r.1) = q
        rw [map_add, Submodule.projectionOnto_apply_left hcompl q,
          Submodule.projectionOnto_apply_right hcompl ⟨_, ⟨r.1, rfl⟩⟩, add_zero]
      have hq_eq_du : dMap z ⟨u, hu⟩ = q := by
        rw [← hπ_lhs, hw_eq, hπ_rhs]
      exact hq_not_range ⟨⟨u, hu⟩, hq_eq_du⟩
    -- Apply induction hypothesis to EQ0 and b'!
    have hlin' : LinearIndependent k b' := hlin.comp Fin.succ (Fin.succ_injective s)
    obtain ⟨Q', hQ'_gr, hQ'_int, hQ'_inj⟩ :=
      exterior_free_of_rank_one_acyclic EQ0 b' hlin' hacyc'
    -- Lift Q' ≤ Q0 to Q = Q'.map Q0.subtype ≤ M!
    let Q : Submodule k M := Q'.map Q0.subtype
    -- Helper: how wordOp b S acts on q ∈ Q0
    -- For S' : Finset (Fin s), wordOp b (S'.map succ) q = (EQ0.wordOp b' S' q : M) + r (r ∈ range m_{y1})
    -- And wordOp b (insert 0 (S'.map succ)) q = m_{y1} (EQ0.wordOp b' S' q : M) (up to sign (-1)^{|S'|}? Wait: 0 is FIRST in List.finRange (s+1), so m_{y1} is on the LEFT!)
    have hword_succ : ∀ (S' : Finset (Fin s)) (q : Q0),
        πQ (E.wordOp b (S'.map ⟨Fin.succ, Fin.succ_injective s⟩) q.1) = EQ0.wordOp b' S' q := by
      -- Prove by induction on any list L of Fin s
      have hlist : ∀ (L : List (Fin s)) (q : Q0),
          πQ ((L.foldr (fun i acc => E.act (b i.succ) * acc) 1) q.1) =
          (L.foldr (fun i acc => dMap (b' i) * acc) 1) q := by
        intro L
        induction L with
        | nil => intro q; simp [πQ, Submodule.projectionOnto_apply_left hcompl q]
        | cons i L ih =>
          intro q
          simp only [List.foldr_cons, mul_apply_eq_comp]
          set w : M := (L.foldr (fun j acc => E.act (b j.succ) * acc) 1) q.1
          have hwUF : w ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
          rw [Submodule.mem_sup] at hwUF
          obtain ⟨u, hu, r, hr, heq⟩ := hwUF
          have hπw : πQ w = ⟨u, hu⟩ := by
            rw [← heq, map_add, Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩,
              Submodule.projectionOnto_apply_right hcompl ⟨r, hr⟩, add_zero]
          obtain ⟨r0, rfl⟩ := hmy1_surj r hr
          rw [← heq, map_add, hsplit_act (b i.succ) ⟨u, hu⟩, hact_on_R (b i.succ) r0]
          rw [map_add, map_add, Submodule.projectionOnto_apply_left hcompl (dMap (b i.succ) ⟨u, hu⟩),
            Submodule.projectionOnto_apply_right hcompl ⟨_, ⟨_, rfl⟩⟩,
            Submodule.projectionOnto_apply_right hcompl ⟨_, Submodule.neg_mem _ ⟨_, rfl⟩⟩,
            add_zero, add_zero]
          rw [← hπw, ih q]
      intro S' q
      have hfilt : ((List.finRange (s + 1)).filter
          (· ∈ S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) =
          ((List.finRange s).filter (· ∈ S')).map Fin.succ := by
        rw [List.finRange_succ, List.filter_cons]
        have h0not : (0 : Fin (s + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective s⟩ := by
          simp
        simp only [decide_eq_false h0not, Bool.false_eq_true, ↓reduceIte, List.filter_map]
        congr 1
        have hp : ((fun x => decide (x ∈ S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) ∘ Fin.succ) = (fun i => decide (i ∈ S')) := by funext i; simp
        rw [hp]
      unfold ExteriorGradedModule.wordOp
      rw [hfilt, List.foldr_map]
      exact hlist ((List.finRange s).filter (· ∈ S')) q
    have hword_zero : ∀ (S' : Finset (Fin s)) (q : Q0),
        E.wordOp b (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) q.1 =
        E.act y1 (EQ0.wordOp b' S' q : M) := by
      intro S' q
      have hfilt : ((List.finRange (s + 1)).filter
          (· ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))) =
          0 :: ((List.finRange s).filter (· ∈ S')).map Fin.succ := by
        rw [List.finRange_succ, List.filter_cons]
        simp only [Finset.mem_insert_self, decide_true, ↓reduceIte, List.filter_map]
        congr 2
        have hp : ((fun x => decide (x ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))) ∘ Fin.succ) = (fun i => decide (i ∈ S')) := by funext i; simp [Fin.succ_ne_zero]
        rw [hp]
      unfold ExteriorGradedModule.wordOp
      rw [hfilt, List.foldr_cons, mul_apply_eq_comp]
      set w : M := (((List.finRange s).filter (· ∈ S')).map Fin.succ).foldr
        (fun i acc => E.act (b i) * acc) 1 q.1
      have hw_eq : w = E.wordOp b (S'.map ⟨Fin.succ, Fin.succ_injective s⟩) q.1 := by
        unfold ExteriorGradedModule.wordOp
        have hf : ((List.finRange (s + 1)).filter
            (· ∈ S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) =
            ((List.finRange s).filter (· ∈ S')).map Fin.succ := by
          rw [List.finRange_succ, List.filter_cons]
          have h0not : (0 : Fin (s + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective s⟩ := by simp
          simp only [decide_eq_false h0not, Bool.false_eq_true, ↓reduceIte, List.filter_map]
          congr 1
          have hp : ((fun x => decide (x ∈ S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) ∘ Fin.succ) = (fun i => decide (i ∈ S')) := by funext i; simp
          rw [hp]
        rw [hf]
      have hwUF : w ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hwUF
      obtain ⟨u, hu, r, hr, heq⟩ := hwUF
      have hπw : πQ w = ⟨u, hu⟩ := by
        rw [← heq, map_add, Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩,
          Submodule.projectionOnto_apply_right hcompl ⟨r, hr⟩, add_zero]
      have hr0 : E.act y1 r = 0 := by rw [← hker_eq_range] at hr; exact hr
      rw [← heq, map_add, hr0, add_zero]
      have hu_eq : (⟨u, hu⟩ : Q0) = EQ0.wordOp b' S' q := by
        rw [← hπw, hw_eq, hword_succ S' q]
      exact congrArg (fun x : Q0 => E.act y1 x.1) hu_eq
    -- Helper to split any S : Finset (Fin (s+1)) into (0 ∈ S) and S' : Finset (Fin s)
    let tailSet : Finset (Fin (s + 1)) → Finset (Fin s) :=
      fun S => Finset.univ.filter (fun i : Fin s => i.succ ∈ S)
    have hS_no0 : ∀ S : Finset (Fin (s + 1)), (0 : Fin (s + 1)) ∉ S →
        S = (tailSet S).map ⟨Fin.succ, Fin.succ_injective s⟩ := by
      intro S h0
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0]
      · intro i; simp [tailSet]
    have hS_has0 : ∀ S : Finset (Fin (s + 1)), (0 : Fin (s + 1)) ∈ S →
        S = insert 0 ((tailSet S).map ⟨Fin.succ, Fin.succ_injective s⟩) := by
      intro S h0
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0]
      · intro i; simp [tailSet, Fin.succ_ne_zero]
    -- Now verify the 3 conditions of IsFreeOverExterior for Q = Q'.map Q0.subtype!
    refine ⟨Q, ?_, ?_, ?_⟩
    · -- Q is graded
      apply le_antisymm
      · rintro _ ⟨q, hq', rfl⟩
        rw [hQ'_gr] at hq'
        induction hq' using Submodule.iSup_induction' with
        | mem j x hx => exact Submodule.mem_iSup_of_mem j ⟨⟨x, hx.1, rfl⟩, hx.2⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      · exact iSup_le fun j => inf_le_left
    · -- DirectSum.IsInternal
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · -- Independence: if ∑_S wordOp b S q_S = 0 (q_S ∈ Q), show every term is 0!
        rw [iSupIndep_def]
        intro S
        rw [Submodule.disjoint_def]
        intro x hxS hxrest
        -- Express x = wordOp b S qS, and x = ∑_{T ≠ S} wordOp b T qT
        rcases hxS with ⟨_, ⟨qS, hqS', rfl⟩, rfl⟩
        -- Use πQ and e1.symm!
        -- Wait: simpler to use DirectSum.IsInternal directly via coeLinearMap injectivity!
        have hdecomp : ∀ (f : Finset (Fin (s + 1)) → Q'),
            (∑ T : Finset (Fin (s + 1)), E.wordOp b T (f T : M)) = 0 →
            ∀ T, E.wordOp b T (f T : M) = 0 := by
          intro f hsum
          -- First apply πQ to hsum! Every term with 0 ∈ T lies in range m_{y1}, so πQ kills it!
          have hπsum : ∑ S' : Finset (Fin s),
              EQ0.wordOp b' S' (f (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)).1 = 0 := by
            have h1 := congrArg πQ hsum
            rw [map_sum, map_zero] at h1
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin (s + 1)) => (0 : Fin (s + 1)) ∈ T)] at h1
            have h0part : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (s + 1)) => (0 : Fin (s + 1)) ∈ T),
                πQ (E.wordOp b T (f T : M)) = 0 := by
              apply Finset.sum_eq_zero
              intro T hT
              have h0T : (0 : Fin (s + 1)) ∈ T := (Finset.mem_filter.mp hT).2
              rw [hS_has0 T h0T, hword_zero]
              exact Submodule.projectionOnto_apply_right hcompl ⟨_, ⟨_, rfl⟩⟩
            rw [h0part, zero_add] at h1
            rw [← h1]
            symm
            refine Finset.sum_bij (fun T _ => tailSet T) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro T1 hT1 T2 hT2 heq
              have h1' : (0 : Fin (s + 1)) ∉ T1 := (Finset.mem_filter.mp hT1).2
              have h2' : (0 : Fin (s + 1)) ∉ T2 := (Finset.mem_filter.mp hT2).2
              rw [hS_no0 T1 h1', hS_no0 T2 h2', heq]
            · intro S' _
              refine ⟨S'.map ⟨Fin.succ, Fin.succ_injective s⟩, ?_, ?_⟩
              · simp
              · ext i; simp [tailSet]
            · intro T hT
              have h0T : (0 : Fin (s + 1)) ∉ T := (Finset.mem_filter.mp hT).2
              have hTeq := hS_no0 T h0T
              have h1 : E.wordOp b T (f T : M) = E.wordOp b ((tailSet T).map ⟨Fin.succ, Fin.succ_injective s⟩) (f ((tailSet T).map ⟨Fin.succ, Fin.succ_injective s⟩) : M) := by rw [← hTeq]
              rw [h1, hword_succ]
          -- By independence of EQ0.wordOp b' on Q', every f (S'.map succ) = 0!
          have hf_no0 : ∀ S' : Finset (Fin s), f (S'.map ⟨Fin.succ, Fin.succ_injective s⟩) = 0 := by
            intro S'
            have hind' := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
              hQ'_int).1
            have hterm0 : EQ0.wordOp b' S' (f (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)).1 = 0 := by
              have hsplit_s := Finset.add_sum_erase Finset.univ
                (fun T : Finset (Fin s) => EQ0.wordOp b' T (f (T.map ⟨Fin.succ, Fin.succ_injective s⟩)).1)
                (Finset.mem_univ S')
              rw [hπsum] at hsplit_s
              have hmem1 : EQ0.wordOp b' S' (f (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)).1 ∈
                  Q'.map (EQ0.wordOp b' S') := ⟨_, (f _).2, rfl⟩
              have hmem2 : EQ0.wordOp b' S' (f (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)).1 ∈
                  ⨆ T ≠ S', Q'.map (EQ0.wordOp b' T) := by
                rw [eq_neg_of_add_eq_zero_left hsplit_s]
                apply Submodule.neg_mem
                apply Submodule.sum_mem
                intro T hT
                have hne : T ≠ S' := (Finset.mem_erase.mp hT).1
                exact Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hne ⟨_, (f _).2, rfl⟩)
              exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind' S') _ hmem1 hmem2
            exact Subtype.ext (hQ'_inj S' _ (f _).2 hterm0)
          -- Now all terms with 0 ∉ T vanish in hsum, leaving only terms with 0 ∈ T!
          have h0sum : E.act y1 (∑ S' : Finset (Fin s),
              (EQ0.wordOp b' S' (f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))).1 : M)) = 0 := by
            rw [map_sum]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin (s + 1)) => (0 : Fin (s + 1)) ∈ T)] at hsum
            have hno0_sum : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (s + 1)) => ¬ (0 : Fin (s + 1)) ∈ T),
                E.wordOp b T (f T : M) = 0 := by
              apply Finset.sum_eq_zero
              intro T hT
              have h0T : (0 : Fin (s + 1)) ∉ T := (Finset.mem_filter.mp hT).2
              have hTeq := hS_no0 T h0T
              have hfT : f T = 0 := by rw [hTeq]; exact hf_no0 (tailSet T)
              rw [hfT]; simp
            rw [hno0_sum, add_zero] at hsum
            rw [← hsum]
            symm
            refine Finset.sum_bij (fun T _ => tailSet T) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro T1 hT1 T2 hT2 heq
              have h1' : (0 : Fin (s + 1)) ∈ T1 := (Finset.mem_filter.mp hT1).2
              have h2' : (0 : Fin (s + 1)) ∈ T2 := (Finset.mem_filter.mp hT2).2
              rw [hS_has0 T1 h1', hS_has0 T2 h2', heq]
            · intro S' _
              refine ⟨insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩), ?_, ?_⟩
              · simp
              · ext i; simp [tailSet, Fin.succ_ne_zero]
            · intro T hT
              have h0T : (0 : Fin (s + 1)) ∈ T := (Finset.mem_filter.mp hT).2
              have hTeq := hS_has0 T h0T
              have h1 : E.wordOp b T (f T : M) = E.wordOp b (insert 0 ((tailSet T).map ⟨Fin.succ, Fin.succ_injective s⟩)) (f (insert 0 ((tailSet T).map ⟨Fin.succ, Fin.succ_injective s⟩)) : M) := by rw [← hTeq]
              rw [h1, hword_zero]
          -- Since m_{y1} is injective on Q0, the sum inside Q0 is 0!
          have hsumQ0 : ∑ S' : Finset (Fin s),
              EQ0.wordOp b' S' (f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))).1 = 0 := by
            apply hmy1_inj
            simpa using h0sum
          have hf_has0 : ∀ S' : Finset (Fin s), f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)) = 0 := by
            intro S'
            have hind' := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
              hQ'_int).1
            have hterm0 : EQ0.wordOp b' S' (f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))).1 = 0 := by
              have hsplit_s := Finset.add_sum_erase Finset.univ
                (fun T : Finset (Fin s) => EQ0.wordOp b' T (f (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective s⟩))).1)
                (Finset.mem_univ S')
              rw [hsumQ0] at hsplit_s
              have hmem1 : EQ0.wordOp b' S' (f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))).1 ∈
                  Q'.map (EQ0.wordOp b' S') := ⟨_, (f _).2, rfl⟩
              have hmem2 : EQ0.wordOp b' S' (f (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))).1 ∈
                  ⨆ T ≠ S', Q'.map (EQ0.wordOp b' T) := by
                rw [eq_neg_of_add_eq_zero_left hsplit_s]
                apply Submodule.neg_mem
                apply Submodule.sum_mem
                intro T hT
                have hne : T ≠ S' := (Finset.mem_erase.mp hT).1
                exact Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hne ⟨_, (f _).2, rfl⟩)
              exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind' S') _ hmem1 hmem2
            exact Subtype.ext (hQ'_inj S' _ (f _).2 hterm0)
          intro T
          by_cases h0T : (0 : Fin (s + 1)) ∈ T
          · rw [hS_has0 T h0T, hf_has0 (tailSet T)]; simp
          · rw [hS_no0 T h0T, hf_no0 (tailSet T)]; simp
        -- Express hxrest as a finite sum over T ≠ S of elements in Q.map (wordOp b T)
        have hex_sum : ∀ y ∈ ⨆ T ≠ S, Q.map (E.wordOp b T),
            ∃ g : Finset (Fin (s + 1)) → Q', g S = 0 ∧
              y = ∑ T : Finset (Fin (s + 1)), E.wordOp b T (g T : M) := by
          intro y hy
          induction hy using Submodule.iSup_induction' with
          | mem T z hz =>
            induction hz using Submodule.iSup_induction' with
            | mem hTS w hw =>
              rcases hw with ⟨_, ⟨qT, hqT', rfl⟩, rfl⟩
              refine ⟨fun U => if U = T then ⟨qT, hqT'⟩ else 0, by simp [Ne.symm hTS], ?_⟩
              rw [Finset.sum_eq_single T]
              · simp
              · intro U _ hUT; simp [hUT]
              · intro hnot; exact absurd (Finset.mem_univ T) hnot
            | zero => exact ⟨0, rfl, by simp⟩
            | add u v _ _ ihu ihv =>
              obtain ⟨gu, hguS, rfl⟩ := ihu
              obtain ⟨gv, hgvS, rfl⟩ := ihv
              refine ⟨gu + gv, by simp [hguS, hgvS], ?_⟩
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro U _; simp [map_add]
          | zero => exact ⟨0, rfl, by simp⟩
          | add u v _ _ ihu ihv =>
            obtain ⟨gu, hguS, rfl⟩ := ihu
            obtain ⟨gv, hgvS, rfl⟩ := ihv
            refine ⟨gu + gv, by simp [hguS, hgvS], ?_⟩
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro U _; simp [map_add]
        obtain ⟨g, hgS, hgeq⟩ := hex_sum _ hxrest
        let f : Finset (Fin (s + 1)) → Q' := fun T => if T = S then ⟨qS, hqS'⟩ else -g T
        have hfsum : ∑ T : Finset (Fin (s + 1)), E.wordOp b T (f T : M) = 0 := by
          have h1 : ∑ T : Finset (Fin (s + 1)), E.wordOp b T (f T : M) =
              E.wordOp b S qS.1 - ∑ T : Finset (Fin (s + 1)), E.wordOp b T (g T : M) := by
            rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
            have hSterm : E.wordOp b S qS.1 =
                E.wordOp b S (f S : M) + -(E.wordOp b S (g S : M)) := by
              simp [f, hgS]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
            simp only [f, ↓reduceIte, hgS, ZeroMemClass.coe_zero, map_zero, neg_zero, zero_add]
            congr 1
            apply Finset.sum_congr rfl
            intro T hT
            have hTS : T ≠ S := (Finset.mem_erase.mp hT).1
            simp [hTS]
          rw [h1, ← hgeq]; exact sub_self _
        have hzero := hdecomp f hfsum S
        simpa [f] using hzero
      · -- Spanning: ⨆ S, Q.map (wordOp b S) = ⊤
        rw [eq_top_iff]
        intro x _
        -- First show range (m_{y1}) ≤ ⨆ S, Q.map (wordOp b S)
        have hR_le_Q0 : ∀ q : Q0, E.act y1 q.1 ∈ ⨆ S : Finset (Fin (s + 1)), Q.map (E.wordOp b S) := by
          intro q
          have htop' := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
            hQ'_int).2
          have hq_mem : q ∈ ⨆ S' : Finset (Fin s), Q'.map (EQ0.wordOp b' S') := by
            rw [htop']; trivial
          induction hq_mem using Submodule.iSup_induction' with
          | mem S' u hu =>
            rcases hu with ⟨w, hw', rfl⟩
            apply Submodule.mem_iSup_of_mem (insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective s⟩))
            exact ⟨w.1, ⟨w, hw', rfl⟩, hword_zero S' w⟩
          | zero => simp
          | add u v _ _ hu hv => rw [Submodule.coe_add, map_add]; exact Submodule.add_mem _ hu hv
        have hR_le : LinearMap.range (E.act y1) ≤ ⨆ S : Finset (Fin (s + 1)), Q.map (E.wordOp b S) := by
          intro r hr
          obtain ⟨q, rfl⟩ := hmy1_surj r hr
          exact hR_le_Q0 q
        -- Now decompose x = q + r with q ∈ Q0, r ∈ range (m_{y1})
        have hxUF : x ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hxUF
        obtain ⟨q, hq, r, hr, rfl⟩ := hxUF
        apply Submodule.add_mem _ _ (hR_le hr)
        -- Express q ∈ Q0 via hQ'_int, and each term differs from E.wordOp b (S'.map succ) by range m_{y1}!
        have htop' := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
          hQ'_int).2
        have hq_mem : (⟨q, hq⟩ : Q0) ∈ ⨆ S' : Finset (Fin s), Q'.map (EQ0.wordOp b' S') := by
          rw [htop']; trivial
        have hq_mem_prop : ∀ q0 : Q0, q0 ∈ ⨆ S' : Finset (Fin s), Q'.map (EQ0.wordOp b' S') →
            (q0 : M) ∈ ⨆ S : Finset (Fin (s + 1)), Q.map (E.wordOp b S) := by
          intro q0 hq0
          induction hq0 using Submodule.iSup_induction' with
          | mem S' u hu =>
            rcases hu with ⟨w, hw', rfl⟩
            set zM : M := E.wordOp b (S'.map ⟨Fin.succ, Fin.succ_injective s⟩) w.1
            have hz_sub : zM - (EQ0.wordOp b' S' w : M) ∈ LinearMap.range (E.act y1) := by
              have hzUF : zM ∈ Q0 ⊔ LinearMap.range (E.act y1) := by rw [hcompl.sup_eq_top]; trivial
              rw [Submodule.mem_sup] at hzUF
              obtain ⟨u1, hu1, r1, hr1, heq⟩ := hzUF
              have hπz : πQ zM = ⟨u1, hu1⟩ := by
                rw [← heq, map_add, Submodule.projectionOnto_apply_left hcompl ⟨u1, hu1⟩,
                  Submodule.projectionOnto_apply_right hcompl ⟨r1, hr1⟩, add_zero]
              have hu1_eq : u1 = (EQ0.wordOp b' S' w : M) := by
                have h := hword_succ S' w
                change πQ zM = _ at h
                rw [hπz] at h
                exact congrArg Subtype.val h
              rw [← heq, hu1_eq]
              simpa using hr1
            have hrewrite : (EQ0.wordOp b' S' w : M) = zM - (zM - (EQ0.wordOp b' S' w : M)) := by abel
            rw [hrewrite]
            apply Submodule.sub_mem
            · apply Submodule.mem_iSup_of_mem (S'.map ⟨Fin.succ, Fin.succ_injective s⟩)
              exact ⟨w.1, ⟨w, hw', rfl⟩, rfl⟩
            · exact hR_le hz_sub
          | zero => simp
          | add u v _ _ hu hv => rw [Submodule.coe_add]; exact Submodule.add_mem _ hu hv
        exact hq_mem_prop ⟨q, hq⟩ hq_mem
    · -- Injectivity of wordOp b S on Q
      intro S x hx hzero
      rcases hx with ⟨q, hq', rfl⟩
      by_cases h0S : (0 : Fin (s + 1)) ∈ S
      · change E.wordOp b S q.1 = 0 at hzero
        rw [hS_has0 S h0S, hword_zero] at hzero
        have hq0 := hQ'_inj (tailSet S) q hq' (hmy1_inj _ hzero)
        exact congrArg Subtype.val hq0
      · change E.wordOp b S q.1 = 0 at hzero
        rw [hS_no0 S h0S] at hzero
        have hπ0 := congrArg πQ hzero
        rw [hword_succ, map_zero] at hπ0
        have hq0 := hQ'_inj (tailSet S) q hq' hπ0
        exact congrArg Subtype.val hq0

/-- Consequence of exterior freeness: `dim_k M = 2^s * dim_k Q`, hence `2^s ∣ dim_k M`,
and if `M` is nontrivial then `2^s ≤ dim_k M`. -/
theorem finrank_eq_two_pow_mul_of_isFreeOverExterior {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] {s : ℕ} (E : ExteriorGradedModule k n V M) (b : Fin s → V)
    (hfree : E.IsFreeOverExterior b) :
    ∃ d : ℕ, Module.finrank k M = 2 ^ s * d := by
  obtain ⟨Q, _, hint, hinj⟩ := hfree
  refine ⟨Module.finrank k Q, ?_⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun S : Finset (Fin s) => Q.map (E.wordOp b S))) hint
  rw [← e.finrank_eq]
  -- finrank of DirectSum over Fintype is sum of finranks
  have hsum : Module.finrank k (DirectSum (Finset (Fin s)) (fun S => Q.map (E.wordOp b S))) =
      ∑ S : Finset (Fin s), Module.finrank k (Q.map (E.wordOp b S)) := by
    let e2 := DirectSum.linearEquivFunOnFintype k (Finset (Fin s))
      (fun S => Q.map (E.wordOp b S))
    rw [e2.finrank_eq, Module.finrank_pi_fintype]
  rw [hsum]
  have heach : ∀ S : Finset (Fin s), Module.finrank k (Q.map (E.wordOp b S)) = Module.finrank k Q := by
    intro S
    have hf : Function.Injective ((E.wordOp b S).domRestrict Q) := by
      intro x y hxy
      apply Subtype.ext
      have h0 : E.wordOp b S (x.1 - y.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (hinj S (x.1 - y.1) (Submodule.sub_mem Q x.2 y.2) h0)
    have hrange : LinearMap.range ((E.wordOp b S).domRestrict Q) = Q.map (E.wordOp b S) := by
      ext x; simp [Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hf
  simp [heach, Fintype.card_finset, Fintype.card_fin]

/-- **Theorem 7.1 (`au:split:main`)**:
Let `M` be a finite-dimensional graded `Λ V`-module over an algebraically closed field `k`,
with odd generator degree `n`, and let `B : ℤ → Submodule k (Module.Dual k V)` be a family
of functional subspaces such that every functional `φ ∈ B j` nonvanishing on `y ∈ V`
forces exactness `E.IsExactAt y j` (supplied by the cyclic subgroup norm identity).
For any `s`-dimensional subspace `span(b) ⊆ V` (`b : Fin s → V` linearly independent):
1. If `B j` separates every nonzero `y ∈ span(b)` for every occupied degree `j`, then
   `M` is free over `Λ(span b)`.
2. If `χ(M) = 0` and `B d ⊔ B e` separates every nonzero `y ∈ span(b)` for every occupied
   even degree `d` and occupied odd degree `e`, then `M` is free over `Λ(span b)`. -/
theorem theorem_split_main [IsAlgClosed k] {M : Type*} [AddCommGroup M] [Module k M]
    [Module.Finite k M] {s : ℕ} (E : ExteriorGradedModule k n V M)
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
    E.IsFreeOverExterior b := by
  refine exterior_free_of_rank_one_acyclic E b hlin ?_
  intro y hy_mem hy_ne
  rcases hcond with h1 | ⟨hn, hchi, h2⟩
  · rw [isAcyclic_iff_forall_isExactAt]
    intro j _
    by_cases hbot : E.grade j = ⊥
    · intro x ⟨_, hx⟩; rw [hbot] at hx; rw [hx]; exact Submodule.zero_mem _
    · exact hB_exact j y (h1 j hbot y hy_mem hy_ne)
  · refine isAcyclic_of_eulerChar_zero_of_paired E hn hchi y ?_
    intro d e hd he hd_ne he_ne
    obtain ⟨φ, hφ, hφy⟩ := h2 d e hd he hd_ne he_ne y hy_mem hy_ne
    rw [Submodule.mem_sup] at hφ
    obtain ⟨φ1, hφ1, φ2, hφ2, rfl⟩ := hφ
    by_cases h1 : φ1 y ≠ 0
    · exact Or.inl (hB_exact d y ⟨φ1, hφ1, h1⟩)
    · push Not at h1
      have h2' : φ2 y ≠ 0 := by
        intro h2z
        apply hφy
        simp [h1, h2z]
      exact Or.inr (hB_exact e y ⟨φ2, hφ2, h2'⟩)

end RankOneDetection

end CarlssonOddPrime
