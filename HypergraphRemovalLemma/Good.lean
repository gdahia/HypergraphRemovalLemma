/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Counting
public import HypergraphRemovalLemma.Discrepancy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Good points

Let `ℬ` be a system of families and let `𝒮' e` be a family for every `e ⊆ J`, to be thought of as
a refinement of `lower ℬ e`. A point `x` is *bad at `e`* if its atom `A` in `ℬ e` is sparse, that
is, the conditional density of `A` with respect to `lower ℬ e` is less than `ρ #e` at `x`, or
irregular, that is, the conditional expectations of `A` with respect to `𝒮' e` and `lower ℬ e`
differ by more than `η #e` in mean square on the atom of `x` in the families of the proper
subsets of `e`. Few points are bad, and the atoms of a point that is bad nowhere satisfy the
hypotheses of the counting lemma. This is Section 3 of Tao's paper.

## Main definitions

* `strictLower ℬ e`: the union of the families of the proper subsets of `e`.
* `fineError ℬ 𝒮 e A`: the difference of the conditional expectations of `A` with respect to `𝒮`
  and `lower ℬ e`.
* `bad ℬ 𝒮' ρ η e`: the set of points that are bad at `e`.

## Main statements

* `expect_ind_bad_le`: the density of the set of bad points.
* `Supported.dependsOn_bad`: the set of points that are bad at `e` depends only on `e`.
* `isRegularFamily_atom`: the atoms of a point that is bad nowhere form a regular family.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {ℬ 𝒮' : Finset J → Finset (Finset (J → V))} {𝒮 : Finset (Finset (J → V))} {ρ η : ℕ → ℝ}
  {κ : ℝ} {e : Finset J} {x y : J → V} {H : Finset (Finset J)}

/-! ### Bad points -/

/-- The union of the families of the proper subsets of `e`. -/
def strictLower (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J) :
    Finset (Finset (J → V)) :=
  e.ssubsets.biUnion ℬ

/-- The difference of the conditional expectations of `A` with respect to `𝒮` and
`lower ℬ e`. -/
noncomputable def fineError (ℬ : Finset J → Finset (Finset (J → V)))
    (𝒮 : Finset (Finset (J → V))) (e : Finset J) (A : Finset (J → V)) (x : J → V) : ℝ :=
  condExp 𝒮 (ind A) x - condExp (lower ℬ e) (ind A) x

/-- The points where the conditional density of `A` with respect to `lower ℬ e` is less than
`r`. -/
noncomputable def sparse (ℬ : Finset J → Finset (Finset (J → V))) (r : ℝ) (e : Finset J)
    (A : Finset (J → V)) : Finset (J → V) :=
  {x | condExp (lower ℬ e) (ind A) x < r}

/-- The points on whose atom in `strictLower ℬ e` the mean square of `fineError ℬ 𝒮 e A` is more
than `r`. -/
noncomputable def irregular (ℬ : Finset J → Finset (Finset (J → V)))
    (𝒮 : Finset (Finset (J → V))) (r : ℝ) (e : Finset J) (A : Finset (J → V)) :
    Finset (J → V) :=
  {x | r < condExp (strictLower ℬ e) (fun y ↦ fineError ℬ 𝒮 e A y ^ 2) x}

/-- The points that are bad at `e`: their atom in `ℬ e` is sparse or irregular at them. -/
noncomputable def bad (ℬ 𝒮' : Finset J → Finset (Finset (J → V))) (ρ η : ℕ → ℝ) (e : Finset J) :
    Finset (J → V) :=
  {x | x ∈ sparse ℬ (ρ #e) e (atom (ℬ e) x) ∨ x ∈ irregular ℬ (𝒮' e) (η #e) e (atom (ℬ e) x)}

lemma mem_bad : x ∈ bad ℬ 𝒮' ρ η e ↔ condExp (lower ℬ e) (ind (atom (ℬ e) x)) x < ρ #e ∨
    η #e < condExp (strictLower ℬ e) (fun y ↦ fineError ℬ (𝒮' e) e (atom (ℬ e) x) y ^ 2) x := by
  simp [bad, sparse, irregular]

lemma notMem_bad : x ∉ bad ℬ 𝒮' ρ η e ↔ ρ #e ≤ condExp (lower ℬ e) (ind (atom (ℬ e) x)) x ∧
    condExp (strictLower ℬ e) (fun y ↦ fineError ℬ (𝒮' e) e (atom (ℬ e) x) y ^ 2) x ≤ η #e := by
  simp [mem_bad]

/-- The density of the set of points that are bad at `e`. -/
lemma expect_ind_bad_le [Nonempty V] (ℬ 𝒮' : Finset J → Finset (Finset (J → V)))
    (hρ : 0 ≤ ρ #e) (hη : 0 < η #e) :
    𝔼 x, ind (bad ℬ 𝒮' ρ η e) x ≤ #(atoms (ℬ e)) * ρ #e +
      (∑ A ∈ atoms (ℬ e), 𝔼 x, fineError ℬ (𝒮' e) e A x ^ 2) / η #e := by
  rw [sum_div, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine (expect_le_expect (g := fun x ↦ ∑ A ∈ atoms (ℬ e), (ind A x *
    ind (sparse ℬ (ρ #e) e A) x + ind (irregular ℬ (𝒮' e) (η #e) e A) x)) ?_).trans ?_
  · intro x _
    refine (le_of_le_of_eq ?_ (sum_atoms_ind_mul (ℬ e) x fun A ↦ ind (sparse ℬ (ρ #e) e A) x +
      ind (irregular ℬ (𝒮' e) (η #e) e A) x).symm).trans (sum_le_sum ?_)
    · simp only [ind_apply, bad, mem_filter_univ]
      grind
    · intro A _
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left (ind_nonneg _ _) (ind_le_one _ _))
  · rw [expect_sum_comm]
    apply sum_le_sum
    intro A _
    rw [expect_add_distrib]
    exact add_le_add (expect_ind_mul_ind_condExp_lt_le _ A hρ)
      (expect_ind_lt_condExp_le _ hη fun _ ↦ sq_nonneg _)

/-! ### Dependence on the coordinates -/

lemma condExp_congr_atom (f : (J → V) → ℝ) (h : atom 𝒮 x = atom 𝒮 y) :
    condExp 𝒮 f x = condExp 𝒮 f y := by
  rw [condExp, h, condExp]

lemma atom_eq_of_dependsOn (h𝒮 : ∀ s ∈ 𝒮, DependsOn (· ∈ s) e) (hxy : ∀ j ∈ e, x j = y j) :
    atom 𝒮 x = atom 𝒮 y := by
  apply atom_eq_of_mem
  rw [mem_atom]
  intro s hs
  exact iff_of_eq (h𝒮 s hs hxy)

namespace Supported

variable (hℬ : Supported ℬ)
include hℬ

omit [Fintype V] in
lemma dependsOn_lower (e : Finset J) : ∀ s ∈ lower ℬ e, DependsOn (· ∈ s) e := by
  intro s hs
  obtain ⟨k, hk, hs⟩ := mem_biUnion.mp hs
  exact (hℬ _ s hs).mono (coe_subset.mpr (erase_subset k e))

omit [Fintype V] in
lemma dependsOn_strictLower (e : Finset J) : ∀ s ∈ strictLower ℬ e, DependsOn (· ∈ s) e := by
  intro s hs
  obtain ⟨f, hf, hs⟩ := mem_biUnion.mp hs
  exact (hℬ f s hs).mono (coe_subset.mpr (mem_ssubsets.mp hf).subset)

/-- The atoms of `ℬ e` depend only on `e`. -/
lemma dependsOn_atom (e : Finset J) (x : J → V) : DependsOn (· ∈ atom (ℬ e) x) e := by
  intro y z hyz
  simp only [mem_atom]
  exact propext (forall₂_congr fun s hs ↦ iff_congr (iff_of_eq (hℬ e s hs hyz)) .rfl)

/-- The set of points that are bad at `e` depends only on `e`. -/
lemma dependsOn_bad (𝒮' : Finset J → Finset (Finset (J → V))) (ρ η : ℕ → ℝ) (e : Finset J) :
    DependsOn (· ∈ bad ℬ 𝒮' ρ η e) e := by
  intro x y hxy
  simp [mem_bad, atom_eq_of_dependsOn (hℬ e) hxy,
    condExp_congr_atom _ (atom_eq_of_dependsOn (hℬ.dependsOn_lower e) hxy),
    condExp_congr_atom _ (atom_eq_of_dependsOn (hℬ.dependsOn_strictLower e) hxy)]

end Supported

/-! ### The regular family of a good point -/

lemma below_atom (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J) (x : J → V) :
    below (fun e ↦ atom (ℬ e) x) e = atom (strictLower ℬ e) x := by
  ext y
  simp [below, strictLower, mem_atom_biUnion, -mem_atom]

lemma mem_atom_lower_of_mem_below (h : y ∈ below (fun e ↦ atom (ℬ e) x) e) :
    y ∈ atom (lower ℬ e) x := by
  rw [below, mem_filter_univ] at h
  exact mem_atom_biUnion.mpr fun _ hk ↦ h _ (mem_ssubsets.mpr (erase_ssubset hk))

/-- The atoms of a point that is bad at no `e ∈ H` form a regular family, if the atoms of `ℬ e`
have discrepancy at most `κ` with respect to `𝒮' e`. -/
lemma isRegularFamily_atom (hℬ : Supported ℬ)
    (hdisc : ∀ e ∈ H, ∀ A ∈ atoms (ℬ e), DiscrepancyLE e A (𝒮' e) κ)
    (hx : ∀ e ∈ H, x ∉ bad ℬ 𝒮' ρ η e) :
    IsRegularFamily H (fun e ↦ atom (ℬ e) x)
      (fun e ↦ condExp (lower ℬ e) (ind (atom (ℬ e) x)) x) ρ η κ where
  dependsOn e _ := hℬ.dependsOn_atom e x
  le_p e he := by
    obtain ⟨h, -⟩ := notMem_bad.mp (hx e he)
    exact h
  p_le_one e _ := condExp_le_one _ (ind_le_one _) _
  exists_decomp e he := by
    refine ⟨fineError ℬ (𝒮' e) e (atom (ℬ e) x),
      fun y ↦ ind (atom (ℬ e) x) y - condExp (𝒮' e) (ind (atom (ℬ e) x)) y, ?_, ?_,
      hdisc e he _ (atom_mem_atoms (ℬ e) x)⟩
    · intro y hy
      rw [fineError, ← condExp_eq_of_mem _ (mem_atom_lower_of_mem_below hy)]
      ring
    · obtain ⟨-, h⟩ := notMem_bad.mp (hx e he)
      rw [below_atom, expect_mul_ind_atom]
      exact mul_le_mul_of_nonneg_right h (expect_nonneg fun _ _ ↦ ind_nonneg _ _)

end HypergraphRemovalLemma
