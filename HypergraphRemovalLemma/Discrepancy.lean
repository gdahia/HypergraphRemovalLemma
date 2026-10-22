/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.CondExp

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Discrepancy and the energy increment

Let `J` and `V` be finite types. A set of maps `J → V` depends only on `e ⊆ J` if membership in it
is determined by the restriction of the map to `e`. A *system of families* assigns to every
`f ⊆ J` a finite family `ℬ f` of sets of maps, each depending only on `f`.

For `e ⊆ J`, the faces of `e` are the sets `e.erase k` with `k ∈ e`. A set `A` has small
`e`-discrepancy with respect to a family `𝒮` if `ind A - condExp 𝒮 (ind A)` does not correlate
with any set of the form `⋂ k ∈ e, u k`, where `u k` depends only on the face `e.erase k`.

## Main definitions

* `Supported ℬ`: every member of `ℬ f` depends only on `f`.
* `lower ℬ e`: the union of the families of the faces of `e`.
* `addFaces ℬ e u`: the system `ℬ` with `u k` added to the family of `e.erase k`, for `k ∈ e`.
* `DiscrepancyLE e A 𝒮 κ`: the `e`-discrepancy of `A` with respect to `𝒮` is at most `κ`.
* `totalEnergy 𝓔 T ℬ`: the sum over `e ∈ 𝓔` and `A ∈ T e` of the energy of `lower ℬ e` with
  respect to `A`.

## Main statements

* `exists_totalEnergy_add_sq_le`: if `A` has `e`-discrepancy more than `δ` with respect to
  `lower ℬ e`, then adding one set to the family of each face of `e` increases the total energy by
  `δ ^ 2`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

variable {J V : Type*} [Fintype J] [DecidableEq J] [DecidableEq V]
  {ℬ ℬ' : Finset J → Finset (Finset (J → V))} {𝓔 : Finset (Finset J)}
  {T : Finset J → Finset (Finset (J → V))} {𝒮 : Finset (Finset (J → V))} {A : Finset (J → V)}
  {e f : Finset J} {δ κ κ' : ℝ}

/-! ### Systems of families -/

/-- A system of families is supported if every member of `ℬ f` depends only on `f`. -/
def Supported (ℬ : Finset J → Finset (Finset (J → V))) : Prop :=
  ∀ f, ∀ s ∈ ℬ f, DependsOn (· ∈ s) f

/-- The union of the families of the faces of `e`. -/
def lower (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J) : Finset (Finset (J → V)) :=
  e.biUnion fun k ↦ ℬ (e.erase k)

lemma lower_mono (h : ℬ ≤ ℬ') (e : Finset J) : lower ℬ e ⊆ lower ℬ' e :=
  biUnion_mono fun k _ ↦ h (e.erase k)

lemma lower_congr (h : ∀ k ∈ e, ℬ (e.erase k) = ℬ' (e.erase k)) : lower ℬ e = lower ℬ' e :=
  biUnion_congr rfl h

/-- The system `ℬ` with the set `u k` added to the family of the face `e.erase k`, for every
`k ∈ e`. -/
def addFaces (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J) (u : J → Finset (J → V))
    (f : Finset J) : Finset (Finset (J → V)) :=
  ℬ f ∪ {k ∈ e | e.erase k = f}.image u

lemma le_addFaces (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J)
    (u : J → Finset (J → V)) : ℬ ≤ addFaces ℬ e u :=
  fun _ ↦ subset_union_left

lemma Supported.addFaces {u : J → Finset (J → V)} (hℬ : Supported ℬ)
    (hu : ∀ k ∈ e, DependsOn (· ∈ u k) (e.erase k)) : Supported (addFaces ℬ e u) := by
  intro f s hs
  obtain hs | hs := mem_union.mp hs
  · exact hℬ f s hs
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
    obtain ⟨hke, rfl⟩ := mem_filter.mp hk
    exact hu k hke

lemma card_addFaces_le (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J)
    (u : J → Finset (J → V)) (f : Finset J) : #(addFaces ℬ e u f) ≤ #(ℬ f) + 1 := by
  apply (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans _) _)
  rw [card_le_one]
  intro k hk k' hk'
  obtain ⟨hk, hkf⟩ := mem_filter.mp hk
  obtain ⟨hk', hkf'⟩ := mem_filter.mp hk'
  exact e.erase_injOn hk hk' (hkf.trans hkf'.symm)

lemma addFaces_eq_self (ℬ : Finset J → Finset (Finset (J → V))) (u : J → Finset (J → V))
    (h : #f + 1 ≠ #e) : addFaces ℬ e u f = ℬ f := by
  rw [addFaces, filter_eq_empty_iff.mpr, image_empty, union_empty]
  intro k hk
  grind [card_erase_of_mem]

lemma mem_lower_addFaces (ℬ : Finset J → Finset (Finset (J → V))) (u : J → Finset (J → V))
    {k : J} (hk : k ∈ e) : u k ∈ lower (addFaces ℬ e u) e :=
  mem_biUnion.mpr ⟨k, hk, mem_union_right _ (mem_image_of_mem _ (by simp [hk]))⟩

/-! ### Discrepancy -/

variable [Fintype V]

/-- The `e`-discrepancy of `A` with respect to `𝒮` is at most `κ`: the function
`ind A - condExp 𝒮 (ind A)` has correlation at most `κ` with every intersection of sets `u k`,
`k ∈ e`, where `u k` depends only on the face `e.erase k`. -/
def DiscrepancyLE (e : Finset J) (A : Finset (J → V)) (𝒮 : Finset (Finset (J → V))) (κ : ℝ) :
    Prop :=
  ∀ u : J → Finset (J → V), (∀ k ∈ e, DependsOn (· ∈ u k) (e.erase k)) →
    |𝔼 x, (ind A x - condExp 𝒮 (ind A) x) * ind {x | ∀ k ∈ e, x ∈ u k} x| ≤ κ

lemma DiscrepancyLE.mono (h : DiscrepancyLE e A 𝒮 κ) (hκ : κ ≤ κ') : DiscrepancyLE e A 𝒮 κ' :=
  fun u hu ↦ (h u hu).trans hκ

/-! ### Total energy -/

/-- The sum over `e ∈ 𝓔` and `A ∈ T e` of the energy of `lower ℬ e` with respect to `A`. -/
noncomputable def totalEnergy (𝓔 : Finset (Finset J)) (T : Finset J → Finset (Finset (J → V)))
    (ℬ : Finset J → Finset (Finset (J → V))) : ℝ :=
  ∑ e ∈ 𝓔, ∑ A ∈ T e, energy (lower ℬ e) (ind A)

lemma totalEnergy_nonneg (𝓔 : Finset (Finset J)) (T ℬ : Finset J → Finset (Finset (J → V))) :
    0 ≤ totalEnergy 𝓔 T ℬ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ energy_nonneg _ _

lemma totalEnergy_le (𝓔 : Finset (Finset J)) (T ℬ : Finset J → Finset (Finset (J → V))) :
    totalEnergy 𝓔 T ℬ ≤ ∑ e ∈ 𝓔, (#(T e) : ℝ) := by
  apply sum_le_sum
  intro e _
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  apply sum_le_sum
  intro A _
  exact energy_ind_le_one _ A

lemma sum_energy_sub_le_totalEnergy_sub (T : Finset J → Finset (Finset (J → V))) (h : ℬ ≤ ℬ')
    (he : e ∈ 𝓔) :
    ∑ A ∈ T e, (energy (lower ℬ' e) (ind A) - energy (lower ℬ e) (ind A)) ≤
      totalEnergy 𝓔 T ℬ' - totalEnergy 𝓔 T ℬ := by
  simp_rw [totalEnergy, ← sum_sub_distrib]
  apply single_le_sum (f := fun e ↦ ∑ A ∈ T e,
    (energy (lower ℬ' e) (ind A) - energy (lower ℬ e) (ind A))) _ he
  intro e _
  apply sum_nonneg
  intro A _
  exact sub_nonneg.mpr (energy_mono _ (lower_mono h e))

lemma energy_sub_le_totalEnergy_sub (h : ℬ ≤ ℬ') (he : e ∈ 𝓔) (hA : A ∈ T e) :
    energy (lower ℬ' e) (ind A) - energy (lower ℬ e) (ind A) ≤
      totalEnergy 𝓔 T ℬ' - totalEnergy 𝓔 T ℬ := by
  apply le_trans _ (sum_energy_sub_le_totalEnergy_sub T h he)
  apply single_le_sum (f := fun A ↦ energy (lower ℬ' e) (ind A) - energy (lower ℬ e) (ind A)) _ hA
  intro A _
  exact sub_nonneg.mpr (energy_mono _ (lower_mono h e))

/-- If `A` has `e`-discrepancy more than `δ` with respect to `lower ℬ e`, then adding one set to
the family of each face of `e` increases the total energy by `δ ^ 2`. -/
lemma exists_totalEnergy_add_sq_le (hℬ : Supported ℬ) (he : e ∈ 𝓔) (hA : A ∈ T e) (hδ : 0 ≤ δ)
    (h : ¬DiscrepancyLE e A (lower ℬ e) δ) :
    ∃ ℬ', ℬ ≤ ℬ' ∧ Supported ℬ' ∧ (∀ f, #(ℬ' f) ≤ #(ℬ f) + 1) ∧
      (∀ f, #f + 1 ≠ #e → ℬ' f = ℬ f) ∧ totalEnergy 𝓔 T ℬ + δ ^ 2 ≤ totalEnergy 𝓔 T ℬ' := by
  simp only [DiscrepancyLE, not_forall, not_le] at h
  obtain ⟨u, hu, h⟩ := h
  refine ⟨addFaces ℬ e u, le_addFaces ℬ e u, hℬ.addFaces hu, card_addFaces_le ℬ e u,
    fun f hf ↦ addFaces_eq_self ℬ u hf, ?_⟩
  rw [← le_sub_iff_add_le']
  apply le_trans _ (energy_sub_le_totalEnergy_sub (le_addFaces ℬ e u) he hA)
  apply le_trans _ (sq_expect_sub_condExp_mul_ind_le (ind A)
    (lower_mono (le_addFaces ℬ e u) e) (U := {x | ∀ k ∈ e, x ∈ u k}) _)
  · rw [← sq_abs (𝔼 x, _)]
    exact pow_le_pow_left₀ hδ h.le 2
  · intro x y hy
    simp only [mem_filter_univ]
    grind [mem_lower_addFaces]

end HypergraphRemovalLemma
