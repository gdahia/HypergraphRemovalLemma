/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averages over spaces of maps

For finite types `K` and `V`, the average of a function over `K → V` is the expectation when the
values of the map are chosen independently and uniformly in `V`. This file contains the changes of
variables used in the counting lemma.

## Main statements

* `expect_comp_injective`: the average of `F (v ∘ ι)` over `v : K' → V` is the average of `F` over
  `K → V`, when `ι : K → K'` is injective.
* `expect_sumElim`: the average over `J ⊕ K → V` is the iterated average over `J → V` and `K → V`.
* `expect_piecewise_comp`: if `π : K → J` is injective on `s`, the average over `v : K → V` can be
  computed by choosing the values of `v` on `s` as `x ∘ π` for `x : J → V`.
-/

public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

variable {J K K' V : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype K']
  [DecidableEq K'] [Fintype V]

/-- The average over `J ⊕ K → V` is the iterated average over `J → V` and `K → V`. -/
lemma expect_sumElim (F : (J ⊕ K → V) → ℝ) :
    𝔼 y, F y = 𝔼 x : J → V, 𝔼 w : K → V, F (Sum.elim x w) := by
  rw [← expect_product' (f := fun x w ↦ F (Sum.elim x w)), univ_product_univ]
  apply Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow J K V)
  intro y
  congr
  ext (j | k) <;> rfl

/-- Composition with an injective map of the index sets preserves the average. -/
lemma expect_comp_injective [Nonempty V] {ι : K → K'} (hι : Function.Injective ι)
    (F : (K → V) → ℝ) :
    𝔼 v' : K' → V, F (v' ∘ ι) = 𝔼 v, F v := by
  let e : (K' → V) ≃ (K → V) × ({k' // k' ∉ Set.range ι} → V) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range ι) fun _ ↦ V).trans
      (((Equiv.ofInjective ι hι).arrowCongr (.refl V)).symm.prodCongr (.refl _))
  refine (Fintype.expect_equiv e _ (fun (v, _) ↦ F v) ?_).trans ?_
  · intro v'
    congr
  · rw [← univ_product_univ, expect_product' (f := fun v _ ↦ F v)]
    simp

/-- If `π` is injective on `s`, the average over `v : K → V` can be computed by choosing the
values of `v` on `s` as `x ∘ π`, for `x : J → V`, and the other values independently. -/
lemma expect_piecewise_comp [Nonempty V] {π : K → J} {s : Finset K} (hπ : Set.InjOn π s)
    (F : (K → V) → ℝ) :
    𝔼 v, F v = 𝔼 x : J → V, 𝔼 w : K → V, F (s.piecewise (x ∘ π) w) := by
  have hσ : Function.Injective fun k ↦ if k ∈ s then (Sum.inl (π k) : J ⊕ K) else Sum.inr k := by
    intro k k'
    grind [hπ.eq_iff]
  rw [← expect_comp_injective hσ, expect_sumElim]
  congr! 4 with x _ w
  ext k
  by_cases hk : k ∈ s <;> simp [hk]

end HypergraphRemovalLemma
