/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting maps between finite types

Let `W` and `V` be finite types.

## Main statements

* `ncard_restrict_image_mul`: a set `T` of maps `W → V` that depends only on `s ⊆ W` has
  `|V| ^ (|W| - |s|)` times as many elements as it has restrictions to `s`.
* `ncard_image_image_le`: if moreover `|T| ≤ c |V| ^ |W|` and `|s| ≤ k`, then the maps of `T` have
  at most `c |V| ^ k` distinct images of `s`.
* `ncard_not_injective_mul_le`: at most `|W| ^ 2 |V| ^ (|W| - 1)` maps `W → V` are not injective.
* `ncard_forall_mem_and_not_injective_mul_le`: the same for the maps with values in a finite set.
-/

public section

open Finset Function

namespace HypergraphRemovalLemma

/-- A finite set with fewer than one element is empty. -/
lemma eq_empty_of_ncard_lt_one {α : Type*} {T : Set α} (hT : T.Finite) (h : (T.ncard : ℝ) < 1) :
    T = ∅ :=
  (Set.ncard_eq_zero hT).mp (Nat.lt_one_iff.mp (by exact_mod_cast h))

variable {W V : Type*}

/-- The difference of two sets of maps that depend only on `s` depends only on `s`. -/
lemma dependsOn_mem_diff {A B : Set (W → V)} {s : Set W} (hA : DependsOn (· ∈ A) s)
    (hB : DependsOn (· ∈ B) s) : DependsOn (· ∈ A \ B) s :=
  fun _ _ h ↦ congrArg₂ (· ∧ ¬ ·) (hA h) (hB h)

variable [Fintype W]

section Fintype

variable [Fintype V] {T : Set (W → V)} {s : Finset W}

/-- A set of maps `W → V` that depends only on `s` has `|V| ^ (|W| - |s|)` times as many elements
as it has restrictions to `s`. -/
lemma ncard_restrict_image_mul (hT : DependsOn (· ∈ T) s) :
    (s.restrict '' T).ncard * Fintype.card V ^ (Fintype.card W - #s) = T.ncard := by
  classical
  rw [← Set.ncard_image_of_injective T (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ ↦ V).injective]
  trans ((s.restrict '' T) ×ˢ (Set.univ : Set ({w // w ∉ s} → V))).ncard
  · simp [Set.ncard_prod]
  congr 1
  ext ⟨y, z⟩
  simp only [Set.mem_prod, Set.mem_image, Set.mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ ↦ V).symm (s.restrict x, z), ?_,
      Equiv.apply_symm_apply _ _⟩
    refine (hT ?_).mpr hx
    intro i hi
    simp [mem_coe.mp hi]
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, congrArg Prod.fst h⟩

omit [Fintype W] [Fintype V] in
/-- The maps of a set have at most as many distinct images of `s` as restrictions to `s`. -/
lemma ncard_image_image_le_ncard_restrict_image [Finite V] (T : Set (W → V)) (s : Finset W) :
    ((fun x : W → V ↦ x '' (s : Set W)) '' T).ncard ≤ (s.restrict '' T).ncard := by
  refine (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := Set.range))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, (Set.image_eq_range x s).symm⟩

/-- If a set `T` of maps `W → V` depends only on `s`, with `|s| ≤ k`, and has at most
`c |V| ^ |W|` elements, then its maps have at most `c |V| ^ k` distinct images of `s`. -/
lemma ncard_image_image_le (hT : DependsOn (· ∈ T) s) {c : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (hV : 0 < Fintype.card V) (hs : #s ≤ k)
    (hT' : T.ncard ≤ c * Fintype.card V ^ Fintype.card W) :
    ((fun x : W → V ↦ x '' (s : Set W)) '' T).ncard ≤ c * Fintype.card V ^ k := by
  refine (Nat.cast_le.mpr (ncard_image_image_le_ncard_restrict_image T s)).trans ?_
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hV) hs) hc)
  refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.mpr hV) (Fintype.card W - #s))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (card_le_univ s)]
  exact_mod_cast (ncard_restrict_image_mul hT).symm ▸ hT'

/-- At most `|V| ^ (|W| - 1)` maps `W → V` take the same value at two given distinct points. -/
lemma ncard_setOf_apply_eq_le {a b : W} (hab : a ≠ b) :
    {x : W → V | x a = x b}.ncard ≤ Fintype.card V ^ (Fintype.card W - 1) := by
  classical
  refine (Set.ncard_le_ncard_of_injOn (t := Set.univ) (fun x (w : {w // w ≠ a}) ↦ x w)
    (fun _ _ ↦ Set.mem_univ _) ?_).trans_eq (by simp)
  intro x hx y hy hxy
  ext w
  by_cases hw : w = a
  · rw [hw, hx.out, hy.out]
    exact congrFun hxy ⟨b, hab.symm⟩
  · exact congrFun hxy ⟨w, hw⟩

/-- At most `|W| ^ 2 |V| ^ (|W| - 1)` maps `W → V` are not injective. -/
lemma ncard_not_injective_le :
    {x : W → V | ¬ Injective x}.ncard ≤
      Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 1) := by
  classical
  refine (Set.ncard_le_ncard (t := ⋃ p ∈ (univ : Finset W).offDiag,
    (fun (a, b) ↦ {x : W → V | x a = x b}) p) ?_).trans ?_
  · intro x hx
    obtain ⟨a, b, hab, hne⟩ := not_injective_iff.mp hx
    simpa using ⟨a, b, hne, hab⟩
  · refine (set_ncard_biUnion_le _ _).trans
      ((sum_le_card_nsmul _ _ (Fintype.card V ^ (Fintype.card W - 1)) ?_).trans ?_)
    · rintro ⟨a, b⟩ hab
      exact ncard_setOf_apply_eq_le (by simpa using hab)
    · rw [smul_eq_mul, offDiag_card, card_univ, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- The number of non-injective maps `W → V`, in the form used to compare it with `|V| ^ |W|`. -/
lemma ncard_not_injective_mul_le :
    {x : W → V | ¬ Injective x}.ncard * Fintype.card V ≤
      Fintype.card W ^ 2 * Fintype.card V ^ Fintype.card W := by
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW | hW
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    simp [Function.injective_of_subsingleton]
  · refine (Nat.mul_le_mul_right _ ncard_not_injective_le).trans_eq ?_
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hW]

end Fintype

omit [Fintype W] in
/-- The non-injective maps with values in `S` are the non-injective maps into the subtype. -/
lemma setOf_forall_mem_and_not_injective (S : Set V) :
    {φ : W → V | (∀ w, φ w ∈ S) ∧ ¬ Injective φ} =
      (fun x : W → S ↦ Subtype.val ∘ x) '' {x | ¬ Injective x} := by
  ext φ
  constructor
  · rintro ⟨hφ, hinj⟩
    exact ⟨fun w ↦ ⟨φ w, hφ w⟩, fun h ↦ hinj (Subtype.val_injective.comp h), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun w ↦ (x w).prop, fun h ↦ hx (Injective.of_comp h)⟩

/-- At most `|W| ^ 2 |S| ^ (|W| - 1)` maps from `W` to a finite set `S` are not injective. -/
lemma ncard_forall_mem_and_not_injective_mul_le {S : Set V} (hS : S.Finite) :
    {φ : W → V | (∀ w, φ w ∈ S) ∧ ¬ Injective φ}.ncard * S.ncard ≤
      Fintype.card W ^ 2 * S.ncard ^ Fintype.card W := by
  have := hS.fintype
  rw [setOf_forall_mem_and_not_injective, Set.ncard_image_of_injective _
    Subtype.val_injective.comp_left, ← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
  exact ncard_not_injective_mul_le

end HypergraphRemovalLemma
