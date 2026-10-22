/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Set.Card

import HypergraphRemovalLemma.Bounds
import HypergraphRemovalLemma.MapCount
import HypergraphRemovalLemma.Partite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Positivity.Finset

/-!
# The removal lemma for set families

Let `ℱ` be a family of subsets of a finite type `W` and `𝒢` a family of subsets of a finite type
`V`. A map `x : W → V` is a homomorphism from `ℱ` to `𝒢` if `x '' s ∈ 𝒢` for every `s ∈ ℱ`.

## Main statements

* `exists_subset_ncard_le_forall_exists_image_mem_of_ncard_le`: if every member of `ℱ` has at
  most `k` elements and there are at most `|V| ^ |W| / ack (2 * |W| + 11) (|W| + ⌈1 / ε⌉₊)`
  homomorphisms from `ℱ` to `𝒢`, then there is `D ⊆ 𝒢` with `|D| ≤ ε |V| ^ k` such that every
  homomorphism maps a member of `ℱ` onto a member of `D`.
-/

public section

open Finset

namespace HypergraphRemovalLemma

universe u v

variable {W : Type u} {V : Type v} {ℱ : Set (Set W)} {𝒢 : Set (Set V)}

/-- The maps that send `s` into `𝒢`. -/
private def homsAt (𝒢 : Set (Set V)) (s : Finset W) : Set (W → V) := {x | x '' (s : Set W) ∈ 𝒢}

private lemma dependsOn_homsAt (s : Finset W) : DependsOn (· ∈ homsAt 𝒢 s) (s : Set W) := by
  intro x y h
  simp [homsAt, Set.image_congr h]

variable [Fintype W]

/-- The members of `ℱ`, as finite sets. -/
private noncomputable def members (ℱ : Set (Set W)) : Finset (Finset W) :=
  open Classical in {s | (s : Set W) ∈ ℱ}

private lemma setOf_forall_members_subset :
    {x : W → V | ∀ s ∈ members ℱ, x ∈ homsAt 𝒢 s} ⊆ {x | ∀ s ∈ ℱ, x '' s ∈ 𝒢} := by
  intro x hx s hs
  simpa [homsAt] using hx s.toFinite.toFinset (by simpa [members] using hs)

private lemma card_members_le (ℱ : Set (Set W)) :
    (#(members ℱ) : ℝ) ≤ 2 ^ Fintype.card W := by
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_finset (α := W))

/-- The sets removed from `𝒢`: the images of `s` under the maps removed at `s`. -/
private def removed (𝒢 : Set (Set V)) (ℱ : Set (Set W)) (S' : Finset W → Set (W → V)) :
    Set (Set V) :=
  ⋃ s ∈ members ℱ, (fun x : W → V ↦ x '' (s : Set W)) '' (homsAt 𝒢 s \ S' s)

private lemma removed_subset (S' : Finset W → Set (W → V)) : removed 𝒢 ℱ S' ⊆ 𝒢 := by
  refine Set.iUnion₂_subset ?_
  intro s _
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact hx

private lemma ncard_removed_le [Fintype V] {S' : Finset W → Set (W → V)} {ε : ℝ} {k : ℕ}
    (hε : 0 < ε) (hV : 0 < Fintype.card V) (hk : ∀ s ∈ ℱ, s.ncard ≤ k)
    (hdep : ∀ s ∈ members ℱ, DependsOn (· ∈ S' s) (s : Set W))
    (hcard : ∀ s ∈ members ℱ,
      (homsAt 𝒢 s \ S' s).ncard ≤ ε / 2 ^ Fintype.card W * Fintype.card V ^ Fintype.card W) :
    (removed 𝒢 ℱ S').ncard ≤ ε * Fintype.card V ^ k := by
  refine (Nat.cast_le.mpr (set_ncard_biUnion_le _ _)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (ε / 2 ^ Fintype.card W * (Fintype.card V : ℝ) ^ k) ?_).trans ?_
  · intro s hs
    refine ncard_image_image_le (dependsOn_mem_diff (dependsOn_homsAt s) (hdep s hs))
      (by positivity) hV ?_ (hcard s hs)
    simpa using hk s (by simpa [members] using hs)
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_members_le ℱ) (by positivity)).trans_eq ?_
    field_simp

/-- **The removal lemma for set families.** Let `V` be finite, `ℱ` a family of subsets of `W`,
each with at most `k` elements, and `𝒢` a family of subsets of `V`. If at most
`|V| ^ |W| / ack (2 * |W| + 11) (|W| + ⌈1 / ε⌉₊)` maps `x : W → V` send every member of `ℱ` onto
a member of `𝒢`, then there is `D ⊆ 𝒢` with `|D| ≤ ε |V| ^ k` such that every such map sends a
member of `ℱ` onto a member of `D`. -/
lemma exists_subset_ncard_le_forall_exists_image_mem_of_ncard_le {W : Type u} [Fintype W] {ε : ℝ}
    (hε : 0 < ε) {V : Type v} [Fintype V] (ℱ : Set (Set W)) (𝒢 : Set (Set V)) {k : ℕ}
    (hk : ∀ s ∈ ℱ, s.ncard ≤ k)
    (hcount : {x : W → V | ∀ s ∈ ℱ, x '' s ∈ 𝒢}.ncard ≤ (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 11) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ D ⊆ 𝒢, D.ncard ≤ ε * Fintype.card V ^ k ∧
      ∀ x : W → V, (∀ s ∈ ℱ, x '' s ∈ 𝒢) → ∃ s ∈ ℱ, x '' s ∈ D := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · refine ⟨∅, Set.empty_subset _, by simpa using by positivity, ?_⟩
    intro x hx
    refine absurd hx (Set.eq_empty_iff_forall_notMem.mp (eq_empty_of_ncard_lt_one (Set.toFinite _)
      (hcount.trans_lt ?_)) x)
    rw [hV, Nat.cast_zero, div_lt_one (by exact_mod_cast ack_pos _ _)]
    exact (pow_le_one₀ le_rfl zero_le_one).trans_lt (by exact_mod_cast one_lt_ack_succ_left _ _)
  · obtain ⟨S', hS', hx⟩ := exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_ncard_le
      (ε := ε / 2 ^ Fintype.card W) (by positivity) (members ℱ) (homsAt 𝒢)
      (fun s _ ↦ dependsOn_homsAt s)
      ((Nat.cast_le.mpr (Set.ncard_le_ncard setOf_forall_members_subset)).trans
        (hcount.trans (div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast ack_pos _ _)
          (by exact_mod_cast ack_ceil_div_two_pow_le hε (by grind)))))
    choose _ hdep hcard using hS'
    refine ⟨removed 𝒢 ℱ S', removed_subset S', ncard_removed_le hε hV hk hdep hcard, ?_⟩
    intro x hx'
    obtain ⟨s, hs, hxs⟩ := hx x
    have hs' : (s : Set W) ∈ ℱ := by simpa [members] using hs
    exact ⟨s, hs', Set.mem_biUnion hs ⟨x, ⟨hx' s hs', hxs⟩, rfl⟩⟩

end HypergraphRemovalLemma
