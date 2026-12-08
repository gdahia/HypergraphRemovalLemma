/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Nat.Prime.Defs

import HypergraphRemovalLemma.Corners
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.OrderOfElement

/-!
# Szemerédi's theorem in finite abelian groups

## Main statements

* `exists_add_single_mem_and_add_smul_mem`: if `|G|` is large, every set of at least
  `δ |G| ^ |κ|` points of `κ → G` contains a point `a` with `a + d eⱼ` for `j : κ` and
  `a + d vᵢ` for `i : ι`, for given vectors `vᵢ` of `κ → ℤ` and some `d ≠ 0`.
* `exists_ne_zero_injOn_forall_add_smul_mem_of_ack_le_card`: the multidimensional Szemerédi
  theorem. Let `S` be a finite set of points of `κ → ℤ` whose coordinates differ by less than the
  least prime factor of `|G|`. Every dense set of points of `κ → G` contains the distinct points
  `a + d s` for `s ∈ S`, for some `d ≠ 0`.
* `exists_ne_zero_injective_forall_add_nsmul_mem_of_ack_le_card`: Szemerédi's theorem. If `k` is
  at most the least prime factor of `|G|`, every dense subset of `G` contains an arithmetic
  progression of `k` distinct terms with common difference `d ≠ 0`.

The condition on the least prime factor of `|G|` makes the points distinct: without it, the
pattern can collapse, as in a group where `2 • d = 0` for every `d`.

## Proof

This is the proof of Mathlib's `roth_3ap_theorem` from the corners theorem. The points `x` of
`κ ⊕ ι → G` whose image `x|κ + ∑ i, x i • vᵢ` lies in `A` form a set `B` of the same density as
`A`, and a corner `x`, `x + d eₜ` of `B` is mapped to `a`, `a + d eⱼ` and `a + d vᵢ`.

## References

* Hillel Furstenberg, Yitzhak Katznelson, *An ergodic Szemerédi theorem for commuting
  transformations*, J. Analyse Math. 34 (1978), 275–291.
* József Solymosi, *A note on a question of Erdős and Graham*, Combin. Probab. Comput. 13 (2004),
  263–267.
-/

public section

open Finset

namespace HypergraphRemovalLemma

variable {κ ι G : Type*} [Fintype κ] [Fintype ι] [AddCommGroup G]

namespace Szemeredi

/-- The image of `x : κ ⊕ ι → G` in `κ → G`. -/
private def image (v : ι → κ → ℤ) (x : κ ⊕ ι → G) : κ → G :=
  (fun j ↦ x (.inl j)) + ∑ i, fun j ↦ v i j • x (.inr i)

omit [Fintype κ] in
private lemma image_sumElim (v : ι → κ → ℤ) (a : κ → G) (w : ι → G) :
    image v (Sum.elim a w) = a + ∑ i, fun j ↦ v i j • w i :=
  rfl

private lemma card_filter_image_mem [Fintype G] [DecidableEq κ] [DecidableEq ι] (v : ι → κ → ℤ)
    (A : Finset (κ → G)) [DecidablePred (image v · ∈ A)] :
    #{x | image v x ∈ A} = #A * Fintype.card G ^ Fintype.card ι := by
  classical
  rw [← Fintype.card_fun, ← card_univ, ← card_product]
  refine card_nbij' (fun x ↦ (image v x, fun i ↦ x (.inr i)))
    (fun (a, w) ↦ Sum.elim (a - ∑ i, fun j ↦ v i j • w i) w) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · rintro ⟨a, w⟩ hp
    obtain ⟨ha, -⟩ := mem_product.mp hp
    rw [mem_coe, mem_filter, image_sumElim, sub_add_cancel]
    exact ⟨mem_univ _, ha⟩
  · intro x _
    funext t
    cases t <;> simp [image]
  · rintro ⟨a, w⟩ _
    simp only [image_sumElim, sub_add_cancel, Sum.elim_inr]

/-- The points of `κ ⊕ ι → G` whose image lies in `A` have the density of `A`. -/
private lemma le_card_filter_image_mem [Fintype G] [DecidableEq κ] [DecidableEq ι]
    {v : ι → κ → ℤ} {A : Finset (κ → G)} [DecidablePred (image v · ∈ A)] {δ : ℝ}
    (hA : δ * Fintype.card G ^ Fintype.card κ ≤ #A) :
    δ * Fintype.card G ^ Fintype.card (κ ⊕ ι) ≤ #{x | image v x ∈ A} := by
  rw [card_filter_image_mem, Fintype.card_sum, pow_add, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

omit [Fintype κ] in
private lemma image_add_single_inl [DecidableEq κ] [DecidableEq ι] (v : ι → κ → ℤ)
    (x : κ ⊕ ι → G) (d : G) (j : κ) :
    image v (x + Pi.single (.inl j) d) = image v x + Pi.single j d := by
  funext j'
  by_cases h : j' = j
  · subst h
    simp [image, Finset.sum_apply, add_right_comm]
  · simp [image, Finset.sum_apply, h]

omit [Fintype κ] in
private lemma image_add_single_inr [DecidableEq κ] [DecidableEq ι] (v : ι → κ → ℤ)
    (x : κ ⊕ ι → G) (d : G) (i : ι) :
    image v (x + Pi.single (.inr i) d) = image v x + fun j ↦ v i j • d := by
  funext j
  simp [image, Finset.sum_apply, Pi.single_apply, sum_add_distrib, add_assoc]

end Szemeredi

open Szemeredi

variable [Fintype G]

/-- If `|G| ≥ ack (2 * (|κ| + |ι|) + 13) (|κ| + |ι| + 1 + ⌈1 / δ⌉₊)`, every set `A` of at least
`δ |G| ^ |κ|` points of `κ → G` contains a point `a` with `a + d eⱼ ∈ A` for `j : κ` and
`a + d vᵢ ∈ A` for `i : ι`, for some `d ≠ 0`. -/
lemma exists_add_single_mem_and_add_smul_mem [DecidableEq κ] {δ : ℝ} (hδ : 0 < δ)
    (hG : ack (2 * (Fintype.card κ + Fintype.card ι) + 13)
      (Fintype.card κ + Fintype.card ι + 1 + ⌈1 / δ⌉₊) ≤ Fintype.card G)
    (v : ι → κ → ℤ) (A : Finset (κ → G)) (hA : δ * Fintype.card G ^ Fintype.card κ ≤ #A) :
    ∃ a d, d ≠ 0 ∧ a ∈ A ∧ (∀ j, a + Pi.single j d ∈ A) ∧
      ∀ i, a + (fun j ↦ v i j • d) ∈ A := by
  classical
  obtain ⟨x, d, hd, hx, hxd⟩ := exists_ne_zero_mem_forall_add_single_mem_of_ack_le_card
    (ι := κ ⊕ ι) hδ (by rwa [Fintype.card_sum]) {x | image v x ∈ A} (le_card_filter_image_mem hA)
  refine ⟨image v x, d, hd, by simpa using hx, ?_, ?_⟩
  · intro j
    rw [← image_add_single_inl]
    simpa using hxd (.inl j)
  · intro i
    rw [← image_add_single_inr]
    simpa using hxd (.inr i)

/-- If `d ≠ 0` and `|m - n|` is less than the least prime factor of `|G|`, then `m • d = n • d`
only for `m = n`. -/
private lemma eq_of_zsmul_eq_zsmul {d : G} (hd : d ≠ 0) {m n : ℤ}
    (hmn : |m - n| < (Fintype.card G).minFac) (h : m • d = n • d) : m = n := by
  by_contra hne
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natCast_dvd.mp ((addOrderOf_dvd_iff_zsmul_eq_zero (x := d)).mpr
      (by simp [sub_zsmul, h])))
  have hmin := Nat.minFac_le_of_dvd (by grind [addOrderOf_pos d, AddMonoid.addOrderOf_eq_one_iff])
    (addOrderOf_dvd_card (x := d))
  rw [Int.abs_eq_natAbs] at hmn
  grind

/-- **The multidimensional Szemerédi theorem** for finite abelian groups. Let `S` be a finite set
of points of `κ → ℤ` whose coordinates differ by less than the least prime factor of `|G|`. If
`|G| ≥ ack (2 * (|κ| + |S|) + 13) (|κ| + |S| + 1 + ⌈1 / δ⌉₊)`, every set `A` of at least
`δ |G| ^ |κ|` points of `κ → G` contains the points `a + d s` for `s ∈ S`, for some `d ≠ 0`, and
these points are distinct. -/
theorem exists_ne_zero_injOn_forall_add_smul_mem_of_ack_le_card {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (κ → ℤ)) (hS : ∀ s ∈ S, ∀ t ∈ S, ∀ j, |s j - t j| < (Fintype.card G).minFac)
    (hG : ack (2 * (Fintype.card κ + #S) + 13) (Fintype.card κ + #S + 1 + ⌈1 / δ⌉₊) ≤
      Fintype.card G)
    (A : Finset (κ → G)) (hA : δ * Fintype.card G ^ Fintype.card κ ≤ #A) :
    ∃ (a : κ → G) (d : G), d ≠ 0 ∧ Set.InjOn (fun s : κ → ℤ ↦ a + fun j ↦ s j • d) S ∧
      ∀ s ∈ S, a + (fun j ↦ s j • d) ∈ A := by
  classical
  obtain ⟨a, d, hd, -, -, h⟩ := exists_add_single_mem_and_add_smul_mem (ι := S) hδ
    (by rwa [Fintype.card_coe]) Subtype.val A hA
  refine ⟨a, d, hd, ?_, fun s hs ↦ h ⟨s, hs⟩⟩
  intro s hs t ht hst
  funext j
  exact eq_of_zsmul_eq_zsmul hd (hS s hs t ht j) (congr_fun (add_left_cancel hst) j)

/-- **Szemerédi's theorem** for finite abelian groups. Let `k` be at most the least prime factor
of `|G|`. If `|G| ≥ ack (2 * k + 15) (k + 2 + ⌈1 / δ⌉₊)`, every subset of `G` with at least
`δ |G|` elements contains an arithmetic progression `a, a + d, …, a + (k - 1) d` of `k` distinct
terms with `d ≠ 0`. -/
theorem exists_ne_zero_injective_forall_add_nsmul_mem_of_ack_le_card {k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hk : k ≤ (Fintype.card G).minFac)
    (hG : ack (2 * k + 15) (k + 2 + ⌈1 / δ⌉₊) ≤ Fintype.card G)
    (A : Finset G) (hA : δ * Fintype.card G ≤ #A) :
    ∃ a d : G, d ≠ 0 ∧ Function.Injective (fun i : Fin k ↦ a + (i : ℕ) • d) ∧
      ∀ i : Fin k, a + (i : ℕ) • d ∈ A := by
  classical
  have hG' : ack (2 * (Fintype.card Unit + Fintype.card (Fin k)) + 13)
      (Fintype.card Unit + Fintype.card (Fin k) + 1 + ⌈1 / δ⌉₊) ≤ Fintype.card G := by
    rwa [Fintype.card_unit, Fintype.card_fin, (by grind : 2 * (1 + k) + 13 = 2 * k + 15),
      (by grind : 1 + k + 1 = k + 2)]
  obtain ⟨a, d, hd, -, -, h⟩ := exists_add_single_mem_and_add_smul_mem hδ hG' (fun i _ ↦ i)
    (A.map (Equiv.funUnique Unit G).symm.toEmbedding) (by simpa using hA)
  refine ⟨a (), d, hd, ?_, ?_⟩
  · intro i i' hii'
    have := eq_of_zsmul_eq_zsmul hd (m := (i : ℕ)) (n := (i' : ℕ)) (by grind [abs_sub_lt_iff])
      (by simpa only [natCast_zsmul] using add_left_cancel hii')
    exact Fin.ext (by exact_mod_cast this)
  intro i
  obtain ⟨b, hb, hba⟩ := mem_map.mp (h i)
  rw [← natCast_zsmul]
  convert hb
  exact (congr_fun hba ()).symm

end HypergraphRemovalLemma
