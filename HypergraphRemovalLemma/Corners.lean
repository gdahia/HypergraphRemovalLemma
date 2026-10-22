/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Ackermann

import HypergraphRemovalLemma.Bounds
import HypergraphRemovalLemma.MapCount
import HypergraphRemovalLemma.Partite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The multidimensional corners theorem

Let `G` be a finite abelian group and `ι` a finite type. A corner in `ι → G` is a family of
points `x` and `x + d eᵢ` for `i : ι`, where `eᵢ = Pi.single i 1`; it is nontrivial if `d ≠ 0`.

## Main statements

* `exists_ne_zero_mem_forall_add_single_mem_of_ack_le_card`: the multidimensional corners
  theorem. If `|G| ≥ ack (2 * |ι| + 13) (|ι| + 1 + ⌈1 / δ⌉₊)`, every set of at least
  `δ |G| ^ |ι|` points of `ι → G` contains a nontrivial corner.

## Proof

This is the proof of Mathlib's `corners_theorem`, with the hypergraph removal lemma in place of
the triangle removal lemma. The indices are `Option ι`. A map `y : Option ι → G` has the base
point `x i = y (some i)` and the gap `d = y none - ∑ i, y (some i)`. The point of `y` at `none`
is `x`, and its point at `some i` is `x + d eᵢ`. The point at `j` depends only on the coordinates
other than `j`, so the maps whose point at `j` lies in `A`, for `j : Option ι`, form the edges of
an `(|ι| + 1)`-partite hypergraph. A map lies in all of them if and only if its points form a
corner of `A`.

If `A` has only trivial corners, the maps in all the sets are those of gap `0` with base point in
`A`, so there are `|A| ≤ |G| ^ |ι|` of them, and the removal lemma applies. Each of them is
removed from one of the sets, together with the `|G|` maps that differ from it at the
corresponding coordinate, and these are distinct for distinct points of `A`. So at most
`(|ι| + 1) ε |G| ^ |ι|` points lie in `A`, which is less than `δ |G| ^ |ι|` for
`ε = δ / 2 ^ (|ι| + 1)`.

## References

* Yaël Dillies, Bhavik Mehta, *Formalising Szemerédi's Regularity Lemma in Lean*, ITP 2022.
* József Solymosi, *Note on a generalization of Roth's theorem*, Discrete and Computational
  Geometry, Algorithms Combin. 25, Springer, 2003, 825–827.
* József Solymosi, *A note on a question of Erdős and Graham*, Combin. Probab. Comput. 13 (2004),
  263–267.
-/

public section

open Finset

namespace HypergraphRemovalLemma

namespace Corners

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

/-- The base point of a map `y : Option ι → G`. -/
private def base (y : Option ι → G) : ι → G := fun i ↦ y (some i)

/-- The gap of a map `y : Option ι → G`. -/
private def gap (y : Option ι → G) : G := y none - ∑ i, y (some i)

/-- The map of gap `0` with base point `x`. -/
private def lift (x : ι → G) : Option ι → G := fun j ↦ j.elim (∑ i, x i) x

private lemma eq_lift_of_gap_eq_zero {y : Option ι → G} (h : gap y = 0) : y = lift (base y) := by
  funext j
  cases j with
  | none => simpa [lift, base, gap, sub_eq_zero] using h
  | some i => rfl

variable [DecidableEq ι]

/-- The points of the corner of a map `y : Option ι → G`. -/
private def point : Option ι → (Option ι → G) → ι → G
  | none, y => base y
  | some i, y => base y + Pi.single i (gap y)

private lemma point_lift (j : Option ι) (x : ι → G) : point j (lift x) = x := by
  cases j <;> funext i <;> simp [point, lift, base, gap]

private lemma point_congr {j : Option ι} {y y' : Option ι → G} (h : ∀ j' ≠ j, y j' = y' j') :
    point j y = point j y' := by
  cases j with
  | none =>
    funext i
    simp [point, base, h (some i) (by simp)]
  | some i =>
    funext i'
    by_cases hi : i' = i
    · subst hi
      have hsum : ∑ i ∈ univ.erase i', y (some i) = ∑ i ∈ univ.erase i', y' (some i) := by
        apply sum_congr rfl
        intro i hi
        exact h (some i) (by simpa using ne_of_mem_erase hi)
      simp only [point, base, gap, Pi.add_apply, Pi.single_eq_same]
      rw [← add_sum_erase _ _ (mem_univ i'), ← add_sum_erase _ _ (mem_univ i'), hsum,
        h none (by simp)]
      abel
    · simp [point, base, hi, h (some i') (by simpa using hi)]

private lemma point_update (j : Option ι) (y : Option ι → G) (g : G) :
    point j (Function.update y j g) = point j y :=
  point_congr fun _ hj' ↦ Function.update_of_ne hj' _ _

/-- The maps whose point at `j` lies in `A`, for every `j` outside `e`. -/
private def edges (A : Finset (ι → G)) (e : Finset (Option ι)) : Set (Option ι → G) :=
  {y | ∀ j ∉ e, point j y ∈ A}

private lemma mem_edges_compl {A : Finset (ι → G)} {j : Option ι} {y : Option ι → G} :
    y ∈ edges A {j}ᶜ ↔ point j y ∈ A := by
  simp [edges]

private lemma dependsOn_edges_compl (A : Finset (ι → G)) (j : Option ι) :
    DependsOn (· ∈ edges A {j}ᶜ) (({j}ᶜ : Finset (Option ι)) : Set (Option ι)) := by
  intro y y' h
  simp only [mem_edges_compl]
  rw [point_congr (by simpa using h)]

/-- The complements of the singletons of `Option ι`. -/
private def facets : Finset (Finset (Option ι)) := univ.image fun j ↦ {j}ᶜ

private lemma mem_facets {e : Finset (Option ι)} : e ∈ facets ↔ ∃ j, {j}ᶜ = e := by
  simp [facets]

private lemma compl_singleton_mem_facets (j : Option ι) :
    {j}ᶜ ∈ (facets : Finset (Finset (Option ι))) :=
  mem_image_of_mem _ (mem_univ j)

private lemma dependsOn_edges {A : Finset (ι → G)} {e : Finset (Option ι)} (he : e ∈ facets) :
    DependsOn (· ∈ edges A e) e := by
  obtain ⟨j, rfl⟩ := mem_facets.mp he
  exact dependsOn_edges_compl A j

/-- If `A` contains no nontrivial corner, the maps whose points all lie in `A` are the maps of
gap `0` with base point in `A`. -/
private lemma setOf_forall_mem_edges_subset {A : Finset (ι → G)}
    (hA : ∀ x d, d ≠ 0 → x ∈ A → ∃ i, x + Pi.single i d ∉ A) :
    {y | ∀ e ∈ facets, y ∈ edges A e} ⊆ lift '' (A : Set (ι → G)) := by
  intro y hy
  have hpt (j : Option ι) : point j y ∈ A :=
    mem_edges_compl.mp (hy _ (compl_singleton_mem_facets j))
  by_cases hgap : gap y = 0
  · exact ⟨base y, hpt none, (eq_lift_of_gap_eq_zero hgap).symm⟩
  · obtain ⟨i, hi⟩ := hA (base y) (gap y) hgap (hpt none)
    exact absurd (hpt (some i)) hi

variable [Fintype G]

/-- If `A` contains no nontrivial corner, at most `|G| ^ |ι|` maps have all their points in
`A`. -/
private lemma ncard_setOf_forall_mem_edges_le {A : Finset (ι → G)}
    (hA : ∀ x d, d ≠ 0 → x ∈ A → ∃ i, x + Pi.single i d ∉ A) :
    {y | ∀ e ∈ facets, y ∈ edges A e}.ncard ≤ Fintype.card G ^ Fintype.card ι := by
  refine ((Set.ncard_le_ncard (setOf_forall_mem_edges_subset hA)).trans Set.ncard_image_le).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_le_univ A).trans_eq (by simp)

/-- At most `|R| / |G|` maps of gap `0` with base point in `A` lie in a set `R` that depends only
on the coordinates other than `j`. -/
private lemma card_filter_mul_le (A : Finset (ι → G)) {j : Option ι} {R : Set (Option ι → G)}
    [DecidablePred (lift · ∈ R)] (hR : DependsOn (· ∈ R) (({j}ᶜ : Finset (Option ι)) : Set _)) :
    #{a ∈ A | lift a ∈ R} * Fintype.card G ≤ R.ncard := by
  classical
  rw [← card_univ, ← card_product, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun (a, g) ↦ Function.update (lift a) j g) ?_ ?_
  · rintro ⟨a, g⟩ hp
    rw [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp
    obtain ⟨⟨-, ha⟩, -⟩ := hp
    refine (hR (x := Function.update (lift a) j g) (y := lift a) ?_).mpr ha
    intro j' hj'
    exact Function.update_of_ne (by simpa using hj') _ _
  · rintro ⟨a, g⟩ - ⟨a', g'⟩ - h
    rw [Prod.mk.injEq]
    exact ⟨by simpa [point_update, point_lift] using congrArg (point j) h,
      by simpa using congrFun h j⟩

/-- If every map lies outside `E' e` for some facet `e`, where `E' e ⊆ edges A e` depends only on
`e` and misses at most `ε |G| ^ (|ι| + 1)` maps of `edges A e`, then
`|A| |G| ≤ (|ι| + 1) ε |G| ^ (|ι| + 1)`. -/
private lemma card_mul_le_of_forall_exists_notMem {A : Finset (ι → G)} {ε : ℝ}
    {E' : Finset (Option ι) → Set (Option ι → G)}
    (hE' : ∀ e ∈ facets, E' e ⊆ edges A e ∧ DependsOn (· ∈ E' e) e ∧
      (edges A e \ E' e).ncard ≤ ε * Fintype.card G ^ Fintype.card (Option ι))
    (hfree : ∀ y, ∃ e ∈ facets, y ∉ E' e) :
    #A * Fintype.card G ≤ (Fintype.card ι + 1) * (ε * Fintype.card G ^ (Fintype.card ι + 1)) := by
  classical
  have hcover : A ⊆ univ.biUnion fun j ↦ {a ∈ A | lift a ∈ edges A {j}ᶜ \ E' {j}ᶜ} := by
    intro a ha
    obtain ⟨e, he, hae⟩ := hfree (lift a)
    obtain ⟨j, rfl⟩ := mem_facets.mp he
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨j, ha, mem_edges_compl.mpr (by rwa [point_lift]), hae⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hcover).trans
    card_biUnion_le)) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine (sum_le_card_nsmul _ _ (ε * Fintype.card G ^ (Fintype.card ι + 1)) ?_).trans_eq (by simp)
  intro j _
  obtain ⟨-, hdep, hcard⟩ := hE' {j}ᶜ (compl_singleton_mem_facets j)
  rw [Fintype.card_option] at hcard
  refine le_trans ?_ hcard
  exact_mod_cast card_filter_mul_le A (dependsOn_mem_diff (dependsOn_edges_compl A j) hdep)

omit [AddCommGroup G] [DecidableEq ι] in
/-- The bound of the corners theorem gives the bound of the partite removal lemma on
`Option ι` with `ε = δ / 2 ^ (|ι| + 1)`. -/
private lemma ack_le_card {δ : ℝ} (hδ : 0 < δ)
    (hG : ack (2 * Fintype.card ι + 13) (Fintype.card ι + 1 + ⌈1 / δ⌉₊) ≤ Fintype.card G) :
    ack (2 * (Fintype.card ι + 1) + 10)
      (Fintype.card ι + 1 + ⌈1 / (δ / 2 ^ (Fintype.card ι + 1))⌉₊) ≤ Fintype.card G := by
  refine (ack_ceil_div_two_pow_le hδ (by grind)).trans ?_
  rwa [(by grind : 2 * (Fintype.card ι + 1) + 10 + 1 = 2 * Fintype.card ι + 13)]

/-- If `A` contains no nontrivial corner, few maps have all their points in `A`. -/
private lemma ncard_setOf_forall_mem_edges_le_div {A : Finset (ι → G)} {δ : ℝ} (hδ : 0 < δ)
    (hG : ack (2 * Fintype.card ι + 13) (Fintype.card ι + 1 + ⌈1 / δ⌉₊) ≤ Fintype.card G)
    (hA : ∀ x d, d ≠ 0 → x ∈ A → ∃ i, x + Pi.single i d ∉ A) :
    {y | ∀ e ∈ facets, y ∈ edges A e}.ncard ≤
      (Fintype.card G : ℝ) ^ Fintype.card (Option ι) / ack (2 * Fintype.card (Option ι) + 10)
        (Fintype.card (Option ι) + ⌈1 / (δ / 2 ^ (Fintype.card ι + 1))⌉₊) := by
  rw [le_div_iff₀ (by exact_mod_cast ack_pos _ _), Fintype.card_option,
    pow_succ (Fintype.card G : ℝ)]
  gcongr
  · exact_mod_cast ncard_setOf_forall_mem_edges_le hA
  · exact_mod_cast ack_le_card hδ hG

end Corners

open Corners

/-- `(n + 1) (δ / 2 ^ (n + 1)) N < δ N` for positive `δ` and `N`. -/
private lemma succ_mul_div_two_pow_mul_lt {δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N) (n : ℕ) :
    (n + 1) * (δ / 2 ^ (n + 1) * N) < δ * N := by
  rw [div_mul_eq_mul_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_two_pow_self :
    (n : ℝ) + 1 < 2 ^ (n + 1)) (mul_pos hδ hN)]

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

/-- **The multidimensional corners theorem** for finite abelian groups. If
`|G| ≥ ack (2 * |ι| + 13) (|ι| + 1 + ⌈1 / δ⌉₊)`, every set of at least `δ |G| ^ |ι|` points of
`ι → G` contains a corner `x` and `x + d eᵢ` for `i : ι` with `d ≠ 0`. -/
theorem exists_ne_zero_mem_forall_add_single_mem_of_ack_le_card {δ : ℝ} (hδ : 0 < δ)
    (hG : ack (2 * Fintype.card ι + 13) (Fintype.card ι + 1 + ⌈1 / δ⌉₊) ≤ Fintype.card G)
    (A : Finset (ι → G)) (hA : δ * Fintype.card G ^ Fintype.card ι ≤ #A) :
    ∃ x d, d ≠ 0 ∧ x ∈ A ∧ ∀ i, x + Pi.single i d ∈ A := by
  by_contra! hfree
  obtain ⟨E', hE', hE'free⟩ :=
    exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_ncard_le
      (by positivity : 0 < δ / 2 ^ (Fintype.card ι + 1)) facets (edges A)
      (fun _ he ↦ dependsOn_edges he) (ncard_setOf_forall_mem_edges_le_div hδ hG hfree)
  have hG₀ : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hA' := mul_le_mul_of_nonneg_right hA hG₀.le
  rw [mul_assoc, ← pow_succ] at hA'
  linarith [card_mul_le_of_forall_exists_notMem hE' hE'free,
    succ_mul_div_two_pow_mul_lt hδ (pow_pos hG₀ (Fintype.card ι + 1)) (Fintype.card ι)]

end HypergraphRemovalLemma
