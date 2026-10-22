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
import HypergraphRemovalLemma.Good
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity.Finset

/-!
# The partite hypergraph removal lemma

Let `J` be a finite set of indices and `V` a finite set of vertices. A set of maps `J → V` depends
only on `e ⊆ J` if membership in it is determined by the restriction of the map to `e`.

## Main statements

* `exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_ncard_le`: the partite
  hypergraph removal lemma. Let `E e` depend only on `e` for every `e` in a family `H` of subsets
  of `J`. If at most `|V| ^ |J| / ack (2 * |J| + 10) (|J| + ⌈1 / ε⌉₊)` maps lie in every `E e`,
  then one can remove at most `ε |V| ^ |J|` maps from each `E e`, keeping the dependence on `e`,
  so that no map lies in all the remaining sets.

## Proof

The sets `E e` are the starting families of a system, which the regularity lemma enlarges to a
regular one. The maps removed from `E e` are those that are bad at some `f ⊆ e`. A map that lies
in all the remaining sets is bad at no subset of a member of `H`, so its atoms form a regular
family, and the counting lemma gives many maps in the intersection of these atoms. This
intersection is contained in every `E e`. The parameters are those of `Parameters.lean`, with
`N = ⌈1 / ε⌉₊`, and `Bounds.lean` bounds the number of maps that the counting lemma gives.

## References

* Terence Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
-/

public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

universe u v

open Parameters

/-! ### Removal of the bad points -/

section Removal

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {N : ℕ} {H : Finset (Finset J)} {E : Finset J → Finset (J → V)}
  {ℬ 𝒮' : Finset J → Finset (Finset (J → V))} {e : Finset J}

/-- The density below which an atom of `ℬ e` is sparse, as a function of `#e`. -/
private noncomputable def levelSparse (ℬ : Finset J → Finset (Finset (J → V))) (N j : ℕ) : ℝ :=
  sparseBound (Fintype.card J) N (levelCard ℬ j)

/-- The mean square above which an atom of `ℬ e` is irregular, as a function of `#e`. -/
private noncomputable def levelIrregular (ℬ : Finset J → Finset (Finset (J → V))) (N j : ℕ) :
    ℝ :=
  irregularBound (Fintype.card J) N (levelCard ℬ j)

/-- The maps removed from a set depending on `e`: those that are bad at a subset of `e`. -/
private noncomputable def removed (ℬ 𝒮' : Finset J → Finset (Finset (J → V))) (N : ℕ)
    (e : Finset J) : Finset (J → V) :=
  e.powerset.biUnion (bad ℬ 𝒮' (levelSparse ℬ N) (levelIrregular ℬ N))

private lemma dependsOn_sdiff_removed (hℬ : Supported ℬ) (hE : DependsOn (· ∈ E e) e) :
    DependsOn (· ∈ E e \ removed ℬ 𝒮' N e) e := by
  intro x y hxy
  simp only [removed, mem_sdiff, mem_biUnion, mem_powerset]
  exact propext (and_congr (iff_of_eq (hE hxy)) (not_congr (exists_congr fun f ↦
    and_congr_right fun hf ↦ iff_of_eq (hℬ.dependsOn_bad 𝒮' _ _ f fun j hj ↦ hxy j (hf hj)))))

private lemma expect_ind_bad_le_add [Nonempty V] (hN : 0 < N) {f : Finset J}
    (hgap : ∑ A ∈ atoms (ℬ f), 𝔼 x, fineError ℬ (𝒮' f) f A x ^ 2 ≤
      gapBound (Fintype.card J) N (levelCard ℬ #f)) :
    𝔼 x, ind (bad ℬ 𝒮' (levelSparse ℬ N) (levelIrregular ℬ N) f) x ≤
      1 / (2 ^ (Fintype.card J + 1) * N) + 1 / (2 ^ (Fintype.card J + 1) * N) := by
  apply (expect_ind_bad_le (ρ := levelSparse ℬ N) (η := levelIrregular ℬ N) (e := f) ℬ 𝒮'
    (sparseBound_pos hN _).le (irregularBound_pos hN _)).trans (add_le_add ?_ ?_)
  · rw [levelSparse, ← two_pow_mul_sparseBound hN (levelCard ℬ #f)]
    apply mul_le_mul_of_nonneg_right _ (sparseBound_pos hN _).le
    exact_mod_cast (card_atoms_le _).trans
      (Nat.pow_le_pow_right two_pos (card_le_levelCard ℬ f))
  · rw [levelIrregular, div_le_iff₀ (irregularBound_pos hN _), ← gapBound_eq]
    exact hgap

private lemma expect_ind_removed_le [Nonempty V] (hN : 0 < N) (e : Finset J)
    (hgap : ∀ f, ∑ A ∈ atoms (ℬ f), 𝔼 x, fineError ℬ (𝒮' f) f A x ^ 2 ≤
      gapBound (Fintype.card J) N (levelCard ℬ #f)) :
    𝔼 x, ind (removed ℬ 𝒮' N e) x ≤ 1 / N := by
  apply (expect_ind_biUnion_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ fun f _ ↦ expect_ind_bad_le_add hN (hgap f)).trans
  have h := pow_le_pow_right₀ (one_le_two (α := ℝ)) (card_le_univ e)
  rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp
  linarith

/-! ### A good point gives many copies -/

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
private lemma isAdmissible (hN : 0 < N) (ℬ : Finset J → Finset (Finset (J → V))) :
    IsAdmissible (levelSparse ℬ N) (levelIrregular ℬ N)
      (discBound (Fintype.card J) N (maxCard ℬ)) (relError (Fintype.card J))
      (sparseBound (Fintype.card J) N (maxCard ℬ)) (size (Fintype.card J)) where
  ρ₀_pos := sparseBound_pos hN _
  ρ₀_le j := sparseBound_antitone hN (levelCard_le_maxCard ℬ j)
  η_nonneg j := (irregularBound_pos hN _).le
  θ_nonneg := relError_pos.le
  two_mul_le := by
    have : (0 : ℝ) < size (Fintype.card J) := by exact_mod_cast size_pos
    unfold relError
    field_simp
    norm_num
  η_le j := by
    rw [levelIrregular, irregularBound, mul_div_cancel₀ _ four_ne_zero, discBound_eq]
    rfl
  κ_le := (discBound_eq _).le

omit [Fintype J] in
private lemma isBundle_id (H : Finset (Finset J)) :
    IsBundle (H.biUnion powerset) (id : J → J) (H.biUnion powerset) where
  subset_mem g hg f hf := by
    obtain ⟨e, he, hge⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨e, he, mem_powerset.mpr (hf.trans (mem_powerset.mp hge))⟩
  injOn _ _ := Function.injective_id.injOn
  image_mem g hg := by rwa [image_id]

/-- The proportion of copies of the trivial bundle on the subsets of the members of `H`. -/
private lemma le_expect_ind_copies [Nonempty V] {A : Finset J → Finset (J → V)}
    {p : Finset J → ℝ} {ρ η : ℕ → ℝ} {κ ρ₀ : ℝ}
    (hA : IsRegularFamily (H.biUnion powerset) A p ρ η κ)
    (hP : IsAdmissible ρ η κ (relError (Fintype.card J)) ρ₀ (size (Fintype.card J)))
    (hρ₀ : ρ₀ ≤ 1) :
    ρ₀ ^ 2 ^ Fintype.card J / 2 ≤ 𝔼 x, ind (copies A id (H.biUnion powerset)) x := by
  have hcard : #(H.biUnion powerset) ≤ 2 ^ Fintype.card J :=
    (card_le_univ _).trans_eq Fintype.card_finset
  have hsize : (0 : ℝ) < size (Fintype.card J) := by exact_mod_cast size_pos
  obtain ⟨h, -⟩ := abs_le.mp (abs_expect_ind_copies_sub_prod_le hA hP (isBundle_id H)
    (fun g _ ↦ Nat.lt_succ_of_le (card_le_univ g)) (Nat.mul_le_mul_left _ hcard))
  have hθ : 2 * relError (Fintype.card J) * #(H.biUnion powerset) ≤ 1 / 2 := by
    rw [relError, mul_assoc, one_div_mul_eq_div, ← le_div_iff₀' two_pos,
      div_le_iff₀ (mul_pos four_pos hsize)]
    linarith [(by exact_mod_cast hcard.trans (Nat.le_mul_of_pos_left _ (by positivity)) :
      (#(H.biUnion powerset) : ℝ) ≤ size (Fintype.card J))]
  linarith [mul_le_mul_of_nonneg_right hθ (hA.prod_pos hP (isBundle_id H)
    subset_rfl).le, hA.pow_le_prod (isBundle_id H) subset_rfl hcard hP.ρ₀_pos.le hρ₀
      fun _ _ ↦ hP.ρ₀_le _]

/-- A map that agrees on every `e ∈ H` with a map in the atom of `x₀` in `ℬ e` lies in every
`E e`, if `x₀` does. -/
private lemma copies_atom_subset (hℬ : ∀ e ∈ H, E e ∈ ℬ e)
    (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e) {x₀ : J → V} (hx₀ : ∀ e ∈ H, x₀ ∈ E e) :
    copies (fun e ↦ atom (ℬ e) x₀) id (H.biUnion powerset) ⊆
      ({x | ∀ e ∈ H, x ∈ E e} : Finset (J → V)) := by
  intro x hx
  rw [mem_filter_univ]
  intro e he
  obtain ⟨y, hy, hyx⟩ := mem_edgeSet.mp
    (mem_copies.mp hx e (mem_biUnion.mpr ⟨e, he, mem_powerset_self e⟩))
  rw [image_id] at hy
  exact (hE e he fun j hj ↦ hyx j hj).mp (((mem_atom.mp hy) (E e) (hℬ e he)).mpr (hx₀ e he))

/-- The removal lemma for finite sets of maps, with densities: if the density of the maps that
lie in every `E e` is less than `sparseBound #J N (familyBound #J N) ^ 2 ^ #J / 2`, one can remove
at most `1 / N` of the maps from each `E e` so that no map lies in all the remaining sets. -/
private lemma exists_subset_expect_ind_sdiff_le_forall_exists_notMem_of_expect_lt [Nonempty V]
    (hN : 0 < N) (H : Finset (Finset J)) (E : Finset J → Finset (J → V))
    (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (hlt : 𝔼 x, ind {x | ∀ e ∈ H, x ∈ E e} x <
      sparseBound (Fintype.card J) N (familyBound (Fintype.card J) N) ^ 2 ^ Fintype.card J / 2) :
    ∃ E' : Finset J → Finset (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧ 𝔼 x, ind (E e \ E' e) x ≤ 1 / N) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e := by
  obtain ⟨ℬ, hle, hℬ, hcard, -, hreg⟩ := exists_isRegularAt (gapBound_pos hN)
    (gapBound_antitone hN) (discBound_pos hN) (discBound_antitone hN) (Fintype.card J + 1)
    (m := 1) univ (fun e ↦ if e ∈ H then {E e} else ∅) (fun f s hs ↦ by grind) (fun f ↦ by grind)
  choose 𝒮' h𝒮 hgap hdisc using fun e ↦ hreg e (mem_univ e) (Nat.lt_succ_of_le (card_le_univ e))
  refine ⟨fun e ↦ E e \ removed ℬ 𝒮' N e, ?_, ?_⟩
  · intro e he
    exact ⟨sdiff_subset, dependsOn_sdiff_removed hℬ (hE e he),
      (expect_ind_le_expect_ind (by grind)).trans (expect_ind_removed_le hN e hgap)⟩
  · intro x₀
    by_contra! h
    choose hx₀ hrem using fun e he ↦ mem_sdiff.mp (h e he)
    have hgood : ∀ g ∈ H.biUnion powerset,
        x₀ ∉ bad ℬ 𝒮' (levelSparse ℬ N) (levelIrregular ℬ N) g := by
      intro g hg hbad
      obtain ⟨e, he, hge⟩ := mem_biUnion.mp hg
      exact hrem e he (mem_biUnion.mpr ⟨g, hge, hbad⟩)
    apply hlt.not_ge
    apply le_trans _ (expect_ind_le_expect_ind (copies_atom_subset (ℬ := ℬ)
      (fun e he ↦ hle e (by simp [he])) hE hx₀))
    apply le_trans _ (le_expect_ind_copies (isRegularFamily_atom hℬ (fun e _ ↦ hdisc e) hgood)
      (isAdmissible hN ℬ) (sparseBound_le_one hN _))
    gcongr
    · exact (sparseBound_pos hN _).le
    · exact sparseBound_antitone hN (maxCard_le hcard)

end Removal

/-! ### The removal lemma -/

section Main

variable {J : Type u} {V : Type v} [Fintype J] [Fintype V] {ε a δ : ℝ} {H : Finset (Finset J)}
  {E : Finset J → Set (J → V)}

/-- If there are no vertices and `a > 1`, some `E e` is empty and nothing has to be removed. -/
private lemma exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_isEmpty
    [IsEmpty V] (hε : 0 ≤ ε) (ha : 1 < a) (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (h : {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ Fintype.card V ^ Fintype.card J / a) :
    ∃ E' : Finset J → Set (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
        (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e := by
  have hS : {x | ∀ e ∈ H, x ∈ E e} = ∅ := by
    rw [← Set.ncard_eq_zero, ← Nat.lt_one_iff, ← Nat.cast_lt (α := ℝ), Nat.cast_one]
    refine h.trans_lt ((div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) (by simp))
      (by positivity)).trans_lt ?_)
    rwa [div_lt_one (by positivity)]
  refine ⟨E, ?_, ?_⟩
  · intro e he
    refine ⟨subset_rfl, hE e he, ?_⟩
    rw [Set.sdiff_self, Set.ncard_empty, Nat.cast_zero]
    positivity
  · intro x
    simpa using Set.eq_empty_iff_forall_notMem.mp hS x

/-- The density in the partite removal lemma is more than the reciprocal of the bound. -/
private lemma one_div_ack_lt {N : ℕ} (hN : 0 < N) :
    1 / (ack (2 * Fintype.card J + 10) (Fintype.card J + N) : ℝ) <
      sparseBound (Fintype.card J) N (familyBound (Fintype.card J) N) ^ 2 ^ Fintype.card J / 2 := by
  rw [sparseBound, one_div_pow, div_div, one_div_lt_one_div (by exact_mod_cast ack_pos _ _)
    (mul_pos (pow_pos (by exact_mod_cast sparseInv_pos hN _) _) two_pos), mul_comm]
  exact_mod_cast two_mul_sparseInv_pow_lt_ack hN

variable [DecidableEq J] [DecidableEq V]

private lemma ncard_coe_le_of_expect_ind_le [Nonempty V] {A : Finset (J → V)}
    (h : 𝔼 x, ind A x ≤ ε) :
    (A : Set (J → V)).ncard ≤ ε * Fintype.card V ^ Fintype.card J := by
  rwa [expect_ind, Fintype.card_fun, Nat.cast_pow, div_le_iff₀ (by positivity),
    ← Set.ncard_coe_finset] at h

private lemma expect_ind_lt_of_ncard_coe_le [Nonempty V] {A : Finset (J → V)} (hδ : 1 / a < δ)
    (h : (A : Set (J → V)).ncard ≤ Fintype.card V ^ Fintype.card J / a) :
    𝔼 x, ind A x < δ := by
  rw [expect_ind, Fintype.card_fun, Nat.cast_pow, ← Set.ncard_coe_finset]
  refine lt_of_le_of_lt ?_ hδ
  rwa [div_le_iff₀ (by positivity), one_div_mul_eq_div]

end Main

/-- **The partite hypergraph removal lemma.** Let `H` be a family of subsets of `J` and, for
`e ∈ H`, let `E e` be a set of maps `J → V` that depends only on `e`, where `V` is finite. If at
most `|V| ^ |J| / ack (2 * |J| + 10) (|J| + ⌈1 / ε⌉₊)` maps lie in `E e` for every `e ∈ H`, then
there are `E' e ⊆ E e`, depending only on `e` and with `|E e \ E' e| ≤ ε |V| ^ |J|`, such that no
map lies in `E' e` for every `e ∈ H`. -/
theorem exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_ncard_le {J : Type u}
    [Fintype J] {ε : ℝ} (hε : 0 < ε) {V : Type v} [Fintype V] (H : Finset (Finset J))
    (E : Finset J → Set (J → V)) (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (hcount : {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ (Fintype.card V : ℝ) ^ Fintype.card J /
      ack (2 * Fintype.card J + 10) (Fintype.card J + ⌈1 / ε⌉₊)) :
    ∃ E' : Finset J → Set (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
        (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e := by
  classical
  have hN : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain hV | hV := isEmpty_or_nonempty V
  · exact exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_isEmpty hε.le
      (by exact_mod_cast one_lt_ack_succ_left _ _) hE hcount
  obtain ⟨E', hE', hfree⟩ := exists_subset_expect_ind_sdiff_le_forall_exists_notMem_of_expect_lt hN
    H (fun e ↦ {x | x ∈ E e}) (fun e he x y hxy ↦ by simpa using hE e he hxy)
    (expect_ind_lt_of_ncard_coe_le (one_div_ack_lt hN) (by simpa using hcount))
  refine ⟨fun e ↦ E' e, ?_, hfree⟩
  intro e he
  obtain ⟨hsub, hdep, hcard⟩ := hE' e he
  refine ⟨?_, hdep, ?_⟩
  · intro x hx
    simpa using hsub hx
  · apply le_trans _ (mul_le_mul_of_nonneg_right ((one_div_le (by positivity) hε).mpr
      (Nat.le_ceil _)) (by positivity))
    simpa using ncard_coe_le_of_expect_ind_le hcard

end HypergraphRemovalLemma
