/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import HypergraphRemovalLemma.Good
import HypergraphRemovalLemma.Regularity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity.Finset

/-!
# The partite hypergraph removal lemma

Let `J` be a finite set of indices and `V` a finite set of vertices. A set of maps `J → V` depends
only on `e ⊆ J` if membership in it is determined by the restriction of the map to `e`.

## Main statements

* `partite_removal`: for every `ε > 0` there is `δ > 0` such that, if `E e` depends only on `e`
  for every `e` in a family `H` of subsets of `J` and at most `δ |V| ^ |J|` maps lie in every
  `E e`, then one can remove at most `ε |V| ^ |J|` maps from each `E e`, keeping the dependence
  on `e`, so that no map lies in all the remaining sets.

## Proof

The sets `E e` are the starting families of a system, which the regularity lemma enlarges to a
regular one. The maps removed from `E e` are those that are bad at some `f ⊆ e`. A map that lies
in all the remaining sets is bad at no subset of a member of `H`, so its atoms form a regular
family, and the counting lemma gives many maps in the intersection of these atoms. This
intersection is contained in every `E e`.

## References

* Terence Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
-/

public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

universe u v

/-! ### Parameters -/

section Parameters

variable (J : Type u) [Fintype J] (ε : ℝ)

/-- The bound for the size of the bundles in the counting lemma. -/
private def size : ℕ := 2 ^ (Fintype.card J + 1) * 2 ^ Fintype.card J

/-- The relative error in the counting lemma. -/
private noncomputable def relError : ℝ := 1 / (4 * size J)

/-- The density below which an atom is sparse, for families of size `m`. -/
private noncomputable def sparseBound (m : ℕ) : ℝ := ε / 2 ^ (Fintype.card J + 1) / 2 ^ m

/-- The discrepancy required of the atoms, for families of size at most `m`. -/
private noncomputable def discBound (m : ℕ) : ℝ := relError J * sparseBound J ε m ^ size J

/-- The mean square above which an atom is irregular, for families of size `m`. -/
private noncomputable def irregularBound (m : ℕ) : ℝ := discBound J ε m ^ 2 / 4

/-- The mean square required of the difference of the conditional expectations, in total, for
families of size `m`. -/
private noncomputable def gapBound (m : ℕ) : ℝ :=
  ε / 2 ^ (Fintype.card J + 1) * irregularBound J ε m

variable {J ε}

private lemma size_pos : (0 : ℝ) < size J := by
  unfold size
  positivity

private lemma relError_pos : 0 < relError J := by
  unfold relError size
  positivity

private lemma sparseBound_pos (hε : 0 < ε) (m : ℕ) : 0 < sparseBound J ε m := by
  unfold sparseBound
  positivity

private lemma sparseBound_antitone (hε : 0 < ε) : Antitone (sparseBound J ε) :=
  fun _ _ h ↦ div_le_div_of_nonneg_left (div_pos hε (by positivity)).le (by positivity)
    (pow_le_pow_right₀ one_le_two h)

private lemma discBound_pos (hε : 0 < ε) (m : ℕ) : 0 < discBound J ε m :=
  mul_pos relError_pos (pow_pos (sparseBound_pos hε m) _)

private lemma discBound_antitone (hε : 0 < ε) : Antitone (discBound J ε) := by
  intro m m' h
  unfold discBound
  gcongr
  · exact relError_pos.le
  · exact (sparseBound_pos hε m').le
  · exact sparseBound_antitone hε h

private lemma irregularBound_pos (hε : 0 < ε) (m : ℕ) : 0 < irregularBound J ε m :=
  div_pos (pow_pos (discBound_pos hε m) 2) four_pos

private lemma irregularBound_antitone (hε : 0 < ε) : Antitone (irregularBound J ε) := by
  intro m m' h
  unfold irregularBound
  gcongr
  · exact (discBound_pos hε m').le
  · exact discBound_antitone hε h

private lemma gapBound_pos (hε : 0 < ε) (m : ℕ) : 0 < gapBound J ε m :=
  mul_pos (by positivity) (irregularBound_pos hε m)

private lemma gapBound_antitone (hε : 0 < ε) : Antitone (gapBound J ε) := by
  intro m m' h
  unfold gapBound
  gcongr
  exact irregularBound_antitone hε h

private lemma sparseBound_le_one (hε₁ : ε ≤ 1) (m : ℕ) : sparseBound J ε m ≤ 1 := by
  unfold sparseBound
  rw [div_div, div_le_one (by positivity)]
  exact hε₁.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ one_le_two))

end Parameters

/-! ### Removal of the bad points -/

section Removal

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {ε : ℝ} {H : Finset (Finset J)} {E : Finset J → Finset (J → V)}
  {ℬ 𝒮' : Finset J → Finset (Finset (J → V))} {e : Finset J}

/-- The density below which an atom of `ℬ e` is sparse, as a function of `#e`. -/
private noncomputable def levelSparse (ℬ : Finset J → Finset (Finset (J → V))) (ε : ℝ) (j : ℕ) :
    ℝ :=
  sparseBound J ε (levelCard ℬ j)

/-- The mean square above which an atom of `ℬ e` is irregular, as a function of `#e`. -/
private noncomputable def levelIrregular (ℬ : Finset J → Finset (Finset (J → V))) (ε : ℝ)
    (j : ℕ) : ℝ :=
  irregularBound J ε (levelCard ℬ j)

/-- The maps removed from a set depending on `e`: those that are bad at a subset of `e`. -/
private noncomputable def removed (ℬ 𝒮' : Finset J → Finset (Finset (J → V))) (ε : ℝ)
    (e : Finset J) : Finset (J → V) :=
  e.powerset.biUnion (bad ℬ 𝒮' (levelSparse ℬ ε) (levelIrregular ℬ ε))

private lemma dependsOn_sdiff_removed (hℬ : Supported ℬ) (hE : DependsOn (· ∈ E e) e) :
    DependsOn (· ∈ E e \ removed ℬ 𝒮' ε e) e := by
  intro x y hxy
  simp only [removed, mem_sdiff, mem_biUnion, mem_powerset]
  exact propext (and_congr (iff_of_eq (hE hxy)) (not_congr (exists_congr fun f ↦
    and_congr_right fun hf ↦ iff_of_eq (hℬ.dependsOn_bad 𝒮' _ _ f fun j hj ↦ hxy j (hf hj)))))

private lemma expect_ind_bad_le_add [Nonempty V] (hε : 0 < ε) {f : Finset J}
    (hgap : ∑ A ∈ atoms (ℬ f), 𝔼 x, fineError ℬ (𝒮' f) f A x ^ 2 ≤
      gapBound J ε (levelCard ℬ #f)) :
    𝔼 x, ind (bad ℬ 𝒮' (levelSparse ℬ ε) (levelIrregular ℬ ε) f) x ≤
      ε / 2 ^ (Fintype.card J + 1) + ε / 2 ^ (Fintype.card J + 1) := by
  apply (expect_ind_bad_le (ρ := levelSparse ℬ ε) (η := levelIrregular ℬ ε) (e := f) ℬ 𝒮'
    (sparseBound_pos hε _).le (irregularBound_pos hε _)).trans (add_le_add ?_ ?_)
  · rw [levelSparse, sparseBound, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (card_atoms_le _).trans
      (Nat.pow_le_pow_right two_pos (card_le_levelCard ℬ f))
  · exact (div_le_iff₀ (irregularBound_pos hε _)).mpr hgap

private lemma expect_ind_removed_le [Nonempty V] (hε : 0 < ε) (e : Finset J)
    (hgap : ∀ f, ∑ A ∈ atoms (ℬ f), 𝔼 x, fineError ℬ (𝒮' f) f A x ^ 2 ≤
      gapBound J ε (levelCard ℬ #f)) :
    𝔼 x, ind (removed ℬ 𝒮' ε e) x ≤ ε := by
  apply (expect_ind_biUnion_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ fun f _ ↦ expect_ind_bad_le_add hε (hgap f)).trans
  rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← two_mul, pow_succ',
    ← mul_div_assoc 2, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc',
    div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (card_le_univ e)) hε.le

/-! ### A good point gives many copies -/

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
private lemma isAdmissible (hε : 0 < ε) (ℬ : Finset J → Finset (Finset (J → V))) :
    IsAdmissible (levelSparse ℬ ε) (levelIrregular ℬ ε) (discBound J ε (maxCard ℬ)) (relError J)
      (sparseBound J ε (maxCard ℬ)) (size J) where
  ρ₀_pos := sparseBound_pos hε _
  ρ₀_le j := sparseBound_antitone hε (levelCard_le_maxCard ℬ j)
  η_nonneg j := (irregularBound_pos hε _).le
  θ_nonneg := relError_pos.le
  two_mul_le := by
    unfold relError
    field_simp [size_pos.ne']
    norm_num
  η_le j := (mul_div_cancel₀ _ four_ne_zero).le
  κ_le := le_rfl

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
    (hP : IsAdmissible ρ η κ (relError J) ρ₀ (size J)) (hρ₀ : ρ₀ ≤ 1) :
    ρ₀ ^ 2 ^ Fintype.card J / 2 ≤ 𝔼 x, ind (copies A id (H.biUnion powerset)) x := by
  have hcard : #(H.biUnion powerset) ≤ 2 ^ Fintype.card J :=
    (card_le_univ _).trans_eq Fintype.card_finset
  obtain ⟨h, -⟩ := abs_le.mp (abs_expect_ind_copies_sub_prod_le hA hP (isBundle_id H)
    (fun g _ ↦ Nat.lt_succ_of_le (card_le_univ g)) (Nat.mul_le_mul_left _ hcard))
  have hθ : 2 * relError J * #(H.biUnion powerset) ≤ 1 / 2 := by
    rw [relError, mul_assoc, one_div_mul_eq_div, ← le_div_iff₀' two_pos,
      div_le_iff₀ (mul_pos four_pos size_pos)]
    linarith [(by exact_mod_cast hcard.trans (Nat.le_mul_of_pos_left _ (by positivity)) :
      (#(H.biUnion powerset) : ℝ) ≤ size J)]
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

/-- The removal lemma for finite sets of maps, with densities. -/
private lemma exists_removal_of_expect_lt (J : Type u) [Fintype J] [DecidableEq J] (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type v) [Fintype V] [DecidableEq V] [Nonempty V]
      (H : Finset (Finset J)) (E : Finset J → Finset (J → V)),
      (∀ e ∈ H, DependsOn (· ∈ E e) e) → 𝔼 x, ind {x | ∀ e ∈ H, x ∈ E e} x < δ →
      ∃ E' : Finset J → Finset (J → V),
        (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧ 𝔼 x, ind (E e \ E' e) x ≤ ε) ∧
        ∀ x, ∃ e ∈ H, x ∉ E' e := by
  obtain ⟨β, hβ⟩ := exists_isRegularAt.{u, v} J (τ := gapBound J ε) (κ := discBound J ε)
    (gapBound_pos hε) (gapBound_antitone hε) (discBound_pos hε) (discBound_antitone hε)
    (Fintype.card J + 1) 1
  refine ⟨sparseBound J ε β ^ 2 ^ Fintype.card J / 2,
    div_pos (pow_pos (sparseBound_pos hε β) _) two_pos, ?_⟩
  intro V _ _ _ H E hE hlt
  obtain ⟨ℬ, hle, hℬ, hcard, -, hreg⟩ := hβ V (univ : Finset (Finset J))
    (fun e ↦ if e ∈ H then {E e} else ∅ : Finset J → Finset (Finset (J → V)))
    (fun f s hs ↦ by grind) (fun f ↦ by grind)
  choose 𝒮' h𝒮 hgap hdisc using fun e ↦ hreg e (mem_univ e) (Nat.lt_succ_of_le (card_le_univ e))
  refine ⟨fun e ↦ E e \ removed ℬ 𝒮' ε e, ?_, ?_⟩
  · intro e he
    exact ⟨sdiff_subset, dependsOn_sdiff_removed hℬ (hE e he),
      (expect_ind_le_expect_ind (by grind)).trans (expect_ind_removed_le hε e hgap)⟩
  · intro x₀
    by_contra! h
    choose hx₀ hrem using fun e he ↦ mem_sdiff.mp (h e he)
    have hgood : ∀ g ∈ H.biUnion powerset,
        x₀ ∉ bad ℬ 𝒮' (levelSparse ℬ ε) (levelIrregular ℬ ε) g := by
      intro g hg hbad
      obtain ⟨e, he, hge⟩ := mem_biUnion.mp hg
      exact hrem e he (mem_biUnion.mpr ⟨g, hge, hbad⟩)
    apply hlt.not_ge
    apply le_trans _ (expect_ind_le_expect_ind (copies_atom_subset (ℬ := ℬ)
      (fun e he ↦ hle e (by simp [he])) hE hx₀))
    apply le_trans _ (le_expect_ind_copies (isRegularFamily_atom hℬ (fun e _ ↦ hdisc e) hgood)
      (isAdmissible hε ℬ) (sparseBound_le_one hε₁ _))
    gcongr
    · exact (sparseBound_pos hε _).le
    · exact sparseBound_antitone hε (maxCard_le hcard)

end Removal

/-! ### The removal lemma -/

section Main

variable {J : Type u} {V : Type v} [Fintype J] [Fintype V] {ε δ : ℝ} {H : Finset (Finset J)}
  {E : Finset J → Set (J → V)}

/-- If there are no vertices and `δ < 1`, some `E e` is empty and nothing has to be removed. -/
private lemma removal_of_isEmpty [IsEmpty V] (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (h : {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ δ * Fintype.card V ^ Fintype.card J) :
    ∃ E' : Finset J → Set (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
        (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e := by
  have hS : {x | ∀ e ∈ H, x ∈ E e} = ∅ := by
    rw [← Set.ncard_eq_zero, ← Nat.lt_one_iff, ← Nat.cast_lt (α := ℝ), Nat.cast_one]
    apply (h.trans (mul_le_of_le_one_right hδ₀ (pow_le_one₀ (by positivity) _))).trans_lt hδ
    simp
  refine ⟨E, ?_, ?_⟩
  · intro e he
    refine ⟨subset_rfl, hE e he, ?_⟩
    rw [Set.sdiff_self, Set.ncard_empty, Nat.cast_zero]
    positivity
  · intro x
    simpa using Set.eq_empty_iff_forall_notMem.mp hS x

variable [DecidableEq J] [DecidableEq V]

private lemma ncard_coe_le_of_expect_ind_le [Nonempty V] {A : Finset (J → V)}
    (h : 𝔼 x, ind A x ≤ ε) :
    (A : Set (J → V)).ncard ≤ ε * Fintype.card V ^ Fintype.card J := by
  rwa [expect_ind, Fintype.card_fun, Nat.cast_pow, div_le_iff₀ (by positivity),
    ← Set.ncard_coe_finset] at h

private lemma expect_ind_lt_of_ncard_coe_le [Nonempty V] {A : Finset (J → V)} (hδ : 0 < δ)
    (h : (A : Set (J → V)).ncard ≤ min δ 1 / 2 * Fintype.card V ^ Fintype.card J) :
    𝔼 x, ind A x < δ := by
  rw [expect_ind, Fintype.card_fun, Nat.cast_pow, div_lt_iff₀ (by positivity),
    ← Set.ncard_coe_finset]
  apply h.trans_lt (mul_lt_mul_of_pos_right _ (by positivity))
  linarith [min_le_left δ 1]

end Main

/-- **The partite hypergraph removal lemma.** For every `ε > 0` there is `δ > 0` such that the
following holds for every finite `V`. Let `H` be a family of subsets of `J` and, for `e ∈ H`, let
`E e` be a set of maps `J → V` that depends only on `e`. If at most `δ |V| ^ |J|` maps lie in
`E e` for every `e ∈ H`, then there are `E' e ⊆ E e`, depending only on `e` and with
`|E e \ E' e| ≤ ε |V| ^ |J|`, such that no map lies in `E' e` for every `e ∈ H`. -/
theorem partite_removal (J : Type u) [Fintype J] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type v) [Fintype V] (H : Finset (Finset J))
      (E : Finset J → Set (J → V)), (∀ e ∈ H, DependsOn (· ∈ E e) e) →
      {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ δ * Fintype.card V ^ Fintype.card J →
      ∃ E' : Finset J → Set (J → V),
        (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
          (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
        ∀ x, ∃ e ∈ H, x ∉ E' e := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_removal_of_expect_lt.{u, v} J (lt_min hε one_pos)
    (min_le_right ε 1)
  refine ⟨min δ 1 / 2, by positivity, ?_⟩
  intro V _ H E hE hcount
  obtain hV | hV := isEmpty_or_nonempty V
  · exact removal_of_isEmpty hε.le (by positivity) (by linarith [min_le_right δ 1]) hE hcount
  obtain ⟨E', hE', hfree⟩ := h V H (fun e ↦ {x | x ∈ E e})
    (fun e he x y hxy ↦ by simpa using hE e he hxy)
    (expect_ind_lt_of_ncard_coe_le hδ (by simpa using hcount))
  refine ⟨fun e ↦ E' e, ?_, hfree⟩
  intro e he
  obtain ⟨hsub, hdep, hcard⟩ := hE' e he
  refine ⟨fun x hx ↦ by simpa using hsub hx, hdep, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity))
  simpa using ncard_coe_le_of_expect_ind_le hcard

end HypergraphRemovalLemma
