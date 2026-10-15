/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Discrepancy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Iterate
import Mathlib.Tactic.Positivity.Finset

/-!
# The regularity lemma

The regularity lemma for systems of families, by energy increment. It follows Section 2 of Tao's
paper.

## Main definitions

* `refineBound c δ`: the bound for the size of the families after one application of
  `exists_discrepancyLE` with discrepancy `δ m`, as a function of the bound `m` before it.
* `IsRegularAt ℬ e τ κ`: there is a family `𝒮'` containing `lower ℬ e` such that the conditional
  expectations of the atoms of `ℬ e` with respect to `𝒮'` and to `lower ℬ e` differ by at most
  `τ` in mean square, in total, and every atom of `ℬ e` has `e`-discrepancy at most `κ` with
  respect to `𝒮'`.
* `levelCard ℬ j`, `maxCard ℬ`: the largest size of a family `ℬ f` with `#f = j`, and of all.
* `regularityBound n τ κ D m`: the bound for the size of the families in the regularity lemma.

## Main statements

* `exists_discrepancyLE`: every system can be enlarged, by a bounded number of sets, to one with
  respect to which all the given sets have discrepancy at most `δ`.
* `exists_coarse_fine`: there are a coarse system of bounded size `M` and a finer system with
  almost the same total energy, such that the discrepancies with respect to the finer system are
  at most `δ M`, for a given function `δ`.
* `exists_isRegularAt`: every system of bounded size can be enlarged to one with families of size
  at most `regularityBound` that is regular at every `e` with `#e < D`, where the mean square
  bound at `e` is a given function of the sizes of the families at the level of `e` and the
  discrepancy bound is a given function of the sizes of all the families.

## References

* Terence Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

universe u v

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {ℬ ℬ' : Finset J → Finset (Finset (J → V))} {𝓔 : Finset (Finset J)}
  {T : Finset J → Finset (Finset (J → V))} {e : Finset J} {c τ τ' κ κ' : ℝ} {δ : ℕ → ℝ}

/-! ### Small discrepancy -/

/-- Every system can be enlarged, by at most `n` sets in each family, to a system with respect
to which every `A ∈ T e`, `e ∈ 𝓔`, has discrepancy at most `δ`, where `n * δ ^ 2` is at least the
room left for the total energy. -/
lemma exists_discrepancyLE_of_le_totalEnergy {δ : ℝ} (hc : ∑ e ∈ 𝓔, (#(T e) : ℝ) ≤ c)
    (hδ : 0 < δ) {n : ℕ} {ℬ : Finset J → Finset (Finset (J → V))} (hℬ : Supported ℬ)
    (h : c - n * δ ^ 2 ≤ totalEnergy 𝓔 T ℬ) :
    ∃ ℬ', ℬ ≤ ℬ' ∧ Supported ℬ' ∧ (∀ f, #(ℬ' f) ≤ #(ℬ f) + n) ∧
      (∀ f, (∀ e ∈ 𝓔, #f + 1 ≠ #e) → ℬ' f = ℬ f) ∧
      ∀ e ∈ 𝓔, ∀ A ∈ T e, DiscrepancyLE e A (lower ℬ' e) δ := by
  by_cases hreg : ∀ e ∈ 𝓔, ∀ A ∈ T e, DiscrepancyLE e A (lower ℬ e) δ
  · exact ⟨ℬ, le_rfl, hℬ, by simp, fun _ _ ↦ rfl, hreg⟩
  · push Not at hreg
    obtain ⟨e, he, A, hA, hreg⟩ := hreg
    obtain ⟨ℬ₁, hle, hℬ₁, hcard, hframe, hen⟩ :=
      exists_totalEnergy_add_sq_le (𝓔 := 𝓔) (T := T) hℬ he hA hδ.le hreg
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero] at h
      linarith [totalEnergy_le 𝓔 T ℬ₁, pow_pos hδ 2]
    | succ n =>
      obtain ⟨ℬ', hle', hℬ', hcard', hframe', hreg'⟩ :=
        exists_discrepancyLE_of_le_totalEnergy hc hδ (n := n) hℬ₁ (by push_cast at h; linarith)
      refine ⟨ℬ', hle.trans hle', hℬ', ?_, ?_, hreg'⟩
      · intro f
        grind
      · intro f hf
        rw [hframe' f hf, hframe f (hf e he)]

/-- Every system can be enlarged, by at most `⌈c / δ ^ 2⌉₊` sets in each family, to a system with
respect to which every `A ∈ T e`, `e ∈ 𝓔`, has discrepancy at most `δ`. -/
lemma exists_discrepancyLE {δ : ℝ} (hc : ∑ e ∈ 𝓔, (#(T e) : ℝ) ≤ c) (hδ : 0 < δ)
    (hℬ : Supported ℬ) :
    ∃ ℬ', ℬ ≤ ℬ' ∧ Supported ℬ' ∧ (∀ f, #(ℬ' f) ≤ #(ℬ f) + ⌈c / δ ^ 2⌉₊) ∧
      (∀ f, (∀ e ∈ 𝓔, #f + 1 ≠ #e) → ℬ' f = ℬ f) ∧
      ∀ e ∈ 𝓔, ∀ A ∈ T e, DiscrepancyLE e A (lower ℬ' e) δ := by
  apply exists_discrepancyLE_of_le_totalEnergy hc hδ hℬ
  apply le_trans _ (totalEnergy_nonneg 𝓔 T ℬ)
  rw [sub_nonpos, ← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-! ### Coarse and fine systems -/

/-- The bound for the size of the families after one application of `exists_discrepancyLE` with
discrepancy `δ m`, as a function of the bound `m` before it. -/
noncomputable def refineBound (c : ℝ) (δ : ℕ → ℝ) (m : ℕ) : ℕ := m + ⌈c / δ m ^ 2⌉₊

lemma le_refineBound_iterate (c : ℝ) (δ : ℕ → ℝ) (n m : ℕ) : m ≤ (refineBound c δ)^[n] m :=
  Function.id_le_iterate_of_id_le (fun _ ↦ Nat.le_add_right _ _) n m

/-- There are a coarse system `ℬc` of size at most `M` and a finer system `ℬf`, with total
energies within `τ` of each other, such that every `A ∈ T e`, `e ∈ 𝓔`, has discrepancy at most
`δ M` with respect to `ℬf`. The bound `M` is at most the `n`-th iterate of `refineBound c δ`,
where `n * τ` is at least the room left for the total energy. -/
lemma exists_coarse_fine_of_le_totalEnergy (hc : ∑ e ∈ 𝓔, (#(T e) : ℝ) ≤ c) (hτ : 0 ≤ τ)
    (hδ : ∀ m, 0 < δ m) {n : ℕ} {ℬ : Finset J → Finset (Finset (J → V))} {m : ℕ}
    (hℬ : Supported ℬ) (hm : ∀ f, #(ℬ f) ≤ m) (h : c - n * τ ≤ totalEnergy 𝓔 T ℬ) :
    ∃ (M : ℕ) (ℬc ℬf : Finset J → Finset (Finset (J → V))), M ≤ (refineBound c δ)^[n] m ∧
      ℬ ≤ ℬc ∧ ℬc ≤ ℬf ∧ Supported ℬc ∧ (∀ f, #(ℬc f) ≤ M) ∧
      (∀ f, (∀ e ∈ 𝓔, #f + 1 ≠ #e) → ℬc f = ℬ f) ∧
      totalEnergy 𝓔 T ℬf - totalEnergy 𝓔 T ℬc ≤ τ ∧
      ∀ e ∈ 𝓔, ∀ A ∈ T e, DiscrepancyLE e A (lower ℬf e) (δ M) := by
  obtain ⟨ℬ₁, hle, hℬ₁, hcard, hframe, hreg⟩ := exists_discrepancyLE (T := T) hc (hδ m) hℬ
  by_cases hgap : totalEnergy 𝓔 T ℬ₁ - totalEnergy 𝓔 T ℬ ≤ τ
  · exact ⟨m, ℬ, ℬ₁, le_refineBound_iterate c δ n m, le_rfl, hle, hℬ, hm, fun _ _ ↦ rfl, hgap, hreg⟩
  · cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero] at h
      linarith [totalEnergy_le 𝓔 T ℬ₁]
    | succ n =>
      obtain ⟨M, ℬc, ℬf, hM, hle', hcf, hℬc, hMc, hframe', hgap', hreg'⟩ :=
        exists_coarse_fine_of_le_totalEnergy hc hτ hδ (n := n) (m := refineBound c δ m) hℬ₁
          (fun f ↦ (hcard f).trans (Nat.add_le_add_right (hm f) _))
          (by push_cast at h; linarith)
      refine ⟨M, ℬc, ℬf, hM, hle.trans hle', hcf, hℬc, hMc, ?_, hgap', hreg'⟩
      intro f hf
      rw [hframe' f hf, hframe f hf]

/-- There are a coarse system `ℬc` of size at most `M` and a finer system `ℬf`, with total
energies within `τ` of each other, such that every `A ∈ T e`, `e ∈ 𝓔`, has discrepancy at most
`δ M` with respect to `ℬf`. The bound `M` is at most the `⌈c / τ⌉₊`-th iterate of
`refineBound c δ`. -/
lemma exists_coarse_fine (hc : ∑ e ∈ 𝓔, (#(T e) : ℝ) ≤ c) (hτ : 0 < τ) (hδ : ∀ m, 0 < δ m)
    {m : ℕ} (hℬ : Supported ℬ) (hm : ∀ f, #(ℬ f) ≤ m) :
    ∃ (M : ℕ) (ℬc ℬf : Finset J → Finset (Finset (J → V))),
      M ≤ (refineBound c δ)^[⌈c / τ⌉₊] m ∧ ℬ ≤ ℬc ∧ ℬc ≤ ℬf ∧ Supported ℬc ∧
      (∀ f, #(ℬc f) ≤ M) ∧ (∀ f, (∀ e ∈ 𝓔, #f + 1 ≠ #e) → ℬc f = ℬ f) ∧
      totalEnergy 𝓔 T ℬf - totalEnergy 𝓔 T ℬc ≤ τ ∧
      ∀ e ∈ 𝓔, ∀ A ∈ T e, DiscrepancyLE e A (lower ℬf e) (δ M) := by
  apply exists_coarse_fine_of_le_totalEnergy hc hτ.le hδ hℬ hm
  apply le_trans _ (totalEnergy_nonneg 𝓔 T ℬ)
  rw [sub_nonpos, ← div_le_iff₀ hτ]
  exact Nat.le_ceil _

/-! ### Regular systems -/

/-- The largest size of a family `ℬ f` with `#f = j`. -/
def levelCard (ℬ : Finset J → Finset (Finset (J → V))) (j : ℕ) : ℕ :=
  ({f | #f = j} : Finset (Finset J)).sup fun f ↦ #(ℬ f)

/-- The largest size of a family `ℬ f`. -/
def maxCard (ℬ : Finset J → Finset (Finset (J → V))) : ℕ := univ.sup fun f ↦ #(ℬ f)

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
lemma card_le_levelCard (ℬ : Finset J → Finset (Finset (J → V))) (f : Finset J) :
    #(ℬ f) ≤ levelCard ℬ #f :=
  le_sup (f := fun f ↦ #(ℬ f)) (by simp)

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
lemma card_le_maxCard (ℬ : Finset J → Finset (Finset (J → V))) (f : Finset J) :
    #(ℬ f) ≤ maxCard ℬ :=
  le_sup (f := fun f ↦ #(ℬ f)) (mem_univ f)

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
lemma levelCard_le_maxCard (ℬ : Finset J → Finset (Finset (J → V))) (j : ℕ) :
    levelCard ℬ j ≤ maxCard ℬ :=
  sup_mono (subset_univ _)

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
lemma levelCard_le {j m : ℕ} (h : ∀ f, #f = j → #(ℬ f) ≤ m) : levelCard ℬ j ≤ m :=
  Finset.sup_le fun f hf ↦ h f (mem_filter_univ f |>.mp hf)

omit [DecidableEq J] [Fintype V] [DecidableEq V] in
lemma maxCard_le {m : ℕ} (h : ∀ f, #(ℬ f) ≤ m) : maxCard ℬ ≤ m :=
  Finset.sup_le fun f _ ↦ h f

/-- The system `ℬ` is regular at `e`: there is a family `𝒮'` containing `lower ℬ e` such that the
conditional expectations of the atoms of `ℬ e` with respect to `𝒮'` and to `lower ℬ e` differ by
at most `τ` in mean square, in total, and every atom of `ℬ e` has `e`-discrepancy at most `κ` with
respect to `𝒮'`. -/
def IsRegularAt (ℬ : Finset J → Finset (Finset (J → V))) (e : Finset J) (τ κ : ℝ) : Prop :=
  ∃ 𝒮' : Finset (Finset (J → V)), lower ℬ e ⊆ 𝒮' ∧
    ∑ A ∈ atoms (ℬ e), 𝔼 x, (condExp 𝒮' (ind A) x - condExp (lower ℬ e) (ind A) x) ^ 2 ≤ τ ∧
    ∀ A ∈ atoms (ℬ e), DiscrepancyLE e A 𝒮' κ

lemma IsRegularAt.mono (h : IsRegularAt ℬ e τ κ) (hτ : τ ≤ τ') (hκ : κ ≤ κ') :
    IsRegularAt ℬ e τ' κ' := by
  obtain ⟨𝒮', h₁, h₂, h₃⟩ := h
  exact ⟨𝒮', h₁, h₂.trans hτ, fun A hA ↦ (h₃ A hA).mono hκ⟩

lemma IsRegularAt.congr (h : IsRegularAt ℬ e τ κ) (he : ℬ' e = ℬ e)
    (hl : ∀ k ∈ e, ℬ' (e.erase k) = ℬ (e.erase k)) : IsRegularAt ℬ' e τ κ := by
  rwa [IsRegularAt, he, lower_congr hl]

/-- A coarse system is regular at `e` if a finer system has almost the same total energy and the
atoms of the coarse system have small discrepancy with respect to the finer one. -/
lemma isRegularAt_of_totalEnergy_sub_le (h : ℬ ≤ ℬ') (he : e ∈ 𝓔) (hT : T e = atoms (ℬ e))
    (hgap : totalEnergy 𝓔 T ℬ' - totalEnergy 𝓔 T ℬ ≤ τ)
    (hreg : ∀ A ∈ T e, DiscrepancyLE e A (lower ℬ' e) κ) : IsRegularAt ℬ e τ κ := by
  refine ⟨lower ℬ' e, lower_mono h e, le_trans (le_of_eq ?_) <|
    (sum_energy_sub_le_totalEnergy_sub T h he).trans hgap, hT ▸ hreg⟩
  rw [hT]
  congr with A
  rw [energy_eq_add _ (lower_mono h e), add_sub_cancel_left]

lemma sum_card_atoms_le (𝓔 : Finset (Finset J)) {m : ℕ} (hm : ∀ f, #(ℬ f) ≤ m) :
    ∑ e ∈ 𝓔, (#(atoms (ℬ e)) : ℝ) ≤ 2 ^ Fintype.card J * 2 ^ m := by
  apply (sum_le_card_nsmul _ _ (2 ^ m) _).trans
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_le_univ 𝓔).trans_eq (Fintype.card_finset (α := J))
  · intro e _
    exact_mod_cast (card_atoms_le _).trans (Nat.pow_le_pow_right two_pos (hm e))

/-- The bound for the size of the families in the regularity lemma for `n` indices, regular at
the sets of size less than `D`, starting from families of size at most `m`. -/
noncomputable def regularityBound (n : ℕ) (τ κ : ℕ → ℝ) : ℕ → ℕ → ℕ
  | 0, m => m
  | D + 1, m => (range ((refineBound (2 ^ n * 2 ^ m) fun M ↦ κ (regularityBound n τ κ D M))^[
      ⌈2 ^ n * 2 ^ m / τ m⌉₊] m + 1)).sup (regularityBound n τ κ D)

/-- **The regularity lemma.** For functions `τ` and `κ` with positive values that do not increase,
every supported system with families of size at most `m` can be enlarged to a supported system
`ℬ` with families of size at most `regularityBound #J τ κ D m`, with the same families at sets
of size at least `D - 1`, and regular at every `e ∈ H` with `#e < D`: the mean square bound is
`τ` of the largest size of a family at the level of `e`, and the discrepancy bound is `κ` of the
largest size of a family. -/
theorem exists_isRegularAt (J : Type u) [Fintype J] [DecidableEq J] {τ κ : ℕ → ℝ}
    (hτ : ∀ m, 0 < τ m) (hτ' : Antitone τ) (hκ : ∀ m, 0 < κ m) (hκ' : Antitone κ) (D m : ℕ)
    (V : Type v) [Fintype V] [DecidableEq V] (H : Finset (Finset J))
    (ℬ₀ : Finset J → Finset (Finset (J → V))) (hℬ₀ : Supported ℬ₀) (hm : ∀ f, #(ℬ₀ f) ≤ m) :
    ∃ ℬ, ℬ₀ ≤ ℬ ∧ Supported ℬ ∧ (∀ f, #(ℬ f) ≤ regularityBound (Fintype.card J) τ κ D m) ∧
      (∀ f, D ≤ #f + 1 → ℬ f = ℬ₀ f) ∧
      ∀ e ∈ H, #e < D → IsRegularAt ℬ e (τ (levelCard ℬ #e)) (κ (maxCard ℬ)) := by
  induction D generalizing m ℬ₀ with
  | zero => exact ⟨ℬ₀, le_rfl, hℬ₀, hm, fun _ _ ↦ rfl, by simp⟩
  | succ D ih =>
    obtain ⟨M, ℬc, ℬf, hM, hle, hcf, hℬc, hMc, hframe, hgap, hreg⟩ :=
      exists_coarse_fine (𝓔 := {e ∈ H | #e = D}) (T := fun e ↦ atoms (ℬ₀ e))
        (sum_card_atoms_le _ hm) (hτ m)
        (fun M ↦ hκ (regularityBound (Fintype.card J) τ κ D M)) hℬ₀ hm
    obtain ⟨ℬ, hle', hℬ, hcard, hframe', hreg'⟩ := ih M ℬc hℬc hMc
    have h₀ : ∀ f, D ≤ #f → ℬ f = ℬ₀ f := by
      intro f hf
      rw [hframe' f (by grind), hframe f (by grind)]
    refine ⟨ℬ, hle.trans hle', hℬ, fun f ↦ (hcard f).trans
      (le_sup (f := regularityBound (Fintype.card J) τ κ D) (by grind)),
      fun f hf ↦ h₀ f (by grind), ?_⟩
    intro e he hD
    obtain hD | rfl := Nat.lt_succ_iff_lt_or_eq.mp hD
    · exact hreg' e he hD
    · apply IsRegularAt.mono _ (hτ' (levelCard_le fun f hf ↦ h₀ f hf.ge ▸ hm f))
        (hκ' (maxCard_le hcard))
      apply IsRegularAt.congr _ (hframe' e (by grind)) fun k hk ↦ hframe' _ (by grind)
      apply isRegularAt_of_totalEnergy_sub_le (𝓔 := {e' ∈ H | #e' = #e})
        (T := fun e ↦ atoms (ℬ₀ e)) hcf (mem_filter.mpr ⟨he, rfl⟩) _ hgap
        (hreg e (mem_filter.mpr ⟨he, rfl⟩))
      rw [hframe e (by grind)]

end HypergraphRemovalLemma
