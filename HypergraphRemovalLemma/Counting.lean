/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Bundle

import HypergraphRemovalLemma.Average
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# The counting lemma

Let `A e`, `e ∈ H`, be sets of maps `J → V` with `A e` depending only on `e`. Suppose that, on the
set `below A e` of the maps lying in `A f` for every proper subset `f` of `e`, the indicator of
`A e` is `p e + b + c`, where `p e` is a number, `b` is small in mean square on `below A e` and
`c` does not correlate with intersections of sets depending only on the faces of `e`. Then the
proportion of copies of a bundle `G` over `H` is close to the product of `p (g.image π)` over
`g ∈ G`. This is Section 4 of Tao's paper.

## Main definitions

* `below A e`: the maps lying in `A f` for every proper subset `f` of `e`.
* `IsRegularFamily H A p ρ η κ`: the hypotheses on the sets `A e`.
* `IsAdmissible ρ η κ θ ρ₀ N`: the hypotheses on the parameters.

## Main statements

* `abs_expect_ind_copies_sub_prod_le`: the counting lemma.

## References

* Terence Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace HypergraphRemovalLemma

universe u v w

variable {J : Type u} {V : Type v} {K : Type w} [Fintype J] [DecidableEq J] [Fintype V]
  [DecidableEq V] [Fintype K] [DecidableEq K] {H : Finset (Finset J)}
  {A : Finset J → Finset (J → V)} {p : Finset J → ℝ} {ρ η : ℕ → ℝ} {κ θ ρ₀ : ℝ} {N : ℕ}
  {π : K → J} {G : Finset (Finset K)} {g₀ : Finset K} {b c : (J → V) → ℝ}

/-- The maps lying in `A f` for every proper subset `f` of `e`. -/
def below (A : Finset J → Finset (J → V)) (e : Finset J) : Finset (J → V) :=
  {x | ∀ f ∈ e.ssubsets, x ∈ A f}

/-- The hypotheses of the counting lemma on the sets `A e`, `e ∈ H`: the set `A e` depends only
on `e` and, on `below A e`, its indicator is `p e + b + c`, where `ρ #e ≤ p e ≤ 1`, the mean
square of `b` on `below A e` is at most `η #e`, and `c` has correlation at most `κ` with every
intersection of sets `u k`, `k ∈ e`, where `u k` depends only on `e.erase k`. -/
structure IsRegularFamily (H : Finset (Finset J)) (A : Finset J → Finset (J → V))
    (p : Finset J → ℝ) (ρ η : ℕ → ℝ) (κ : ℝ) : Prop where
  dependsOn : ∀ e ∈ H, DependsOn (· ∈ A e) e
  le_p : ∀ e ∈ H, ρ #e ≤ p e
  p_le_one : ∀ e ∈ H, p e ≤ 1
  exists_decomp : ∀ e ∈ H, ∃ b c : (J → V) → ℝ,
    (∀ x ∈ below A e, ind (A e) x = p e + b x + c x) ∧
    𝔼 x, b x ^ 2 * ind (below A e) x ≤ η #e * 𝔼 x, ind (below A e) x ∧
    ∀ u : J → Finset (J → V), (∀ k ∈ e, DependsOn (· ∈ u k) (e.erase k)) →
      |𝔼 x, c x * ind {x | ∀ k ∈ e, x ∈ u k} x| ≤ κ

/-- The hypotheses of the counting lemma on the parameters. -/
structure IsAdmissible (ρ η : ℕ → ℝ) (κ θ ρ₀ : ℝ) (N : ℕ) : Prop where
  ρ₀_pos : 0 < ρ₀
  ρ₀_le : ∀ j, ρ₀ ≤ ρ j
  η_nonneg : ∀ j, 0 ≤ η j
  θ_nonneg : 0 ≤ θ
  two_mul_le : 2 * θ * N ≤ 1
  η_le : ∀ j, 4 * η j ≤ (θ * ρ j ^ N) ^ 2
  κ_le : κ ≤ θ * ρ₀ ^ N

/-! ### Copies with prescribed values on an edge -/

section Piecewise

variable (hA : IsRegularFamily H A p ρ η κ) (hG : IsBundle H π G) (hg₀ : g₀ ∈ G)
include hA hG hg₀

/-- A map that is `x ∘ π` on `g₀` is a copy of the proper subsets of `g₀` exactly when `x` lies
in `below A (g₀.image π)`. -/
lemma piecewise_mem_copies_ssubsets (x : J → V) (w : K → V) :
    g₀.piecewise (x ∘ π) w ∈ copies A π g₀.ssubsets ↔ x ∈ below A (g₀.image π) := by
  simp only [mem_copies, below, mem_filter_univ, ssubsets_image (hG.injOn g₀ hg₀),
    forall_mem_image]
  apply forall₂_congr
  intro g hg
  rw [mem_ssubsets] at hg
  exact piecewise_comp_mem_edgeSet hg.subset
    (hA.dependsOn _ (hG.image_mem g (hG.subset_mem g₀ hg₀ g hg.subset))) x w

/-- On the maps that are `x ∘ π` on `g₀`, the indicator of the copies of `G` is the indicator of
the copies of `G.erase g₀` times `p + b x + c x`. -/
lemma ind_copies_piecewise
    (hdec : ∀ x ∈ below A (g₀.image π), ind (A (g₀.image π)) x = p (g₀.image π) + b x + c x)
    (x : J → V) (w : K → V) :
    ind (copies A π G) (g₀.piecewise (x ∘ π) w) =
      (p (g₀.image π) + b x + c x) * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w) := by
  simp only [ind_apply (copies A π G), mem_copies_iff_of_mem hg₀, piecewise_comp_mem_edgeSet
    subset_rfl (hA.dependsOn _ (hG.image_mem g₀ hg₀))]
  by_cases h : g₀.piecewise (x ∘ π) w ∈ copies A π (G.erase g₀)
  · rw [← hdec x ((piecewise_mem_copies_ssubsets hA hG hg₀ x w).mp
      (copies_anti A π (hG.ssubsets_subset_erase hg₀) h))]
    simp [h, ind_apply]
  · simp [h, ind_apply]

/-- On the maps that are `x ∘ π` on `g₀`, a copy of `G.erase g₀` has `x` in
`below A (g₀.image π)` and is a copy of the smaller edges not contained in `g₀`. -/
lemma ind_copies_erase_piecewise_le (x : J → V) (w : K → V) :
    ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w) ≤
      ind (below A (g₀.image π)) x * ind (copies A π (offFaces g₀ G)) (g₀.piecewise (x ∘ π) w) := by
  by_cases h : g₀.piecewise (x ∘ π) w ∈ copies A π (G.erase g₀)
  · simp [ind_apply, h, copies_anti A π (offFaces_subset_erase g₀ G) h,
      (piecewise_mem_copies_ssubsets hA hG hg₀ x w).mp
        (copies_anti A π (hG.ssubsets_subset_erase hg₀) h)]
  · apply (le_of_eq _).trans (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
    simp [ind_apply, h]

/-- The contribution of `b` to the proportion of copies, by the Cauchy–Schwarz inequality. -/
lemma sq_expect_mul_ind_copies_le (b : (J → V) → ℝ) :
    (𝔼 x, 𝔼 w, b x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w)) ^ 2 ≤
      (𝔼 x, b x ^ 2 * ind (below A (g₀.image π)) x) *
        𝔼 x, ind (below A (g₀.image π)) x *
          (𝔼 w, ind (copies A π (offFaces g₀ G)) (g₀.piecewise (x ∘ π) w)) ^ 2 := by
  have h : |𝔼 x, 𝔼 w, b x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w)| ≤
      𝔼 x, (|b x| * ind (below A (g₀.image π)) x) * (ind (below A (g₀.image π)) x *
        𝔼 w, ind (copies A π (offFaces g₀ G)) (g₀.piecewise (x ∘ π) w)) := by
    refine (abs_expect_le _ _).trans (expect_le_expect ?_)
    intro x _
    rw [← mul_expect, abs_mul, abs_of_nonneg (expect_nonneg fun _ _ ↦ ind_nonneg _ _), mul_assoc,
      ← mul_assoc (ind _ x), ind_mul_self]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [mul_expect]
    apply expect_le_expect
    intro w _
    exact ind_copies_erase_piecewise_le hA hG hg₀ x w
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
  apply (expect_mul_sq_le_sq_mul_sq _ _ _).trans_eq
  simp_rw [mul_pow, sq_abs, ind_sq]

variable [Nonempty V]

/-- The proportion of copies of `G` in terms of that of `G.erase g₀`, where the indicator of
`A (g₀.image π)` is `p + b + c` on `below A (g₀.image π)`. -/
lemma expect_ind_copies_eq
    (hdec : ∀ x ∈ below A (g₀.image π), ind (A (g₀.image π)) x = p (g₀.image π) + b x + c x) :
    𝔼 v, ind (copies A π G) v = p (g₀.image π) * 𝔼 v, ind (copies A π (G.erase g₀)) v +
      𝔼 x, 𝔼 w, b x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w) +
      𝔼 x, 𝔼 w, c x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w) := by
  rw [expect_piecewise_comp (hG.injOn g₀ hg₀),
    expect_piecewise_comp (hG.injOn g₀ hg₀) fun v ↦ ind (copies A π (G.erase g₀)) v, mul_expect,
    ← expect_add_distrib, ← expect_add_distrib]
  congr with x
  rw [mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  congr with w
  rw [ind_copies_piecewise hA hG hg₀ hdec]
  ring

/-- The proportion of copies of the proper subsets of `g₀` is the density of
`below A (g₀.image π)`. -/
lemma expect_ind_copies_ssubsets :
    𝔼 v, ind (copies A π g₀.ssubsets) v = 𝔼 x, ind (below A (g₀.image π)) x := by
  rw [expect_piecewise_comp (hG.injOn g₀ hg₀)]
  simp [ind_apply, piecewise_mem_copies_ssubsets hA hG hg₀]

/-- The proportion of copies of the doubled bundle. -/
lemma expect_ind_copies_double :
    𝔼 v, ind (copies A (Sum.elim π π) (double g₀ G)) v =
      𝔼 x, ind (below A (g₀.image π)) x *
        (𝔼 w, ind (copies A π (offFaces g₀ G)) (g₀.piecewise (x ∘ π) w)) ^ 2 := by
  rw [expect_sumElim, expect_piecewise_comp (hG.injOn g₀ hg₀)]
  congr with x
  simp_rw [ind_copies_double, Sum.elim_comp_inl, elim_piecewise_comp_twin,
    ind_apply (copies A π g₀.ssubsets), piecewise_mem_copies_ssubsets hA hG hg₀, ← ind_apply,
    mul_assoc, ← mul_expect, ← expect_mul, pow_two]

end Piecewise

/-! ### The discrepancy term -/

/-- The maps `x` such that the map that is `x ∘ π` on `g₀` and `w` elsewhere lies in the edge set
of every `g ∈ G` whose intersection with `g₀` does not involve `k`. -/
def faceSet (A : Finset J → Finset (J → V)) (π : K → J) (G : Finset (Finset K)) (g₀ : Finset K)
    (w : K → V) (k : J) : Finset (J → V) :=
  {x | ∀ g ∈ G, k ∉ (g ∩ g₀).image π → g₀.piecewise (x ∘ π) w ∈ edgeSet A π g}

lemma dependsOn_faceSet (A : Finset J → Finset (J → V)) (π : K → J) (G : Finset (Finset K))
    (g₀ : Finset K) (w : K → V) (k : J) :
    DependsOn (· ∈ faceSet A π G g₀ w k) ((g₀.image π).erase k) := by
  intro x y hxy
  simp only [faceSet, mem_filter_univ]
  refine propext (forall₃_congr ?_)
  intro g hg hk
  apply mem_edgeSet_congr
  intro k' hk'
  by_cases hk₀ : k' ∈ g₀
  · simp only [piecewise_eq_of_mem _ _ _ hk₀, Function.comp_apply]
    apply hxy
    rw [mem_coe, mem_erase]
    exact ⟨fun h ↦ hk (h ▸ mem_image_of_mem π (mem_inter.mpr ⟨hk', hk₀⟩)),
      mem_image_of_mem π hk₀⟩
  · simp [hk₀]

lemma forall_mem_faceSet_iff (hG : IsBundle H π G) (hg₀ : g₀ ∈ G) (hmax : ∀ g ∈ G, #g ≤ #g₀)
    (x : J → V) (w : K → V) :
    (∀ k ∈ g₀.image π, x ∈ faceSet A π (G.erase g₀) g₀ w k) ↔
      g₀.piecewise (x ∘ π) w ∈ copies A π (G.erase g₀) := by
  simp only [faceSet, mem_filter_univ, mem_copies]
  refine ⟨?_, fun h k _ g hg _ ↦ h g hg⟩
  intro h g hg
  have hlt : #((g ∩ g₀).image π) < #(g₀.image π) := by
    obtain ⟨hne, hgG⟩ := mem_erase.mp hg
    rw [hG.card_image hg₀]
    refine card_image_le.trans_lt (card_lt_card ⟨inter_subset_right, ?_⟩)
    intro h'
    exact hne (eq_of_subset_of_card_le (h'.trans inter_subset_left) (hmax g hgG)).symm
  obtain ⟨k, hk, hk'⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact h k hk g hg hk'

/-- The contribution of `c` to the proportion of copies is at most its discrepancy. -/
lemma abs_expect_mul_ind_copies_le [Nonempty V] (hG : IsBundle H π G) (hg₀ : g₀ ∈ G)
    (hmax : ∀ g ∈ G, #g ≤ #g₀)
    (hc : ∀ u : J → Finset (J → V),
      (∀ k ∈ g₀.image π, DependsOn (· ∈ u k) ((g₀.image π).erase k)) →
      |𝔼 x, c x * ind {x | ∀ k ∈ g₀.image π, x ∈ u k} x| ≤ κ) :
    |𝔼 x, 𝔼 w, c x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w)| ≤ κ := by
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro w _
  convert hc (faceSet A π (G.erase g₀) g₀ w) fun k _ ↦ dependsOn_faceSet A π _ g₀ w k using 4
    with x
  simp only [ind_apply, mem_filter_univ, forall_mem_faceSet_iff hG hg₀ hmax]

/-! ### The counting lemma -/

omit [Fintype K] [DecidableEq K] in
lemma IsRegularFamily.prod_pos (hA : IsRegularFamily H A p ρ η κ)
    (hP : IsAdmissible ρ η κ θ ρ₀ N) (hG : IsBundle H π G) {S : Finset (Finset K)}
    (hS : S ⊆ G) : 0 < ∏ g ∈ S, p (g.image π) :=
  Finset.prod_pos fun g hg ↦ hP.ρ₀_pos.trans_le <|
    (hP.ρ₀_le _).trans (hA.le_p _ (hG.image_mem g (hS hg)))

omit [Fintype K] [DecidableEq K] in
lemma IsRegularFamily.ρ_le_one (hA : IsRegularFamily H A p ρ η κ) {e : Finset J} (he : e ∈ H) :
    ρ #e ≤ 1 :=
  (hA.le_p e he).trans (hA.p_le_one e he)

omit [Fintype K] [DecidableEq K] in
/-- A power of a lower bound for the `ρ #(g.image π)` is a lower bound for the product of the
`p (g.image π)`. -/
lemma IsRegularFamily.pow_le_prod (hA : IsRegularFamily H A p ρ η κ) (hG : IsBundle H π G)
    {S : Finset (Finset K)} (hS : S ⊆ G) (hSN : #S ≤ N) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (h : ∀ g ∈ S, r ≤ ρ #(g.image π)) : r ^ N ≤ ∏ g ∈ S, p (g.image π) := by
  apply (pow_le_pow_of_le_one hr hr₁ hSN).trans
  rw [← prod_const]
  apply prod_le_prod₀
  · intro _ _
    exact hr
  · intro g hg
    exact (h g hg).trans (hA.le_p _ (hG.image_mem g (hS hg)))

private lemma mul_le_sq_mul {X Y Q a b t r s : ℝ} (hX : X ≤ s * Y) (hY : Y ≤ 2 * a)
    (hQ : Q ≤ 2 * (a * b ^ 2)) (hQ₀ : 0 ≤ Q) (hs₀ : 0 ≤ s) (hs : 4 * s ≤ (θ * r) ^ 2)
    (hr : 0 ≤ r) (hrt : r ≤ t) (hθ : 0 ≤ θ) (ha : 0 ≤ a) : X * Q ≤ (θ * (a * b * t)) ^ 2 := by
  apply (mul_le_mul (hX.trans (mul_le_mul_of_nonneg_left hY hs₀)) hQ hQ₀ (by positivity)).trans
  nlinarith [mul_le_mul_of_nonneg_right (hs.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hrt hθ) 2)) (sq_nonneg (a * b))]

private lemma le_two_mul_of_abs_sub_le {x P : ℝ} {n : ℕ} (h : |x - P| ≤ 2 * θ * n * P)
    (hn : 2 * θ * n ≤ 1) (hP : 0 ≤ P) : x ≤ 2 * P := by
  linarith [le_abs_self (x - P), mul_le_mul_of_nonneg_right hn hP]

variable [Nonempty V]

/-- The contribution of `b` to the proportion of copies is at most `θ` times the product of the
`p (g.image π)`, if the mean square of `b` is small and the proper subsets of `g₀` and the doubled
bundle have at most twice the expected proportion of copies. -/
lemma abs_expect_mul_ind_copies_le_of_expect_sq_le (hA : IsRegularFamily H A p ρ η κ)
    (hP : IsAdmissible ρ η κ θ ρ₀ N) (hG : IsBundle H π G) (hg₀ : g₀ ∈ G)
    (hmax : ∀ g ∈ G, #g ≤ #g₀) (hN : #G ≤ N)
    (hb : 𝔼 x, b x ^ 2 * ind (below A (g₀.image π)) x ≤
      η #(g₀.image π) * 𝔼 x, ind (below A (g₀.image π)) x)
    (h₁ : 𝔼 v, ind (copies A π g₀.ssubsets) v ≤ 2 * ∏ g ∈ g₀.ssubsets, p (g.image π))
    (h₂ : 𝔼 v, ind (copies A (Sum.elim π π) (double g₀ G)) v ≤
      2 * ∏ g ∈ double g₀ G, p (g.image (Sum.elim π π))) :
    |𝔼 x, 𝔼 w, b x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w)| ≤
      θ * ∏ g ∈ G, p (g.image π) := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hP.θ_nonneg (hA.prod_pos hP hG subset_rfl).le)
  apply (sq_expect_mul_ind_copies_le hA hG hg₀ b).trans
  rw [hG.prod_eq_prod_ssubsets_mul hg₀ hmax fun g ↦ p (g.image π)]
  rw [expect_ind_copies_ssubsets hA hG hg₀] at h₁
  rw [expect_ind_copies_double hA hG hg₀, prod_double] at h₂
  apply mul_le_sq_mul hb h₁ h₂ (expect_nonneg fun x _ ↦ mul_nonneg (ind_nonneg _ _)
    (sq_nonneg _)) (hP.η_nonneg _) (hP.η_le _)
    (pow_nonneg (hP.ρ₀_pos.le.trans (hP.ρ₀_le _)) _) _ hP.θ_nonneg
    (hA.prod_pos hP hG ((hG.ssubsets_subset_erase hg₀).trans (erase_subset _ _))).le
  apply hA.pow_le_prod hG (S := {g ∈ G | #g = #g₀}) (filter_subset _ _)
    ((card_filter_le _ _).trans hN) (hP.ρ₀_pos.le.trans (hP.ρ₀_le _))
    (hA.ρ_le_one (hG.image_mem g₀ hg₀))
  intro g hg
  obtain ⟨hgG, hcard⟩ := mem_filter.mp hg
  rw [hG.card_image hgG, hcard, hG.card_image hg₀]

/-- The contribution of `c` to the proportion of copies is at most `θ` times the product of the
`p (g.image π)`. -/
lemma abs_expect_mul_ind_copies_le_mul_prod (hA : IsRegularFamily H A p ρ η κ)
    (hP : IsAdmissible ρ η κ θ ρ₀ N) (hG : IsBundle H π G) (hg₀ : g₀ ∈ G)
    (hmax : ∀ g ∈ G, #g ≤ #g₀) (hN : #G ≤ N)
    (hc : ∀ u : J → Finset (J → V),
      (∀ k ∈ g₀.image π, DependsOn (· ∈ u k) ((g₀.image π).erase k)) →
      |𝔼 x, c x * ind {x | ∀ k ∈ g₀.image π, x ∈ u k} x| ≤ κ) :
    |𝔼 x, 𝔼 w, c x * ind (copies A π (G.erase g₀)) (g₀.piecewise (x ∘ π) w)| ≤
      θ * ∏ g ∈ G, p (g.image π) := by
  apply (abs_expect_mul_ind_copies_le hG hg₀ hmax hc).trans (hP.κ_le.trans _)
  exact mul_le_mul_of_nonneg_left (hA.pow_le_prod hG subset_rfl hN hP.ρ₀_pos.le
    ((hP.ρ₀_le _).trans (hA.ρ_le_one (hG.image_mem g₀ hg₀))) fun _ _ ↦ hP.ρ₀_le _) hP.θ_nonneg

/-- The inductive step of the counting lemma: the estimate for `G` follows from the estimate for
`G.erase g₀`, where `g₀` is an edge of largest size, and from upper bounds for the proper subsets
of `g₀` and for the doubled bundle. -/
lemma abs_expect_ind_copies_sub_prod_le_of_erase (hA : IsRegularFamily H A p ρ η κ)
    (hP : IsAdmissible ρ η κ θ ρ₀ N) (hG : IsBundle H π G) (hg₀ : g₀ ∈ G)
    (hmax : ∀ g ∈ G, #g ≤ #g₀) (hN : #G ≤ N)
    (h₀ : |𝔼 v, ind (copies A π (G.erase g₀)) v - ∏ g ∈ G.erase g₀, p (g.image π)| ≤
      2 * θ * #(G.erase g₀) * ∏ g ∈ G.erase g₀, p (g.image π))
    (h₁ : 𝔼 v, ind (copies A π g₀.ssubsets) v ≤ 2 * ∏ g ∈ g₀.ssubsets, p (g.image π))
    (h₂ : 𝔼 v, ind (copies A (Sum.elim π π) (double g₀ G)) v ≤
      2 * ∏ g ∈ double g₀ G, p (g.image (Sum.elim π π))) :
    |𝔼 v, ind (copies A π G) v - ∏ g ∈ G, p (g.image π)| ≤
      2 * θ * #G * ∏ g ∈ G, p (g.image π) := by
  obtain ⟨b, c, hdec, hb, hc⟩ := hA.exists_decomp _ (hG.image_mem g₀ hg₀)
  have hB := abs_expect_mul_ind_copies_le_of_expect_sq_le hA hP hG hg₀ hmax hN hb h₁ h₂
  have hC := abs_expect_mul_ind_copies_le_mul_prod hA hP hG hg₀ hmax hN hc
  have hp := hP.ρ₀_pos.trans_le ((hP.ρ₀_le _).trans (hA.le_p _ (hG.image_mem g₀ hg₀)))
  rw [expect_ind_copies_eq hA hG hg₀ hdec, ← card_erase_add_one hg₀, Nat.cast_add_one]
  rw [← mul_prod_erase G _ hg₀] at hB hC ⊢
  rw [abs_le] at hB hC ⊢
  obtain ⟨hl, hu⟩ := abs_le.mp h₀
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_left hu hp.le]

/-- **The counting lemma.** For a regular family with admissible parameters, the proportion of
copies of a bundle `G` with edges of size less than `D` and `2 ^ D * #G ≤ N` differs from the
product of the `p (g.image π)` by at most `2 * θ * #G` times this product. -/
lemma abs_expect_ind_copies_sub_prod_le (hA : IsRegularFamily H A p ρ η κ)
    (hP : IsAdmissible ρ η κ θ ρ₀ N) {D : ℕ} (hG : IsBundle H π G) (hD : ∀ g ∈ G, #g < D)
    (hN : 2 ^ D * #G ≤ N) :
    |𝔼 v, ind (copies A π G) v - ∏ g ∈ G, p (g.image π)| ≤
      2 * θ * #G * ∏ g ∈ G, p (g.image π) := by
  induction D generalizing K with
  | zero =>
    rw [eq_empty_of_forall_notMem fun g hg ↦ Nat.not_lt_zero _ (hD g hg)]
    simp [copies, ind_apply]
  | succ D ih =>
    induction G using Finset.strongInduction with
    | H G ihG =>
      obtain rfl | hne := G.eq_empty_or_nonempty
      · simp [copies, ind_apply]
      obtain ⟨g₀, hg₀, hmax⟩ := G.exists_max_image card hne
      have hGN : #G ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
      have hθ : ∀ n : ℕ, n ≤ N → 2 * θ * n ≤ 1 := fun n hn ↦
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by linarith [hP.θ_nonneg])).trans
          hP.two_mul_le
      apply abs_expect_ind_copies_sub_prod_le_of_erase hA hP hG hg₀ hmax hGN
      · exact ihG _ (erase_ssubset hg₀) (hG.erase hmax) (fun g hg ↦ hD g (mem_of_mem_erase hg))
          ((Nat.mul_le_mul_left _ (card_erase_le)).trans hN)
      · apply le_two_mul_of_abs_sub_le (ih (hG.ssubsets hg₀) _ _) (hθ _ _) (hA.prod_pos hP
          (hG.ssubsets hg₀) subset_rfl).le
        · intro g hg
          exact (card_lt_card (mem_ssubsets.mp hg)).trans_le (Nat.lt_succ_iff.mp (hD g₀ hg₀))
        · exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos D.le_succ)
            (card_le_card ((hG.ssubsets_subset_erase hg₀).trans (erase_subset _ _)))).trans hN
        · exact (card_le_card ((hG.ssubsets_subset_erase hg₀).trans (erase_subset _ _))).trans hGN
      · apply le_two_mul_of_abs_sub_le (ih (hG.double hg₀) _ _) (hθ _ _) (hA.prod_pos hP
          (hG.double hg₀) subset_rfl).le
        · intro g hg
          exact (card_lt_of_mem_double hg).trans_le (Nat.lt_succ_iff.mp (hD g₀ hg₀))
        · exact (Nat.mul_le_mul_left _ (hG.card_double_le hg₀)).trans
            (by rwa [← mul_assoc, ← pow_succ])
        · exact (hG.card_double_le hg₀).trans <|
            (Nat.mul_le_mul_right _ (Nat.le_self_pow D.succ_ne_zero 2)).trans hN

end HypergraphRemovalLemma
