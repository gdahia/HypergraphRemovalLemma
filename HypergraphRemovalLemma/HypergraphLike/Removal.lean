/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Mathlib.Combinatorics.HypergraphLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import HypergraphRemovalLemma.MapCount
import HypergraphRemovalLemma.SetFamily
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The removal lemma for hypergraph-like structures

Let `F` and `G` be hypergraph-like structures with vertices in `W` and `V`. A map `φ : W → V` is a
homomorphism from `F` to `G` if it takes values in the vertices of `G` and maps the set of vertices
incident to each edge of `F` onto the set of vertices incident to some edge of `G`.

## Main definitions

* `HypergraphLike.IsHom F G φ`: `φ` is a homomorphism from `F` to `G`.

## Main statements

* `HypergraphLike.hom_removal`: for every `ε > 0` there is `δ > 0` such that, if every edge of `F`
  has at most `k` incident vertices and there are at most `δ |V(G)| ^ |W|` homomorphisms from `F`
  to `G`, then there is a set `D` of at most `ε |V(G)| ^ k` vertex sets of edges of `G` such that
  every homomorphism maps the vertex set of an edge of `F` onto a member of `D`.
* `HypergraphLike.copy_removal`: the same for injective homomorphisms.
-/

@[expose] public section

open Function Set

namespace HypergraphLike

universe u v

variable {W : Type u} {V : Type v} {I₁ E₁ I₂ E₂ Gr₁ Gr₂ : Type*} [HypergraphLike W I₁ E₁ Gr₁]
  [HypergraphLike V I₂ E₂ Gr₂] {F : Gr₁} {G : Gr₂} {φ : W → V}

/-- A map `φ` between the vertex types of two hypergraph-like structures `F` and `G` is a
homomorphism if it takes values in the vertices of `G` and maps the set of vertices incident to
each edge of `F` onto the set of vertices incident to some edge of `G`. -/
def IsHom (F : Gr₁) (G : Gr₂) (φ : W → V) : Prop :=
  (∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), ∃ e' ∈ E(G), incVerts G e' = φ '' incVerts F e

lemma IsHom.apply_mem_verts (h : IsHom F G φ) (w : W) : φ w ∈ V(G) := h.1 w

/-- A structure with finitely many vertices has finitely many vertex sets of edges. -/
lemma finite_image_incVerts (hG : V(G).Finite) : (incVerts G '' E(G)).Finite := by
  refine hG.finite_subsets.subset ?_
  rintro _ ⟨e, -, rfl⟩
  exact incVerts_subset_verts

/-- There are finitely many homomorphisms into a structure with finitely many vertices. -/
lemma finite_setOf_isHom [Finite W] (hG : V(G).Finite) : {φ : W → V | IsHom F G φ}.Finite :=
  (Finite.pi' fun _ ↦ hG).subset fun _ h ↦ h.apply_mem_verts

lemma finite_setOf_forall_mem_verts_and_not_injective [Finite W] (hG : V(G).Finite) :
    {φ : W → V | (∀ w, φ w ∈ V(G)) ∧ ¬ Injective φ}.Finite :=
  (Finite.pi' fun _ ↦ hG).subset fun _ ↦ And.left

/-- Homomorphisms into `G` are the maps into the vertices of `G` that send the vertex sets of the
edges of `F` to vertex sets of edges of `G`. -/
lemma isHom_val_comp_iff {x : W → V(G)} :
    IsHom F G (Subtype.val ∘ x) ↔ ∀ s ∈ incVerts F '' E(F),
      x '' s ∈ {t : Set V(G) | Subtype.val '' t ∈ incVerts G '' E(G)} := by
  simp [IsHom, image_image]

lemma ncard_setOf_isHom_val_comp_le [Finite W] (hG : V(G).Finite) :
    {x : W → V(G) | IsHom F G (Subtype.val ∘ x)}.ncard ≤ {φ : W → V | IsHom F G φ}.ncard :=
  (ncard_image_of_injective _ Subtype.val_injective.comp_left).symm.trans_le
    (ncard_le_ncard (image_subset_iff.mpr fun _ h ↦ h) (finite_setOf_isHom hG))

/-- There are at most as many homomorphisms as injective homomorphisms and non-injective maps. -/
lemma ncard_setOf_isHom_le_add [Finite W] (hG : V(G).Finite) :
    {φ : W → V | IsHom F G φ}.ncard ≤ {φ : W → V | IsHom F G φ ∧ Injective φ}.ncard +
      {φ : W → V | (∀ w, φ w ∈ V(G)) ∧ ¬ Injective φ}.ncard := by
  refine (ncard_le_ncard ?_ (((finite_setOf_isHom hG).subset fun _ ↦ And.left).union
    (finite_setOf_forall_mem_verts_and_not_injective hG))).trans (ncard_union_le _ _)
  intro φ hφ
  by_cases h : Injective φ
  · exact .inl ⟨hφ, h⟩
  · exact .inr ⟨hφ.apply_mem_verts, h⟩

/-- **The removal lemma for hypergraph-like structures.** For every `ε > 0` there is `δ > 0` such
that the following holds. Let `F` be a hypergraph-like structure with vertices in `W` whose edges
have at most `k` incident vertices, and `G` one with finitely many vertices. If there are at most
`δ |V(G)| ^ |W|` homomorphisms from `F` to `G`, then there is a set `D` of at most `ε |V(G)| ^ k`
vertex sets of edges of `G` such that every homomorphism maps the vertex set of an edge of `F`
onto a member of `D`. -/
theorem hom_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type v} {I₁ E₁ I₂ E₂ Gr₁ Gr₂ : Type*} [HypergraphLike W I₁ E₁ Gr₁]
      [HypergraphLike V I₂ E₂ Gr₂] (F : Gr₁) (G : Gr₂) (k : ℕ), V(G).Finite →
      (∀ e ∈ E(F), (incVerts F e).ncard ≤ k) →
      {φ : W → V | IsHom F G φ}.ncard ≤ δ * V(G).ncard ^ Fintype.card W →
      ∃ D ⊆ incVerts G '' E(G), D.ncard ≤ ε * V(G).ncard ^ k ∧
        ∀ φ, IsHom F G φ → ∃ e ∈ E(F), φ '' incVerts F e ∈ D := by
  obtain ⟨δ, hδ, h⟩ := HypergraphRemovalLemma.setFamily_removal.{u, v} W hε
  refine ⟨δ, hδ, ?_⟩
  intro V _ _ _ _ _ _ _ _ F G k hG hk hcount
  have := hG.fintype
  rw [ncard_eq_toFinset_card' V(G), toFinset_card] at hcount ⊢
  obtain ⟨D, hD, hDcard, hDhom⟩ := h V(G) (incVerts F '' E(F))
    {t | Subtype.val '' t ∈ incVerts G '' E(G)} k (forall_mem_image.mpr hk)
    ((Nat.cast_le.mpr ((ncard_le_ncard fun _ h ↦ isHom_val_comp_iff.mpr h).trans
      (ncard_setOf_isHom_val_comp_le hG))).trans hcount)
  refine ⟨image Subtype.val '' D, image_subset_iff.mpr hD,
    (Nat.cast_le.mpr (ncard_image_le D.toFinite)).trans hDcard, ?_⟩
  intro φ hφ
  obtain ⟨_, ⟨e, he, rfl⟩, hs⟩ := hDhom (fun w ↦ ⟨φ w, hφ.apply_mem_verts w⟩)
    (isHom_val_comp_iff.mp hφ)
  exact ⟨e, he, _, hs, image_image _ _ _⟩

private lemma cast_le_half_mul_pow {N n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hN : N * n ≤ m ^ 2 * n ^ m) (hn : 2 * m ^ 2 / δ + 1 ≤ n) : N ≤ δ / 2 * n ^ m := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hm : (m : ℝ) ^ 2 ≤ δ / 2 * n := by
    linarith [(div_le_iff₀ hδ).mp ((le_add_of_nonneg_right zero_le_one).trans hn)]
  refine le_of_mul_le_mul_right ?_ hn0
  refine (by exact_mod_cast hN : (N : ℝ) * n ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ m).trans ?_
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hn0.le m)).trans_eq (by ring)

private lemma lt_one_of_le_mul_pow {x δ t n : ℝ} {m : ℕ} (ht : 0 < t)
    (hδ : δ ≤ 1 / (2 * t ^ m)) (hn0 : 0 ≤ n) (hn : n ≤ t) (hx : x ≤ δ * n ^ m) : x < 1 := by
  refine hx.trans_lt ((mul_le_mul hδ (pow_le_pow_left₀ hn0 hn m) (by positivity)
    (by positivity)).trans_lt ?_)
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith [pow_pos ht m]

/-- **The removal lemma for copies in hypergraph-like structures.** For every `ε > 0` there is
`δ > 0` such that the following holds. Let `F` be a hypergraph-like structure with vertices in `W`
whose edges have at most `k` incident vertices, and `G` one with finitely many vertices. If there
are at most `δ |V(G)| ^ |W|` injective homomorphisms from `F` to `G`, then there is a set `D` of at
most `ε |V(G)| ^ k` vertex sets of edges of `G` such that every injective homomorphism maps the
vertex set of an edge of `F` onto a member of `D`. -/
theorem copy_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type v} {I₁ E₁ I₂ E₂ Gr₁ Gr₂ : Type*} [HypergraphLike W I₁ E₁ Gr₁]
      [HypergraphLike V I₂ E₂ Gr₂] (F : Gr₁) (G : Gr₂) (k : ℕ), V(G).Finite →
      (∀ e ∈ E(F), (incVerts F e).ncard ≤ k) →
      {φ : W → V | IsHom F G φ ∧ Injective φ}.ncard ≤ δ * V(G).ncard ^ Fintype.card W →
      ∃ D ⊆ incVerts G '' E(G), D.ncard ≤ ε * V(G).ncard ^ k ∧
        ∀ φ, IsHom F G φ → Injective φ → ∃ e ∈ E(F), φ '' incVerts F e ∈ D := by
  obtain ⟨δ, hδ, h⟩ := hom_removal W hε
  refine ⟨min (δ / 2) (1 / (2 * (2 * (Fintype.card W : ℝ) ^ 2 / δ + 1) ^ Fintype.card W)),
    by positivity, ?_⟩
  intro V _ _ _ _ _ _ _ _ F G k hG hk hcount
  rcases le_or_gt (2 * (Fintype.card W : ℝ) ^ 2 / δ + 1) (V(G).ncard : ℝ) with hn | hn
  · refine (h F G k hG hk ?_).imp fun D ⟨hD, hDcard, hDhom⟩ ↦ ⟨hD, hDcard, fun φ hφ _ ↦ hDhom φ hφ⟩
    refine (Nat.cast_le.mpr (ncard_setOf_isHom_le_add hG)).trans ?_
    rw [Nat.cast_add]
    linarith [cast_le_half_mul_pow hδ
      (HypergraphRemovalLemma.ncard_forall_mem_and_not_injective_mul_le hG) hn,
      hcount.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg (Nat.cast_nonneg _) _))]
  · refine ⟨∅, empty_subset _, by simpa using by positivity, ?_⟩
    intro φ hφ hinj
    exact absurd ⟨hφ, hinj⟩ (eq_empty_iff_forall_notMem.mp
      (HypergraphRemovalLemma.eq_empty_of_ncard_lt_one
        ((finite_setOf_isHom hG).subset fun _ ↦ And.left)
        (lt_one_of_le_mul_pow (by positivity) (min_le_right _ _) (Nat.cast_nonneg _) hn.le
          hcount)) φ)

end HypergraphLike
