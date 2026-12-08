/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.HypergraphLike.Removal
public import HypergraphRemovalLemma.Mathlib.Combinatorics.Hypergraph.HypergraphLike

/-!
# The hypergraph removal lemma

Let `F` be a hypergraph on a type `W` whose edges have at most `k` vertices. This file derives
the removal lemma for copies of `F` in hypergraphs from the removal lemma for hypergraph-like
structures. A homomorphism from `F` to a hypergraph `G` is a map `φ` with values in the vertices
of `G` such that `φ '' e` is an edge of `G` for every edge `e` of `F`. A copy of `F` in `G` is an
injective homomorphism defined on the vertex set `V(F)`.

## Main statements

* `exists_edgeSet_subset_ncard_sdiff_le_forall_exists_image_notMem_of_ncard_le`:
  for finite `W`, every hypergraph `G` with finitely many vertices and at most
  `|V(G)| ^ |W| / ack (2 * |W| + 11) (|W| + ⌈1 / ε⌉₊)` homomorphisms from `F` has a
  subhypergraph `G'` on the same vertices, without homomorphisms from `F`, that misses at most
  `ε |V(G)| ^ k` edges of `G`.
* `hypergraph_removal`: the hypergraph removal lemma. For finite `V(F)`, the same for copies of
  `F`, with `|V(F)|` in place of `|W|` and `ack (2 * |V(F)| + 12)`.
-/

public section

open Function

namespace Hypergraph

universe u v

variable {W : Type u} {V : Type v} {F : Hypergraph W} {G : Hypergraph V} {φ : W → V}

/-- A homomorphism of hypergraph-like structures between hypergraphs is a map into the vertices
that sends edges onto edges. -/
lemma isHom_iff :
    HypergraphLike.IsHom F G φ ↔ (∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' e ∈ E(G) := by
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro e he
  rw [incVerts_eq he]
  constructor
  · rintro ⟨e', he', h⟩
    rw [← h, incVerts_eq he']
    exact he'
  · intro h
    exact ⟨_, h, incVerts_eq h⟩

private lemma ncard_incVerts_le {k : ℕ} (hk : ∀ e ∈ E(F), e.ncard ≤ k) :
    ∀ e ∈ E(F), (HypergraphLike.incVerts F e).ncard ≤ k :=
  fun e he ↦ (congrArg Set.ncard (incVerts_eq he)).trans_le (hk e he)

/-- The hypergraph obtained from `G` by deleting the edges in `D`. -/
private def deleteEdges (G : Hypergraph V) (D : Set (Set V)) : Hypergraph V where
  vertexSet := V(G)
  edgeSet := E(G) \ D
  subset_vertexSet_of_mem_edgeSet' _ he :=
    G.subset_vertexSet_of_mem_edgeSet' (Set.mem_of_mem_sdiff he)

private lemma ncard_edgeSet_diff_deleteEdges_le {D : Set (Set V)} (hG : V(G).Finite)
    (hD : D ⊆ HypergraphLike.incVerts G '' E(G)) :
    (E(G) \ E(deleteEdges G D)).ncard ≤ D.ncard :=
  Set.ncard_le_ncard (Set.sdiff_sdiff_right_self _ _ ▸ Set.inter_subset_right)
    ((HypergraphLike.finite_image_incVerts hG).subset hD)

private lemma exists_image_notMem_edgeSet_deleteEdges {D : Set (Set V)}
    (hφ : ∀ w, φ w ∈ V(G)) (hD : HypergraphLike.IsHom F G φ → ∃ e ∈ E(F), φ '' e ∈ D) :
    ∃ e ∈ E(F), φ '' e ∉ E(deleteEdges G D) := by
  by_contra! h
  obtain ⟨e, he, heD⟩ := hD (isHom_iff.mpr ⟨hφ, fun e he ↦ Set.mem_of_mem_sdiff (h e he)⟩)
  exact Set.notMem_of_mem_sdiff (h e he) heD

/-- **The hypergraph removal lemma for homomorphisms.** Let `F` be a hypergraph on `W` whose edges
have at most `k` vertices and `G` a hypergraph with finitely many vertices. If there are at most
`|V(G)| ^ |W| / ack (2 * |W| + 11) (|W| + ⌈1 / ε⌉₊)` homomorphisms from `F` to `G`, then there
is a hypergraph `G'` on the vertices of `G`, with `E(G') ⊆ E(G)` and
`|E(G) \ E(G')| ≤ ε |V(G)| ^ k`, without homomorphisms from `F`. -/
lemma exists_edgeSet_subset_ncard_sdiff_le_forall_exists_image_notMem_of_ncard_le [Fintype W]
    {ε : ℝ} (hε : 0 < ε) (F : Hypergraph W) (G : Hypergraph V) {k : ℕ} (hG : V(G).Finite)
    (hk : ∀ e ∈ E(F), e.ncard ≤ k)
    (hcount : {φ : W → V | (∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' e ∈ E(G)}.ncard ≤
      (V(G).ncard : ℝ) ^ Fintype.card W /
        ack (2 * Fintype.card W + 11) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
      (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
      ∀ φ : W → V, (∀ w, φ w ∈ V(G')) → ∃ e ∈ E(F), φ '' e ∉ E(G') := by
  simp only [← isHom_iff] at hcount
  obtain ⟨D, hD, hDcard, hDhom⟩ :=
    HypergraphLike.exists_subset_ncard_le_forall_isHom_exists_image_mem_of_ncard_le hε F G hG
      (ncard_incVerts_le hk) hcount
  refine ⟨deleteEdges G D, rfl, Set.sdiff_subset,
    (Nat.cast_le.mpr (ncard_edgeSet_diff_deleteEdges_le hG hD)).trans hDcard, ?_⟩
  intro φ hφ
  refine exists_image_notMem_edgeSet_deleteEdges hφ ?_
  intro h
  obtain ⟨e, he, heD⟩ := hDhom φ h
  exact ⟨e, he, incVerts_eq he ▸ heD⟩

/-- The removal lemma for injective homomorphisms defined on all of a finite type `W`. -/
private lemma exists_edgeSet_subset_ncard_sdiff_le_forall_injective_exists_image_notMem
    [Fintype W] {ε : ℝ} (hε : 0 < ε) (F : Hypergraph W) (G : Hypergraph V) {k : ℕ}
    (hG : V(G).Finite) (hk : ∀ e ∈ E(F), e.ncard ≤ k)
    (hcount : {φ : W → V | ((∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' e ∈ E(G)) ∧ Injective φ}.ncard ≤
      (V(G).ncard : ℝ) ^ Fintype.card W /
        ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
      (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
      ∀ φ : W → V, (∀ w, φ w ∈ V(G')) → Injective φ → ∃ e ∈ E(F), φ '' e ∉ E(G') := by
  simp only [← isHom_iff] at hcount
  obtain ⟨D, hD, hDcard, hDhom⟩ :=
    HypergraphLike.exists_subset_ncard_le_forall_isHom_injective_exists_image_mem_of_ncard_le hε F
      G hG (ncard_incVerts_le hk) hcount
  refine ⟨deleteEdges G D, rfl, Set.sdiff_subset,
    (Nat.cast_le.mpr (ncard_edgeSet_diff_deleteEdges_le hG hD)).trans hDcard, ?_⟩
  intro φ hφ hinj
  refine exists_image_notMem_edgeSet_deleteEdges hφ ?_
  intro h
  obtain ⟨e, he, heD⟩ := hDhom φ h hinj
  exact ⟨e, he, incVerts_eq he ▸ heD⟩

/-- The hypergraph `F` on the type of its vertices. -/
private def onVertexSet (F : Hypergraph W) : Hypergraph V(F) where
  vertexSet := Set.univ
  edgeSet := (Subtype.val ⁻¹' ·) '' E(F)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma ncard_edgeSet_onVertexSet_le {k : ℕ} (hk : ∀ e ∈ E(F), e.ncard ≤ k) :
    ∀ e ∈ E(onVertexSet F), e.ncard ≤ k := by
  rintro _ ⟨e, he, rfl⟩
  rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    (by simpa using he.subset_vertexSet)]
  exact hk e he

/-- **The hypergraph removal lemma.** Let `F` be a hypergraph with finitely many vertices whose
edges have at most `k` vertices, and `G` a hypergraph with finitely many vertices. If there are at
most `|V(G)| ^ |V(F)| / ack (2 * |V(F)| + 12) (|V(F)| + ⌈1 / ε⌉₊)` injective maps from `V(F)` to
`V(G)` that send the edges of `F` onto edges of `G`, then there is a hypergraph `G'` on the
vertices of `G`, with `E(G') ⊆ E(G)` and `|E(G) \ E(G')| ≤ ε |V(G)| ^ k`, into which there is no
such map. -/
theorem hypergraph_removal {ε : ℝ} (hε : 0 < ε) (F : Hypergraph W) (G : Hypergraph V) {k : ℕ}
    (hF : V(F).Finite) (hG : V(G).Finite) (hk : ∀ e ∈ E(F), e.ncard ≤ k)
    (hcount : {φ : V(F) → V | ((∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' (Subtype.val ⁻¹' e) ∈ E(G)) ∧
      Injective φ}.ncard ≤ (V(G).ncard : ℝ) ^ V(F).ncard /
        ack (2 * V(F).ncard + 12) (V(F).ncard + ⌈1 / ε⌉₊)) :
    ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
      (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
      ∀ φ : V(F) → V, (∀ w, φ w ∈ V(G')) → Injective φ →
        ∃ e ∈ E(F), φ '' (Subtype.val ⁻¹' e) ∉ E(G') := by
  have := hF.fintype
  obtain ⟨G', hV, hE, hcard, hfree⟩ :=
    exists_edgeSet_subset_ncard_sdiff_le_forall_injective_exists_image_notMem hε (onVertexSet F) G
      hG (ncard_edgeSet_onVertexSet_le hk)
      (by simpa [onVertexSet, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hcount)
  refine ⟨G', hV, hE, hcard, ?_⟩
  intro φ hφ hinj
  obtain ⟨_, ⟨e, he, rfl⟩, h⟩ := hfree φ hφ hinj
  exact ⟨e, he, h⟩

end Hypergraph
