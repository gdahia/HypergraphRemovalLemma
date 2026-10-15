/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.HypergraphLike.Removal
public import HypergraphRemovalLemma.Mathlib.Combinatorics.SimpleGraph.HypergraphLike
public import Mathlib.Combinatorics.SimpleGraph.Copy

import HypergraphRemovalLemma.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# The graph removal lemma

Let `H` be a graph on a finite type `W`. This file derives the removal lemma for copies of `H` in
simple graphs from the removal lemma for hypergraph-like structures.

## Main statements

* `SimpleGraph.copy_removal`: every graph `G` on a finite type `V` with at most
  `|V| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` labelled copies of `H` has a subgraph `G'`
  without copies of `H` that misses at most `ε |V| ^ 2` edges of `G`.
* `SimpleGraph.DeleteFar.le_labelledCopyCount`: every graph `G` from which at least `ε |V| ^ 2`
  edges must be deleted to remove all copies of `H` has at least
  `|V| ^ |W| / ack (2 * |W| + 13) (|W| + ⌈1 / ε⌉₊)` labelled copies of `H`. This generalises
  Mathlib's `SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`.
-/

public section

open Function HypergraphLike

namespace SimpleGraph

universe u v

variable {W : Type u} {V : Type v} {H : SimpleGraph W} {G : SimpleGraph V} {φ : W → V}

/-- A homomorphism of hypergraph-like structures between simple graphs is a map that preserves
adjacency. -/
lemma isHom_iff : IsHom H G φ ↔ ∀ ⦃a b⦄, H.Adj a b → G.Adj (φ a) (φ b) := by
  constructor
  · rintro ⟨-, h⟩ a b hab
    obtain ⟨e', he', h'⟩ := h s(a, b) hab
    rw [incVerts_eq he', incVerts_mk hab, Set.image_pair, ← Sym2.coe_mk] at h'
    exact G.mem_edgeSet.mp (SetLike.coe_injective h' ▸ he')
  · intro h
    refine ⟨fun _ ↦ Set.mem_univ _, ?_⟩
    intro e he
    induction e with | h a b
    refine ⟨s(φ a, φ b), h he, ?_⟩
    rw [incVerts_mk (h he), incVerts_mk he, Set.image_pair]

/-- The labelled copies of `H` in `G` are the injective homomorphisms. -/
lemma labelledCopyCount_eq_ncard [Fintype W] [Fintype V] :
    G.labelledCopyCount H = {φ : W → V | IsHom H G φ ∧ Injective φ}.ncard := by
  rw [labelledCopyCount, Fintype.card_eq_nat_card,
    ← Set.ncard_range_of_injective (DFunLike.coe_injective (F := Copy H G))]
  congr 1
  ext φ
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨isHom_iff.mpr fun _ _ h ↦ f.toHom.map_adj h, f.injective⟩
  · rintro ⟨hφ, hinj⟩
    exact ⟨⟨⟨φ, fun h ↦ isHom_iff.mp hφ h⟩, hinj⟩, rfl⟩

/-- The edges of `G` whose vertex set lies in `D`. -/
private def edgesOf (G : SimpleGraph V) (D : Set (Set V)) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ (e : Set V) ∈ D}

private lemma ncard_edgesOf_le [Finite V] (D : Set (Set V)) : (edgesOf G D).ncard ≤ D.ncard :=
  Set.ncard_le_ncard_of_injOn _ (fun _ ↦ And.right) SetLike.coe_injective.injOn

private lemma free_deleteEdges_edgesOf {D : Set (Set V)}
    (hD : ∀ φ, IsHom H G φ → Injective φ → ∃ e ∈ E(H), φ '' incVerts H e ∈ D) :
    H.Free (G.deleteEdges (edgesOf G D)) := by
  rintro ⟨f⟩
  obtain ⟨e, he, heD⟩ := hD f
    (isHom_iff.mpr fun _ _ h ↦ deleteEdges_le _ (f.toHom.map_adj h)) f.injective
  induction e with | h a b
  rw [incVerts_mk he, Set.image_pair, ← Sym2.coe_mk] at heD
  obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp (f.toHom.map_adj he)
  exact hnot ⟨hadj, heD⟩

/-- Every graph `G` with at most `|V| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` labelled copies
of `H` has a set of at most `ε |V| ^ 2` edges whose deletion removes all copies of `H`. -/
lemma exists_subset_edgeSet_free_deleteEdges (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε)
    {V : Type v} [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V)
    (hcount : G.labelledCopyCount H ≤ (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ s ⊆ G.edgeSet, s.ncard ≤ ε * Fintype.card V ^ 2 ∧ H.Free (G.deleteEdges s) := by
  rw [labelledCopyCount_eq_ncard, ← ncard_hypergraphLike_verts G] at hcount
  obtain ⟨D, -, hDcard, hD⟩ := HypergraphLike.copy_removal W hε H G 2 Set.finite_univ
    (fun _ he ↦ (ncard_incVerts he).le) hcount
  rw [ncard_hypergraphLike_verts] at hDcard
  exact ⟨edgesOf G D, fun _ ↦ And.left, (Nat.cast_le.mpr (ncard_edgesOf_le D)).trans hDcard,
    free_deleteEdges_edgesOf hD⟩

/-- **The graph removal lemma.** Every graph `G` on a finite type `V` with at most
`|V| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` labelled copies of `H` has a subgraph `G'`
without copies of `H` that misses at most `ε |V| ^ 2` edges of `G`. -/
theorem copy_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) {V : Type v} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V)
    (hcount : G.labelledCopyCount H ≤ (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' ≤ G, (G.edgeSet \ G'.edgeSet).ncard ≤ ε * Fintype.card V ^ 2 ∧ H.Free G' := by
  obtain ⟨s, hs, hscard, hfree⟩ := exists_subset_edgeSet_free_deleteEdges W hε H G hcount
  refine ⟨G.deleteEdges s, deleteEdges_le s, ?_, hfree⟩
  rwa [edgeSet_deleteEdges, Set.sdiff_sdiff_cancel_left hs]

private lemma zero_pow_div_le_labelledCopyCount [Fintype W] [Fintype V] {a : ℝ} (ha : 1 ≤ a) :
    0 ^ Fintype.card W / a ≤ G.labelledCopyCount H := by
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW | hW
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
    simpa [hW] using inv_le_one_of_one_le₀ ha
  · simp [hW.ne']

/-- **The graph removal lemma.** Every graph `G` on a finite type `V` from which at least
`ε |V| ^ 2` edges must be deleted to remove all copies of `H` has at least
`|V| ^ |W| / ack (2 * |W| + 13) (|W| + ⌈1 / ε⌉₊)` labelled copies of `H`. -/
theorem DeleteFar.le_labelledCopyCount (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε)
    {V : Type v} [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V) [Fintype G.edgeSet]
    (hfar : G.DeleteFar H.Free (ε * Fintype.card V ^ 2)) :
    (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 13) (Fintype.card W + ⌈1 / ε⌉₊) ≤ G.labelledCopyCount H := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · rw [hV, Nat.cast_zero]
    exact zero_pow_div_le_labelledCopyCount (by exact_mod_cast ack_pos _ _)
  · by_contra! hlt
    obtain ⟨s, hs, hscard, hfree⟩ := exists_subset_edgeSet_free_deleteEdges W (half_pos hε) H G
      (hlt.le.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (ack_pos _ _))
        (by exact_mod_cast HypergraphRemovalLemma.ack_ceil_div_two_le hε (by grind))))
    classical
    have hle := hfar (s := s.toFinset) (by simpa using hs) (by simpa using hfree)
    rw [← Set.ncard_eq_toFinset_card'] at hle
    linarith [mul_pos hε (pow_pos (Nat.cast_pos (α := ℝ).mpr hV) 2)]

end SimpleGraph
