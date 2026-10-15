/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon, Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Mathlib.Combinatorics.HypergraphLike.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Hypergraphs as hypergraph-like structures

This file shows that `Hypergraph α` is `HypergraphLike`. The incidences are the pairs `(x, e)` of
an edge `e` and a vertex `x ∈ e`: the incidence `(x, e)` belongs to `e` and is attached to `x`.

The instance is adapted from `Mathlib/Combinatorics/Hypergraph/GraphLike.lean` of the draft
Mathlib pull request [#42162](https://github.com/leanprover-community/mathlib4/pull/42162) by
Jun Kwon, at commit `a0614c6902e2729b8f6ef7c6ff4d47868efd440b`, to the class `HypergraphLike` of
pull request [#40204](https://github.com/leanprover-community/mathlib4/pull/40204). The lemmas on
`incVerts` are new.

## Main statements

* `Hypergraph.incVerts_eq`: the vertices incident to an edge `e` of `H` are the elements of `e`.
-/

@[expose] public section

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {x : α} {e : Set α}

instance : HypergraphLike α (α × Set α) (Set α) (Hypergraph α) where
  verts H := V(H)
  edges H := E(H)
  incs H := {i | i.2 ∈ E(H) ∧ i.1 ∈ i.2}
  edgeMap' _ i := ⟨i.1.2, i.2.1⟩
  attach' _ i := ⟨i.1.1, mem_vertexSet_of_mem_edgeSet i.2.1 i.2.2⟩
  IsSource H i := i.2 ∈ E(H) ∧ i.1 ∈ i.2
  IsTarget H i := i.2 ∈ E(H) ∧ i.1 ∈ i.2
  mem_incs_iff _ _ := or_self_iff.symm

@[simp]
lemma hypergraphLike_verts (H : Hypergraph α) : HypergraphLike.verts H = V(H) := rfl

@[simp]
lemma hypergraphLike_edges (H : Hypergraph α) : HypergraphLike.edges H = E(H) := rfl

@[simp]
lemma hypergraphLike_incs (H : Hypergraph α) :
    HypergraphLike.incs H = {i : α × Set α | i.2 ∈ E(H) ∧ i.1 ∈ i.2} := rfl

lemma mem_incVerts : x ∈ HypergraphLike.incVerts H e ↔ e ∈ E(H) ∧ x ∈ e := by
  constructor
  · rintro ⟨⟨⟨a, f⟩, hf, ha⟩, rfl, rfl⟩
    exact ⟨hf, ha⟩
  · rintro ⟨he, hx⟩
    exact ⟨⟨(x, e), he, hx⟩, rfl, rfl⟩

/-- The vertices incident to an edge `e` of `H` are the elements of `e`. -/
lemma incVerts_eq (he : e ∈ E(H)) : HypergraphLike.incVerts H e = e := by
  ext x
  simp [mem_incVerts, he]

end Hypergraph
