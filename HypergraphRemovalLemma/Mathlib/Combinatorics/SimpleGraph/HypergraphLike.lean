/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon, Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Mathlib.Combinatorics.HypergraphLike.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

/-!
# Simple graphs as hypergraph-like structures

This file shows that `SimpleGraph V` is `HypergraphLike`. The edges are the elements of
`G.edgeSet` and the incidences are the pairs `(u, v)` of adjacent vertices: the incidence `(u, v)`
belongs to the edge `s(u, v)` and is attached to `u`.

The instance is adapted from `Mathlib/Combinatorics/SimpleGraph/GraphLike.lean` of the draft
Mathlib pull request [#42162](https://github.com/leanprover-community/mathlib4/pull/42162) by
Jun Kwon, at commit `a0614c6902e2729b8f6ef7c6ff4d47868efd440b`, to the class `HypergraphLike` of
pull request [#40204](https://github.com/leanprover-community/mathlib4/pull/40204). The lemmas on
`incVerts` are new.

## Main statements

* `SimpleGraph.incVerts_eq`: the vertices incident to an edge `e` of `G` are the elements of `e`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V} {e : Sym2 V}

instance : HypergraphLike V (V × V) (Sym2 V) (SimpleGraph V) where
  verts _ := Set.univ
  edges G := G.edgeSet
  incs G := {i | G.Adj i.1 i.2}
  edgeMap' _ i := ⟨s(i.1.1, i.1.2), i.2⟩
  attach' _ i := ⟨i.1.1, Set.mem_univ _⟩
  IsSource G i := G.Adj i.1 i.2
  IsTarget G i := G.Adj i.1 i.2
  mem_incs_iff _ _ := or_self_iff.symm

@[simp]
lemma hypergraphLike_verts (G : SimpleGraph V) : HypergraphLike.verts G = Set.univ := rfl

@[simp]
lemma hypergraphLike_edges (G : SimpleGraph V) : HypergraphLike.edges G = G.edgeSet := rfl

@[simp]
lemma hypergraphLike_incs (G : SimpleGraph V) :
    HypergraphLike.incs G = {i : V × V | G.Adj i.1 i.2} := rfl

lemma mem_incVerts_iff_exists_adj :
    v ∈ HypergraphLike.incVerts G e ↔ ∃ w, G.Adj v w ∧ s(v, w) = e := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, rfl, rfl⟩
    exact ⟨b, hab, rfl⟩
  · rintro ⟨w, hvw, rfl⟩
    exact ⟨⟨(v, w), hvw⟩, rfl, rfl⟩

lemma mem_incVerts : v ∈ HypergraphLike.incVerts G e ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  rw [mem_incVerts_iff_exists_adj]
  constructor
  · rintro ⟨w, hvw, rfl⟩
    exact ⟨hvw, Sym2.mem_mk_left v w⟩
  · rintro ⟨he, hv⟩
    exact ⟨Sym2.Mem.other hv, by rwa [← mem_edgeSet, Sym2.other_spec hv], Sym2.other_spec hv⟩

/-- The vertices incident to an edge `e` of `G` are the elements of `e`. -/
lemma incVerts_eq (he : e ∈ G.edgeSet) : HypergraphLike.incVerts G e = (e : Set V) := by
  ext v
  simp [mem_incVerts, he]

lemma incVerts_mk (h : G.Adj u v) : HypergraphLike.incVerts G s(u, v) = {u, v} := by
  rw [incVerts_eq h, Sym2.coe_mk]

/-- Every edge of a simple graph has two incident vertices. -/
lemma ncard_incVerts (he : e ∈ G.edgeSet) : (HypergraphLike.incVerts G e).ncard = 2 := by
  induction e with | h u v
  rw [incVerts_mk he, Set.ncard_pair (G.ne_of_adj he)]

lemma ncard_hypergraphLike_verts [Fintype V] (G : SimpleGraph V) :
    (HypergraphLike.verts G).ncard = Fintype.card V := by
  rw [hypergraphLike_verts, Set.ncard_univ, Nat.card_eq_fintype_card]

end SimpleGraph
