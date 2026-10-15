/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Logic.Function.DependsOn

/-!
# The hypergraph removal lemma: statements

The removal lemma for partite hypergraphs, for Mathlib's hypergraphs and for simple graphs. This
module imports Mathlib alone; the proofs are supplied by the companion `Solution` module.

* `partite_hypergraph_removal`: the partite form. A set of maps `J → V` depends only on `e ⊆ J` if
  membership in it is determined by the restriction of the map to `e`. Such a set is the set of
  edges, between the parts indexed by `e`, of a `J`-partite hypergraph with all parts equal to
  `V`.
* `hypergraph_removal`: the removal lemma for copies of a hypergraph `F` in a hypergraph `G`. A
  copy is an injective map of the vertices that sends edges onto edges.
* `graph_removal`: the removal lemma for copies of a graph `H` in a simple graph `G`.

In each statement `δ` depends only on `ε` and on the type of the vertices of the removed
configuration.
-/

public section

open Hypergraph

namespace HypergraphRemovalLemma

universe u v

/-- **The partite hypergraph removal lemma.** For every `ε > 0` there is `δ > 0` such that the
following holds for every finite `V`. Let `H` be a family of subsets of `J` and, for `e ∈ H`, let
`E e` be a set of maps `J → V` that depends only on `e`. If at most `δ |V| ^ |J|` maps lie in
`E e` for every `e ∈ H`, then there are `E' e ⊆ E e`, depending only on `e` and with
`|E e \ E' e| ≤ ε |V| ^ |J|`, such that no map lies in `E' e` for every `e ∈ H`. -/
theorem partite_hypergraph_removal (J : Type u) [Fintype J] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type v) [Fintype V] (H : Finset (Finset J))
      (E : Finset J → Set (J → V)), (∀ e ∈ H, DependsOn (· ∈ E e) e) →
      {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ δ * Fintype.card V ^ Fintype.card J →
      ∃ E' : Finset J → Set (J → V),
        (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
          (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
        ∀ x, ∃ e ∈ H, x ∉ E' e :=
  sorry

/-- **The hypergraph removal lemma.** For every `ε > 0` there is `δ > 0` such that the following
holds. Let `F` be a hypergraph on `W` whose edges have at most `k` vertices and `G` a hypergraph
with finitely many vertices. If there are at most `δ |V(G)| ^ |W|` injective maps from `W` to the
vertices of `G` that send the edges of `F` onto edges of `G`, then there is a hypergraph `G'` on
the vertices of `G`, with `E(G') ⊆ E(G)` and `|E(G) \ E(G')| ≤ ε |V(G)| ^ k`, into which there is
no such map. -/
theorem hypergraph_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type v} (F : Hypergraph W) (G : Hypergraph V) (k : ℕ), V(G).Finite →
      (∀ e ∈ E(F), e.ncard ≤ k) →
      {φ : W → V | ((∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' e ∈ E(G)) ∧
        Function.Injective φ}.ncard ≤ δ * V(G).ncard ^ Fintype.card W →
      ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
        (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
        ∀ φ : W → V, (∀ w, φ w ∈ V(G')) → Function.Injective φ → ∃ e ∈ E(F), φ '' e ∉ E(G') :=
  sorry

/-- **The graph removal lemma.** For every `ε > 0` there is `δ > 0` such that every graph `G` on
a finite type `V` with at most `δ |V| ^ |W|` labelled copies of a graph `H` on `W` has a subgraph
`G'` without copies of `H` that misses at most `ε |V| ^ 2` edges of `G`. -/
theorem graph_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type v} [Fintype V] (H : SimpleGraph W) (G : SimpleGraph V),
      G.labelledCopyCount H ≤ δ * Fintype.card V ^ Fintype.card W →
      ∃ G' ≤ G, (G.edgeSet \ G'.edgeSet).ncard ≤ ε * Fintype.card V ^ 2 ∧ H.Free G' :=
  sorry

end HypergraphRemovalLemma
