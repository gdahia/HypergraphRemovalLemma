/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Computability.Ackermann
public import Mathlib.Logic.Function.DependsOn

/-!
# The hypergraph removal lemma: statements

The removal lemma for partite hypergraphs, for Mathlib's hypergraphs and for simple graphs, with
the density below which the removal is possible given by Mathlib's Ackermann function `ack`. This
module imports Mathlib alone; the proofs are supplied by the companion `Solution` module.

* `partite_hypergraph_removal`: the partite form. A set of maps `J → V` depends only on `e ⊆ J` if
  membership in it is determined by the restriction of the map to `e`. Such a set is the set of
  edges, between the parts indexed by `e`, of a `J`-partite hypergraph with all parts equal to
  `V`.
* `hypergraph_removal`: the removal lemma for copies of a hypergraph `F` in a hypergraph `G`. A
  copy is an injective map of the vertices that sends edges onto edges.
* `graph_removal`: the removal lemma for copies of a graph `H` in a simple graph `G`.
-/

public section

open Hypergraph

namespace HypergraphRemovalLemma

universe u v

/-- **The partite hypergraph removal lemma.** Let `V` be finite, let `H` be a family of subsets
of `J` and, for `e ∈ H`, let `E e` be a set of maps `J → V` that depends only on `e`. If at most
`|V| ^ |J| / ack (2 * |J| + 10) (|J| + ⌈1 / ε⌉₊)` maps lie in `E e` for every `e ∈ H`, then there
are `E' e ⊆ E e`, depending only on `e` and with `|E e \ E' e| ≤ ε |V| ^ |J|`, such that no map
lies in `E' e` for every `e ∈ H`. -/
theorem partite_hypergraph_removal (J : Type u) [Fintype J] {ε : ℝ} (hε : 0 < ε) (V : Type v)
    [Fintype V] (H : Finset (Finset J)) (E : Finset J → Set (J → V))
    (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (hcount : {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ (Fintype.card V : ℝ) ^ Fintype.card J /
      ack (2 * Fintype.card J + 10) (Fintype.card J + ⌈1 / ε⌉₊)) :
    ∃ E' : Finset J → Set (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
        (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e :=
  sorry

/-- **The hypergraph removal lemma.** Let `F` be a hypergraph on `W` whose edges have at most `k`
vertices and `G` a hypergraph with finitely many vertices. If there are at most
`|V(G)| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` injective maps from `W` to the vertices of
`G` that send the edges of `F` onto edges of `G`, then there is a hypergraph `G'` on the vertices
of `G`, with `E(G') ⊆ E(G)` and `|E(G) \ E(G')| ≤ ε |V(G)| ^ k`, into which there is no such
map. -/
theorem hypergraph_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) {V : Type v}
    (F : Hypergraph W) (G : Hypergraph V) (k : ℕ) (hG : V(G).Finite) (hk : ∀ e ∈ E(F), e.ncard ≤ k)
    (hcount : {φ : W → V | ((∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' e ∈ E(G)) ∧
      Function.Injective φ}.ncard ≤ (V(G).ncard : ℝ) ^ Fintype.card W /
        ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
      (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
      ∀ φ : W → V, (∀ w, φ w ∈ V(G')) → Function.Injective φ → ∃ e ∈ E(F), φ '' e ∉ E(G') :=
  sorry

/-- **The graph removal lemma.** Every graph `G` on a finite type `V` with at most
`|V| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` labelled copies of a graph `H` on `W` has a
subgraph `G'` without copies of `H` that misses at most `ε |V| ^ 2` edges of `G`. -/
theorem graph_removal (W : Type u) [Fintype W] {ε : ℝ} (hε : 0 < ε) {V : Type v} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V)
    (hcount : G.labelledCopyCount H ≤ (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' ≤ G, (G.edgeSet \ G'.edgeSet).ncard ≤ ε * Fintype.card V ^ 2 ∧ H.Free G' :=
  sorry

end HypergraphRemovalLemma
