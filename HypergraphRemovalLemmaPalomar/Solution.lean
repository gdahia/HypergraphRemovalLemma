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
public import Mathlib.Data.Nat.Prime.Defs

import HypergraphRemovalLemma.Hypergraph
import HypergraphRemovalLemma.Partite
import HypergraphRemovalLemma.SimpleGraph
import HypergraphRemovalLemma.Szemeredi
import HypergraphRemovalLemma.SzemerediNat

/-!
# The hypergraph removal lemma

The statements of `Challenge.lean`, which are the results of the library with the same names
without the prime.
-/

public section

open Finset Hypergraph

namespace HypergraphRemovalLemma

universe u v

/-- **The partite hypergraph removal lemma.** Let `V` be finite, let `H` be a family of subsets
of `J` and, for `e ∈ H`, let `E e` be a set of maps `J → V` that depends only on `e`. If at most
`|V| ^ |J| / ack (2 * |J| + 10) (|J| + ⌈1 / ε⌉₊)` maps lie in `E e` for every `e ∈ H`, then there
are `E' e ⊆ E e`, depending only on `e` and with `|E e \ E' e| ≤ ε |V| ^ |J|`, such that no map
lies in `E' e` for every `e ∈ H`. -/
theorem partite_hypergraph_removal' {J : Type u} [Fintype J] {ε : ℝ} (hε : 0 < ε) {V : Type v}
    [Fintype V] (H : Finset (Finset J)) (E : Finset J → Set (J → V))
    (hE : ∀ e ∈ H, DependsOn (· ∈ E e) e)
    (hcount : {x | ∀ e ∈ H, x ∈ E e}.ncard ≤ (Fintype.card V : ℝ) ^ Fintype.card J /
      ack (2 * Fintype.card J + 10) (Fintype.card J + ⌈1 / ε⌉₊)) :
    ∃ E' : Finset J → Set (J → V),
      (∀ e ∈ H, E' e ⊆ E e ∧ DependsOn (· ∈ E' e) e ∧
        (E e \ E' e).ncard ≤ ε * Fintype.card V ^ Fintype.card J) ∧
      ∀ x, ∃ e ∈ H, x ∉ E' e :=
  partite_hypergraph_removal hε H E hE hcount

/-- **Szemerédi's theorem** for finite abelian groups. Let `k` be at most the least prime factor
of `|G|`. If `|G| ≥ ack (2 * k + 15) (k + 2 + ⌈1 / δ⌉₊)`, every subset of `G` with at least
`δ |G|` elements contains an arithmetic progression `a, a + d, …, a + (k - 1) d` of `k` distinct
terms with `d ≠ 0`. -/
theorem exists_ne_zero_injective_forall_add_nsmul_mem_of_ack_le_card' {G : Type u}
    [AddCommGroup G] [Fintype G] {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : k ≤ (Fintype.card G).minFac)
    (hG : ack (2 * k + 15) (k + 2 + ⌈1 / δ⌉₊) ≤ Fintype.card G)
    (A : Finset G) (hA : δ * Fintype.card G ≤ #A) :
    ∃ a d : G, d ≠ 0 ∧ Function.Injective (fun i : Fin k ↦ a + (i : ℕ) • d) ∧
      ∀ i : Fin k, a + (i : ℕ) • d ∈ A :=
  exists_ne_zero_injective_forall_add_nsmul_mem_of_ack_le_card hδ hk hG A hA

/-- **Szemerédi's theorem** for `ℕ`. For `n ≥ ack (4 * k + 19) (k + ⌈1 / δ⌉₊)`, every subset of
`range n` with at least `δ n` elements contains an arithmetic progression of length `k`, that is
`k` terms `a, a + d, a + 2 * d, …` with `d ≠ 0`. -/
theorem exists_ne_zero_forall_add_mul_mem_of_ack_le' {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (4 * k + 19) (k + ⌈1 / δ⌉₊) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n)
    (hAδ : δ * n ≤ #A) : ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : Fin k, a + i * d ∈ A :=
  exists_ne_zero_forall_add_mul_mem_of_ack_le hδ hn A hAn hAδ

/-- **The multidimensional Szemerédi theorem** for finite abelian groups. Let `S` be a finite set
of points of `κ → ℤ` whose coordinates differ by less than the least prime factor of `|G|`. If
`|G| ≥ ack (2 * (|κ| + |S|) + 13) (|κ| + |S| + 1 + ⌈1 / δ⌉₊)`, every set `A` of at least
`δ |G| ^ |κ|` points of `κ → G` contains the points `a + d s` for `s ∈ S`, for some `d ≠ 0`, and
these points are distinct. -/
theorem exists_ne_zero_injOn_forall_add_smul_mem_of_ack_le_card' {κ : Type u} {G : Type v}
    [Fintype κ] [AddCommGroup G] [Fintype G] {δ : ℝ} (hδ : 0 < δ) (S : Finset (κ → ℤ))
    (hS : ∀ s ∈ S, ∀ t ∈ S, ∀ j, |s j - t j| < (Fintype.card G).minFac)
    (hG : ack (2 * (Fintype.card κ + #S) + 13) (Fintype.card κ + #S + 1 + ⌈1 / δ⌉₊) ≤
      Fintype.card G)
    (A : Finset (κ → G)) (hA : δ * Fintype.card G ^ Fintype.card κ ≤ #A) :
    ∃ (a : κ → G) (d : G), d ≠ 0 ∧ Set.InjOn (fun s : κ → ℤ ↦ a + fun j ↦ s j • d) S ∧
      ∀ s ∈ S, a + (fun j ↦ s j • d) ∈ A :=
  exists_ne_zero_injOn_forall_add_smul_mem_of_ack_le_card hδ S hS hG A hA

/-- **The multidimensional Szemerédi theorem** for `ℕ`. Let `S` be a finite set of points of
`κ → ℕ` with coordinates at most `m`. For
`n ≥ ack (2 * |κ| + 4 * |S| + 16) (|κ| + |S| + m + ⌈1 / δ⌉₊)`, every set `A` of at least
`δ n ^ |κ|` points of `{0, …, n - 1} ^ κ` contains the points `a + d s` for `s ∈ S`, for some
`d > 0`. -/
theorem exists_pos_forall_add_smul_mem_of_ack_le' {κ : Type u} [Fintype κ] [DecidableEq κ]
    (S : Finset (κ → ℕ)) {m : ℕ} (hm : ∀ s ∈ S, ∀ j, s j ≤ m) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (2 * Fintype.card κ + 4 * #S + 16) (Fintype.card κ + #S + m + ⌈1 / δ⌉₊) ≤ n)
    (A : Finset (κ → ℕ)) (hAn : A ⊆ Fintype.piFinset fun _ ↦ range n)
    (hAδ : δ * n ^ Fintype.card κ ≤ #A) :
    ∃ a d, 0 < d ∧ ∀ s ∈ S, a + d • s ∈ A :=
  exists_pos_forall_add_smul_mem_of_ack_le S hm hδ hn A hAn hAδ

end HypergraphRemovalLemma

namespace Hypergraph

universe u v

/-- **The hypergraph removal lemma.** Let `F` be a hypergraph with finitely many vertices whose
edges have at most `k` vertices, and `G` a hypergraph with finitely many vertices. If there are at
most `|V(G)| ^ |V(F)| / ack (2 * |V(F)| + 12) (|V(F)| + ⌈1 / ε⌉₊)` injective maps from `V(F)` to
`V(G)` that send the edges of `F` onto edges of `G`, then there is a hypergraph `G'` on the
vertices of `G`, with `E(G') ⊆ E(G)` and `|E(G) \ E(G')| ≤ ε |V(G)| ^ k`, into which there is no
such map. -/
theorem hypergraph_removal' {W : Type u} {ε : ℝ} (hε : 0 < ε) {V : Type v} (F : Hypergraph W)
    (G : Hypergraph V) {k : ℕ} (hF : V(F).Finite) (hG : V(G).Finite)
    (hk : ∀ e ∈ E(F), e.ncard ≤ k)
    (hcount : {φ : V(F) → V | ((∀ w, φ w ∈ V(G)) ∧ ∀ e ∈ E(F), φ '' (Subtype.val ⁻¹' e) ∈ E(G)) ∧
      Function.Injective φ}.ncard ≤ (V(G).ncard : ℝ) ^ V(F).ncard /
        ack (2 * V(F).ncard + 12) (V(F).ncard + ⌈1 / ε⌉₊)) :
    ∃ G' : Hypergraph V, V(G') = V(G) ∧ E(G') ⊆ E(G) ∧
      (E(G) \ E(G')).ncard ≤ ε * V(G).ncard ^ k ∧
      ∀ φ : V(F) → V, (∀ w, φ w ∈ V(G')) → Function.Injective φ →
        ∃ e ∈ E(F), φ '' (Subtype.val ⁻¹' e) ∉ E(G') :=
  hypergraph_removal hε F G hF hG hk hcount

end Hypergraph

namespace SimpleGraph

universe u v

/-- **The graph removal lemma.** Every graph `G` on a finite type `V` with at most
`|V| ^ |W| / ack (2 * |W| + 12) (|W| + ⌈1 / ε⌉₊)` labelled copies of a graph `H` on `W` has a
subgraph `G'` without copies of `H` that misses at most `ε |V| ^ 2` edges of `G`. -/
theorem graph_removal' {W : Type u} [Fintype W] {V : Type v} [Fintype V] {ε : ℝ} (hε : 0 < ε)
    (H : SimpleGraph W) (G : SimpleGraph V)
    (hcount : G.labelledCopyCount H ≤ (Fintype.card V : ℝ) ^ Fintype.card W /
      ack (2 * Fintype.card W + 12) (Fintype.card W + ⌈1 / ε⌉₊)) :
    ∃ G' ≤ G, (G.edgeSet \ G'.edgeSet).ncard ≤ ε * Fintype.card V ^ 2 ∧ H.Free G' :=
  graph_removal hε H G hcount

end SimpleGraph
