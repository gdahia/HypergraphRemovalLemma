# The hypergraph removal lemma

Lean 4 proof of the hypergraph removal lemma of Terence Tao,
[*A variant of the hypergraph removal lemma*](https://doi.org/10.1016/j.jcta.2005.11.006),
J. Combin. Theory Ser. A 113 (2006), 1257–1280
([arXiv:math/0503572](https://arxiv.org/abs/math/0503572)), with bounds given by the Ackermann
function, and of its consequences: the removal lemmas for hypergraphs and for graphs, Szemerédi's
theorem and the multidimensional Szemerédi theorem of Furstenberg and Katznelson.

## Results

A set of maps $J \to V$ depends only on $e \subseteq J$ if membership in it is determined by the
restriction of the map to $e$. The bounds are stated with Mathlib's Ackermann function `ack`. For
$\varepsilon > 0$ and a finite type with $n$ elements, let
$A_L = \operatorname{ack}(2n + L, n + \lceil 1/\varepsilon \rceil)$.

**Theorem 1.13**
(`HypergraphRemovalLemma.exists_subset_dependsOn_ncard_sdiff_le_forall_exists_notMem_of_ncard_le`).
Let $J$ be a finite type with $n$ elements, $V$ a finite type and $\varepsilon > 0$. Let $H$ be a
family of subsets of $J$ and, for $e \in H$, let $E_e$ be a set of maps $J \to V$ that depends only
on $e$. If at most $\left\lvert V\right\rvert^n / A_{10}$ maps lie in $E_e$ for every $e \in H$,
then there are $E'\_e \subseteq E_e$, depending only on $e$ and with
$\left\lvert E_e \setminus E'\_e\right\rvert \le \varepsilon \left\lvert V\right\rvert^n$, such that
no map lies in $E'\_e$ for every $e \in H$.

The following results are not stated in the paper.

**The hypergraph removal lemma**
(`Hypergraph.exists_edgeSet_subset_ncard_sdiff_le_forall_injective_exists_image_notMem_of_ncard_le`).
Let $W$ be a finite type with $n$ elements and $\varepsilon > 0$. Let $F$ be a hypergraph on $W$
whose edges have at most $k$ vertices, and $G$ a hypergraph with finitely many vertices. If there
are at most $\left\lvert V(G)\right\rvert^n / A_{12}$ injective maps from $W$ to the vertices of $G$
that send the edges of $F$ onto edges of $G$, then there is a hypergraph $G'$ on the vertices of $G$
with $E(G') \subseteq E(G)$ and
$\left\lvert E(G) \setminus E(G')\right\rvert \le \varepsilon \left\lvert V(G)\right\rvert^k$ into
which there is no such map.

**The graph removal lemma**
(`SimpleGraph.exists_le_ncard_edgeSet_sdiff_le_free_of_labelledCopyCount_le`). Let $W$ be a finite
type with $n$ elements and $\varepsilon > 0$. Every graph $G$ on a finite type $V$ with at most
$\left\lvert V\right\rvert^n / A_{12}$ labelled copies of a graph $H$ on $W$ has a subgraph $G'$
without copies of $H$ with
$\left\lvert E(G) \setminus E(G')\right\rvert \le \varepsilon \left\lvert V\right\rvert^2$.

**Szemerédi's theorem in finite abelian groups**
(`HypergraphRemovalLemma.exists_ne_zero_forall_add_nsmul_mem_of_ack_le_card`). Let
$k \in \mathbb{N}$ and $\delta > 0$. If
$\left\lvert G\right\rvert \ge \operatorname{ack}(2k + 15, k + 2 + \lceil 1/\delta \rceil)$, every
subset of $G$ with at least $\delta \left\lvert G\right\rvert$ elements contains
$a, a + d, \dots, a + (k - 1) d$ for some $d \ne 0$.

**Szemerédi's theorem** (`HypergraphRemovalLemma.exists_ne_zero_forall_add_mul_mem_of_ack_le`).
Let $k \in \mathbb{N}$ and $\delta > 0$. For
$n \ge \operatorname{ack}(4k + 19, k + \lceil 1/\delta \rceil)$, every subset of
$\lbrace 0, \dots, n - 1 \rbrace$ with at least $\delta n$ elements contains
$a, a + d, \dots, a + (k - 1) d$ for some $d \ne 0$.

**The multidimensional Szemerédi theorem in finite abelian groups**
(`HypergraphRemovalLemma.exists_ne_zero_forall_add_smul_mem_of_ack_le_card`). Let $\kappa$ be a
finite type with $r$ elements, $S$ a finite set of points of $\mathbb{Z}^\kappa$ and $\delta > 0$.
If
$\left\lvert G\right\rvert \ge \operatorname{ack}(2(r + \left\lvert S\right\rvert) + 13, r + \left\lvert S\right\rvert + 1 + \lceil 1/\delta \rceil)$,
every set of at least $\delta \left\lvert G\right\rvert^r$ points of $G^\kappa$ contains the points
$a + d s$ for $s \in S$, for some $d \ne 0$.

**The multidimensional Szemerédi theorem**
(`HypergraphRemovalLemma.exists_pos_forall_add_smul_mem_of_ack_le`). Let $\kappa$ be a finite type
with $r$ elements, $S$ a finite set of points of $\mathbb{N}^\kappa$ with coordinates at most $m$,
and $\delta > 0$. For
$n \ge \operatorname{ack}(2r + 4\left\lvert S\right\rvert + 16, r + \left\lvert S\right\rvert + m + \lceil 1/\delta \rceil)$,
every set of at least $\delta n^r$ points of $\lbrace 0, \dots, n - 1 \rbrace^\kappa$ contains the
points $a + d s$ for $s \in S$, for some $d > 0$.

[HypergraphRemovalLemmaPalomar/Challenge.lean](HypergraphRemovalLemmaPalomar/Challenge.lean)
contains these seven statements in terms of Mathlib, under the same names with a prime and with
`sorry` placeholders, and
[HypergraphRemovalLemmaPalomar/Solution.lean](HypergraphRemovalLemmaPalomar/Solution.lean) proves
each of them by the library theorem. The library and the solution contain no `sorry`, and the
theorems depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Statement |
| --- | --- |
| `HypergraphRemovalLemma.exists_isRegularAt` | Lemma 2.9, the regularity lemma, with the explicit bound `regularityBound` for the size of the families |
| `HypergraphRemovalLemma.abs_expect_ind_copies_sub_prod_le` | Lemma 4.3, the counting lemma |
| `HypergraphRemovalLemma.Parameters.familyBound_le_ack` | The families of the regular system in the removal lemma have size at most $\operatorname{ack}(2n + 9, n + \lceil 1/\varepsilon \rceil)$ |
| `HypergraphRemovalLemma.exists_subset_ncard_le_forall_exists_image_mem_of_ncard_le` | The removal lemma for maps $x : W \to V$ with $x(s) \in \mathcal{G}$ for every $s \in \mathcal{F}$, for families of sets $\mathcal{F}$ and $\mathcal{G}$, with the bound $A_{11}$ |
| `HypergraphLike.exists_subset_ncard_le_forall_isHom_exists_image_mem_of_ncard_le`, `HypergraphLike.exists_subset_ncard_le_forall_isHom_injective_exists_image_mem_of_ncard_le` | The removal lemma for homomorphisms and for injective homomorphisms between hypergraph-like structures, with the bounds $A_{11}$ and $A_{12}$ |
| `Hypergraph.exists_edgeSet_subset_ncard_sdiff_le_forall_exists_image_notMem_of_ncard_le` | The hypergraph removal lemma for homomorphisms, with the bound $A_{11}$ |
| `SimpleGraph.DeleteFar.le_labelledCopyCount` | A graph from which at least $\varepsilon \left\lvert V\right\rvert^2$ edges must be deleted to remove all copies of $H$ has at least $\left\lvert V\right\rvert^{n} / A_{13}$ labelled copies of $H$ |
| `HypergraphRemovalLemma.exists_ne_zero_mem_forall_add_single_mem_of_ack_le_card` | The corners theorem in several dimensions: if $\left\lvert G\right\rvert \ge \operatorname{ack}(2r + 13, r + 1 + \lceil 1/\delta \rceil)$, every set of at least $\delta \left\lvert G\right\rvert^r$ points of $G^\kappa$ contains $x$ and $x + d e_i$ for all $i \in \kappa$, for some $d \ne 0$ |

The removal lemmas for hypergraphs and for graphs are instances of one statement about the class
`HypergraphLike` of Mathlib pull request
[#40204](https://github.com/leanprover-community/mathlib4/pull/40204), which is not merged. The
files under `HypergraphRemovalLemma/Mathlib/` contain the class and its instances for
`SimpleGraph` and `Hypergraph`.

## Files

| Files in `HypergraphRemovalLemma/` | Contents |
| --- | --- |
| `Average.lean` | Averages over $K \to V$ and changes of variables |
| `CondExp.lean` | Atoms, conditional expectation and energy of a finite family of sets |
| `Discrepancy.lean` | Systems of families, discrepancy and the energy increment, Lemma 2.4 |
| `Regularity.lean` | Lemma 2.9, the regularity lemma, with an explicit bound |
| `Bundle.lean` | Bundles, their copies and the doubled bundle |
| `Counting.lean` | Lemma 4.3, the counting lemma |
| `Good.lean` | Bad points, their density, and the regular family of a point that is bad nowhere |
| `Parameters.lean` | The parameters of the partite removal lemma |
| `Ackermann.lean` | Numbers below a bounded number of applications of `ack` |
| `Bounds.lean` | The bounds of the regularity lemma and of the removal lemmas by the Ackermann function |
| `Partite.lean` | Theorem 1.13, the partite removal lemma |
| `MapCount.lean` | Counting maps $W \to V$ with a restriction in a given set, and maps that are not injective |
| `SetFamily.lean` | The removal lemma for families of sets |
| `HypergraphLike/Removal.lean` | Homomorphisms and the removal lemma for hypergraph-like structures |
| `Hypergraph.lean`, `SimpleGraph.lean` | The removal lemmas for `Hypergraph` and `SimpleGraph` |
| `Mathlib/Combinatorics/HypergraphLike/Basic.lean` | The class `HypergraphLike` |
| `Mathlib/Combinatorics/SimpleGraph/HypergraphLike.lean`, `Mathlib/Combinatorics/Hypergraph/HypergraphLike.lean` | The instances of `HypergraphLike` for `SimpleGraph` and `Hypergraph` |
| `Corners.lean` | The corners theorem in several dimensions, in finite abelian groups |
| `Szemeredi.lean` | Szemerédi's theorem and the multidimensional Szemerédi theorem in finite abelian groups |
| `SzemerediNat.lean` | Szemerédi's theorem and the multidimensional Szemerédi theorem in $\mathbb{N}$ |

| Files in `HypergraphRemovalLemmaPalomar/` | Contents |
| --- | --- |
| `Challenge.lean` | The seven statements, with `sorry` |
| `Solution.lean` | The proofs of the statements of `Challenge.lean` |

[formalization.yaml](formalization.yaml) records the differences from the paper, the scope, and
the use of AI coding agents.

## Verification

`HypergraphRemovalLemmaPalomar/Challenge.lean` imports Mathlib modules only and states the seven
theorems above with `sorry`. A copy of a hypergraph is written out as an injective map of the
vertices that sends edges onto edges, and the copies of a graph are counted by
`SimpleGraph.labelledCopyCount`. `HypergraphRemovalLemmaPalomar/Solution.lean` imports the
library and proves the same declarations.

`comparator.json` names the modules `HypergraphRemovalLemmaPalomar.Challenge` and
`HypergraphRemovalLemmaPalomar.Solution` and the seven theorems, and permits only the axioms
`propext`, `Quot.sound` and `Classical.choice`. A comparator checks that each declaration in the
solution has the same statement as in the challenge and that its proof uses no other axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`HypergraphRemovalLemmaPalomar/Challenge.lean` are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
