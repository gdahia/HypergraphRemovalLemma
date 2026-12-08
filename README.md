# The hypergraph removal lemma

Lean 4 formalization of the hypergraph removal lemma of Terence Tao,
[*A variant of the hypergraph removal lemma*](https://doi.org/10.1016/j.jcta.2005.11.006),
J. Combin. Theory Ser. A 113 (2006), 1257–1280
([arXiv:math/0503572](https://arxiv.org/abs/math/0503572)), with bounds given by Mathlib's
Ackermann function `ack`: the partite removal lemma (Theorem 1), the removal lemmas for
hypergraphs and for graphs (Theorems 2 and 3), Szemerédi's theorem (Theorems 4 and 5), and the
multidimensional Szemerédi theorem of Furstenberg and Katznelson (Theorems 6 and 7).

## Results

**Theorem 1** (`partite_hypergraph_removal`, Theorem 1.13 of the paper). Let $J$ be a finite type
with $n$ elements, $V$ a finite type and $\varepsilon > 0$. Let $H$ be a family of subsets of $J$
and, for $e \in H$, let $E_e$ be a set of maps $J \to V$ that depends only on $e$. If at most

$$\frac{\left\lvert V\right\rvert^n}{\mathrm{ack}(2n + 10, n + \lceil 1/\varepsilon \rceil)}$$

maps lie in $E_e$ for every $e \in H$, then there are $E'\_e \subseteq E_e$, depending only on
$e$, with

$$\left\lvert E_e \setminus E'_e\right\rvert \le \varepsilon \left\lvert V\right\rvert^n$$

such that no map lies in $E'\_e$ for every $e \in H$, where a set of maps $J \to V$ depends only
on $e \subseteq J$ if membership in it is determined by the restriction of the map to $e$.

**Theorem 2** (`Hypergraph.hypergraph_removal`). Let $\varepsilon > 0$, let $F$ be a hypergraph
with $n$ vertices whose edges have at most $k$ vertices, and let $G$ be a hypergraph with finitely
many vertices. If at most

$$\frac{\left\lvert V(G)\right\rvert^n}{\mathrm{ack}(2n + 12, n + \lceil 1/\varepsilon \rceil)}$$

injective maps from $V(F)$ to $V(G)$ send the edges of $F$ onto edges of $G$, then there is a
hypergraph $G'$ on the vertices of $G$ with $E(G') \subseteq E(G)$ and

$$\left\lvert E(G) \setminus E(G')\right\rvert \le \varepsilon \left\lvert V(G)\right\rvert^k$$

into which there is no such map.

**Theorem 3** (`SimpleGraph.graph_removal`). Let $W$ be a finite type with $n$ elements,
$\varepsilon > 0$, $H$ a graph on $W$ and $G$ a graph on a finite type $V$. If $G$ contains at
most

$$\frac{\left\lvert V\right\rvert^n}{\mathrm{ack}(2n + 12, n + \lceil 1/\varepsilon \rceil)}$$

labelled copies of $H$, then $G$ has a subgraph $G'$ without copies of $H$ with

$$\left\lvert E(G) \setminus E(G')\right\rvert \le \varepsilon \left\lvert V\right\rvert^2.$$

**Theorem 4** (`exists_ne_zero_injective_forall_add_nsmul_mem_of_ack_le_card`). Let $G$ be a
finite abelian group, $k \in \mathbb{N}$ at most the least prime factor of
$\left\lvert G\right\rvert$, and $\delta > 0$. If

$$\left\lvert G\right\rvert \ge \mathrm{ack}(2k + 15, k + 2 + \lceil 1/\delta \rceil),$$

then every subset of $G$ with at least $\delta \left\lvert G\right\rvert$ elements contains $k$
distinct elements $a, a + d, \dots, a + (k - 1) d$ for some $a$ and some $d \ne 0$.

**Theorem 5** (`exists_ne_zero_forall_add_mul_mem_of_ack_le`). Let $k \in \mathbb{N}$ and
$\delta > 0$. If

$$n \ge \mathrm{ack}(4k + 19, k + \lceil 1/\delta \rceil),$$

then every subset of $\lbrace 0, \dots, n - 1 \rbrace$ with at least $\delta n$ elements contains
$a, a + d, \dots, a + (k - 1) d$ for some $a$ and some $d \ne 0$.

**Theorem 6** (`exists_ne_zero_injOn_forall_add_smul_mem_of_ack_le_card`). Let $G$ be a finite
abelian group, $\kappa$ a finite type with $r$ elements, $S$ a finite set of points of
$\mathbb{Z}^\kappa$ and $\delta > 0$. Let $p$ be the least prime factor of
$\left\lvert G\right\rvert$ and suppose that
$\left\lvert s_j - t_j\right\rvert < p$ for all $s, t \in S$ and $j \in \kappa$. If

$$\left\lvert G\right\rvert \ge \mathrm{ack}\left(2(r + \left\lvert S\right\rvert) + 13,
r + \left\lvert S\right\rvert + 1 + \lceil 1/\delta \rceil\right),$$

then every set of at least $\delta \left\lvert G\right\rvert^r$ points of $G^\kappa$ contains the
distinct points $a + d s$ for $s \in S$, for some $a \in G^\kappa$ and some $d \ne 0$.

**Theorem 7** (`exists_pos_forall_add_smul_mem_of_ack_le`). Let $\kappa$ be a finite type with $r$
elements, $S$ a finite set of points of $\mathbb{N}^\kappa$ with coordinates at most $m$, and
$\delta > 0$. If

$$n \ge \mathrm{ack}\left(2r + 4\left\lvert S\right\rvert + 16,
r + \left\lvert S\right\rvert + m + \lceil 1/\delta \rceil\right),$$

then every set of at least $\delta n^r$ points of $\lbrace 0, \dots, n - 1 \rbrace^\kappa$ contains
the points $a + d s$ for $s \in S$, for some $a \in \mathbb{N}^\kappa$ and some $d > 0$.

## Files

| File in `HypergraphRemovalLemma/` | Contents |
| --- | --- |
| `Average.lean` | Averages over $K \to V$ and changes of variables |
| `CondExp.lean` | Atoms, conditional expectation and energy of a finite family of sets |
| `Discrepancy.lean` | Systems of families, discrepancy and the energy increment |
| `Regularity.lean` | The regularity lemma, with an explicit bound |
| `Bundle.lean` | Bundles, their copies and the doubled bundle |
| `Counting.lean` | The counting lemma |
| `Good.lean` | Bad points, their density, and the regular family of a point that is bad nowhere |
| `Parameters.lean` | The parameters of the partite removal lemma |
| `Ackermann.lean` | Numbers below a bounded number of applications of `ack` |
| `Bounds.lean` | The bounds of the regularity lemma and of the removal lemmas by `ack` |
| `Partite.lean` | Theorem 1 |
| `MapCount.lean` | Counting maps $W \to V$ with a restriction in a given set, and maps that are not injective |
| `SetFamily.lean` | The removal lemma for families of sets |
| `HypergraphLike/Removal.lean` | Homomorphisms and the removal lemma for hypergraph-like structures |
| `Hypergraph.lean`, `SimpleGraph.lean` | Theorems 2 and 3 |
| `Mathlib/` | The class `HypergraphLike` and its instances for `SimpleGraph` and `Hypergraph` |
| `Corners.lean` | The corners theorem in several dimensions, in finite abelian groups |
| `Szemeredi.lean` | Theorems 4 and 6 |
| `SzemerediNat.lean` | Theorems 5 and 7 |

The class `HypergraphLike` is taken from Mathlib pull request
[#40204](https://github.com/leanprover-community/mathlib4/pull/40204), which is not merged.

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`HypergraphRemovalLemmaPalomar/Challenge.lean` imports only the Mathlib modules
`Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hypergraph.Basic`,
`Mathlib.Combinatorics.SimpleGraph.Copy`, `Mathlib.Computability.Ackermann` and
`Mathlib.Data.Nat.Prime.Defs`. It states Theorems 1 to 7 under the names of the library theorems
with a prime, with `sorry`. A copy of a hypergraph `F` is written out as an injective map from the
vertex set `V(F)` that sends edges onto edges, and the copies of a graph are counted by
`SimpleGraph.labelledCopyCount`.
`HypergraphRemovalLemmaPalomar/Solution.lean` proves each statement by the library theorem.
`comparator.json` names these theorems, `HypergraphRemovalLemmaPalomar.Challenge` and
`HypergraphRemovalLemmaPalomar.Solution` as the modules to compare, no definitions, and `propext`,
`Quot.sound` and `Classical.choice` as the permitted axioms. The two modules sit in
`HypergraphRemovalLemmaPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
