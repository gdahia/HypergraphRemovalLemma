# The hypergraph removal lemma

Lean 4 proof of the hypergraph removal lemma, following Terence Tao,
[*A variant of the hypergraph removal lemma*](https://doi.org/10.1016/j.jcta.2005.11.006),
J. Combin. Theory Ser. A 113 (2006), 1257–1280
([arXiv:math/0503572](https://arxiv.org/abs/math/0503572)).

The removal lemma for arbitrary graphs is a special case. Mathlib has the case of triangles,
`SimpleGraph.triangle_removal`, and the proof here has the same three steps: a regularity lemma, a
counting lemma, and the removal of the irregular and sparse parts.

## Results

A set of maps $J \to V$ depends only on $e \subseteq J$ if membership in it is determined by the
restriction of the map to $e$. Such a set is the set of edges, between the parts indexed by $e$, of
a $J$-partite hypergraph all of whose parts are $V$.

The bounds are stated with Mathlib's Ackermann function `ack`. For $\varepsilon > 0$ and a finite
type $J$ with $n$ elements, let $A_L = \operatorname{ack}(2n + L, n + \lceil 1/\varepsilon \rceil)$.

**The partite hypergraph removal lemma** (`HypergraphRemovalLemma.partite_removal`). Let $J$ be a
finite type with $n$ elements, $V$ a finite type and $\varepsilon > 0$. Let $H$ be a family of
subsets of $J$ and, for $e \in H$, let $E_e$ be a set of maps $J \to V$ that depends only on $e$.
If at most $|V|^n / A_{10}$ maps lie in $E_e$ for every $e \in H$, then there are
$E'_e \subseteq E_e$, depending only on $e$ and with
$|E_e \setminus E'_e| \le \varepsilon |V|^n$, such that no map lies in $E'_e$ for every $e \in H$.

**The hypergraph removal lemma** (`Hypergraph.copy_removal`). Let $W$ be a finite type with $n$
elements and $\varepsilon > 0$. Let $F$ be a hypergraph on $W$ whose edges have at most $k$
vertices, and let $G$ be a hypergraph with finitely many vertices. If there are at most
$|V(G)|^n / A_{12}$ injective maps from $W$ to the vertices of $G$ that send the edges of $F$ onto
edges of $G$, then one can delete at most $\varepsilon |V(G)|^k$ edges of $G$ so that no such map
remains.

**The graph removal lemma** (`SimpleGraph.copy_removal`). Let $W$ be a finite type with $n$
elements and $\varepsilon > 0$. Every graph $G$ on a finite type $V$ with at most $|V|^n / A_{12}$
labelled copies of a graph $H$ on $W$ has a subgraph $G'$ without copies of $H$ that misses at
most $\varepsilon |V|^2$ edges of $G$.

The levels $2n + 10$ and $2n + 12$ are not optimized.

[Solution.lean](Solution.lean) proves the three statements.
[Challenge.lean](Challenge.lean) contains them in terms of Mathlib alone, with `sorry`
placeholders. The library and the solution contain no `sorry`, no option is changed, and the
theorems depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The library has these further statements.

| Declaration | Statement |
| --- | --- |
| `HypergraphRemovalLemma.setFamily_removal` | The removal lemma for homomorphisms between families of sets: maps $x : W \to V$ with $x(s) \in \mathcal{G}$ for every $s \in \mathcal{F}$, with the bound $A_{11}$ |
| `HypergraphLike.hom_removal`, `HypergraphLike.copy_removal` | The removal lemma for homomorphisms and for injective homomorphisms between hypergraph-like structures, with the bounds $A_{11}$ and $A_{12}$ |
| `Hypergraph.hom_removal` | The hypergraph removal lemma for homomorphisms, with the bound $A_{11}$ |
| `SimpleGraph.DeleteFar.le_labelledCopyCount` | A graph from which at least $\varepsilon \lvert V \rvert^2$ edges must be deleted to remove all copies of $H$ has at least $\lvert V \rvert^{n} / A_{13}$ labelled copies of $H$ |
| `HypergraphRemovalLemma.exists_isRegularAt` | The regularity lemma, with the explicit bound `regularityBound` for the size of the families |
| `HypergraphRemovalLemma.Parameters.familyBound_le_ack` | The families of the regular system in the removal lemma have size at most $\operatorname{ack}(2n + 9, n + E)$, where $E = \lceil 1/\varepsilon \rceil$ |
| `HypergraphRemovalLemma.abs_expect_ind_copies_sub_prod_le` | The counting lemma |

`SimpleGraph.DeleteFar.le_labelledCopyCount` generalises Mathlib's
`SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset` from triangles to arbitrary graphs.

## Graphs and hypergraphs

The removal lemma for graphs and the one for hypergraphs are instances of one statement, about
the class `HypergraphLike` of Mathlib pull request
[#40204](https://github.com/leanprover-community/mathlib4/pull/40204) by Jun Kwon, which is not
merged yet. A hypergraph-like structure has vertices, edges and incidences, and every edge $e$ has
a set `incVerts G e` of incident vertices. A homomorphism from $F$ to $G$ is a map of the vertices
that sends `incVerts F e`, for every edge $e$ of $F$, onto `incVerts G e'` for some edge $e'$ of
$G$. `HypergraphLike.copy_removal` gives a set $D$ of at most $\varepsilon |V(G)|^k$ sets of the
form `incVerts G e'` such that every injective homomorphism sends the vertex set of an edge of $F$
onto a member of $D$. It follows from the form for homomorphisms, since at most
$|W|^2 |V(G)|^{|W| - 1}$ maps from $W$ to the vertices of $G$ are not injective. When $G$ has few
vertices, the hypothesis leaves no injective homomorphism.

| Files in `HypergraphRemovalLemma/Mathlib/Combinatorics/` | Origin |
| --- | --- |
| `HypergraphLike/Basic.lean` | Copy of the file of pull request #40204 at commit `721c813`, with one paragraph added to its docstring |
| `SimpleGraph/HypergraphLike.lean`, `Hypergraph/HypergraphLike.lean` | The instances for `SimpleGraph` and `Hypergraph`, adapted from the draft pull request [#42162](https://github.com/leanprover-community/mathlib4/pull/42162) by Jun Kwon at commit `a0614c6` to the class of #40204. The lemmas on `incVerts` are new |

These files are to be deleted when Mathlib has the class and the instances.

## Proof and files

Let $\Omega$ be the set of maps $J \to V$, with the uniform probability measure. A finite family
$\mathcal{S}$ of subsets of $\Omega$ generates an algebra whose atoms are the classes of the
relation "to lie in the same members of $\mathcal{S}$", and `condExp 𝒮 f` is the average of $f$
over the atoms. A system of families assigns to every $f \subseteq J$ a family $\mathcal{B}_f$ of
sets depending only on $f$.

*Regularity.* A set $A$ has small discrepancy at $e$ with respect to $\mathcal{S}$ if
`ind A - condExp 𝒮 (ind A)` does not correlate with intersections of sets $u_k$, $k \in e$, where
$u_k$ depends only on $e \setminus \lbrace k \rbrace$. If the discrepancy with respect to the
families of the faces of $e$ is more than $\delta$, adding the sets $u_k$ to these families
increases the energy, the mean square of the conditional expectation, by $\delta^2$. Two
iterations of this give, for the sets of a given size, a coarse system of bounded size and a finer
one with almost the same energy, with respect to which the discrepancies are as small as a given
function of the size of the coarse system. An induction on the size of $e$, from the largest sets
down, makes the system regular at every $e$.

*Counting.* Fix an atom $A_e$ of $\mathcal{B}_e$ for every $e$. On the maps lying in $A_f$ for all
$f \subsetneq e$, the indicator of $A_e$ is $p_e + b + c$, where $p_e$ is the relative density of
$A_e$, $b$ is the difference of the conditional expectations with respect to the finer and the
coarse system, and $c$ has small discrepancy. The counting lemma states that the proportion of maps
in all the $A_e$ is close to the product of the $p_e$. It is proved for bundles, families of
subsets of another finite type $K$ with a map $K \to J$, by induction on the sizes of the edges:
the term $p_e$ is the induction hypothesis, the term $c$ is bounded by the discrepancy, and the
term $b$ is bounded by the Cauchy–Schwarz inequality, which replaces the bundle by a bundle on
$K \sqcup K$ with smaller edges. Its two copies of $K$ are glued along an edge $g_0$ of largest
size, where the paper uses a quotient of $K \times \lbrace 0, 1 \rbrace$.

*Removal.* A map is bad at $e$ if its atom in $\mathcal{B}_e$ has relative density less than a
threshold or $b$ is large on average around it. The threshold is
$1 / (2^{|J| + 1} 2^m E)$, where $E = \lceil 1/\varepsilon \rceil$ and $m$ is the largest size of
a family $\mathcal{B}_f$ with $|f| = |e|$; the paper uses $1 / \log F(M_j)$. Few maps are bad. The
set $E'_e$ is $E_e$ without the maps that are bad at some $f \subseteq e$. If a map lay in every
$E'_e$, its atoms would satisfy the hypotheses of the counting lemma, and the maps in all these
atoms, which lie in every $E_e$, would be more than the hypothesis allows.

*Bounds.* All the parameters are reciprocals of natural numbers built from $n = |J|$, $E$ and the
size $m$ of the families by sums, products and powers. Such a number is a bounded number of
applications of $\operatorname{ack}(5, \cdot)$ above $\max(n + E, m)$. The regularity lemma is
regular at the sets of size $j$ for $j = n, n - 1, \dots, 0$. Each of these $n + 1$ steps iterates
a function that is a bounded number of applications of the bound of the previous step, a number of
times that is a bounded number of applications of $\operatorname{ack}(5, \cdot)$, and so raises
the level of the Ackermann function by two, starting from level $7$. The families of the regular
system therefore have size at most $\operatorname{ack}(2n + 9, n + E)$, and the density in the
partite removal lemma is more than $1 / \operatorname{ack}(2n + 10, n + E)$. Each derived form
loses one level: replacing $\varepsilon$ by $\varepsilon / 2^n$ in the deduction for set families,
and absorbing the maps that are not injective in the deduction for copies.

| Files in `HypergraphRemovalLemma/` | Contents |
| --- | --- |
| `Average.lean` | Averages over $K \to V$ and changes of variables |
| `CondExp.lean` | Atoms, conditional expectation and energy of a finite family of sets |
| `Discrepancy.lean` | Systems of families, discrepancy and the energy increment |
| `Regularity.lean` | The regularity lemma, with an explicit bound |
| `Bundle.lean` | Bundles, their copies and the doubled bundle |
| `Counting.lean` | The counting lemma |
| `Good.lean` | Bad points, their density, and the regular family of a point that is bad nowhere |
| `Parameters.lean` | The parameters of the partite removal lemma |
| `Ackermann.lean` | Numbers below a bounded number of applications of `ack`, taken from `Ackermann.lean` of [DensityHalesJewett](https://github.com/gdahia/DensityHalesJewett) |
| `Bounds.lean` | The bounds of the regularity lemma and of the removal lemmas by the Ackermann function |
| `Partite.lean` | The partite removal lemma |
| `MapCount.lean` | Counting maps $W \to V$ with a restriction in a given set, and maps that are not injective |
| `SetFamily.lean` | The removal lemma for families of sets |
| `HypergraphLike/Removal.lean` | Homomorphisms and the removal lemma for hypergraph-like structures |
| `Hypergraph.lean`, `SimpleGraph.lean` | The removal lemmas for `Hypergraph` and `SimpleGraph` |

[formalization.yaml](formalization.yaml) records the differences from the paper, the scope, and
the use of AI coding agents.

## Verification

`Challenge.lean` states the three removal lemmas above, with the bounds $A_{10}$, $A_{12}$ and
$A_{12}$, as `HypergraphRemovalLemma.partite_hypergraph_removal`,
`HypergraphRemovalLemma.hypergraph_removal` and `HypergraphRemovalLemma.graph_removal`. It imports
Mathlib alone and leaves the proofs as
`sorry`; a copy of a hypergraph is written out as an injective map of the vertices that sends edges
onto edges. `Solution.lean` proves the same declarations from `partite_removal`,
`Hypergraph.copy_removal` and `SimpleGraph.copy_removal`.

`comparator.json` sets up the comparison of the two modules: it names the three theorems and
permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that
each declaration in `Solution` has the same statement as in `Challenge` and that its proof uses no
other axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`Challenge.lean` are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
