/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.CondExp

/-!
# Hypergraph bundles

Let `A e` be a set of maps `J → V` for every `e ⊆ J`. A *bundle* over a family `H` of subsets of
`J` is a family `G` of subsets of a finite type `K`, closed under taking subsets, with a map
`π : K → J` that is injective on every `g ∈ G` and sends it to a member of `H`. A map `v : K → V`
is a *copy* if, for every `g ∈ G`, its restriction to `g` is the restriction of a member of
`A (g.image π)`, read through `π`. The counting lemma estimates the number of copies.

The proof of the counting lemma applies the Cauchy–Schwarz inequality, which doubles the bundle.
For `g₀ ∈ G` of largest size, the doubled bundle lives on `K ⊕ K`: its edges are the proper
subsets of `g₀` and two copies of every smaller edge not contained in `g₀`, glued along `g₀`.

## Main definitions

* `edgeSet A π g`: the maps `K → V` that agree on `g` with a member of `A (g.image π)`.
* `copies A π G`: the maps `K → V` in `edgeSet A π g` for every `g ∈ G`.
* `IsBundle H π G`: `G` with `π` is a bundle over `H`.
* `twin g₀`: the map `K → K ⊕ K` that is `Sum.inl` on `g₀` and `Sum.inr` outside it.
* `offFaces g₀ G`: the edges of `G` smaller than `g₀` and not contained in `g₀`.
* `double g₀ G`: the doubled bundle.
-/

@[expose] public section

open Finset

namespace HypergraphRemovalLemma

variable {J V K K' : Type*} [DecidableEq J] [DecidableEq K] {H : Finset (Finset J)}
  {π : K → J} {G G₁ G₂ : Finset (Finset K)} {g g₀ s : Finset K}

/-! ### Copies -/

section Copies

variable [Fintype V] [DecidableEq V] [Fintype K] [Fintype K'] [DecidableEq K']
  {A : Finset J → Finset (J → V)} {v : K → V}

/-- The maps `K → V` that agree on `g` with a member of `A (g.image π)`, read through `π`. -/
def edgeSet (A : Finset J → Finset (J → V)) (π : K → J) (g : Finset K) : Finset (K → V) :=
  {v | ∃ x ∈ A (g.image π), ∀ k ∈ g, x (π k) = v k}

@[simp]
lemma mem_edgeSet : v ∈ edgeSet A π g ↔ ∃ x ∈ A (g.image π), ∀ k ∈ g, x (π k) = v k := by
  simp [edgeSet]

lemma mem_edgeSet_congr {v' : K → V} (h : ∀ k ∈ g, v k = v' k) :
    v ∈ edgeSet A π g ↔ v' ∈ edgeSet A π g := by
  simp only [mem_edgeSet]
  grind

/-- If `A (g.image π)` depends only on `g.image π`, a map that is `x ∘ π` on `g` lies in the edge
set of `g` exactly when `x ∈ A (g.image π)`. -/
lemma piecewise_comp_mem_edgeSet (hg : g ⊆ s) (hA : DependsOn (· ∈ A (g.image π)) (g.image π))
    (x : J → V) (w : K → V) : s.piecewise (x ∘ π) w ∈ edgeSet A π g ↔ x ∈ A (g.image π) := by
  rw [mem_edgeSet]
  constructor
  · rintro ⟨y, hy, h⟩
    refine (hA (x := y) (y := x) ?_).mp hy
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_coe.mp hj)
    simpa [hg hk] using h k hk
  · intro hx
    exact ⟨x, hx, fun k hk ↦ by simp [hg hk]⟩

lemma mem_edgeSet_image {ι : K → K'} {π' : K' → J} (hπ : π' ∘ ι = π) (g : Finset K)
    (v' : K' → V) : v' ∈ edgeSet A π' (g.image ι) ↔ v' ∘ ι ∈ edgeSet A π g := by
  subst hπ
  simp [image_image]

/-- The copies of the bundle: the maps `K → V` that lie in the edge set of every `g ∈ G`. -/
def copies (A : Finset J → Finset (J → V)) (π : K → J) (G : Finset (Finset K)) :
    Finset (K → V) :=
  {v | ∀ g ∈ G, v ∈ edgeSet A π g}

@[simp]
lemma mem_copies : v ∈ copies A π G ↔ ∀ g ∈ G, v ∈ edgeSet A π g := by simp [copies]

lemma copies_anti (A : Finset J → Finset (J → V)) (π : K → J) (h : G₁ ⊆ G₂) :
    copies A π G₂ ⊆ copies A π G₁ := by
  intro v
  simp only [mem_copies]
  grind

lemma mem_copies_union :
    v ∈ copies A π (G₁ ∪ G₂) ↔ v ∈ copies A π G₁ ∧ v ∈ copies A π G₂ := by
  simp only [mem_copies, mem_union]
  grind

lemma mem_copies_image {ι : K → K'} {π' : K' → J} (hπ : π' ∘ ι = π) (G : Finset (Finset K))
    (v' : K' → V) : v' ∈ copies A π' (G.image (image ι)) ↔ v' ∘ ι ∈ copies A π G := by
  simp [mem_edgeSet_image hπ, -mem_edgeSet]

lemma mem_copies_iff_of_mem (hg : g ∈ G) :
    v ∈ copies A π G ↔ v ∈ edgeSet A π g ∧ v ∈ copies A π (G.erase g) := by
  simp only [mem_copies, mem_erase]
  grind

end Copies

/-! ### Bundles -/

/-- `G` with the map `π` is a bundle over `H`: it is closed under taking subsets, and `π` is
injective on every `g ∈ G` and sends it to a member of `H`. -/
structure IsBundle (H : Finset (Finset J)) (π : K → J) (G : Finset (Finset K)) : Prop where
  subset_mem : ∀ g ∈ G, ∀ f ⊆ g, f ∈ G
  injOn : ∀ g ∈ G, Set.InjOn π g
  image_mem : ∀ g ∈ G, g.image π ∈ H

/-- The edges of `G` smaller than `g₀` and not contained in `g₀`. -/
def offFaces (g₀ : Finset K) (G : Finset (Finset K)) : Finset (Finset K) :=
  {g ∈ G | #g < #g₀ ∧ ¬g ⊆ g₀}

lemma offFaces_subset_erase (g₀ : Finset K) (G : Finset (Finset K)) :
    offFaces g₀ G ⊆ G.erase g₀ := by
  intro g
  simp only [offFaces, mem_filter, mem_erase]
  grind

lemma disjoint_ssubsets_offFaces (g₀ : Finset K) (G : Finset (Finset K)) :
    Disjoint g₀.ssubsets (offFaces g₀ G) := by
  rw [disjoint_left]
  intro g hg
  simp [offFaces, (mem_ssubsets.mp hg).subset]

/-- The proper subsets of the image of `g₀` under a map that is injective on `g₀` are the images
of the proper subsets of `g₀`. -/
lemma ssubsets_image (hπ : Set.InjOn π g₀) :
    (g₀.image π).ssubsets = g₀.ssubsets.image (image π) := by
  ext f
  simp only [mem_ssubsets, mem_image]
  constructor
  · rintro ⟨hf, hf'⟩
    refine ⟨{k ∈ g₀ | π k ∈ f}, ⟨filter_subset _ _, ?_⟩, ?_⟩
    · intro h
      apply hf'
      grind [image_subset_iff]
    · ext j
      simp only [mem_image, mem_filter]
      grind
  · rintro ⟨g, ⟨hg, hg'⟩, rfl⟩
    refine ⟨image_subset_image hg, ?_⟩
    intro h
    apply hg'
    intro k hk
    obtain ⟨k', hk', hkk'⟩ := mem_image.mp (h (mem_image_of_mem π hk))
    exact hπ (hg hk') hk hkk' ▸ hk'

namespace IsBundle

variable (hG : IsBundle H π G)
include hG

omit [DecidableEq K] in
lemma card_image (hg : g ∈ G) : #(g.image π) = #g := card_image_of_injOn (hG.injOn g hg)

lemma ssubsets_subset_erase (hg₀ : g₀ ∈ G) : g₀.ssubsets ⊆ G.erase g₀ := by
  intro g hg
  rw [mem_ssubsets] at hg
  exact mem_erase.mpr ⟨hg.ne, hG.subset_mem g₀ hg₀ g hg.subset⟩

lemma ssubsets_union_offFaces_subset (hg₀ : g₀ ∈ G) : g₀.ssubsets ∪ offFaces g₀ G ⊆ G :=
  union_subset ((hG.ssubsets_subset_erase hg₀).trans (erase_subset _ _)) (filter_subset _ _)

/-- Removing an edge of largest size from a bundle gives a bundle. -/
lemma erase (hmax : ∀ g ∈ G, #g ≤ #g₀) : IsBundle H π (G.erase g₀) where
  subset_mem g hg f hf := by
    obtain ⟨hne, hgG⟩ := mem_erase.mp hg
    refine mem_erase.mpr ⟨?_, hG.subset_mem g hgG f hf⟩
    rintro rfl
    exact hne (eq_of_subset_of_card_le hf (hmax g hgG)).symm
  injOn g hg := hG.injOn g (mem_of_mem_erase hg)
  image_mem g hg := hG.image_mem g (mem_of_mem_erase hg)

/-- The proper subsets of an edge form a bundle. -/
lemma ssubsets (hg₀ : g₀ ∈ G) : IsBundle H π g₀.ssubsets where
  subset_mem _ hg _ hf := mem_ssubsets.mpr (hf.trans_ssubset (mem_ssubsets.mp hg))
  injOn g hg := hG.injOn g (mem_of_mem_erase (hG.ssubsets_subset_erase hg₀ hg))
  image_mem g hg := hG.image_mem g (mem_of_mem_erase (hG.ssubsets_subset_erase hg₀ hg))

/-- The proper subsets of `g₀` and the smaller edges not contained in `g₀` are closed under
taking subsets. -/
lemma subset_mem_ssubsets_union_offFaces (hg : g ∈ g₀.ssubsets ∪ offFaces g₀ G) {f : Finset K}
    (hf : f ⊆ g) : f ∈ g₀.ssubsets ∪ offFaces g₀ G := by
  simp only [mem_union, mem_ssubsets, offFaces, mem_filter] at hg ⊢
  obtain hg | ⟨hg, hlt, -⟩ := hg
  · exact .inl (hf.trans_ssubset hg)
  · by_cases hf₀ : f ⊆ g₀
    · exact .inl ⟨hf₀, fun h ↦ (card_le_card (h.trans hf)).not_gt hlt⟩
    · exact .inr ⟨hG.subset_mem g hg f hf, (card_le_card hf).trans_lt hlt, hf₀⟩

/-- An edge of a bundle is a proper subset of an edge `g₀` of largest size, smaller than `g₀` and
not contained in it, or of the size of `g₀`. -/
lemma prod_eq_prod_ssubsets_mul (hg₀ : g₀ ∈ G) (hmax : ∀ g ∈ G, #g ≤ #g₀) (q : Finset K → ℝ) :
    ∏ g ∈ G, q g =
      (∏ g ∈ g₀.ssubsets, q g) * (∏ g ∈ offFaces g₀ G, q g) * ∏ g ∈ G with #g = #g₀, q g := by
  rw [← prod_union (disjoint_ssubsets_offFaces g₀ G), ← prod_union]
  · congr
    ext g
    simp only [mem_union, mem_ssubsets, offFaces, mem_filter]
    constructor
    · intro hg
      obtain h | h := (hmax g hg).lt_or_eq
      · by_cases h' : g ⊆ g₀
        · exact .inl (.inl ⟨h', fun h'' ↦ (card_le_card h'').not_gt h⟩)
        · exact .inl (.inr ⟨hg, h, h'⟩)
      · exact .inr ⟨hg, h⟩
    · rintro ((hg | ⟨hg, -⟩) | ⟨hg, -⟩)
      · exact hG.subset_mem g₀ hg₀ g hg.subset
      · exact hg
      · exact hg
  · rw [disjoint_left]
    intro g hg hg'
    simp only [mem_union, mem_ssubsets, offFaces, mem_filter] at hg hg'
    grind [card_lt_card]

end IsBundle

/-! ### The doubled bundle -/

/-- The map `K → K ⊕ K` that is `Sum.inl` on `g₀` and `Sum.inr` outside it. -/
def twin (g₀ : Finset K) (k : K) : K ⊕ K := if k ∈ g₀ then Sum.inl k else Sum.inr k

lemma twin_injective (g₀ : Finset K) : Function.Injective (twin g₀) := by
  intro k k'
  grind [twin]

omit [DecidableEq J] in
@[simp]
lemma elim_comp_twin (π : K → J) (g₀ : Finset K) : Sum.elim π π ∘ twin g₀ = π := by
  ext k
  grind [twin]

lemma image_twin_eq_image_inl (h : g ⊆ g₀) : g.image (twin g₀) = g.image Sum.inl :=
  image_congr fun k hk ↦ by simp [twin, h hk]

omit [DecidableEq J] in
lemma elim_piecewise_comp_twin (g₀ : Finset K) (f w w' : K → V) :
    Sum.elim (g₀.piecewise f w) w' ∘ twin g₀ = g₀.piecewise f w' := by
  ext k
  by_cases hk : k ∈ g₀ <;> simp [twin, hk]

/-- The doubled bundle on `K ⊕ K`: the proper subsets of `g₀` and two copies of every smaller edge
not contained in `g₀`, glued along `g₀`. -/
def double (g₀ : Finset K) (G : Finset (Finset K)) : Finset (Finset (K ⊕ K)) :=
  (g₀.ssubsets ∪ offFaces g₀ G).image (image Sum.inl) ∪ (offFaces g₀ G).image (image (twin g₀))

lemma mem_double {g' : Finset (K ⊕ K)} :
    g' ∈ double g₀ G ↔ (∃ g ∈ g₀.ssubsets ∪ offFaces g₀ G, g.image Sum.inl = g') ∨
      ∃ g ∈ offFaces g₀ G, g.image (twin g₀) = g' := by
  simp [double]

lemma card_lt_of_mem_double {g' : Finset (K ⊕ K)} (h : g' ∈ double g₀ G) : #g' < #g₀ := by
  obtain ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ := mem_double.mp h
  · rw [card_image_of_injective _ Sum.inl_injective]
    simp only [mem_union, mem_ssubsets, offFaces, mem_filter] at hg
    grind [card_lt_card]
  · rw [card_image_of_injective _ (twin_injective g₀)]
    obtain ⟨-, hlt, -⟩ := mem_filter.mp hg
    exact hlt

lemma IsBundle.card_double_le (hG : IsBundle H π G) (hg₀ : g₀ ∈ G) :
    #(double g₀ G) ≤ 2 * #G := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_le_card (hG.ssubsets_union_offFaces_subset hg₀)))
    (card_image_le.trans (card_le_card (filter_subset _ _))))

/-- The doubled bundle is a bundle. -/
lemma IsBundle.double (hG : IsBundle H π G) (hg₀ : g₀ ∈ G) :
    IsBundle H (Sum.elim π π) (double g₀ G) where
  subset_mem g' hg' f' hf' := by
    rw [mem_double] at hg' ⊢
    obtain ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ := hg'
    · obtain ⟨f, hf, rfl⟩ := subset_image_iff.mp hf'
      exact .inl ⟨f, hG.subset_mem_ssubsets_union_offFaces hg hf, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := subset_image_iff.mp hf'
      obtain hf₀ | hf₀ := mem_union.mp
        (hG.subset_mem_ssubsets_union_offFaces (mem_union_right _ hg) hf)
      · exact .inl ⟨f, mem_union_left _ hf₀,
          (image_twin_eq_image_inl (mem_ssubsets.mp hf₀).subset).symm⟩
      · exact .inr ⟨f, hf₀, rfl⟩
  injOn g' hg' := by
    obtain ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ := mem_double.mp hg'
    · rw [coe_image]
      apply Set.InjOn.image_of_comp
      rw [Sum.elim_comp_inl]
      exact hG.injOn g (hG.ssubsets_union_offFaces_subset hg₀ hg)
    · rw [coe_image]
      apply Set.InjOn.image_of_comp
      rw [elim_comp_twin]
      exact hG.injOn g (filter_subset _ _ hg)
  image_mem g' hg' := by
    obtain ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ := mem_double.mp hg'
    · rw [image_image, Sum.elim_comp_inl]
      exact hG.image_mem g (hG.ssubsets_union_offFaces_subset hg₀ hg)
    · rw [image_image, elim_comp_twin]
      exact hG.image_mem g (filter_subset _ _ hg)

/-- The product over the doubled bundle. -/
lemma prod_double (π : K → J) (g₀ : Finset K) (G : Finset (Finset K)) (q : Finset J → ℝ) :
    ∏ g' ∈ double g₀ G, q (g'.image (Sum.elim π π)) =
      (∏ g ∈ g₀.ssubsets, q (g.image π)) * (∏ g ∈ offFaces g₀ G, q (g.image π)) ^ 2 := by
  rw [double, prod_union, prod_image (image_injective Sum.inl_injective).injOn,
    prod_image (image_injective (twin_injective g₀)).injOn,
    prod_union (disjoint_ssubsets_offFaces g₀ G), pow_two, mul_assoc]
  · simp [image_image]
  · rw [disjoint_left]
    intro g' hg' hg''
    obtain ⟨g, -, rfl⟩ := mem_image.mp hg'
    obtain ⟨f, hf, hfg⟩ := mem_image.mp hg''
    obtain ⟨-, -, hf₀⟩ := mem_filter.mp hf
    obtain ⟨k, hk, hk₀⟩ := not_subset.mp hf₀
    simpa [twin, hk₀] using (hfg ▸ mem_image_of_mem (twin g₀) hk : twin g₀ k ∈ g.image Sum.inl)

section Copies

variable [Fintype V] [DecidableEq V] [Fintype K] {A : Finset J → Finset (J → V)}

/-- A map is a copy of the doubled bundle if its two halves are copies of the corresponding parts
of the original bundle. -/
lemma ind_copies_double (A : Finset J → Finset (J → V)) (π : K → J) (g₀ : Finset K)
    (G : Finset (Finset K)) (v : K ⊕ K → V) :
    ind (copies A (Sum.elim π π) (double g₀ G)) v =
      ind (copies A π g₀.ssubsets) (v ∘ Sum.inl) * ind (copies A π (offFaces g₀ G)) (v ∘ Sum.inl) *
        ind (copies A π (offFaces g₀ G)) (v ∘ twin g₀) := by
  simp only [ind_apply, double, mem_copies_union, mem_copies_image (Sum.elim_comp_inl π π),
    mem_copies_image (elim_comp_twin π g₀)]
  grind

end Copies

end HypergraphRemovalLemma
