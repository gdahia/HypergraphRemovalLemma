/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Fintype.Pi

import HypergraphRemovalLemma.Bounds
import HypergraphRemovalLemma.Szemeredi
import Mathlib.Data.ZMod.Basic
import HypergraphRemovalLemma.Ackermann

/-!
# Szemerédi's theorem in `ℕ`

## Main statements

* `exists_pos_forall_add_smul_mem_of_ack_le`: the multidimensional Szemerédi theorem. Let `S` be
  a finite set of points of `κ → ℕ` with coordinates at most `m`. For
  `n ≥ ack (2 * |κ| + 4 * |S| + 16) (|κ| + |S| + m + ⌈1 / δ⌉₊)`, every set of at least
  `δ n ^ |κ|` points of `{0, …, n - 1} ^ κ` contains `a + d s` for all `s ∈ S`, for some `d > 0`.
* `exists_ne_zero_forall_add_mul_mem_of_ack_le`: Szemerédi's theorem. For
  `n ≥ ack (4 * k + 19) (k + ⌈1 / δ⌉₊)`, every subset of `{0, …, n - 1}` with at least `δ n`
  elements contains an arithmetic progression of length `k` with common difference `d ≠ 0`.

## Proof

As in Mathlib's `corners_theorem_nat`, the points are embedded in a finite abelian group, here
`ZMod M` for `M = (m + 1) n`. Let `c` be the point with all coordinates equal to `m`. The theorem
for groups gives `a` and `d ≠ 0` with `a`, `a + d eⱼ` and `a + d t` in the image of `A`, for `t`
in `S`, in `c - S` and equal to `c`. The points `a` and `a + d eⱼ` lift to points of `A` whose
`j`-th coordinates differ by an integer `D` with `|D| < n` and `D = d` in `ZMod M`. The lifts of
the other points differ from the lift of `a` by `D t`, since `M` is larger than the differences.
If `D > 0`, this gives `a + D s` for `s ∈ S`; if `D < 0`, it gives `(a + D c) + (-D) s`.
-/

public section

open Finset

namespace HypergraphRemovalLemma

namespace SzemerediNat

variable {κ : Type*}

/-- The points of `S`, of `c - S` and the point `c`, where `c` has all coordinates equal to
`m`. -/
private def pattern (S : Finset (κ → ℕ)) (m : ℕ) : S ⊕ Option S → κ → ℤ
  | .inl s => fun j ↦ (s : κ → ℕ) j
  | .inr none => fun _ ↦ m
  | .inr (some s) => fun j ↦ m - (s : κ → ℕ) j

private lemma pattern_nonneg {S : Finset (κ → ℕ)} {m : ℕ} (hm : ∀ s ∈ S, ∀ j, s j ≤ m)
    (t : S ⊕ Option S) (j : κ) : 0 ≤ pattern S m t j := by
  rcases t with s | _ | ⟨s, hs⟩
  · simp [pattern]
  · simp [pattern]
  · simpa [pattern] using hm s hs j

private lemma pattern_le {S : Finset (κ → ℕ)} {m : ℕ} (hm : ∀ s ∈ S, ∀ j, s j ≤ m)
    (t : S ⊕ Option S) (j : κ) : pattern S m t j ≤ m := by
  rcases t with ⟨s, hs⟩ | _ | s
  · simpa [pattern] using hm s hs j
  · simp [pattern]
  · simp [pattern]

/-- Two integers that are equal modulo `M` and differ by less than `M` are equal. -/
private lemma eq_of_intCast_eq {M : ℕ} {a b : ℤ} (h : (a : ZMod M) = b) (hab : |b - a| < M) :
    a = b := by
  have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub a b M).mp h) hab
  grind

private lemma abs_sub_lt {n m x z : ℕ} {D v : ℤ} (hx : x < n) (hz : z < n) (hD : |D| < n)
    (hv : 0 ≤ v) (hvm : v ≤ m) : |(z : ℤ) - (x + D * v)| < ((m + 1) * n : ℕ) := by
  rw [abs_lt] at hD ⊢
  push_cast
  constructor <;> nlinarith

/-- The image of a point of `κ → ℕ` in `κ → ZMod M`. -/
private def toZMod (M : ℕ) (x : κ → ℕ) : κ → ZMod M := fun j ↦ (x j : ZMod M)

private lemma toZMod_injOn [Fintype κ] [DecidableEq κ] {M n : ℕ} (hn : n ≤ M) :
    Set.InjOn (toZMod (κ := κ) M) (Fintype.piFinset fun _ ↦ range n : Finset (κ → ℕ)) := by
  intro x hx y hy hxy
  funext j
  have hxj := mem_range.mp (Fintype.mem_piFinset.mp hx j)
  have hyj := mem_range.mp (Fintype.mem_piFinset.mp hy j)
  have := congrArg ZMod.val (congr_fun hxy j)
  simp only [toZMod] at this
  rwa [ZMod.val_cast_of_lt (by grind), ZMod.val_cast_of_lt (by grind)] at this

/-- If the image of `y` is the image of `x` plus `d eⱼ`, then `d` is the image of
`y j - x j`. -/
private lemma intCast_sub_eq [DecidableEq κ] {M : ℕ} {x y : κ → ℕ} {j : κ} {d : ZMod M}
    (h : toZMod M y = toZMod M x + Pi.single j d) : ((y j - x j : ℤ) : ZMod M) = d := by
  have := congr_fun h j
  simp only [toZMod, Pi.add_apply, Pi.single_eq_same] at this
  push_cast
  rw [this, add_sub_cancel_left]

/-- A point of `{0, …, n - 1} ^ κ` whose image in `ZMod ((m + 1) n)` is the image of `x` plus
`D t`, with `|D| < n` and `0 ≤ t ≤ m`, is `x + D t`. -/
private lemma intCast_eq_add_mul_of_toZMod_eq {m n : ℕ} {x z : κ → ℕ} {D : ℤ} {t : κ → ℤ}
    (hx : ∀ j, x j < n) (hz : ∀ j, z j < n) (hD : |D| < n) (ht₀ : ∀ j, 0 ≤ t j)
    (ht : ∀ j, t j ≤ m)
    (h : toZMod ((m + 1) * n) z = toZMod ((m + 1) * n) x + fun j ↦ t j • (D : ZMod ((m + 1) * n)))
    (j : κ) : (z j : ℤ) = x j + D * t j := by
  refine (eq_of_intCast_eq ?_ (abs_sub_lt (hx j) (hz j) hD (ht₀ j) (ht j))).symm
  have := congr_fun h j
  simp only [toZMod, Pi.add_apply] at this
  push_cast
  rw [this, zsmul_eq_mul]
  ring

open AckBounded in
/-- The bound of the theorem for groups, for `M = (m + 1) n` and the density `δ / (m + 1) ^ a`,
is below the bound of the theorem for `ℕ`. -/
private lemma ack_le_ack_of_one_le {a s m E : ℕ} (hE : 1 ≤ E) :
    ack (2 * (a + (s + (s + 1))) + 13) (a + (s + (s + 1)) + 1 + (m + 1) ^ a * E) ≤
      ack (2 * a + 4 * s + 16) (a + s + m + E) := by
  have h5 : 5 ≤ 5 := le_rfl
  have ha : AckBounded 5 (a + s + m + E) 0 a := of_le (by grind)
  have hs : AckBounded 5 (a + s + m + E) 0 s := of_le (by grind)
  rw [(by grind : 2 * a + 4 * s + 16 = 2 * (a + (s + (s + 1))) + 13 + 1)]
  exact ((ha.add h5 (hs.add h5 (hs.add h5 (num h5 1)))).add h5 (num h5 1)).add h5
    ((((of_le (by grind)).add h5 (num h5 1)).pow h5 ha).mul h5 (of_le (by grind)))
    |>.ack_le_ack_succ (by grind) (by norm_num) (by grind)

variable [Fintype κ] [DecidableEq κ] {S : Finset (κ → ℕ)} {m n : ℕ} {δ : ℝ} {A : Finset (κ → ℕ)}

omit [DecidableEq κ] in
/-- The bound of the theorem for groups in `ZMod ((m + 1) n)`, with the pattern of `S` and the
density `δ / (m + 1) ^ |κ|`, follows from the bound for `ℕ`. -/
private lemma ack_le_card_zMod (hδ : 0 < δ) [NeZero ((m + 1) * n)]
    (hn : ack (2 * Fintype.card κ + 4 * #S + 16) (Fintype.card κ + #S + m + ⌈1 / δ⌉₊) ≤ n) :
    ack (2 * (Fintype.card κ + Fintype.card (S ⊕ Option S)) + 13)
      (Fintype.card κ + Fintype.card (S ⊕ Option S) + 1 +
        ⌈1 / (δ / ((m + 1) ^ Fintype.card κ : ℕ))⌉₊) ≤ Fintype.card (ZMod ((m + 1) * n)) := by
  rw [ZMod.card, Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
  exact (ack_mono_right _ (Nat.add_le_add_left (ceil_one_div_div_le δ _) _)).trans
    ((ack_le_ack_of_one_le (Nat.ceil_pos.mpr (by positivity))).trans
      (hn.trans (Nat.le_mul_of_pos_left n (by grind))))

/-- The image of `A` in `ZMod ((m + 1) n) ^ κ` has density `δ / (m + 1) ^ |κ|`. -/
private lemma le_card_image_toZMod [NeZero ((m + 1) * n)]
    (hAn : A ⊆ Fintype.piFinset fun _ ↦ range n) (hAδ : δ * n ^ Fintype.card κ ≤ #A) :
    δ / ((m + 1) ^ Fintype.card κ : ℕ) * Fintype.card (ZMod ((m + 1) * n)) ^ Fintype.card κ ≤
      #(A.image (toZMod ((m + 1) * n))) := by
  rw [card_image_of_injOn ((toZMod_injOn (Nat.le_mul_of_pos_left n (by grind))).mono hAn),
    ZMod.card]
  refine le_of_eq_of_le ?_ hAδ
  push_cast
  rw [mul_pow]
  field_simp

/-- The theorem for finite abelian groups, applied in `ZMod ((m + 1) n)`, gives `x ∈ A` and an
integer `D ≠ 0` such that `x + D t` is a point of `A` for every point `t` of the pattern. -/
private lemma exists_mem_exists_ne_zero_forall_exists_mem [Nonempty κ]
    (hm : ∀ s ∈ S, ∀ j, s j ≤ m) (hδ : 0 < δ)
    (hn : ack (2 * Fintype.card κ + 4 * #S + 16) (Fintype.card κ + #S + m + ⌈1 / δ⌉₊) ≤ n)
    (hAn : A ⊆ Fintype.piFinset fun _ ↦ range n) (hAδ : δ * n ^ Fintype.card κ ≤ #A) :
    ∃ x ∈ A, ∃ D : ℤ, D ≠ 0 ∧ ∀ t, ∃ z ∈ A, ∀ j, (z j : ℤ) = x j + D * pattern S m t j := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have : NeZero ((m + 1) * n) := ⟨(Nat.mul_pos (by grind) ((ack_pos _ _).trans_le hn)).ne'⟩
  have hlt {z} (hz : z ∈ A) (j : κ) : z j < n := mem_range.mp (Fintype.mem_piFinset.mp (hAn hz) j)
  obtain ⟨a, d, hd, ha, hstep, hpat⟩ := exists_add_single_mem_and_add_smul_mem
    (by positivity : 0 < δ / ((m + 1) ^ Fintype.card κ : ℕ)) (ack_le_card_zMod hδ hn)
    (pattern S m) (A.image (toZMod _)) (le_card_image_toZMod hAn hAδ)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, hya⟩ := mem_image.mp (hstep j₀)
  refine ⟨x, hx, y j₀ - x j₀, ?_, ?_⟩
  · intro hD
    apply hd
    rw [← intCast_sub_eq hya, hD, Int.cast_zero]
  · intro t
    obtain ⟨z, hz, hza⟩ := mem_image.mp (hpat t)
    refine ⟨z, hz, intCast_eq_add_mul_of_toZMod_eq (hlt hx) (hlt hz) ?_ (pattern_nonneg hm t)
      (pattern_le hm t) ?_⟩
    · rw [abs_lt]
      grind [hlt hx j₀, hlt hy j₀]
    · rw [intCast_sub_eq hya]
      exact hza

omit [Fintype κ] [DecidableEq κ] in
/-- An integer copy `x + D t` of the pattern in `A`, with `D ≠ 0`, gives a copy `a + d s` of `S`
with `d > 0`: for `D > 0` at `a = x`, and for `D < 0` at the point `x + D c`. -/
private lemma exists_pos_forall_add_smul_mem_of_forall_exists_mem {x : κ → ℕ} {D : ℤ}
    (hD : D ≠ 0) (h : ∀ t, ∃ z ∈ A, ∀ j, (z j : ℤ) = x j + D * pattern S m t j) :
    ∃ a d, 0 < d ∧ ∀ s ∈ S, a + d • s ∈ A := by
  choose z hzA hz using h
  rcases hD.lt_or_gt with hneg | hpos
  · refine ⟨z (.inr none), (-D).toNat, by grind, ?_⟩
    intro s hs
    convert hzA (.inr (some ⟨s, hs⟩)) using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    zify
    rw [Int.toNat_of_nonneg (by grind), hz (.inr none) j, hz (.inr (some ⟨s, hs⟩)) j]
    simp only [pattern]
    ring
  · refine ⟨x, D.toNat, by grind, ?_⟩
    intro s hs
    convert hzA (.inl ⟨s, hs⟩) using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    zify
    rw [Int.toNat_of_nonneg hpos.le, hz (.inl ⟨s, hs⟩) j]
    simp [pattern]

omit [DecidableEq κ] in
/-- For `κ` empty, a nonempty `A` contains `a + d s` for every `s` and `d`. -/
private lemma exists_pos_forall_add_smul_mem_of_isEmpty [IsEmpty κ] (hδ : 0 < δ)
    (hAδ : δ * n ^ Fintype.card κ ≤ #A) : ∃ a d, 0 < d ∧ ∀ s ∈ S, a + d • s ∈ A := by
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    simp only [Fintype.card_eq_zero, pow_zero, mul_one] at hAδ
    linarith
  refine ⟨a, 1, one_pos, ?_⟩
  intro s _
  rwa [Subsingleton.elim (a + 1 • s) a]

/-- The progression `0, 1, …, k - 1` as points of `Unit → ℕ`. -/
private def progression (k : ℕ) : Finset (Unit → ℕ) := (range k).image fun i _ ↦ i

private lemma card_progression_le (k : ℕ) : #(progression k) ≤ k :=
  card_image_le.trans_eq (card_range k)

private lemma le_of_mem_progression {k : ℕ} : ∀ s ∈ progression k, ∀ j, s j ≤ k := by
  simp only [progression, mem_image, mem_range]
  rintro s ⟨i, hi, rfl⟩ j
  exact hi.le

open AckBounded in
/-- The bound of the multidimensional theorem for the progression of length `k` is below
`ack (4 * k + 19) (k + E)`. -/
private lemma ack_progression_le {k E : ℕ} (hE : 1 ≤ E) :
    ack (2 * Fintype.card Unit + 4 * #(progression k) + 16)
      (Fintype.card Unit + #(progression k) + k + E) ≤ ack (4 * k + 19) (k + E) := by
  have h5 : 5 ≤ 5 := le_rfl
  refine le_trans ?_ ((((num h5 1).add h5 ((num h5 2).mul h5 (of_le (by grind : k ≤ k + E)))).add
    h5 (of_le (by grind : E ≤ k + E))).ack_le_ack_succ (L := 4 * k + 18) (by grind) (by norm_num)
      (by grind))
  rw [Fintype.card_unit]
  exact ack_le_ack (by grind [card_progression_le k]) (by grind [card_progression_le k])

private lemma map_subset_piFinset {A : Finset ℕ} (hAn : A ⊆ range n) :
    A.map (Equiv.funUnique Unit ℕ).symm.toEmbedding ⊆ Fintype.piFinset fun _ ↦ range n := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
  simpa [Fintype.mem_piFinset] using hAn hb

end SzemerediNat

open SzemerediNat

/-- **The multidimensional Szemerédi theorem** for `ℕ`. Let `S` be a finite set of points of
`κ → ℕ` with coordinates at most `m`. For
`n ≥ ack (2 * |κ| + 4 * |S| + 16) (|κ| + |S| + m + ⌈1 / δ⌉₊)`, every set `A` of at least
`δ n ^ |κ|` points of `{0, …, n - 1} ^ κ` contains the points `a + d s` for `s ∈ S`, for some
`d > 0`. -/
theorem exists_pos_forall_add_smul_mem_of_ack_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset (κ → ℕ)) {m : ℕ} (hm : ∀ s ∈ S, ∀ j, s j ≤ m) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (2 * Fintype.card κ + 4 * #S + 16) (Fintype.card κ + #S + m + ⌈1 / δ⌉₊) ≤ n)
    (A : Finset (κ → ℕ)) (hAn : A ⊆ Fintype.piFinset fun _ ↦ range n)
    (hAδ : δ * n ^ Fintype.card κ ≤ #A) :
    ∃ a d, 0 < d ∧ ∀ s ∈ S, a + d • s ∈ A := by
  obtain hκ | hκ := isEmpty_or_nonempty κ
  · exact exists_pos_forall_add_smul_mem_of_isEmpty hδ hAδ
  obtain ⟨x, -, D, hD, h⟩ := exists_mem_exists_ne_zero_forall_exists_mem hm hδ hn hAn hAδ
  exact exists_pos_forall_add_smul_mem_of_forall_exists_mem hD h

/-- **Szemerédi's theorem** for `ℕ`. For `n ≥ ack (4 * k + 19) (k + ⌈1 / δ⌉₊)`, every subset of
`range n` with at least `δ n` elements contains an arithmetic progression of length `k`, that is
`k` terms `a, a + d, a + 2 * d, …` with `d ≠ 0`. -/
theorem exists_ne_zero_forall_add_mul_mem_of_ack_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (4 * k + 19) (k + ⌈1 / δ⌉₊) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n)
    (hAδ : δ * n ≤ #A) : ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : Fin k, a + i * d ∈ A := by
  obtain ⟨a, d, hd, h⟩ := exists_pos_forall_add_smul_mem_of_ack_le (progression k)
    le_of_mem_progression hδ ((ack_progression_le (Nat.ceil_pos.mpr (by positivity))).trans hn)
    (A.map (Equiv.funUnique Unit ℕ).symm.toEmbedding) (map_subset_piFinset hAn)
    (by simpa using hAδ)
  refine ⟨a (), d, hd.ne', ?_⟩
  intro i
  obtain ⟨b, hb, hba⟩ := mem_map.mp (h (fun _ ↦ i) (mem_image.mpr ⟨i, mem_range.mpr i.isLt, rfl⟩))
  convert hb
  simpa [mul_comm] using (congr_fun hba ()).symm

end HypergraphRemovalLemma
