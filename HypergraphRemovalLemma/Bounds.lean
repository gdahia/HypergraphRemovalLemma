/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Ackermann
public import HypergraphRemovalLemma.Parameters

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp

/-!
# The bounds of the removal lemma

Let `σ = n + E`. The regularity lemma at the sets of size less than `D` gives families of size at
most `ack (2 * D + 7) (max σ m)`, when it starts from families of size at most `m` and has the
parameters of `Parameters.lean`: this is `regularityBound_le_ack`. One step of the regularity
lemma iterates a function that is a bounded number of applications of `ack L` above its argument,
where `ack L` bounds the previous step, and the number of iterations is a bounded number of
applications of `ack 5` above `max σ m`. The result is below `ack (L + 2)`.

The regular system for `n` indices is regular at the sets of size less than `n + 1`, so its
families have size at most `ack (2 * n + 9) σ`, and the reciprocal of the density in the partite
removal lemma is below `ack (2 * n + 10) σ`. The forms of the removal lemma derived from it lose
one level of the Ackermann function for every change of the parameters.

## Main statements

* `Parameters.familyBound_le_ack`: `familyBound n E ≤ ack (2 * n + 9) (n + E)`.
* `Parameters.two_mul_sparseInv_pow_lt_ack`: the reciprocal of the density in the partite removal
  lemma is below `ack (2 * n + 10) (n + E)`.
-/

@[expose] public section

namespace HypergraphRemovalLemma

open AckBounded

variable {M L s c n E y : ℕ}

/-! ### Changes of the parameters -/

private lemma ceil_one_div_div_le (ε : ℝ) (a : ℕ) : ⌈1 / (ε / a)⌉₊ ≤ a * ⌈1 / ε⌉₊ := by
  rw [Nat.ceil_le, one_div_div, Nat.cast_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg a)

/-- Multiplying `E` by `2 ^ n` costs one level of the Ackermann function. -/
private lemma ack_add_two_pow_mul_le (hL : 8 ≤ L) (hE : 1 ≤ E) :
    ack L (n + 2 ^ n * E) ≤ ack (L + 1) (n + E) := by
  have h5 : 5 ≤ 5 := le_rfl
  refine ((of_le (by grind : n ≤ n + E)).add h5 (((num h5 2).pow h5
    (of_le (by grind : n ≤ n + E))).mul h5 (of_le (by grind : E ≤ n + E)))).ack_le_ack_succ hL
    (by norm_num) (by grind)

/-- Multiplying `E` by `2` costs one level of the Ackermann function. -/
private lemma ack_add_two_mul_le (hL : 8 ≤ L) (hE : 1 ≤ E) :
    ack L (n + 2 * E) ≤ ack (L + 1) (n + E) := by
  have h5 : 5 ≤ 5 := le_rfl
  refine ((of_le (by grind : n ≤ n + E)).add h5 ((num h5 2).mul h5
    (of_le (by grind : E ≤ n + E)))).ack_le_ack_succ hL (by norm_num) (by grind)

/-- Dividing `ε` by `2 ^ n` costs one level of the Ackermann function. -/
lemma ack_ceil_div_two_pow_le {ε : ℝ} (hε : 0 < ε) (hL : 8 ≤ L) :
    ack L (n + ⌈1 / (ε / 2 ^ n)⌉₊) ≤ ack (L + 1) (n + ⌈1 / ε⌉₊) :=
  (ack_mono_right L (Nat.add_le_add_left (by simpa using ceil_one_div_div_le ε (2 ^ n)) n)).trans
    (ack_add_two_pow_mul_le hL (Nat.ceil_pos.mpr (by positivity)))

/-- Dividing `ε` by `2` costs one level of the Ackermann function. -/
lemma ack_ceil_div_two_le {ε : ℝ} (hε : 0 < ε) (hL : 8 ≤ L) :
    ack L (n + ⌈1 / (ε / 2)⌉₊) ≤ ack (L + 1) (n + ⌈1 / ε⌉₊) :=
  (ack_mono_right L (Nat.add_le_add_left (by simpa using ceil_one_div_div_le ε 2) n)).trans
    (ack_add_two_mul_le hL (Nat.ceil_pos.mpr (by positivity)))

lemma two_mul_ack_le (hL : 8 ≤ L) (hs : 1 ≤ s) : 2 * ack L s ≤ ack (L + 1) s :=
  ((num le_rfl 2).mul le_rfl (of_le le_rfl)).le_ack_succ hL (by norm_num) hs

/-- The number of vertices below which the removal lemma for copies holds trivially is below
one more level of the Ackermann function. -/
lemma two_mul_pow_le_ack (hL : 8 ≤ L) (hn : n ≤ s) (hs : 1 ≤ s) :
    2 * (2 * n ^ 2 * ack L s + 1) ^ n ≤ ack (L + 1) s := by
  have h5 : 5 ≤ 5 := le_rfl
  have hn' : AckBounded 5 (ack L s) 0 n := of_le (hn.trans (lt_ack_right L s).le)
  refine le_ack_succ (c := 7) ?_ hL (by norm_num) hs
  exact ((num h5 2).mul h5 (((((num h5 2).mul h5 (hn'.pow h5 (num h5 2))).mul h5
    (of_le le_rfl)).add h5 (num h5 1)).pow h5 hn')).mono (by norm_num)

namespace Parameters

/-! ### The parameters -/

private lemma ackBounded_two_pow_succ (hM : 5 ≤ M) (hn : n ≤ s) :
    AckBounded M s 3 (2 ^ (n + 1)) :=
  (num hM 2).pow hM ((of_le hn).add hM (num hM 1))

private lemma ackBounded_size (hM : 5 ≤ M) (hn : n ≤ s) : AckBounded M s 4 (size n) :=
  (ackBounded_two_pow_succ hM hn).mul hM ((num hM 2).pow hM (of_le hn))

private lemma ackBounded_sparseInv (hM : 5 ≤ M) (hn : n ≤ s) (hE : E ≤ s)
    (hy : AckBounded M s c y) : AckBounded M s (c + 5) (sparseInv n E y) :=
  (((ackBounded_two_pow_succ hM hn).mul hM ((num hM 2).pow hM hy)).mul hM (of_le hE)).mono
    (by grind)

private lemma ackBounded_discInv (hM : 5 ≤ M) (hn : n ≤ s) (hE : E ≤ s)
    (hy : AckBounded M s c y) : AckBounded M s (c + 7) (discInv n E y) :=
  (((num hM 4).mul hM (ackBounded_size hM hn)).mul hM
    ((ackBounded_sparseInv hM hn hE hy).pow hM (ackBounded_size hM hn))).mono (by grind)

private lemma ackBounded_gapInv (hM : 5 ≤ M) (hn : n ≤ s) (hE : E ≤ s)
    (hy : AckBounded M s c y) : AckBounded M s (c + 10) (gapInv n E y) :=
  (((ackBounded_two_pow_succ hM hn).mul hM (of_le hE)).mul hM ((num hM 4).mul hM
    ((ackBounded_discInv hM hn hE hy).pow hM (num hM 2)))).mono (by grind)

/-! ### The regularity lemma -/

private lemma ceil_two_pow_mul_div (n m K : ℕ) :
    ⌈(2 : ℝ) ^ n * 2 ^ m / (1 / K)⌉₊ = 2 ^ n * 2 ^ m * K := by
  rw [div_div_eq_mul_div, div_one]
  exact_mod_cast Nat.ceil_natCast _

private lemma refineBound_discBound (β : ℕ → ℕ) (m x : ℕ) :
    refineBound (2 ^ n * 2 ^ m) (fun M ↦ discBound n E (β M)) x =
      x + 2 ^ n * 2 ^ m * discInv n E (β x) ^ 2 := by
  rw [refineBound, discBound, one_div_pow, ← ceil_two_pow_mul_div n m (discInv n E (β x) ^ 2)]
  push_cast
  rfl

/-- `f` is below level `L` of the Ackermann function at `max σ m`. -/
private def AtLevel (σ L : ℕ) (f : ℕ → ℕ) : Prop := ∀ m, f m ≤ ack L (max σ m)

/-- The function iterated in one step of the regularity lemma is eleven applications of `ack L`
above its argument, if `ack L` bounds the previous step. -/
private lemma AtLevel.ackBounded_refineBound {σ D m : ℕ}
    (hβ : AtLevel σ L (regularityBound n (gapBound n E) (discBound n E) D)) (hL : 5 ≤ L)
    (hn : n ≤ σ) (hE : E ≤ σ) (x : ℕ) :
    AckBounded L (max (max σ m) x) 11 (refineBound (2 ^ n * 2 ^ m)
      (fun M ↦ discBound n E (regularityBound n (gapBound n E) (discBound n E) D M)) x) := by
  rw [refineBound_discBound]
  exact ((of_le (le_max_right _ x)).add hL ((((num hL 2).pow hL (of_le (by grind))).mul hL
    ((num hL 2).pow hL (of_le (by grind)))).mul hL ((ackBounded_discInv hL (by grind)
      (by grind) ((of_le (max_le (by grind) (le_max_right _ x))).comp le_rfl (hβ x))).pow hL
        (num hL 2)))).mono (by grind)

/-- The number of iterations in one step of the regularity lemma is a bounded number of
applications of `ack 5` above `max σ m`. -/
private lemma ackBounded_iterations {σ : ℕ} (hn : n ≤ σ) (hE : E ≤ σ) (m : ℕ) :
    AckBounded 5 (max σ m) 14 (11 * ⌈2 ^ n * 2 ^ m / gapBound n E m⌉₊ + max σ m + 1) := by
  have h5 : 5 ≤ 5 := le_rfl
  rw [gapBound, ceil_two_pow_mul_div]
  exact ((((num h5 11).mul h5 ((((num h5 2).pow h5 (of_le (by grind))).mul h5
    ((num h5 2).pow h5 (of_le (le_max_right σ m)))).mul h5
      (ackBounded_gapInv h5 (by grind) (by grind) (of_le (le_max_right σ m))))).add h5
        (of_le le_rfl)).add h5 (num h5 1)).mono (by grind)

/-- One step of the regularity lemma raises the level by two. -/
private lemma AtLevel.regularityBound_succ {σ D : ℕ}
    (hβ : AtLevel σ L (regularityBound n (gapBound n E) (discBound n E) D)) (hL : 7 ≤ L)
    (hn : n ≤ σ) (hE : E ≤ σ) (hσ : 1 ≤ σ) :
    AtLevel σ (L + 2) (regularityBound n (gapBound n E) (discBound n E) (D + 1)) := by
  intro m
  rw [regularityBound]
  apply Finset.sup_le
  intro M hM
  refine (hβ M).trans ((ack_mono_right L (max_le (?_ : σ ≤ ack (L + 1)
    (11 * ⌈2 ^ n * 2 ^ m / gapBound n E m⌉₊ + max σ m)) ?_)).trans ?_)
  · exact (le_max_left σ m).trans ((Nat.le_add_left _ _).trans (lt_ack_right _ _).le)
  · refine (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)).trans ((iterate_le_ack
      (hβ.ackBounded_refineBound (by grind) hn hE) _ m).trans_eq ?_)
    simp
  · rw [← ack_succ_succ]
    exact (ackBounded_iterations hn hE m).ack_le_ack_succ (by grind) (by norm_num) (by grind)

private lemma atLevel_regularityBound {σ : ℕ} (hn : n ≤ σ) (hE : E ≤ σ) (hσ : 1 ≤ σ) (D : ℕ) :
    AtLevel σ (2 * D + 7) (regularityBound n (gapBound n E) (discBound n E) D) := by
  induction D with
  | zero =>
    intro m
    exact (le_max_right σ m).trans (lt_ack_right _ _).le
  | succ D ih =>
    rw [(by grind : 2 * (D + 1) + 7 = 2 * D + 7 + 2)]
    exact ih.regularityBound_succ (by grind) hn hE hσ

/-- The families of the regular system have size at most `ack (2 * n + 9) (n + E)`. -/
lemma familyBound_le_ack (hE : 1 ≤ E) : familyBound n E ≤ ack (2 * n + 9) (n + E) := by
  have h := atLevel_regularityBound (n := n) (E := E) (σ := n + E) (by grind) (by grind)
    (by grind) (n + 1) 1
  rwa [max_eq_left (by grind : 1 ≤ n + E), (by grind : 2 * (n + 1) + 7 = 2 * n + 9)] at h

/-- The reciprocal of the density in the partite removal lemma is below
`ack (2 * n + 10) (n + E)`. -/
lemma two_mul_sparseInv_pow_lt_ack (hE : 1 ≤ E) :
    2 * sparseInv n E (familyBound n E) ^ 2 ^ n < ack (2 * n + 10) (n + E) := by
  have h5 : 5 ≤ 5 := le_rfl
  have hσ : n + E ≤ ack (2 * n + 9) (n + E) := (lt_ack_right _ _).le
  refine Nat.lt_of_succ_le (le_ack_succ (c := 8) ?_ (by grind) (by norm_num) (by grind))
  exact (((num h5 2).mul h5 ((ackBounded_sparseInv h5 (by grind) (by grind)
    (of_le (familyBound_le_ack hE))).pow h5 ((num h5 2).pow h5 (of_le (by grind))))).add h5
      (num h5 1)).mono (by grind)

end Parameters

end HypergraphRemovalLemma
