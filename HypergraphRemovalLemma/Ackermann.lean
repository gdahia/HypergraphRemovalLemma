/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Computability.Ackermann

import Mathlib.Order.Iterate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Bounds by the Ackermann function

Sums, products and powers are below `ack 5`, so for `M ≥ 5` an expression built from them is a
fixed number of applications of `ack M` above its arguments: `AckBounded M s c x` says that
`x ≤ (ack M)^[c] s`. Iterating such an expression `t` times is below `ack (M + 1)` at a multiple
of `t`, by `iterate_le_ack`. A bounded number of applications of `ack 5` is absorbed by one more
level of the Ackermann function, by `AckBounded.ack_le_ack_succ` and `AckBounded.le_ack_succ`.

## Main definitions

* `AckBounded M s c x`: `x` is at most `c` applications of `ack M` above `s`.

## Main statements

* `iterate_le_ack`: the iterates of a function that is `c` applications of `ack M` above its
  argument are below `ack (M + 1)`.
* `AckBounded.ack_le_ack_succ`, `AckBounded.le_ack_succ`: a bounded number of applications of
  `ack 5` is absorbed by one more level of the Ackermann function.
-/

@[expose] public section

namespace HypergraphRemovalLemma

/-! ### Elementary functions -/

lemma add_le_ack (a b : ℕ) : a + b ≤ ack 2 (max a b) := by
  rw [ack_two]
  grind

private lemma sq_add_three_le (m : ℕ) : m * m + 3 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    nlinarith

lemma mul_le_ack (a b : ℕ) : a * b ≤ ack 3 (max a b) := by
  rw [ack_three]
  grind [sq_add_three_le (max a b), Nat.mul_le_mul (le_max_left a b) (le_max_right a b)]

lemma two_pow_le_ack (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  grind [Nat.one_le_two_pow (n := x)]

lemma pow_le_ack (a b : ℕ) : a ^ b ≤ ack 5 (max a b) := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b).trans ?_
  rw [← pow_mul]
  refine (two_pow_le_ack _).trans ((ack_mono_right 3 (mul_le_ack a b)).trans ?_)
  exact (ack_ack_lt_ack_max_add_two 3 3 _).le

/-! ### Iterates of the Ackermann function -/

private lemma ack_four_one : ack 4 1 = 65533 := by
  rw [ack_succ_succ, ack_succ_zero, ack_three, ack_three]
  norm_num

private lemma add_le_ack_four {c s : ℕ} (hc : c ≤ 65532) (hs : 1 ≤ s) : c + s ≤ ack 4 s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  grind [(ack_strictMono_right 4).add_le_nat t 1, ack_four_one]

private lemma ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 1) (c + s) ≤ ack (M + 3) s := by
  refine (ack_mono_right _ ((add_le_ack_four hc hs).trans
    (ack_mono_left s (by grind : 4 ≤ M + 2)))).trans ?_
  rw [← ack_succ_succ]
  exact ack_succ_right_le_ack_succ_left (M + 2) s

lemma le_iterate_ack (M c s : ℕ) : s ≤ (ack M)^[c] s :=
  Function.id_le_iterate_of_id_le (fun x ↦ (lt_ack_right M x).le) c s

lemma iterate_ack_le (M t x : ℕ) : (ack M)^[t] x ≤ ack (M + 1) (t + x) := by
  induction t with
  | zero => simpa using (lt_ack_right _ _).le
  | succ t ih =>
    rw [Function.iterate_succ_apply', (by grind : t + 1 + x = t + x + 1), ack_succ_succ]
    exact ack_mono_right _ ih

/-! ### Numbers below a bounded number of applications of `ack M` -/

/-- `x` is at most `c` applications of `ack M` above `s`. -/
def AckBounded (M s c x : ℕ) : Prop := x ≤ (ack M)^[c] s

namespace AckBounded

variable {M M' s s' c c' x y g L : ℕ}

lemma of_le (h : x ≤ s) : AckBounded M s 0 x := h

lemma num (hM : 5 ≤ M) (x : ℕ) (h : x ≤ 65533 := by norm_num) : AckBounded M s 1 x := by
  refine (h.trans_eq ack_four_one.symm).trans ?_
  rw [← ack_succ_zero]
  exact ack_le_ack hM (Nat.zero_le s)

lemma mono (h : AckBounded M s c x) (hc : c ≤ c') : AckBounded M s c' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [AckBounded, add_comm, Function.iterate_add_apply]
  exact h.trans (le_iterate_ack M d _)

lemma le (h : AckBounded M s c y) (hxy : x ≤ y) : AckBounded M s c x := hxy.trans h

lemma size (h : AckBounded M s c x) (hs : s ≤ s') : AckBounded M s' c x :=
  h.trans ((ack_mono_right M).iterate c hs)

lemma join (hx : AckBounded M s c x) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c') (max x y) :=
  max_le (hx.mono (le_max_left _ _)) (hy.mono (le_max_right _ _))

lemma comp (hx : AckBounded M s c x) (hg : g ≤ M) (hy : y ≤ ack g x) :
    AckBounded M s (c + 1) y := by
  rw [AckBounded, Function.iterate_succ_apply']
  exact hy.trans (ack_le_ack hg hx)

lemma add (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x + y) :=
  (hx.join hy).comp (by grind) (add_le_ack x y)

lemma mul (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x * y) :=
  (hx.join hy).comp (by grind) (mul_le_ack x y)

lemma pow (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x ^ y) :=
  (hx.join hy).comp hM (pow_le_ack x y)

/-- A bounded number of applications of `ack M` is below `ack (M + 3)`. -/
lemma le_ack (h : AckBounded M s c x) (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    x ≤ ack (M + 3) s :=
  (h.trans (iterate_ack_le M c s)).trans (ack_add_le hM hc hs)

/-- `ack L` at a bounded number of applications of `ack 5` above `s` is below `ack (L + 1)`
at `s`. -/
lemma ack_le_ack_succ (h : AckBounded 5 s c x) (hL : 8 ≤ L) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack L x ≤ ack (L + 1) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [ack_succ_succ]
  refine ack_mono_right L ((h.le_ack (by norm_num) hc hs).trans ?_)
  exact (ack_succ_right_le_ack_succ_left 8 t).trans (ack_mono_left t (by grind))

/-- A bounded number of applications of `ack 5` above `ack L s` is below `ack (L + 1) s`. -/
lemma le_ack_succ (h : AckBounded 5 (ack L s) c x) (hL : 8 ≤ L) (hc : c ≤ 65532)
    (hs : 1 ≤ s) : x ≤ ack (L + 1) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [ack_succ_succ]
  exact (h.le_ack (by norm_num) hc (ack_pos _ _)).trans
    (ack_le_ack hL (ack_succ_right_le_ack_succ_left L t))

end AckBounded

open AckBounded

/-- Iterating a function that is `c` applications of `ack M` above its argument. -/
lemma iterate_le_ack {f : ℕ → ℕ} {M σ c : ℕ} (hf : ∀ x, AckBounded M (max σ x) c (f x))
    (t x₀ : ℕ) : f^[t] x₀ ≤ ack (M + 1) (c * t + max σ x₀) := by
  refine le_trans ?_ (iterate_ack_le M _ _)
  induction t with
  | zero => exact le_max_right σ x₀
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, add_comm (c * t) c,
      Function.iterate_add_apply]
    exact (hf _).trans ((ack_mono_right M).iterate c
      (max_le ((le_max_left σ x₀).trans (le_iterate_ack M _ _)) ih))

end HypergraphRemovalLemma
