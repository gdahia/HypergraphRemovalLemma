/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphRemovalLemma.Regularity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-!
# The parameters of the removal lemma

The parameters of the partite removal lemma for `n` indices, when at most `1 / E` of the maps may
be removed from each set. They depend on the largest size `m` of the families of a system. The
densities are reciprocals of natural numbers, so that the bounds of `Bounds.lean` are statements
about natural numbers.

## Main definitions

* `size n`: the bound for the number of edges of the bundles in the counting lemma.
* `sparseBound n E m`: the density below which an atom is sparse.
* `discBound n E m`: the discrepancy required of the atoms.
* `irregularBound n E m`: the mean square above which an atom is irregular.
* `gapBound n E m`: the mean square required of the difference of the coarse and the fine
  conditional expectations, in total.
* `familyBound n E`: the bound for the size of the families of the regular system.
-/

@[expose] public section

namespace HypergraphRemovalLemma.Parameters

variable (n E : ℕ)

/-- The bound for the number of edges of the bundles in the counting lemma. -/
def size : ℕ := 2 ^ (n + 1) * 2 ^ n

/-- The reciprocal of `sparseBound`. -/
def sparseInv (m : ℕ) : ℕ := 2 ^ (n + 1) * 2 ^ m * E

/-- The reciprocal of `discBound`. -/
def discInv (m : ℕ) : ℕ := 4 * size n * sparseInv n E m ^ size n

/-- The reciprocal of `gapBound`. -/
def gapInv (m : ℕ) : ℕ := 2 ^ (n + 1) * E * (4 * discInv n E m ^ 2)

/-- The relative error in the counting lemma. -/
noncomputable def relError : ℝ := 1 / (4 * size n)

/-- The density below which an atom is sparse, for families of size `m`. -/
noncomputable def sparseBound (m : ℕ) : ℝ := 1 / sparseInv n E m

/-- The discrepancy required of the atoms, for families of size at most `m`. -/
noncomputable def discBound (m : ℕ) : ℝ := 1 / discInv n E m

/-- The mean square above which an atom is irregular, for families of size `m`. -/
noncomputable def irregularBound (m : ℕ) : ℝ := discBound n E m ^ 2 / 4

/-- The mean square required of the difference of the conditional expectations, in total, for
families of size `m`. -/
noncomputable def gapBound (m : ℕ) : ℝ := 1 / gapInv n E m

/-- The bound for the size of the families of the regular system. -/
noncomputable def familyBound : ℕ :=
  regularityBound n (gapBound n E) (discBound n E) (n + 1) 1

variable {n E}

lemma size_pos : 0 < size n := by
  unfold size
  positivity

lemma relError_pos : 0 < relError n := by
  unfold relError
  have := size_pos (n := n)
  positivity

lemma sparseInv_pos (hE : 0 < E) (m : ℕ) : 0 < sparseInv n E m := by
  unfold sparseInv
  positivity

lemma sparseInv_mono (E : ℕ) : Monotone (sparseInv n E) := by
  intro m m' h
  unfold sparseInv
  gcongr

lemma discInv_pos (hE : 0 < E) (m : ℕ) : 0 < discInv n E m := by
  have := size_pos (n := n)
  have := sparseInv_pos (n := n) hE m
  unfold discInv
  positivity

lemma discInv_mono (E : ℕ) : Monotone (discInv n E) := by
  intro m m' h
  unfold discInv
  gcongr
  exact sparseInv_mono E h

lemma gapInv_pos (hE : 0 < E) (m : ℕ) : 0 < gapInv n E m := by
  have := discInv_pos (n := n) hE m
  unfold gapInv
  positivity

lemma gapInv_mono (E : ℕ) : Monotone (gapInv n E) := by
  intro m m' h
  unfold gapInv
  gcongr
  exact discInv_mono E h

lemma sparseBound_pos (hE : 0 < E) (m : ℕ) : 0 < sparseBound n E m := by
  unfold sparseBound
  have := sparseInv_pos (n := n) hE m
  positivity

lemma sparseBound_antitone (hE : 0 < E) : Antitone (sparseBound n E) := by
  intro m m' h
  unfold sparseBound
  gcongr
  · exact_mod_cast sparseInv_pos hE m
  · exact_mod_cast sparseInv_mono E h

lemma sparseBound_le_one (hE : 0 < E) (m : ℕ) : sparseBound n E m ≤ 1 := by
  unfold sparseBound
  rw [div_le_one (by exact_mod_cast sparseInv_pos hE m)]
  exact_mod_cast sparseInv_pos hE m

lemma two_pow_mul_sparseBound (hE : 0 < E) (m : ℕ) :
    2 ^ m * sparseBound n E m = 1 / (2 ^ (n + 1) * E) := by
  unfold sparseBound sparseInv
  push_cast
  field_simp

lemma discBound_pos (hE : 0 < E) (m : ℕ) : 0 < discBound n E m := by
  unfold discBound
  have := discInv_pos (n := n) hE m
  positivity

lemma discBound_antitone (hE : 0 < E) : Antitone (discBound n E) := by
  intro m m' h
  unfold discBound
  gcongr
  · exact_mod_cast discInv_pos hE m
  · exact_mod_cast discInv_mono E h

lemma discBound_eq (m : ℕ) : discBound n E m = relError n * sparseBound n E m ^ size n := by
  unfold discBound discInv relError sparseBound
  push_cast
  rw [one_div_pow, one_div_mul_one_div]

lemma irregularBound_pos (hE : 0 < E) (m : ℕ) : 0 < irregularBound n E m := by
  unfold irregularBound
  have := discBound_pos (n := n) hE m
  positivity

lemma irregularBound_antitone (hE : 0 < E) : Antitone (irregularBound n E) := by
  intro m m' h
  unfold irregularBound
  gcongr
  · exact (discBound_pos hE m').le
  · exact discBound_antitone hE h

lemma gapBound_pos (hE : 0 < E) (m : ℕ) : 0 < gapBound n E m := by
  unfold gapBound
  have := gapInv_pos (n := n) hE m
  positivity

lemma gapBound_antitone (hE : 0 < E) : Antitone (gapBound n E) := by
  intro m m' h
  unfold gapBound
  gcongr
  · exact_mod_cast gapInv_pos hE m
  · exact_mod_cast gapInv_mono E h

lemma gapBound_eq (m : ℕ) :
    gapBound n E m = 1 / (2 ^ (n + 1) * E) * irregularBound n E m := by
  unfold gapBound gapInv irregularBound discBound
  push_cast
  field_simp

end HypergraphRemovalLemma.Parameters
