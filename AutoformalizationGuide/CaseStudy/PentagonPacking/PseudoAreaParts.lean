/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaSearch

/-!
# The search for `pseudo_area`, divided into parts

The search `EdgeBox.search` takes hours, so we divide it into parts which can be checked separately.
`EdgeBox.part k i B` is one of the `2 ^ k` boxes after `k` subdivisions of `B`, and
`EdgeBox.checkParts` runs the search for a range of them. `EdgeBox.search_of_parts` puts the parts
together. This file does not run the search.
-/

@[expose] public section

namespace PentagonPacking

namespace EdgeBox

/-- The box with the number `i` after `k` subdivisions. The binary digits of `i`, starting with the
last one, say which half to take. -/
def part : ℕ → ℕ → EdgeBox → EdgeBox
  | 0, _, B => B
  | k + 1, i, B => part k (i / 2) (bif i % 2 == 0 then B.halves.1 else B.halves.2)

/-- The search with at most `n` further subdivisions for the parts `lo, …, lo + len - 1`. -/
def checkParts (B : EdgeBox) (k n lo len : ℕ) : Bool :=
  (List.range' lo len).all fun i ↦ (part k i B).search n

/-- The search succeeds for a box if it succeeds for all its parts. -/
theorem search_of_parts {k n : ℕ} {B : EdgeBox}
    (h : ∀ i < 2 ^ k, (part k i B).search n = true) : B.search (n + k) = true := by
  induction k generalizing B with
  | zero => exact h 0 (by norm_num)
  | succ k ih =>
    rw [← add_assoc, search, Bool.or_eq_true, Bool.and_eq_true]
    refine .inr ⟨ih fun i hi ↦ ?_, ih fun i hi ↦ ?_⟩
    · have := h (2 * i) (by rw [pow_succ]; omega)
      rwa [part, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega] at this
    · have := h (2 * i + 1) (by rw [pow_succ]; omega)
      rwa [part, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega] at this

lemma search_of_checkParts {B : EdgeBox} {k n lo len i : ℕ} (h : B.checkParts k n lo len = true)
    (h1 : lo ≤ i) (h2 : i < lo + len) : (part k i B).search n = true := by
  rw [checkParts, List.all_eq_true] at h
  exact h i (List.mem_range'_1.2 ⟨h1, h2⟩)

end EdgeBox

end PentagonPacking
