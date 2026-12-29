/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentBox

/-!
# The search for `pent4_hinge`: definitions

The search is `HingeGoal.search` in `PentBox.lean`, with other numbers. They are in a separate file,
because a change of `PentBox.lean` repeats the long computation for `pent3`.
-/

@[expose] public section

namespace PentagonPacking

/-- The calculation `pent4_hinge`, multiplied by `3`: if the third edge of `T₀` is at least `1.72`,
then `2 * T₀.area + 3 * T.area + 3 * T'.area > 8 a_crit`. The first number is `1.72² · 2^40`,
rounded down, and the last one is `8 · 1353046`, where `1353046` stands for `a_crit`, rounded up. -/
def HingeGoal.pent4Hinge : HingeGoal := ⟨3252795199612, 2, 10824368⟩

end PentagonPacking
