/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentBox
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.PentBox

/-!
# The search for `pent3`, file 7 of 0 to 7

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`Pent3Run.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem pent3Run7 : HingeGoal.pent3.checkParts 10 60 806 218 = true := by
  native_decide

end PentagonPacking
