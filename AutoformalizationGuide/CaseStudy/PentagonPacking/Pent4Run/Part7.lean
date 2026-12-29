/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent4Box
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent4Box

/-!
# The search for `pent4_hinge`, file 7 of 0 to 7

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`Pent4Run.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem pent4Run7 : HingeGoal.pent4Hinge.checkParts 10 60 847 177 = true := by
  native_decide

end PentagonPacking
