/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairBox
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.PairBox

/-!
# The search for `not_large`, file 9 of 0 to 10

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`NotLargeRun.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem notLargeAngleRun9 : PairGoal.notLargeAngle.checkParts 10 60 896 116 = true := by
  native_decide

end PentagonPacking
