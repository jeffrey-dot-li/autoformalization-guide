/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairBox
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.PairBox

/-!
# The search for `pseudo_egressive`, file 6 of 0 to 7

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`PseudoEgressiveRun.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem pseudoEgressiveRun6 : PairGoal.pseudoEgressive.checkParts 10 60 619 255 = true := by
  native_decide

end PentagonPacking
