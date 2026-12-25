/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaParts
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaParts

/-!
# The search for `pseudo_area`, file 31 of 0 to 31

This file uses `native_decide`, which adds an axiom. It takes several minutes to build. See
`PseudoAreaRun.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem pseudoAreaRun31 : EdgeBox.full.checkParts 14 28 15211 1173 = true := by
  native_decide

end PentagonPacking
