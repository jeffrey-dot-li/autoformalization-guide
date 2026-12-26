/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeBox
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeBox

/-!
# The search for `pseudo_area3`, file 4 of 0 to 7

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`PseudoArea3Run.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem pseudoArea3Run4 : HingeBox.checkParts 10 60 171 123 = true := by
  native_decide

end PentagonPacking
