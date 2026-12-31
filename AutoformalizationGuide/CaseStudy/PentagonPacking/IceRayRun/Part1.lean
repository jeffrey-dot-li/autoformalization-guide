/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayBox
meta import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayBox

/-!
# The search for `near_ice_ray`, file 1 of 0 to 8

This file uses `native_decide`, which adds an axiom. It takes a long time to build. See
`IceRayRun.lean`.
-/

@[expose] public section

namespace PentagonPacking

theorem iceRayRun1 : (EdgeBox.part 10 0 EdgeBox.full).dimerCheckParts 6 34 29 35 = true := by
  native_decide

end PentagonPacking
