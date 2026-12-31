/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun.Part8
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRaySearch

/-!
# The field `near_ice_ray`, by `native_decide`

The search `EdgeBox.dimerSearch` succeeds for all states of the shared edge. It is divided into
1,024 parts of very different size. Part 0 contains the ice-ray and takes the most time. It is
divided again into 64 parts, for `Part0.lean` and `Part1.lean` in `IceRayRun/`. The other 7 files
there check consecutive ranges of the parts 1 to 1023.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 9 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** The whole search takes about 5.9 hours of processor time, or 50 minutes on 8 cores. The
root file of the library does not import this file, so `lake build` does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the shared edge. -/
theorem EdgeBox.dimerCheckParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    EdgeBox.full.dimerCheckParts 10 40 i 1 = true := by
  obtain h | h := lt_or_ge i 1
  · obtain rfl : i = 0 := by omega
    refine EdgeBox.dimerCheckParts_of_parts (m := 6) (n := 34) fun j hj ↦ ?_
    obtain h | h := lt_or_ge j 29
    · exact EdgeBox.dimerCheckParts_one iceRayRun0 (by omega) (by omega)
    exact EdgeBox.dimerCheckParts_one iceRayRun1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 171
  · exact EdgeBox.dimerCheckParts_one iceRayRun2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 294
  · exact EdgeBox.dimerCheckParts_one iceRayRun3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 430
  · exact EdgeBox.dimerCheckParts_one iceRayRun4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 620
  · exact EdgeBox.dimerCheckParts_one iceRayRun5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 875
  · exact EdgeBox.dimerCheckParts_one iceRayRun6 (by omega) (by omega)
  obtain h | h := lt_or_ge i 992
  · exact EdgeBox.dimerCheckParts_one iceRayRun7 (by omega) (by omega)
  exact EdgeBox.dimerCheckParts_one iceRayRun8 (by omega) (by omega)

/-- The field `near_ice_ray` of `SeparatedCalculations`, proved with `native_decide`. -/
theorem near_ice_ray_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (hp : IsDimerPair T₁ i T₀ j) (h1 : T₁.OuterContact i) (h0 : T₀.OuterContact j) :
    T₁.IsNearIceRay i T₀ j :=
  near_ice_ray_of_search EdgeBox.dimerCheckParts_all T₁ i T₀ j hp h1 h0

end PentagonPacking
