/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part00
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part01
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part02
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part03
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part04
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part05
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part06
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part07
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part08
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part09
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part10
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part11
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part12
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part13
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part14
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part15
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part16
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part17
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part18
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part19
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part20
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part21
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part22
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part23
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part24
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part25
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part26
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part27
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part28
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part29
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part30
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun.Part31

/-!
# The field `pseudo_area`, by `native_decide`

The search `EdgeBox.search` for the box `EdgeBox.full` succeeds. It is divided into 16,384 parts of
very different size, and the 32 files in `PseudoAreaRun/` check them in ranges of about equal cost.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 32 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** The whole search takes several hours of processor time. The root file of the library does
not import this file, so `lake build` does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the common edge. -/
theorem EdgeBox.search_full : EdgeBox.full.search (28 + 14) = true := by
  refine EdgeBox.search_of_parts fun i hi ↦ ?_
  obtain h | h := lt_or_ge i 590
  · exact EdgeBox.search_of_checkParts pseudoAreaRun00 (by omega) (by omega)
  obtain h | h := lt_or_ge i 591
  · exact EdgeBox.search_of_checkParts pseudoAreaRun01 (by omega) (by omega)
  obtain h | h := lt_or_ge i 1325
  · exact EdgeBox.search_of_checkParts pseudoAreaRun02 (by omega) (by omega)
  obtain h | h := lt_or_ge i 1899
  · exact EdgeBox.search_of_checkParts pseudoAreaRun03 (by omega) (by omega)
  obtain h | h := lt_or_ge i 2625
  · exact EdgeBox.search_of_checkParts pseudoAreaRun04 (by omega) (by omega)
  obtain h | h := lt_or_ge i 2638
  · exact EdgeBox.search_of_checkParts pseudoAreaRun05 (by omega) (by omega)
  obtain h | h := lt_or_ge i 2685
  · exact EdgeBox.search_of_checkParts pseudoAreaRun06 (by omega) (by omega)
  obtain h | h := lt_or_ge i 3366
  · exact EdgeBox.search_of_checkParts pseudoAreaRun07 (by omega) (by omega)
  obtain h | h := lt_or_ge i 3878
  · exact EdgeBox.search_of_checkParts pseudoAreaRun08 (by omega) (by omega)
  obtain h | h := lt_or_ge i 4686
  · exact EdgeBox.search_of_checkParts pseudoAreaRun09 (by omega) (by omega)
  obtain h | h := lt_or_ge i 5325
  · exact EdgeBox.search_of_checkParts pseudoAreaRun10 (by omega) (by omega)
  obtain h | h := lt_or_ge i 5961
  · exact EdgeBox.search_of_checkParts pseudoAreaRun11 (by omega) (by omega)
  obtain h | h := lt_or_ge i 6721
  · exact EdgeBox.search_of_checkParts pseudoAreaRun12 (by omega) (by omega)
  obtain h | h := lt_or_ge i 6735
  · exact EdgeBox.search_of_checkParts pseudoAreaRun13 (by omega) (by omega)
  obtain h | h := lt_or_ge i 7468
  · exact EdgeBox.search_of_checkParts pseudoAreaRun14 (by omega) (by omega)
  obtain h | h := lt_or_ge i 8010
  · exact EdgeBox.search_of_checkParts pseudoAreaRun15 (by omega) (by omega)
  obtain h | h := lt_or_ge i 8202
  · exact EdgeBox.search_of_checkParts pseudoAreaRun16 (by omega) (by omega)
  obtain h | h := lt_or_ge i 8969
  · exact EdgeBox.search_of_checkParts pseudoAreaRun17 (by omega) (by omega)
  obtain h | h := lt_or_ge i 9066
  · exact EdgeBox.search_of_checkParts pseudoAreaRun18 (by omega) (by omega)
  obtain h | h := lt_or_ge i 9067
  · exact EdgeBox.search_of_checkParts pseudoAreaRun19 (by omega) (by omega)
  obtain h | h := lt_or_ge i 10245
  · exact EdgeBox.search_of_checkParts pseudoAreaRun20 (by omega) (by omega)
  obtain h | h := lt_or_ge i 10541
  · exact EdgeBox.search_of_checkParts pseudoAreaRun21 (by omega) (by omega)
  obtain h | h := lt_or_ge i 11114
  · exact EdgeBox.search_of_checkParts pseudoAreaRun22 (by omega) (by omega)
  obtain h | h := lt_or_ge i 11888
  · exact EdgeBox.search_of_checkParts pseudoAreaRun23 (by omega) (by omega)
  obtain h | h := lt_or_ge i 12554
  · exact EdgeBox.search_of_checkParts pseudoAreaRun24 (by omega) (by omega)
  obtain h | h := lt_or_ge i 13162
  · exact EdgeBox.search_of_checkParts pseudoAreaRun25 (by omega) (by omega)
  obtain h | h := lt_or_ge i 13824
  · exact EdgeBox.search_of_checkParts pseudoAreaRun26 (by omega) (by omega)
  obtain h | h := lt_or_ge i 14345
  · exact EdgeBox.search_of_checkParts pseudoAreaRun27 (by omega) (by omega)
  obtain h | h := lt_or_ge i 14348
  · exact EdgeBox.search_of_checkParts pseudoAreaRun28 (by omega) (by omega)
  obtain h | h := lt_or_ge i 15210
  · exact EdgeBox.search_of_checkParts pseudoAreaRun29 (by omega) (by omega)
  obtain h | h := lt_or_ge i 15211
  · exact EdgeBox.search_of_checkParts pseudoAreaRun30 (by omega) (by omega)
  exact EdgeBox.search_of_checkParts pseudoAreaRun31 (by omega) (by omega)

/-- The field `pseudo_area` (Lemma 5.4), proved with `native_decide`. -/
theorem pseudo_area_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (hp : IsPseudoDimer T₁ i T₀ j) (h1 : T₁.OuterContact i) (h0 : T₀.OuterContact j) :
    2 * acrit - epsM < T₁.area + T₀.area :=
  pseudo_area_of_search EdgeBox.search_full T₁ i T₀ j hp h1 h0

end PentagonPacking
