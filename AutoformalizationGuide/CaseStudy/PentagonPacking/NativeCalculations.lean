/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayRun
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent4Run
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Uniqueness

/-!
# Theorem 1.1 without a hypothesis, by `native_decide`

The main theorems assume `SeparatedCalculations`. The 8 searches prove its fields, and here we apply
the main theorems to them.

* `separatedCalculations_native`: the hypothesis of the main theorems.
* `upperDensity_le_iceRayDensity_native`: Theorem 1.1, first sentence.
* `upperDensity_iceRay_native`: the ice-ray has the density `(5 - √5)/3`.
* `iceRayUniqueness_native`: Theorem 1.1, second sentence.

**Trust.** The searches use `native_decide` 93 times. Each use adds an axiom which says that the
compiled code returned `true`. So the theorems of this file depend on 93 axioms besides the three
standard ones, and one has to trust the compiler and the runtime of Lean. The theorems with the
hypothesis do not depend on these axioms.

**Time.** No other file imports this one, and `lake build` does not build it. If the searches have
not been run before, they take more than 40 hours of processor time. `HANDOFF.md` gives the
commands which run them one after the other, with limits for memory and time.
-/

@[expose] public section

namespace PentagonPacking

/-- The hypothesis of the main theorems, proved with `native_decide`. -/
theorem separatedCalculations_native : SeparatedCalculations where
  near_ice_ray := near_ice_ray_native
  pseudo_shared := pseudo_shared_native
  pseudo_egressive := pseudo_egressive_native
  pseudo_area := pseudo_area_native
  pseudo_area3 := pseudo_area3_native
  pent3 := pent3_native
  pent4_hinge := pent4_hinge_native
  not_large := not_large_native

/-- **Theorem 1.1** (first sentence), with `native_decide`. No packing of congruent regular
pentagons has upper density greater than `(5 − √5)/3`. -/
theorem upperDensity_le_iceRayDensity_native {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal iceRayDensity :=
  upperDensity_le_iceRayDensity separatedCalculations_native h𝔓

/-- The upper density of the ice-ray is `(5 - √5)/3`, with `native_decide`. -/
theorem upperDensity_iceRay_native : upperDensity iceRay = ENNReal.ofReal iceRayDensity :=
  upperDensity_iceRay separatedCalculations_native

/-- **Theorem 1.1** (second sentence), with `native_decide`. The pentagonal ice-ray is the unique
periodic packing of congruent regular pentagons of density `(5 − √5)/3`, up to congruence. -/
theorem iceRayUniqueness_native : IceRayUniqueness :=
  iceRayUniqueness separatedCalculations_native

end PentagonPacking
