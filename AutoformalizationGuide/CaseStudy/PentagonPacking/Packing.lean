/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Constants

/-!
# Pentagons, packings and upper density

Section 1 of Hales–Kusner (v010). We work in `ℂ` with its Lebesgue measure.

* `stdPentagon` — the regular pentagon of circumradius `1` centred at `0`, with a
  vertex at `1`.
* `IsPentagonPacking 𝔓` — every member of `𝔓` is an isometric image of
  `stdPentagon`, and distinct members have disjoint interiors.
* `windowDensity 𝔓 f s` — `δ(𝔓, S)` for the square `S = f '' [0,s]²`: the total area
  of the pentagons contained in `S`, divided by `s²`.
* `upperDensity 𝔓` — `lim_{r→∞} sup_{r(S) ≥ r} δ(𝔓, S)`. The supremum is
  antitone in `r`, so the limit is the infimum over `r`.
* `IsSaturated 𝔓` — no further congruent pentagon fits.

Design decisions (see `README.md`):

* Squares may have any position and orientation, as in the paper ("an arbitrary
  square"); a square is the image of `[0,s] × [0,s]` under an isometry of `ℂ`.
* Densities live in `ℝ≥0∞`, so that the `tsum` and the `⨅ ⨆` need no
  summability or boundedness side conditions.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set Complex
open scoped ENNReal

/-- The vertices `exp(2πik/5)`, `k = 0, …, 4`, of the standard pentagon. -/
noncomputable def stdVertex (k : Fin 5) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 5)

/-- The regular pentagon of circumradius `1` centred at the origin, with a vertex
at `1`. -/
noncomputable def stdPentagon : Set ℂ :=
  convexHull ℝ (range stdVertex)

/-- `P` is a regular pentagon of circumradius `1`: an isometric image of
`stdPentagon`. -/
def IsUnitPentagon (P : Set ℂ) : Prop :=
  ∃ f : ℂ ≃ᵢ ℂ, P = f '' stdPentagon

/-- A packing of congruent regular pentagons (normalized to circumradius `1`;
density is scale-invariant, Section 1). -/
structure IsPentagonPacking (𝔓 : Set (Set ℂ)) : Prop where
  isUnitPentagon : ∀ P ∈ 𝔓, IsUnitPentagon P
  disjoint_interior : 𝔓.Pairwise fun P Q ↦ Disjoint (interior P) (interior Q)

/-- The square `f '' [0,s]²` of edge length `s`. -/
def square (f : ℂ ≃ᵢ ℂ) (s : ℝ) : Set ℂ :=
  f '' (Icc 0 s ×ℂ Icc 0 s)

/-- `δ(𝔓, S) = Σ_{P ∈ 𝔓, P ⊆ S} area(P) / r(S)²` for the square `S = square f s`. -/
noncomputable def windowDensity (𝔓 : Set (Set ℂ)) (f : ℂ ≃ᵢ ℂ) (s : ℝ) : ℝ≥0∞ :=
  (∑' P : {P ∈ 𝔓 | P ⊆ square f s}, volume (P : Set ℂ)) / ENNReal.ofReal (s ^ 2)

/-- The upper density `lim_{r→∞} sup_{r(S) ≥ r} δ(𝔓, S)`. -/
noncomputable def upperDensity (𝔓 : Set (Set ℂ)) : ℝ≥0∞ :=
  ⨅ r : ℝ, ⨆ (f : ℂ ≃ᵢ ℂ) (s : ℝ) (_ : r ≤ s) (_ : 0 < s), windowDensity 𝔓 f s

/-- A packing is saturated if no further unit pentagon can be added to it. -/
def IsSaturated (𝔓 : Set (Set ℂ)) : Prop :=
  ∀ Q, IsUnitPentagon Q → ∃ P ∈ 𝔓, (interior P ∩ interior Q).Nonempty

/-- A packing is periodic if it is invariant under translation by two linearly
independent vectors.

TODO(guide): the first version had an implication from `P ∈ 𝔓` instead of the equivalences. With
it, the part of the ice-ray in a quarter of the plane is periodic and has the same upper density,
so the uniqueness statement in `IceRay.lean` would be false. -/
def IsPeriodic (𝔓 : Set (Set ℂ)) : Prop :=
  ∃ u v : ℂ, LinearIndependent ℝ ![u, v] ∧
    ∀ P, ((u + ·) '' P ∈ 𝔓 ↔ P ∈ 𝔓) ∧ ((v + ·) '' P ∈ 𝔓 ↔ P ∈ 𝔓)

/-- The centres of the pentagons of `𝔓`. An isometry carrying `stdPentagon` onto
`P` sends `0` to the centre of `P`, whichever isometry is chosen. -/
def centers (𝔓 : Set (Set ℂ)) : Set ℂ :=
  {c | ∃ P ∈ 𝔓, ∃ f : ℂ ≃ᵢ ℂ, P = f '' stdPentagon ∧ f 0 = c}

end PentagonPacking
