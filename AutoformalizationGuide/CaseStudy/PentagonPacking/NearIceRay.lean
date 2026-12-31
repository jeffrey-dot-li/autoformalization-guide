/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ContactCoordinates
public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerComputations

/-!
# Pairs of triangles close to the ice-ray dimer

The definitions for the calculation `near_ice_ray`. They are in their own file, because both the
search (`IceRaySearch.lean`), the statements about the neighbourhood (`NearIceRayArea.lean`,
`NearIceRayPair.lean`) and `SeparatedCalculations.lean` use them.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-- The shared pentagon `C`, if `A` has its centre at `0` and points towards `C` with its vertex
`1`. For `g = 0` the pentagons touch, with the coordinates `x = σ + t` and `α = π/5 + δ`, and `g` is
the distance by which `C` is moved away. For `δ = g = 0` this is the pentagon `C` on the
curve `Γ`. -/
noncomputable def nearC (t δ g : ℝ) : Placed :=
  ⟨contactCenter (sigma + t) (Real.pi / 5 + δ) + g, Circle.exp δ⟩

/-- An outer pentagon with centre `b`. For `ω = 0` it has the same rotation as on the curve `Γ`. -/
noncomputable def nearB (b : ℂ) (ω : ℝ) : Placed := ⟨b, halfTurn * Circle.exp ω⟩

/-- The size of the neighbourhood. The paper uses `0.01`. -/
noncomputable def nearRadius : ℝ := 1 / 20

/-- The size of the neighbourhood in the direction of the curve `Γ`. It is larger, because along the
curve the total area grows only by `σ t²`. With `1/20` the search would have to separate areas which
differ by `0.0015`, and now it is `0.0038`. -/
noncomputable def nearShift : ℝ := 2 / 25

/-- The two triangles, with common edges `i` and `j`, are close to the ice-ray dimer, up to an
isometry of the plane. Compare `PTriangle.IsGammaPair`, which is the case `δ = g = ω = ω' = 0` with
`b` and `d` on the curve `Γ`. -/
def PTriangle.IsNearIceRay (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) : Prop :=
  ∃ (f : ℂ ≃ᵢ ℂ) (t δ g ω ω' : ℝ) (b d : ℂ),
    |t| ≤ nearShift ∧ |δ| ≤ nearRadius ∧ 0 ≤ g ∧ g ≤ nearRadius ∧
    |ω| ≤ 2 * nearRadius ∧ |ω'| ≤ 2 * nearRadius ∧
    ‖b - gammaB t‖ ≤ 1 / 3 ∧ ‖d - gammaD t‖ ≤ 1 / 3 ∧
    (T₁.P i).toSet = f '' (nearB b ω).toSet ∧ (T₀.P j).toSet = f '' (nearB d ω').toSet ∧
    (((T₁.P (i + 1)).toSet = f '' (Placed.mk 0 1).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (nearC t δ g).toSet) ∨
      ((T₁.P (i + 1)).toSet = f '' (nearC t δ g).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (Placed.mk 0 1).toSet))

end PentagonPacking
