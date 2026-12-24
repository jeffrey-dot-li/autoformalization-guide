/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ComputerResults
public import AutoformalizationGuide.CaseStudy.PentagonPacking.OuterPentagon

/-!
# The calculations in the proof of the dimer theorem, as hypotheses

Section 6 of Hales–Kusner (v010) proves Theorem 6.1 in seven stages. The structure
`DimerComputations` states the calculations which are used there. As in `ComputerResults.lean`,
they are statements about explicit configurations of at most four pentagons.

* `isosceles` (stage 2, `GAIMXAD`) is about a two-parameter family of triangles.
* `dimer_isosceles` (Lemma 5.9, `KUGAKIK`) is about dimer pairs with outside double contact and
  equal edges.
* `squeeze` (Lemma 6.5, `LZMJIZU` and `GJULAOH`) is about triangles with outside double contact.
* `near_gamma` (stages 4 and 6, `DSKKWND` and `LPEYXGH`) is about dimer pairs in which all adjacent
  pentagons touch. This is a four-parameter family. The curve `Γ` of stage 5 is defined here, and
  stage 7 is the lemma `gammaArea_add`.

The reduction to these cases is proved in `DimerMinimum.lean`.

TODO(guide): in the first version of `near_gamma` the second alternative only gave the areas of the
two triangles. This was enough for the density bound, but the areas do not determine the pentagons,
so uniqueness did not follow. The hypothesis now says that the pair is a point of `Γ` up to an
isometry (`PTriangle.IsGammaPair`), as in the paper.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle Set Complex

/-- The pentagon `i` of `T` touches the other two pentagons (outside double contact). -/
def PTriangle.OuterContact (T : PTriangle) (i : Fin 3) : Prop :=
  Touch (T.P (i + 1)) (T.P i) ∧ Touch (T.P (i + 2)) (T.P i)

/-! ### The curve `Γ` -/

/-- The centre of the shared pentagon `C` on the curve `Γ` (stage 5). The four pentagons of the
ice-ray dimer are translated along their edges of contact, with parameter `t`. The other shared
pentagon `A` is centred at the origin. The ice-ray dimer is the point `t = 0`. See
`figures/gamma-curve.png`. -/
noncomputable def gammaC (t : ℝ) : ℂ := ⟨1 + kappa, t⟩

/-- The centre of the outer pentagon `B` above `AC` on the curve `Γ`. -/
noncomputable def gammaB (t : ℝ) : ℂ :=
  ⟨2 * kappa ^ 2 - sigma ^ 2 - sigma * t, 3 * kappa * sigma + kappa * t⟩

/-- The centre of the outer pentagon `D` below `AC` on the curve `Γ`. -/
noncomputable def gammaD (t : ℝ) : ℂ :=
  ⟨2 * kappa ^ 2 - sigma ^ 2 + sigma * t, -(3 * kappa * sigma) + kappa * t⟩

/-- The area of the triangle `ACB` on the curve `Γ`. -/
noncomputable def gammaAreaB (t : ℝ) : ℝ := cross 0 (gammaC t) (gammaB t) / 2

/-- The area of the triangle `ADC` on the curve `Γ`. -/
noncomputable def gammaAreaD (t : ℝ) : ℝ := cross 0 (gammaD t) (gammaC t) / 2

lemma gammaAreaB_zero : gammaAreaB 0 = acrit := by
  simp [gammaAreaB, gammaB, gammaC, cross, acrit]; ring

lemma gammaAreaD_zero : gammaAreaD 0 = acrit := by
  simp [gammaAreaD, gammaD, gammaC, cross, acrit]; ring

/-- Stage 7: the area on the curve `Γ`. -/
lemma gammaArea_add (t : ℝ) : gammaAreaB t + gammaAreaD t = 2 * acrit + sigma * t ^ 2 := by
  simp [gammaAreaB, gammaAreaD, gammaB, gammaC, gammaD, cross, acrit]; ring

/-- The half-turn. A pentagon with this rotation has a vertex in the direction of `-1`. -/
noncomputable def halfTurn : Circle := ⟨-1, by simp [Submonoid.unitSphere]⟩

/-- The dimer pair `(T₁, T₀)`, with common edges `i` and `j`, is the point `t` of the curve `Γ`, up
to an isometry of the plane. The shared pentagon `A` has its centre at the origin and points to the
shared pentagon `C`. The outer pentagons `B` and `D` point in the opposite direction. The isometry
may be a reflection, so there is no loss of generality in the choice of `B` for `T₁`. -/
def PTriangle.IsGammaPair (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) (t : ℝ) :
    Prop :=
  ∃ f : ℂ ≃ᵢ ℂ, (T₁.P i).toSet = f '' (Placed.mk (gammaB t) halfTurn).toSet ∧
    (T₀.P j).toSet = f '' (Placed.mk (gammaD t) halfTurn).toSet ∧
    (((T₁.P (i + 1)).toSet = f '' (Placed.mk 0 1).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (Placed.mk (gammaC t) 1).toSet) ∨
      ((T₁.P (i + 1)).toSet = f '' (Placed.mk (gammaC t) 1).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (Placed.mk 0 1).toSet))

/-- An isometry carrying one pentagon onto another one carries centre to centre. -/
lemma Placed.center_eq_of_image {P Q : Placed} {f : ℂ ≃ᵢ ℂ} (h : P.toSet = f '' Q.toSet) :
    P.center = f Q.center := by
  obtain ⟨R, hR, hc⟩ := exists_placed (Q.isometry.trans f)
  have h1 : P.toSet = R.toSet := by
    rw [h, hR, Q.toSet_eq, image_image]; rfl
  rw [Placed.center_eq h1, hc, IsometryEquiv.trans_apply, Q.isometry_apply, mul_zero, add_zero]

/-- The area, in terms of the distances between the centres. -/
lemma PTriangle.area_eq_heron (T : PTriangle) (i : Fin 3) :
    T.area = heron (dist (T.P (i + 1)).center (T.P (i + 2)).center)
      (dist (T.P (i + 2)).center (T.P i).center) (dist (T.P i).center (T.P (i + 1)).center) := by
  have h := T.ccw
  have key : T.area = cross (T.P i).center (T.P (i + 1)).center (T.P (i + 2)).center / 2 ∧
      0 ≤ cross (T.P i).center (T.P (i + 1)).center (T.P (i + 2)).center := by
    unfold PTriangle.area
    fin_cases i
    · exact ⟨rfl, h.le⟩
    · change _ = cross (T.P 1).center (T.P 2).center (T.P 0).center / 2 ∧
        0 ≤ cross (T.P 1).center (T.P 2).center (T.P 0).center
      rw [cross_rotate (T.P 0).center]; exact ⟨rfl, h.le⟩
    · change _ = cross (T.P 2).center (T.P 0).center (T.P 1).center / 2 ∧
        0 ≤ cross (T.P 2).center (T.P 0).center (T.P 1).center
      rw [← cross_rotate (T.P 2).center]; exact ⟨rfl, h.le⟩
  rw [key.1, cross_div_two key.2]

/-- The areas of the triangles of a dimer pair on the curve `Γ`. -/
lemma PTriangle.IsGammaPair.area_eq {T₁ T₀ : PTriangle} {i j : Fin 3} {t : ℝ}
    (h : T₁.IsGammaPair i T₀ j t) (hadj : T₁.Adj i T₀ j) (ht : |t| < 0.01) :
    T₁.area = gammaAreaB t ∧ T₀.area = gammaAreaD t := by
  obtain ⟨f, hB, hD, h⟩ := h
  have hk := kappa_pos
  have hs := sigma_pos
  have ht' := abs_lt.1 ht
  have hks : 0.4 < kappa * sigma := by
    have h1 := sigma_sq
    have h2 := kappa_bounds
    have h3 : 0.5 < sigma := by nlinarith
    nlinarith
  -- The coefficient of `t` lies between `0` and `1`.
  obtain ⟨c, hc⟩ : ∃ c, c = kappa + sigma ^ 2 - kappa ^ 2 := ⟨_, rfl⟩
  have hc' : 0 ≤ c ∧ c ≤ 1 := by
    have := kappa_bounds
    rw [hc, sigma_sq]; constructor <;> nlinarith
  have h1 : 0.4 < kappa * sigma * (1 + kappa) := by nlinarith
  have h2 := mul_nonneg hc'.1 (by linarith : 0 ≤ t + 0.01)
  have h3 := mul_nonneg hc'.1 (by linarith : 0 ≤ 0.01 - t)
  have h4 := mul_nonneg hs.le (sq_nonneg t)
  have hB' : 0 ≤ cross 0 (gammaC t) (gammaB t) := by
    have e : cross 0 (gammaC t) (gammaB t) =
        3 * (kappa * sigma * (1 + kappa)) + c * t + sigma * t ^ 2 := by
      simp only [cross, gammaC, gammaB, zero_re, zero_im, hc]; ring
    rw [e]; linarith
  have hD' : 0 ≤ cross 0 (gammaD t) (gammaC t) := by
    have e : cross 0 (gammaD t) (gammaC t) =
        3 * (kappa * sigma * (1 + kappa)) - c * t + sigma * t ^ 2 := by
      simp only [cross, gammaC, gammaD, zero_re, zero_im, hc]; ring
    rw [e]; linarith
  have cB := Placed.center_eq_of_image hB
  have cD := Placed.center_eq_of_image hD
  rw [T₁.area_eq_heron i, T₀.area_eq_heron j, hadj.1, hadj.2, gammaAreaB, gammaAreaD,
    cross_div_two hB', cross_div_two hD', cB, cD]
  rcases h with ⟨hA, hC⟩ | ⟨hC, hA⟩ <;>
    rw [Placed.center_eq_of_image hA, Placed.center_eq_of_image hC] <;>
    simp only [f.dist_eq] <;> constructor
  · exact heron_rotate _ _ _
  · exact (heron_rotate _ _ _).symm
  · rw [dist_comm (gammaC t) 0, dist_comm 0 (gammaB t), dist_comm (gammaB t) (gammaC t)]
    unfold heron heronSq; ring_nf
  · rw [dist_comm 0 (gammaC t), dist_comm (gammaC t) (gammaD t), dist_comm (gammaD t) 0]
    unfold heron heronSq; ring_nf

/-- The calculations of Section 6 of Hales–Kusner, v010, and Lemma 5.9. -/
structure DimerComputations : Prop where
  /-- Stage 2. There is no subcritical triangle with the following properties. The edges `AB` and
  `AC` have the same length, and `BC` is not longer. An edge of `B` lies on a line with normal `n`
  which separates `A` from `B`, and the midpoint of this edge belongs to `A`. The pentagon `C`
  touches `A` or `B`. The normal `n` does not point to the side of the ray `AB` on which `C`
  lies, so that a translation of `B` along the line towards `C` does not shorten `AB`. -/
  isosceles : ∀ (A B C : Placed) (n : ℂ), NonOverlap A B → NonOverlap A C → NonOverlap B C →
    LockedBy n A B → (Touch A C ∨ Touch B C) →
    dist A.center B.center = dist A.center C.center →
    dist B.center C.center ≤ dist A.center C.center →
    det (B.center - A.center) n * det (B.center - A.center) (C.center - A.center) ≤ 0 →
    acrit < |cross A.center B.center C.center| / 2
  /-- Lemma 5.9. In a dimer pair with outside double contact on both sides, the shared edge is
  the only longest edge of the subcritical triangle. -/
  dimer_isosceles : ∀ T₁ i T₀ j, IsDimerPair T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    ∀ k, k ≠ i → T₁.len k < T₁.len i
  /-- Lemma 6.5. Let `T` be a nonobtuse triangle of area at most `a_crit + ε_N`, in which the
  pentagon `i` touches the other two. Choose coordinates where the base goes from `(0, 0)` to
  `(ℓ, 0)`, and the pentagon `i` is above it. Then there are lines separating it from the other
  two pentagons, with slopes `-σ_A < 0` and `σ_C > 0`, such that `ℓ < (1/σ_A + 1/σ_C) h`, where
  `h` is the height. With `z` the vector from the first to the second base vertex, and `m`, `n`
  the normals, we have `σ_A = (m · z) / det z m` and `σ_C = -(n · z) / det z n`. -/
  squeeze : ∀ (T : PTriangle) i, ¬ T.IsObtuse → T.area ≤ acrit + epsN → T.OuterContact i →
    ∃ m n : ℂ, Sep m (T.P (i + 1)) (T.P i) ∧ Sep n (T.P (i + 2)) (T.P i) ∧
      ∀ z, z = (T.P (i + 2)).center - (T.P (i + 1)).center →
        0 < dot m z ∧ 0 < det z m ∧ dot n z < 0 ∧ 0 < det z n ∧
        T.len i ^ 2 < (det z m / dot m z + det z n / (-dot n z)) * (2 * T.area)
  /-- Stages 4 and 6. Let all adjacent pentagons of a dimer pair touch. By stage 4 the pair is
  close to the ice-ray dimer, and by stage 6 there is a path from it to a point of the curve `Γ`
  with `|t| < 0.01`, along which the area decreases. So the area is greater than the area at this
  point, unless the pair is a point of `Γ`. -/
  near_gamma : ∀ T₁ i T₀ j, IsDimerPair T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    Touch (T₁.P (i + 1)) (T₁.P (i + 2)) → ∃ t : ℝ, |t| < 0.01 ∧
      (gammaAreaB t + gammaAreaD t < T₁.area + T₀.area ∨ IsGammaPair T₁ i T₀ j t)

/-- Stages 4 to 7. If in a dimer pair all adjacent pentagons touch, then it is the ice-ray dimer. -/
lemma DimerComputations.triple (K : DimerComputations) (T₁ i T₀ j) (h : IsDimerPair T₁ i T₀ j)
    (h1 : T₁.OuterContact i) (h0 : T₀.OuterContact j)
    (h2 : Touch (T₁.P (i + 1)) (T₁.P (i + 2))) : T₁.IsGammaPair i T₀ j 0 := by
  have hs := sigma_pos
  have htot := h.2.2.2.2.2
  obtain ⟨t, hlt, ht | hG⟩ := K.near_gamma _ _ _ _ h h1 h0 h2
  · rw [gammaArea_add] at ht
    nlinarith [mul_nonneg hs.le (sq_nonneg t)]
  · obtain ⟨ht, ht'⟩ := hG.area_eq h.2.2.1.1 hlt
    rw [ht, ht', gammaArea_add] at htot
    have h3 : t ^ 2 = 0 := by nlinarith [sq_nonneg t]
    rw [pow_eq_zero_iff two_ne_zero] at h3
    rwa [h3] at hG

/-- The triangles of the ice-ray dimer have area `a_crit`. -/
lemma PTriangle.IsGammaPair.area_eq_acrit {T₁ T₀ : PTriangle} {i j : Fin 3}
    (h : T₁.IsGammaPair i T₀ j 0) (hadj : T₁.Adj i T₀ j) : T₁.area = acrit ∧ T₀.area = acrit := by
  rw [← gammaAreaB_zero]
  nth_rw 2 [gammaAreaB_zero]
  rw [← gammaAreaD_zero]
  exact h.area_eq hadj (by norm_num)

end PentagonPacking
