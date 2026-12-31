/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayArea

/-!
# Pairs close to the ice-ray dimer

* `eq_gammaB`, `eq_gammaD`: if the rotations are those of the curve `Γ`, then the contacts determine
  the outer pentagons.
* `PTriangle.IsNearIceRay.isGammaPair`: a pair close to the ice-ray dimer, with outside double
  contact and total area at most `2 a_crit`, is the ice-ray dimer. The bounds for the two triangles
  (`gammaAreaB_add_le`, `gammaAreaD_add_le`) leave no room, so all parameters are zero.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-- If the pentagons touch, then the distance in the direction of a normal is at most `2 κ`. -/
lemma dot_le_of_touch {z b : ℂ} (h : Touch ⟨z, 1⟩ (nearB b 0)) (j : Fin 5) :
    dot (unitAt (edgeAngle j)) (b - z) ≤ 2 * kappa := by
  have hc (k : Fin 5) : Real.cos (2 * Real.pi * (k : ℕ) / 5 - edgeAngle j) ≤ kappa := by
    obtain ⟨m, q, hm⟩ := exists_fin_five ((j : ℕ) + 4 * (k : ℕ))
    have hm' : ((j : ℕ) : ℝ) + 4 * (k : ℕ) = (m : ℕ) + 5 * q := by exact_mod_cast hm
    rw [← Real.cos_neg, cos_eq_of_add (y := edgeAngle m) (q - (k : ℕ)) (by
      rw [edgeAngle, edgeAngle]; push_cast; linear_combination 2 * Real.pi / 5 * hm')]
    obtain ⟨⟨c0, -⟩, ⟨c1, -⟩, ⟨c2, -⟩, ⟨c3, -⟩, ⟨c4, -⟩⟩ := cos_sin_edgeAngle
    have := kappa_bounds
    fin_cases m
    exacts [c0.le, c1.le.trans (by linarith), c2.le.trans (by linarith),
      c3.le.trans (by linarith), c4.le]
  have e : (⟨z, 1⟩ : Placed) = atAngle z 0 := by rw [atAngle, Circle.exp_zero]
  rw [e, nearB_eq] at h
  obtain ⟨p, h1, h2⟩ := h
  have k1 : dot (unitAt (edgeAngle j)) p ≤ dot (unitAt (edgeAngle j)) z + kappa :=
    Placed.dot_le (fun k ↦ by
      rw [dot_vert_atAngle, zero_add]; linarith [hc k]) h1
  have k2 : dot (unitAt (edgeAngle j)) b - kappa ≤ dot (unitAt (edgeAngle j)) p :=
    Placed.le_dot (fun k ↦ by
      rw [dot_vert_atAngle, show Real.pi + 0 + 2 * Real.pi * (k : ℕ) / 5 - edgeAngle j =
        2 * Real.pi * (k : ℕ) / 5 - edgeAngle j + Real.pi by ring, Real.cos_add_pi]
      linarith [hc k]) h2
  rw [dot_sub]; linarith

lemma nearC_zero (t : ℝ) : nearC t 0 0 = ⟨gammaC t, 1⟩ := by
  refine Placed.ext (Complex.ext ?_ ?_) (by simp [nearC])
  · rw [nearC_re]; simp [gammaC]
  · rw [nearC_im]; simp [gammaC]

lemma nearB_zero (b : ℂ) : nearB b 0 = ⟨b, halfTurn⟩ := by simp [nearB]

/-- If the rotations are those of the curve `Γ`, then the contacts determine the centre of `B`. -/
lemma eq_gammaB {t : ℝ} {b : ℂ} (ht : |t| ≤ nearShift) (hb : ‖b - gammaB t‖ ≤ 1 / 3)
    (hA : NonOverlap (Placed.mk 0 1) (nearB b 0)) (hC : NonOverlap (nearC t 0 0) (nearB b 0))
    (tA : Touch (Placed.mk 0 1) (nearB b 0)) (tC : Touch (nearC t 0 0) (nearB b 0)) :
    b = gammaB t := by
  have ht' : |t| ≤ 0.08 := ht.trans (by rw [nearShift]; norm_num)
  have h0 : |(0 : ℝ)| ≤ 0.1 := by norm_num
  have g0 : gapOf 0 = 2 * kappa := by rw [gapOf, Real.cos_zero, Real.sin_zero, abs_zero]; ring
  obtain ⟨a, ha, h1⟩ := exists_lineA ht' h0 hb hA
  obtain ⟨e, he, h2⟩ := exists_lineC ht' (by norm_num) le_rfl (by norm_num) h0 hb hC
  rw [or_self_iff.1 ha, add_zero, g0] at h1
  rw [or_self_iff.1 he, add_zero, sub_zero, g0] at h2
  have e0 : edgeAngle 0 = Real.pi / 5 := by simp [edgeAngle]
  have e1 : edgeAngle 1 = 3 * Real.pi / 5 := by
    rw [edgeAngle, show ((1 : Fin 5) : ℕ) = 1 from rfl]; push_cast; ring
  rw [nearC_zero] at tC h2
  have h3 := dot_le_of_touch tA 0
  have h4 := dot_le_of_touch tC 1
  rw [e0, sub_zero] at h3
  rw [e1] at h4
  replace h1 := le_antisymm h3 h1
  replace h2 := le_antisymm h4 h2
  rw [dot_unitAt] at h1 h2
  rw [cos_three_pi_div_five, sin_three_pi_div_five, sub_re, sub_im] at h2
  change kappa * b.re + sigma * b.im = 2 * kappa at h1
  change (1 / 2 - kappa) * (b.re - (1 + kappa)) + 2 * kappa * sigma * (b.im - t) =
    2 * kappa at h2
  have hk := kappa_pos
  have hs := sigma_pos
  have hre : b.re = (gammaB t).re := by
    refine mul_left_cancel₀ (mul_pos two_pos hk).ne' ?_
    simp only [gammaB]
    linear_combination 2 * kappa * h1 - h2 + (1 / 2 - 3 / 2 * kappa - b.re / 2) * four_kappa_sq +
      2 * kappa * sigma_sq
  refine Complex.ext hre (mul_left_cancel₀ hs.ne' ?_)
  rw [hre] at h1
  simp only [gammaB] at h1 ⊢
  linear_combination h1 - 2 * kappa * sigma_sq

/-- The same for `D`, by reflection. -/
lemma eq_gammaD {t : ℝ} {d : ℂ} (ht : |t| ≤ nearShift) (hd : ‖d - gammaD t‖ ≤ 1 / 3)
    (hA : NonOverlap (Placed.mk 0 1) (nearB d 0)) (hC : NonOverlap (nearC t 0 0) (nearB d 0))
    (tA : Touch (Placed.mk 0 1) (nearB d 0)) (tC : Touch (nearC t 0 0) (nearB d 0)) :
    d = gammaD t := by
  have e0 : (Placed.mk 0 1).mirror = Placed.mk 0 1 := by simp [Placed.mirror]
  have mC : (nearC t 0 0).mirror = nearC (-t) 0 0 := by rw [mirror_nearC, neg_zero]
  have mB : (nearB d 0).mirror = nearB ((starRingEnd ℂ) d) 0 := by rw [mirror_nearB, neg_zero]
  have key := eq_gammaB (t := -t) (b := (starRingEnd ℂ) d) (by rwa [abs_neg])
    (by rwa [← conj_gammaD, ← map_sub, Complex.norm_conj])
    (mB ▸ e0 ▸ hA.mirror) (mB ▸ mC ▸ hC.mirror) (mB ▸ e0 ▸ tA.mirror) (mB ▸ mC ▸ tC.mirror)
  rw [← conj_gammaD] at key
  exact (starRingEnd ℂ).injective key

/-- The area of a triangle, from the image under an isometry. The shared pentagons may be
exchanged. -/
lemma PTriangle.area_eq_of_image {T : PTriangle} {i : Fin 3} {f : ℂ ≃ᵢ ℂ} {A B C : Placed}
    (hB : (T.P i).toSet = f '' B.toSet)
    (h : ((T.P (i + 1)).toSet = f '' A.toSet ∧ (T.P (i + 2)).toSet = f '' C.toSet) ∨
      ((T.P (i + 1)).toSet = f '' C.toSet ∧ (T.P (i + 2)).toSet = f '' A.toSet))
    (hc : 0 ≤ cross A.center C.center B.center) :
    T.area = cross A.center C.center B.center / 2 := by
  rw [T.area_eq_heron i, cross_div_two hc, Placed.center_eq_of_image hB]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [Placed.center_eq_of_image h1, Placed.center_eq_of_image h2] <;> simp only [f.dist_eq]
  · rw [heron_rotate]
  · rw [dist_comm C.center A.center, dist_comm A.center B.center, dist_comm B.center C.center,
      heron_swap, heron_rotate, heron_rotate]

/-- If a pair close to the ice-ray dimer has total area at most `2 a_crit` and outside double
contact on both sides, then it is the ice-ray dimer. -/
theorem PTriangle.IsNearIceRay.isGammaPair {T₁ T₀ : PTriangle} {i j : Fin 3}
    (h : T₁.IsNearIceRay i T₀ j) (hadj : T₁.Adj i T₀ j) (h1 : T₁.OuterContact i)
    (h0 : T₀.OuterContact j) (htot : T₁.area + T₀.area ≤ 2 * acrit) : T₁.IsGammaPair i T₀ j 0 := by
  obtain ⟨f, t, δ, g, ω, ω', b, d, ht, hδ, hg, hg', hω, hω', hb, hd, sB, sD, hS⟩ := h
  obtain ⟨a1, a2⟩ := hadj
  -- The pentagons of both triangles in the coordinates of `IsNearIceRay`.
  have n1 : ∀ k l, k ≠ l → NonOverlap (T₁.P k) (T₁.P l) := fun k l h ↦ T₁.disjoint_interior h
  have n0 : ∀ k l, k ≠ l → NonOverlap (T₀.P k) (T₀.P l) := fun k l h ↦ T₀.disjoint_interior h
  obtain ⟨-, -, -, -, -, i1, i2⟩ := fin_three_add i
  obtain ⟨-, -, -, -, -, j1, j2⟩ := fin_three_add j
  have hS' : ((T₀.P (j + 1)).toSet = f '' (Placed.mk 0 1).toSet ∧
        (T₀.P (j + 2)).toSet = f '' (nearC t δ g).toSet) ∨
      ((T₀.P (j + 1)).toSet = f '' (nearC t δ g).toSet ∧
        (T₀.P (j + 2)).toSet = f '' (Placed.mk 0 1).toSet) := by
    rw [a1, a2]; exact hS.symm.imp And.symm And.symm
  have key {T : PTriangle} {k : Fin 3} {b : ℂ} {ω : ℝ}
      (n1 : NonOverlap (T.P (k + 1)) (T.P k)) (n2 : NonOverlap (T.P (k + 2)) (T.P k))
      (hc : T.OuterContact k) (sB : (T.P k).toSet = f '' (nearB b ω).toSet)
      (hS : ((T.P (k + 1)).toSet = f '' (Placed.mk 0 1).toSet ∧
          (T.P (k + 2)).toSet = f '' (nearC t δ g).toSet) ∨
        ((T.P (k + 1)).toSet = f '' (nearC t δ g).toSet ∧
          (T.P (k + 2)).toSet = f '' (Placed.mk 0 1).toSet)) :
      (NonOverlap (Placed.mk 0 1) (nearB b ω) ∧ NonOverlap (nearC t δ g) (nearB b ω)) ∧
        Touch (Placed.mk 0 1) (nearB b ω) ∧ Touch (nearC t δ g) (nearB b ω) := by
    rcases hS with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exact ⟨⟨nonOverlap_of_image s1 sB n1, nonOverlap_of_image s2 sB n2⟩,
        touch_of_image s1 sB hc.1, touch_of_image s2 sB hc.2⟩
    · exact ⟨⟨nonOverlap_of_image s2 sB n2, nonOverlap_of_image s1 sB n1⟩,
        touch_of_image s2 sB hc.2, touch_of_image s1 sB hc.1⟩
  obtain ⟨⟨nAB, nCB⟩, tAB, tCB⟩ := key (n1 _ _ i1) (n1 _ _ i2) h1 sB hS
  obtain ⟨⟨nAD, nCD⟩, tAD, tCD⟩ := key (n0 _ _ j1) (n0 _ _ j2) h0 sD hS'
  -- The two bounds for the areas.
  have hB := gammaAreaB_add_le ht hδ hg hg' hω hb nAB nCB
  have hD := gammaAreaD_add_le ht hδ hg hg' hω' hd nAD nCD
  have p0 := abs_nonneg δ
  have p1 := abs_nonneg ω
  have p2 := abs_nonneg ω'
  have hs := sigma_pos
  have hδ' := abs_le.1 (hδ.trans (show nearRadius ≤ 0.05 by rw [nearRadius]; norm_num))
  have ht' : |t| ≤ 0.08 := ht.trans (by rw [nearShift]; norm_num)
  have pos (s : ℝ) (hs : |s| ≤ 0.08) : 1 ≤ gammaAreaB s := by
    have h := abs_le.1 (coef_bounds hs).2.2.2.2.1
    have := abs_le.1 hs
    nlinarith [sq_nonneg s]
  have eD : gammaAreaD t = gammaAreaB (-t) := by
    simp only [gammaAreaB, gammaAreaD, gammaB, gammaC, gammaD, cross, zero_re, zero_im]; ring
  have pB := pos t ht'
  have pD := pos (-t) (by rwa [abs_neg])
  have cB : cross (Placed.mk 0 1).center (nearC t δ g).center (nearB b ω).center / 2 = T₁.area :=
    (area_eq_of_image sB hS (by change 0 ≤ cross 0 (nearC t δ g).center b; linarith)).symm
  have cD : cross (nearC t δ g).center (Placed.mk 0 1).center (nearB d ω').center / 2 =
      T₀.area := by
    refine (area_eq_of_image sD hS'.symm ?_).symm
    rw [← cross_rotate]; change 0 ≤ cross 0 d (nearC t δ g).center; linarith
  rw [← cross_rotate] at cD
  change cross 0 (nearC t δ g).center b / 2 = _ at cB
  change cross 0 d (nearC t δ g).center / 2 = _ at cD
  have hsum := gammaArea_add t
  have q := mul_nonneg hs.le (sq_nonneg t)
  -- There is no room, so all parameters are zero.
  have zt : t = 0 := by
    have : sigma * t ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hs.ne')
  have zδ : δ = 0 := abs_eq_zero.1 (by linarith)
  have zω : ω = 0 := abs_eq_zero.1 (by linarith)
  have zω' : ω' = 0 := abs_eq_zero.1 (by linarith)
  have zg : g = 0 := by linarith
  subst zt zδ zω zω' zg
  have eb := eq_gammaB ht hb nAB nCB tAB tCB
  have ed := eq_gammaD ht hd nAD nCD tAD tCD
  rw [nearB_zero, eb] at sB
  rw [nearB_zero, ed] at sD
  rw [nearC_zero] at hS
  exact ⟨f, sB, sD, hS⟩

end PentagonPacking
