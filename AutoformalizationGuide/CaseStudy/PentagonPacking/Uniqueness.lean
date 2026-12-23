/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Excess
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Rigidity

/-!
# Uniqueness of the pentagonal ice-ray

The second sentence of Theorem 1.1 of Hales–Kusner (v010), assuming the calculations: a periodic
packing with the density of the ice-ray is congruent to the ice-ray (`iceRayUniqueness`).

The proof has four steps.

1. The packing is saturated (`isSaturated_of_optimal`).
2. There are arbitrarily large discs in which all Delaunay triangles belong to dimer pairs
   (`exists_good_disc`).
3. By Theorem 6.1 a dimer pair is the ice-ray dimer (`inDimer_of_isDimerPair`), and such dimers
   fit together only as in the ice-ray (`exists_local_iceRay`).
4. A periodic packing which contains large pieces of ice-rays is an ice-ray (`eq_image_iceRay`).
-/

@[expose] public section

namespace PentagonPacking

open Set Complex

/-- The orientation of a triangle in the position of a dimer. -/
lemma cross_frame (c ρ x y z : ℂ) : cross (c + ρ * x) (c + ρ * y) (c + ρ * z) =
    normSq ρ * cross x y z := by
  simp only [cross, normSq_apply, add_re, add_im, mul_re, mul_im]; ring

lemma gamma_zero : gammaB 0 = sideB ∧ gammaC 0 = sideC ∧ gammaD 0 = sideD := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [gammaB, gammaC, gammaD, sideB, sideC, sideD]

lemma conj_side : (starRingEnd ℂ) sideB = sideD ∧ (starRingEnd ℂ) sideC = sideC ∧
    (starRingEnd ℂ) sideD = sideB := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [sideB, sideC, sideD]

lemma halfTurn_pow : (halfTurn : ℂ) ^ 5 = -1 := by
  change (-1 : ℂ) ^ 5 = -1; norm_num

variable {X : Set ℂ} {D : DelaunayTriangulation X} {q : ℂ → ℂ}

/-- A dimer, from its two triangles and the orientations of its four pentagons. -/
lemma realized_of {c ρ : ℂ} (hρ : ‖ρ‖ = 1) {T S : D.ι} {i j : Fin 3} (hT : IsB D c ρ T i)
    (hS : IsD D c ρ S j) (qA : q c = ρ ^ 5) (qC : q (c + ρ * sideC) = ρ ^ 5)
    (qB : q (c + ρ * sideB) = -ρ ^ 5) (qD : q (c + ρ * sideD) = -ρ ^ 5) : Realized D q c ρ := by
  have qA' : q (c + ρ * 0) = ρ ^ 5 := by rwa [mul_zero, add_zero]
  refine ⟨⟨hρ, fun n ↦ ?_, fun n ↦ ?_⟩, ⟨T, i, hT⟩, S, j, hS⟩
  · fin_cases n
    · exact qB.trans (by simp [edgeSign])
    · exact qC.trans (by simp [edgeSign])
    · exact qD.trans (by simp [edgeSign])
    · exact qA'.trans (by simp [edgeSign])
  · fin_cases n
    · exact qA'.trans (by simp [edgeSign])
    · exact qB.trans (by simp [edgeSign])
    · exact qC.trans (by simp [edgeSign])
    · exact qD.trans (by simp [edgeSign])

/-- By Theorem 6.1, the triangles of a dimer pair belong to an ice-ray dimer. -/
lemma inDimer_of_isDimerPair (H : ComputerResults) (K : DimerComputations) {𝔓 : Set (Set ℂ)}
    (h𝔓 : IsPentagonPacking 𝔓) (D : DelaunayTriangulation (centers 𝔓)) {pent : ℂ → Placed}
    (hp1 : ∀ c ∈ centers 𝔓, (pent c).toSet ∈ 𝔓) (hp2 : ∀ c ∈ centers 𝔓, (pent c).center = c)
    {T S : D.ι} (h : D.toTriangleData.IsDimerPair T S) :
    InDimer D (fun x ↦ ((pent x).rot : ℂ) ^ 5) T := by
  rw [← D.toTriangleData_eq (pent := pent)] at h
  obtain ⟨f, hB, hD, hAC⟩ :=
    isGammaPair_of_isDimerPair H K (toPTriangle_isDimerPair h𝔓 D hp1 hp2 h)
  set i := D.long T
  set j := (D.toEdgeData pent).slot T
  have hnb : D.nb T i = S := h.2.2.1
  have hj : D.ret T i = j := rfl
  have a1 := D.pt_nb_left T i
  have a2 := D.pt_nb_right T i
  rw [hnb, hj] at a1 a2
  have hcr := D.cross_pos T i
  have ctr (R : D.ι) (k : Fin 3) : (pent (D.pt R k)).center = D.pt R k := hp2 _ (D.pt_mem R k)
  obtain ⟨g1, g2, g3⟩ := gamma_zero
  obtain ⟨k1, k2, k3⟩ := conj_side
  change (pent (D.pt T i)).toSet = _ at hB
  change (pent (D.pt S j)).toSet = _ at hD
  change ((pent (D.pt T (i + 1))).toSet = _ ∧ (pent (D.pt T (i + 2))).toSet = _) ∨
    ((pent (D.pt T (i + 1))).toSet = _ ∧ (pent (D.pt T (i + 2))).toSet = _) at hAC
  rw [g1] at hB
  rw [g3] at hD
  rw [g2] at hAC
  have hkσ := three_kappa_sigma_bounds.1
  have hκ := kappa_pos
  obtain ⟨u, hf | hf⟩ := exists_form f
  · -- A rotation: `T` is the triangle `BAC`.
    have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    obtain ⟨cB, oB⟩ := orientation_of_rotation hf hB
    obtain ⟨cD, oD⟩ := orientation_of_rotation hf hD
    rw [ctr, hf] at cB cD
    change _ = _ * (halfTurn : ℂ) ^ 5 at oB oD
    rw [halfTurn_pow, mul_neg_one] at oB oD
    rcases hAC with ⟨hA, hC⟩ | ⟨hC, hA⟩
    all_goals
      obtain ⟨cA, oA⟩ := orientation_of_rotation hf hA
      obtain ⟨cC, oC⟩ := orientation_of_rotation hf hC
      rw [ctr, hf] at cA cC
      change _ = _ * ((1 : Circle) : ℂ) ^ 5 at oA oC
      rw [Circle.coe_one, one_pow, mul_one] at oA oC
      change _ = f 0 + u * 0 at cA
      change _ = f 0 + u * sideC at cC
    · rw [mul_zero, add_zero] at cA
      have hT : IsB D (f 0) u T i := ⟨cB, cA, cC⟩
      have hS : IsD D (f 0) u S j := ⟨cD, a1.trans cC, a2.trans cA⟩
      refine ⟨f 0, u, realized_of hu hT hS ?_ ?_ ?_ ?_, i, .inl hT⟩
      · rw [← cA]; exact oA
      · rw [← cC]; exact oC
      · rw [← cB]; exact oB
      · rw [← cD]; exact oD
    · exfalso
      rw [cB, cC, cA, cross_frame, normSq_eq_norm_sq, hu] at hcr
      simp [cross, sideB, sideC] at hcr
      nlinarith
  · -- A reflection: `T` is the triangle `DCA`.
    have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    obtain ⟨cB, oB⟩ := orientation_of_reflection hf hB
    obtain ⟨cD, oD⟩ := orientation_of_reflection hf hD
    rw [ctr, hf] at cB cD
    change _ = _ * (starRingEnd ℂ) (halfTurn : ℂ) ^ 5 at oB oD
    rw [← map_pow, halfTurn_pow, map_neg, map_one, mul_neg_one] at oB oD
    change _ = f 0 + u * (starRingEnd ℂ) sideB at cB
    change _ = f 0 + u * (starRingEnd ℂ) sideD at cD
    rw [k1] at cB
    rw [k3] at cD
    rcases hAC with ⟨hA, hC⟩ | ⟨hC, hA⟩
    all_goals
      obtain ⟨cA, oA⟩ := orientation_of_reflection hf hA
      obtain ⟨cC, oC⟩ := orientation_of_reflection hf hC
      rw [ctr, hf] at cA cC
      change _ = _ * (starRingEnd ℂ) ((1 : Circle) : ℂ) ^ 5 at oA oC
      rw [Circle.coe_one, map_one, one_pow, mul_one] at oA oC
      change _ = f 0 + u * (starRingEnd ℂ) 0 at cA
      change _ = f 0 + u * (starRingEnd ℂ) sideC at cC
      rw [map_zero (starRingEnd ℂ)] at cA
      rw [k2] at cC
    · exfalso
      rw [cB, cA, cC, cross_frame, normSq_eq_norm_sq, hu] at hcr
      simp [cross, sideD, sideC] at hcr
      nlinarith
    · rw [mul_zero, add_zero] at cA
      have hT : IsD D (f 0) u T i := ⟨cB, cC, cA⟩
      have hS : IsB D (f 0) u S j := ⟨cD, a1.trans cA, a2.trans cC⟩
      refine ⟨f 0, u, realized_of hu hS hT ?_ ?_ ?_ ?_, i, .inr hT⟩
      · rw [← cA]; exact oA
      · rw [← cC]; exact oC
      · rw [← cD]; exact oD
      · rw [← cB]; exact oB

/-- **Theorem 1.1** (second sentence), assuming the calculations. The pentagonal ice-ray is the
unique periodic packing of congruent regular pentagons of density `(5 − √5)/3`, up to congruence. -/
theorem iceRayUniqueness (H : Calculations) : IceRayUniqueness := by
  intro 𝔓 h𝔓 hper hopt
  have hsat := isSaturated_of_optimal H h𝔓 hper hopt
  obtain ⟨D⟩ := exists_delaunayTriangulation h𝔓 hsat
  have hpent (c : ℂ) : ∃ P : Placed, c ∈ centers 𝔓 → P.toSet ∈ 𝔓 ∧ P.center = c := by
    by_cases hc : c ∈ centers 𝔓
    · obtain ⟨P, hP⟩ := mem_centers.1 hc; exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨⟨0, 1⟩, fun h ↦ absurd h hc⟩
  choose pent hpent using hpent
  have hp1 : ∀ c ∈ centers 𝔓, (pent c).toSet ∈ 𝔓 := fun c hc ↦ (hpent c hc).1
  have hp2 : ∀ c ∈ centers 𝔓, (pent c).center = c := fun c hc ↦ (hpent c hc).2
  refine eq_image_iceRay h𝔓 hper fun N ↦ ?_
  obtain ⟨z, hz⟩ := exists_good_disc H h𝔓 hper hopt hsat D hp1 hp2
    (R := max 1 (6 * N + 20)) (by positivity)
  refine exists_local_iceRay (isNice h𝔓 hsat D) hp1 hp2 N (z₀ := z) fun T hT ↦ ?_
  obtain ⟨S, hS⟩ := hz T (hT.trans_le (le_max_right _ _))
  exact inDimer_of_isDimerPair H.computerResults H.toDimerComputations h𝔓 D hp1 hp2 hS

end PentagonPacking
