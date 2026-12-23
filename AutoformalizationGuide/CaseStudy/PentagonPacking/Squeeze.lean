/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerTheorem

/-!
# The squeezing motion

The squeezing motion of Lemma 6.5 of Hales–Kusner (v010), for one triangle whose outer pentagon `B`
has double contact. The pentagons `A` and `C` are translated towards each other, and `B` is
translated such that no overlap occurs with `A` or `C`. The area decreases. The statements give
the motion for all small times `t > 0`, so that the motions of adjacent triangles can be combined.

* `Apex.exists_squeeze`: `A` is at rest.
* `Apex.exists_squeeze'`: `C` is at rest.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

namespace Apex

variable {A B C : Placed}

/-- `C` moves towards `A`. -/
lemma exists_squeeze (K : DimerComputations) (h : Apex 1 A B C)
    (ha : cross A.center C.center B.center ≤ 2 * (acrit + epsN)) (t1 : Touch A B)
    (t2 : Touch C B) (pA : 0 < dot (B.center - A.center) (C.center - A.center))
    (pB : 0 < dot (A.center - B.center) (C.center - B.center))
    (pC : 0 < dot (A.center - C.center) (B.center - C.center)) :
    ∃ w : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (NonOverlap A (C.shift ((t : ℂ) * -(C.center - A.center))) →
        Apex 1 A (B.shift ((t : ℂ) * w)) (C.shift ((t : ℂ) * -(C.center - A.center)))) ∧
      cross A.center (C.shift ((t : ℂ) * -(C.center - A.center))).center
        (B.shift ((t : ℂ) * w)).center < cross A.center C.center B.center := by
  obtain ⟨m, n, w, hm, hn, a1, a2, a3, a4⟩ := h.exists_velocity K ha t1 t2
  set z := C.center - A.center with hz
  refine ⟨w, ?_⟩
  have e1 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (B.center + t * w - A.center) (C.center + t * -z - A.center)) (by fun_prop)
    (by simpa using pA)
  have e2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center - (B.center + t * w)) (C.center + t * -z - (B.center + t * w))) (by fun_prop)
    (by simpa using pB)
  have e3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center - (C.center + t * -z)) (B.center + t * w - (C.center + t * -z))) (by fun_prop)
    (by simpa using pC)
  have e4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [e1, e2, e3, e4, self_mem_nhdsWithin] with t c1 c2 c3 ht1 ht0
  have ht0 : 0 < t := ht0
  have f1 : cross A.center (C.center + t * -z) (B.center + t * w) =
      (1 - t) * (cross A.center C.center B.center + t * det z w) := by
    rw [hz]; simp [cross, det]; ring
  have p1 := h.pos
  rw [one_mul] at p1
  have h1t := sub_pos.2 ht1
  have hdot (k v : ℂ) (hv : 0 ≤ dot k v) : 0 ≤ dot k ((t : ℂ) * v) := by
    rw [dot_smul]; exact mul_nonneg ht0.le hv
  constructor
  · intro nAC
    have nAB : NonOverlap A (B.shift (t * w)) := by
      have := hm.shift (v := 0) (w := t * w) (by rw [sub_zero]; exact hdot _ _ a1)
      rw [Placed.shift_zero] at this; exact this.nonOverlap
    have nCB : NonOverlap (C.shift (t * -z)) (B.shift (t * w)) :=
      (hn.shift (v := t * -z) (w := t * w) (by
        rw [show (t : ℂ) * w - t * -z = t * (w + z) by ring]; exact hdot _ _ a2)).nonOverlap
    refine ⟨.inl rfl, nAB, nCB.symm, nAC, ?_, c1.le, c2.le, c3.le⟩
    simp only [Placed.shift_center]
    rw [one_mul, f1]; positivity
  · simp only [Placed.shift_center]
    rw [f1]
    nlinarith [mul_pos ht0 (sub_pos.2 a4), mul_pos (mul_pos ht0 ht0) a3]

lemma nonOverlap_shift {P Q : Placed} (h : NonOverlap P Q) (v : ℂ) :
    NonOverlap (P.shift v) (Q.shift v) := by
  obtain ⟨n, hn⟩ := nonOverlap_iff.1 h
  exact (hn.shift (v := v) (w := v) (by simp [dot])).nonOverlap

lemma shift {s : ℝ} (h : Apex s A B C) (v : ℂ) :
    Apex s (A.shift v) (B.shift v) (C.shift v) := by
  have e (z w : ℂ) : z + v - (w + v) = z - w := by ring
  refine ⟨h.sign, nonOverlap_shift h.nAB v, nonOverlap_shift h.nBC v, nonOverlap_shift h.nAC v,
    ?_, ?_, ?_, ?_⟩ <;> simp only [Placed.shift_center, cross_eq_det, e]
  · rw [← cross_eq_det]; exact h.pos
  · exact h.angA
  · exact h.angB
  · exact h.angC

lemma shift_shift (P : Placed) (v w : ℂ) : (P.shift v).shift w = P.shift (v + w) := by
  simp [Placed.shift, add_assoc]

/-- `A` moves towards `C`. -/
lemma exists_squeeze' (K : DimerComputations) (h : Apex 1 A B C)
    (ha : cross A.center C.center B.center ≤ 2 * (acrit + epsN)) (t1 : Touch A B)
    (t2 : Touch C B) (pA : 0 < dot (B.center - A.center) (C.center - A.center))
    (pB : 0 < dot (A.center - B.center) (C.center - B.center))
    (pC : 0 < dot (A.center - C.center) (B.center - C.center)) :
    ∃ w : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (NonOverlap (A.shift ((t : ℂ) * (C.center - A.center))) C →
        Apex 1 (A.shift ((t : ℂ) * (C.center - A.center))) (B.shift ((t : ℂ) * w)) C) ∧
      cross (A.shift ((t : ℂ) * (C.center - A.center))).center C.center
        (B.shift ((t : ℂ) * w)).center < cross A.center C.center B.center := by
  obtain ⟨w, hw⟩ := h.exists_squeeze K ha t1 t2 pA pB pC
  set z := C.center - A.center
  refine ⟨w + z, hw.mono fun t ⟨b1, b2⟩ ↦ ?_⟩
  -- Translate everything by `t z`.
  have eC : (C.shift ((t : ℂ) * -z)).shift (t * z) = C := by
    rw [shift_shift, mul_neg, neg_add_cancel, Placed.shift_zero]
  have eB : (B.shift ((t : ℂ) * w)).shift (t * z) = B.shift (t * (w + z)) := by
    rw [shift_shift, mul_add]
  constructor
  · intro hn
    have hA : (A.shift ((t : ℂ) * z)).shift (t * -z) = A := by
      rw [shift_shift, mul_neg, add_neg_cancel, Placed.shift_zero]
    have := nonOverlap_shift hn (t * -z)
    rw [hA] at this
    have := (b1 this).shift (t * z)
    rwa [eC, eB] at this
  · refine lt_of_eq_of_lt ?_ b2
    simp only [Placed.shift_center, cross_eq_det]
    congr 1 <;> ring

end Apex

end PentagonPacking
