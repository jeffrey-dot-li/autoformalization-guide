/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.AcuteTriangle
public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerMinimum

/-!
# Translation between `Apex` and `PTriangle`

The motions are stated for three named pentagons `A`, `B`, `C` (`Apex`, `Outer`), and the
calculations for triangles with numbered pentagons (`PTriangle`). This file relates the two.

* `Apex.toPTriangle`, `PTriangle.apex`: the two directions.
* `PTriangle.rotate`: a cyclic change of the numbers.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-- All three pairs of pentagons of `T` touch (triple contact, `3C`). The figure
`figures/triple-contact.png` shows the five types of the paper. -/
def PTriangle.TripleContact (T : PTriangle) : Prop := ∀ i, T.OuterContact i

/-! ### Triangles from three pentagons -/

namespace PTriangle

/-- The same triangle, where the pentagon `0` gets the number `i`. -/
def rotate (T : PTriangle) (i : Fin 3) : PTriangle where
  P k := T.P (k - i)
  ccw := by
    fin_cases i
    · exact T.ccw
    · have := T.ccw
      rw [← cross_rotate] at this
      change 0 < cross (T.P 2).center (T.P 0).center (T.P 1).center
      rw [← cross_rotate]; exact T.ccw
    · change 0 < cross (T.P 1).center (T.P 2).center (T.P 0).center
      rw [cross_rotate]; exact T.ccw
  disjoint_interior := fun _ _ h ↦ T.disjoint_interior fun h' ↦ h (sub_left_injective h')

variable (T : PTriangle) (i : Fin 3)

lemma rotate_P : (T.rotate i).P i = T.P 0 := by
  change T.P (i - i) = _; rw [sub_self]

lemma rotate_P_one : (T.rotate i).P (i + 1) = T.P 1 := by
  change T.P (i + 1 - i) = _; rw [add_sub_cancel_left]

lemma rotate_P_two : (T.rotate i).P (i + 2) = T.P 2 := by
  change T.P (i + 2 - i) = _; rw [add_sub_cancel_left]

lemma rotate_len (k : Fin 3) : (T.rotate i).len k = T.len (k - i) := by
  change dist (T.P (k + 1 - i)).center (T.P (k + 2 - i)).center = _
  rw [add_sub_right_comm, add_sub_right_comm]; rfl

lemma rotate_area : (T.rotate i).area = T.area := by
  rw [area_eq _ i, area_eq _ 0, rotate_P, rotate_P_one, rotate_P_two]; rfl

lemma rotate_isObtuse (h : (T.rotate i).IsObtuse) : T.IsObtuse := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k - i, ?_⟩
  rwa [rotate_len, rotate_len, rotate_len, add_sub_right_comm, add_sub_right_comm] at hk

end PTriangle

/-- The triangle with the pentagons of `Apex`. -/
def Apex.toPTriangle {A B C : Placed} (h : Apex 1 A B C) : PTriangle where
  P := ![B, A, C]
  ccw := by
    have := h.pos
    rw [one_mul] at this
    change 0 < cross B.center A.center C.center
    rwa [← cross_rotate]
  disjoint_interior := by
    have h1 : Disjoint (interior A.toSet) (interior B.toSet) := h.nAB
    have h2 : Disjoint (interior B.toSet) (interior C.toSet) := h.nBC
    have h3 : Disjoint (interior A.toSet) (interior C.toSet) := h.nAC
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

namespace Apex

variable {A B C : Placed} (h : Apex 1 A B C)

lemma toPTriangle_area : h.toPTriangle.area = cross A.center C.center B.center / 2 := by
  change cross B.center A.center C.center / 2 = _
  rw [← cross_rotate]

lemma toPTriangle_nonobtuse : ¬ h.toPTriangle.IsObtuse := by
  rintro ⟨i, hi⟩
  have aA := h.angA
  have aB := h.angB
  have aC := h.angC
  fin_cases i
  · change dist C.center B.center ^ 2 + dist B.center A.center ^ 2 < dist A.center C.center ^ 2
      at hi
    simp only [dist_sq_eq_dot, dot, sub_re, sub_im] at *; linarith
  · change dist B.center A.center ^ 2 + dist A.center C.center ^ 2 < dist C.center B.center ^ 2
      at hi
    simp only [dist_sq_eq_dot, dot, sub_re, sub_im] at *; linarith
  · change dist A.center C.center ^ 2 + dist C.center B.center ^ 2 < dist B.center A.center ^ 2
      at hi
    simp only [dist_sq_eq_dot, dot, sub_re, sub_im] at *; linarith

lemma toPTriangle_tripleContact (h1 : Touch A B) (h2 : Touch C B) (h3 : Touch A C) :
    h.toPTriangle.TripleContact := by
  intro i
  fin_cases i
  · exact ⟨h1, h2⟩
  · exact ⟨h3.symm, h1.symm⟩
  · exact ⟨h2.symm, h3⟩

end Apex

/-- The pentagons of a nonobtuse triangle. -/
lemma PTriangle.apex (T : PTriangle) (i : Fin 3) (ho : ¬ T.IsObtuse) :
    Apex 1 (T.P (i + 1)) (T.P i) (T.P (i + 2)) := by
  have n1 : i + 1 ≠ i := by fin_cases i <;> decide
  have n2 : i ≠ i + 2 := by fin_cases i <;> decide
  have n3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have e1 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have e2 : i + 1 + 2 = i := by rw [add_assoc]; exact add_zero i
  have e3 : i + 2 + 1 = i := by rw [add_assoc]; exact add_zero i
  have e4 : i + 2 + 2 = i + 1 := by rw [add_assoc]; rfl
  have hc := T.area_eq i
  have hp := T.ccw
  unfold PTriangle.area at hc
  unfold PTriangle.IsObtuse at ho
  push Not at ho
  have a1 := ho i
  have a2 := ho (i + 1)
  have a3 := ho (i + 2)
  simp only [PTriangle.len, e1, e2, e3, e4, dist_sq_eq_dot, dot, sub_re, sub_im] at a1 a2 a3
  refine ⟨.inl rfl, T.disjoint_interior n1, T.disjoint_interior n2, T.disjoint_interior n3,
    by linarith, ?_, ?_, ?_⟩ <;> simp only [dot, sub_re, sub_im] <;> linarith

/-- If the angle at `B` is not obtuse and `AC` is a longest edge, then no angle is obtuse. -/
lemma Outer.apex {s : ℝ} {A B C : Placed} (h : Outer s A B C) : Apex s A B C := by
  have h1 := h.leA
  have h2 := h.leC
  have h3 := h.nAB.le_dot
  have h4 := h.nBC.symm.le_dot
  have hk := four_kappa_sq_gt
  refine ⟨h.sign, h.nAB, h.nBC, h.nAC, h.pos, ?_, h.acute, ?_⟩ <;>
    simp only [dot, sub_re, sub_im] at * <;> linarith

end PentagonPacking
