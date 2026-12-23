/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerComputations

/-!
# The dimer theorem, from its calculations

We prove `DimerTheorem`, the area consequence of Theorem 6.1 of Hales–Kusner (v010), assuming
the calculations in `ComputerResults` and `DimerComputations`. We fix the pentagon `A` of a dimer
pair and consider all dimer pairs which contain `A` in the same place. This set is compact, so
there is a pair of least area.

* Stages 1 and 2: in a pair of least area, both outer pentagons touch both shared pentagons.
* Stage 3: the shared pentagons touch each other. Otherwise the squeezing motion decreases the
  area of both triangles.
* The lemma `DimerComputations.triple` shows that a pair of least area has area
  `2 a_crit`. So every dimer pair has this area. Then every dimer pair is a pair of least area,
  and the lemma applies to it, so both triangles have area `a_crit`.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-! ### Bounds -/

namespace Outer

variable {s : ℝ} {A B C : Placed}

lemma four_sq (hs : s = 1 ∨ s = -1) : 4 * (s * cross A.center C.center B.center) ^ 2 =
    heronSq (dot (C.center - A.center) (C.center - A.center))
      (dot (B.center - A.center) (B.center - A.center))
      (dot (B.center - C.center) (B.center - C.center)) := by
  have : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
  rw [mul_pow, this, one_mul]
  unfold cross heronSq dot
  simp only [sub_re, sub_im]; ring

lemma acute' (h : Outer s A B C) : dot (C.center - A.center) (C.center - A.center) ≤
    dot (B.center - A.center) (B.center - A.center) +
      dot (B.center - C.center) (B.center - C.center) := by
  have := h.acute
  simp only [dot, sub_re, sub_im] at this ⊢; linarith

/-- The edges of a nonobtuse subcritical triangle have length at most `2.1` (Lemma 4.6). -/
lemma len_le (h : Outer s A B C) (ha : s * cross A.center C.center B.center ≤ 2 * acrit) :
    dot (C.center - A.center) (C.center - A.center) ≤ 4.41 := by
  by_contra! hL
  have h1 := h.nAB.le_dot
  have h2 := h.nBC.symm.le_dot
  have hk := four_kappa_sq_gt
  have h3 := heronSq_mono hL.le (y₀ := 2.617) (z₀ := 2.617) (by linarith) (by linarith) h.acute'
    (by linarith [h.leA]) (by linarith [h.leC]) (by norm_num) (by norm_num) (by norm_num)
  rw [← four_sq h.sign] at h3
  have h4 : (s * cross A.center C.center B.center) ^ 2 ≤ (2 * acrit) ^ 2 :=
    pow_le_pow_left₀ h.pos.le ha 2
  have h5 := acrit_bounds
  have h6 : heronSq 4.41 2.617 2.617 = 26.71578 := by unfold heronSq; norm_num
  nlinarith

end Outer

/-- The centres of three pentagons which do not overlap are not collinear, if the edge `AC` is
longest and the angle at `B` is not obtuse. -/
lemma cross_pos_of_nonneg {A B C : Placed} (hBC : NonOverlap B C)
    (h0 : 0 ≤ cross A.center C.center B.center) (hAB : NonOverlap A B)
    (hac : 0 ≤ dot (A.center - B.center) (C.center - B.center))
    (hA : dot (B.center - A.center) (B.center - A.center) ≤
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot (B.center - C.center) (B.center - C.center) ≤
      dot (C.center - A.center) (C.center - A.center)) :
    0 < cross A.center C.center B.center := by
  refine h0.lt_of_ne' fun h ↦ ?_
  have h1 := hAB.le_dot
  have h2 := hBC.symm.le_dot
  have hk := four_kappa_sq_gt
  have e1 : cross A.center C.center B.center ^ 2 +
      dot (C.center - A.center) (B.center - A.center) ^ 2 =
      dot (C.center - A.center) (C.center - A.center) *
        dot (B.center - A.center) (B.center - A.center) := by
    unfold cross dot; simp only [sub_re, sub_im]; ring
  have e2 : dot (B.center - C.center) (B.center - C.center) =
      dot (B.center - A.center) (B.center - A.center) + dot (C.center - A.center)
        (C.center - A.center) - 2 * dot (C.center - A.center) (B.center - A.center) := by
    unfold dot; simp only [sub_re, sub_im]; ring
  have e3 : dot (A.center - B.center) (C.center - B.center) =
      dot (B.center - A.center) (B.center - A.center) -
        dot (C.center - A.center) (B.center - A.center) := by
    unfold dot; simp only [sub_re, sub_im]; ring
  rw [h] at e1
  rw [e2] at h2 hC; rw [e3] at hac
  set L := dot (C.center - A.center) (C.center - A.center)
  set p := dot (B.center - A.center) (B.center - A.center)
  set P := dot (C.center - A.center) (B.center - A.center)
  have hPL : P < L := by linarith
  have hp : 0 < p := by linarith
  have hP : 0 < P := by linarith
  nlinarith [mul_pos hp (sub_pos.2 hPL), mul_nonneg hP.le hac]

/-! ### Dimers -/

/-- The four pentagons of a dimer pair. The shared pentagons are `A` and `C`, the outer pentagons
are `B` and `D`, and the triangle with `B` is subcritical. -/
structure Dimer (A B C D : Placed) : Prop where
  out₁ : Outer 1 A B C
  out₀ : Outer 1 C D A
  sub : cross A.center C.center B.center ≤ 2 * acrit
  total : cross A.center C.center B.center + cross C.center A.center D.center ≤ 4 * acrit

/-- The triangle with the outer pentagon `B`. -/
def Outer.toPTriangle {A B C : Placed} (h : Outer 1 A B C) : PTriangle where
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

lemma dist_le_iff_dot {a b c d : ℂ} :
    dist a b ≤ dist c d ↔ dot (a - b) (a - b) ≤ dot (c - d) (c - d) := by
  rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero]

lemma dot_sub_comm (z w : ℂ) : dot (z - w) (z - w) = dot (w - z) (w - z) := by
  simp [dot]; ring

namespace Outer

variable {A B C : Placed} (h : Outer 1 A B C)

lemma toPTriangle_len_zero : h.toPTriangle.len 0 = dist A.center C.center := rfl
lemma toPTriangle_len_one : h.toPTriangle.len 1 = dist C.center B.center := rfl
lemma toPTriangle_len_two : h.toPTriangle.len 2 = dist B.center A.center := rfl

lemma toPTriangle_area : h.toPTriangle.area = cross A.center C.center B.center / 2 := by
  change cross B.center A.center C.center / 2 = _
  rw [← cross_rotate]

lemma toPTriangle_isLongest : h.toPTriangle.IsLongest 0 := by
  intro k
  rw [toPTriangle_len_zero]
  fin_cases k
  · exact le_rfl
  · change dist C.center B.center ≤ _
    rw [dist_le_iff_dot, dot_sub_comm C.center, dot_sub_comm A.center]; exact h.leC
  · change dist B.center A.center ≤ _
    rw [dist_le_iff_dot, dot_sub_comm A.center]; exact h.leA

lemma toPTriangle_nonobtuse : ¬ h.toPTriangle.IsObtuse := by
  rintro ⟨i, hi⟩
  have h0 := h.toPTriangle_isLongest
  have h1 := pow_le_pow_left₀ dist_nonneg (h0 1) 2
  have h2 := pow_le_pow_left₀ dist_nonneg (h0 2) 2
  have h3 := h.acute'
  rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, ← dist_sq_eq_dot] at h3
  rw [toPTriangle_len_zero] at h1 h2
  change dist C.center B.center ^ 2 ≤ _ at h1
  change dist B.center A.center ^ 2 ≤ _ at h2
  have p1 := sq_nonneg (dist C.center B.center)
  have p2 := sq_nonneg (dist B.center A.center)
  rw [dist_comm C.center A.center, dist_comm B.center C.center] at h3
  fin_cases i
  · change dist C.center B.center ^ 2 + dist B.center A.center ^ 2 < dist A.center C.center ^ 2
      at hi
    linarith
  · change dist B.center A.center ^ 2 + dist A.center C.center ^ 2 < dist C.center B.center ^ 2
      at hi
    linarith
  · change dist A.center C.center ^ 2 + dist C.center B.center ^ 2 < dist B.center A.center ^ 2
      at hi
    linarith

end Outer

/-- The pentagons of a nonobtuse triangle with longest edge `i`. -/
lemma PTriangle.outer (T : PTriangle) (i : Fin 3) (ho : ¬ T.IsObtuse) (hl : T.IsLongest i) :
    Outer 1 (T.P (i + 1)) (T.P i) (T.P (i + 2)) := by
  have hc : cross (T.P (i + 1)).center (T.P (i + 2)).center (T.P i).center =
      cross (T.P 0).center (T.P 1).center (T.P 2).center := by
    fin_cases i
    · exact cross_rotate _ _ _
    · exact (cross_rotate _ _ _).symm
    · rfl
  have n1 : i + 1 ≠ i := by fin_cases i <;> decide
  have n2 : i ≠ i + 2 := by fin_cases i <;> decide
  have n3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have l1 : T.len (i + 1) = dist (T.P (i + 2)).center (T.P i).center := by
    unfold PTriangle.len; congr 3 <;> fin_cases i <;> rfl
  have l2 : T.len (i + 2) = dist (T.P i).center (T.P (i + 1)).center := by
    unfold PTriangle.len; congr 3 <;> fin_cases i <;> rfl
  refine ⟨.inl rfl, T.disjoint_interior n1, T.disjoint_interior n2, T.disjoint_interior n3, ?_, ?_,
    ?_, ?_⟩
  · rw [one_mul, hc]; exact T.ccw
  · by_contra! hneg
    refine ho ⟨i, ?_⟩
    rw [l1, l2, PTriangle.len, dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
    simp only [dot, sub_re, sub_im] at hneg ⊢; linarith
  · have := hl (i + 2)
    rw [l2, PTriangle.len, dist_le_iff_dot] at this
    rwa [dot_sub_comm (T.P (i + 2)).center]
  · have := hl (i + 1)
    rw [l1, PTriangle.len, dist_le_iff_dot, dot_sub_comm (T.P (i + 2)).center] at this
    rwa [dot_sub_comm (T.P (i + 2)).center (T.P (i + 1)).center]

lemma PTriangle.area_eq (T : PTriangle) (i : Fin 3) :
    T.area = cross (T.P (i + 1)).center (T.P (i + 2)).center (T.P i).center / 2 := by
  unfold PTriangle.area
  congr 1
  fin_cases i
  · exact (cross_rotate _ _ _).symm
  · exact cross_rotate _ _ _
  · rfl

namespace Dimer

variable {A B C D : Placed}

lemma isDimerPair (h : Dimer A B C D) :
    IsDimerPair h.out₁.toPTriangle 0 h.out₀.toPTriangle 0 := by
  refine ⟨h.out₀.toPTriangle_nonobtuse, h.out₁.toPTriangle_nonobtuse,
    ⟨⟨rfl, rfl⟩, h.out₁.toPTriangle_isLongest⟩, ⟨⟨rfl, rfl⟩, h.out₀.toPTriangle_isLongest⟩, ?_, ?_⟩
  · rw [Outer.toPTriangle_area]; linarith [h.sub]
  · rw [Outer.toPTriangle_area, Outer.toPTriangle_area]; linarith [h.total]

lemma of_isDimerPair {T₁ T₀ : PTriangle} {i j : Fin 3} (h : IsDimerPair T₁ i T₀ j) :
    Dimer (T₁.P (i + 1)) (T₁.P i) (T₁.P (i + 2)) (T₀.P j) := by
  obtain ⟨o0, o1, ⟨⟨a1, a2⟩, l1⟩, ⟨-, l0⟩, h1, h2⟩ := h
  have h0 := T₀.outer j o0 l0
  have e0 := T₀.area_eq j
  rw [a1, a2] at h0 e0
  rw [T₁.area_eq i] at h1 h2
  rw [e0] at h2
  exact ⟨T₁.outer i o1 l1, h0, by linarith, by linarith⟩

lemma len_le (h : Dimer A B C D) : dot (C.center - A.center) (C.center - A.center) ≤ 4.41 :=
  h.out₁.len_le (by rw [one_mul]; exact h.sub)

/-- The shared edge is longer than `1.72`. -/
lemma lt_len (H : ComputerResults) (h : Dimer A B C D) :
    1.72 ^ 2 < dot (C.center - A.center) (C.center - A.center) := by
  by_contra! hL
  have h1 := H.acrit_lt_of_short h.out₁.toPTriangle fun k ↦ by
    refine (h.out₁.toPTriangle_isLongest k).trans ?_
    rw [Outer.toPTriangle_len_zero]
    rw [dot_sub_comm, ← dist_sq_eq_dot] at hL
    exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1 hL
  rw [Outer.toPTriangle_area] at h1
  linarith [h.sub]

lemma area₀_lt (H : ComputerResults) (h : Dimer A B C D) :
    cross C.center A.center D.center < 2 * (acrit + epsN) := by
  have h1 := H.aZero_lt _ h.out₁.toPTriangle_nonobtuse
  rw [Outer.toPTriangle_area] at h1
  have := h.total
  unfold epsN; linarith

/-- The shared edge is the only longest edge of the second triangle, by Lemmas 5.1 and 5.2. -/
lemma strict₀ (H : ComputerResults) (h : Dimer A B C D) :
    dot (D.center - C.center) (D.center - C.center) <
      dot (C.center - A.center) (C.center - A.center) ∧
    dot (D.center - A.center) (D.center - A.center) <
      dot (C.center - A.center) (C.center - A.center) := by
  have key (k : Fin 3) (hk : k ≠ 0) :
      h.out₀.toPTriangle.len k < h.out₀.toPTriangle.len 0 := by
    by_contra! hle
    obtain ⟨o0, o1, a1, a0, h1, h2⟩ := h.isDimerPair
    have hp : IsPseudoDimer h.out₁.toPTriangle 0 h.out₀.toPTriangle 0 :=
      ⟨o0, o1, a1, h1, ⟨k, hk, hle⟩, h2⟩
    have b1 := H.pseudo_shared _ _ _ _ hp
    obtain ⟨m, hm⟩ := H.pseudo_egressive _ _ _ _ hp
    have b2 := a0.2 m
    rw [Outer.toPTriangle_len_zero] at b1 b2
    rw [dist_comm] at b2; linarith
  have conv {a b c d : ℂ} (h : dist a b < dist c d) :
      dot (a - b) (a - b) < dot (c - d) (c - d) := by
    rw [← not_le, ← dist_le_iff_dot, not_le]; exact h
  constructor
  · exact conv (key 2 (by decide))
  · have h1 : dist A.center D.center < dist C.center A.center := key 1 (by decide)
    have := conv h1
    rwa [dot_sub_comm A.center] at this

end Dimer

end PentagonPacking
