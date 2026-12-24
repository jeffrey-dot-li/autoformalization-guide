/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ShortTripleContact

/-!
# Isosceles triangles with double contact

This is the calculation in stage 2 of the proof of the dimer theorem in Hales–Kusner (`GAIMXAD`).
The edges `AB` and `AC` have the same length, `BC` is not longer, and an edge of `B` lies on a
separating line and has its midpoint in `A`. The pentagon `C` touches `A` or `B`. We show that the
area is greater than `a_crit`.

We put the centre of `A` at `0`. All positions are then given by complex numbers.

* `A` points into `B` with coordinates `(x₁, α₁)`. Because of the midpoint, one of them is fixed:
  `x₁ = σ` and `α₁ ≤ π/5`, or `α₁ = 0` and `x₁ ≤ σ` (`EdgeCoord`).
* `C` touches `A` or `B`, and it is the receptor or the pointer. A vertex of the pentagon which it
  touches is one of five. This gives 20 cases (`Case`), each with coordinates `(x, α)`.

So there are three parameters in each case. The paper computes the angles `θ` between the edges of
the triangle and the pentagons, with arc cosines. We compute the centres instead, and need only
sines, sums and products.

We divide the domain into boxes. In each box we show one of the following (`IsoBox.excluded`):

* the lengths of `AB` and `AC` are different;
* `BC` is shorter than `2κ` or longer than `AB`;
* the triangle has the wrong orientation;
* `C` touches `A`, and the vertex `2` of `B` belongs to the interior of `C`;
* the area is greater than `a_crit`.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set

/-! ### Coordinates -/

/-- The coordinates `(x, α)` of a contact in which the midpoint of the edge of the receptor belongs
to the pointer, up to a reflection. Either the pointer vertex is the midpoint, or the pentagons
share a segment which contains it. -/
def EdgeCoord (x α : ℝ) : Prop :=
  (x = sigma ∧ α ∈ Icc 0 (Real.pi / 5)) ∨ (α = 0 ∧ x ∈ Icc 0 sigma)

/-- The centre of a pentagon which touches a pentagon `P` with centre `0`, where the vertex `1` of
`P` is the vertex or the end of the edge used in the coordinates. If `rev` is false, `P` is the
pointer, and this is `contactCenter`. If `rev` is true, `P` is the receptor. -/
noncomputable def nbrCenter (rev : Bool) (x α : ℝ) : ℂ :=
  if rev then -((starRingEnd ℂ) (contactDir α) + kappa + (x - sigma : ℝ) * I)
  else contactCenter x α

/-- The direction of a vertex of the pentagon with centre `nbrCenter rev x α`. -/
noncomputable def nbrDir (rev : Bool) (α : ℝ) : ℂ :=
  if rev then (starRingEnd ℂ) (contactDir α) else contactDir α

/-- The cases for the contact of `C`: it touches `B` if `viaB` is true, and otherwise `A`. It is the
pointer if `rev` is true. The number `i` is the index of the vertex of `A` or `B`. -/
structure Case where
  viaB : Bool
  rev : Bool
  i : Fin 5

namespace Case

variable (s : Case) (x₁ α₁ x α : ℝ)

/-- The centre of `C`. The centre of `A` is `0`, and that of `B` is `contactCenter x₁ α₁`. -/
noncomputable def center : ℂ :=
  if s.viaB then contactCenter x₁ α₁ + contactDir α₁ * (zeta ^ (s.i : ℕ) * nbrCenter s.rev x α)
  else zeta ^ (s.i : ℕ) * nbrCenter s.rev x α

/-- The direction of a vertex of `C`, if `C` touches `A`. -/
noncomputable def dir : ℂ := zeta ^ (s.i : ℕ) * nbrDir s.rev α

/-- The vertex `2` of `B` does not belong to the interior of `C`: it is not on the inner side of
all five edges. We use this only if `C` touches `A`. -/
def VertexOutside : Prop :=
  ∃ k : Fin 5, dot (zeta ^ (k : ℕ) * s.dir α)
    (contactCenter x₁ α₁ + contactDir α₁ * zeta ^ 2 - s.center x₁ α₁ x α) ≤ -kappa

end Case

/-! ### From the pentagons to the coordinates -/

/-- The mirror image of a pentagon, for the reflection `z ↦ conj z`. -/
noncomputable def Placed.mirror (P : Placed) : Placed := ⟨(starRingEnd ℂ) P.center, P.rot⁻¹⟩

lemma Placed.mirror_toSet (P : Placed) : P.mirror.toSet = (starRingEnd ℂ) '' P.toSet := by
  unfold Placed.toSet
  conv_lhs => rw [← conj_stdPentagon, image_image]
  rw [image_image]
  refine image_congr fun z _ ↦ ?_
  simp only [Placed.mirror, Circle.coe_inv_eq_conj, map_add, map_mul]

lemma NonOverlap.mirror {P Q : Placed} (h : NonOverlap P Q) : NonOverlap P.mirror Q.mirror := by
  have e (S : Set ℂ) : interior ((starRingEnd ℂ) '' S) = (starRingEnd ℂ) '' interior S :=
    (Complex.conjLIE.toHomeomorph.image_interior S).symm
  rw [NonOverlap, Placed.mirror_toSet, Placed.mirror_toSet, e, e]
  exact (disjoint_image_iff (starRingEnd ℂ).injective).2 h

lemma Touch.mirror {P Q : Placed} (h : Touch P Q) : Touch P.mirror Q.mirror := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨(starRingEnd ℂ) z, by rw [Placed.mirror_toSet]; exact mem_image_of_mem _ h1,
    by rw [Placed.mirror_toSet]; exact mem_image_of_mem _ h2⟩

lemma dot_conj (z w : ℂ) : dot ((starRingEnd ℂ) z) ((starRingEnd ℂ) w) = dot z w := by
  simp [dot]

lemma det_conj (z w : ℂ) : det ((starRingEnd ℂ) z) ((starRingEnd ℂ) w) = -det z w := by
  simp only [det, conj_re, conj_im]; ring

lemma LockedBy.mirror {n : ℂ} {P Q : Placed} (h : LockedBy n P Q) :
    LockedBy ((starRingEnd ℂ) n) P.mirror Q.mirror := by
  have key (R : Placed) (i : Fin 5) : ∃ z ∈ R.toSet, (starRingEnd ℂ) z = R.mirror.vert i := by
    have := R.mirror.vert_mem i
    rwa [Placed.mirror_toSet] at this
  refine ⟨⟨by rw [Complex.norm_conj]; exact h.1.1, fun i j ↦ ?_⟩, fun j ↦ ?_, ?_⟩
  · obtain ⟨z, hz, e⟩ := key P i
    obtain ⟨w, hw, e'⟩ := key Q j
    rw [← e, ← e', dot_conj, dot_conj]; exact h.1.dot_le hz hw
  · obtain ⟨w, hw, e'⟩ := key Q j
    rw [← e', dot_conj, Placed.mirror, dot_conj]; exact Placed.le_dot h.2.1 hw
  · rw [Placed.mirror_toSet]
    exact ⟨_, h.2.2, by simp only [Placed.mirror, map_sub, map_mul, conj_ofReal]⟩

lemma contactDir_re (α : ℝ) : (contactDir α).re = Real.cos (α - Real.pi / 5) :=
  Complex.exp_ofReal_mul_I_re _

lemma contactDir_im (α : ℝ) : (contactDir α).im = Real.sin (α - Real.pi / 5) :=
  Complex.exp_ofReal_mul_I_im _

lemma norm_contactDir (α : ℝ) : ‖contactDir α‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma contactDir_mul_conj (α : ℝ) : contactDir α * (starRingEnd ℂ) (contactDir α) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_contactDir]; norm_num

lemma contactDir_zero : contactDir 0 = kappa - sigma * I := by
  apply Complex.ext
  · rw [contactDir_re, zero_sub, Real.cos_neg]; simp [kappa]
  · rw [contactDir_im, zero_sub, Real.sin_neg]
    change -sigma = _
    simp

lemma kappa_sq_add_sigma_sq : (kappa : ℂ) ^ 2 + sigma ^ 2 = 1 := by
  have : ((sigma ^ 2 : ℝ) : ℂ) = ((1 - kappa ^ 2 : ℝ) : ℂ) := by rw [sigma_sq]
  push_cast at this; linear_combination this

lemma det_mul_left {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) : det (u * z) (u * w) = det z w := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; linarith
  simp only [det, mul_re, mul_im]
  linear_combination (z.re * w.im - z.im * w.re) * h

/-- The coordinates of `A` and `B`. The sign of the determinant excludes the mirror image. -/
lemma LockedBy.exists_pointsAt {n : ℂ} {A B : Placed} (h : LockedBy n A B)
    (hn : det (B.center - A.center) n ≤ 0) :
    ∃ j k x α, PointsAt A j B k x α ∧ EdgeCoord x α := by
  obtain ⟨hs, hB, hp⟩ := h
  have hn1 := hs.1
  have hσ := sigma_pos
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_vertex_of_edge hn1 hB
  -- The midpoint `p` of the edge is an extremal point of `A`.
  obtain ⟨p, ep⟩ : ∃ p, p = B.center - (kappa : ℂ) * n := ⟨_, rfl⟩
  rw [← ep] at hp
  have ec : B.center = p + kappa * n := by rw [ep]; ring
  have hle (i : Fin 5) : dot n (A.vert i) ≤ dot n p := by
    obtain ⟨j, hj⟩ := B.exists_vert_le hn1
    rw [ep, dot_sub, dot_smul, dot_self, hn1]
    linarith [hs.2 i j]
  by_cases hA : ∀ i, dot n (A.vert i) ≤ dot n A.center + kappa
  · -- `A` has an edge on the line.
    obtain ⟨j, hj, -⟩ := exists_edge hn1 hA
    obtain ⟨i, hi⟩ := A.exists_vert_ge hn1
    have hp' : dot n p = dot n A.center + kappa :=
      le_antisymm (Placed.dot_le hA hp) (hi.trans (hle i))
    obtain ⟨t, ⟨ht1, ht2⟩, et⟩ := exists_offset_of_mem_edge (Q := A) (n := -n) (z := p)
      (by rwa [norm_neg]) (fun i ↦ by rw [dot_neg_left, dot_neg_left]; linarith [hA i]) hp
      (by rw [dot_neg_left, dot_neg_left, hp']; ring)
    have e : B.center - A.center = n * (2 * kappa + (-t : ℝ) * I) := by
      rw [ec, et]; push_cast; ring
    have ht : t ≤ 0 := by
      have h1 := det_mul_left hn1 (2 * kappa + (-t : ℝ) * I) 1
      rw [mul_one, ← e] at h1
      rw [h1] at hn
      have h2 : det (2 * kappa + (-t : ℝ) * I) 1 = t := by simp [det]
      rwa [h2] at hn
    have hv : (A.rot : ℂ) * stdVertex (j + 3) = n * (kappa + sigma * I) := by
      rw [stdVertex_add, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube, hj]; ring
    have hI := Complex.I_sq
    have hks := kappa_sq_add_sigma_sq
    refine ⟨j + 3, k, -t, 0, ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by positivity⟩, ?_, ?_⟩,
      .inr ⟨rfl, by linarith, by linarith⟩⟩
    · rw [hv, contactCenter, contactDir_zero]
      push_cast at e ⊢
      linear_combination e - n * (kappa + (-t - sigma) * I) * hks +
        n * (kappa + (-t - sigma) * I) * sigma ^ 2 * hI
    · rw [hv, contactDir_zero, ← hk]
      linear_combination -n * hks + n * sigma ^ 2 * hI
  · -- `p` is a vertex of `A`.
    obtain ⟨j, hj⟩ := exists_unique_max hn1 hA
    have hpv := eq_vert_of_unique_max hj hp (hle j)
    obtain ⟨α, hα, e⟩ := exists_contactDir_eq (P := A) (j := j) hn1 fun i ↦ by
      by_cases h : i = j
      · rw [h]
      · exact (hj i h).le
    have hc : B.center = A.center + A.rot * stdVertex j * contactCenter sigma α := by
      rw [ec, hpv, Placed.vert, contactCenter, e, sub_self]; push_cast; ring
    refine ⟨j, k, sigma, α, ⟨⟨hσ.le, by linarith⟩, hα, hc, by rw [← hk, e]; ring⟩,
      .inl ⟨rfl, hα.1, ?_⟩⟩
    -- The sign of the determinant is that of `sin (α - π/5)`.
    have h1 : det (B.center - A.center) n = Real.sin (α - Real.pi / 5) := by
      rw [hc, add_sub_cancel_left]
      conv_lhs => rw [e, mul_comm (contactDir α)]
      rw [det_mul_left (norm_rot_mul_stdVertex A j)]
      simp only [det, contactCenter, sub_self, ofReal_zero, zero_mul, add_zero, add_re, add_im,
        mul_re, mul_im, one_re, one_im, ofReal_re, ofReal_im, contactDir_re, contactDir_im]
      ring
    rw [h1] at hn
    by_contra! h2
    exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])) (not_lt.2 hn)

/-- The coordinates of a pentagon `C` which touches `P`, relative to the vertex `j` of `P`. -/
lemma exists_nbr {P C : Placed} (h : NonOverlap P C) (ht : Touch P C) (j : Fin 5) :
    ∃ rev, ∃ i l : Fin 5, ∃ x ∈ Icc 0 (2 * sigma), ∃ α ∈ Icc 0 (2 * Real.pi / 5),
      C.center = P.center + P.rot * stdVertex j * (zeta ^ (i : ℕ) * nbrCenter rev x α) ∧
      C.rot * stdVertex l = P.rot * stdVertex j * (zeta ^ (i : ℕ) * nbrDir rev α) := by
  have hv (k : Fin 5) : stdVertex k = zeta ^ ((k - j : Fin 5) : ℕ) * stdVertex j := by
    rw [← stdVertex_add, add_sub_cancel]
  rcases exists_pointsInto h ht with ⟨x, α, h1⟩ | ⟨x, α, h1⟩
  · -- `C` points into `P`.
    obtain ⟨l, k, hx, hα, hc, hd⟩ := pointsInto_iff_exists_pointsAt.1 h1
    have e := contactDir_mul_conj α
    have hd' : (C.rot : ℂ) * stdVertex l =
        P.rot * stdVertex k * (starRingEnd ℂ) (contactDir α) := by
      rw [hd]; linear_combination -((C.rot : ℂ) * stdVertex l) * e
    refine ⟨true, k - j, l, x, hx, α, hα, ?_, ?_⟩
    · have h2 : C.center = P.center - C.rot * stdVertex l * contactCenter x α := by
        rw [hc]; ring
      rw [h2, hd', hv k, nbrCenter, ite_eq_left rfl, contactCenter]
      linear_combination -((P.rot : ℂ) * (zeta ^ ((k - j : Fin 5) : ℕ) * stdVertex j) *
        (kappa + (x - sigma : ℝ) * I)) * e
    · rw [hd', hv k, nbrDir, ite_eq_left rfl]; ring
  · -- `P` points into `C`.
    obtain ⟨k, l, hx, hα, hc, hd⟩ := pointsInto_iff_exists_pointsAt.1 h1
    refine ⟨false, k - j, l, x, hx, α, hα, ?_, ?_⟩
    · rw [hc, hv k, nbrCenter, ite_eq_right Bool.false_ne_true]; ring
    · rw [hd, hv k, nbrDir, ite_eq_right Bool.false_ne_true]; ring

/-- A vertex of `P` does not belong to the interior of `Q`. -/
lemma NonOverlap.exists_dot_vert_le {P Q : Placed} (h : NonOverlap P Q) (i l : Fin 5) :
    ∃ k : Fin 5, dot (zeta ^ (k : ℕ) * (Q.rot * stdVertex l)) (P.vert i - Q.center) ≤ -kappa := by
  by_contra! hin
  have hall (m : Fin 5) : -kappa < dot (Q.rot * stdVertex m) (P.vert i - Q.center) := by
    have h1 := hin (m - l)
    rwa [mul_left_comm, ← stdVertex_add, add_sub_cancel] at h1
  obtain ⟨n, hn, hs⟩ := nonOverlap_iff.1 h
  -- The vertex `m` of `Q` is extremal in the direction `-n`.
  obtain ⟨m, -, hm⟩ := Finset.univ.exists_min_image (fun j ↦ dot n (Q.vert j)) Finset.univ_nonempty
  obtain ⟨α, ⟨h0, h1⟩, e⟩ := exists_contactDir_eq (P := Q) (n := -n) (j := m)
    (by rwa [norm_neg]) fun j ↦ by
      rw [dot_neg_left, dot_neg_left]; linarith [hm j (Finset.mem_univ j)]
  have hpi := Real.pi_pos
  have a0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have b0 : 0 ≤ Real.sin (2 * Real.pi / 5 - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hS : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e2 := hall (m + 2)
  have e3 := hall (m + 3)
  have hv := hs i m
  rw [stdVertex_add, show ((2 : Fin 5) : ℕ) = 2 from rfl, zeta_sq] at e2
  rw [stdVertex_add, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube] at e3
  obtain ⟨u, hu⟩ : ∃ u, u = (Q.rot : ℂ) * stdVertex m := ⟨_, rfl⟩
  have hu1 : dot u u = 1 := by
    rw [dot_self, hu, norm_rot_mul_stdVertex, one_pow]
  have hy : dot n (P.vert i - Q.center) ≤ dot n u := by
    rw [show Q.vert m = Q.center + u by rw [hu]; rfl, dot_add] at hv
    rw [dot_sub]; linarith
  obtain ⟨y, ey⟩ : ∃ y, y = P.vert i - Q.center := ⟨_, rfl⟩
  rw [← ey] at e2 e3 hy
  rw [← hu] at e
  rw [show (Q.rot : ℂ) * ((-(kappa : ℂ) + sigma * I) * stdVertex m) =
    (-(kappa : ℂ) + sigma * I) * u by rw [hu]; ring] at e2
  rw [show (Q.rot : ℂ) * ((-(kappa : ℂ) - sigma * I) * stdVertex m) =
    (-(kappa : ℂ) - sigma * I) * u by rw [hu]; ring] at e3
  have en : n = -(contactDir α * u) := by rw [← e, neg_neg]
  -- The coordinates of `y` and `u` in the frame `u`, `i u`.
  obtain ⟨p, hp⟩ : ∃ p, p = dot u y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = dot (I * u) y := ⟨_, rfl⟩
  have f2 : dot ((-(kappa : ℂ) + sigma * I) * u) y = -kappa * p + sigma * q := by
    rw [hp, hq]; simp [dot]; ring
  have f3 : dot ((-(kappa : ℂ) - sigma * I) * u) y = -kappa * p - sigma * q := by
    rw [hp, hq]; simp [dot]; ring
  have fy : dot n y = -(Real.cos (α - Real.pi / 5) * p + Real.sin (α - Real.pi / 5) * q) := by
    rw [en, dot_neg_left, hp, hq]
    simp only [dot, mul_re, mul_im, contactDir_re, contactDir_im, I_re, I_im]; ring
  have fu : dot n u = -Real.cos (α - Real.pi / 5) := by
    rw [en, dot_neg_left]
    simp only [dot, mul_re, mul_im, contactDir_re, contactDir_im] at hu1 ⊢
    linear_combination -Real.cos (α - Real.pi / 5) * hu1
  rw [fy, fu] at hy
  rw [f2] at e2
  rw [f3] at e3
  -- `-n` is a combination of the normals of the two edges at the vertex `m`.
  have hσκ := sigma_sq
  have gS : Real.sin (2 * Real.pi / 5) = 2 * sigma * kappa := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]; rfl
  have gb : Real.sin (2 * Real.pi / 5 - α) =
      sigma * Real.cos (α - Real.pi / 5) - kappa * Real.sin (α - Real.pi / 5) := by
    rw [show 2 * Real.pi / 5 - α = Real.pi / 5 - (α - Real.pi / 5) by ring, Real.sin_sub]; rfl
  have ga : Real.sin α =
      sigma * Real.cos (α - Real.pi / 5) + kappa * Real.sin (α - Real.pi / 5) := by
    have := Real.sin_add (Real.pi / 5) (α - Real.pi / 5)
    rwa [add_sub_cancel] at this
  have hsum : 0 < Real.sin α + Real.sin (2 * Real.pi / 5 - α) := by
    have h3 : 0 < Real.cos (α - Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [ga, gb]; linarith [mul_pos sigma_pos h3]
  rw [gS] at hS
  have k1 := mul_nonneg b0 (by linarith : 0 ≤ kappa + (-kappa * p + sigma * q))
  have k2 := mul_nonneg a0 (by linarith : 0 ≤ kappa + (-kappa * p - sigma * q))
  have k3 : 0 < Real.sin (2 * Real.pi / 5 - α) * (kappa + (-kappa * p + sigma * q)) +
      Real.sin α * (kappa + (-kappa * p - sigma * q)) := by
    rcases a0.eq_or_lt with h3 | h3
    · have := mul_pos (by linarith : 0 < Real.sin (2 * Real.pi / 5 - α))
        (by linarith : 0 < kappa + (-kappa * p + sigma * q))
      linarith
    · have := mul_pos h3 (by linarith : 0 < kappa + (-kappa * p - sigma * q))
      linarith
  have k4 := mul_nonneg hS.le (sub_nonneg.2 hy)
  rw [ga, gb] at k3
  linarith

/-- Four times the square of the determinant, for vectors of the same length. -/
lemma four_mul_det_sq {b c : ℂ} (h : ‖b‖ = ‖c‖) :
    4 * det b c ^ 2 = ‖b - c‖ ^ 2 * (4 * ‖b‖ ^ 2 - ‖b - c‖ ^ 2) := by
  have h' : b.re * b.re + b.im * b.im = c.re * c.re + c.im * c.im := by
    rw [← Complex.normSq_apply, ← Complex.normSq_apply, ← Complex.sq_norm, ← Complex.sq_norm, h]
  simp only [Complex.sq_norm, Complex.normSq_apply, det, sub_re, sub_im]
  linear_combination (-(3 * (b.re * b.re + b.im * b.im) + (c.re * c.re + c.im * c.im) -
    4 * (b.re * c.re + b.im * c.im))) * h'

/-! ### Intervals for complex numbers -/

/-- The interval of the numbers `-r`, for `r` in `I`. -/
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

lemma Iv.Mem.neg {I : Iv} {r : ℝ} (h : I.Mem r) : I.neg.Mem (-r) := by
  obtain ⟨a, b⟩ := h
  constructor <;> simp only [Iv.neg] <;> push_cast <;> linarith

lemma Iv.Mem.of_eq {I : Iv} {r t : ℝ} (h : I.Mem r) (e : r = t) : I.Mem t := e ▸ h

/-- Intervals for the real and the imaginary part of a complex number. -/
structure Rect where
  re : Iv
  im : Iv

namespace Rect

/-- The complex number `z` belongs to the rectangle. -/
def Mem (R : Rect) (z : ℂ) : Prop := R.re.Mem z.re ∧ R.im.Mem z.im

/-- The sum. -/
def add (R S : Rect) : Rect := ⟨R.re + S.re, R.im + S.im⟩

/-- The difference. -/
def sub (R S : Rect) : Rect := ⟨R.re - S.re, R.im - S.im⟩

/-- The product. -/
def mul (R S : Rect) : Rect := ⟨R.re * S.re - R.im * S.im, R.re * S.im + R.im * S.re⟩

/-- The complex conjugate. -/
def conj (R : Rect) : Rect := ⟨R.re, R.im.neg⟩

/-- An interval for the square of the absolute value. -/
def normSq (R : Rect) : Iv := R.re.sq + R.im.sq

variable {R S : Rect} {z w : ℂ}

lemma Mem.add (hR : R.Mem z) (hS : S.Mem w) : (R.add S).Mem (z + w) :=
  ⟨Iv.Mem.add hR.1 hS.1, Iv.Mem.add hR.2 hS.2⟩

lemma Mem.sub (hR : R.Mem z) (hS : S.Mem w) : (R.sub S).Mem (z - w) :=
  ⟨Iv.Mem.sub hR.1 hS.1, Iv.Mem.sub hR.2 hS.2⟩

lemma Mem.mul (hR : R.Mem z) (hS : S.Mem w) : (R.mul S).Mem (z * w) := by
  constructor
  · rw [mul_re]; exact (Iv.Mem.mul hR.1 hS.1).sub (Iv.Mem.mul hR.2 hS.2)
  · rw [mul_im]; exact (Iv.Mem.mul hR.1 hS.2).add (Iv.Mem.mul hR.2 hS.1)

lemma Mem.conj (hR : R.Mem z) : R.conj.Mem ((starRingEnd ℂ) z) :=
  ⟨by rw [conj_re]; exact hR.1, by rw [conj_im]; exact Iv.Mem.neg hR.2⟩

lemma Mem.normSq (hR : R.Mem z) : R.normSq.Mem (‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
  exact (Iv.Mem.sq hR.1).add (Iv.Mem.sq hR.2)

end Rect

/-- Rectangles for the powers of `ζ`. -/
def zetaIv : Fin 5 → Rect
  | 0 => ⟨Iv.one, ⟨0, 0⟩⟩
  | 1 => ⟨⟨324025, 324030⟩, ⟨997253, 997259⟩⟩
  | 2 => ⟨Iv.kappa.neg, Iv.sigma⟩
  | 3 => ⟨Iv.kappa.neg, Iv.sigma.neg⟩
  | 4 => ⟨⟨324025, 324030⟩, ⟨-997259, -997253⟩⟩

/-- Intervals for the real and imaginary part of `ζ`. -/
lemma zeta_mem : (⟨324025, 324030⟩ : Iv).Mem (kappa - 1 / 2) ∧
    (⟨997253, 997259⟩ : Iv).Mem (2 * sigma * kappa) := by
  obtain ⟨h1, h2⟩ := Iv.mem_kappa
  have hy : 0 < 2 * sigma * kappa := mul_pos (mul_pos two_pos sigma_pos) kappa_pos
  have r : (kappa - 1 / 2) ^ 2 + (2 * sigma * kappa) ^ 2 = 1 := by
    linear_combination (1 / 4 + sigma ^ 2 : ℝ) * kappa_quadratic +
      ((2 * kappa + 1) / 4) * sigma_quadratic - kappa_quadratic / 4
  simp only [Iv.Mem, scale_cast, Iv.kappa] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> by_contra! h <;> nlinarith

lemma zetaIv_mem (i : Fin 5) : (zetaIv i).Mem (zeta ^ (i : ℕ)) := by
  obtain ⟨h1, h2⟩ := zeta_mem
  have h3 := Iv.Mem.neg h2
  have k := Iv.mem_kappa
  have s := Iv.mem_sigma
  fin_cases i
  · refine ⟨?_, ?_⟩
    · simpa [zetaIv] using Iv.mem_one
    · simp [zetaIv, Iv.Mem]
  · refine ⟨h1.of_eq ?_, h2.of_eq ?_⟩
    · change _ = (zeta ^ 1).re; rw [pow_one]; simp [zeta]
    · change _ = (zeta ^ 1).im; rw [pow_one]; simp [zeta]
  · refine ⟨k.neg.of_eq ?_, s.of_eq ?_⟩
    · change _ = (zeta ^ 2).re; rw [zeta_sq]; simp
    · change _ = (zeta ^ 2).im; rw [zeta_sq]; simp
  · refine ⟨k.neg.of_eq ?_, s.neg.of_eq ?_⟩
    · change _ = (zeta ^ 3).re; rw [zeta_cube]; simp
    · change _ = (zeta ^ 3).im; rw [zeta_cube]; simp
  · refine ⟨h1.of_eq ?_, h3.of_eq ?_⟩
    · change _ = (zeta ^ 4).re; rw [zeta_four]; simp
    · change _ = (zeta ^ 4).im; rw [zeta_four]; simp

/-- A rectangle for `contactDir α`. We write the cosine as a sine, as in `distSqIv`. -/
def dirIv (A : Arc) : Rect := ⟨(A.rsub (7 * (scale / 2))).sin, (A.shift (-scale)).sin⟩

/-- An interval for `x - σ`, where `Y` is an interval for `x/(2σ)`. -/
def offsetIv (Y : Iv) : Iv := Iv.sigma * (Y + Y - Iv.one)

/-- A rectangle for `nbrCenter rev x α`. -/
def nbrCenterIv (rev : Bool) (A : Arc) (Y : Iv) : Rect :=
  let d := dirIv A
  let t := offsetIv Y
  bif rev then ⟨(d.re + Iv.kappa).neg, d.im - t⟩
  else ⟨Iv.one + (d.re * Iv.kappa - d.im * t), d.im * Iv.kappa + d.re * t⟩

/-- A rectangle for `nbrDir rev α`. -/
def nbrDirIv (rev : Bool) (A : Arc) : Rect := bif rev then (dirIv A).conj else dirIv A

section

variable {A : Arc} {Y : Iv} {x α : ℝ}

lemma dirIv_mem (h0 : 0 ≤ A.lo) (h1 : A.hi ≤ 2 * scale) (hA : A.Mem α) :
    (dirIv A).Mem (contactDir α) := by
  have hs : scale = 1048576 := rfl
  have e7 : angle (7 * (scale / 2)) = 7 * Real.pi / 10 := by
    have h := two_mul_angle (7 * (scale / 2))
    rw [show 2 * (7 * (scale / 2)) = 7 * scale by omega, angle_mul_scale] at h
    push_cast at h; linarith
  have hc := ContactType.sin_rsub_mem (r := Real.pi / 2 - (α - Real.pi / 5))
    (c := 7 * (scale / 2)) hA (by omega) (by omega) (by rw [e7]; ring)
  have hd := ContactType.sin_shift_mem (r := α - Real.pi / 5) (c := -scale) hA (by omega)
    (by omega) (by rw [angle_neg, ContactType.angle_scale]; ring)
  rw [Real.sin_pi_div_two_sub] at hc
  exact ⟨by rw [contactDir_re]; exact hc, by rw [contactDir_im]; exact hd⟩

lemma offsetIv_mem (hY : Y.Mem (x / (2 * sigma))) : (offsetIv Y).Mem (x - sigma) := by
  have hσ := sigma_pos
  have h := Iv.mem_sigma.mul ((hY.add hY).sub Iv.mem_one)
  have e : sigma * (x / (2 * sigma) + x / (2 * sigma) - 1) = x - sigma := by field_simp; ring
  rwa [e] at h

lemma nbrCenterIv_mem (rev : Bool) (h0 : 0 ≤ A.lo) (h1 : A.hi ≤ 2 * scale) (hA : A.Mem α)
    (hY : Y.Mem (x / (2 * sigma))) : (nbrCenterIv rev A Y).Mem (nbrCenter rev x α) := by
  obtain ⟨d1, d2⟩ := dirIv_mem h0 h1 hA
  have ht := offsetIv_mem hY
  have hk := Iv.mem_kappa
  cases rev
  · refine ⟨(Iv.mem_one.add ((d1.mul hk).sub (d2.mul ht))).of_eq ?_,
      ((d2.mul hk).add (d1.mul ht)).of_eq ?_⟩ <;>
      simp only [nbrCenter, contactCenter, Bool.false_eq_true, ite_false, add_re, add_im, mul_re,
        mul_im, one_re, one_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring
  · refine ⟨(d1.add hk).neg.of_eq ?_, (d2.sub ht).of_eq ?_⟩ <;>
      simp only [nbrCenter, ite_true, neg_re, neg_im, add_re, add_im, mul_re, mul_im, conj_re,
        conj_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring

lemma nbrDirIv_mem (rev : Bool) (h0 : 0 ≤ A.lo) (h1 : A.hi ≤ 2 * scale) (hA : A.Mem α) :
    (nbrDirIv rev A).Mem (nbrDir rev α) := by
  have h := dirIv_mem h0 h1 hA
  cases rev
  · exact h
  · exact h.conj

lemma norm_nbrCenter (rev : Bool) (x α : ℝ) : ‖nbrCenter rev x α‖ = contactDist x α := by
  cases rev
  · exact norm_contactCenter x α
  · have e : contactCenter x α = -(contactDir α * nbrCenter true x α) := by
      rw [nbrCenter, ite_eq_left rfl, contactCenter]
      linear_combination -contactDir_mul_conj α
    rw [← norm_contactCenter, e, norm_neg, norm_mul, norm_contactDir, one_mul]

end

/-! ### The computation -/

/-- Intervals for `α₁`, `x₁/(2σ)`, `α` and `x/(2σ)`. -/
structure IsoBox where
  A₁ : Arc
  Y₁ : Iv
  A : Arc
  Y : Iv

namespace IsoBox

/-- The coordinates belong to the box. -/
def Mem (b : IsoBox) (x₁ α₁ x α : ℝ) : Prop :=
  b.A₁.Mem α₁ ∧ b.Y₁.Mem (x₁ / (2 * sigma)) ∧ b.A.Mem α ∧ b.Y.Mem (x / (2 * sigma))

/-- The angles of the box are between `0` and `2π/5`. -/
def Valid (b : IsoBox) : Prop :=
  0 ≤ b.A₁.lo ∧ b.A₁.hi ≤ 2 * scale ∧ 0 ≤ b.A.lo ∧ b.A.hi ≤ 2 * scale

/-- The domain with `x₁ = σ` if `mid` is true, and the domain with `α₁ = 0` otherwise. -/
def full (mid : Bool) : IsoBox :=
  bif mid then ⟨⟨0, scale⟩, ⟨scale / 2, scale / 2⟩, ⟨0, 2 * scale⟩, ⟨0, scale⟩⟩
  else ⟨⟨0, 0⟩, ⟨0, scale / 2⟩, ⟨0, 2 * scale⟩, ⟨0, scale⟩⟩

/-- A rectangle for the centre of `B`. -/
def centerB (b : IsoBox) : Rect := nbrCenterIv false b.A₁ b.Y₁

/-- A rectangle for the centre of `C`. -/
def centerC (s : Case) (b : IsoBox) : Rect :=
  let w := (zetaIv s.i).mul (nbrCenterIv s.rev b.A b.Y)
  bif s.viaB then b.centerB.add ((dirIv b.A₁).mul w) else w

/-- The vertex `2` of `B` belongs to the interior of `C`, if `C` touches `A`. The rectangle `w` is
for the vertex, in coordinates where `C` has its centre at `0` and a vertex at `1`. -/
def vertexInside (s : Case) (b : IsoBox) : Bool :=
  let v := b.centerB.add ((dirIv b.A₁).mul (zetaIv 2))
  let w := (v.sub (b.centerC s)).mul ((zetaIv s.i).mul (nbrDirIv s.rev b.A)).conj
  let test := fun k ↦
    intLt 0 (Iv.kappa + (w.re * (zetaIv k).re + w.im * (zetaIv k).im)).lo
  test 0 && test 1 && test 2 && test 3 && test 4

/-- The lengths, the orientation and the area. The intervals `L₁`, `L₂` and `D` are for the squares
of `AB`, `AC` and `BC`. The contact gives one of the last two by `distSqIv`, which is more exact.
The numbers `2745169` and `27934800` are bounds for `4κ²` and `16 a_crit²`, in units of `1/2^20`.
For the area see `four_mul_det_sq`. -/
def excludedByLength (s : Case) (b : IsoBox) : Bool :=
  let B := b.centerB
  let C := b.centerC s
  let E := ContactType.distSqIv b.A b.Y
  let L₁ := ContactType.distSqIv b.A₁ b.Y₁
  let L₂ := bif s.viaB then C.normSq else E
  let D := bif s.viaB then E else (B.sub C).normSq
  let lo := intMax L₁.lo L₂.lo
  let hi := intMin L₁.hi L₂.hi
  let d := intMax D.lo 2745169
  intLt hi lo || intLt D.hi 2745169 || intLt hi D.lo ||
    intLt (B.re * C.im - B.im * C.re).hi 0 || intLt (27934800 * scale) (d * (4 * lo - d))

/-- The box contains no isosceles triangle of area at most `a_crit`. -/
def excluded (s : Case) (b : IsoBox) : Bool :=
  b.excludedByLength s || (!s.viaB && b.vertexInside s)

/-- The two halves of a box, divided along its longest side. The sides `Y₁` and `Y` count
twice. -/
def halves (b : IsoBox) : IsoBox × IsoBox :=
  let p := b.A₁.hi - b.A₁.lo
  let q := 2 * (b.Y₁.hi - b.Y₁.lo)
  let r := b.A.hi - b.A.lo
  let t := 2 * (b.Y.hi - b.Y.lo)
  bif intLe q p && (intLe r p && intLe t p) then
    let m := (b.A₁.lo + b.A₁.hi) / 2
    ({ b with A₁ := ⟨b.A₁.lo, m⟩ }, { b with A₁ := ⟨m, b.A₁.hi⟩ })
  else bif intLe r q && intLe t q then
    let m := (b.Y₁.lo + b.Y₁.hi) / 2
    ({ b with Y₁ := ⟨b.Y₁.lo, m⟩ }, { b with Y₁ := ⟨m, b.Y₁.hi⟩ })
  else bif intLe t r then
    let m := (b.A.lo + b.A.hi) / 2
    ({ b with A := ⟨b.A.lo, m⟩ }, { b with A := ⟨m, b.A.hi⟩ })
  else
    let m := (b.Y.lo + b.Y.hi) / 2
    ({ b with Y := ⟨b.Y.lo, m⟩ }, { b with Y := ⟨m, b.Y.hi⟩ })

/-- Exclude a box, or divide it and exclude both halves. The number `n` bounds the depth. -/
def check (s : Case) : ℕ → IsoBox → Bool
  | 0, b => b.excluded s
  | n + 1, b => b.excluded s || (check s n b.halves.1 && check s n b.halves.2)

end IsoBox

/-! ### Correctness of the computation -/

/-- The conditions of the calculation, in coordinates. The aim is to show that they are
contradictory. -/
structure IsIso (s : Case) (x₁ α₁ x α : ℝ) : Prop where
  norm_eq : ‖contactCenter x₁ α₁‖ = ‖s.center x₁ α₁ x α‖
  le_dist : 2 * kappa ≤ ‖contactCenter x₁ α₁ - s.center x₁ α₁ x α‖
  dist_le : ‖contactCenter x₁ α₁ - s.center x₁ α₁ x α‖ ≤ ‖contactCenter x₁ α₁‖
  det_nonneg : 0 ≤ det (contactCenter x₁ α₁) (s.center x₁ α₁ x α)
  outside : s.viaB = false → s.VertexOutside x₁ α₁ x α
  area_le : det (contactCenter x₁ α₁) (s.center x₁ α₁ x α) ≤ 2 * acrit

section

variable {s : Case} {b : IsoBox} {x₁ α₁ x α : ℝ}

lemma IsoBox.centerB_mem (hb : b.Valid) (hm : b.Mem x₁ α₁ x α) :
    b.centerB.Mem (contactCenter x₁ α₁) :=
  nbrCenterIv_mem false hb.1 hb.2.1 hm.1 hm.2.1

lemma IsoBox.centerC_mem (hb : b.Valid) (hm : b.Mem x₁ α₁ x α) :
    (b.centerC s).Mem (s.center x₁ α₁ x α) := by
  have hw := (zetaIv_mem s.i).mul (nbrCenterIv_mem s.rev hb.2.2.1 hb.2.2.2 hm.2.2.1 hm.2.2.2)
  obtain ⟨viaB, rev, i⟩ := s
  cases viaB
  · exact hw
  · exact (centerB_mem hb hm).add ((dirIv_mem hb.1 hb.2.1 hm.1).mul hw)

lemma IsoBox.vertexInside_sound (hb : b.Valid) (hm : b.Mem x₁ α₁ x α)
    (h : b.vertexInside s = true) : ¬ s.VertexOutside x₁ α₁ x α := by
  rintro ⟨k, hk⟩
  have hs := scale_pos
  have hw := (((centerB_mem hb hm).add ((dirIv_mem hb.1 hb.2.1 hm.1).mul (zetaIv_mem 2))).sub
    (centerC_mem (s := s) hb hm)).mul
      ((zetaIv_mem s.i).mul (nbrDirIv_mem s.rev hb.2.2.1 hb.2.2.2 hm.2.2.1)).conj
  have hz := zetaIv_mem k
  have h1 := Iv.mem_kappa.add ((hw.1.mul hz.1).add (hw.2.mul hz.2))
  have h2 : intLt 0 (Iv.kappa + ((((b.centerB.add ((dirIv b.A₁).mul (zetaIv 2))).sub
      (b.centerC s)).mul ((zetaIv s.i).mul (nbrDirIv s.rev b.A)).conj).re * (zetaIv k).re +
      (((b.centerB.add ((dirIv b.A₁).mul (zetaIv 2))).sub (b.centerC s)).mul
        ((zetaIv s.i).mul (nbrDirIv s.rev b.A)).conj).im * (zetaIv k).im)).lo = true := by
    simp only [vertexInside, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩ := h
    fin_cases k
    exacts [t0, t1, t2, t3, t4]
  have h3 := (Int.cast_pos (R := ℝ)).2 (intLt_iff.1 h2)
  have h4 := pos_of_mul_pos_left (h3.trans_le h1.1) hs.le
  have e (a c y : ℂ) : dot (a * c) y =
      (y * (starRingEnd ℂ) c).re * a.re + (y * (starRingEnd ℂ) c).im * a.im := by
    simp only [dot, mul_re, mul_im, conj_re, conj_im]; ring
  rw [e] at hk
  change 0 < kappa + (((contactCenter x₁ α₁ + contactDir α₁ * zeta ^ 2 - s.center x₁ α₁ x α) *
    (starRingEnd ℂ) (s.dir α)).re * _ + ((contactCenter x₁ α₁ + contactDir α₁ * zeta ^ 2 -
      s.center x₁ α₁ x α) * (starRingEnd ℂ) (s.dir α)).im * _) at h4
  linarith

lemma IsoBox.excludedByLength_sound (hb : b.Valid) (hm : b.Mem x₁ α₁ x α)
    (h : b.excludedByLength s = true) : ¬ IsIso s x₁ α₁ x α := by
  intro hI
  have hs := scale_pos
  have hB := centerB_mem hb hm
  have hC := centerC_mem (s := s) hb hm
  have hE := ContactType.distSqIv_mem hb.2.2.1 hb.2.2.2 hm.2.2.1 hm.2.2.2
  have hL₁ := ContactType.distSqIv_mem hb.1 hb.2.1 hm.1 hm.2.1
  have hz : ‖zeta ^ (s.i : ℕ)‖ = 1 := by
    rw [norm_pow, zeta_eq, Complex.norm_exp_ofReal_mul_I, one_pow]
  -- The third interval contains the square of `BC`, and the second one that of `AC`.
  have hL₂ : (bif s.viaB then (b.centerC s).normSq else ContactType.distSqIv b.A b.Y).Mem
      (‖contactCenter x₁ α₁‖ ^ 2) := by
    cases hv : s.viaB
    · have e : ‖s.center x₁ α₁ x α‖ = contactDist x α := by
        rw [Case.center, hv, ite_eq_right Bool.false_ne_true, norm_mul, hz, one_mul, norm_nbrCenter]
      rw [hI.norm_eq, e]; exact hE
    · rw [hI.norm_eq]; exact hC.normSq
  have hD : (bif s.viaB then ContactType.distSqIv b.A b.Y
      else (b.centerB.sub (b.centerC s)).normSq).Mem
      (‖contactCenter x₁ α₁ - s.center x₁ α₁ x α‖ ^ 2) := by
    cases hv : s.viaB
    · exact (hB.sub hC).normSq
    · have e : ‖contactCenter x₁ α₁ - s.center x₁ α₁ x α‖ = contactDist x α := by
        rw [Case.center, hv, ite_eq_left rfl, sub_add_cancel_left, norm_neg, norm_mul,
          norm_contactDir, one_mul, norm_mul, hz, one_mul, norm_nbrCenter]
      rw [e]; exact hE
  rw [← norm_contactCenter] at hL₁
  have hdet := (hB.1.mul hC.2).sub (hB.2.mul hC.1)
  have hfour := four_mul_det_sq hI.norm_eq
  have hle := pow_le_pow_left₀ (norm_nonneg _) hI.dist_le 2
  have hge := pow_le_pow_left₀ (mul_nonneg two_pos.le kappa_pos.le) hI.le_dist 2
  have hdet0 := hI.det_nonneg
  have harea := pow_le_pow_left₀ hdet0 hI.area_le 2
  change Iv.Mem _ (det (contactCenter x₁ α₁) (s.center x₁ α₁ x α)) at hdet
  simp only [excludedByLength, Bool.or_eq_true, intLt_iff, intMax_eq, intMin_eq] at h
  generalize (bif s.viaB then (b.centerC s).normSq else ContactType.distSqIv b.A b.Y) = L₂ at *
  generalize (bif s.viaB then ContactType.distSqIv b.A b.Y
    else (b.centerB.sub (b.centerC s)).normSq) = D at *
  generalize ContactType.distSqIv b.A₁ b.Y₁ = L₁ at *
  generalize b.centerB.re * (b.centerC s).im - b.centerB.im * (b.centerC s).re = Z at *
  generalize det (contactCenter x₁ α₁) (s.center x₁ α₁ x α) = d at *
  generalize ‖contactCenter x₁ α₁ - s.center x₁ α₁ x α‖ ^ 2 = u at *
  generalize ‖contactCenter x₁ α₁‖ ^ 2 = l at *
  have lo1 : ((max L₁.lo L₂.lo : ℤ) : ℝ) ≤ l * scale := by
    push_cast; exact max_le hL₁.1 hL₂.1
  have hi1 : l * scale ≤ ((min L₁.hi L₂.hi : ℤ) : ℝ) := by
    push_cast; exact le_min hL₁.2 hL₂.2
  have hk : ((2745169 : ℤ) : ℝ) ≤ u * scale := by
    have := kappa_bounds.1
    have h1 : (2.61802 : ℝ) ≤ u := by nlinarith
    rw [scale_cast]; push_cast; linarith
  have dm : ((max D.lo 2745169 : ℤ) : ℝ) ≤ u * scale := by
    rw [Int.cast_max]; exact max_le hD.1 hk
  have hul := mul_le_mul_of_nonneg_right hle hs.le
  rcases h with (((h | h) | h) | h) | h
  · have := (Int.cast_lt (R := ℝ)).2 h; linarith
  · have := (Int.cast_lt (R := ℝ)).2 h; linarith [hD.2]
  · have := (Int.cast_lt (R := ℝ)).2 h; linarith [hD.1]
  · have := (Int.cast_lt (R := ℝ)).2 h
    push_cast at this
    linarith [hdet.2, mul_nonneg hdet0 hs.le]
  · have h5 := (Int.cast_lt (R := ℝ)).2 h
    have d0 : (0 : ℝ) ≤ ((max D.lo 2745169 : ℤ) : ℝ) := by
      exact_mod_cast le_trans (by norm_num) (le_max_right D.lo 2745169)
    generalize max D.lo 2745169 = m at *
    generalize max L₁.lo L₂.lo = lo at *
    push_cast at h5
    -- The area increases with both lengths.
    have a1 : (m : ℝ) * (4 * lo - m) ≤ m * (4 * (l * scale) - m) :=
      mul_le_mul_of_nonneg_left (by linarith) d0
    have a2 := mul_nonneg (sub_nonneg.2 dm) (by linarith : 0 ≤ 4 * (l * scale) - u * scale - m)
    have a3 : u * scale * (4 * (l * scale) - u * scale) = 4 * d ^ 2 * scale ^ 2 := by
      rw [hfour]; ring
    have a4 : 16 * acrit ^ 2 * scale ≤ 27934800 := by
      have := acrit_bounds
      have h6 := pow_le_pow_left₀ (by linarith) this.2.le 2
      rw [scale_cast]; linarith
    have a5 := mul_le_mul_of_nonneg_right a4 hs.le
    have a6 := mul_le_mul_of_nonneg_right harea (sq_nonneg (scale : ℝ))
    linarith

lemma IsoBox.excluded_sound (hb : b.Valid) (hm : b.Mem x₁ α₁ x α) (h : b.excluded s = true) :
    ¬ IsIso s x₁ α₁ x α := by
  simp only [excluded, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨h1, h2⟩
  · exact excludedByLength_sound hb hm h
  · exact fun hI ↦ vertexInside_sound hb hm h2 (hI.outside h1)

lemma IsoBox.Mem.halves (hm : b.Mem x₁ α₁ x α) :
    b.halves.1.Mem x₁ α₁ x α ∨ b.halves.2.Mem x₁ α₁ x α := by
  obtain ⟨hA₁, hY₁, hA, hY⟩ := hm
  simp only [IsoBox.halves, cond_eq_ite]
  split_ifs
  · rcases le_total α₁ (angle ((b.A₁.lo + b.A₁.hi) / 2)) with h | h
    · exact .inl ⟨⟨hA₁.1, h⟩, hY₁, hA, hY⟩
    · exact .inr ⟨⟨h, hA₁.2⟩, hY₁, hA, hY⟩
  · rcases le_total (x₁ / (2 * sigma) * scale) (((b.Y₁.lo + b.Y₁.hi) / 2 : ℤ) : ℝ) with h | h
    · exact .inl ⟨hA₁, ⟨hY₁.1, h⟩, hA, hY⟩
    · exact .inr ⟨hA₁, ⟨h, hY₁.2⟩, hA, hY⟩
  · rcases le_total α (angle ((b.A.lo + b.A.hi) / 2)) with h | h
    · exact .inl ⟨hA₁, hY₁, ⟨hA.1, h⟩, hY⟩
    · exact .inr ⟨hA₁, hY₁, ⟨h, hA.2⟩, hY⟩
  · rcases le_total (x / (2 * sigma) * scale) (((b.Y.lo + b.Y.hi) / 2 : ℤ) : ℝ) with h | h
    · exact .inl ⟨hA₁, hY₁, hA, hY.1, h⟩
    · exact .inr ⟨hA₁, hY₁, hA, h, hY.2⟩

lemma IsoBox.Valid.halves (hb : b.Valid) (h₁ : b.A₁.lo ≤ b.A₁.hi) (h : b.A.lo ≤ b.A.hi) :
    b.halves.1.Valid ∧ b.halves.2.Valid := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  simp only [IsoBox.halves, cond_eq_ite]
  split_ifs <;> dsimp only [IsoBox.Valid] <;> omega

lemma IsoBox.check_sound (n : ℕ) (hb : b.Valid) (hm : b.Mem x₁ α₁ x α)
    (h : b.check s n = true) : ¬ IsIso s x₁ α₁ x α := by
  induction n generalizing b with
  | zero => exact excluded_sound hb hm h
  | succ n ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact excluded_sound hb hm h
    · obtain ⟨v1, v2⟩ := hb.halves hm.1.le hm.2.2.1.le
      rcases hm.halves with h' | h'
      · exact ih v1 h' h1
      · exact ih v2 h' h2

end

lemma IsoBox.check_viaB (rev : Bool) (i : Fin 5) (mid : Bool) :
    (IsoBox.full mid).check ⟨true, rev, i⟩ 25 = true := by
  revert rev i mid; decide +kernel

lemma IsoBox.check_pointer (i : Fin 5) (mid : Bool) :
    (IsoBox.full mid).check ⟨false, false, i⟩ 25 = true := by
  revert i mid; decide +kernel

lemma IsoBox.check_receptor_three_mid :
    (IsoBox.full true).check ⟨false, true, 3⟩ 25 = true := by
  decide +kernel

lemma IsoBox.check_receptor (i : Fin 5) (mid : Bool) (h : i ≠ 3 ∨ mid = false) :
    (IsoBox.full mid).check ⟨false, true, i⟩ 25 = true := by
  revert i mid; decide +kernel

/-- The computation, which the kernel of Lean carries out, in four parts. -/
lemma IsoBox.check_full (s : Case) (mid : Bool) : (IsoBox.full mid).check s 25 = true := by
  obtain ⟨viaB, rev, i⟩ := s
  cases viaB
  · cases rev
    · exact check_pointer i mid
    · by_cases h : i ≠ 3 ∨ mid = false
      · exact check_receptor i mid h
      · push Not at h
        obtain ⟨rfl, h2⟩ := h
        rw [Bool.eq_true_of_not_eq_false h2]; exact check_receptor_three_mid
  · exact check_viaB rev i mid

lemma IsoBox.full_valid (mid : Bool) : (IsoBox.full mid).Valid := by
  unfold IsoBox.Valid; revert mid; decide

/-- The conditions are contradictory. -/
lemma not_isIso (s : Case) {x₁ α₁ x α : ℝ} (h₁ : EdgeCoord x₁ α₁) (hx : x ∈ Icc 0 (2 * sigma))
    (hα : α ∈ Icc 0 (2 * Real.pi / 5)) : ¬ IsIso s x₁ α₁ x α := by
  have hσ : 0 < 2 * sigma := mul_pos two_pos sigma_pos
  have hs := scale_pos
  have h0 : angle 0 = 0 := by simp [angle]
  have half : ((scale / 2 : ℤ) : ℝ) = 1 / 2 * scale := by norm_num [scale]
  have hY : (⟨0, scale⟩ : Iv).Mem (x / (2 * sigma)) :=
    ⟨Int.cast_zero.trans_le (mul_nonneg (div_nonneg hx.1 hσ.le) hs.le),
      mul_le_of_le_one_left hs.le ((div_le_one hσ).2 hx.2)⟩
  have hA : (⟨0, 2 * scale⟩ : Arc).Mem α :=
    ⟨h0.trans_le hα.1, hα.2.trans_eq ContactType.angle_two_scale.symm⟩
  rcases h₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have e : sigma / (2 * sigma) = 1 / 2 := by
      rw [div_eq_div_iff hσ.ne' two_ne_zero]; ring
    refine IsoBox.check_sound 25 (IsoBox.full_valid true) ⟨⟨h0.trans_le h1.1,
      h1.2.trans_eq ContactType.angle_scale.symm⟩, ?_, hA, hY⟩ (IsoBox.check_full s true)
    rw [e]; exact ⟨half.le, half.ge⟩
  · refine IsoBox.check_sound 25 (IsoBox.full_valid false)
      ⟨⟨h0.le, h0.ge⟩, ⟨?_, ?_⟩, hA, hY⟩ (IsoBox.check_full s false)
    · exact Int.cast_zero.trans_le (mul_nonneg (div_nonneg h1.1 hσ.le) hs.le)
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hs.le) half.ge
      rw [div_le_iff₀ hσ]; linarith [h1.2]

/-- The calculation for one orientation of the triangle. -/
lemma acrit_lt_of_isosceles_of_pos {A B C : Placed} {n : ℂ} (nAC : NonOverlap A C)
    (nBC : NonOverlap B C) (hl : LockedBy n A B)
    (ht : Touch A C ∨ Touch B C) (hd : dist A.center B.center = dist A.center C.center)
    (hle : dist B.center C.center ≤ dist A.center C.center)
    (hn : det (B.center - A.center) n ≤ 0)
    (hpos : 0 ≤ det (B.center - A.center) (C.center - A.center)) :
    acrit < det (B.center - A.center) (C.center - A.center) / 2 := by
  by_contra! hle'
  obtain ⟨j, k, x₁, α₁, hP, hE⟩ := hl.exists_pointsAt hn
  obtain ⟨u, hu⟩ : ∃ u, u = (A.rot : ℂ) * stdVertex j := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := hu ▸ norm_rot_mul_stdVertex A j
  have eB : B.center - A.center = u * contactCenter x₁ α₁ := by
    rw [hP.center_eq, hu]; ring
  have eB' : (B.rot : ℂ) * stdVertex k = u * contactDir α₁ := by rw [hP.dir_eq, hu]
  -- It is enough to find the coordinates of `C`.
  suffices h : ∃ (s : Case) (x α : ℝ), x ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (2 * Real.pi / 5) ∧
      C.center - A.center = u * s.center x₁ α₁ x α ∧
      (s.viaB = false → s.VertexOutside x₁ α₁ x α) by
    obtain ⟨s, x, α, hx, hα, eC, ho⟩ := h
    have eBC : B.center - C.center = u * (contactCenter x₁ α₁ - s.center x₁ α₁ x α) := by
      rw [mul_sub, ← eB, ← eC]; ring
    have nBC' := Placed.two_kappa_le_dist nBC
    rw [dist_comm A.center, dist_comm A.center, dist_eq_norm, dist_eq_norm, eB, eC, norm_mul,
      norm_mul, hu1, one_mul, one_mul] at hd
    rw [dist_eq_norm, eBC, norm_mul, hu1, one_mul] at hle nBC'
    rw [dist_comm, dist_eq_norm, eC, norm_mul, hu1, one_mul, ← hd] at hle
    rw [eB, eC, det_mul_left hu1] at hpos hle'
    exact not_isIso s hE hx hα ⟨hd, nBC', hle, hpos, ho, by linarith⟩
  rcases ht with ht | ht
  · obtain ⟨rev, i, l, x, hx, α, hα, h1, h2⟩ := exists_nbr nAC ht j
    have eC : C.center - A.center = u * (Case.mk false rev i).center x₁ α₁ x α := by
      rw [h1, hu, Case.center, ite_eq_right Bool.false_ne_true]; ring
    refine ⟨⟨false, rev, i⟩, x, α, hx, hα, eC, fun _ ↦ ?_⟩
    obtain ⟨m, hm⟩ := nBC.exists_dot_vert_le (k + 2) l
    refine ⟨m, le_of_eq_of_le ?_ hm⟩
    have e1 : zeta ^ (m : ℕ) * ((C.rot : ℂ) * stdVertex l) =
        u * (zeta ^ (m : ℕ) * (Case.mk false rev i).dir α) := by
      rw [h2, ← hu, Case.dir]; ring
    have e2 : B.vert (k + 2) - C.center = u * (contactCenter x₁ α₁ + contactDir α₁ * zeta ^ 2 -
        (Case.mk false rev i).center x₁ α₁ x α) := by
      rw [vert_add, show ((2 : Fin 5) : ℕ) = 2 from rfl, eB']
      linear_combination eB - eC
    rw [e1, e2, dot_mul_left _ _ _ hu1]
  · obtain ⟨rev, i, l, x, hx, α, hα, h1, -⟩ := exists_nbr nBC ht k
    refine ⟨⟨true, rev, i⟩, x, α, hx, hα, ?_, fun h ↦ absurd h (by simp)⟩
    rw [Case.center, ite_eq_left rfl, h1, eB']
    linear_combination eB

/-- Stage 2 of the proof of the dimer theorem. There is no subcritical triangle with the following
properties. The edges `AB` and `AC` have the same length, and `BC` is not longer. An edge of `B`
lies on a line with normal `n` which separates `A` from `B`, and the midpoint of this edge belongs
to `A`. The pentagon `C` touches `A` or `B`. The normal `n` does not point to the side of the ray
`AB` on which `C` lies, so that a translation of `B` along the line towards `C` does not shorten
`AB`. -/
theorem acrit_lt_of_isosceles {A B C : Placed} {n : ℂ} (nAC : NonOverlap A C)
    (nBC : NonOverlap B C) (hl : LockedBy n A B)
    (ht : Touch A C ∨ Touch B C) (hd : dist A.center B.center = dist A.center C.center)
    (hle : dist B.center C.center ≤ dist A.center C.center)
    (hn : det (B.center - A.center) n * det (B.center - A.center) (C.center - A.center) ≤ 0) :
    acrit < |cross A.center B.center C.center| / 2 := by
  rw [cross_eq_det]
  rcases lt_trichotomy (det (B.center - A.center) (C.center - A.center)) 0 with h | h | h
  · -- We reflect the pentagons.
    have hc (P Q : Placed) : P.mirror.center - Q.mirror.center =
        (starRingEnd ℂ) (P.center - Q.center) := (map_sub _ _ _).symm
    have hdist (P Q : Placed) : dist P.mirror.center Q.mirror.center =
        dist P.center Q.center := by
      rw [dist_eq_norm, hc, Complex.norm_conj, dist_eq_norm]
    have key := acrit_lt_of_isosceles_of_pos nAC.mirror nBC.mirror hl.mirror
      (ht.imp Touch.mirror Touch.mirror) (by rw [hdist, hdist, hd]) (by rwa [hdist, hdist])
      (by rw [hc, det_conj]; exact neg_nonpos.2 (nonneg_of_mul_nonpos_left hn h))
      (by rw [hc, hc, det_conj]; linarith)
    rw [hc, hc, det_conj] at key
    rwa [abs_of_neg h]
  · -- The centres are not on a line.
    exfalso
    have h1 : ‖B.center - A.center‖ = ‖C.center - A.center‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, hd, dist_comm]
    have h2 := four_mul_det_sq h1
    have h3 := Placed.two_kappa_le_dist nBC
    rw [dist_comm A.center, dist_eq_norm, dist_eq_norm, ← h1] at hle
    rw [dist_eq_norm] at h3
    rw [h, sub_sub_sub_cancel_right] at h2
    have h4 : 0 < ‖B.center - C.center‖ := by linarith [kappa_pos]
    have h5 := pow_le_pow_left₀ h4.le hle 2
    have h6 := pow_pos h4 2
    nlinarith [mul_pos h6 (by linarith : 0 < 4 * ‖B.center - A.center‖ ^ 2 -
      ‖B.center - C.center‖ ^ 2)]
  · rw [abs_of_pos h]
    exact acrit_lt_of_isosceles_of_pos nAC nBC hl ht hd hle
      (nonpos_of_mul_nonpos_left hn h) h.le

end PentagonPacking
