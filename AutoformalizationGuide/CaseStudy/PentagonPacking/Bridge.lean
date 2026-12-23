/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Geometry.Euclidean.Triangle
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ClusterStructure
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ComputerResults
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Delaunay
public import AutoformalizationGuide.CaseStudy.PentagonPacking.VolumeTriangle

/-!
# From Delaunay triangulations to edge-length data

Sections 7–10 are carried out for `EdgeData` satisfying `EdgeData.ClusterHyps`. Here we show
that a Delaunay triangulation of a saturated packing gives such data, assuming
`ComputerResults` and `DimerTheorem`, and deduce Theorem 2.15 for it.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set EuclideanGeometry Metric

/-! ### Elementary geometry of a triangle -/

/-- `abc = 4 R · area`, for a circle through the vertices. -/
lemma mul_dist_eq {a b c o : ℂ} {R : ℝ} (h : 0 < cross a b c) (ha : dist a o = R)
    (hb : dist b o = R) (hc : dist c o = R) :
    dist b c * dist c a * dist a b = 2 * R * cross a b c := by
  have hR : 0 ≤ R := ha ▸ dist_nonneg
  have norm_sq {z : ℂ} (hz : dist z o = R) :
      (z - o) * (starRingEnd ℂ) (z - o) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz]; push_cast; rfl
  have h1 := norm_sq ha; have h2 := norm_sq hb; have h3 := norm_sq hc
  have hcr : 2 * Complex.I * (cross a b c : ℂ) =
      (starRingEnd ℂ) (a - o) * (b - o) - (a - o) * (starRingEnd ℂ) (b - o) +
      ((starRingEnd ℂ) (b - o) * (c - o) - (b - o) * (starRingEnd ℂ) (c - o)) +
      ((starRingEnd ℂ) (c - o) * (a - o) - (c - o) * (starRingEnd ℂ) (a - o)) := by
    apply Complex.ext <;> simp [cross] <;> ring
  -- In terms of `A = a - o` etc., `2 i · cross · A B C = R² (A - B) (B - C) (A - C)`.
  have key : 2 * Complex.I * (cross a b c : ℂ) * ((a - o) * (b - o) * (c - o)) =
      -((R : ℂ) ^ 2 * ((b - c) * (c - a) * (a - b))) := by
    rw [hcr]
    linear_combination ((b - o) ^ 2 * (c - o) - (c - o) ^ 2 * (b - o)) * h1 +
      ((c - o) ^ 2 * (a - o) - (a - o) ^ 2 * (c - o)) * h2 +
      ((a - o) ^ 2 * (b - o) - (b - o) ^ 2 * (a - o)) * h3
  have hn := congrArg norm key
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg h.le, Real.norm_of_nonneg hR, ← dist_eq_norm, ha, hb, hc] at hn
  have hR0 : 0 < R := by
    refine hR.lt_of_ne' fun h0 ↦ ?_
    subst h0
    rw [dist_eq_zero] at ha hb
    rw [ha, hb] at h; simp [cross] at h
  have : R ^ 2 * (dist b c * dist c a * dist a b) = R ^ 2 * (2 * R * cross a b c) := by
    rw [← hn]; ring
  exact mul_left_cancel₀ (by positivity) this

/-- Cotangents with nonnegative sum have cosines with nonnegative sum. -/
lemma cos_add_nonneg {p q p' q' L L' : ℝ} (hq : 0 < q) (hq' : 0 < q') (hL : 0 < L) (hL' : 0 < L')
    (h : L ^ 2 = p ^ 2 + q ^ 2) (h' : L' ^ 2 = p' ^ 2 + q' ^ 2) (hs : 0 ≤ p * q' + p' * q) :
    0 ≤ p / L + p' / L' := by
  have aux : ∀ {p q p' q' L L' : ℝ}, 0 < q → 0 < q' → 0 < L → 0 < L' → L ^ 2 = p ^ 2 + q ^ 2 →
      L' ^ 2 = p' ^ 2 + q' ^ 2 → 0 ≤ p * q' + p' * q → p' < 0 → 0 ≤ p * L' + p' * L := by
    intro p q p' q' L L' hq hq' hL hL' h h' hs hp'
    have hp : 0 < p := by
      by_contra! hp; nlinarith [mul_pos_of_neg_of_neg hp' (neg_neg_of_pos hq)]
    have h1 : (-p' * q) ^ 2 ≤ (p * q') ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have h2 : (-p' * L) ^ 2 ≤ (p * L') ^ 2 := by
      rw [mul_pow, mul_pow, h, h']; nlinarith
    have := (pow_le_pow_iff_left₀ (by nlinarith) (by positivity) two_ne_zero).1 h2
    linarith
  rw [div_add_div _ _ hL.ne' hL'.ne']
  refine div_nonneg ?_ (by positivity)
  rcases lt_or_ge p' 0 with hp' | hp'
  · have := aux hq hq' hL hL' h h' hs hp'; linarith
  rcases lt_or_ge p 0 with hp | hp
  · have := aux hq' hq hL' hL h' h (by linarith) hp; linarith
  · positivity

/-- The Delaunay condition for two triangles with a common edge `u v`, in terms of the angles
opposite to it. -/
lemma delaunay_cos {c d u v o : ℂ} {R : ℝ} (h : 0 < cross c u v) (h' : 0 < cross d v u)
    (hc : dist c o = R) (hu : dist u o = R) (hv : dist v o = R) (hd : R ≤ dist d o) :
    0 ≤ (dist v c ^ 2 + dist c u ^ 2 - dist u v ^ 2) / (2 * dist v c * dist c u) +
      (dist u d ^ 2 + dist d v ^ 2 - dist u v ^ 2) / (2 * dist u d * dist d v) := by
  have hcu : 0 < dist c u := dist_pos.2 (by rintro rfl; simp [cross] at h)
  have hvc : 0 < dist v c := dist_pos.2 (by rintro rfl; unfold cross at h; linarith)
  have hdv : 0 < dist d v := dist_pos.2 (by rintro rfl; simp [cross] at h')
  have hud : 0 < dist u d := dist_pos.2 (by rintro rfl; unfold cross at h'; linarith)
  -- The dot products at `c` and `d`.
  set p := (u.re - c.re) * (v.re - c.re) + (u.im - c.im) * (v.im - c.im) with hp
  set p' := (u.re - d.re) * (v.re - d.re) + (u.im - d.im) * (v.im - d.im) with hp'
  have e1 : dist v c ^ 2 + dist c u ^ 2 - dist u v ^ 2 = 2 * p := by
    simp only [dist_sq_eq, hp]; ring
  have e2 : dist u d ^ 2 + dist d v ^ 2 - dist u v ^ 2 = 2 * p' := by
    simp only [dist_sq_eq, hp']; ring
  have hs : 0 ≤ p * cross d v u + p' * cross c u v := by
    have hd2 : 0 ≤ dist d o ^ 2 - R ^ 2 := by
      have := pow_le_pow_left₀ (hc ▸ dist_nonneg) hd 2; linarith
    have c2 : dist c o ^ 2 = R ^ 2 := by rw [hc]
    have u2 : dist u o ^ 2 = R ^ 2 := by rw [hu]
    have v2 : dist v o ^ 2 = R ^ 2 := by rw [hv]
    have : p * cross d v u + p' * cross c u v = cross c u v * (dist d o ^ 2 - R ^ 2) := by
      rw [dist_sq_eq] at c2 u2 v2 ⊢
      rw [hp, hp']
      unfold cross at *
      linear_combination
        (-((v.re - u.re) * (d.im - u.im) - (v.im - u.im) * (d.re - u.re))) * c2 -
        ((c.re - v.re) * (d.im - v.im) - (c.im - v.im) * (d.re - v.re)) * u2 -
        ((u.re - c.re) * (d.im - c.im) - (u.im - c.im) * (d.re - c.re)) * v2
    rw [this]; exact mul_nonneg h.le hd2
  have key := cos_add_nonneg h h' (mul_pos hvc hcu) (mul_pos hud hdv) (p := p) (p' := p')
    (by rw [mul_pow, dist_sq_eq, dist_sq_eq]; unfold cross; ring)
    (by rw [mul_pow, dist_sq_eq, dist_sq_eq]; unfold cross; ring) hs
  rw [e1, e2, mul_assoc, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
    mul_div_mul_left _ _ two_ne_zero]
  exact key

/-- An angle is greater than `π/2` iff the opposite edge is longer than for a right angle. -/
lemma obtuse_iff {a b c : ℂ} (hab : a ≠ b) (hcb : c ≠ b) :
    Real.pi / 2 < ∠ a b c ↔ dist c b ^ 2 + dist a b ^ 2 < dist a c ^ 2 := by
  have h := EuclideanGeometry.law_cos
    a b c
  have h1 : 0 < dist a b * dist c b := mul_pos (dist_pos.2 hab) (dist_pos.2 hcb)
  constructor
  · intro ho
    have := Real.cos_neg_of_pi_div_two_lt_of_lt ho
      (by linarith [EuclideanGeometry.angle_le_pi a b c, Real.pi_pos])
    nlinarith
  · intro ho
    by_contra! hle
    have := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [EuclideanGeometry.angle_nonneg a b c, Real.pi_pos], hle⟩
    nlinarith

namespace DelaunayTriangulation

variable {X : Set ℂ} (D : DelaunayTriangulation X) (pent : ℂ → Placed)

/-- The edge-length data of a Delaunay triangulation. The pentagons `pent` are used only for
the relation of large angles. -/
noncomputable def toEdgeData : EdgeData D.ι where
  len t i := dist (D.pt t (i + 1)) (D.pt t (i + 2))
  nb := D.nb
  ret := D.ret
  nb_ret := D.nb_ret
  ret_ret := D.ret_ret
  len_ret t i := by rw [D.pt_nb_left, D.pt_nb_right, dist_comm]
  nb_ne := D.nb_ne
  nb_injective := D.nb_injective
  long := D.long
  len_le_long := D.dist_le_long
  Large t i := PTriangle.LargeAngle (pent (D.pt t (i + 2))) (pent (D.pt t (i + 1)))
  large_asymm t i h h' := by
    rw [D.pt_nb_left, D.pt_nb_right] at h'
    unfold PTriangle.LargeAngle at h h'
    have : ((((pent (D.pt t (i + 1))).rot : ℂ) *
        (starRingEnd ℂ) ((pent (D.pt t (i + 2))).rot : ℂ)) ^ 5) =
        (starRingEnd ℂ) ((((pent (D.pt t (i + 2))).rot : ℂ) *
        (starRingEnd ℂ) ((pent (D.pt t (i + 1))).rot : ℂ)) ^ 5) := by
      simp [mul_comm]
    rw [this, Complex.conj_im] at h'
    linarith

lemma area_eq_cross (t : D.ι) :
    (volume (D.hull t)).toReal = cross (D.pt t 0) (D.pt t 1) (D.pt t 2) / 2 := by
  have h := D.ccw t
  rw [hull, volume_tri, abs_of_pos h, ENNReal.toReal_ofReal (by positivity)]

lemma cross_eq_heron (t : D.ι) : cross (D.pt t 0) (D.pt t 1) (D.pt t 2) / 2 =
    (D.toEdgeData pent).toTriangleData.area t := cross_div_two (D.ccw t).le

/-- The combinatorial data computed from the edge lengths agree with the geometric ones. -/
lemma toTriangleData_eq : (D.toEdgeData pent).toTriangleData = D.toTriangleData := by
  have h1 : (D.toEdgeData pent).toTriangleData.area = D.toTriangleData.area := by
    funext t; rw [← D.cross_eq_heron, ← D.area_eq_cross]; rfl
  have h2 : (D.toEdgeData pent).toTriangleData.longestEdge = D.toTriangleData.longestEdge := by
    funext t
    exact le_antisymm (le_ciSup (f := fun i ↦ dist (D.pt t (i + 1)) (D.pt t (i + 2)))
      (finite_range _).bddAbove (D.long t)) (ciSup_le (D.dist_le_long t))
  have h3 : (D.toEdgeData pent).toTriangleData.IsObtuse = D.toTriangleData.IsObtuse := by
    funext t
    refine propext (exists_congr fun i ↦ ?_)
    have a1 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have a2 : i + 1 + 2 = i := by rw [add_assoc]; exact add_zero i
    have a3 : i + 2 + 1 = i := by rw [add_assoc]; exact add_zero i
    have a4 : i + 2 + 2 = i + 1 := by rw [add_assoc]; rfl
    have ne1 : D.pt t (i + 1) ≠ D.pt t i := (D.pt_injective t).ne (by clear * -; revert i; decide)
    have ne2 : D.pt t (i + 2) ≠ D.pt t i := (D.pt_injective t).ne (by clear * -; revert i; decide)
    rw [obtuse_iff ne1 ne2]
    change dist (D.pt t (i + 1 + 1)) (D.pt t (i + 1 + 2)) ^ 2 +
      dist (D.pt t (i + 2 + 1)) (D.pt t (i + 2 + 2)) ^ 2 < _ ↔ _
    rw [a1, a2, a3, a4, dist_comm (D.pt t i)]
    rfl
  have h4 : (D.toEdgeData pent).toTriangleData.attach = D.toTriangleData.attach := rfl
  cases h : (D.toEdgeData pent).toTriangleData
  cases h' : D.toTriangleData
  simp only [h, h'] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

end DelaunayTriangulation

/-! ### The hypotheses of Sections 7–10 -/

section

variable {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (hsat : IsSaturated 𝔓)
  (D : DelaunayTriangulation (centers 𝔓)) {pent : ℂ → Placed}
  (hp1 : ∀ c ∈ centers 𝔓, (pent c).toSet ∈ 𝔓) (hp2 : ∀ c ∈ centers 𝔓, (pent c).center = c)

include h𝔓 hp1 hp2 in
lemma disjoint_pent {c d : ℂ} (hc : c ∈ centers 𝔓) (hd : d ∈ centers 𝔓) (h : c ≠ d) :
    Disjoint (interior (pent c).toSet) (interior (pent d).toSet) :=
  h𝔓.disjoint_interior (hp1 c hc) (hp1 d hd) fun he ↦ h (by
    rw [← hp2 c hc, ← hp2 d hd]; exact Placed.center_eq he)

/-- The three pentagons at the vertices of a Delaunay triangle. -/
noncomputable def toPTriangle (t : D.ι) : PTriangle where
  P i := pent (D.pt t i)
  ccw := by
    rw [hp2 _ (D.pt_mem t 0), hp2 _ (D.pt_mem t 1), hp2 _ (D.pt_mem t 2)]; exact D.ccw t
  disjoint_interior i j hij :=
    disjoint_pent h𝔓 hp1 hp2 (D.pt_mem t i) (D.pt_mem t j) ((D.pt_injective t).ne hij)

lemma toPTriangle_len (t : D.ι) (i : Fin 3) :
    (toPTriangle h𝔓 D hp1 hp2 t).len i = (D.toEdgeData pent).len t i := by
  change dist (pent _).center (pent _).center = _
  rw [hp2 _ (D.pt_mem _ _), hp2 _ (D.pt_mem _ _)]; rfl

lemma toPTriangle_area (t : D.ι) :
    (toPTriangle h𝔓 D hp1 hp2 t).area = (D.toEdgeData pent).toTriangleData.area t := by
  rw [← D.cross_eq_heron]
  change cross (pent _).center (pent _).center (pent _).center / 2 = _
  rw [hp2 _ (D.pt_mem _ _), hp2 _ (D.pt_mem _ _), hp2 _ (D.pt_mem _ _)]

lemma toPTriangle_isObtuse (t : D.ι) :
    (toPTriangle h𝔓 D hp1 hp2 t).IsObtuse ↔ (D.toEdgeData pent).toTriangleData.IsObtuse t := by
  unfold PTriangle.IsObtuse
  simp only [toPTriangle_len]
  rfl

lemma toPTriangle_adj (t : D.ι) (i : Fin 3) : (toPTriangle h𝔓 D hp1 hp2 t).Adj i
    (toPTriangle h𝔓 D hp1 hp2 (D.nb t i)) (D.ret t i) :=
  ⟨congrArg pent (D.pt_nb_left t i), congrArg pent (D.pt_nb_right t i)⟩

lemma toPTriangle_attaches {t s : D.ι} (h : (D.toEdgeData pent).toTriangleData.attach t = s) :
    (toPTriangle h𝔓 D hp1 hp2 t).Attaches (D.long t) (toPTriangle h𝔓 D hp1 hp2 s)
      ((D.toEdgeData pent).slot t) := by
  subst h
  refine ⟨toPTriangle_adj h𝔓 D hp1 hp2 t _, fun k ↦ ?_⟩
  rw [toPTriangle_len, toPTriangle_len]; exact D.dist_le_long t k

lemma toPTriangle_isPseudoDimer {t s : D.ι}
    (h : (D.toEdgeData pent).toTriangleData.IsPseudoDimer t s) :
    PTriangle.IsPseudoDimer (toPTriangle h𝔓 D hp1 hp2 t) (D.long t)
      (toPTriangle h𝔓 D hp1 hp2 s) ((D.toEdgeData pent).slot t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rwa [toPTriangle_isObtuse], by rwa [toPTriangle_isObtuse],
    toPTriangle_attaches h𝔓 D hp1 hp2 h3, by rw [toPTriangle_area]; exact h4,
    ⟨D.long s, fun he ↦ h5 ?_, ?_⟩, by rwa [toPTriangle_area, toPTriangle_area]⟩
  · have := (D.toEdgeData pent).nb_slot h3
    rw [← he] at this; exact this
  · rw [toPTriangle_len, toPTriangle_len]; exact D.dist_le_long s _

lemma toPTriangle_isDimerPair {t s : D.ι}
    (h : (D.toEdgeData pent).toTriangleData.IsDimerPair t s) :
    PTriangle.IsDimerPair (toPTriangle h𝔓 D hp1 hp2 t) (D.long t)
      (toPTriangle h𝔓 D hp1 hp2 s) ((D.toEdgeData pent).slot t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k1 := toPTriangle_attaches h𝔓 D hp1 hp2 h3
  have k2 := toPTriangle_attaches h𝔓 D hp1 hp2 h5
  have e : D.long s = (D.toEdgeData pent).slot t :=
    D.nb_injective s (h5.trans ((D.toEdgeData pent).nb_slot h3).symm)
  have e' : D.long t = (D.toEdgeData pent).slot s :=
    D.nb_injective t (h3.trans ((D.toEdgeData pent).nb_slot h5).symm)
  rw [e, ← e'] at k2
  exact ⟨by rwa [toPTriangle_isObtuse], by rwa [toPTriangle_isObtuse], k1, k2,
    by rw [toPTriangle_area]; exact h4, by rwa [toPTriangle_area, toPTriangle_area]⟩

include h𝔓 hsat hp1 hp2 in
/-- A Delaunay triangulation of a saturated packing satisfies the hypotheses of the cluster
argument. -/
theorem clusterHyps (H : ComputerResults) (Hd : DimerTheorem) :
    (D.toEdgeData pent).ClusterHyps := by
  have hA := toPTriangle_area h𝔓 D hp1 hp2
  have hL := toPTriangle_len h𝔓 D hp1 hp2
  have hO := toPTriangle_isObtuse h𝔓 D hp1 hp2
  constructor
  · intro t i
    exact two_kappa_le_dist h𝔓 (D.pt_mem t _) (D.pt_mem t _)
      ((D.pt_injective t).ne (by clear * -; revert i; decide))
  · intro t
    have h := D.ccw t
    have := four_cross_sq (D.pt t 0) (D.pt t 1) (D.pt t 2)
    change 0 < heronSq (dist (D.pt t 1) (D.pt t 2) ^ 2) (dist (D.pt t 2) (D.pt t 0) ^ 2)
      (dist (D.pt t 0) (D.pt t 1) ^ 2)
    rw [← this]; positivity
  · intro t
    rw [← D.cross_eq_heron]
    have h := mul_dist_eq (D.ccw t) (D.dist_cc t 0) (D.dist_cc t 1) (D.dist_cc t 2)
    have hR := circumradius_le_two h𝔓 hsat D t
    change dist (D.pt t 1) (D.pt t 2) * dist (D.pt t 2) (D.pt t 0) *
      dist (D.pt t 0) (D.pt t 1) ≤ _
    rw [h]
    nlinarith [D.ccw t]
  · intro t i
    have a1 (i : Fin 3) : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have a2 (i : Fin 3) : i + 1 + 2 = i := by rw [add_assoc]; exact add_zero i
    have a3 (i : Fin 3) : i + 2 + 1 = i := by rw [add_assoc]; exact add_zero i
    have a4 (i : Fin 3) : i + 2 + 2 = i + 1 := by rw [add_assoc]; rfl
    have h' := D.cross_pos (D.nb t i) (D.ret t i)
    rw [D.pt_nb_left, D.pt_nb_right] at h'
    have := delaunay_cos (D.cross_pos t i) h' (D.dist_cc t i) (D.dist_cc t _) (D.dist_cc t _)
      (D.le_dist_cc t _ (D.pt_mem _ _))
    change 0 ≤ (dist (D.pt t (i + 1 + 1)) (D.pt t (i + 1 + 2)) ^ 2 +
      dist (D.pt t (i + 2 + 1)) (D.pt t (i + 2 + 2)) ^ 2 - _) /
      (2 * dist (D.pt t (i + 1 + 1)) (D.pt t (i + 1 + 2)) *
        dist (D.pt t (i + 2 + 1)) (D.pt t (i + 2 + 2))) +
      (dist (D.pt (D.nb t i) (D.ret t i + 1 + 1)) (D.pt (D.nb t i) (D.ret t i + 1 + 2)) ^ 2 +
      dist (D.pt (D.nb t i) (D.ret t i + 2 + 1)) (D.pt (D.nb t i) (D.ret t i + 2 + 2)) ^ 2 - _) /
      (2 * dist (D.pt (D.nb t i) (D.ret t i + 1 + 1)) (D.pt (D.nb t i) (D.ret t i + 1 + 2)) *
        dist (D.pt (D.nb t i) (D.ret t i + 2 + 1)) (D.pt (D.nb t i) (D.ret t i + 2 + 2)))
    rw [a1, a2, a3, a4, a1, a2, a3, a4, D.pt_nb_left, D.pt_nb_right]
    exact this
  · intro t ht
    rw [← hA]; exact H.acrit_lt_of_short _ fun i ↦ by rw [hL]; exact ht i
  · intro t ht
    rw [← hA]; exact H.aZero_lt _ (by rwa [hO])
  · intro t s h
    have := H.pseudo_shared _ _ _ _ (toPTriangle_isPseudoDimer h𝔓 D hp1 hp2 h)
    rwa [hL] at this
  · intro t s h
    obtain ⟨k, hk⟩ := H.pseudo_egressive _ _ _ _ (toPTriangle_isPseudoDimer h𝔓 D hp1 hp2 h)
    rw [hL] at hk
    exact hk.trans_le (D.dist_le_long s k)
  · intro t s h
    rw [← hA, ← hA]
    exact H.pseudo_area _ _ _ _ (toPTriangle_isPseudoDimer h𝔓 D hp1 hp2 h)
  · intro t s h ho
    rw [← hA, ← hA, ← hA]
    refine H.pseudo_area3 _ _ _ _ _ (D.long s) _ (toPTriangle_isPseudoDimer h𝔓 D hp1 hp2 h)
      (fun he ↦ h.2.2.2.2.1 ?_) (toPTriangle_attaches h𝔓 D hp1 hp2 rfl) (by rwa [hO])
    have := (D.toEdgeData pent).nb_slot h.2.2.1
    rw [← he] at this; exact this
  · intro s t t' hne h0 h1 h2 h3 h4 h5 h6
    rw [← hA, ← hA, ← hA]
    refine H.pent3 _ _ _ _ _ _ _ (by rwa [hO]) (by rwa [hO]) (by rwa [hO])
      (toPTriangle_attaches h𝔓 D hp1 hp2 h3) (toPTriangle_attaches h𝔓 D hp1 hp2 h4)
      (fun he ↦ hne ?_) (by rw [hA]; exact h5) (by rw [hA]; exact h6)
    rw [← (D.toEdgeData pent).nb_slot h3, ← (D.toEdgeData pent).nb_slot h4, he]
  · intro s h0 h
    rw [← hA, ← hA, ← hA, ← hA]
    refine H.pent4 _ (fun j ↦ toPTriangle h𝔓 D hp1 hp2 (D.nb s j)) (fun j ↦ D.long (D.nb s j))
      (by rwa [hO]) fun j ↦ ⟨by rw [hO]; exact (h j).1, ?_, by rw [hA]; exact (h j).2.2⟩
    have h1 := toPTriangle_attaches h𝔓 D hp1 hp2 (h j).2.1
    have h2 : (D.toEdgeData pent).slot ((D.toEdgeData pent).nb s j) = j :=
      D.nb_injective s ((D.toEdgeData pent).nb_slot (h j).2.1)
    rw [h2] at h1; exact h1
  · intro t s i h0 h1 h2 h3 h4 h5 h6
    rw [← hA, ← hA]
    refine H.not_large _ _ _ _ i (by rwa [hO]) (by rwa [hO])
      (toPTriangle_attaches h𝔓 D hp1 hp2 h2) (by rw [hA]; exact h3) (fun he ↦ h4 ?_)
      (by rw [hL]; exact h5) h6
    rw [he]; exact (D.toEdgeData pent).nb_slot h2
  · intro t s h
    rw [← hA, ← hA]
    exact Hd _ _ _ _ (toPTriangle_isDimerPair h𝔓 D hp1 hp2 h)

end

/-- **Theorem 2.15** (without the equality case), for a Delaunay triangulation of a saturated
packing, assuming the computer results and the dimer theorem: every cluster has at most four
triangles and satisfies the main inequality with `a = a_crit`. -/
theorem exists_finset_mainInequality (H : ComputerResults) (Hd : DimerTheorem)
    {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (hsat : IsSaturated 𝔓)
    (D : DelaunayTriangulation (centers 𝔓)) (T : D.ι) :
    ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ 4 ∧
      D.toTriangleData.MainInequality acrit C := by
  have h (c : ℂ) : ∃ P : Placed, c ∈ centers 𝔓 → P.toSet ∈ 𝔓 ∧ P.center = c := by
    by_cases hc : c ∈ centers 𝔓
    · obtain ⟨P, hP⟩ := mem_centers.1 hc; exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨⟨0, 1⟩, fun h ↦ absurd h hc⟩
  choose pent hpent using h
  have := (clusterHyps h𝔓 hsat D (fun c hc ↦ (hpent c hc).1) (fun c hc ↦ (hpent c hc).2)
    H Hd).exists_finset_mainInequality T
  rwa [D.toTriangleData_eq] at this

/-- **Theorem 2.15** with the equality case, for a Delaunay triangulation of a saturated packing.
The function `pent` gives the pentagon with a given centre. If the inequality for a cluster is not
strict, then all its triangles belong to dimer pairs. -/
theorem exists_finset_strict_or_dimer (H : ComputerResults) (Hd : DimerTheorem)
    {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (hsat : IsSaturated 𝔓)
    (D : DelaunayTriangulation (centers 𝔓)) {pent : ℂ → Placed}
    (hp1 : ∀ c ∈ centers 𝔓, (pent c).toSet ∈ 𝔓) (hp2 : ∀ c ∈ centers 𝔓, (pent c).center = c)
    (T : D.ι) :
    ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ 4 ∧
      D.toTriangleData.MainInequality acrit C ∧
      (acrit * C.card < ∑ S ∈ C, D.toTriangleData.b S ∨
        ∀ S ∈ C, ∃ S', D.toTriangleData.IsDimerPair S S') := by
  have hH := clusterHyps h𝔓 hsat D hp1 hp2 H Hd
  obtain ⟨C, h1, h2, h3⟩ := hH.exists_finset_strict_or_dimer T
  obtain ⟨C', h1', -, h3'⟩ := hH.exists_finset_mainInequality T
  obtain rfl : C = C' := Finset.coe_injective (h1.trans h1'.symm)
  have h4 : acrit * C.card < ∑ S ∈ C, (D.toEdgeData pent).toTriangleData.b S ∨
      ∀ S ∈ C, ∃ S', (D.toEdgeData pent).toTriangleData.IsDimerPair S S' := by
    refine h3.imp_right ?_
    rintro ⟨T₁, T₀, hD, hC⟩ S hS
    rcases (hC S).1 hS with rfl | rfl
    exacts [⟨_, hD⟩, ⟨_, hH.dimer_symm hD⟩]
  rw [D.toTriangleData_eq] at h1 h3' h4
  exact ⟨C, h1, h2, h3', h4⟩

end PentagonPacking
