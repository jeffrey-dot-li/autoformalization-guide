/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonGeometry

/-!
# Pentagons in contact, by separating lines

The deformation arguments of Hales–Kusner (Sections 4 and 6) move one pentagon while it stays
in contact with another one. We express that two pentagons do not overlap by a line which
separates them (`nonOverlap_iff`). A translation of the second pentagon away from the
line, or along it, then keeps the pentagons apart, and no case distinction by the type of
contact is needed.

* `Sep n P Q`: the unit vector `n` is the normal of a separating line, directed from `P`
  to `Q`.
* `Touch P Q`: the pentagons have a common point.
* `LockedBy n P Q`: an edge of `Q` lies on a separating line and its midpoint belongs to `P`.
  This is a case of primary contact (slider or midpointer contact) in the sense of the paper.
* `exists_rotation_of_not_locked`: if `Q` is not locked to `P`, a small rotation of `Q` about
  its centre removes the contact. This is the first half of the proof of Lemma 4.4.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology

/-- The inner product of `ℂ = ℝ²`. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma dot_add (n z w : ℂ) : dot n (z + w) = dot n z + dot n w := by simp [dot]; ring

lemma dot_sub (n z w : ℂ) : dot n (z - w) = dot n z - dot n w := by simp [dot]; ring

lemma dot_smul (n : ℂ) (t : ℝ) (z : ℂ) : dot n ((t : ℂ) * z) = t * dot n z := by
  simp [dot]; ring

lemma dot_self (n : ℂ) : dot n n = ‖n‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; rfl

@[fun_prop]
lemma _root_.Continuous.dot' {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ dot (f x) (g x) := by
  unfold dot; fun_prop

lemma dot_mul_left (u z w : ℂ) (hu : ‖u‖ = 1) : dot (u * z) (u * w) = dot z w := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  simp only [dot, mul_re, mul_im]
  linear_combination (z.re * w.re + z.im * w.im) * h

lemma dot_le_norm (z w : ℂ) : dot z w ≤ ‖z‖ * ‖w‖ := by
  have : dot z w = (z * (starRingEnd ℂ) w).re := by simp [dot]
  rw [this]
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

/-- An affine inequality that holds at the elements of `S` holds on the convex hull. -/
lemma dot_le_of_mem_convexHull {S : Set ℂ} {n z : ℂ} {s : ℝ} (h : ∀ v ∈ S, dot n v ≤ s)
    (hz : z ∈ convexHull ℝ S) : dot n z ≤ s := by
  have hconv : Convex ℝ {z | dot n z ≤ s} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [real_smul, real_smul, dot_add, dot_smul, dot_smul]
    calc a * dot n x + b * dot n y ≤ a * s + b * s := by gcongr
      _ = s := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (t := {z | dot n z ≤ s}) (fun v hv ↦ h v hv) hconv hz

namespace Placed

/-- The vertices of a placed pentagon. -/
noncomputable def vert (P : Placed) (k : Fin 5) : ℂ := P.center + P.rot * stdVertex k

lemma vert_mem (P : Placed) (k : Fin 5) : P.vert k ∈ P.toSet :=
  ⟨_, subset_convexHull ℝ _ (mem_range_self k), rfl⟩

lemma dot_le {P : Placed} {n : ℂ} {s : ℝ} (h : ∀ k, dot n (P.vert k) ≤ s) {z : ℂ}
    (hz : z ∈ P.toSet) : dot n z ≤ s := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hr : ‖((P.rot : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
  -- Rotate back to the standard pentagon.
  have e (w : ℂ) : dot n (P.rot * w) = dot ((P.rot : ℂ)⁻¹ * n) w := by
    rw [← dot_mul_left (P.rot : ℂ) ((P.rot : ℂ)⁻¹ * n) w hr,
      mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  have := dot_le_of_mem_convexHull (n := (P.rot : ℂ)⁻¹ * n) (s := s - dot n P.center)
    (S := range stdVertex) (by
      rintro _ ⟨k, rfl⟩
      have := h k
      rw [vert, dot_add, e] at this; linarith) hw
  change dot n (P.center + P.rot * w) ≤ s
  rw [dot_add, e]; linarith

lemma le_dot {P : Placed} {n : ℂ} {s : ℝ} (h : ∀ k, s ≤ dot n (P.vert k)) {z : ℂ}
    (hz : z ∈ P.toSet) : s ≤ dot n z := by
  have e (w : ℂ) : dot (-n) w = -dot n w := by simp [dot]; ring
  have := dot_le (n := -n) (s := -s) (fun k ↦ by rw [e]; linarith [h k]) hz
  rw [e] at this; linarith

lemma convex_toSet (P : Placed) : Convex ℝ P.toSet := by
  have h1 : P.toSet =
      (P.center + ·) '' ((rotation P.rot).toLinearEquiv.toLinearMap '' stdPentagon) := by
    rw [image_image]; exact image_congr fun z _ ↦ by simp [rotation_apply]
  rw [h1]
  exact ((convex_convexHull ℝ _).linear_image _).translate _

lemma isCompact_toSet (P : Placed) : IsCompact P.toSet := by
  have h : IsCompact stdPentagon :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_stdPentagon
      stdPentagon_subset_closedBall
  exact h.image (by fun_prop)

lemma center_mem (P : Placed) : P.center ∈ P.toSet :=
  P.ball_subset (mem_ball_self (by linarith [kappa_bounds.1]))

lemma center_mem_interior (P : Placed) : P.center ∈ interior P.toSet :=
  interior_maximal P.ball_subset isOpen_ball (mem_ball_self (by linarith [kappa_bounds.1]))

/-- In every direction some vertex has distance at least `κ` from the centre. -/
lemma exists_vert_ge (P : Placed) {n : ℂ} (hn : ‖n‖ = 1) :
    ∃ k, dot n P.center + kappa ≤ dot n (P.vert k) := by
  have hr : ‖((P.rot : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
  obtain ⟨k, hk⟩ := exists_vertex_ge ((P.rot : ℂ)⁻¹ * n)
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_inv, hr, hn, inv_one, one_mul, mul_one] at hk
  have e : dot n (P.rot * stdVertex k) = dot (stdVertex k) ((P.rot : ℂ)⁻¹ * n) := by
    rw [← dot_mul_left (P.rot : ℂ) (stdVertex k) _ hr,
      mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    unfold dot; ring
  rw [vert, dot_add, e]
  unfold dot at *; linarith

lemma exists_vert_le (P : Placed) {n : ℂ} (hn : ‖n‖ = 1) :
    ∃ k, dot n (P.vert k) ≤ dot n P.center - kappa := by
  obtain ⟨k, hk⟩ := P.exists_vert_ge (n := -n) (by rwa [norm_neg])
  refine ⟨k, ?_⟩
  simp only [dot, neg_re, neg_im] at hk ⊢; linarith

/-- The translate of a pentagon. -/
def shift (P : Placed) (v : ℂ) : Placed := ⟨P.center + v, P.rot⟩

@[simp] lemma shift_center (P : Placed) (v : ℂ) : (P.shift v).center = P.center + v := rfl

lemma shift_vert (P : Placed) (v : ℂ) (k : Fin 5) : (P.shift v).vert k = P.vert k + v := by
  simp [vert, shift]; ring

@[simp] lemma shift_zero (P : Placed) : P.shift 0 = P := by simp [shift]

end Placed

open Placed

/-! ### Separation -/

/-- `n` is the unit normal of a line separating `P` from `Q`, directed from `P` to `Q`. See
`figures/separation.png`. -/
def Sep (n : ℂ) (P Q : Placed) : Prop :=
  ‖n‖ = 1 ∧ ∀ i j, dot n (P.vert i) ≤ dot n (Q.vert j)

/-- Two pentagons do not overlap. -/
def NonOverlap (P Q : Placed) : Prop := Disjoint (interior P.toSet) (interior Q.toSet)

/-- Two pentagons have a common point. -/
def Touch (P Q : Placed) : Prop := (P.toSet ∩ Q.toSet).Nonempty

lemma NonOverlap.symm {P Q : Placed} (h : NonOverlap P Q) : NonOverlap Q P := Disjoint.symm h

lemma Touch.symm {P Q : Placed} (h : Touch P Q) : Touch Q P := by
  unfold Touch; rwa [inter_comm]

lemma Sep.symm {n : ℂ} {P Q : Placed} (h : Sep n P Q) : Sep (-n) Q P := by
  refine ⟨by rw [norm_neg]; exact h.1, fun i j ↦ ?_⟩
  have := h.2 j i
  simp only [dot, neg_re, neg_im] at this ⊢; linarith

lemma Sep.dot_le {n : ℂ} {P Q : Placed} (h : Sep n P Q) {x y : ℂ} (hx : x ∈ P.toSet)
    (hy : y ∈ Q.toSet) : dot n x ≤ dot n y :=
  Placed.dot_le (fun i ↦ Placed.le_dot (fun j ↦ h.2 i j) hy) hx

lemma Sep.nonOverlap {n : ℂ} {P Q : Placed} (h : Sep n P Q) : NonOverlap P Q := by
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  -- `z + ε n` still belongs to `P`.
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have h1 : z + (ε / 2 : ℝ) * n ∈ P.toSet := by
    refine interior_subset (hsub ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, h.1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 := h.dot_le h1 (interior_subset hz')
  rw [dot_add, dot_smul, dot_self, h.1] at h2
  linarith

lemma exists_unit_of_functional (f : StrongDual ℝ ℂ) {x y : ℂ} (h : f x ≠ f y) :
    ∃ (n : ℂ) (r : ℝ), ‖n‖ = 1 ∧ 0 < r ∧ ∀ z, f z = r * dot n z := by
  set w : ℂ := ⟨f 1, f I⟩ with hw
  have hf (z : ℂ) : f z = dot w z := by
    have : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
    simp only [dot, hw, smul_eq_mul]; ring
  have hw0 : w ≠ 0 := by
    rintro h0; rw [hf, hf, h0] at h; simp [dot] at h
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) * w, ‖w‖, ?_, hn, fun z ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  · rw [hf]; simp only [dot, re_ofReal_mul, im_ofReal_mul]; field_simp

/-- Two pentagons do not overlap iff some line separates them. -/
lemma nonOverlap_iff {P Q : Placed} : NonOverlap P Q ↔ ∃ n, Sep n P Q := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ h.nonOverlap⟩
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_open_open P.convex_toSet.interior isOpen_interior
    Q.convex_toSet.interior isOpen_interior h
  obtain ⟨n, r, hn, hr, hf⟩ := exists_unit_of_functional f
    (x := P.center) (y := Q.center)
    ((h1 _ P.center_mem_interior).trans (h2 _ Q.center_mem_interior)).ne
  refine ⟨n, hn, fun i j ↦ ?_⟩
  have c1 : ∀ x ∈ P.toSet, f x ≤ u := by
    have : closure (interior P.toSet) = closure P.toSet :=
      P.convex_toSet.closure_interior_eq_closure_of_nonempty_interior ⟨_, P.center_mem_interior⟩
    intro x hx
    have hx' : x ∈ closure (interior P.toSet) := by rw [this]; exact subset_closure hx
    exact closure_minimal (fun y hy ↦ (h1 y hy).le) (isClosed_le f.continuous continuous_const) hx'
  have c2 : ∀ x ∈ Q.toSet, u ≤ f x := by
    have : closure (interior Q.toSet) = closure Q.toSet :=
      Q.convex_toSet.closure_interior_eq_closure_of_nonempty_interior ⟨_, Q.center_mem_interior⟩
    intro x hx
    have hx' : x ∈ closure (interior Q.toSet) := by rw [this]; exact subset_closure hx
    exact closure_minimal (fun y hy ↦ (h2 y hy).le) (isClosed_le continuous_const f.continuous) hx'
  have := (c1 _ (P.vert_mem i)).trans (c2 _ (Q.vert_mem j))
  rw [hf, hf] at this
  exact le_of_mul_le_mul_left this hr

/-- Pentagons without contact are strictly separated. -/
lemma exists_strict_sep {P Q : Placed} (h : ¬ Touch P Q) :
    ∃ n, ‖n‖ = 1 ∧ ∀ i j, dot n (P.vert i) < dot n (Q.vert j) := by
  have hd : Disjoint P.toSet Q.toSet :=
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
  obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed P.convex_toSet
    P.isCompact_toSet Q.convex_toSet Q.isCompact_toSet.isClosed hd
  obtain ⟨n, r, hn, hr, hf⟩ := exists_unit_of_functional f (x := P.center) (y := Q.center)
    ((h1 _ P.center_mem).trans (huv.trans (h2 _ Q.center_mem))).ne
  refine ⟨n, hn, fun i j ↦ ?_⟩
  have := (h1 _ (P.vert_mem i)).trans (huv.trans (h2 _ (Q.vert_mem j)))
  rw [hf, hf] at this
  exact lt_of_mul_lt_mul_left this hr.le

lemma not_touch_of_strict {P Q : Placed} {n : ℂ}
    (h : ∀ i j, dot n (P.vert i) < dot n (Q.vert j)) : ¬ Touch P Q := by
  rintro ⟨z, h1, h2⟩
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i ↦ dot n (P.vert i)) Finset.univ_nonempty
  have a := Placed.dot_le (fun k ↦ hi k (Finset.mem_univ k)) h1
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun i ↦ dot n (Q.vert i)) Finset.univ_nonempty
  have b := Placed.le_dot (fun k ↦ hj k (Finset.mem_univ k)) h2
  exact absurd (h i j) (not_lt.2 (b.trans a))

lemma nonOverlap_of_not_touch {P Q : Placed} (h : ¬ Touch P Q) : NonOverlap P Q := by
  obtain ⟨n, hn, hs⟩ := exists_strict_sep h
  exact Sep.nonOverlap ⟨hn, fun i j ↦ (hs i j).le⟩

/-- The centres of separated pentagons have distance at least `2κ` in the normal direction. -/
lemma Sep.two_kappa_le {n : ℂ} {P Q : Placed} (h : Sep n P Q) :
    2 * kappa ≤ dot n (Q.center - P.center) := by
  obtain ⟨i, hi⟩ := P.exists_vert_ge h.1
  obtain ⟨j, hj⟩ := Q.exists_vert_le h.1
  have := h.2 i j
  rw [dot_sub]; linarith

/-- Moving both pentagons keeps them separated if the relative motion is not towards the
line. -/
lemma Sep.shift {n : ℂ} {P Q : Placed} (h : Sep n P Q) {v w : ℂ} (hv : 0 ≤ dot n (w - v)) :
    Sep n (P.shift v) (Q.shift w) := by
  refine ⟨h.1, fun i j ↦ ?_⟩
  rw [shift_vert, shift_vert, dot_add, dot_add]
  rw [dot_sub] at hv
  linarith [h.2 i j]

/-! ### Continuity -/

lemma continuous_vert {X : Type*} [TopologicalSpace X] {c : X → ℂ} {r : X → Circle}
    (hc : Continuous c) (hr : Continuous r) (k : Fin 5) :
    Continuous fun x ↦ (Placed.mk (c x) (r x)).vert k := by
  unfold vert; fun_prop

/-- The absence of contact is an open condition. -/
lemma eventually_not_touch {X : Type*} [TopologicalSpace X] {c c' : X → ℂ} {r r' : X → Circle}
    (hc : Continuous c) (hr : Continuous r) (hc' : Continuous c') (hr' : Continuous r') {x : X}
    (h : ¬ Touch ⟨c x, r x⟩ ⟨c' x, r' x⟩) : ∀ᶠ y in 𝓝 x, ¬ Touch ⟨c y, r y⟩ ⟨c' y, r' y⟩ := by
  obtain ⟨n, -, hs⟩ := exists_strict_sep h
  have : ∀ᶠ y in 𝓝 x, ∀ i j, dot n ((Placed.mk (c y) (r y)).vert i) <
      dot n ((Placed.mk (c' y) (r' y)).vert j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    have h1 := continuous_vert hc hr i
    have h2 := continuous_vert hc' hr' j
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (hs i j)
  exact this.mono fun y hy ↦ not_touch_of_strict hy

/-- Nonoverlap is a closed condition. -/
lemma isClosed_nonOverlap {X : Type*} [TopologicalSpace X] {c c' : X → ℂ} {r r' : X → Circle}
    (hc : Continuous c) (hr : Continuous r) (hc' : Continuous c') (hr' : Continuous r') :
    IsClosed {x | NonOverlap ⟨c x, r x⟩ ⟨c' x, r' x⟩} := by
  have h1 : {x | NonOverlap ⟨c x, r x⟩ ⟨c' x, r' x⟩} = Prod.fst '' {p : X × Circle |
      ∀ i j, dot (p.2 : ℂ) ((Placed.mk (c p.1) (r p.1)).vert i) ≤
        dot (p.2 : ℂ) ((Placed.mk (c' p.1) (r' p.1)).vert j)} := by
    ext x
    simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
    rw [nonOverlap_iff]
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨⟨n, mem_sphere_zero_iff_norm.2 hn⟩, h⟩
    · rintro ⟨n, h⟩; exact ⟨n, Circle.norm_coe _, h⟩
  rw [h1]
  refine isClosedMap_fst_of_compactSpace _ ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have h2 := continuous_vert (hc.comp (continuous_fst (Y := Circle))) (hr.comp continuous_fst) i
  have h3 := continuous_vert (hc'.comp (continuous_fst (Y := Circle))) (hr'.comp continuous_fst) j
  have h4 : Continuous fun p : X × Circle ↦ (p.2 : ℂ) := by fun_prop
  exact isClosed_le (h4.dot' h2) (h4.dot' h3)

/-! ### Rotating a pentagon out of contact -/

/-- `Q` is locked to `P`, with normal `n`: the line through an edge of `Q` separates the
pentagons, and the midpoint of this edge belongs to `P`. So `P` has a vertex at the midpoint
of the edge of `Q`, or the pentagons share a segment of positive length. See
`figures/separation.png`. -/
def LockedBy (n : ℂ) (P Q : Placed) : Prop :=
  Sep n P Q ∧ (∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) ∧
    Q.center - (kappa : ℂ) * n ∈ P.toSet

/-- The point in the definition of `LockedBy` belongs to `Q`. -/
lemma LockedBy.touch {n : ℂ} {P Q : Placed} (h : LockedBy n P Q) : Touch P Q := by
  refine ⟨_, h.2.2, ?_⟩
  have hcl : closedBall Q.center kappa ⊆ Q.toSet := by
    rw [← closure_ball _ (by linarith [kappa_bounds.1])]
    exact closure_minimal Q.ball_subset Q.isCompact_toSet.isClosed
  refine hcl ?_
  rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, h.1.1, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith [kappa_bounds.1])]

/-- Two different vertices of a pentagon have a sum of length at most `2κ`. -/
lemma norm_add_stdVertex_le {i j : Fin 5} (h : i ≠ j) :
    ‖stdVertex i + stdVertex j‖ ≤ 2 * kappa := by
  have hk : 0 ≤ kappa := by linarith [kappa_bounds.1]
  have key : ‖stdVertex i + stdVertex j‖ ^ 2 =
      2 + 2 * Real.cos (2 * Real.pi * (i : ℕ) / 5 - 2 * Real.pi * (j : ℕ) / 5) := by
    rw [Complex.sq_norm, Complex.normSq_apply, stdVertex_eq, stdVertex_eq, Real.cos_sub]
    simp only [add_re, add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℕ) / 5),
      Real.sin_sq_add_cos_sq (2 * Real.pi * (j : ℕ) / 5)]
  have hcos : Real.cos (2 * Real.pi * (i : ℕ) / 5 - 2 * Real.pi * (j : ℕ) / 5) ≤
      2 * kappa ^ 2 - 1 := by
    have e : 2 * kappa ^ 2 - 1 = Real.cos (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]; rfl
    have e2 : 2 * kappa ^ 2 - 1 = Real.cos (8 * Real.pi / 5) := by
      rw [e, show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have hpi := Real.pi_pos
    have mono {m : ℝ} (h1 : 1 ≤ m) (h2 : m ≤ 4) :
        Real.cos (2 * Real.pi * m / 5) ≤ 2 * kappa ^ 2 - 1 := by
      rcases le_total m (5 / 2) with h3 | h3
      · rw [e]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
      · rw [e, ← Real.cos_two_pi_sub (2 * Real.pi * m / 5)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    rcases lt_or_gt_of_ne h with hij | hij
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      have h2 : ((j : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (j : ℕ) ≤ 4)
      have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      rw [← Real.cos_neg,
        show -(2 * Real.pi * ((i : ℕ) : ℝ) / 5 - 2 * Real.pi * ((j : ℕ) : ℝ) / 5) =
        2 * Real.pi * (((j : ℕ) : ℝ) - (i : ℕ)) / 5 by ring]
      exact mono (by linarith) (by linarith)
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hij
      have h2 : ((i : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (i : ℕ) ≤ 4)
      have h3 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      rw [show 2 * Real.pi * ((i : ℕ) : ℝ) / 5 - 2 * Real.pi * ((j : ℕ) : ℝ) / 5 =
        2 * Real.pi * (((i : ℕ) : ℝ) - (j : ℕ)) / 5 by ring]
      exact mono (by linarith) (by linarith)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [key]; nlinarith

/-- The rotation of a pentagon about its centre. -/
noncomputable def Placed.turn (Q : Placed) (t : ℝ) : Placed := ⟨Q.center, Circle.exp t * Q.rot⟩

lemma turn_vert (Q : Placed) (t : ℝ) (k : Fin 5) : (Q.turn t).vert k =
    Q.center + Complex.exp (t * I) * (Q.vert k - Q.center) := by
  simp [Placed.turn, vert, mul_assoc]

/-- The coordinate of a rotated vector. -/
lemma dot_exp_mul (n w : ℂ) (t : ℝ) : dot n (Complex.exp (t * I) * w) =
    Real.cos t * dot n w + Real.sin t * dot n (I * w) := by
  simp only [dot, mul_re, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    I_re, I_im]
  ring

lemma dot_exp_mul_left (n w : ℂ) (t : ℝ) : dot (Complex.exp (t * I) * n) w =
    Real.cos t * dot n w + Real.sin t * dot (I * n) w := by
  simp only [dot, mul_re, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    I_re, I_im]
  ring

/-- For small `t > 0`, `s cos t + b sin t > s` if `b > 0`. -/
lemma eventually_lt_cos_sin {s b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), s < s * Real.cos t + b * Real.sin t := by
  have hd : HasDerivAt (fun t ↦ s * Real.cos t + b * Real.sin t) b 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).const_mul s).add ((Real.hasDerivAt_sin 0).const_mul b)
    have e : s * -Real.sin 0 + b * Real.cos 0 = b := by simp
    rw [e] at h1
    exact h1
  have h2 := hasDerivWithinAt_iff_tendsto_slope.1 (hd.hasDerivWithinAt (s := Ioi 0))
  rw [sdiff_singleton_eq_self (by simp)] at h2
  filter_upwards [h2.eventually (lt_mem_nhds hb), self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field] at ht
  have ht0' : 0 < t := ht0
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, sub_zero] at ht
  have := (div_pos_iff_of_pos_right ht0').1 ht
  linarith

/-- If `Q` does not overlap `P` and is not locked to it, then `Q` can be rotated out of contact
with `P` by arbitrarily small angles. -/
theorem exists_rotation_of_not_locked {P Q : Placed} (h : NonOverlap P Q)
    (hl : ∀ n, ¬ LockedBy n P Q) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ Touch P (Q.turn (ε * t)) := by
  obtain ⟨n, hn, hs⟩ := nonOverlap_iff.1 h
  have hk := kappa_bounds
  have hcont (ε : ℝ) (f : ℝ → ℝ) (hf : Continuous f) {s : ℝ} (h0 : s < f 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), s < f (ε * t) := by
    have : Continuous fun t ↦ f (ε * t) := hf.comp (by fun_prop)
    exact nhdsWithin_le_nhds ((isOpen_lt continuous_const this).mem_nhds (by simpa using h0))
  obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_min_image (fun j ↦ dot n (Q.vert j))
    Finset.univ_nonempty
  replace hj₀ := fun j ↦ hj₀ j (Finset.mem_univ j)
  by_cases hface : dot n Q.center - kappa ≤ dot n (Q.vert j₀)
  · -- An edge of `Q` lies on the line. All points of `P` on the line lie on one side of its
    -- midpoint, and we turn the line together with `Q`.
    set u : Fin 5 → ℂ := fun i ↦ Q.center - P.vert i with hu
    have hu1 (i) : kappa ≤ dot n (u i) := by
      obtain ⟨j, hj⟩ := Q.exists_vert_le hn
      have := hs i j
      rw [hu]; simp only [dot_sub]; linarith
    have hside : (∀ i, dot n (u i) = kappa → 0 < dot (I * n) (u i)) ∨
        (∀ i, dot n (u i) = kappa → dot (I * n) (u i) < 0) := by
      by_contra! hcon
      obtain ⟨⟨i, hi, hi'⟩, k, hk1, hk2⟩ := hcon
      refine hl n ⟨⟨hn, hs⟩, fun j ↦ hface.trans (hj₀ j), ?_⟩
      -- The midpoint is a convex combination of two vertices of `P`.
      have hseg : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
          a * dot (I * n) (u i) + b * dot (I * n) (u k) = 0 := by
        rcases eq_or_lt_of_le (hi'.trans hk2) with he | hlt
        · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith⟩
        · refine ⟨dot (I * n) (u k) / (dot (I * n) (u k) - dot (I * n) (u i)),
            -dot (I * n) (u i) / (dot (I * n) (u k) - dot (I * n) (u i)),
            div_nonneg hk2 (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
          · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
          · have : dot (I * n) (u k) - dot (I * n) (u i) ≠ 0 := by linarith
            field_simp; ring
      obtain ⟨a, b, ha, hb, hab, h0⟩ := hseg
      have hmem := P.convex_toSet (P.vert_mem i) (P.vert_mem k) ha hb hab
      have hfr (z : ℂ) : z = (dot n z : ℂ) * n + (dot (I * n) z : ℂ) * (I * n) := by
        have h1 : n.re ^ 2 + n.im ^ 2 = 1 := by
          have := dot_self n; rw [hn] at this; unfold dot at this; nlinarith
        apply Complex.ext
        · simp [dot]; linear_combination (-z.re) * h1
        · simp [dot]; linear_combination (-z.im) * h1
      have e : Q.center - (kappa : ℂ) * n = a • P.vert i + b • P.vert k := by
        have h1 := hfr (a • u i + b • u k)
        have h2 : dot n (a • u i + b • u k) = kappa := by
          rw [real_smul, real_smul, dot_add, dot_smul, dot_smul, hi, hk1, ← add_mul, hab, one_mul]
        have h3 : dot (I * n) (a • u i + b • u k) = 0 := by
          rw [real_smul, real_smul, dot_add, dot_smul, dot_smul, h0]
        rw [h2, h3] at h1
        have habc : (a : ℂ) + b = 1 := by exact_mod_cast hab
        simp only [hu, real_smul] at h1 ⊢
        push_cast at h1
        linear_combination h1 - Q.center * habc
      rw [e]; exact hmem
    have main (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
        (hpos : ∀ i, dot n (u i) = kappa → 0 < ε * dot (I * n) (u i)) :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ Touch P (Q.turn (ε * t)) := by
      have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
          kappa < dot (Complex.exp ((ε * t : ℝ) * I) * n) (u i) := by
        refine eventually_all.2 fun i ↦ ?_
        rcases (hu1 i).eq_or_lt with he | hlt
        · filter_upwards [eventually_lt_cos_sin (s := kappa) (hpos i he.symm)] with t ht
          rw [dot_exp_mul_left, ← he]
          rcases hε with rfl | rfl
          · rw [one_mul]; linarith
          · rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; linarith
        · refine hcont ε (fun t ↦ dot (Complex.exp ((t : ℝ) * I) * n) (u i)) (by fun_prop) ?_
          simpa using hlt
      filter_upwards [hall] with t ht
      refine not_touch_of_strict (n := Complex.exp ((ε * t : ℝ) * I) * n) fun i j ↦ ?_
      rw [turn_vert, dot_add, dot_mul_left _ _ _ (Complex.norm_exp_ofReal_mul_I _), dot_sub]
      have h1 := ht i
      rw [hu] at h1; simp only [dot_sub] at h1
      linarith [hface.trans (hj₀ j)]
    rcases hside with hside | hside
    · exact ⟨1, .inl rfl, main 1 (.inl rfl) fun i hi ↦ by rw [one_mul]; exact hside i hi⟩
    · exact ⟨-1, .inr rfl, main (-1) (.inr rfl) fun i hi ↦ by linarith [hside i hi]⟩
  · -- A single vertex of `Q` is closest to the line. It can be turned away.
    push Not at hface
    set w : Fin 5 → ℂ := fun j ↦ Q.vert j - Q.center with hw
    set s := -dot n (w j₀) with hsdef
    have hs1 : kappa < s := by rw [hsdef, hw]; simp only [dot_sub]; linarith
    have huniq (j) (hj : j ≠ j₀) : -s < dot n (w j) := by
      have h0 : -s ≤ dot n (w j) := by rw [hsdef, hw]; simp only [dot_sub]; linarith [hj₀ j]
      refine h0.lt_of_ne fun he ↦ ?_
      have h1 : dot (-n) (w j + w j₀) = 2 * s := by
        have e (z : ℂ) : dot (-n) z = -dot n z := by simp [dot]; ring
        rw [e, dot_add, ← he, hsdef]; ring
      have h2 := dot_le_norm (-n) (w j + w j₀)
      have h3 : w j + w j₀ = Q.rot * (stdVertex j + stdVertex j₀) := by
        simp only [hw, vert]; ring
      rw [h1, norm_neg, hn, h3, norm_mul, Circle.norm_coe] at h2
      linarith [norm_add_stdVertex_le hj]
    have main (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hpos : 0 ≤ ε * dot n (I * w j₀)) :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ Touch P (Q.turn (ε * t)) := by
      have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, -s < dot n (Complex.exp ((ε * t : ℝ) * I) * w j) := by
        refine eventually_all.2 fun j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Real.pi :=
            nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
          filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
          have ht0' : 0 < t := ht0
          have hsin := Real.sin_pos_of_pos_of_lt_pi ht0' ht
          have hcos : Real.cos t < 1 := by
            nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t]
          have e : dot n (w j) = -s := by rw [hsdef]; ring
          rw [dot_exp_mul, e]
          have h2 : 0 < s := by linarith
          have h3 := mul_pos h2 (sub_pos.2 hcos)
          rcases hε with rfl | rfl
          · rw [one_mul] at hpos ⊢; nlinarith [mul_nonneg hsin.le hpos]
          · rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; nlinarith [mul_nonneg hsin.le hpos]
        · refine hcont ε (fun t ↦ dot n (Complex.exp ((t : ℝ) * I) * w j)) (by fun_prop) ?_
          simpa using huniq j hj
      filter_upwards [hall] with t ht
      refine not_touch_of_strict (n := n) fun i j ↦ ?_
      rw [turn_vert, dot_add]
      have h1 := ht j
      have h2 := hs i j₀
      have h3 : -s = dot n (Q.vert j₀) - dot n Q.center := by
        rw [hsdef, hw]; simp only [dot_sub]; ring
      linarith
    rcases le_total 0 (dot n (I * w j₀)) with h0 | h0
    · exact ⟨1, .inl rfl, main 1 (.inl rfl) (by linarith)⟩
    · exact ⟨-1, .inr rfl, main (-1) (.inr rfl) (by linarith)⟩

end PentagonPacking
