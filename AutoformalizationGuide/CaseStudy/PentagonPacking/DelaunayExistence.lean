/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Delaunay
public import AutoformalizationGuide.CaseStudy.PentagonPacking.GenericHeight

/-!
# Existence of Delaunay triangulations

We prove that a locally finite point set `X` with a point in every open disc of radius `2`
has an edge-to-edge Delaunay triangulation (`exists_delaunayTriangulation_of_dense`), and
deduce this for the centres of a saturated packing.

The paper takes existence for granted. The proof lifts the points to heights `(|x|², ω x)`,
ordered lexicographically, where `ω` is a generic function that breaks ties among cocircular
points. A triangle belongs to the triangulation if no point of `X` lies below the affine
function interpolating the heights of its vertices.

* `exists_isLex_of_off`: a point `p` on no line through two points of `X` lies in such a
  triangle: among the triangles containing `p`, take one with least interpolated height at `p`.
* `vertex_mem_of_common`: two such triangles which share a point share the vertices of the
  face containing it. This gives disjoint interiors and the edge-to-edge property.
-/

@[expose] public section

namespace PentagonPacking

open Set Metric

/-! ### Interpolation -/

/-- The affine function with values `f a, f b, f c` at `a, b, c`, evaluated at `p`. -/
noncomputable def val (f : ℂ → ℝ) (a b c p : ℂ) : ℝ :=
  (cross b c p * f a + cross c a p * f b + cross a b p * f c) / cross a b c

/-- The first height, `|x|²`. -/
def ht (x : ℂ) : ℝ := x.re ^ 2 + x.im ^ 2

/-- The lift of `x` lies below the plane through the lifts of `a, b, c`. -/
def Below (ω : ℂ → ℝ) (a b c x : ℂ) : Prop :=
  ht x < val ht a b c x ∨ ht x = val ht a b c x ∧ ω x < val ω a b c x

lemma val_rotate (f : ℂ → ℝ) (a b c p : ℂ) : val f b c a p = val f a b c p := by
  unfold val; rw [cross_rotate a b c]; ring

lemma below_rotate {ω : ℂ → ℝ} {a b c x : ℂ} : Below ω b c a x ↔ Below ω a b c x := by
  unfold Below; rw [val_rotate ht a b c, val_rotate ω a b c]

/-- The circumcentre of `a, b, c`. -/
noncomputable def circ (a b c : ℂ) : ℂ :=
  ⟨(ht a * (b.im - c.im) + ht b * (c.im - a.im) + ht c * (a.im - b.im)) / (2 * cross a b c),
   (ht a * (c.re - b.re) + ht b * (a.re - c.re) + ht c * (b.re - a.re)) / (2 * cross a b c)⟩

/-- The incircle test: the height of `x` above the plane is `|x - cc|² - R²`. -/
lemma ht_sub_val {a b c : ℂ} (h : cross a b c ≠ 0) (x : ℂ) :
    ht x - val ht a b c x = dist x (circ a b c) ^ 2 - dist a (circ a b c) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq]
  unfold val circ ht
  dsimp only
  field_simp
  unfold cross
  ring

lemma val_left {a b c : ℂ} (h : cross a b c ≠ 0) (f : ℂ → ℝ) : val f a b c a = f a := by
  unfold val
  have e1 : cross b c a = cross a b c := cross_rotate _ _ _
  have e2 : cross c a a = 0 := by unfold cross; ring
  have e3 : cross a b a = 0 := by unfold cross; ring
  rw [e1, e2, e3]; field_simp; ring

lemma dist_circ_rotate {a b c : ℂ} (h : cross a b c ≠ 0) :
    dist b (circ a b c) = dist a (circ a b c) := by
  have h1 := ht_sub_val h b
  have h2 : val ht a b c b = ht b := by
    rw [← val_rotate, val_left (by rwa [cross_rotate])]
  rw [h2, sub_self] at h1
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

lemma circ_rotate (a b c : ℂ) : circ b c a = circ a b c := by
  unfold circ; rw [cross_rotate]; congr 2 <;> ring

/-- Interpolation is affine: evaluate at a point given in barycentric coordinates. -/
lemma val_comp {a b c a' b' c' : ℂ} (h : cross a b c ≠ 0) (h' : cross a' b' c' ≠ 0)
    (f : ℂ → ℝ) (m : ℂ) : val f a' b' c' m - val f a b c m =
      (cross b' c' m * (f a' - val f a b c a') + cross c' a' m * (f b' - val f a b c b') +
        cross a' b' m * (f c' - val f a b c c')) / cross a' b' c' := by
  have aff (u v : ℂ) : cross u v m * cross a' b' c' = cross b' c' m * cross u v a' +
      cross c' a' m * cross u v b' + cross a' b' m * cross u v c' := by unfold cross; ring
  have e : val f a b c m * cross a' b' c' = cross b' c' m * val f a b c a' +
      cross c' a' m * val f a b c b' + cross a' b' m * val f a b c c' := by
    unfold val
    field_simp
    linear_combination f a * aff b c + f b * aff c a + f c * aff a b
  rw [eq_div_iff h', sub_mul, e]
  have : val f a' b' c' m * cross a' b' c' = cross b' c' m * f a' + cross c' a' m * f b' +
      cross a' b' m * f c' := by unfold val; field_simp
  rw [this]; ring

/-! ### The exchange argument -/

/-- If `x` lies below the plane of `a, b, c`, and `a` has the least ratio of barycentric
coordinates of `p` and `x`, then replacing `a` by `x` lowers the interpolated height at `p`. -/
lemma exchange_aux {ω : ℂ → ℝ} {a b c x p : ℂ} (h : 0 < cross a b c) (hp : 0 < cross b c p)
    (hx : 0 < cross b c x) (h1 : cross b c p * cross c a x ≤ cross b c x * cross c a p)
    (h2 : cross b c p * cross a b x ≤ cross b c x * cross a b p) (hb : Below ω a b c x) :
    0 < cross x b c ∧ p ∈ tri x b c ∧
      toLex (val ht x b c p, val ω x b c p) < toLex (val ht a b c p, val ω a b c p) := by
  have hx' : 0 < cross x b c := by rwa [← cross_rotate]
  have v (f : ℂ → ℝ) : val f x b c p =
      val f a b c p + cross b c p / cross b c x * (f x - val f a b c x) := by
    have := hx'.ne'; have := hx.ne'; have := h.ne'
    have e : cross x b c = cross b c x := (cross_rotate x b c).symm
    unfold val
    rw [e]
    field_simp
    unfold cross; ring
  have hr : 0 < cross b c p / cross b c x := by positivity
  refine ⟨hx', (mem_tri_iff hx').2 ⟨?_, hp.le, ?_⟩, ?_⟩
  · have e : cross x b p * cross a b c =
      cross b c x * cross a b p - cross b c p * cross a b x := by unfold cross; ring
    exact nonneg_of_mul_nonneg_left (by rw [e]; linarith) h
  · have e : cross c x p * cross a b c =
      cross b c x * cross c a p - cross b c p * cross c a x := by unfold cross; ring
    exact nonneg_of_mul_nonneg_left (by rw [e]; linarith) h
  · rw [Prod.Lex.toLex_lt_toLex]
    dsimp only
    rw [v ht, v ω]
    rcases hb with hb | ⟨hb, hb'⟩
    · left; nlinarith [mul_pos hr (sub_pos.2 hb)]
    · right
      refine ⟨by rw [hb]; ring, ?_⟩
      nlinarith [mul_pos hr (sub_pos.2 hb')]

lemma exchange {ω : ℂ → ℝ} {F : Set ℂ} {a b c x p : ℂ} (h : 0 < cross a b c)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hx : x ∈ F) (p1 : 0 < cross b c p)
    (p2 : 0 < cross c a p) (p3 : 0 < cross a b p) (hB : Below ω a b c x) :
    ∃ a' ∈ F, ∃ b' ∈ F, ∃ c' ∈ F, 0 < cross a' b' c' ∧ p ∈ tri a' b' c' ∧
      toLex (val ht a' b' c' p, val ω a' b' c' p) < toLex (val ht a b c p, val ω a b c p) := by
  set G : Prop := ∃ a' ∈ F, ∃ b' ∈ F, ∃ c' ∈ F, 0 < cross a' b' c' ∧ p ∈ tri a' b' c' ∧
    toLex (val ht a' b' c' p, val ω a' b' c' p) < toLex (val ht a b c p, val ω a b c p)
  have hsum := cross_add a b c x
  have h' : 0 < cross b c a := by rwa [cross_rotate]
  have h'' : 0 < cross c a b := by rwa [← cross_rotate]
  have cmp {u v s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hle : u / s ≤ v / t) : t * u ≤ v * s := by
    rw [div_le_div_iff₀ hs ht] at hle; linarith
  have pos {u v w s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (h1 : u / s ≤ v / t)
      (h2 : w / r ≤ v / t) (hsum : 0 < u + v + w) : 0 < v := by
    by_contra! hv
    have h3 : v / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv ht.le
    have h4 : u ≤ 0 := by
      by_contra! hu; exact absurd (div_pos hu hs) (not_lt.2 (h1.trans h3))
    have h5 : w ≤ 0 := by
      by_contra! hu; exact absurd (div_pos hu hr) (not_lt.2 (h2.trans h3))
    linarith
  -- The vertex with the greatest ratio `ξ / π` is exchanged.
  have A (h1 : cross c a x / cross c a p ≤ cross b c x / cross b c p)
      (h2 : cross a b x / cross a b p ≤ cross b c x / cross b c p) : G := by
    obtain ⟨k1, k2, k3⟩ := exchange_aux h p1 (pos p2 p1 p3 h1 h2 (by linarith))
      (cmp p2 p1 h1) (cmp p3 p1 h2) hB
    exact ⟨x, hx, b, hb, c, hc, k1, k2, k3⟩
  have B (h1 : cross a b x / cross a b p ≤ cross c a x / cross c a p)
      (h2 : cross b c x / cross b c p ≤ cross c a x / cross c a p) : G := by
    obtain ⟨k1, k2, k3⟩ := exchange_aux h' p2 (pos p3 p2 p1 h1 h2 (by linarith))
      (cmp p3 p2 h1) (cmp p1 p2 h2) (below_rotate.2 hB)
    rw [val_rotate ht a b c, val_rotate ω a b c] at k3
    exact ⟨x, hx, c, hc, a, ha, k1, k2, k3⟩
  have C (h1 : cross b c x / cross b c p ≤ cross a b x / cross a b p)
      (h2 : cross c a x / cross c a p ≤ cross a b x / cross a b p) : G := by
    obtain ⟨k1, k2, k3⟩ := exchange_aux h'' p3 (pos p1 p3 p2 h1 h2 (by linarith))
      (cmp p1 p3 h1) (cmp p2 p3 h2) (below_rotate.1 hB)
    rw [← val_rotate ht c a b, ← val_rotate ω c a b] at k3
    exact ⟨x, hx, a, ha, b, hb, k1, k2, k3⟩
  rcases le_total (cross c a x / cross c a p) (cross b c x / cross b c p) with h1 | h1 <;>
    rcases le_total (cross a b x / cross a b p) (cross b c x / cross b c p) with h2 | h2 <;>
    rcases le_total (cross a b x / cross a b p) (cross c a x / cross c a p) with h3 | h3
  · exact A h1 h2
  · exact A h1 h2
  · exact C h2 (h1.trans h2)
  · exact C h2 h3
  · exact B h3 h1
  · exact C (h1.trans h3) h3
  · exact B h3 h1
  · exact C h2 h3

/-! ### Points on no line through two points of `X` -/

/-- The points on no line through two points of `X`. -/
def Off (X : Set ℂ) : Set ℂ := {p | ∀ a ∈ X, ∀ b ∈ X, a ≠ b → cross a b p ≠ 0}

lemma dense_off {X : Set ℂ} (hX : X.Countable) : Dense (Off X) := by
  have key : ∀ a b : ℂ, a ≠ b → Dense {p | cross a b p ≠ 0} := by
    intro a b hab z
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz : cross a b z = 0
    swap; · exact ⟨z, hz, by simpa using hε⟩
    have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
    -- Move `z` orthogonally to the line.
    refine ⟨z + (ε / 2 / ‖b - a‖ : ℝ) * (Complex.I * (b - a)), ?_, ?_⟩
    · have : cross a b (z + (ε / 2 / ‖b - a‖ : ℝ) * (Complex.I * (b - a))) =
          cross a b z + ε / 2 / ‖b - a‖ * ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) := by
        simp [cross]; ring
      have h2 : ‖b - a‖ ^ 2 = (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
        rw [← dist_eq_norm, dist_sq_eq]
      rw [mem_ofPred_eq, this, hz, ← h2]
      positivity
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith
  have : Off X = ⋂ q ∈ {q : ℂ × ℂ | q ∈ X ×ˢ X ∧ q.1 ≠ q.2}, {p | cross q.1 q.2 p ≠ 0} := by
    ext p
    simp only [Off, mem_ofPred_eq, mem_iInter, mem_prod, Prod.forall]
    exact ⟨fun h a b hab ↦ h a hab.1.1 b hab.1.2 hab.2, fun h a ha b hb hab ↦ h a b ⟨⟨ha, hb⟩, hab⟩⟩
  rw [this]
  refine dense_biInter_of_isOpen (fun q _ ↦ ?_) ((hX.prod hX).mono fun q hq ↦ hq.1)
    (fun q hq ↦ key _ _ hq.2)
  exact isOpen_ne_fun (continuous_cross _ _) continuous_const

/-! ### Triangles of the triangulation containing a given point -/

/-- Local finiteness and density of a point set. -/
structure IsDelone (X : Set ℂ) : Prop where
  finite : ∀ z r, (X ∩ closedBall z r).Finite
  dense : ∀ z, ∃ x ∈ X, dist x z < 2

/-- `a, b, c` is a counterclockwise triangle in `X` with no point of `X` below its plane. -/
structure IsLex (X : Set ℂ) (ω : ℂ → ℝ) (a b c : ℂ) : Prop where
  left : a ∈ X
  mid : b ∈ X
  right : c ∈ X
  ccw : 0 < cross a b c
  not_below : ∀ x ∈ X, ¬ Below ω a b c x

lemma IsLex.rotate {X : Set ℂ} {ω : ℂ → ℝ} {a b c : ℂ} (h : IsLex X ω a b c) :
    IsLex X ω b c a :=
  ⟨h.mid, h.right, h.left, by rw [cross_rotate]; exact h.ccw,
    fun x hx hb ↦ h.not_below x hx (below_rotate.1 hb)⟩

lemma IsLex.le_dist {X : Set ℂ} {ω : ℂ → ℝ} {a b c : ℂ} (h : IsLex X ω a b c) {x : ℂ}
    (hx : x ∈ X) : dist a (circ a b c) ≤ dist x (circ a b c) := by
  have h1 : val ht a b c x ≤ ht x := by
    by_contra! hlt; exact h.not_below x hx (.inl hlt)
  have h2 := ht_sub_val h.ccw.ne' x
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

lemma tri_subset_closedBall {a b c : ℂ} (h : cross a b c ≠ 0) :
    tri a b c ⊆ closedBall (circ a b c) (dist a (circ a b c)) := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  have h1 := dist_circ_rotate h
  have h2 := dist_circ_rotate (a := b) (b := c) (c := a) (by rwa [cross_rotate])
  rw [circ_rotate] at h2
  rintro _ (rfl | rfl | rfl)
  · exact mem_closedBall.2 le_rfl
  · exact mem_closedBall.2 h1.le
  · exact mem_closedBall.2 (h2.trans h1).le

variable {X : Set ℂ} (hX : IsDelone X)
include hX

lemma IsDelone.countable : X.Countable := by
  have : X = ⋃ n : ℕ, X ∩ closedBall 0 n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall, exists_and_left]
    exact ⟨fun h ↦ ⟨h, exists_nat_ge _⟩, fun h ↦ h.1⟩
  rw [this]
  exact countable_iUnion fun n ↦ (hX.finite _ _).countable

lemma IsDelone.mem_convexHull (p : ℂ) : p ∈ convexHull ℝ (X ∩ closedBall p 4) := by
  by_contra hnot
  obtain ⟨f, u, hfu, hup⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hX.finite p 4).isClosed_convexHull ℝ) hnot
  set w : ℂ := ⟨f 1, f Complex.I⟩ with hw
  have hf (y : ℂ) : f y = y.re * w.re + y.im * w.im := by
    have : y = y.re • (1 : ℂ) + y.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; rfl
  -- A point of `X` close to `p + 2 w / ‖w‖`.
  set v : ℂ := ((2 / ‖w‖ : ℝ) : ℂ) * w with hv
  have hvn : ‖v‖ ≤ 2 := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ‖w‖ 0 with h | h
    · simp [h]
    · field_simp; exact le_rfl
  have hfv : f v = 2 * ‖w‖ := by
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hf]
    have e1 : v.re = 2 / ‖w‖ * w.re := by simp [hv]
    have e2 : v.im = 2 / ‖w‖ * w.im := by simp [hv]
    rw [e1, e2]
    rcases eq_or_ne ‖w‖ 0 with h | h
    · simp [h]
    · field_simp; linarith
  obtain ⟨x, hx, hxd⟩ := hX.dense (p + v)
  have hxp : dist x p ≤ 4 := by
    have h1 := dist_triangle x (p + v) p
    have h2 : dist (p + v) p = ‖v‖ := by simp [dist_eq_norm]
    linarith
  have h1 := hfu x (subset_convexHull ℝ _ ⟨hx, hxp⟩)
  have h3 : |f (x - (p + v))| ≤ 2 * ‖w‖ := by
    have : f (x - (p + v)) = ((x - (p + v)) * (starRingEnd ℂ) w).re := by
      rw [hf]; simp
    rw [this]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hxd.le (norm_nonneg _)
  have h4 := (abs_le.1 h3).1
  rw [map_sub, map_add, hfv] at h4
  linarith

/-- Some triangle in `X`, with vertices close to `p`, contains `p`. -/
lemma IsDelone.exists_tri {p : ℂ} (hp : p ∈ Off X) :
    ∃ a ∈ X ∩ closedBall p 4, ∃ b ∈ X ∩ closedBall p 4, ∃ c ∈ X ∩ closedBall p 4,
      0 < cross a b c ∧ p ∈ tri a b c := by
  have h := hX.mem_convexHull p
  rw [convexHull_eq_union] at h
  simp only [mem_iUnion] at h
  obtain ⟨t, ht, hind, hpt⟩ := h
  have hcard : t.card ≤ 3 := by
    have := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at this
    refine this.trans ?_
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → ℂ)))
    rw [Complex.finrank_real_complex] at h2
    omega
  have hne : t.card ≠ 0 := by
    intro h0; rw [Finset.card_eq_zero] at h0; subst h0; simp at hpt
  have hsub {a : ℂ} (ha : a ∈ t) : a ∈ X ∩ closedBall p 4 := ht ha
  obtain h1 | h2 | h3 : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have hpa : p = a := by simpa using hpt
    subst hpa
    obtain ⟨x, hx, hxd⟩ := hX.dense (p + 3)
    have hxp : p ≠ x := by
      rintro rfl
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at hxd
      norm_num at hxd
    exact absurd (by unfold cross; ring) (hp p (hsub (by simp)).1 x hx hxp)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    rw [Finset.coe_pair, convexHull_pair] at hpt
    obtain ⟨u, v, -, -, huv, rfl⟩ := hpt
    refine absurd ?_ (hp a (hsub (by simp)).1 b (hsub (by simp)).1 hab)
    have : u = 1 - v := by linarith
    subst this
    simp [cross]; ring
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    have hpt' : p ∈ tri a b c := by simpa [tri] using hpt
    have ha := hsub (a := a) (by simp)
    have hb := hsub (a := b) (by simp)
    have hc := hsub (a := c) (by simp)
    rcases lt_trichotomy (cross a b c) 0 with hlt | h0 | hgt
    · refine ⟨b, hb, a, ha, c, hc, by rw [cross_swap]; linarith, ?_⟩
      unfold tri at hpt' ⊢; rwa [insert_comm]
    · exfalso
      obtain ⟨x, y, w, -, -, -, hs, he⟩ := mem_tri.1 hpt'
      refine hp a ha.1 b hb.1 hab ?_
      have hx : x = 1 - y - w := by linarith
      have : cross a b p = w * cross a b c := by
        rw [← he]; subst hx; simp [cross]; ring
      rw [this, h0, mul_zero]
    · exact ⟨a, ha, b, hb, c, hc, hgt, hpt'⟩

omit hX in
/-- A point of `Off X` in a triangle has positive barycentric coordinates. -/
lemma pos_of_off {a b c p : ℂ} (hp : p ∈ Off X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (h : 0 < cross a b c) (ht : p ∈ tri a b c) :
    0 < cross a b p ∧ 0 < cross b c p ∧ 0 < cross c a p := by
  obtain ⟨h1, h2, h3⟩ := (mem_tri_iff h).1 ht
  have hab : a ≠ b := by rintro rfl; simp [cross] at h
  have hbc : b ≠ c := by rintro rfl; unfold cross at h; linarith
  have hca : c ≠ a := by rintro rfl; unfold cross at h; linarith
  exact ⟨h1.lt_of_ne' (hp a ha b hb hab), h2.lt_of_ne' (hp b hb c hc hbc),
    h3.lt_of_ne' (hp c hc a ha hca)⟩

lemma IsLex.radius_le {ω : ℂ → ℝ} {a b c : ℂ} (h : IsLex X ω a b c) :
    dist a (circ a b c) ≤ 2 := by
  obtain ⟨x, hx, hd⟩ := hX.dense (circ a b c)
  exact (h.le_dist hx).trans hd.le

/-- Every point of `Off X` lies in a triangle of the triangulation. -/
lemma exists_isLex_of_off (ω : ℂ → ℝ) {p : ℂ} (hp : p ∈ Off X) :
    ∃ a b c, IsLex X ω a b c ∧ p ∈ tri a b c := by
  set F := X ∩ closedBall p 4 with hF
  have hFf : F.Finite := hX.finite p 4
  set S : Set (ℂ × ℂ × ℂ) := {t | t ∈ F ×ˢ F ×ˢ F ∧ 0 < cross t.1 t.2.1 t.2.2 ∧
    p ∈ tri t.1 t.2.1 t.2.2} with hS
  have hSf : S.Finite := (hFf.prod (hFf.prod hFf)).subset fun t ht ↦ ht.1
  obtain ⟨a, ha, b, hb, c, hc, h1, h2⟩ := hX.exists_tri hp
  obtain ⟨⟨a, b, c⟩, ⟨⟨ha, hb, hc⟩, h1, h2⟩, hmin⟩ := exists_min_image S
    (fun t ↦ toLex (val ht t.1 t.2.1 t.2.2 p, val ω t.1 t.2.1 t.2.2 p)) hSf
    ⟨(a, b, c), ⟨ha, hb, hc⟩, h1, h2⟩
  dsimp only at ha hb hc h1 h2 hmin
  obtain ⟨p3, p1, p2⟩ := pos_of_off hp ha.1 hb.1 hc.1 h1 h2
  have hloc : ∀ x ∈ F, ¬ Below ω a b c x := by
    intro x hx hB
    obtain ⟨a', ha', b', hb', c', hc', k1, k2, k3⟩ := exchange h1 ha hb hc hx p1 p2 p3 hB
    exact absurd (hmin (a', b', c') ⟨⟨ha', hb', hc'⟩, k1, k2⟩) (not_le.2 k3)
  have hpc : dist p (circ a b c) ≤ dist a (circ a b c) := tri_subset_closedBall h1.ne' h2
  -- The circumradius is at most `2`: otherwise the circumdisc contains a point of `F`.
  have hR : dist a (circ a b c) ≤ 2 := by
    by_contra! hR
    obtain ⟨q, hq1, hq2⟩ := exists_dist_le_le (δ := 2) (ε := dist a (circ a b c) - 2)
      (by norm_num) (by linarith) (by linarith : dist p (circ a b c) ≤ _)
    obtain ⟨x, hx, hd⟩ := hX.dense q
    have e1 := dist_triangle x q (circ a b c)
    have e2 := dist_triangle x q p
    rw [dist_comm q p] at e2
    refine hloc x ⟨hx, mem_closedBall.2 (by linarith)⟩ (.inl ?_)
    have e3 := ht_sub_val h1.ne' x
    have e4 : dist x (circ a b c) ^ 2 < dist a (circ a b c) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) dist_nonneg two_ne_zero
    linarith
  refine ⟨a, b, c, ⟨ha.1, hb.1, hc.1, h1, fun x hx hB ↦ hloc x ⟨hx, ?_⟩ hB⟩, h2⟩
  have e3 := ht_sub_val h1.ne' x
  have e4 : ht x ≤ val ht a b c x := hB.elim le_of_lt fun h ↦ h.1.le
  have e5 : dist x (circ a b c) ≤ dist a (circ a b c) :=
    (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)
  have e6 := dist_triangle_right x p (circ a b c)
  exact mem_closedBall.2 (by linarith)

/-- Compactness: if `m` is a limit of points of an open set `U`, some triangle of the
triangulation contains `m` and meets `U`. -/
lemma exists_isLex_of_mem_closure (ω : ℂ → ℝ) {U : Set ℂ} (hU : IsOpen U) {m : ℂ}
    (hm : m ∈ closure U) : ∃ a b c, IsLex X ω a b c ∧ m ∈ tri a b c ∧ (tri a b c ∩ U).Nonempty := by
  set F := X ∩ closedBall m 5 with hF
  have hFf : F.Finite := hX.finite m 5
  set S : Set (ℂ × ℂ × ℂ) := {t | t ∈ F ×ˢ F ×ˢ F ∧ IsLex X ω t.1 t.2.1 t.2.2} with hS
  have hSf : S.Finite := (hFf.prod (hFf.prod hFf)).subset fun t ht ↦ ht.1
  have hsub : (U ∩ ball m 1) ∩ Off X ⊆ ⋃ t ∈ S, tri t.1 t.2.1 t.2.2 ∩ U := by
    rintro p ⟨⟨hpU, hpm⟩, hp⟩
    obtain ⟨a, b, c, h, hpt⟩ := exists_isLex_of_off hX ω hp
    have hc : ∀ {a b c : ℂ}, IsLex X ω a b c → p ∈ tri a b c → a ∈ F := fun {a b c} h hpt ↦ by
      refine ⟨h.left, mem_closedBall.2 ?_⟩
      have e1 := h.radius_le hX
      have e2 : dist p (circ a b c) ≤ dist a (circ a b c) := tri_subset_closedBall h.ccw.ne' hpt
      have e3 := dist_triangle_right a p (circ a b c)
      have e4 := dist_triangle a p m
      have e5 : dist p m < 1 := hpm
      linarith
    refine mem_biUnion (x := (a, b, c)) ⟨⟨hc h hpt, hc h.rotate (by rwa [tri_rotate]),
      hc h.rotate.rotate (by rwa [tri_rotate, tri_rotate])⟩, h⟩ ⟨hpt, hpU⟩
  have h1 : m ∈ closure (U ∩ ball m 1) := by
    rw [inter_comm]
    exact closure_mono (inter_subset_inter_left _ subset_rfl)
      (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hm⟩)
  have h2 := (dense_off hX.countable).open_subset_closure_inter
    (hU.inter (isOpen_ball (x := m) (ε := 1)))
  have h3 := closure_mono hsub (closure_minimal h2 isClosed_closure h1)
  rw [hSf.closure_biUnion] at h3
  simp only [mem_iUnion] at h3
  obtain ⟨⟨a, b, c⟩, ht, hmt⟩ := h3
  refine ⟨a, b, c, ht.2, ?_, closure_nonempty_iff.1 ⟨m, hmt⟩⟩
  exact closure_minimal inter_subset_left (isClosed_tri _ _ _) hmt

/-! ### Two triangles with a common point -/

omit hX in
/-- A sum of lexicographically nonnegative terms with nonnegative weights. -/
lemma lex_sum {w q o : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < q i ∨ q i = 0 ∧ 0 ≤ o i) :
    0 ≤ ∑ i, w i * q i ∧ (∑ i, w i * q i = 0 → 0 ≤ ∑ i, w i * o i ∧
      (∑ i, w i * o i = 0 → ∀ i, 0 < w i → o i = 0)) := by
  have h1 (i) : 0 ≤ w i * q i := mul_nonneg (hw i) ((h i).elim le_of_lt fun h ↦ h.1.ge)
  refine ⟨Finset.sum_nonneg fun i _ ↦ h1 i, fun h0 ↦ ?_⟩
  have h2 (i) : w i * q i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h1 i).1 h0 i (Finset.mem_univ i)
  have h3 (i) : 0 ≤ w i * o i := by
    rcases (hw i).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    · have : q i = 0 := (mul_eq_zero.1 (h2 i)).resolve_left hz.ne'
      exact mul_nonneg hz.le ((h i).resolve_left (by rw [this]; exact lt_irrefl _)).2
  refine ⟨Finset.sum_nonneg fun i _ ↦ h3 i, fun h0 i hi ↦ ?_⟩
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h3 i).1 h0 i
    (Finset.mem_univ i))).resolve_left hi.ne'

/-- The genericity property of `exists_generic_height`. -/
def IsGeneric (X : Set ℂ) (ω : ℂ → ℝ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ x ∈ X, cross a b c ≠ 0 → x ≠ a → x ≠ b → x ≠ c →
    cross a b c * ω x ≠ cross b c x * ω a + cross c a x * ω b + cross a b x * ω c

omit hX in
/-- If two triangles of the triangulation have a common point `m`, then every vertex of the
second one with positive weight in `m` is a vertex of the first one. -/
lemma vertex_mem_of_common {ω : ℂ → ℝ} (hω : IsGeneric X ω) {a b c a' b' c' m : ℂ}
    (h : IsLex X ω a b c) (h' : IsLex X ω a' b' c') (hm : m ∈ tri a b c)
    (hm' : m ∈ tri a' b' c') (hpos : 0 < cross b' c' m) : a' = a ∨ a' = b ∨ a' = c := by
  -- `D f` is the difference at `m` of the two interpolations.
  have key : ∀ {a b c a' b' c' : ℂ}, IsLex X ω a b c → IsLex X ω a' b' c' → m ∈ tri a' b' c' →
      0 ≤ val ht a' b' c' m - val ht a b c m ∧ (val ht a' b' c' m - val ht a b c m = 0 →
        0 ≤ val ω a' b' c' m - val ω a b c m ∧ (val ω a' b' c' m - val ω a b c m = 0 →
          0 < cross b' c' m → ω a' - val ω a b c a' = 0)) := by
    intro a b c a' b' c' h h' hm'
    have hC := h'.ccw
    obtain ⟨m1, m2, m3⟩ := (mem_tri_iff hC).1 hm'
    have hlex {x : ℂ} (hx : x ∈ X) : 0 < ht x - val ht a b c x ∨
        ht x - val ht a b c x = 0 ∧ 0 ≤ ω x - val ω a b c x := by
      have hn := h.not_below x hx
      unfold Below at hn
      push Not at hn
      rcases hn.1.eq_or_lt with he | hlt
      · exact .inr ⟨by linarith, by linarith [hn.2 he.symm]⟩
      · exact .inl (by linarith)
    have hsum := lex_sum (w := ![cross b' c' m / cross a' b' c', cross c' a' m / cross a' b' c',
        cross a' b' m / cross a' b' c'])
      (q := ![ht a' - val ht a b c a', ht b' - val ht a b c b', ht c' - val ht a b c c'])
      (o := ![ω a' - val ω a b c a', ω b' - val ω a b c b', ω c' - val ω a b c c'])
      (by
        intro i
        fin_cases i
        · change 0 ≤ cross b' c' m / cross a' b' c'; positivity
        · change 0 ≤ cross c' a' m / cross a' b' c'; positivity
        · change 0 ≤ cross a' b' m / cross a' b' c'; positivity)
      (by
        intro i
        fin_cases i
        · exact hlex h'.left
        · exact hlex h'.mid
        · exact hlex h'.right)
    have e (f : ℂ → ℝ) := val_comp h.ccw.ne' hC.ne' f m
    have e' (f : ℂ → ℝ) : val f a' b' c' m - val f a b c m =
        ∑ i, ![cross b' c' m / cross a' b' c', cross c' a' m / cross a' b' c',
          cross a' b' m / cross a' b' c'] i *
          ![f a' - val f a b c a', f b' - val f a b c b', f c' - val f a b c c'] i := by
      rw [e, Fin.sum_univ_three]; simp; ring
    rw [e' ht, e' ω]
    exact ⟨hsum.1, fun h0 ↦ ⟨(hsum.2 h0).1, fun h1 hp ↦ (hsum.2 h0).2 h1 0 (div_pos hp hC)⟩⟩
  have k1 := key h h' hm'
  have k2 := key h' h hm
  have z1 : val ht a' b' c' m - val ht a b c m = 0 := by linarith [k1.1, k2.1]
  have k1' := k1.2 z1
  have k2' := k2.2 (by linarith)
  have z2 := k1'.2 (by linarith [k1'.1, k2'.1]) hpos
  by_contra! hne
  refine hω a h.left b h.mid c h.right a' h'.left h.ccw.ne' hne.1 hne.2.1 hne.2.2 ?_
  have hC := h.ccw.ne'
  rw [sub_eq_zero] at z2
  rw [z2]; unfold val; field_simp

/-! ### The triangulation -/

omit hX in
/-- A triangle of the triangulation, listed from its vertex of least `ω`. -/
def IsCanon (X : Set ℂ) (ω : ℂ → ℝ) (t : Fin 3 → ℂ) : Prop :=
  IsLex X ω (t 0) (t 1) (t 2) ∧ ω (t 0) < ω (t 1) ∧ ω (t 0) < ω (t 2)

omit hX in
lemma exists_canon {ω : ℂ → ℝ} (hi : InjOn ω X) {a b c : ℂ} (h : IsLex X ω a b c) :
    ∃ t, IsCanon X ω t ∧ tri (t 0) (t 1) (t 2) = tri a b c := by
  have hab : a ≠ b := by rintro rfl; have := h.ccw; simp [cross] at this
  have hbc : b ≠ c := by rintro rfl; have := h.ccw; unfold cross at this; linarith
  have hca : c ≠ a := by rintro rfl; have := h.ccw; unfold cross at this; linarith
  have h1 := (hi.ne_iff h.left h.mid).2 hab
  have h2 := (hi.ne_iff h.mid h.right).2 hbc
  have h3 := (hi.ne_iff h.right h.left).2 hca
  rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2 <;>
    rcases h3.lt_or_gt with h3 | h3
  · linarith
  · exact ⟨![a, b, c], ⟨h, h1, h3⟩, rfl⟩
  · exact ⟨![c, a, b], ⟨h.rotate.rotate, h3, h2⟩, (tri_rotate c a b).symm⟩
  · exact ⟨![a, b, c], ⟨h, h1, h3⟩, rfl⟩
  · exact ⟨![b, c, a], ⟨h.rotate, h2, h1⟩, tri_rotate a b c⟩
  · exact ⟨![b, c, a], ⟨h.rotate, h2, h1⟩, tri_rotate a b c⟩
  · exact ⟨![c, a, b], ⟨h.rotate.rotate, h3, h2⟩, (tri_rotate c a b).symm⟩
  · linarith

omit hX in
/-- Different triangles of the triangulation have disjoint interiors. -/
lemma canon_disjoint {ω : ℂ → ℝ} (hω : IsGeneric X ω) (hXc : X.Countable) {s t : Fin 3 → ℂ}
    (hs : IsCanon X ω s) (ht : IsCanon X ω t) (hne : s ≠ t) :
    Disjoint (interior (tri (s 0) (s 1) (s 2))) (interior (tri (t 0) (t 1) (t 2))) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hn
  refine hne ?_
  obtain ⟨p, ⟨hp1, hp2⟩, hpO⟩ := (dense_off hXc).inter_open_nonempty _
    (isOpen_interior.inter isOpen_interior) hn
  replace hp1 := interior_subset hp1
  replace hp2 := interior_subset hp2
  obtain ⟨hs, s1, s2⟩ := hs
  obtain ⟨ht, t1, t2⟩ := ht
  obtain ⟨q1, q2, q3⟩ := pos_of_off hpO ht.left ht.mid ht.right ht.ccw hp2
  have v0 := vertex_mem_of_common hω hs ht hp1 hp2 q2
  have v1 := vertex_mem_of_common hω hs ht.rotate hp1 (by rwa [tri_rotate]) q3
  have v2 := vertex_mem_of_common hω hs ht.rotate.rotate hp1 (by rwa [tri_rotate, tri_rotate]) q1
  have c1 := hs.ccw
  have c2 := ht.ccw
  have : t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 := by
    generalize s 0 = a at *; generalize s 1 = b at *; generalize s 2 = c at *
    generalize t 0 = a' at *; generalize t 1 = b' at *; generalize t 2 = c' at *
    clear hs ht hp1 hp2 q1 q2 q3
    rcases v0 with rfl | rfl | rfl <;> rcases v1 with rfl | rfl | rfl <;>
      rcases v2 with rfl | rfl | rfl <;>
      first
        | exact ⟨rfl, rfl, rfl⟩
        | (exfalso; linarith)
        | (exfalso; unfold cross at c1 c2; linarith)
  funext i
  fin_cases i
  · exact this.1.symm
  · exact this.2.1.symm
  · exact this.2.2.symm

/-- Across every edge there is another triangle of the triangulation. -/
lemma exists_across {ω : ℂ → ℝ} (hω : IsGeneric X ω) (hi : InjOn ω X) {u v w : ℂ}
    (h : IsLex X ω w u v) :
    ∃ (t : Fin 3 → ℂ) (j : Fin 3), IsCanon X ω t ∧ t (j + 1) = v ∧ t (j + 2) = u := by
  have hC := h.ccw
  set m : ℂ := (u + v) / 2 with hm
  set U : Set ℂ := {p | cross u v p < 0} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_cross _ _) continuous_const
  have hmU : m ∈ closure U := by
    -- `m - ε (w - m)` lies in `U`.
    have hc : Continuous fun ε : ℝ ↦ m - (ε : ℂ) * (w - m) := by fun_prop
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
    have := image_closure_subset_closure_image hc (mem_image_of_mem _ h0)
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
    refine closure_mono ?_ this
    rintro _ ⟨ε, hε, rfl⟩
    have e : cross u v (m - (ε : ℂ) * (w - m)) = -(ε * cross w u v) := by
      simp [cross, hm]; ring
    rw [hU, mem_ofPred_eq, e]
    exact neg_neg_of_pos (mul_pos hε hC)
  obtain ⟨a, b, c, h', hmt, p, hpt, hpU⟩ := exists_isLex_of_mem_closure hX ω hUo hmU
  obtain ⟨t, ht, htt⟩ := exists_canon hi h'
  rw [← htt] at hmt hpt
  have hm1 : cross v w m = cross w u v / 2 := by simp [cross, hm]; ring
  have hm2 : cross w u m = cross w u v / 2 := by simp [cross, hm]; ring
  have hm3 : cross u v m = 0 := by simp [cross, hm]; ring
  have hmw : m ∈ tri w u v := (mem_tri_iff hC).2 ⟨by linarith, by linarith, by linarith⟩
  have hu := vertex_mem_of_common hω ht.1 h.rotate hmt (by rwa [tri_rotate]) (by linarith)
  have hv := vertex_mem_of_common hω ht.1 h.rotate.rotate hmt
    (by rwa [tri_rotate, tri_rotate]) (by linarith)
  obtain ⟨p1, p2, p3⟩ := (mem_tri_iff ht.1.ccw).1 hpt
  have hpU' : cross u v p < 0 := hpU
  have huv : u ≠ v := by rintro rfl; unfold cross at hC; linarith
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv] at hpU'; linarith
  · exact ⟨t, 1, ht, hv.symm, hu.symm⟩
  · exact ⟨t, 2, ht, hv.symm, hu.symm⟩
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv] at hpU'; linarith
  · rw [hu, hv] at hpU'; linarith
  · exact ⟨t, 0, ht, hv.symm, hu.symm⟩
  · exact absurd (hu.trans hv.symm) huv

omit hX in
lemma isLex_index {ω : ℂ → ℝ} {t : Fin 3 → ℂ} (h : IsLex X ω (t 0) (t 1) (t 2)) (i : Fin 3) :
    IsLex X ω (t i) (t (i + 1)) (t (i + 2)) := by
  fin_cases i
  · exact h
  · exact h.rotate
  · exact h.rotate.rotate

/-- A locally finite set with a point in every open disc of radius `2` has a Delaunay
triangulation. -/
theorem exists_delaunayTriangulation_of_dense : Nonempty (DelaunayTriangulation X) := by
  obtain ⟨ω, hi, hω⟩ := exists_generic_height hX.countable
  replace hω : IsGeneric X ω := hω
  have hnb (t : {t // IsCanon X ω t}) (i : Fin 3) : ∃ (t' : {t // IsCanon X ω t}) (j : Fin 3),
      t'.val (j + 1) = t.val (i + 2) ∧ t'.val (j + 2) = t.val (i + 1) := by
    obtain ⟨t', j, h1, h2⟩ := exists_across hX hω hi (isLex_index t.property.1 i)
    exact ⟨⟨t', h1⟩, j, h2⟩
  choose nb ret hnb1 hnb2 using hnb
  have hlong (t : {t // IsCanon X ω t}) : ∃ k : Fin 3, ∀ i,
      dist (t.val (i + 1)) (t.val (i + 2)) ≤ dist (t.val (k + 1)) (t.val (k + 2)) := by
    obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image
      (fun i : Fin 3 ↦ dist (t.val (i + 1)) (t.val (i + 2))) Finset.univ_nonempty
    exact ⟨k, fun i ↦ hk i (Finset.mem_univ i)⟩
  choose long hlong using hlong
  exact ⟨{
    ι := {t // IsCanon X ω t}
    pt := fun t ↦ t.val
    pt_mem := fun t i ↦ (isLex_index t.property.1 i).left
    ccw := fun t ↦ t.property.1.ccw
    cc := fun t ↦ circ (t.val 0) (t.val 1) (t.val 2)
    R := fun t ↦ dist (t.val 0) (circ (t.val 0) (t.val 1) (t.val 2))
    dist_cc := by
      rintro ⟨t, ht⟩ i
      have h1 := dist_circ_rotate ht.1.ccw.ne'
      have h2 := dist_circ_rotate ht.1.rotate.ccw.ne'
      rw [circ_rotate] at h2
      fin_cases i
      · rfl
      · exact h1
      · exact h2.trans h1
    le_dist_cc := fun t x hx ↦ t.property.1.le_dist hx
    iUnion_eq_univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      obtain ⟨a, b, c, h, hz, -⟩ := exists_isLex_of_mem_closure hX ω isOpen_univ
        (m := z) (by simp)
      obtain ⟨t, ht, htt⟩ := exists_canon hi h
      exact mem_iUnion.2 ⟨⟨t, ht⟩, by rw [htt]; exact hz⟩
    pairwise_disjoint_interior := fun s t hst ↦
      canon_disjoint hω hX.countable s.property t.property fun h ↦ hst (Subtype.ext h)
    nb := nb
    ret := ret
    pt_nb_left := hnb1
    pt_nb_right := hnb2
    long := long
    dist_le_long := hlong }⟩

omit hX in
/-- The centres of a saturated packing have a Delaunay triangulation. -/
theorem exists_delaunayTriangulation {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hsat : IsSaturated 𝔓) : Nonempty (DelaunayTriangulation (centers 𝔓)) :=
  exists_delaunayTriangulation_of_dense ⟨finite_centers_inter h𝔓, exists_center_dist_lt h𝔓 hsat⟩

end PentagonPacking
