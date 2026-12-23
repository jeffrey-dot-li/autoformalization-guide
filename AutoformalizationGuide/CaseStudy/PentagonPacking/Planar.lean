/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.LinearCombination
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Heron

/-!
# Triangles in the plane

Oriented areas and closed triangles in `ℂ`, in coordinates.

* `cross a b c` is twice the signed area of the triangle `a, b, c`; it is positive iff the
  vertices are in counterclockwise order.
* `tri a b c` is the closed triangle.
* `mem_tri_iff` describes `tri a b c` by three signed areas.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set

/-- Twice the signed area of the triangle `a, b, c`. -/
def cross (a b c : ℂ) : ℝ := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- The closed triangle with vertices `a, b, c`. -/
noncomputable def tri (a b c : ℂ) : Set ℂ := convexHull ℝ {a, b, c}

lemma cross_rotate (a b c : ℂ) : cross b c a = cross a b c := by unfold cross; ring

lemma cross_swap (a b c : ℂ) : cross b a c = -cross a b c := by unfold cross; ring

lemma cross_add (a b c z : ℂ) : cross a b z + cross b c z + cross c a z = cross a b c := by
  unfold cross; ring

lemma tri_rotate (a b c : ℂ) : tri b c a = tri a b c := by
  unfold tri; congr 1; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

@[fun_prop]
lemma continuous_cross (a b : ℂ) : Continuous fun z ↦ cross a b z := by
  unfold cross; fun_prop

lemma dist_sq_eq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- Points of a triangle in barycentric coordinates. -/
lemma mem_tri {a b c z : ℂ} : z ∈ tri a b c ↔
    ∃ x y w : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ w ∧ x + y + w = 1 ∧ (x : ℂ) * a + y * b + w * c = z := by
  unfold tri
  rw [convexHull_insert ⟨b, by simp⟩, convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, q, ⟨s, t, hs, ht, hst, rfl⟩, u, v, hu, hv, huv, rfl⟩
    refine ⟨u, v * s, v * t, hu, by positivity, by positivity, ?_, ?_⟩
    · linear_combination huv + v * hst
    · simp only [real_smul]; push_cast; ring
  · rintro ⟨x, y, w, hx, hy, hw, h, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hy hw) with h0 | h0
    · have hy0 : y = 0 := by linarith
      have hw0 : w = 0 := by linarith
      refine ⟨a, rfl, b, left_mem_segment _ _ _, 1, 0, by norm_num, le_rfl, by norm_num, ?_⟩
      have : x = 1 := by linarith
      simp [hy0, hw0, this]
    · refine ⟨a, rfl, (y / (y + w) : ℝ) • b + (w / (y + w) : ℝ) • c,
        ⟨_, _, by positivity, by positivity, by field_simp, rfl⟩, x, y + w, hx, h0.le,
        by linarith, ?_⟩
      have h1 : ((y : ℂ) + w) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [real_smul]; push_cast; field_simp; ring

/-- A counterclockwise triangle is the intersection of three half-planes. -/
lemma mem_tri_iff {a b c : ℂ} (h : 0 < cross a b c) {z : ℂ} :
    z ∈ tri a b c ↔ 0 ≤ cross a b z ∧ 0 ≤ cross b c z ∧ 0 ≤ cross c a z := by
  rw [mem_tri]
  constructor
  · rintro ⟨x, y, w, hx, hy, hw, hs, rfl⟩
    have hx' : x = 1 - y - w := by linarith
    have e1 : cross a b ((x : ℂ) * a + y * b + w * c) = w * cross a b c := by
      subst hx'; simp [cross]; ring
    have e2 : cross b c ((x : ℂ) * a + y * b + w * c) = x * cross a b c := by
      subst hx'; simp [cross]; ring
    have e3 : cross c a ((x : ℂ) * a + y * b + w * c) = y * cross a b c := by
      subst hx'; simp [cross]; ring
    rw [e1, e2, e3]
    exact ⟨by positivity, by positivity, by positivity⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cross b c z / cross a b c, cross c a z / cross a b c, cross a b z / cross a b c,
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_eq_one_iff_eq h.ne', ← cross_add a b c z]; ring
    · have hne := h.ne'
      apply Complex.ext <;> simp <;> field_simp <;> unfold cross <;> ring

/-- The interior of a counterclockwise triangle. -/
lemma mem_interior_tri {a b c : ℂ} (h : 0 < cross a b c) {z : ℂ} (h1 : 0 < cross a b z)
    (h2 : 0 < cross b c z) (h3 : 0 < cross c a z) : z ∈ interior (tri a b c) := by
  rw [mem_interior]
  refine ⟨{w | 0 < cross a b w} ∩ ({w | 0 < cross b c w} ∩ {w | 0 < cross c a w}),
    fun w hw ↦ (mem_tri_iff h).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, ?_, h1, h2, h3⟩
  exact (isOpen_lt continuous_const (continuous_cross _ _)).inter
    ((isOpen_lt continuous_const (continuous_cross _ _)).inter
      (isOpen_lt continuous_const (continuous_cross _ _)))

lemma isClosed_tri (a b c : ℂ) : IsClosed (tri a b c) :=
  (Set.toFinite {a, b, c}).isClosed_convexHull ℝ

lemma left_mem_tri (a b c : ℂ) : a ∈ tri a b c := subset_convexHull ℝ _ (by simp)

/-- Twice the area in terms of the edge lengths. -/
lemma four_cross_sq (a b c : ℂ) :
    4 * cross a b c ^ 2 = heronSq (dist b c ^ 2) (dist c a ^ 2) (dist a b ^ 2) := by
  simp only [dist_sq_eq]; unfold cross heronSq; ring

/-- Heron's formula. -/
lemma cross_div_two {a b c : ℂ} (h : 0 ≤ cross a b c) :
    cross a b c / 2 = heron (dist b c) (dist c a) (dist a b) := by
  rw [heron, ← four_cross_sq, show 4 * cross a b c ^ 2 = (2 * cross a b c) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

end PentagonPacking
