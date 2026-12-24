/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Orientation
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ShortTriangle

/-!
# Coordinates for two pentagons in contact

This is Appendix A.1 and a part of Appendix A.2 of Hales–Kusner. When two pentagons touch, a vertex
of one of them (the *pointer*) lies on an edge of the other one (the *receptor*). The position of
the receptor relative to the pointer is given by two numbers, `x ∈ [0, 2σ]` and `α ∈ [0, 2π/5]`.

Let `B` be the pointer and `A` the receptor, and let `v` be the vertex of `B` on the edge of `A`.
Seen from `v` with the centre of `B` behind, `u_A` is the right end of the edge of `A` and `w_A` is
the left end, and `u_B` is the neighbour of `v` in `B` on the right. Then `x` is the distance from
`v` to `w_A`, and `α` is the angle at `v` between `u_B` and `u_A`. See
`figures/contact-coordinates.png`.

* `receptor B j x α`: the receptor, for the pointer `B` with pointer vertex `j`.
* `PointsInto B A x α`: `B` points into `A` with coordinates `(x, α)`.
* `ContactAt A B x α`: the extended coordinates, with `α ∈ [0, 4π/5]`, for both directions.
* `nonOverlap_and_touch_iff`: two pentagons touch without overlap iff they have extended
  coordinates.
* `ContactAt.dist_eq`: the distance of the centres as a function of the coordinates.

The coordinates of a contact are not unique if the pentagons share a segment or meet in a common
vertex. We only need that they exist.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology

/-! ### Definitions -/

/-- The unit vector `e^{i(α - π/5)}`. If the pointer has its centre at `0` and its pointer vertex
at `1`, this is the normal of the receptor edge, directed into the receptor. -/
noncomputable def contactDir (α : ℝ) : ℂ := Complex.exp ((α - Real.pi / 5 : ℝ) * I)

/-- The centre of the receptor, if the pointer has its centre at `0` and its pointer vertex
at `1`. -/
noncomputable def contactCenter (x α : ℝ) : ℂ :=
  1 + contactDir α * ((kappa : ℂ) + (x - sigma : ℝ) * I)

/-- The receptor with coordinates `(x, α)`, for the pointer `B` with pointer vertex `j`. -/
noncomputable def receptor (B : Placed) (j : Fin 5) (x α : ℝ) : Placed where
  center := B.center + B.rot * stdVertex j * contactCenter x α
  rot := Circle.exp (α - Real.pi / 5 + 2 * Real.pi * (j : ℕ) / 5) * B.rot

/-- `B` points into `A` with coordinates `(x, α)`. The pentagons are compared as sets, because a
pentagon has five rotations. -/
structure PointsInto (B A : Placed) (x α : ℝ) : Prop where
  x_mem : x ∈ Icc 0 (2 * sigma)
  α_mem : α ∈ Icc 0 (2 * Real.pi / 5)
  toSet_eq : ∃ j, A.toSet = (receptor B j x α).toSet

/-- Extended coordinates for `A` and `B`. For `α ≤ 2π/5` the pentagon `B` points into `A`, and for
`α ≥ 2π/5` the pentagon `A` points into `B`. For `α = 2π/5` the two conditions are equivalent, by
`pointsInto_boundary_iff`.

For `α ≥ 2π/5` the paper uses the coordinates `(2σ - x, α - 2π/5)` for `A` pointing into `B`. These
describe the mirror image of the pair (see `contactDist_symm`), which has the same distance of the
centres. We do not identify mirror images, so we need `(x, 4π/5 - α)`. See
`figures/extended-coordinates.png`.

TODO(guide): the first draft copied the formula of the paper. A numerical test of
`pointsInto_boundary_iff` showed that this lemma was then false. -/
def ContactAt (A B : Placed) (x α : ℝ) : Prop :=
  PointsInto B A x α ∨ PointsInto A B x (4 * Real.pi / 5 - α)

/-- The function `ℓ(x, α)` of the paper: the distance of the centres. The paper omits the
formula. -/
noncomputable def contactDist (x α : ℝ) : ℝ :=
  √(1 + kappa ^ 2 + (x - sigma) ^ 2 + 2 * kappa * Real.cos (α - Real.pi / 5) -
    2 * (x - sigma) * Real.sin (α - Real.pi / 5))

/-- The function `ℓ` for extended coordinates, with the formula of the paper. -/
noncomputable def contactDistExt (x α : ℝ) : ℝ :=
  if α ≤ 2 * Real.pi / 5 then contactDist x α
  else contactDist (2 * sigma - x) (α - 2 * Real.pi / 5)

/-! ### The vertices of a pentagon in the frame of one vertex -/

lemma dot_neg_left (n z : ℂ) : dot (-n) z = -dot n z := by simp [dot]; ring

lemma dot_self_of_norm {n : ℂ} (hn : ‖n‖ = 1) : dot n n = 1 := by rw [dot_self, hn, one_pow]

/-- The coordinate of `(a + b i) n` in the direction of the unit vector `n`. -/
lemma dot_frame_self {n : ℂ} (hn : ‖n‖ = 1) (a b : ℝ) : dot n ((a + b * I) * n) = a := by
  have h := dot_self_of_norm hn
  simp only [dot, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] at h ⊢
  linear_combination a * h

/-- The coordinate of `(a + b i) n` in the direction of the unit vector `i n`. -/
lemma dot_frame_perp {n : ℂ} (hn : ‖n‖ = 1) (a b : ℝ) : dot (I * n) ((a + b * I) * n) = b := by
  have h := dot_self_of_norm hn
  simp only [dot, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] at h ⊢
  linear_combination b * h

/-- A vector in terms of its coordinates in the directions `n` and `i n`. -/
lemma eq_frame {n : ℂ} (hn : ‖n‖ = 1) (z : ℂ) :
    z = (dot n z : ℝ) * n + (dot (I * n) z : ℝ) * (I * n) := by
  have h := dot_self_of_norm hn
  simp only [dot] at h
  apply Complex.ext
  · simp only [dot, add_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination -z.re * h
  · simp only [dot, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination -z.im * h

/-- The coordinates of the five vertices. -/
lemma zeta_pow_cases (d : Fin 5) : ∃ a b : ℝ, zeta ^ (d : ℕ) = a + b * I ∧
    ((a = 1 ∧ b = 0) ∨ (a = kappa - 1 / 2 ∧ b = 2 * sigma * kappa) ∨ (a = -kappa ∧ b = sigma) ∨
      (a = -kappa ∧ b = -sigma) ∨ (a = kappa - 1 / 2 ∧ b = -(2 * sigma * kappa))) := by
  fin_cases d
  · exact ⟨1, 0, by simp, by simp⟩
  · exact ⟨kappa - 1 / 2, 2 * sigma * kappa, pow_one _, by simp⟩
  · exact ⟨-kappa, sigma, by change zeta ^ 2 = _; rw [zeta_sq]; push_cast; ring, by simp⟩
  · exact ⟨-kappa, -sigma, by change zeta ^ 3 = _; rw [zeta_cube]; push_cast; ring, by simp⟩
  · exact ⟨kappa - 1 / 2, -(2 * sigma * kappa),
      by change zeta ^ 4 = _; rw [zeta_four]; push_cast; ring, by simp⟩

lemma norm_rot_mul_stdVertex (P : Placed) (j : Fin 5) : ‖(P.rot : ℂ) * stdVertex j‖ = 1 := by
  rw [norm_mul, Circle.norm_coe, norm_stdVertex, one_mul]

lemma vert_add (P : Placed) (j d : Fin 5) :
    P.vert (j + d) = P.center + zeta ^ (d : ℕ) * (P.rot * stdVertex j) := by
  rw [Placed.vert, stdVertex_add]; ring

/-- The edge opposite to a vertex. -/
lemma le_dot_vert (P : Placed) (j i : Fin 5) :
    dot (P.rot * stdVertex j) P.center - kappa ≤ dot (P.rot * stdVertex j) (P.vert i) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by abel⟩
  obtain ⟨a, b, h, hab⟩ := zeta_pow_cases d
  rw [vert_add, h, dot_add, dot_frame_self (norm_rot_mul_stdVertex P j)]
  have := kappa_bounds
  rcases hab with h | h | h | h | h <;> linarith [h.1]

/-- If an edge of `Q` has the inner normal `n`, then `n` is the direction of a vertex. -/
lemma exists_vertex_of_edge {Q : Placed} {n : ℂ} (hn : ‖n‖ = 1)
    (hQ : ∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) : ∃ j, n = Q.rot * stdVertex j := by
  obtain ⟨j, hj, -⟩ := exists_edge (P := Q) (n := -n) (by rwa [norm_neg]) fun i ↦ by
    rw [dot_neg_left, dot_neg_left]; linarith [hQ i]
  exact ⟨j, neg_injective hj⟩

/-! ### From a contact to coordinates -/

/-- If `P` has no edge with the outer normal `n`, then it has only one extremal vertex. -/
lemma exists_unique_max {P : Placed} {n : ℂ} (hn : ‖n‖ = 1)
    (h : ¬ ∀ i, dot n (P.vert i) ≤ dot n P.center + kappa) :
    ∃ i₀, ∀ i ≠ i₀, dot n (P.vert i) < dot n (P.vert i₀) := by
  push Not at h
  obtain ⟨i₀, hi₀⟩ := h
  refine ⟨i₀, fun i hi ↦ ?_⟩
  have h1 := dot_le_norm n (P.rot * (stdVertex i + stdVertex i₀))
  rw [hn, norm_mul, Circle.norm_coe] at h1
  have h2 : dot n (P.rot * (stdVertex i + stdVertex i₀)) =
      dot n (P.vert i) + dot n (P.vert i₀) - 2 * dot n P.center := by
    simp only [Placed.vert, mul_add, dot_add]; ring
  rw [h2] at h1
  linarith [norm_add_stdVertex_le hi]

/-- If there is only one extremal vertex, then it is the only extremal point. -/
lemma eq_vert_of_unique_max {P : Placed} {n z : ℂ} {i₀ : Fin 5}
    (h : ∀ i ≠ i₀, dot n (P.vert i) < dot n (P.vert i₀)) (hz : z ∈ P.toSet)
    (hz' : dot n (P.vert i₀) ≤ dot n z) : z = P.vert i₀ := by
  -- The vertex is also extremal in each direction `n + t τ` for small `t > 0`.
  have hside (τ : ℂ) : dot τ z ≤ dot τ (P.vert i₀) := by
    have e (t : ℝ) (w : ℂ) : dot (n + t * τ) w = dot n w + t * dot τ w := by simp [dot]; ring
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
        dot (n + t * τ) (P.vert i) ≤ dot (n + t * τ) (P.vert i₀) := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi; exact Eventually.of_forall fun t ↦ le_rfl
      · have := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
          dot (n + t * τ) (P.vert i₀) - dot (n + t * τ) (P.vert i)) (by fun_prop)
          (by simpa using h i hi)
        exact this.mono fun t ht ↦ by linarith
    obtain ⟨t, ht, ht0⟩ := (ev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have h1 := Placed.dot_le ht hz
    rw [e, e] at h1
    exact le_of_mul_le_mul_left (by linarith) ht0
  have a1 := hside (z - P.vert i₀)
  have a2 : dot (z - P.vert i₀) (z - P.vert i₀) ≤ 0 := by rw [dot_sub]; linarith
  rw [dot_self] at a2
  have : ‖z - P.vert i₀‖ = 0 := by nlinarith [norm_nonneg (z - P.vert i₀)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Separating axes for two pentagons in contact: the separating line can be chosen along an edge
of one of them. We turn the line as far as possible. If it does not lie along an edge, then the
pentagons have only a common vertex, and the line can be turned further. -/
lemma exists_sep_along_edge {P Q : Placed} (h : NonOverlap P Q) (ht : Touch P Q) :
    ∃ n, Sep n P Q ∧ ((∀ i, dot n (P.vert i) ≤ dot n P.center + kappa) ∨
      ∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) := by
  obtain ⟨n, hn, hs⟩ := nonOverlap_iff.1 h
  obtain ⟨z, hzP, hzQ⟩ := ht
  let f : ℝ → ℂ := fun t ↦ Complex.exp (t * I) * n
  have hf : Continuous f := by fun_prop
  have hfn (t : ℝ) : ‖f t‖ = 1 := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hn, one_mul]
  have hcl : IsClosed {t : ℝ | ∀ i j, dot (f t) (P.vert i) ≤ dot (f t) (Q.vert j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (hf.dot' continuous_const) (hf.dot' continuous_const)
  obtain ⟨T, ⟨⟨hT0, hTpi⟩, hT⟩, hmax⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest
    (s := Icc 0 Real.pi ∩ _) ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, fun i j ↦ by simpa [f] using hs i j⟩
  have hsep : Sep (f T) P Q := ⟨hfn T, hT⟩
  -- The line cannot be turned by `π`.
  have hTne : T < Real.pi := by
    refine hTpi.lt_of_ne fun he ↦ ?_
    have h1 := hsep.two_kappa_le
    have h2 := Sep.two_kappa_le ⟨hn, hs⟩
    have h3 : f T = -n := by simp [f, he, Complex.exp_pi_mul_I]
    rw [h3, dot_neg_left] at h1
    linarith [kappa_bounds.1]
  by_contra! H
  obtain ⟨hP, hQ⟩ := H (f T) hsep
  obtain ⟨i₀, hi₀⟩ := exists_unique_max (hfn T) (by push Not; exact hP)
  obtain ⟨j₀, hj₀⟩ := exists_unique_max (P := Q) (n := -f T) (by rw [norm_neg]; exact hfn T) (by
    push Not
    obtain ⟨j, hj⟩ := hQ
    exact ⟨j, by rw [dot_neg_left, dot_neg_left]; linarith⟩)
  have ez : z = P.vert i₀ := eq_vert_of_unique_max hi₀ hzP (hsep.dot_le (P.vert_mem _) hzQ)
  have ez' : z = Q.vert j₀ := eq_vert_of_unique_max hj₀ hzQ (by
    rw [dot_neg_left, dot_neg_left]; linarith [hsep.dot_le hzP (Q.vert_mem j₀)])
  have ev1 : ∀ᶠ t in 𝓝 T, ∀ i, dot (f t) (P.vert i) ≤ dot (f t) z := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i = i₀
    · exact Eventually.of_forall fun t ↦ by rw [hi, ez]
    · have := (isOpen_lt (hf.dot' continuous_const) (hf.dot' continuous_const)).mem_nhds
        (show dot (f T) (P.vert i) < dot (f T) z by rw [ez]; exact hi₀ i hi)
      filter_upwards [this] with t ht using le_of_lt ht
  have ev2 : ∀ᶠ t in 𝓝 T, ∀ j, dot (f t) z ≤ dot (f t) (Q.vert j) := by
    refine eventually_all.2 fun j ↦ ?_
    by_cases hj : j = j₀
    · exact Eventually.of_forall fun t ↦ by rw [hj, ez']
    · have := (isOpen_lt (hf.dot' continuous_const) (hf.dot' continuous_const)).mem_nhds
        (show dot (f T) z < dot (f T) (Q.vert j) by
          have := hj₀ j hj
          rw [dot_neg_left, dot_neg_left] at this
          rw [ez']; linarith)
      filter_upwards [this] with t ht using le_of_lt ht
  have ev3 : ∀ᶠ t in 𝓝[>] T, ((∀ i, dot (f t) (P.vert i) ≤ dot (f t) z) ∧
      ∀ j, dot (f t) z ≤ dot (f t) (Q.vert j)) ∧ t < Real.pi :=
    nhdsWithin_le_nhds ((ev1.and ev2).and (gt_mem_nhds hTne))
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (ev3.and self_mem_nhdsWithin).exists
  have h4 : T < t := h4
  exact absurd (hmax ⟨⟨hT0.trans h4.le, h3.le⟩, fun i j ↦ (h1 i).trans (h2 j)⟩) (not_le.2 h4)

/-- The points of a pentagon on the line through an edge belong to this edge. This is the converse
of `Short.mem_edge`. -/
lemma exists_offset_of_mem_edge {Q : Placed} {n z : ℂ} (hn : ‖n‖ = 1)
    (hQ : ∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) (hz : z ∈ Q.toSet)
    (h : dot n z = dot n Q.center - kappa) :
    ∃ t ∈ Icc (-sigma) sigma, z = Q.center - kappa * n + t * (I * n) := by
  have hk := kappa_bounds
  have hs := Short.sigma_kappa_bounds
  -- `s b - a / 2 ≤ σ + κ / 2` at the vertices, with equality at one end of the edge.
  have key (s : ℝ) (hs1 : s = 1 ∨ s = -1) : s * dot (I * n) (z - Q.center) ≤ sigma := by
    obtain ⟨j, hj⟩ := exists_vertex_of_edge hn hQ
    have e (w : ℂ) : dot ((s : ℂ) * (I * n) - (1 / 2 : ℝ) * n) w =
        s * dot (I * n) w - dot n w / 2 := by simp [dot]; ring
    have h1 := Placed.dot_le (P := Q) (n := (s : ℂ) * (I * n) - (1 / 2 : ℝ) * n)
      (s := s * dot (I * n) Q.center - dot n Q.center / 2 + (sigma + kappa / 2)) (fun i ↦ by
        obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by abel⟩
        obtain ⟨a, b, h, hab⟩ := zeta_pow_cases d
        rw [e, vert_add, h, ← hj, dot_add, dot_add, dot_frame_self hn, dot_frame_perp hn]
        rcases hs1 with rfl | rfl <;> rcases hab with h | h | h | h | h <;> rw [h.1, h.2] <;>
          linarith) hz
    rw [e, h] at h1
    rw [dot_sub]; linarith
  refine ⟨dot (I * n) (z - Q.center), ⟨?_, ?_⟩, ?_⟩
  · linarith [key (-1) (Or.inr rfl)]
  · linarith [key 1 (Or.inl rfl)]
  · have h1 := eq_frame hn (z - Q.center)
    have h2 : dot n (z - Q.center) = -kappa := by rw [dot_sub]; linarith
    rw [h2] at h1
    push_cast at h1
    linear_combination h1

/-- If two pentagons touch and an edge of `Q` lies on the separating line, then a vertex of `P`
belongs to this edge. If `P` also has an edge on the line, this holds because the two edges have the
same length. -/
lemma exists_vert_mem_of_touch {P Q : Placed} {n : ℂ} (h : Sep n P Q) (ht : Touch P Q)
    (hQ : ∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) :
    ∃ i, P.vert i ∈ Q.toSet ∧ dot n (P.vert i) = dot n Q.center - kappa := by
  have hn := h.1
  obtain ⟨z, hzP, hzQ⟩ := ht
  obtain ⟨j, hj⟩ := Q.exists_vert_le hn
  have hz : dot n z = dot n Q.center - kappa :=
    le_antisymm ((h.dot_le hzP (Q.vert_mem j)).trans hj) (Placed.le_dot hQ hzQ)
  by_cases hP : ∀ i, dot n (P.vert i) ≤ dot n P.center + kappa
  · -- Both pentagons have an edge on the line.
    obtain ⟨k, hk⟩ := exists_vertex_of_edge (Q := P) (n := -n) (by rwa [norm_neg]) fun i ↦ by
      rw [dot_neg_left, dot_neg_left]; linarith [hP i]
    have hPz : dot n z = dot n P.center + kappa := by
      obtain ⟨i, hi⟩ := P.exists_vert_ge hn
      exact le_antisymm (Placed.dot_le hP hzP)
        (hi.trans ((h.dot_le (P.vert_mem i) hzQ)))
    obtain ⟨t, ht, e1⟩ := exists_offset_of_mem_edge hn hQ hzQ hz
    obtain ⟨u, hu, e2⟩ := exists_offset_of_mem_edge (Q := P) (n := -n) (by rwa [norm_neg])
      (fun i ↦ by rw [dot_neg_left, dot_neg_left]; linarith [hP i]) hzP
      (by rw [dot_neg_left, dot_neg_left]; linarith)
    -- The ends of the edge of `P`.
    have v2 : P.vert (k + 2) = Q.center - kappa * n + (t + u - sigma : ℝ) * (I * n) := by
      rw [vert_add, ← hk, show ((2 : Fin 5) : ℕ) = 2 from rfl, zeta_sq]
      push_cast; linear_combination e1 - e2
    have v3 : P.vert (k + 3) = Q.center - kappa * n + (t + u + sigma : ℝ) * (I * n) := by
      rw [vert_add, ← hk, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube]
      push_cast; linear_combination e1 - e2
    have hd (s : ℝ) : dot n (Q.center - kappa * n + (s : ℝ) * (I * n)) =
        dot n Q.center - kappa := by
      have := dot_frame_self hn (-kappa) s
      rw [show Q.center - kappa * n + (s : ℝ) * (I * n) =
        Q.center + ((-kappa : ℝ) + s * I) * n by push_cast; ring, dot_add, this]; ring
    rcases le_total 0 (t + u) with h0 | h0
    · refine ⟨k + 2, ?_, by rw [v2, hd]⟩
      rw [v2]; exact Short.mem_edge hn hQ (by linarith) (by linarith [ht.2, hu.2])
    · refine ⟨k + 3, ?_, by rw [v3, hd]⟩
      rw [v3]; exact Short.mem_edge hn hQ (by linarith [ht.1, hu.1]) (by linarith)
  · obtain ⟨i₀, hi₀⟩ := exists_unique_max hn hP
    have := eq_vert_of_unique_max hi₀ hzP (h.dot_le (P.vert_mem _) hzQ)
    exact ⟨i₀, this ▸ hzQ, this ▸ hz⟩

lemma sin_sub_pi_div_five (t : ℝ) :
    Real.sin (t - Real.pi / 5) = Real.sin t * kappa - Real.cos t * sigma := Real.sin_sub _ _

lemma sin_add_pi_div_five (t : ℝ) :
    Real.sin (t + Real.pi / 5) = Real.sin t * kappa + Real.cos t * sigma := Real.sin_add _ _

/-- The coordinate of a vertex in the direction which forms the angle `t` with the vertex `j`. -/
lemma dot_exp_vert (P : Placed) (j d : Fin 5) (t : ℝ) {a b : ℝ}
    (h : zeta ^ (d : ℕ) = a + b * I) :
    dot (Complex.exp (t * I) * (P.rot * stdVertex j)) (P.vert (j + d)) =
      dot (Complex.exp (t * I) * (P.rot * stdVertex j)) P.center +
        (Real.cos t * a + Real.sin t * b) := by
  rw [vert_add, h, dot_add, mul_comm (Complex.exp _), mul_comm (_ + _ : ℂ),
    dot_mul_left _ _ _ (norm_rot_mul_stdVertex P j)]
  simp [dot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- If the vertex `j` is extremal in the direction `n`, then `n` and this vertex form an angle of
at most `π/5`. -/
lemma exists_contactDir_eq {P : Placed} {n : ℂ} {j : Fin 5} (hn : ‖n‖ = 1)
    (h : ∀ i, dot n (P.vert i) ≤ dot n (P.vert j)) :
    ∃ α ∈ Icc 0 (2 * Real.pi / 5), n = contactDir α * (P.rot * stdVertex j) := by
  have hp := norm_rot_mul_stdVertex P j
  have hp0 : (P.rot : ℂ) * stdVertex j ≠ 0 := norm_pos_iff.1 (by rw [hp]; norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = arg (n / (P.rot * stdVertex j)) := ⟨_, rfl⟩
  have e : n = Complex.exp (t * I) * (P.rot * stdVertex j) := by
    have := Complex.norm_mul_exp_arg_mul_I (n / (P.rot * stdVertex j))
    rw [norm_div, hn, hp, div_one, ofReal_one, one_mul, ← ht] at this
    rw [this, div_mul_cancel₀ _ hp0]
  have h0 := dot_exp_vert P j 0 t (a := 1) (b := 0) (by simp)
  have h1 := dot_exp_vert P j 1 t (a := kappa - 1 / 2) (b := 2 * sigma * kappa) (pow_one _)
  have h4 := dot_exp_vert P j 4 t (a := kappa - 1 / 2) (b := -(2 * sigma * kappa))
    (by change zeta ^ 4 = _; rw [zeta_four]; push_cast; ring)
  rw [← e] at h0 h1 h4
  rw [add_zero] at h0
  have g1 := h (j + 1)
  have g4 := h (j + 4)
  rw [h0, h1] at g1
  rw [h0, h4] at g4
  have hs := sigma_pos
  have hs2 := sigma_quadratic
  have hpi := Real.pi_pos
  have b1 : Real.sin (t - Real.pi / 5) ≤ 0 := by
    rw [sin_sub_pi_div_five]
    refine le_of_mul_le_mul_left (a := 2 * sigma) ?_ (by linarith)
    linear_combination g1 - Real.cos t / 2 * hs2
  have b2 : 0 ≤ Real.sin (t + Real.pi / 5) := by
    rw [sin_add_pi_div_five]
    refine le_of_mul_le_mul_left (a := 2 * sigma) ?_ (by linarith)
    linear_combination g4 - Real.cos t / 2 * hs2
  have r1 : -Real.pi < t := ht ▸ neg_pi_lt_arg _
  have r2 : t ≤ Real.pi := ht ▸ arg_le_pi _
  have c1 : t ≤ Real.pi / 5 := by
    by_contra! hc
    exact absurd (Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi / 5) (by linarith)
      (by linarith)) (not_lt.2 b1)
  have c2 : -(Real.pi / 5) ≤ t := by
    by_contra! hc
    exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt (x := t + Real.pi / 5) (by linarith)
      (by linarith)) (not_lt.2 b2)
  refine ⟨t + Real.pi / 5, ⟨by linarith, by linarith⟩, ?_⟩
  rw [contactDir, add_sub_cancel_right]; exact e

/-- The normal of the receptor edge is the direction of the opposite vertex of the receptor. -/
lemma receptor_rot (B : Placed) (j : Fin 5) (x α : ℝ) :
    ((receptor B j x α).rot : ℂ) = contactDir α * (B.rot * stdVertex j) := by
  simp only [receptor, Circle.coe_mul, Circle.coe_exp, contactDir, stdVertex_eq]
  rw [ofReal_add, add_mul, Complex.exp_add]; ring

/-- A pentagon is determined by its centre and the inner normal of one edge. -/
lemma toSet_eq_receptor {A B : Placed} {j : Fin 5} {x α : ℝ}
    (hA : ∀ i, dot (contactDir α * (B.rot * stdVertex j)) A.center - kappa ≤
      dot (contactDir α * (B.rot * stdVertex j)) (A.vert i))
    (hc : A.center = B.center + B.rot * stdVertex j * contactCenter x α) :
    A.toSet = (receptor B j x α).toSet := by
  refine Placed.toSet_eq_iff.2 ⟨hc, ?_⟩
  obtain ⟨k, hk⟩ := exists_vertex_of_edge (by
    rw [norm_mul, contactDir, Complex.norm_exp_ofReal_mul_I, norm_rot_mul_stdVertex, one_mul]) hA
  rw [receptor_rot, hk, mul_pow, stdVertex_pow, mul_one]

/-- If `B` touches an edge of `A` which lies on the separating line, then `B` points into `A`. -/
lemma Sep.exists_pointsInto {A B : Placed} {n : ℂ} (h : Sep n B A) (ht : Touch B A)
    (hA : ∀ j, dot n A.center - kappa ≤ dot n (A.vert j)) : ∃ x α, PointsInto B A x α := by
  obtain ⟨i, hi, hi'⟩ := exists_vert_mem_of_touch h ht hA
  obtain ⟨j, hj⟩ := A.exists_vert_le h.1
  obtain ⟨α, hα, e⟩ := exists_contactDir_eq (P := B) (j := i) h.1 fun k ↦ by
    rw [hi']; exact (h.2 k j).trans hj
  obtain ⟨t, ⟨ht1, ht2⟩, e'⟩ := exists_offset_of_mem_edge h.1 hA hi hi'
  refine ⟨sigma - t, α, ⟨by linarith, by linarith⟩, hα, i, toSet_eq_receptor (by rwa [← e]) ?_⟩
  rw [Placed.vert] at e'
  have e2 : (B.rot : ℂ) * stdVertex i * contactCenter (sigma - t) α =
      B.rot * stdVertex i + n * (kappa - t * I) := by
    rw [e, contactCenter]; push_cast; ring
  rw [e2]; linear_combination -e'

/-- When two pentagons touch, one of them points into the other one. -/
theorem exists_pointsInto {A B : Placed} (h : NonOverlap A B) (ht : Touch A B) :
    (∃ x α, PointsInto B A x α) ∨ ∃ x α, PointsInto A B x α := by
  obtain ⟨n, hs, h1 | h1⟩ := exists_sep_along_edge h ht
  · refine Or.inl (hs.symm.exists_pointsInto ht.symm fun j ↦ ?_)
    rw [dot_neg_left, dot_neg_left]; linarith [h1 j]
  · exact Or.inr (hs.exists_pointsInto ht h1)

/-! ### From coordinates to a contact -/

lemma norm_contactDir_mul (B : Placed) (j : Fin 5) (α : ℝ) :
    ‖contactDir α * (B.rot * stdVertex j)‖ = 1 := by
  rw [norm_mul, contactDir, Complex.norm_exp_ofReal_mul_I, norm_rot_mul_stdVertex, one_mul]

/-- The receptor has an edge with the inner normal `contactDir α`. -/
lemma le_dot_receptor (B : Placed) (j : Fin 5) (x α : ℝ) (i : Fin 5) :
    dot (contactDir α * (B.rot * stdVertex j)) (receptor B j x α).center - kappa ≤
      dot (contactDir α * (B.rot * stdVertex j)) ((receptor B j x α).vert i) := by
  have := le_dot_vert (receptor B j x α) 0 i
  rwa [show stdVertex 0 = 1 by simp [stdVertex], mul_one, receptor_rot] at this

/-- The pointer vertex, as a point of the edge of the receptor. -/
lemma vert_eq_receptor (B : Placed) (j : Fin 5) (x α : ℝ) :
    B.vert j = (receptor B j x α).center - kappa * (contactDir α * (B.rot * stdVertex j)) +
      (sigma - x : ℝ) * (I * (contactDir α * (B.rot * stdVertex j))) := by
  simp only [Placed.vert, receptor, contactCenter]; push_cast; ring

/-- The edge of the receptor lies on a separating line. -/
lemma sep_receptor (B : Placed) (j : Fin 5) {x α : ℝ} (hα : α ∈ Icc 0 (2 * Real.pi / 5)) :
    Sep (contactDir α * (B.rot * stdVertex j)) B (receptor B j x α) := by
  have hn := norm_contactDir_mul B j α
  refine ⟨hn, fun i k ↦ ?_⟩
  -- The pointer vertex is on the line.
  have hv : dot (contactDir α * (B.rot * stdVertex j)) (B.vert j) =
      dot (contactDir α * (B.rot * stdVertex j)) (receptor B j x α).center - kappa := by
    have := dot_frame_self hn (-kappa) (sigma - x)
    rw [vert_eq_receptor B j x α]
    generalize contactDir α * (B.rot * stdVertex j) = n at this ⊢
    rw [show (receptor B j x α).center - kappa * n + (sigma - x : ℝ) * (I * n) =
      (receptor B j x α).center + ((-kappa : ℝ) + (sigma - x : ℝ) * I) * n by push_cast; ring,
      dot_add, this]; ring
  refine le_trans ?_ (hv.trans_le (le_dot_receptor B j x α k))
  -- The other vertices of `B` are behind it.
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by abel⟩
  obtain ⟨a, b, h, hab⟩ := zeta_pow_cases d
  obtain ⟨t, ht⟩ : ∃ t, t = α - Real.pi / 5 := ⟨_, rfl⟩
  have h0 := dot_exp_vert B j 0 t (a := 1) (b := 0) (by simp)
  rw [add_zero] at h0
  rw [contactDir, ← ht, h0, dot_exp_vert B j d t h]
  have hpi := Real.pi_pos
  have b1 : Real.sin (t - Real.pi / 5) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hα.2]) (by linarith [hα.1])
  have b2 : 0 ≤ Real.sin (t + Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2])
  rw [sin_sub_pi_div_five] at b1
  rw [sin_add_pi_div_five] at b2
  have hs := sigma_pos
  have hk := kappa_bounds
  have hs1 := sigma_sq
  have hs2 := sigma_quadratic
  have hc : 0 ≤ Real.cos t := by
    refine le_of_mul_le_mul_right (a := sigma) ?_ hs
    linarith
  have m1 := mul_nonneg hs.le (sub_nonneg.2 b1)
  have m2 := mul_nonneg hs.le b2
  have m3 : 0 ≤ Real.cos t * (kappa * (1 + kappa) - sigma ^ 2) :=
    mul_nonneg hc (by rw [hs1]; nlinarith)
  -- The case of the pointer vertex itself is closed by `rw`.
  rcases hab with h | h | h | h | h <;> rw [h.1, h.2]
  · nlinarith
  · refine add_le_add_right (le_of_mul_le_mul_left (a := kappa) ?_ (by linarith)) _
    linarith
  · refine add_le_add_right (le_of_mul_le_mul_left (a := kappa) ?_ (by linarith)) _
    linarith
  · nlinarith

/-- The pointer vertex belongs to the receptor. -/
lemma vert_mem_receptor (B : Placed) (j : Fin 5) {x α : ℝ} (hx : x ∈ Icc 0 (2 * sigma)) :
    B.vert j ∈ (receptor B j x α).toSet := by
  rw [vert_eq_receptor B j x α]
  exact Short.mem_edge (norm_contactDir_mul B j α) (le_dot_receptor B j x α) (by linarith [hx.2])
    (by linarith [hx.1])

lemma PointsInto.nonOverlap {B A : Placed} {x α : ℝ} (h : PointsInto B A x α) :
    NonOverlap A B := by
  obtain ⟨j, hj⟩ := h.toSet_eq
  rw [NonOverlap, hj]
  exact (sep_receptor B j h.α_mem).nonOverlap.symm

lemma PointsInto.touch {B A : Placed} {x α : ℝ} (h : PointsInto B A x α) : Touch A B := by
  obtain ⟨j, hj⟩ := h.toSet_eq
  exact ⟨B.vert j, hj ▸ vert_mem_receptor B j h.x_mem, B.vert_mem j⟩

/-! ### The distance of the centres -/

lemma norm_contactCenter (x α : ℝ) : ‖contactCenter x α‖ = contactDist x α := by
  rw [contactDist, ← Real.sqrt_sq (norm_nonneg (contactCenter x α)), Complex.sq_norm,
    Complex.normSq_apply]
  congr 1
  have h := Real.sin_sq_add_cos_sq (α - Real.pi / 5)
  simp only [contactCenter, contactDir, add_re, add_im, mul_re, mul_im, one_re, one_im, ofReal_re,
    ofReal_im, I_re, I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (kappa ^ 2 + (x - sigma) ^ 2) * h

lemma PointsInto.dist_eq {B A : Placed} {x α : ℝ} (h : PointsInto B A x α) :
    dist A.center B.center = contactDist x α := by
  obtain ⟨j, hj⟩ := h.toSet_eq
  rw [Placed.center_eq hj, dist_eq_norm, receptor, add_sub_cancel_left, norm_mul,
    norm_rot_mul_stdVertex, one_mul, norm_contactCenter]

/-- The symmetry (A.1) of the paper, for a reflection of the two pentagons. -/
lemma contactDist_symm (x α : ℝ) :
    contactDist (2 * sigma - x) (2 * Real.pi / 5 - α) = contactDist x α := by
  rw [contactDist, contactDist,
    show 2 * Real.pi / 5 - α - Real.pi / 5 = -(α - Real.pi / 5) by ring, Real.cos_neg, Real.sin_neg]
  congr 1; ring

/-- The two formulas for the distance agree at `α = 2π/5`. -/
lemma contactDist_boundary (x : ℝ) :
    contactDist x (2 * Real.pi / 5) = contactDist (2 * sigma - x) 0 := by
  rw [← contactDist_symm x, sub_self]

/-! ### Extended coordinates -/

lemma contactDir_boundary : contactDir (2 * Real.pi / 5) = kappa + sigma * I := by
  rw [contactDir, show 2 * Real.pi / 5 - Real.pi / 5 = Real.pi / 5 by ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp [kappa]
  · rw [Complex.exp_ofReal_mul_I_im, show ((kappa : ℂ) + sigma * I).im = sigma by simp]; rfl

/-- One direction of `pointsInto_boundary_iff`. The new pointer vertex is the end `w_A` of the edge
of `A`. -/
lemma PointsInto.swap {A B : Placed} {x : ℝ} (h : PointsInto B A x (2 * Real.pi / 5)) :
    PointsInto A B x (2 * Real.pi / 5) := by
  obtain ⟨j, hj⟩ := h.toSet_eq
  obtain ⟨hc, hr⟩ := Placed.toSet_eq_iff.1 hj
  have hsq : (kappa : ℂ) ^ 2 + sigma ^ 2 = 1 := by
    have : ((sigma ^ 2 : ℝ) : ℂ) = ((1 - kappa ^ 2 : ℝ) : ℂ) := by rw [sigma_sq]
    push_cast at this; linear_combination this
  set p : ℂ := B.rot * stdVertex j with hp
  set n : ℂ := contactDir (2 * Real.pi / 5) * p with hn
  have hnp : n = (kappa + sigma * I) * p := by rw [hn, contactDir_boundary]
  -- The normal of the common edge is a vertex of `A`.
  obtain ⟨l, hl⟩ : ∃ l, (A.rot : ℂ) * stdVertex l = n := by
    have h0 : (A.rot : ℂ) ≠ 0 := Circle.coe_ne_zero _
    obtain ⟨l, hl⟩ := exists_stdVertex (z := n / A.rot) (by
      rw [div_pow, hr, receptor_rot, ← hp, ← hn, div_self]
      exact pow_ne_zero _ (norm_pos_iff.1 (by rw [hn, hp, norm_contactDir_mul]; norm_num)))
    exact ⟨l, by rw [hl]; field_simp⟩
  -- The new pointer vertex has the direction opposite to the old one.
  have hq : (A.rot : ℂ) * stdVertex (l + 2) = -p := by
    rw [stdVertex_add, show ((2 : Fin 5) : ℕ) = 2 from rfl, zeta_sq]
    linear_combination (-(kappa : ℂ) + sigma * I) * hl + (-(kappa : ℂ) + sigma * I) * hnp -
      p * hsq + sigma ^ 2 * p * I_sq
  have hq' : contactDir (2 * Real.pi / 5) * ((A.rot : ℂ) * stdVertex (l + 2)) =
      B.rot * stdVertex (j + 3) := by
    rw [hq, contactDir_boundary, stdVertex_add, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube, hp]
    ring
  refine ⟨h.x_mem, h.α_mem, l + 2, toSet_eq_receptor (fun i ↦ ?_) ?_⟩
  · rw [hq']; exact le_dot_vert B (j + 3) i
  · rw [hc, hq]
    simp only [receptor, contactCenter, ← hp]; ring

/-- For `α = 2π/5` the pentagons share a part of an edge, and each of them points into the other
one. -/
lemma pointsInto_boundary_iff {A B : Placed} {x : ℝ} :
    PointsInto B A x (2 * Real.pi / 5) ↔ PointsInto A B x (2 * Real.pi / 5) :=
  ⟨PointsInto.swap, PointsInto.swap⟩

lemma ContactAt.mem {A B : Placed} {x α : ℝ} (h : ContactAt A B x α) :
    x ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (4 * Real.pi / 5) := by
  have hpi := Real.pi_pos
  rcases h with h | h
  · exact ⟨h.x_mem, h.α_mem.1, by linarith [h.α_mem.2]⟩
  · exact ⟨h.x_mem, by linarith [h.α_mem.2], by linarith [h.α_mem.1]⟩

/-- The distance of the centres in extended coordinates. -/
theorem ContactAt.dist_eq {A B : Placed} {x α : ℝ} (h : ContactAt A B x α) :
    dist A.center B.center = contactDistExt x α := by
  rcases h with h | h
  · rw [h.dist_eq, contactDistExt, ite_eq_left h.α_mem.2]
  · rw [dist_comm, h.dist_eq, contactDistExt]
    split_ifs with hα
    · -- Both conditions hold only for `α = 2π/5`.
      have : α = 2 * Real.pi / 5 := by linarith [h.α_mem.2]
      rw [this]; congr 1; ring
    · rw [← contactDist_symm x]; congr 1; ring

/-- Two pentagons touch without overlap iff they have extended coordinates. -/
theorem nonOverlap_and_touch_iff {A B : Placed} :
    NonOverlap A B ∧ Touch A B ↔ ∃ x α, ContactAt A B x α := by
  constructor
  · rintro ⟨h, ht⟩
    rcases exists_pointsInto h ht with ⟨x, α, h⟩ | ⟨x, α, h⟩
    · exact ⟨x, α, Or.inl h⟩
    · exact ⟨x, 4 * Real.pi / 5 - α, Or.inr (by rwa [sub_sub_cancel])⟩
  · rintro ⟨x, α, h | h⟩
    · exact ⟨h.nonOverlap, h.touch⟩
    · exact ⟨h.nonOverlap.symm, h.touch.symm⟩

end PentagonPacking
