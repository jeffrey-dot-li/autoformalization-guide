/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.AcuteTriangle

/-!
# Triangles with short edges

This is the reduction to triple contact in the proof of Lemma 4.9 of Hales–Kusner (v010). Among
the triangles whose edges are at most `1.72` we take one of least area. If two of its pentagons
`B` and `C` do not touch, then both of them share a part of an edge with `A`
(`LockedBy.face_le`; this uses Lemma 4.8). In this case one of them can slide along `A` towards
the other one, which decreases the area and does not increase any edge.

TODO(guide): the constant `1.72` leaves little room. In a numerical search the smallest possible
longest edge of a triangle was `1.7226`, so the hypothesis for Lemma 4.9 seems to be vacuous, and
for edges up to `1.725` the lemma is false. Our first numerical test of this hypothesis reported no
violation because it had found no triangle at all.

* `exists_edge`: the edges of a pentagon in terms of their normals.
* `Short.exists_triple_contact`: the reduction.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-! ### The edges of a pentagon -/

/-- The rotation by `2π/5`. -/
noncomputable def zeta : ℂ := ((kappa - 1 / 2 : ℝ) : ℂ) + (2 * sigma * kappa : ℝ) * I

lemma kappa_quadratic : 4 * kappa ^ 2 = 2 * kappa + 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [kappa_eq]; linear_combination h / 4

lemma sigma_quadratic : 4 * sigma ^ 2 = 3 - 2 * kappa := by
  linear_combination 4 * sigma_sq - kappa_quadratic

lemma zeta_eq : zeta = Complex.exp ((2 * Real.pi / 5 : ℝ) * I) := by
  have h1 : Real.cos (2 * Real.pi / 5) = kappa - 1 / 2 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
    change 2 * kappa ^ 2 - 1 = _; linear_combination kappa_quadratic / 2
  have h2 : Real.sin (2 * Real.pi / 5) = 2 * sigma * kappa := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]; rfl
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, h1]; simp [zeta]
  · rw [Complex.exp_ofReal_mul_I_im, h2]; simp [zeta]

lemma zeta_pow_five : zeta ^ 5 = 1 := by
  rw [zeta_eq, ← Complex.exp_natCast_mul, ← Complex.exp_two_pi_mul_I]
  congr 1; push_cast; ring

lemma stdVertex_eq_pow (k : Fin 5) : stdVertex k = zeta ^ (k : ℕ) := by
  rw [stdVertex_eq, zeta_eq, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

lemma stdVertex_add (j d : Fin 5) : stdVertex (j + d) = zeta ^ (d : ℕ) * stdVertex j := by
  rw [stdVertex_eq_pow, stdVertex_eq_pow, ← pow_add, Fin.val_add, add_comm (d : ℕ)]
  conv_rhs => rw [← Nat.div_add_mod ((j : ℕ) + d) 5, pow_add, pow_mul, zeta_pow_five, one_pow,
    one_mul]

lemma zeta_sq : zeta ^ 2 = -(kappa : ℂ) + sigma * I := by
  have h1 := kappa_quadratic
  have h2 := sigma_quadratic
  have e : zeta ^ 2 = (((kappa - 1 / 2) ^ 2 - (2 * sigma * kappa) ^ 2 : ℝ) : ℂ) +
      (2 * (kappa - 1 / 2) * (2 * sigma * kappa) : ℝ) * I := by
    unfold zeta; push_cast; linear_combination (2 * sigma * kappa : ℂ) ^ 2 * I_sq
  have r1 : (kappa - 1 / 2) ^ 2 - (2 * sigma * kappa) ^ 2 = -kappa := by
    linear_combination (1 / 4 - sigma ^ 2 : ℝ) * h1 - ((2 * kappa + 1) / 4) * h2 + h1 / 4
  have r2 : 2 * (kappa - 1 / 2) * (2 * sigma * kappa) = sigma := by
    linear_combination sigma * h1
  rw [e, r1, r2]; push_cast; ring

lemma zeta_cube : zeta ^ 3 = -(kappa : ℂ) - sigma * I := by
  -- `ζ³ = (ζ²)⁻¹`, and `ζ²` has norm one.
  have h : zeta ^ 2 * (-(kappa : ℂ) - sigma * I) = 1 := by
    have : ((sigma ^ 2 : ℝ) : ℂ) = ((1 - kappa ^ 2 : ℝ) : ℂ) := by rw [sigma_sq]
    push_cast at this
    rw [zeta_sq]; linear_combination this - (sigma : ℂ) ^ 2 * I_sq
  have h5 := zeta_pow_five
  linear_combination (-(kappa : ℂ) - sigma * I) * h5 - zeta ^ 3 * h

lemma zeta_four : zeta ^ 4 = ((kappa - 1 / 2 : ℝ) : ℂ) - (2 * sigma * kappa : ℝ) * I := by
  have h : zeta * (((kappa - 1 / 2 : ℝ) : ℂ) - (2 * sigma * kappa : ℝ) * I) = 1 := by
    have r : (kappa - 1 / 2) ^ 2 + (2 * sigma * kappa) ^ 2 = 1 := by
      linear_combination (1 / 4 + sigma ^ 2 : ℝ) * kappa_quadratic +
        ((2 * kappa + 1) / 4) * sigma_quadratic - kappa_quadratic / 4
    have r' : (((kappa - 1 / 2) ^ 2 + (2 * sigma * kappa) ^ 2 : ℝ) : ℂ) = 1 := by rw [r]; simp
    unfold zeta; push_cast at r' ⊢
    linear_combination r' - (2 * sigma * kappa : ℂ) ^ 2 * I_sq
  linear_combination (((kappa - 1 / 2 : ℝ) : ℂ) - (2 * sigma * kappa : ℝ) * I) * zeta_pow_five -
    zeta ^ 4 * h

/-- If the pentagon `P` lies on one side of the line with unit normal `n` at distance `κ` from its
centre, then `P` has an edge on this line. Up to rotation, `-n` is a vertex. -/
lemma exists_edge {P : Placed} {n : ℂ} (hn : ‖n‖ = 1)
    (h : ∀ i, dot n (P.vert i) ≤ dot n P.center + kappa) :
    ∃ j, n = -(P.rot * stdVertex j) ∧ P.center + kappa * n + sigma * (I * n) ∈ P.toSet ∧
      P.center + kappa * n - sigma * (I * n) ∈ P.toSet := by
  obtain ⟨j, hj⟩ := P.exists_vert_le hn
  set u : ℂ := P.rot * stdVertex j with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_mul, Circle.norm_coe, norm_stdVertex, one_mul]
  have v2 : P.vert (j + 2) = P.center + (-(kappa : ℂ) * u + sigma * (I * u)) := by
    rw [Placed.vert, stdVertex_add, show ((2 : Fin 5) : ℕ) = 2 from rfl, zeta_sq, hu]; ring
  have v3 : P.vert (j + 3) = P.center + (-(kappa : ℂ) * u - sigma * (I * u)) := by
    rw [Placed.vert, stdVertex_add, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube, hu]; ring
  have h2 := h (j + 2)
  have h3 := h (j + 3)
  have hj' : dot n u ≤ -kappa := by
    rw [Placed.vert, dot_add] at hj; linarith
  -- Write `-n = c u + d (I u)`.
  have e2 : dot n (P.vert (j + 2)) = dot n P.center - kappa * dot n u + sigma * dot n (I * u) := by
    rw [v2]; simp [dot]; ring
  have e3 : dot n (P.vert (j + 3)) = dot n P.center - kappa * dot n u - sigma * dot n (I * u) := by
    rw [v3]; simp [dot]; ring
  rw [e2] at h2; rw [e3] at h3
  have hsq : dot n u ^ 2 + dot n (I * u) ^ 2 = 1 := by
    have a1 : n.re ^ 2 + n.im ^ 2 = 1 := by
      have := dot_self n; rw [hn] at this; unfold dot at this; linarith
    have a2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := dot_self u; rw [hun] at this; unfold dot at this; linarith
    simp only [dot, mul_re, mul_im, I_re, I_im]
    linear_combination (u.re ^ 2 + u.im ^ 2) * a1 + a2
  have hk := kappa_bounds
  have hs := sigma_pos
  have hs2 := sigma_quadratic
  set c := dot n u
  set d := dot n (I * u)
  have hc : c = -1 := by
    by_contra hne
    have hc1 : -1 < c := lt_of_le_of_ne (by nlinarith [sq_nonneg d]) (Ne.symm hne)
    have hd : sigma ^ 2 * d ^ 2 ≤ kappa ^ 2 * (1 + c) ^ 2 := by
      rw [← mul_pow, ← mul_pow]
      exact sq_le_sq' (by linarith) (by linarith)
    have hd2 : d ^ 2 = (1 + c) * (1 - c) := by linear_combination hsq
    rw [hd2] at hd
    have h5 : sigma ^ 2 * (1 - c) ≤ kappa ^ 2 * (1 + c) := by
      have h0 : 0 < 1 + c := by linarith
      have : (1 + c) * (sigma ^ 2 * (1 - c)) ≤ (1 + c) * (kappa ^ 2 * (1 + c)) := by linarith
      exact le_of_mul_le_mul_left this h0
    nlinarith
  have hd0 : d = 0 := by
    have : d ^ 2 = 0 := by rw [hc] at hsq; linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hnu : n = -u := by
    -- `n = c u + d (I u)`
    have a2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := dot_self u; rw [hun] at this; unfold dot at this; linarith
    have hc' : n.re * u.re + n.im * u.im = -1 := hc
    have hd' : n.re * (-u.im) + n.im * u.re = 0 := by
      have : d = n.re * (-u.im) + n.im * u.re := by simp [d, dot]
      rw [← this, hd0]
    apply Complex.ext
    · rw [neg_re]; linear_combination u.re * hc' - u.im * hd' - n.re * a2
    · rw [neg_im]; linear_combination u.im * hc' + u.re * hd' - n.im * a2
  refine ⟨j, hnu, ?_, ?_⟩
  · have := P.vert_mem (j + 3)
    rw [v3] at this; rw [hnu]; convert this using 1; ring
  · have := P.vert_mem (j + 2)
    rw [v2] at this; rw [hnu]; convert this using 1; ring

/-! ### Slider contact -/

/-- Lemma 4.8. If `Q` is locked to `P` and the centres have distance at most `1.72`, then `P` also
has an edge on the separating line. -/
lemma LockedBy.face_le {n : ℂ} {P Q : Placed} (h : LockedBy n P Q)
    (hd : dot (Q.center - P.center) (Q.center - P.center) ≤ 1.72 ^ 2) :
    (∀ i, dot n (P.vert i) ≤ dot n P.center + kappa) ∧
      dot n (Q.center - P.center) = 2 * kappa := by
  obtain ⟨⟨hn, hs⟩, hQ, hm⟩ := h
  have hk := kappa_bounds
  have hnn : dot n n = 1 := by rw [dot_self, hn]; norm_num
  set m := Q.center - (kappa : ℂ) * n with hmdef
  have hmn : dot n m = dot n Q.center - kappa := by rw [hmdef, dot_sub, dot_smul, hnn, mul_one]
  obtain ⟨j, hj⟩ := Q.exists_vert_le hn
  -- `m` is a point of `P` which is closest to the line.
  have hmax (i) : dot n (P.vert i) ≤ dot n m := by rw [hmn]; exact (hs i j).trans hj
  obtain ⟨i₀, hi₀⟩ := P.exists_vert_ge hn
  obtain ⟨i₁, -, hi₁⟩ := Finset.univ.exists_max_image (fun i ↦ dot n (P.vert i))
    Finset.univ_nonempty
  replace hi₁ := fun i ↦ hi₁ i (Finset.mem_univ i)
  have hmi : dot n m = dot n (P.vert i₁) := le_antisymm (Placed.dot_le hi₁ hm) (hmax i₁)
  have key : dot n (P.vert i₁) ≤ dot n P.center + kappa := by
    by_contra! hlt
    -- The vertex `i₁` is the only closest vertex, so `m` is this vertex.
    have huniq (i) (hi : i ≠ i₁) : dot n (P.vert i) < dot n (P.vert i₁) := by
      refine (hi₁ i).lt_of_ne fun he ↦ ?_
      have h1 := dot_le_norm n (P.rot * (stdVertex i + stdVertex i₁))
      rw [hn, norm_mul, Circle.norm_coe] at h1
      have h2 : dot n (P.rot * (stdVertex i + stdVertex i₁)) =
          dot n (P.vert i) + dot n (P.vert i₁) - 2 * dot n P.center := by
        simp only [Placed.vert, mul_add, dot_add]; ring
      rw [h2, he] at h1
      linarith [norm_add_stdVertex_le hi]
    have hside (τ : ℂ) : dot τ m ≤ dot τ (P.vert i₁) := by
      have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
          dot (n + t * τ) (P.vert i) ≤ dot (n + t * τ) (P.vert i₁) := by
        refine eventually_all.2 fun i ↦ ?_
        by_cases hi : i = i₁
        · subst hi; exact Eventually.of_forall fun t ↦ le_rfl
        · have := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
            dot (n + t * τ) (P.vert i₁) - dot (n + t * τ) (P.vert i)) (by fun_prop)
            (by simpa using huniq i hi)
          exact this.mono fun t ht ↦ by linarith
      obtain ⟨t, ht, ht0⟩ := (ev.and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht0
      have h1 := Placed.dot_le ht hm
      have e (z : ℂ) : dot (n + t * τ) z = dot n z + t * dot τ z := by simp [dot]; ring
      rw [e, e, hmi] at h1
      exact le_of_mul_le_mul_left (by linarith) ht0
    have hm1 : m = P.vert i₁ := by
      have a1 := hside (m - P.vert i₁)
      have a2 : dot (m - P.vert i₁) (m - P.vert i₁) ≤ 0 := by rw [dot_sub]; linarith
      rw [dot_self] at a2
      have : ‖m - P.vert i₁‖ = 0 := by nlinarith [norm_nonneg (m - P.vert i₁)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have hnorm : dot (m - P.center) (m - P.center) = 1 := by
      rw [hm1, Placed.vert, add_sub_cancel_left, dot_self, norm_mul, Circle.norm_coe,
        norm_stdVertex]; norm_num
    have e : dot (Q.center - P.center) (Q.center - P.center) = dot (m - P.center) (m - P.center) +
        2 * kappa * (dot n m - dot n P.center) + kappa ^ 2 * dot n n := by
      rw [hmdef]; simp [dot]; ring
    rw [e, hnorm, hnn, hmi] at hd
    nlinarith
  refine ⟨fun i ↦ (hi₁ i).trans key, ?_⟩
  rw [dot_sub]
  linarith [hi₁ i₀]

/-! ### Triangles with short edges -/

/-- Three pentagons which do not overlap, whose centres have distances at most `1.72`. -/
structure Short (s : ℝ) (A B C : Placed) : Prop where
  sign : s = 1 ∨ s = -1
  nAB : NonOverlap A B
  nBC : NonOverlap B C
  nAC : NonOverlap A C
  pos : 0 < s * cross A.center C.center B.center
  leAB : dot (B.center - A.center) (B.center - A.center) ≤ 1.72 ^ 2
  leBC : dot (B.center - C.center) (B.center - C.center) ≤ 1.72 ^ 2
  leAC : dot (C.center - A.center) (C.center - A.center) ≤ 1.72 ^ 2

namespace Short

variable {s : ℝ} {A B C : Placed}

lemma apex (h : Short s A B C) : Apex s A B C := by
  have a1 := h.nAB.le_dot
  have a2 := h.nBC.symm.le_dot
  have a3 := h.nAC.le_dot
  have b1 := h.leAB
  have b2 := h.leBC
  have b3 := h.leAC
  have hk := four_kappa_sq_gt
  refine ⟨h.sign, h.nAB, h.nBC, h.nAC, h.pos, ?_, ?_, ?_⟩ <;>
  · simp only [dot, sub_re, sub_im] at a1 a2 a3 b1 b2 b3 ⊢; linarith

lemma swap (h : Short s A B C) : Short (-s) A C B :=
  ⟨h.apex.swap.sign, h.nAC, h.nBC.symm, h.nAB, h.apex.swap.pos, h.leAC,
    by rw [dot_sub_comm]; exact h.leBC, h.leAB⟩

lemma symm (h : Short s A B C) : Short (-s) C B A :=
  ⟨h.apex.symm.sign, h.nBC.symm, h.nAB.symm, h.nAC.symm, h.apex.symm.pos, h.leBC, h.leAB,
    by rw [dot_sub_comm]; exact h.leAC⟩

/-- A small translation of `B`. -/
lemma exists_shift (h : Short s A B C) {v : ℂ}
    (h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap A (B.shift ((t : ℂ) * v)))
    (h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap (B.shift ((t : ℂ) * v)) C)
    (hv : s * det (C.center - A.center) v < 0) (hA : dot v (B.center - A.center) < 0)
    (hC : dot v (B.center - C.center) < 0) :
    ∃ B', Short s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have e (t : ℝ) : s * cross A.center C.center (B.center + t * v) =
      s * cross A.center C.center B.center + t * (s * det (C.center - A.center) v) := by
    simp [cross, det]; ring
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s * cross A.center C.center (B.center + t * v) :=
    Outer.eventually_lt_of_continuous (by simp only [e]; fun_prop) (by simpa using h.pos)
  have e5 (t : ℝ) (z : ℂ) : dot (B.center + t * v - z) (B.center + t * v - z) =
      dot (B.center - z) (B.center - z) + 2 * t * dot v (B.center - z) + t ^ 2 * dot v v := by
    simp [dot]; ring
  obtain ⟨t, a1, a2, a3, a5, a6, a7⟩ := (h1.and (h2.and (h3.and
    ((Outer.eventually_quad_le (q := dot v v) h.leAB (.inl hA)).and
      ((Outer.eventually_quad_le (q := dot v v) h.leBC (.inl hC)).and
        self_mem_nhdsWithin))))).exists
  refine ⟨B.shift (t * v), ⟨h.sign, a1, a2, h.nAC, a3, ?_, ?_, h.leAC⟩, ?_⟩
  · rw [Placed.shift_center, e5]; exact a5
  · rw [Placed.shift_center, e5]; exact a6
  · rw [Placed.shift_center, e]
    have : 0 < t := a7
    nlinarith [mul_neg_of_pos_of_neg this hv]

/-- If `B` does not touch `C` and is not locked to `A`, then the area can be decreased. -/
lemma improve_of_not_locked (h : Short s A B C) (h1 : ∀ n, ¬ LockedBy n A B)
    (h2 : ¬ Touch B C) :
    ∃ B', Short s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  have hpos := h.pos
  obtain ⟨ε, -, hε⟩ := exists_rotation_of_not_locked h.nAB h1
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch C (B.turn (ε * t)) := by
    refine nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ C.center)
      (r := fun _ ↦ C.rot) (c' := fun _ ↦ B.center) (r' := fun t ↦ Circle.exp (ε * t) * B.rot)
      (x := 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
    simpa using fun h ↦ h2 h.symm
  obtain ⟨t, a1, a2⟩ := (hε.and h3).exists
  have h' : Short s A (B.turn (ε * t)) C := ⟨h.sign, nonOverlap_of_not_touch a1,
    (nonOverlap_of_not_touch a2).symm, h.nAC, h.pos, h.leAB, h.leBC, h.leAC⟩
  have hL := h.nAC.le_dot
  have hk := four_kappa_sq_gt
  have ec : (B.turn (ε * t)).center = B.center := rfl
  refine h'.exists_shift (v := (-s : ℝ) * (I * (C.center - A.center)))
    ((Outer.eventually_shift_not_touch a1 _).mono fun t ht ↦ nonOverlap_of_not_touch ht)
    ((Outer.eventually_shift_not_touch a2 _).mono fun t ht ↦
      (nonOverlap_of_not_touch ht).symm) ?_ ?_ ?_
  · have : s * det (C.center - A.center) ((-s : ℝ) * (I * (C.center - A.center))) =
        -(s * s) * dot (C.center - A.center) (C.center - A.center) := by simp [det, dot]; ring
    rw [this, hs]; linarith
  · have : dot ((-s : ℝ) * (I * (C.center - A.center))) (B.center - A.center) =
        -(s * cross A.center C.center B.center) := by simp [cross, dot]; ring
    rw [ec, this]; linarith
  · have : dot ((-s : ℝ) * (I * (C.center - A.center))) (B.center - C.center) =
        -(s * cross A.center C.center B.center) := by simp [cross, dot]; ring
    rw [ec, this]; linarith

/-! The sliding motion. The pentagon `B` shares a part of the edge of `A` with normal `n`, at
offset `x` from the midpoint. The normal of the edge which `A` shares with `C` is obtained from
`n` by a rotation by `2π/5` in the direction given by `r = ±1`, and `y` is the offset of `C`. -/

/-- The centre of `C - A` in the frame `n`, `r I n`. -/
noncomputable def slideC (n : ℂ) (r y : ℝ) : ℂ :=
  (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa) : ℝ) * n +
    (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2) : ℝ) * (r * (I * n))

/-- The centre of `B - A` in the frame `n`, `r I n`. -/
noncomputable def slideB (n : ℂ) (r x : ℝ) : ℂ := (2 * kappa : ℝ) * n + (x : ℝ) * (r * (I * n))

lemma dot_frame {n : ℂ} (hn : ‖n‖ = 1) {r : ℝ} (hr : r = 1 ∨ r = -1) (a b c d : ℝ) :
    dot ((a : ℂ) * n + b * (r * (I * n))) ((c : ℂ) * n + d * (r * (I * n))) = a * c + b * d := by
  have hnn : n.re * n.re + n.im * n.im = 1 := by
    have := dot_self n; rw [hn] at this; unfold dot at this; linarith
  have e : dot ((a : ℂ) * n + b * (r * (I * n))) ((c : ℂ) * n + d * (r * (I * n))) =
      (a * c + r * r * (b * d)) * (n.re * n.re + n.im * n.im) := by simp [dot]; ring
  rw [e, hnn]; rcases hr with rfl | rfl <;> ring

lemma det_frame {n : ℂ} (hn : ‖n‖ = 1) (r a b c d : ℝ) :
    det ((a : ℂ) * n + b * (r * (I * n))) ((c : ℂ) * n + d * (r * (I * n))) =
      r * (a * d - b * c) := by
  have hnn : n.re * n.re + n.im * n.im = 1 := by
    have := dot_self n; rw [hn] at this; unfold dot at this; linarith
  have e : det ((a : ℂ) * n + b * (r * (I * n))) ((c : ℂ) * n + d * (r * (I * n))) =
      r * (a * d - b * c) * (n.re * n.re + n.im * n.im) := by simp [det]; ring
  rw [e, hnn, mul_one]

lemma sigma_kappa_bounds : 0.95 < 2 * sigma * kappa ∧ 2 * sigma * kappa < 0.952 ∧
    0.5877 < sigma ∧ sigma < 0.5879 := by
  have hk := kappa_bounds
  have hs0 := sigma_pos
  have hs2 := sigma_quadratic
  have h1 : 0.5877 < sigma := by nlinarith
  have h2 : sigma < 0.5879 := by nlinarith
  exact ⟨by nlinarith, by nlinarith, h1, h2⟩

lemma sq_add_sq_zeta : (kappa - 1 / 2) ^ 2 + (2 * sigma * kappa) ^ 2 = 1 := by
  linear_combination (1 / 4 + sigma ^ 2 : ℝ) * kappa_quadratic +
    ((2 * kappa + 1) / 4) * sigma_quadratic - kappa_quadratic / 4

/-- If the triangle has short edges and `B` is not between the midpoint and `C`, then `C` is on
the far side as well. -/
lemma offset_bounds {x y : ℝ} (hx : x < 0) (l1 : 4 * kappa ^ 2 + x ^ 2 ≤ 1.72 ^ 2)
    (l2 : 4 * kappa ^ 2 + y ^ 2 ≤ 1.72 ^ 2)
    (l3 : 4 * kappa ^ 2 + x ^ 2 + (4 * kappa ^ 2 + y ^ 2) -
      2 * (2 * kappa * (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa)) +
        x * (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2))) ≤ 1.72 ^ 2) :
    -0.584 < x ∧ -0.584 < y ∧ y < 0 := by
  have hk := kappa_bounds
  obtain ⟨hS1, hS2, -, -⟩ := sigma_kappa_bounds
  have hk4 := four_kappa_sq_gt
  set S := 2 * sigma * kappa
  have hx1 : -0.584 < x := by nlinarith
  have hy1 : -0.584 < y := by nlinarith
  have hy2 : y < 0.584 := by nlinarith
  refine ⟨hx1, hy1, ?_⟩
  by_contra! hy0
  have p1 : x * (2 * kappa * S) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx.le (by nlinarith)
  have p2 : x * (y * (kappa - 1 / 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx.le (mul_nonneg hy0 (by linarith))
  have p3 : 0 ≤ 2 * kappa * (y * S) := mul_nonneg (by linarith) (mul_nonneg hy0 (by linarith))
  have p4 : 2 * kappa * (2 * kappa * (kappa - 1 / 2)) < 0.81 := by nlinarith
  nlinarith [sq_nonneg x, sq_nonneg y]

lemma improve_of_offset (h : Short s A B C) {n : ℂ} (hn : Sep n A B) (h2 : ¬ Touch B C)
    {r x y : ℝ} (hr : r = 1 ∨ r = -1) (hb : B.center - A.center = slideB n r x)
    (hc : C.center - A.center = slideC n r y) (hx : x < 0) :
    ∃ B', Short s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hk := kappa_bounds
  obtain ⟨hS1, hS2, -, -⟩ := sigma_kappa_bounds
  have hSk := sq_add_sq_zeta
  have d1 : dot (B.center - A.center) (B.center - A.center) = 4 * kappa ^ 2 + x ^ 2 := by
    rw [hb, slideB, dot_frame hn.1 hr]; ring
  have d2 : dot (C.center - A.center) (C.center - A.center) = 4 * kappa ^ 2 + y ^ 2 := by
    rw [hc, slideC, dot_frame hn.1 hr]
    linear_combination (4 * kappa ^ 2 + y ^ 2) * hSk
  have d3 := dot_frame hn.1 hr (2 * kappa) x (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa))
    (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2))
  change dot (slideB n r x) (slideC n r y) = _ at d3
  rw [← hb, ← hc] at d3
  have d4 : dot (B.center - C.center) (B.center - C.center) =
      dot (B.center - A.center) (B.center - A.center) +
        dot (C.center - A.center) (C.center - A.center) -
        2 * dot (B.center - A.center) (C.center - A.center) := by simp [dot]; ring
  have l1 := h.leAB
  have l2 := h.leAC
  have l3 := h.leBC
  rw [d1] at l1
  rw [d2] at l2
  rw [d4, d1, d2, d3] at l3
  obtain ⟨hx1, hy1, hy⟩ := offset_bounds hx l1 l2 l3
  have ev : (r : ℂ) * (I * n) = ((0 : ℝ) : ℂ) * n + ((1 : ℝ) : ℂ) * (r * (I * n)) := by simp
  have hv0 : dot n (r * (I * n)) = 0 := by simp [dot]; ring
  have p1 : 0 < 2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa) := by
    have := mul_pos (neg_pos.2 hy) (by linarith : 0 < 2 * sigma * kappa)
    nlinarith
  have p2 : 0 < 2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2) := by nlinarith
  have hvb : dot (r * (I * n)) (B.center - A.center) = x := by
    have := dot_frame hn.1 hr 0 1 (2 * kappa) x
    rw [← ev] at this
    rw [hb, slideB, this]; ring
  have hvc : dot (r * (I * n)) (C.center - A.center) =
      2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2) := by
    have := dot_frame hn.1 hr 0 1 (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa))
      (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2))
    rw [← ev] at this
    rw [hc, slideC, this]; ring
  refine h.exists_shift (v := r * (I * n)) (Eventually.of_forall fun t ↦ ?_)
    ((Outer.eventually_shift_not_touch (fun h ↦ h2 h.symm) _).mono fun t ht ↦
      (nonOverlap_of_not_touch ht).symm) ?_ (hvb ▸ hx) ?_
  · have := hn.shift (v := 0) (w := (t : ℂ) * (r * (I * n)))
      (by rw [sub_zero, dot_smul, hv0, mul_zero])
    rw [Placed.shift_zero] at this; exact this.nonOverlap
  · -- The sign of the area is `-r`.
    have e1 : det (C.center - A.center) (r * (I * n)) =
        r * (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa)) := by
      have := det_frame hn.1 r (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa))
        (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2)) 0 1
      rw [← ev] at this
      rw [hc, slideC, this]; ring
    have p3 := h.pos
    rw [cross_eq_det, hb, hc, slideB, slideC, det_frame hn.1] at p3
    rw [e1]
    have p4 := mul_neg_of_neg_of_pos hx p1
    have p5 := mul_pos (by linarith : (0 : ℝ) < 2 * kappa) p2
    have p6 : s * r < 0 := by
      by_contra! h0
      nlinarith [mul_nonneg h0 (by linarith : 0 ≤
        2 * kappa * (2 * kappa * (2 * sigma * kappa) + y * (kappa - 1 / 2)) -
          x * (2 * kappa * (kappa - 1 / 2) - y * (2 * sigma * kappa)))]
    nlinarith [mul_neg_of_neg_of_pos p6 p1]
  · have e1 : B.center - C.center = (B.center - A.center) - (C.center - A.center) := by ring
    rw [e1, dot_sub, hvb, hvc]; linarith

/-- The points of an edge. -/
lemma mem_edge {Q : Placed} {n : ℂ} (hn : ‖n‖ = 1)
    (hQ : ∀ j, dot n Q.center - kappa ≤ dot n (Q.vert j)) {t : ℝ} (h1 : -sigma ≤ t)
    (h2 : t ≤ sigma) : Q.center - kappa * n + t * (I * n) ∈ Q.toSet := by
  have hs := sigma_pos
  have eneg (z : ℂ) : dot (-n) z = -dot n z := by simp [dot]; ring
  obtain ⟨-, -, a1, a2⟩ := exists_edge (P := Q) (n := -n) (by rwa [norm_neg]) fun i ↦ by
    rw [eneg, eneg]; linarith [hQ i]
  have := Q.convex_toSet a1 a2 (a := (sigma - t) / (2 * sigma)) (b := (sigma + t) / (2 * sigma))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    (by field_simp; ring)
  convert this using 1
  have hs' : (sigma : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [real_smul]; push_cast; field_simp; ring

/-- If the centres are close, then `B` and `C` share parts of edges with `A` which are at most
`0.584` away from the midpoints. -/
lemma offset_of_locked {n : ℂ} {P Q : Placed} (h : LockedBy n P Q)
    (hd : dot (Q.center - P.center) (Q.center - P.center) ≤ 1.72 ^ 2) :
    ∃ x : ℝ, Q.center - P.center = 2 * kappa * n + x * (I * n) ∧ -0.584 < x ∧ x < 0.584 := by
  have h1 := (h.face_le hd).2
  have hnn : n.re * n.re + n.im * n.im = 1 := by
    have := dot_self n; rw [h.1.1] at this; unfold dot at this; linarith
  set q := Q.center - P.center
  have e : q = 2 * kappa * n + (dot (I * n) q : ℝ) * (I * n) := by
    have h1' : n.re * q.re + n.im * q.im = 2 * kappa := h1
    apply Complex.ext
    · simp only [dot, add_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      linear_combination n.re * h1' - q.re * hnn
    · simp only [dot, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      linear_combination n.im * h1' - q.im * hnn
  have e2 : dot q q = 4 * kappa ^ 2 + dot (I * n) q ^ 2 := by
    have := dot_self_mul_dot n q q
    have hnn' : dot n n = 1 := hnn
    have h3 : det n q = dot (I * n) q := by simp [det, dot]; ring
    rw [hnn', h1, h3] at this; linarith
  rw [e2] at hd
  have hk : 2.618 < 4 * kappa ^ 2 := by linarith [kappa_quadratic, kappa_bounds.1]
  exact ⟨_, e, by nlinarith, by nlinarith⟩

/-- The normals of adjacent edges, and the common vertex. -/
lemma adjacent {n m : ℂ} {r : ℝ} (hr : r = 1 ∨ r = -1)
    (hm : m = ((kappa - 1 / 2 : ℝ) + (2 * sigma * kappa * r : ℝ) * I) * n) :
    n = ((kappa - 1 / 2 : ℝ) + (2 * sigma * kappa * -r : ℝ) * I) * m ∧
      (kappa : ℂ) * n + sigma * (r * (I * n)) = kappa * m - sigma * (r * (I * m)) := by
  have hr2 : ((r : ℂ)) * r = 1 := by rcases hr with rfl | rfl <;> simp
  have a1 : (((kappa - 1 / 2) ^ 2 + (2 * sigma * kappa) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [sq_add_sq_zeta]; simp
  have a2 : ((4 * kappa ^ 2 : ℝ) : ℂ) = ((2 * kappa + 1 : ℝ) : ℂ) := by rw [kappa_quadratic]
  have a3 : ((4 * sigma ^ 2 : ℝ) : ℂ) = ((3 - 2 * kappa : ℝ) : ℂ) := by rw [sigma_quadratic]
  push_cast at a1 a2 a3
  constructor
  · rw [hm]; push_cast
    linear_combination (-n) * a1 + (4 * sigma ^ 2 * kappa ^ 2 * r * r * n : ℂ) * I_sq -
      (4 * sigma ^ 2 * kappa ^ 2 * n : ℂ) * hr2
  · rw [hm]; push_cast
    linear_combination (2 * sigma ^ 2 * kappa * r * r * n : ℂ) * I_sq -
      (2 * sigma ^ 2 * kappa * n : ℂ) * hr2 - (kappa * n / 2 : ℂ) * a3 -
      (sigma * r * I * n / 2 : ℂ) * a2

/-- If `B` and `C` do not touch and are both locked to `A`, then one of them can slide towards
the other one. -/
lemma improve_of_locked (h : Short s A B C) {n m : ℂ} (hn : LockedBy n A B)
    (hm : LockedBy m A C) (h2 : ¬ Touch B C) :
    (∃ B', Short s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center) ∨
    ∃ C', Short s A B C' ∧
      s * cross A.center C'.center B.center < s * cross A.center C.center B.center := by
  have hk := kappa_bounds
  have hk4 := four_kappa_sq_gt
  obtain ⟨hS1, hS2, hσ1, hσ2⟩ := sigma_kappa_bounds
  obtain ⟨j, hj, -, -⟩ := exists_edge hn.1.1 (hn.face_le h.leAB).1
  obtain ⟨k, hk', -, -⟩ := exists_edge hm.1.1 (hm.face_le h.leAC).1
  obtain ⟨x, hb, hx1, hx2⟩ := offset_of_locked hn h.leAB
  obtain ⟨y, hc, hy1, hy2⟩ := offset_of_locked hm h.leAC
  have hBC := h.nBC.symm.le_dot
  have lBC := h.leBC
  have e1 : B.center - C.center = (B.center - A.center) - (C.center - A.center) := by ring
  -- The normals differ by a power of the rotation `ζ`.
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, (add_sub_cancel j k).symm⟩
  have hmn : m = zeta ^ (d : ℕ) * n := by rw [hj, hk', stdVertex_add]; ring
  -- Nonadjacent edges.
  have far {r : ℝ} (hr : r = 1 ∨ r = -1) (hm' : m = (-(kappa : ℂ) + (sigma * r : ℝ) * I) * n) :
      False := by
    have hr2 : (r : ℂ) * r = 1 := by rcases hr with rfl | rfl <;> simp
    have hxr : -0.584 < x * r ∧ x * r < 0.584 := by
      rcases hr with rfl | rfl <;> constructor <;> linarith
    have hyr : -0.584 < y * r ∧ y * r < 0.584 := by
      rcases hr with rfl | rfl <;> constructor <;> linarith
    have b1 : B.center - A.center = (2 * kappa : ℝ) * n + (x * r : ℝ) * (r * (I * n)) := by
      rw [hb]; push_cast; linear_combination (-(x * (I * n)) : ℂ) * hr2
    have c1 : C.center - A.center = (-(2 * kappa ^ 2) - y * r * sigma : ℝ) * n +
        (2 * kappa * sigma - y * r * kappa : ℝ) * (r * (I * n)) := by
      rw [hc, hm']; push_cast
      linear_combination (y * sigma * r * n : ℂ) * I_sq + (y * kappa * I * n : ℂ) * hr2
    have f1 := dot_frame hn.1.1 hr (2 * kappa) (x * r) (-(2 * kappa ^ 2) - y * r * sigma)
      (2 * kappa * sigma - y * r * kappa)
    rw [← b1, ← c1] at f1
    have f2 : dot (B.center - C.center) (B.center - C.center) =
        dot (B.center - A.center) (B.center - A.center) +
          dot (C.center - A.center) (C.center - A.center) -
          2 * dot (B.center - A.center) (C.center - A.center) := by simp [dot]; ring
    have g1 := h.nAB.le_dot
    have g2 := h.nAC.le_dot
    rw [f2, f1] at lBC
    set p := x * r
    set q := y * r
    have t1 : -(q * sigma) ≤ 0.35 := by nlinarith
    have t2 : p * (2 * kappa * sigma) ≤ 0.56 := by nlinarith
    have t3 : -(p * q) ≤ 0.342 := by nlinarith
    have t4 : -(p * q) * kappa ≤ 0.342 * 0.81 := by nlinarith
    have t5 : 2 * kappa * (-(q * sigma)) ≤ 1.62 * 0.35 := by nlinarith
    have t6 : 2 * kappa * (2 * kappa ^ 2) > 2.1 := by nlinarith
    nlinarith
  -- Adjacent edges.
  have near {r : ℝ} (hr : r = 1 ∨ r = -1)
      (hm' : m = ((kappa - 1 / 2 : ℝ) + (2 * sigma * kappa * r : ℝ) * I) * n) :
      (∃ B', Short s A B' C ∧
        s * cross A.center C.center B'.center < s * cross A.center C.center B.center) ∨
      ∃ C', Short s A B C' ∧
        s * cross A.center C'.center B.center < s * cross A.center C.center B.center := by
    have hr2 : (r : ℂ) * r = 1 := by rcases hr with rfl | rfl <;> simp
    obtain ⟨hn', hV⟩ := adjacent hr hm'
    have gen {n m w z : ℂ} {r x y : ℝ} (hr2 : (r : ℂ) * r = 1)
        (hm' : m = ((kappa - 1 / 2 : ℝ) + (2 * sigma * kappa * r : ℝ) * I) * n)
        (hb : w = 2 * kappa * n + x * (I * n)) (hc : z = 2 * kappa * m + y * (I * m)) :
        w = slideB n r (x * r) ∧ z = slideC n r (y * r) := by
      constructor
      · rw [hb, slideB]; push_cast; linear_combination (-(x * (I * n)) : ℂ) * hr2
      · rw [hc, hm', slideC]; push_cast
        linear_combination (2 * y * sigma * kappa * r * n : ℂ) * I_sq -
          (y * (kappa - 1 / 2) * I * n : ℂ) * hr2
    rcases lt_or_ge (x * r) 0 with hx | hx
    · obtain ⟨b1, c1⟩ := gen hr2 hm' hb hc
      exact .inl (h.improve_of_offset hn.1 h2 hr b1 c1 hx)
    rcases lt_or_ge (y * -r) 0 with hy | hy
    · obtain ⟨c1, b1⟩ := gen (r := -r) (by push_cast; linear_combination hr2) hn' hc hb
      obtain ⟨C', a, b⟩ := h.swap.improve_of_offset hm.1 (fun h ↦ h2 h.symm)
        (by rcases hr with rfl | rfl <;> simp) c1 b1 hy
      have e (y z : ℂ) : -s * cross A.center y z = s * cross A.center z y := by unfold cross; ring
      rw [e, e] at b
      exact .inr ⟨C', by simpa using a.swap, b⟩
    -- Both pentagons contain the common vertex of the two edges of `A`.
    refine absurd ⟨A.center + (kappa * n + sigma * (r * (I * n))), ?_, ?_⟩ h2
    · have hxr : x * r < 0.584 := by rcases hr with rfl | rfl <;> linarith
      have := mem_edge hn.1.1 hn.2.1 (t := (sigma - x * r) * r)
        (by rcases hr with rfl | rfl <;> linarith) (by rcases hr with rfl | rfl <;> linarith)
      convert this using 1
      have : A.center = B.center - (2 * kappa * n + x * (I * n)) := by rw [← hb]; ring
      rw [this]; push_cast; linear_combination (x * (I * n) : ℂ) * hr2
    · have hyr : -0.584 < y * r := by rcases hr with rfl | rfl <;> linarith
      have hyr' : y * r ≤ 0 := by linarith
      have := mem_edge hm.1.1 hm.2.1 (t := -(sigma + y * r) * r)
        (by rcases hr with rfl | rfl <;> linarith) (by rcases hr with rfl | rfl <;> linarith)
      convert this using 1
      have : A.center = C.center - (2 * kappa * m + y * (I * m)) := by rw [← hc]; ring
      rw [hV, this]; push_cast; linear_combination (y * (I * m) : ℂ) * hr2
  fin_cases d
  · -- The same edge.
    exfalso
    have hm0 : m = n := by rw [hmn]; simp
    rw [e1, hb, hc, hm0] at hBC
    have : dot (2 * kappa * n + x * (I * n) - (2 * kappa * n + y * (I * n)))
        (2 * kappa * n + x * (I * n) - (2 * kappa * n + y * (I * n))) =
        (x - y) ^ 2 * dot n n := by simp [dot]; ring
    rw [this, dot_self, hn.1.1] at hBC
    nlinarith
  · refine near (.inl rfl) ?_
    rw [hmn]; change zeta ^ 1 * n = _; rw [pow_one, zeta, mul_one]
  · refine (far (.inl rfl) ?_).elim
    rw [hmn]; change zeta ^ 2 * n = _; rw [zeta_sq, mul_one]
  · refine (far (.inr rfl) ?_).elim
    rw [hmn]; change zeta ^ 3 * n = _; rw [zeta_cube]; push_cast; ring
  · refine near (.inr rfl) ?_
    rw [hmn]; change zeta ^ 4 * n = _; rw [zeta_four]; push_cast; ring

/-! ### The minimum -/

lemma touch_of_min {M : ℝ} (hmin : ∀ s A B C, Short s A B C →
    M ≤ s * cross A.center C.center B.center) (h : Short s A B C)
    (hM : s * cross A.center C.center B.center = M) : Touch B C := by
  by_contra hT
  have k1 (B' : Placed) (h' : Short s A B' C)
      (hl : s * cross A.center C.center B'.center < s * cross A.center C.center B.center) :
      False := by linarith [hmin _ _ _ _ h']
  have e (y z : ℂ) : -s * cross A.center y z = s * cross A.center z y := by unfold cross; ring
  have l1 : ∃ n, LockedBy n A B := by
    by_contra! hl
    obtain ⟨B', a, b⟩ := h.improve_of_not_locked hl hT
    exact k1 B' a b
  have l2 : ∃ n, LockedBy n A C := by
    by_contra! hl
    obtain ⟨C', a, b⟩ := h.swap.improve_of_not_locked hl fun h ↦ hT h.symm
    rw [e, e] at b
    have := hmin _ _ _ _ a
    rw [e] at this; linarith
  obtain ⟨n, hn⟩ := l1
  obtain ⟨m, hm⟩ := l2
  rcases h.improve_of_locked hn hm hT with ⟨B', a, b⟩ | ⟨C', a, b⟩
  · exact k1 B' a b
  · linarith [hmin _ _ _ _ a]

lemma nonOverlap_shift {P Q : Placed} (h : NonOverlap P Q) (v : ℂ) :
    NonOverlap (P.shift v) (Q.shift v) := by
  obtain ⟨n, hn⟩ := nonOverlap_iff.1 h
  exact (hn.shift (v := v) (w := v) (by simp [dot])).nonOverlap

lemma shift (h : Short s A B C) (v : ℂ) : Short s (A.shift v) (B.shift v) (C.shift v) := by
  have e (z w : ℂ) : z + v - (w + v) = z - w := by ring
  refine ⟨h.sign, nonOverlap_shift h.nAB v, nonOverlap_shift h.nBC v, nonOverlap_shift h.nAC v,
    ?_, ?_, ?_, ?_⟩ <;> simp only [Placed.shift_center, cross_eq_det, e]
  · rw [← cross_eq_det]; exact h.pos
  · exact h.leAB
  · exact h.leBC
  · exact h.leAC

/-- A triangle with edges at most `1.72`, of least area among all such triangles. -/
lemma exists_min (h : Short 1 A B C) : ∃ A' B' C', Short 1 A' B' C' ∧
    ∀ s A B C, Short s A B C →
      1 * cross A'.center C'.center B'.center ≤ s * cross A.center C.center B.center := by
  let X := (ℂ × ℂ) × (Circle × Circle × Circle)
  let S : Set X := {x | Short 1 ⟨0, x.2.1⟩ ⟨x.1.1, x.2.2.1⟩ ⟨x.1.2, x.2.2.2⟩}
  have pre (x : X) (hx : x ∈ S) : x.1 ∈ closedBall (0 : ℂ) 1.72 ×ˢ closedBall (0 : ℂ) 1.72 := by
    have hx : Short 1 ⟨0, x.2.1⟩ ⟨x.1.1, x.2.2.1⟩ ⟨x.1.2, x.2.2.2⟩ := hx
    have key {z : ℂ} (hz : dot (z - 0) (z - 0) ≤ 1.72 ^ 2) : z ∈ closedBall (0 : ℂ) 1.72 := by
      rw [← dist_sq_eq_dot] at hz
      exact mem_closedBall.2 ((pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1 hz)
    exact ⟨key hx.leAB, key hx.leAC⟩
  have hS : IsClosed S := by
    have e : S = {x : X | NonOverlap ⟨0, x.2.1⟩ ⟨x.1.1, x.2.2.1⟩} ∩
        ({x | NonOverlap ⟨x.1.1, x.2.2.1⟩ ⟨x.1.2, x.2.2.2⟩} ∩
        ({x | NonOverlap ⟨0, x.2.1⟩ ⟨x.1.2, x.2.2.2⟩} ∩ ({x | 0 ≤ cross 0 x.1.2 x.1.1} ∩
        ({x | dot (x.1.1 - 0) (x.1.1 - 0) ≤ 1.72 ^ 2} ∩
        ({x | dot (x.1.1 - x.1.2) (x.1.1 - x.1.2) ≤ 1.72 ^ 2} ∩
        {x | dot (x.1.2 - 0) (x.1.2 - 0) ≤ 1.72 ^ 2}))))) := by
      ext x
      constructor
      · rintro ⟨-, h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, h2, h3, by simpa using h4.le, h5, h6, h7⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨.inl rfl, h1, h2, h3, ?_, h5, h6, h7⟩
        rw [one_mul]
        refine h4.lt_of_ne' fun h0 ↦ ?_
        have a1 := h1.le_dot
        have a2 := h2.symm.le_dot
        have a3 := h3.le_dot
        have hk := four_kappa_sq_gt
        have h0' : cross 0 x.1.2 x.1.1 = 0 := h0
        have q := Outer.four_sq (s := 1) (A := ⟨0, x.2.1⟩) (B := ⟨x.1.1, x.2.2.1⟩)
          (C := ⟨x.1.2, x.2.2.2⟩) (.inl rfl)
        have q' := heronSq_mono (x₀ := 2.617) (y₀ := 2.617) (z₀ := 2.617) (hk.le.trans a3)
          (hk.le.trans a1) (hk.le.trans a2)
          (h7.trans (by linarith [hk.le.trans a1, hk.le.trans a2]))
          (h5.trans (by linarith [hk.le.trans a2, hk.le.trans a3]))
          (h6.trans (by linarith [hk.le.trans a1, hk.le.trans a3]))
          (by norm_num) (by norm_num) (by norm_num)
        rw [← q] at q'
        simp only at q'
        rw [h0'] at q'
        unfold heronSq at q'; norm_num at q'
    rw [e]
    refine (isClosed_nonOverlap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).inter
      ((isClosed_nonOverlap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).inter
      ((isClosed_nonOverlap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).inter
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hSc : IsCompact S :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
      isCompact_univ).of_isClosed_subset hS fun x hx ↦ ⟨pre x hx, mem_univ _⟩
  have toS {A B C : Placed} (h : Short 1 A B C) :
      (((B.center - A.center, C.center - A.center), (A.rot, B.rot, C.rot)) : X) ∈ S := by
    have := h.shift (-A.center)
    change Short 1 ⟨0, A.rot⟩ ⟨B.center - A.center, B.rot⟩ ⟨C.center - A.center, C.rot⟩
    simpa [Placed.shift, ← sub_eq_add_neg] using this
  have hf : Continuous fun x : X ↦ cross 0 x.1.2 x.1.1 := by unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn ⟨_, toS h⟩ hf.continuousOn
  have key {A B C : Placed} (h : Short 1 A B C) :
      cross 0 x.1.2 x.1.1 ≤ cross A.center C.center B.center := by
    have := hmin (toS h)
    have e : cross 0 (C.center - A.center) (B.center - A.center) =
        cross A.center C.center B.center := by simp [cross]
    exact this.trans e.le
  refine ⟨_, _, _, hx, fun s A B C h ↦ ?_⟩
  rw [one_mul]
  rcases h.sign with rfl | rfl
  · rw [one_mul]; exact key h
  · have h' : Short 1 C B A := by simpa using h.symm
    rw [← Outer.area_symm, neg_neg, one_mul]; exact key h'

/-- The reduction to triple contact in Lemma 4.9. -/
theorem exists_triple_contact (h : Short 1 A B C) :
    ∃ A' B' C', Short 1 A' B' C' ∧ Touch A' B' ∧ Touch C' B' ∧ Touch A' C' ∧
      cross A'.center C'.center B'.center ≤ cross A.center C.center B.center := by
  obtain ⟨A', B', C', h', hmin⟩ := exists_min h
  have t1 := touch_of_min hmin h' rfl
  have t2 := touch_of_min hmin h'.symm Outer.area_symm
  have t3 := touch_of_min hmin h'.swap.symm (by unfold cross; ring)
  have := hmin _ _ _ _ h
  exact ⟨A', B', C', h', t2.symm, t1.symm, t3.symm, by linarith⟩

end Short

end PentagonPacking
