/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRay
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Orientation

/-!
# Ice-ray dimers fit together only as in the ice-ray

We consider a Delaunay triangulation and a function `q` which gives the orientation of the
pentagon with a given centre. An ice-ray dimer is described by a point `c` and a unit vector `ρ`
(`Realized`). Its shared pentagons `A` and `C` have centres `c` and `c + ρ ℓ`, and its outer
pentagons `B` and `D` have centres `c + ρ β` and `c + ρ β̄`. Here `ℓ = 1 + κ` is `sideC` and `β` is
`sideB`. The orientations of `A` and `C` are `ρ⁵`, and those of `B` and `D` are `-ρ⁵`.

The four outer edges are `B → A`, `C → B`, `D → C` and `A → D`, in counterclockwise order. If `d` is
the vector of an outer edge and `q` is the orientation at its source, then `d⁵ / q` does not depend
on the position of the dimer, and it does not change if the edge is seen from the other side. It
has four different values for the four edges (`edgeInv_injective`). Hence the dimer on the other
side of an outer edge is determined (`Realized.step`), and near a dimer the packing is the
ice-ray (`exists_local_iceRay`).

This replaces the last paragraph of the uniqueness proof in the paper, which says that the ice-ray
dimers tile the torus in only one way.
-/

@[expose] public section

namespace PentagonPacking

open Set Complex Metric

/-! ### The edges of the ice-ray dimer -/

/-- The vector from `A` to `C` in the ice-ray dimer. -/
noncomputable def sideC : ℂ := ⟨1 + kappa, 0⟩

/-- The vector from `A` to `B` in the ice-ray dimer. -/
noncomputable def sideB : ℂ := ⟨2 * kappa ^ 2 - sigma ^ 2, 3 * kappa * sigma⟩

/-- The vector from `A` to `D` in the ice-ray dimer. -/
noncomputable def sideD : ℂ := ⟨2 * kappa ^ 2 - sigma ^ 2, -(3 * kappa * sigma)⟩

/-- The sources of the outer edges. -/
noncomputable def edgeSrc : Fin 4 → ℂ := ![sideB, sideC, sideD, 0]

/-- The targets of the outer edges. -/
noncomputable def edgeTgt : Fin 4 → ℂ := ![0, sideB, sideC, sideD]

/-- The orientation at the source of an outer edge is `edgeSign n * ρ⁵`. -/
def edgeSign : Fin 4 → ℂ := ![-1, 1, -1, 1]

/-- The invariant of an outer edge. -/
noncomputable def edgeInv (n : Fin 4) : ℂ := edgeSign n * (edgeTgt n - edgeSrc n) ^ 5

lemma edgeSign_sq (n : Fin 4) : edgeSign n * edgeSign n = 1 := by
  fin_cases n <;> simp [edgeSign]

lemma side_bounds : 2.03 < (3 * kappa * sigma) ^ 2 ∧ (3 * kappa * sigma) ^ 2 < 2.04 ∧
    2 * kappa ^ 2 - sigma ^ 2 = 3 / 2 * kappa - 1 / 4 := by
  have h1 := kappa_sq'
  have h2 := sigma_sq'
  have hk := kappa_bounds
  have h3 : (3 * kappa * sigma) ^ 2 = 9 * (kappa / 8 + 1 / 8) := by
    rw [← kappa_sq_mul_sigma_sq]; ring
  have h4 : 2 * kappa ^ 2 - sigma ^ 2 = 3 / 2 * kappa - 1 / 4 := by rw [h1, h2]; ring
  exact ⟨by rw [h3]; linarith, by rw [h3]; linarith, h4⟩

/-- The imaginary part of the fifth power, for the vectors which we need. -/
lemma im_pow_five_ne {a h : ℝ} (h0 : h ≠ 0) (ha : 0.7 < a ^ 2) (ha' : a ^ 2 < 0.94)
    (hh : 2.03 < h ^ 2) (hh' : h ^ 2 < 2.04) : ((⟨a, h⟩ : ℂ) ^ 5).im ≠ 0 := by
  have e : ((⟨a, h⟩ : ℂ) ^ 5).im =
      h * (5 * (a ^ 2) ^ 2 - 10 * (a ^ 2) * h ^ 2 + (h ^ 2) ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]; ring
  rw [e]
  generalize a ^ 2 = A at *
  generalize h ^ 2 = H at *
  refine mul_ne_zero h0 (ne_of_lt ?_)
  nlinarith

lemma edgeInv_injective : Function.Injective edgeInv := by
  have hk := kappa_bounds
  obtain ⟨hh, hh', hr⟩ := side_bounds
  have hw := three_kappa_sigma_bounds.1
  have h0 : 3 * kappa * sigma ≠ 0 := by linarith
  set a := 2 * kappa ^ 2 - sigma ^ 2 with ha
  set h := 3 * kappa * sigma with hhdef
  -- The four invariants are `z⁵`, `w⁵`, `w̄⁵` and `z̄⁵`.
  set z : ℂ := ⟨a, h⟩ with hz
  set w : ℂ := ⟨a - (1 + kappa), h⟩ with hw'
  have e0 : edgeInv 0 = z ^ 5 := by
    change -1 * (0 - sideB) ^ 5 = z ^ 5
    change -1 * (0 - z) ^ 5 = z ^ 5; ring
  have e1 : edgeInv 1 = w ^ 5 := by
    change 1 * (sideB - sideC) ^ 5 = w ^ 5
    have : sideB - sideC = w := by apply Complex.ext <;> simp [sideB, sideC, w, a, h]
    rw [this, one_mul]
  have e2 : edgeInv 2 = (starRingEnd ℂ) (w ^ 5) := by
    change -1 * (sideC - sideD) ^ 5 = _
    have : sideC - sideD = -(starRingEnd ℂ) w := by
      apply Complex.ext <;> simp [sideC, sideD, w, a, h]
    rw [this, map_pow]; ring
  have e3 : edgeInv 3 = (starRingEnd ℂ) (z ^ 5) := by
    change 1 * (sideD - 0) ^ 5 = _
    have : sideD = (starRingEnd ℂ) z := by apply Complex.ext <;> simp [sideD, z, a, h]
    rw [this, map_pow, sub_zero, one_mul]
  have hzi : (z ^ 5).im ≠ 0 := by
    refine im_pow_five_ne h0 ?_ ?_ hh hh' <;> rw [hr] <;> nlinarith
  have hwi : (w ^ 5).im ≠ 0 := by
    refine im_pow_five_ne h0 ?_ ?_ hh hh' <;> rw [hr] <;> nlinarith
  have hnorm : ‖z ^ 5‖ ≠ ‖w ^ 5‖ := by
    rw [norm_pow, norm_pow]
    intro he
    have h1 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 he
    have h2 := congrArg (· ^ 2) h1
    simp only [Complex.sq_norm, normSq_apply, hz, hw'] at h2
    rw [hr] at h2
    nlinarith
  have hconj {x : ℂ} (hx : x.im ≠ 0) : x ≠ (starRingEnd ℂ) x := fun he ↦ hx (by
    have := congrArg im he
    rw [conj_im] at this; linarith)
  have n01 : edgeInv 0 ≠ edgeInv 1 := by rw [e0, e1]; exact fun h ↦ hnorm (by rw [h])
  have n02 : edgeInv 0 ≠ edgeInv 2 := by
    rw [e0, e2]; exact fun h ↦ hnorm (by rw [h, norm_conj])
  have n03 : edgeInv 0 ≠ edgeInv 3 := by rw [e0, e3]; exact hconj hzi
  have n12 : edgeInv 1 ≠ edgeInv 2 := by rw [e1, e2]; exact hconj hwi
  have n13 : edgeInv 1 ≠ edgeInv 3 := by
    rw [e1, e3]; exact fun h ↦ hnorm (by rw [h, norm_conj])
  have n23 : edgeInv 2 ≠ edgeInv 3 := by
    rw [e2, e3]; exact fun h ↦ hnorm (by
      have := congrArg norm h; rw [norm_conj, norm_conj] at this; exact this.symm)
  intro m n hmn
  fin_cases m <;> fin_cases n
  all_goals first
    | rfl
    | exact absurd hmn n01
    | exact absurd hmn n02
    | exact absurd hmn n03
    | exact absurd hmn n12
    | exact absurd hmn n13
    | exact absurd hmn n23
    | exact absurd hmn.symm n01
    | exact absurd hmn.symm n02
    | exact absurd hmn.symm n03
    | exact absurd hmn.symm n12
    | exact absurd hmn.symm n13
    | exact absurd hmn.symm n23

/-- If an outer edge of a dimer is also an outer edge of a dimer on the other side, then the
position of the second dimer is determined by that of the first one. -/
lemma edge_match {q : ℂ → ℂ} {c ρ c' ρ' : ℂ} {n n' : Fin 4} (hρ : ρ ≠ 0)
    (h1 : c' + ρ' * edgeSrc n' = c + ρ * edgeTgt n) (h2 : c' + ρ' * edgeTgt n' = c + ρ * edgeSrc n)
    (hq : q (c + ρ * edgeTgt n) = -(edgeSign n * ρ ^ 5))
    (hq' : q (c' + ρ' * edgeSrc n') = edgeSign n' * ρ' ^ 5) :
    c' = c + ρ * (edgeSrc n + edgeTgt n) ∧ ρ' = -ρ := by
  have hsn : edgeSign n ≠ 0 := left_ne_zero_of_mul (by rw [edgeSign_sq]; exact one_ne_zero)
  have h3 : ρ' * (edgeTgt n' - edgeSrc n') = -(ρ * (edgeTgt n - edgeSrc n)) := by
    linear_combination h2 - h1
  have h4 : edgeSign n' * ρ' ^ 5 = -(edgeSign n * ρ ^ 5) := by rw [← hq', h1, hq]
  have h5 : edgeInv n' = edgeInv n := by
    have e := congrArg (· ^ 5) h3
    simp only [mul_pow, Odd.neg_pow (show Odd 5 by decide)] at e
    have s1 := edgeSign_sq n
    have s2 := edgeSign_sq n'
    -- Multiply by the orientation at the source.
    refine mul_left_cancel₀ (mul_ne_zero hsn (pow_ne_zero 5 hρ)) ?_
    unfold edgeInv
    linear_combination (edgeSign n' * (edgeTgt n' - edgeSrc n') ^ 5) * h4 -
      (ρ' ^ 5 * (edgeTgt n' - edgeSrc n') ^ 5) * s2 - e -
      (ρ ^ 5 * (edgeTgt n - edgeSrc n) ^ 5) * s1
  obtain rfl := edgeInv_injective h5
  have hne : edgeTgt n' - edgeSrc n' ≠ 0 := by
    intro h0
    -- The imaginary part of the vector of an outer edge is `3κσ` or `-3κσ`.
    have him : (edgeTgt n' - edgeSrc n').im ^ 2 = (3 * kappa * sigma) ^ 2 := by
      fin_cases n' <;> simp [edgeTgt, edgeSrc, sideB, sideC, sideD]
    rw [h0, zero_im] at him
    linarith [side_bounds.1]
  have h6 : ρ' = -ρ := mul_right_cancel₀ hne (by rw [h3]; ring)
  subst h6
  exact ⟨by linear_combination h1, rfl⟩

/-! ### Dimers in a triangulation -/

variable {X : Set ℂ} (D : DelaunayTriangulation X) (q : ℂ → ℂ)

/-- The orientations of the four pentagons of an ice-ray dimer. -/
structure Oriented (c ρ : ℂ) : Prop where
  norm : ‖ρ‖ = 1
  src : ∀ n, q (c + ρ * edgeSrc n) = edgeSign n * ρ ^ 5
  tgt : ∀ n, q (c + ρ * edgeTgt n) = -(edgeSign n * ρ ^ 5)

/-- The triangle `T` is the triangle `BAC` of the dimer at `(c, ρ)`. -/
def IsB (c ρ : ℂ) (T : D.ι) (i : Fin 3) : Prop :=
  D.pt T i = c + ρ * sideB ∧ D.pt T (i + 1) = c ∧ D.pt T (i + 2) = c + ρ * sideC

/-- The triangle `T` is the triangle `DCA` of the dimer at `(c, ρ)`. -/
def IsD (c ρ : ℂ) (T : D.ι) (i : Fin 3) : Prop :=
  D.pt T i = c + ρ * sideD ∧ D.pt T (i + 1) = c + ρ * sideC ∧ D.pt T (i + 2) = c

/-- Both triangles of the ice-ray dimer at `(c, ρ)` belong to the triangulation. -/
def Realized (c ρ : ℂ) : Prop :=
  Oriented q c ρ ∧ (∃ T i, IsB D c ρ T i) ∧ ∃ T i, IsD D c ρ T i

/-- The triangle `T` belongs to an ice-ray dimer. -/
def InDimer (T : D.ι) : Prop :=
  ∃ c ρ, Realized D q c ρ ∧ ∃ i, IsB D c ρ T i ∨ IsD D c ρ T i

variable {D q}

lemma fin3_add (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧
    i + 2 + 2 = i + 1 := by revert i; decide

/-- Every outer edge of a dimer is an edge of one of its two triangles. -/
lemma Realized.exists_edge {c ρ : ℂ} (h : Realized D q c ρ) (n : Fin 4) :
    ∃ T k, D.pt T (k + 1) = c + ρ * edgeSrc n ∧ D.pt T (k + 2) = c + ρ * edgeTgt n := by
  obtain ⟨-, ⟨T, i, h1, h2, h3⟩, S, j, h4, h5, h6⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := fin3_add i
  obtain ⟨b1, b2, b3, b4⟩ := fin3_add j
  fin_cases n
  · refine ⟨T, i + 2, ?_, ?_⟩
    · rw [a3, h1]; rfl
    · rw [a4, h2]; change c = c + ρ * 0; ring
  · refine ⟨T, i + 1, ?_, ?_⟩
    · rw [a1, h3]; rfl
    · rw [a2, h1]; rfl
  · refine ⟨S, j + 2, ?_, ?_⟩
    · rw [b3, h4]; rfl
    · rw [b4, h5]; rfl
  · refine ⟨S, j + 1, ?_, ?_⟩
    · rw [b1, h6]; change c = c + ρ * 0; ring
    · rw [b2, h4]; rfl

/-- An edge of a triangle in a dimer, between pentagons of opposite orientation, is an outer
edge. -/
lemma InDimer.exists_edge {T : D.ι} (h : InDimer D q T) (k : Fin 3)
    (hk : q (D.pt T (k + 1)) = -q (D.pt T (k + 2))) :
    ∃ c ρ n, Realized D q c ρ ∧ D.pt T (k + 1) = c + ρ * edgeSrc n ∧
      D.pt T (k + 2) = c + ρ * edgeTgt n := by
  obtain ⟨c, ρ, hR, i, h⟩ := h
  have hO := hR.1
  have hρ : ρ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.1 (by rw [hO.norm]; exact one_ne_zero))
  have qA : q c = ρ ^ 5 := by
    have := hO.src 3
    change q (c + ρ * 0) = 1 * ρ ^ 5 at this
    rwa [mul_zero, add_zero, one_mul] at this
  have qC : q (c + ρ * sideC) = ρ ^ 5 := by
    have := hO.src 1
    change q (c + ρ * sideC) = 1 * ρ ^ 5 at this
    rwa [one_mul] at this
  obtain ⟨a1, a2, a3, a4⟩ := fin3_add i
  have hik : k = i ∨ k = i + 1 ∨ k = i + 2 := by clear * -; revert i k; decide
  have hself : ρ ^ 5 ≠ -ρ ^ 5 := fun h ↦ hρ (self_eq_neg.1 h)
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hik with rfl | rfl | rfl
  · rw [h2, h3, qA, qC] at hk; exact absurd hk hself
  · refine ⟨c, ρ, 1, hR, ?_, ?_⟩
    · rw [a1, h3]; rfl
    · rw [a2, h1]; rfl
  · refine ⟨c, ρ, 0, hR, ?_, ?_⟩
    · rw [a3, h1]; rfl
    · rw [a4, h2]; change c = c + ρ * 0; ring
  · rw [h2, h3, qA, qC] at hk; exact absurd hk hself
  · refine ⟨c, ρ, 3, hR, ?_, ?_⟩
    · rw [a1, h3]; change c = c + ρ * 0; ring
    · rw [a2, h1]; rfl
  · refine ⟨c, ρ, 2, hR, ?_, ?_⟩
    · rw [a3, h1]; rfl
    · rw [a4, h2]; rfl

lemma norm_side_le : ‖sideB‖ ≤ 2 ∧ ‖sideC‖ ≤ 2 ∧ ‖sideD‖ ≤ 2 := by
  have hk := kappa_bounds
  obtain ⟨h1, h2, h3⟩ := side_bounds
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply]
  · simp only [sideB]; rw [h3]; nlinarith
  · simp only [sideC]; nlinarith
  · simp only [sideD]; rw [h3]; nlinarith

lemma norm_edge_le (n : Fin 4) : ‖edgeSrc n‖ ≤ 2 ∧ ‖edgeTgt n‖ ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := norm_side_le
  have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
  fin_cases n
  exacts [⟨h1, h0⟩, ⟨h2, h1⟩, ⟨h3, h2⟩, ⟨h0, h3⟩]

section Propagation

variable {z₀ : ℂ} {R : ℝ} (hD : D.IsNice) (hR : ∀ T, dist (D.pt T 0) z₀ < R → InDimer D q T)
include hD hR

/-- The dimer on the other side of the outer edge `n`. -/
lemma Realized.step {c ρ : ℂ} (h : Realized D q c ρ) (n : Fin 4) (hc : dist c z₀ + 6 < R) :
    Realized D q (c + ρ * (edgeSrc n + edgeTgt n)) (-ρ) := by
  obtain ⟨T, k, h1, h2⟩ := h.exists_edge n
  have e1 := D.pt_nb_left T k
  have e2 := D.pt_nb_right T k
  rw [h2] at e1
  rw [h1] at e2
  have hS : InDimer D q (D.nb T k) := by
    refine hR _ ?_
    have d1 := hD.dist_hull (DelaunayTriangulation.pt_mem_hull (D.nb T k) 0)
      (DelaunayTriangulation.pt_mem_hull (D.nb T k) (D.ret T k + 1))
    rw [e1] at d1
    have d2 : dist (c + ρ * edgeTgt n) c ≤ 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, h.1.norm, one_mul]
      exact (norm_edge_le n).2
    linarith [dist_triangle (D.pt (D.nb T k) 0) (c + ρ * edgeTgt n) z₀,
      dist_triangle (c + ρ * edgeTgt n) c z₀]
  obtain ⟨c', ρ', n', hR', g1, g2⟩ := hS.exists_edge (D.ret T k) (by
    rw [e1, e2, h.1.src, h.1.tgt])
  rw [e1] at g1
  rw [e2] at g2
  have hρ : ρ ≠ 0 := norm_ne_zero_iff.1 (by rw [h.1.norm]; exact one_ne_zero)
  obtain ⟨rfl, rfl⟩ := edge_match hρ g1.symm g2.symm (h.1.tgt n) (hR'.1.src n')
  exact hR'

/-- Two steps give a translation. -/
lemma Realized.step_step {c ρ w : ℂ} (h : Realized D q c ρ) (m n : Fin 4)
    (hw : w = edgeSrc m + edgeTgt m - (edgeSrc n + edgeTgt n)) (hc : dist c z₀ + 10 < R) :
    Realized D q (c + ρ * w) ρ := by
  have h1 := h.step hD hR m (by linarith)
  have h2 := h1.step hD hR n (by
    have d : dist (c + ρ * (edgeSrc m + edgeTgt m)) c ≤ 4 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, h.1.norm, one_mul]
      linarith [norm_add_le (edgeSrc m) (edgeTgt m), (norm_edge_le m).1, (norm_edge_le m).2]
    linarith [dist_triangle (c + ρ * (edgeSrc m + edgeTgt m)) c z₀])
  rw [neg_neg] at h2
  have e : c + ρ * (edgeSrc m + edgeTgt m) + -ρ * (edgeSrc n + edgeTgt n) = c + ρ * w := by
    rw [hw]; ring
  rwa [e] at h2

omit hD hR in
/-- Repeated translation. -/
lemma Realized.translate_nat {ρ w : ℂ} (hw : ‖w‖ ≤ 3)
    (hstep : ∀ c, Realized D q c ρ → dist c z₀ + 10 < R → Realized D q (c + ρ * w) ρ) {c : ℂ}
    (h : Realized D q c ρ) (n : ℕ) (hc : dist c z₀ + 3 * n + 10 < R) :
    Realized D q (c + ρ * (n * w)) ρ := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast at hc
    have h1 := ih (by linarith)
    have h2 := hstep _ h1 (by
      have d : dist (c + ρ * (n * w)) c ≤ 3 * n := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, h.1.norm, one_mul, norm_mul, norm_natCast]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith [dist_triangle (c + ρ * (n * w)) c z₀])
    have e : c + ρ * (n * w) + ρ * w = c + ρ * (((n + 1 : ℕ) : ℂ) * w) := by push_cast; ring
    rwa [e] at h2

omit hD hR in
lemma Realized.translate_int {ρ w : ℂ} (hw : ‖w‖ ≤ 3)
    (hstep : ∀ c, Realized D q c ρ → dist c z₀ + 10 < R →
      Realized D q (c + ρ * w) ρ ∧ Realized D q (c + ρ * -w) ρ) {c : ℂ}
    (h : Realized D q c ρ) {n N : ℤ} (hn : |n| ≤ N) (hc : dist c z₀ + 3 * N + 10 < R) :
    Realized D q (c + ρ * (n * w)) ρ := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hk : (k : ℝ) ≤ N := by
      rw [Nat.abs_cast] at hn; exact_mod_cast hn
    have := Realized.translate_nat hw (fun c h1 h2 ↦ (hstep c h1 h2).1) h k (by linarith)
    rwa [Int.cast_natCast]
  · have hk : (k : ℝ) ≤ N := by
      rw [abs_neg, Nat.abs_cast] at hn; exact_mod_cast hn
    have := Realized.translate_nat (w := -w) (by rwa [norm_neg])
      (fun c h1 h2 ↦ (hstep c h1 h2).2) h k (by linarith)
    rwa [Int.cast_neg, Int.cast_natCast, neg_mul, ← mul_neg]

/-- Near a dimer, all dimers of the ice-ray occur. -/
theorem Realized.lattice {c ρ : ℂ} (h : Realized D q c ρ) {m n N : ℤ} (hm : |m| ≤ N)
    (hn : |n| ≤ N) (hc : dist c z₀ + 6 * N + 10 < R) :
    Realized D q (c + ρ * (m * (sideB - sideD) + n * sideC)) ρ := by
  have hw := three_kappa_sigma_bounds.2
  have hw' := three_kappa_sigma_bounds.1
  have hN : (0 : ℝ) ≤ N := by exact_mod_cast (abs_nonneg m).trans hm
  have n1 : ‖sideB - sideD‖ ≤ 3 := by
    have : sideB - sideD = ((2 * (3 * kappa * sigma) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sideB, sideD]; ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have n2 : ‖sideC‖ ≤ 3 := norm_side_le.2.1.trans (by norm_num)
  have h1 := h.translate_int n1 (fun c h1 h2 ↦
    ⟨h1.step_step hD hR 0 3 (by simp [edgeSrc, edgeTgt]) h2,
      h1.step_step hD hR 3 0 (by simp [edgeSrc, edgeTgt]) h2⟩) hm (by linarith)
  have h2 := h1.translate_int n2 (fun c h1 h2 ↦
    ⟨h1.step_step hD hR 1 0 (by simp [edgeSrc, edgeTgt]) h2,
      h1.step_step hD hR 0 1 (by simp [edgeSrc, edgeTgt]) h2⟩) hn (by
      have hmN : |(m : ℝ)| ≤ N := by exact_mod_cast hm
      have d : dist (c + ρ * (m * (sideB - sideD))) c ≤ 3 * N := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, h.1.norm, one_mul, norm_mul, norm_intCast]
        nlinarith [abs_nonneg (m : ℝ), norm_nonneg (sideB - sideD)]
      linarith [dist_triangle (c + ρ * (m * (sideB - sideD))) c z₀])
  have e : c + ρ * (m * (sideB - sideD)) + ρ * (n * sideC) =
      c + ρ * (m * (sideB - sideD) + n * sideC) := by ring
  rwa [e] at h2

end Propagation

/-- If all triangles near `z₀` belong to ice-ray dimers, then the packing contains a large piece
of an ice-ray. -/
theorem exists_local_iceRay (hD : D.IsNice) {𝔓 : Set (Set ℂ)} {pent : ℂ → Placed}
    (hp1 : ∀ x ∈ X, (pent x).toSet ∈ 𝔓) (hp2 : ∀ x ∈ X, (pent x).center = x) (N : ℤ) {z₀ : ℂ}
    (h : ∀ T, dist (D.pt T 0) z₀ < 6 * N + 20 →
      InDimer D (fun x ↦ ((pent x).rot : ℂ) ^ 5) T) :
    ∃ f : ℂ ≃ᵢ ℂ, ∀ b m n, |m| ≤ N → |n| ≤ N → f '' (iceRayPentagon b m n).toSet ∈ 𝔓 := by
  rcases lt_or_ge N 0 with hN | hN
  · exact ⟨.refl _, fun b m n hm _ ↦ absurd ((abs_nonneg m).trans hm) (not_le.2 hN)⟩
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨T, hT⟩ := DelaunayTriangulation.exists_mem_hull (D := D) z₀
  have near (i : Fin 3) : dist (D.pt T i) z₀ ≤ 4 :=
    hD.dist_hull (DelaunayTriangulation.pt_mem_hull T i) hT
  obtain ⟨c, ρ, hR, i, hi⟩ := h T (by linarith [near 0])
  have hc : dist c z₀ ≤ 4 := by
    rcases hi with ⟨-, hi, -⟩ | ⟨-, -, hi⟩ <;> rw [← hi] <;> exact near _
  have hρ := hR.1.norm
  set u : Circle := ⟨ρ * I, by simp [Submonoid.unitSphere, hρ]⟩ with hu
  set f := (Placed.mk c u).isometry with hf
  have hfz (z : ℂ) : f z = c + ρ * I * z := Placed.isometry_apply _ _
  have hf0 (z : ℂ) : f z = f 0 + u * z := by rw [hfz, hfz]; change _ = _ + ρ * I * z; ring
  -- A pentagon is determined by its centre and orientation.
  have key (b : Bool) (m n : ℤ) (x : ℂ) (hx : x ∈ X) (e : x = f (iceRayCenter b m n))
      (e' : ((pent x).rot : ℂ) ^ 5 = (u * (iceRayPentagon b m n).rot : ℂ) ^ 5) :
      f '' (iceRayPentagon b m n).toSet ∈ 𝔓 := by
    have : f '' (iceRayPentagon b m n).toSet = (pent x).toSet := by
      rw [image_toSet_of_rotation hf0, Placed.toSet_eq_iff]
      refine ⟨by rw [hp2 x hx, e]; rfl, ?_⟩
      rw [e', Circle.coe_mul]
    rw [this]; exact hp1 x hx
  refine ⟨f, fun b m n hm hn ↦ ?_⟩
  have hL := hR.lattice hD h hm (n := -n) (by rwa [abs_neg]) (by linarith)
  obtain ⟨hO, ⟨S, j, h1, h2, -⟩, -⟩ := hL
  cases b
  · refine key false m n _ (h2 ▸ D.pt_mem S _) ?_ ?_
    · rw [hfz]
      have : (m : ℂ) * (sideB - sideD) + ((-n : ℤ) : ℂ) * sideC = I * iceRayCenter false m n := by
        apply Complex.ext <;> simp [sideB, sideD, sideC, iceRayCenter] <;> ring
      rw [this]; ring
    · have := hO.src 3
      change ((pent (_ + ρ * 0)).rot : ℂ) ^ 5 = 1 * ρ ^ 5 at this
      rw [mul_zero, add_zero] at this
      rw [this]
      change 1 * ρ ^ 5 = (ρ * I * -I) ^ 5
      have : ρ * I * -I = ρ := by linear_combination (-ρ) * I_mul_I
      rw [this, one_mul]
  · refine key true m n _ (h1 ▸ D.pt_mem S _) ?_ ?_
    · rw [hfz]
      have : (m : ℂ) * (sideB - sideD) + ((-n : ℤ) : ℂ) * sideC + sideB =
          I * iceRayCenter true m n := by
        apply Complex.ext <;> simp [sideB, sideD, sideC, iceRayCenter] <;> ring
      linear_combination ρ * this
    · have := hO.src 0
      change ((pent (_ + ρ * sideB)).rot : ℂ) ^ 5 = -1 * ρ ^ 5 at this
      rw [this]
      change -1 * ρ ^ 5 = (ρ * I * I) ^ 5
      have : ρ * I * I = -ρ := by linear_combination ρ * I_mul_I
      rw [this]; ring

end PentagonPacking
