/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Calculations
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ContactCoordinates

/-!
# The five types of triple contact

This is a part of Section 3 and Appendix A of Hales–Kusner. Three pentagons which touch each other
have one of five types: pinwheel, pin-`T`, `Δ`, `LJ` and `TJ`. For each type the configuration is
given by two angles and one length. See `figures/triple-contact.png`.

The three pentagons bound a region between them, the *inner polygon*. We measure the coordinates of
each contact from the side of this region (`InnerContact`). Then the three angles have the sum
`π/5`, `3π/5` or `π`, and the type is given by this sum and by the arrows from the pointers to the
receptors:

| sum of the angles | arrows form a cycle | arrows do not form a cycle |
| --- | --- | --- |
| `π/5` | pinwheel | `Δ` |
| `3π/5` | only if two pentagons meet in a common vertex | `LJ` |
| `π` | pin-`T` | `TJ` |

The paper distinguishes the types by the positions of the pointer vertices, and shows that the
degenerate configurations are limits of the others. We treat the degenerate ones directly: two
pentagons then meet in a common vertex, and one can reverse the arrow between them
(`InnerAt.reverse_zero`, `InnerAt.reverse_two_sigma`).

* `ContactType.lengths`: the three lengths as functions of the coordinates.
* `ContactType.Has`: three pentagons have a given type, with given coordinates.
* `exists_contactType`: every triple contact has one of the five types.
* `acrit_lt_of_short_of_bound`: Lemma 4.9 for triple contact follows from an inequality for real
  functions on five explicit domains. `ShortTripleContact.lean` proves the lemma.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set

/-! ### Coordinates from the side of the inner polygon -/

/-- `P` points into `Q`, and `(x, α)` are the coordinates measured from the side of the third
pentagon. If the third pentagon lies to the left of the arrow from `P` to `Q` (`s = true`), these
are the coordinates of `PointsInto`. Otherwise we use the symmetry `x ↔ 2σ - x`, `α ↔ 2π/5 - α`. -/
def InnerContact (s : Bool) (P Q : Placed) (x α : ℝ) : Prop :=
  if s then PointsInto P Q x α else PointsInto P Q (2 * sigma - x) (2 * Real.pi / 5 - α)

lemma InnerContact.mem {s : Bool} {P Q : Placed} {x α : ℝ} (h : InnerContact s P Q x α) :
    x ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (2 * Real.pi / 5) := by
  cases s
  · have h' : PointsInto P Q (2 * sigma - x) (2 * Real.pi / 5 - α) := h
    exact ⟨⟨by linarith [h'.x_mem.2], by linarith [h'.x_mem.1]⟩,
      ⟨by linarith [h'.α_mem.2], by linarith [h'.α_mem.1]⟩⟩
  · exact ⟨PointsInto.x_mem h, PointsInto.α_mem h⟩

lemma InnerContact.dist_eq {s : Bool} {P Q : Placed} {x α : ℝ} (h : InnerContact s P Q x α) :
    dist P.center Q.center = contactDist x α := by
  rw [dist_comm]
  cases s
  · rw [← contactDist_symm]; exact PointsInto.dist_eq h
  · exact PointsInto.dist_eq h

/-! ### The five types -/

/-- The types of triple contact. -/
inductive ContactType
  | pinwheel | pinT | delta | lj | tj

namespace ContactType

/-- The third angle `γ`. The sum `α + β + γ` is `π/5`, `3π/5` or `π`. -/
noncomputable def gamma : ContactType → ℝ → ℝ → ℝ
  | pinwheel, α, β | delta, α, β => Real.pi / 5 - (α + β)
  | lj, α, β => 3 * Real.pi / 5 - (α + β)
  | pinT, α, β | tj, α, β => Real.pi - (α + β)

/-- The lengths `(x_α, x_β, x_γ)`, as functions of `α`, `β` and one of the lengths, which is `x_γ`
for the types pinwheel and `TJ`, and `x_α` for the other three. The formulas come from the law of
sines, as in the OCaml code of the authors. The angles of the inner polygon are `a = 2π/5 - α`,
`b = 2π/5 - β` and `c = 2π/5 - γ`.

For the type `Δ` the lengths of the paper are `2σ - x_α`, `2σ - x_β` and `2σ - x_γ`. -/
noncomputable def lengths (τ : ContactType) (α β x : ℝ) : Fin 3 → ℝ :=
  let q := 2 * Real.pi / 5
  let a := q - α
  let b := q - β
  let c := q - τ.gamma α β
  match τ with
  | pinwheel => ![x * (Real.sin b / Real.sin a), x * (Real.sin c / Real.sin a), x]
  | delta => ![x, 2 * sigma * (Real.sin c / Real.sin b) + 2 * sigma - x,
      2 * sigma * (Real.sin a / Real.sin b)]
  | lj =>
    let r := 2 * sigma - x * (Real.sin b / Real.sin (a + b))
    ![x, x * (Real.sin a / Real.sin (a + b)) - r * (Real.sin c / Real.sin q),
      r * (Real.sin (a + b) / Real.sin q)]
  | tj =>
    let r := 2 * sigma - x * (Real.sin q / Real.sin (q + c))
    let t := 2 * sigma + x * (Real.sin c / Real.sin (q + c)) - r * (Real.sin a / Real.sin (q + b))
    ![r * (Real.sin (q + c) / Real.sin (q + b)) - t * (Real.sin b / Real.sin q),
      t * (Real.sin (q + b) / Real.sin q), x]
  | pinT =>
    let r := 2 * sigma + x * (Real.sin a / Real.sin (q + a))
    ![x, (r * Real.sin (q + a) - 2 * sigma * Real.sin c) / Real.sin (q + a + b),
      x * (Real.sin q / Real.sin (q + a)) +
        (r * Real.sin b + 2 * sigma * Real.sin q) / Real.sin (q + a + b)]

/-- The pentagons `A`, `B`, `C` have the type `τ` with coordinates `(α, β, x)`. The letters are
those of the paper: `(x_α, α)` belongs to `B` and `C`, `(x_β, β)` to `A` and `C`, and `(x_γ, γ)` to
`A` and `B`. We take `s = true` if the centres of `A`, `B`, `C` are in counterclockwise order. Both
orders occur, because the paper describes the configurations up to congruence. -/
def Has (τ : ContactType) (s : Bool) (A B C : Placed) (α β x : ℝ) : Prop :=
  let l := τ.lengths α β x
  let γ := τ.gamma α β
  match τ with
  | pinwheel => InnerContact (!s) C B (l 0) α ∧ InnerContact (!s) A C (l 1) β ∧
      InnerContact (!s) B A (l 2) γ
  | pinT => InnerContact s B C (l 0) α ∧ InnerContact s C A (l 1) β ∧ InnerContact s A B (l 2) γ
  | lj => InnerContact s B C (l 0) α ∧ InnerContact s C A (l 1) β ∧ InnerContact (!s) B A (l 2) γ
  | delta | tj => InnerContact s B C (l 0) α ∧ InnerContact (!s) A C (l 1) β ∧
      InnerContact (!s) B A (l 2) γ

/-- The domains of the coordinates, as in the OCaml code. For the type `Δ`, the lower bound `σ/κ`
is the condition `x_α ≤ 2σ - σ/κ` of the paper. The paper also assumes `β ≤ α` for this type, which
is no restriction because of a symmetry. We leave it out. -/
def domain : ContactType → Set (ℝ × ℝ × ℝ)
  | pinwheel => {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.1 + p.2.1 ≤ Real.pi / 5 ∧
      p.2.2 ∈ Icc 0 (2 * sigma)}
  | delta => {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.1 + p.2.1 ≤ Real.pi / 5 ∧
      p.2.2 ∈ Icc (sigma / kappa) (2 * sigma)}
  | lj => {p | p.1 ∈ Icc 0 (2 * Real.pi / 5) ∧ p.2.1 ∈ Icc 0 (2 * Real.pi / 5) ∧
      p.1 + p.2.1 ∈ Icc (Real.pi / 5) (3 * Real.pi / 5) ∧ p.2.2 ∈ Icc 0 (2 * sigma)}
  | tj => {p | p.1 ∈ Icc (Real.pi / 5) (2 * Real.pi / 5) ∧
      p.2.1 ∈ Icc (Real.pi / 5) (2 * Real.pi / 5) ∧ 3 * Real.pi / 5 ≤ p.1 + p.2.1 ∧
      p.2.2 ∈ Icc 0 (2 * sigma)}
  | pinT => {p | p.1 ∈ Icc (Real.pi / 5) (2 * Real.pi / 5) ∧
      p.2.1 ∈ Icc (Real.pi / 5) (2 * Real.pi / 5) ∧ 3 * Real.pi / 5 ≤ p.1 + p.2.1 ∧
      p.2.2 ∈ Icc 0 0.0605}

/-- The lengths of the edges `BC`, `AC` and `AB`. -/
noncomputable def edges (τ : ContactType) (α β x : ℝ) : Fin 3 → ℝ :=
  ![contactDist (τ.lengths α β x 0) α, contactDist (τ.lengths α β x 1) β,
    contactDist (τ.lengths α β x 2) (τ.gamma α β)]

variable {τ : ContactType} {s : Bool} {A B C : Placed} {α β x : ℝ}

lemma Has.dist_eq (h : τ.Has s A B C α β x) :
    dist B.center C.center = τ.edges α β x 0 ∧ dist A.center C.center = τ.edges α β x 1 ∧
      dist A.center B.center = τ.edges α β x 2 := by
  cases τ <;> obtain ⟨h1, h2, h3⟩ := h
  · exact ⟨by rw [dist_comm]; exact h1.dist_eq, h2.dist_eq, by rw [dist_comm]; exact h3.dist_eq⟩
  · exact ⟨h1.dist_eq, by rw [dist_comm]; exact h2.dist_eq, h3.dist_eq⟩
  · exact ⟨h1.dist_eq, h2.dist_eq, by rw [dist_comm]; exact h3.dist_eq⟩
  · exact ⟨h1.dist_eq, by rw [dist_comm]; exact h2.dist_eq, by rw [dist_comm]; exact h3.dist_eq⟩
  · exact ⟨h1.dist_eq, h2.dist_eq, by rw [dist_comm]; exact h3.dist_eq⟩

lemma Has.mem (h : τ.Has s A B C α β x) : (∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) ∧
    α ∈ Icc 0 (2 * Real.pi / 5) ∧ β ∈ Icc 0 (2 * Real.pi / 5) ∧
      τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5) := by
  have key : (τ.lengths α β x 0 ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (2 * Real.pi / 5)) ∧
      (τ.lengths α β x 1 ∈ Icc 0 (2 * sigma) ∧ β ∈ Icc 0 (2 * Real.pi / 5)) ∧
      (τ.lengths α β x 2 ∈ Icc 0 (2 * sigma) ∧ τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5)) := by
    cases τ <;> exact ⟨h.1.mem, h.2.1.mem, h.2.2.mem⟩
  refine ⟨fun i ↦ ?_, key.1.2, key.2.1.2, key.2.2.2⟩
  fin_cases i
  · exact key.1.1
  · exact key.2.1.1
  · exact key.2.2.1

end ContactType

/-! ### Indices of vertices and edges -/

/-- `P` points into `Q` with the vertex `j`, and the receptor edge is the edge of `Q` opposite to
the vertex `k`. The direction of the vertex `k` is the inner normal of this edge. -/
structure PointsAt (P : Placed) (j : Fin 5) (Q : Placed) (k : Fin 5) (x α : ℝ) : Prop where
  x_mem : x ∈ Icc 0 (2 * sigma)
  α_mem : α ∈ Icc 0 (2 * Real.pi / 5)
  center_eq : Q.center = P.center + P.rot * stdVertex j * contactCenter x α
  dir_eq : (Q.rot : ℂ) * stdVertex k = P.rot * stdVertex j * contactDir α

lemma pointsInto_iff_exists_pointsAt {P Q : Placed} {x α : ℝ} :
    PointsInto P Q x α ↔ ∃ j k, PointsAt P j Q k x α := by
  constructor
  · rintro ⟨hx, hα, j, hj⟩
    obtain ⟨hc, hr⟩ := Placed.toSet_eq_iff.1 hj
    obtain ⟨k, hk⟩ := exists_vertex_of_edge (Q := Q) (norm_contactDir_mul P j α) fun i ↦ by
      have h1 := Placed.le_dot (P := receptor P j x α) (le_dot_receptor P j x α) (hj ▸ Q.vert_mem i)
      rwa [hc]
    exact ⟨j, k, hx, hα, hc, by rw [← hk]; ring⟩
  · rintro ⟨j, k, hx, hα, hc, hd⟩
    refine ⟨hx, hα, j, Placed.toSet_eq_iff.2 ⟨hc, ?_⟩⟩
    rw [receptor_rot, mul_comm (contactDir α), ← hd, mul_pow, stdVertex_pow, mul_one]

/-- `InnerContact` with indices. -/
def InnerAt (s : Bool) (P : Placed) (j : Fin 5) (Q : Placed) (k : Fin 5) (x α : ℝ) : Prop :=
  if s then PointsAt P j Q k x α else PointsAt P j Q k (2 * sigma - x) (2 * Real.pi / 5 - α)

/-- The number of steps from the index `i` to the index `j`, in the direction given by `s`. -/
def steps (s : Bool) (i j : Fin 5) : Fin 5 := if s then j - i else i - j

/-! ### Directions as exponentials

We compute in the frame of one pentagon. If the centres are in clockwise order, we first apply the
complex conjugation, so that all formulas are those for the counterclockwise order. -/

/-- The unit vector `e^{it}`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (t * I)

lemma ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by
  rw [ex, ofReal_add, add_mul, Complex.exp_add]; rfl

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_ne_zero (t : ℝ) : ex t ≠ 0 := Complex.exp_ne_zero _

lemma ex_re (t : ℝ) : (ex t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

lemma ex_im (t : ℝ) : (ex t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

lemma conj_ex (t : ℝ) : (starRingEnd ℂ) (ex t) = ex (-t) := by
  rw [ex, ← Complex.exp_conj, ex]; simp

lemma ex_eq_ex {a b : ℝ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

lemma ex_pi_div_five : ex (Real.pi / 5) = kappa + sigma * I := by
  apply Complex.ext
  · rw [ex_re]; simp [kappa]
  · rw [ex_im, show ((kappa : ℂ) + sigma * I).im = sigma by simp]; rfl

lemma ex_neg_pi_div_five : ex (-(Real.pi / 5)) = kappa - sigma * I := by
  rw [← conj_ex, ex_pi_div_five]; simp [sub_eq_add_neg]

/-- The complex conjugation if `s = false`. -/
noncomputable def conjIf (s : Bool) : ℂ →+* ℂ := if s then RingHom.id ℂ else starRingEnd ℂ

lemma conjIf_injective (s : Bool) : Function.Injective (conjIf s) := (conjIf s).injective

/-- The direction of the vertex `j` of `P`, after a conjugation if `s = false`. -/
noncomputable def frame (s : Bool) (P : Placed) (j : Fin 5) : ℂ :=
  conjIf s (P.rot * stdVertex j)

lemma frame_ne_zero (s : Bool) (P : Placed) (j : Fin 5) : frame s P j ≠ 0 := by
  rw [frame, Ne, map_eq_zero, ← norm_eq_zero, norm_rot_mul_stdVertex]; exact one_ne_zero

lemma zeta_pow_eq_ex (n : ℕ) : zeta ^ n = ex (2 * Real.pi / 5 * n) := by
  rw [zeta_eq, ← Complex.exp_natCast_mul, ex]; congr 1; push_cast; ring

lemma frame_steps (s : Bool) (P : Placed) (i j : Fin 5) :
    frame s P j = frame s P i * ex (2 * Real.pi / 5 * (steps s i j : ℕ)) := by
  cases s
  · have h := stdVertex_add j (i - j)
    rw [add_sub_cancel, zeta_pow_eq_ex] at h
    simp only [frame, conjIf, steps, Bool.false_eq_true, ite_false, map_mul, h, conj_ex]
    have e : ex (-(2 * Real.pi / 5 * ((i - j : Fin 5) : ℕ))) *
        ex (2 * Real.pi / 5 * ((i - j : Fin 5) : ℕ)) = 1 := by
      rw [← ex_add, neg_add_cancel, ex_zero]
    linear_combination -(starRingEnd ℂ (P.rot : ℂ) * starRingEnd ℂ (stdVertex j)) * e
  · have h := stdVertex_add i (j - i)
    rw [add_sub_cancel, zeta_pow_eq_ex] at h
    simp only [frame, conjIf, steps, ite_true, RingHom.id_apply, h]
    ring

lemma contactCenter_eq (x α : ℝ) : contactCenter x α =
    1 + ex (α - 2 * Real.pi / 5) + x * I * ex (α - Real.pi / 5) := by
  rw [show α - 2 * Real.pi / 5 = (α - Real.pi / 5) + -(Real.pi / 5) by ring, ex_add,
    ex_neg_pi_div_five, contactCenter]
  change 1 + ex (α - Real.pi / 5) * _ = _
  push_cast; ring

lemma conj_contactCenter (x α : ℝ) :
    (starRingEnd ℂ) (contactCenter (2 * sigma - x) (2 * Real.pi / 5 - α)) = contactCenter x α := by
  rw [contactCenter_eq, contactCenter_eq]
  simp only [map_add, map_mul, map_one, conj_ex, conj_ofReal, conj_I]
  rw [show -(2 * Real.pi / 5 - α - 2 * Real.pi / 5) = (α - Real.pi / 5) + Real.pi / 5 by ring,
    show -(2 * Real.pi / 5 - α - Real.pi / 5) = α - Real.pi / 5 by ring,
    show α - 2 * Real.pi / 5 = (α - Real.pi / 5) + -(Real.pi / 5) by ring, ex_add, ex_add,
    ex_neg_pi_div_five, ex_pi_div_five]
  push_cast; ring

lemma conj_eq_mul_iff {a u c : ℂ} :
    starRingEnd ℂ a = starRingEnd ℂ u * c ↔ a = u * starRingEnd ℂ c := by
  rw [← (starRingEnd ℂ).injective.eq_iff (a := a), map_mul, Complex.conj_conj]

lemma conj_eq_add_iff {a b u c : ℂ} :
    starRingEnd ℂ a = starRingEnd ℂ b + starRingEnd ℂ u * c ↔ a = b + u * starRingEnd ℂ c := by
  rw [← (starRingEnd ℂ).injective.eq_iff (a := a), map_add, map_mul, Complex.conj_conj]

/-- `InnerAt` in the frame of the pointer. -/
lemma innerAt_iff {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ} : InnerAt s P j Q k x α ↔
    x ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (2 * Real.pi / 5) ∧
      conjIf s Q.center = conjIf s P.center + frame s P j * contactCenter x α ∧
      frame s Q k = frame s P j * ex (α - Real.pi / 5) := by
  cases s
  · have e1 : contactDir (2 * Real.pi / 5 - α) = starRingEnd ℂ (ex (α - Real.pi / 5)) := by
      rw [conj_ex]; change ex _ = _; congr 1; ring
    have e2 : contactCenter (2 * sigma - x) (2 * Real.pi / 5 - α) =
        starRingEnd ℂ (contactCenter x α) := by
      rw [← conj_contactCenter x α, Complex.conj_conj]
    constructor
    · rintro ⟨hx, hα, hc, hd⟩
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hα.2], by linarith [hα.1]⟩,
        conj_eq_add_iff.2 (e2 ▸ hc), conj_eq_mul_iff.2 (e1 ▸ hd)⟩
    · rintro ⟨hx, hα, hc, hd⟩
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hα.2], by linarith [hα.1]⟩,
        e2 ▸ conj_eq_add_iff.1 hc, e1 ▸ conj_eq_mul_iff.1 hd⟩
  · exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

lemma innerAt_not_iff {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ} :
    InnerAt (!s) P j Q k x α ↔
    x ∈ Icc 0 (2 * sigma) ∧ α ∈ Icc 0 (2 * Real.pi / 5) ∧
      conjIf s Q.center = conjIf s P.center + frame s P j * starRingEnd ℂ (contactCenter x α) ∧
      frame s Q k = frame s P j * ex (Real.pi / 5 - α) := by
  have key (z : ℂ) : conjIf s z = starRingEnd ℂ (conjIf (!s) z) := by cases s <;> simp [conjIf]
  have key' (R : Placed) (i : Fin 5) : frame s R i = starRingEnd ℂ (frame (!s) R i) := key _
  rw [innerAt_iff, key Q.center, key P.center, key' P j, key' Q k, conj_eq_add_iff, conj_eq_mul_iff,
    show Real.pi / 5 - α = -(α - Real.pi / 5) by ring, ← conj_ex, Complex.conj_conj,
    Complex.conj_conj]

lemma ex_pi : ex Real.pi = -1 := by simp [ex]

lemma ex_eq_neg {a b : ℝ} (h : a = b + Real.pi) : ex a = -ex b := by
  rw [h, ex_add, ex_pi, mul_neg_one]

lemma ex_two_pi : ex (2 * Real.pi) = 1 := by
  rw [ex, ofReal_mul]; exact_mod_cast Complex.exp_two_pi_mul_I

lemma ex_sub_ex_neg : ex (Real.pi / 5) - ex (-(Real.pi / 5)) = 2 * sigma * I := by
  rw [ex_pi_div_five, ex_neg_pi_div_five]; ring

lemma contactCenter_two_sigma (α : ℝ) : contactCenter (2 * sigma) α = 1 + ex α := by
  rw [contactCenter_eq, show α - 2 * Real.pi / 5 = (α - Real.pi / 5) + -(Real.pi / 5) by ring,
    ex_add]
  have e : ex α = ex (α - Real.pi / 5) * ex (Real.pi / 5) := by rw [← ex_add, sub_add_cancel]
  rw [e]; push_cast
  linear_combination -ex (α - Real.pi / 5) * ex_sub_ex_neg

/-- If the contact is at the left end of the receptor edge, we can reverse the arrow. -/
lemma InnerAt.reverse_zero {s : Bool} {P Q : Placed} {j k : Fin 5} {α : ℝ}
    (h : InnerAt s P j Q k 0 α) {j' k' : Fin 5} (hj : steps s k j' = 2) (hk : steps s j k' = 2) :
    InnerAt (!s) Q j' P k' 0 α := by
  obtain ⟨hx, hα, hc, hd⟩ := innerAt_iff.1 h
  have e1 : frame s Q j' = -frame s P j * ex (α - 2 * Real.pi / 5) := by
    rw [frame_steps s Q k j', hj, hd, mul_assoc, ← ex_add,
      ex_eq_neg (b := α - 2 * Real.pi / 5) (by push_cast [Fin.val_two]; ring)]
    ring
  refine innerAt_not_iff.2 ⟨hx, hα, ?_, ?_⟩
  · have e2 : ex (α - 2 * Real.pi / 5) * ex (-(α - 2 * Real.pi / 5)) = 1 := by
      rw [← ex_add, add_neg_cancel, ex_zero]
    rw [hc, e1, contactCenter_eq]
    simp only [map_add, map_one, conj_ex, ofReal_zero, zero_mul, map_zero]
    linear_combination frame s P j * e2
  · rw [e1, frame_steps s P j k', hk, neg_mul, neg_mul, mul_assoc, ← ex_add,
      ex_eq_neg (b := α - 2 * Real.pi / 5 + (Real.pi / 5 - α)) (by push_cast [Fin.val_two]; ring)]
    ring

/-- If the contact is at the right end of the receptor edge, we can reverse the arrow. -/
lemma InnerAt.reverse_two_sigma {s : Bool} {P Q : Placed} {j k : Fin 5} {α : ℝ}
    (h : InnerAt s P j Q k (2 * sigma) α) {j' k' : Fin 5} (hj : steps s k j' = 3)
    (hk : steps s j k' = 3) : InnerAt (!s) Q j' P k' (2 * sigma) α := by
  obtain ⟨hx, hα, hc, hd⟩ := innerAt_iff.1 h
  have h3 : (((3 : Fin 5) : ℕ) : ℝ) = 3 := by norm_num
  have e1 : frame s Q j' = -frame s P j * ex α := by
    rw [frame_steps s Q k j', hj, hd, mul_assoc, ← ex_add, h3, ex_eq_neg (b := α) (by ring)]
    ring
  refine innerAt_not_iff.2 ⟨hx, hα, ?_, ?_⟩
  · have e2 : ex α * ex (-α) = 1 := by rw [← ex_add, add_neg_cancel, ex_zero]
    rw [hc, e1, contactCenter_two_sigma]
    simp only [map_add, map_one, conj_ex]
    linear_combination frame s P j * e2
  · rw [e1, frame_steps s P j k', hk, h3, neg_mul, neg_mul, mul_assoc, ← ex_add,
      ex_eq_neg (b := α + (Real.pi / 5 - α)) (by ring)]
    ring

/-! ### The angle between two contacts of a pentagon -/

/-- The vectors with an angle of at most `π/5` to the positive real axis. -/
def InCone (z : ℂ) : Prop :=
  ∃ r φ : ℝ, 0 < r ∧ φ ∈ Icc (-(Real.pi / 5)) (Real.pi / 5) ∧ z = r * ex φ

lemma inCone_of {z : ℂ} (h1 : 0 < z.re) (h2 : (z * ex (-(Real.pi / 5))).im ≤ 0)
    (h3 : 0 ≤ (z * ex (Real.pi / 5)).im) : InCone z := by
  have hz : z ≠ 0 := fun h ↦ by simp [h] at h1
  have hr := norm_pos_iff.2 hz
  have e : z = ‖z‖ * ex z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have hpi := Real.pi_pos
  have im (t : ℝ) : (z * ex t).im = ‖z‖ * Real.sin (z.arg + t) := by
    conv_lhs => rw [e, mul_assoc, ← ex_add, im_ofReal_mul, ex_im]
  rw [im] at h2 h3
  refine ⟨‖z‖, z.arg, hr, ⟨?_, ?_⟩, e⟩
  · by_contra! hc
    exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt (x := z.arg + Real.pi / 5) (by linarith)
      (by linarith)) (not_lt.2 (nonneg_of_mul_nonneg_right h3 hr))
  · by_contra! hc
    exact absurd (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (x := z.arg + -(Real.pi / 5))
      (by linarith) (by linarith))) (not_lt.2 h2)

lemma InCone.conj {z : ℂ} (h : InCone z) : InCone (starRingEnd ℂ z) := by
  obtain ⟨r, φ, hr, hφ, rfl⟩ := h
  exact ⟨r, -φ, hr, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, by rw [map_mul, conj_ofReal, conj_ex]⟩

/-- Seen from the pointer, the receptor is in the direction of the pointer vertex, up to `π/5`. -/
lemma inCone_contactCenter {x α : ℝ} (hx : x ∈ Icc 0 (2 * sigma))
    (hα : α ∈ Icc 0 (2 * Real.pi / 5)) : InCone (contactCenter x α) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := hα
  have hs : Real.sin (Real.pi / 5) = sigma := rfl
  have im (t : ℝ) : (contactCenter x α * ex t).im =
      Real.sin t + Real.sin (α - 2 * Real.pi / 5 + t) + x * Real.cos (α - Real.pi / 5 + t) := by
    rw [contactCenter_eq, add_mul, add_mul, one_mul, ← ex_add, mul_assoc, ← ex_add]
    simp only [add_im, ex_im, mul_assoc, im_ofReal_mul, I_mul_im, ex_re]
  have two (t : ℝ) : Real.sin (α - 2 * Real.pi / 5 + t) + 2 * sigma * Real.cos (α - Real.pi / 5 + t)
      = Real.sin (α + t) := by
    have a1 := Real.sin_sub (α - Real.pi / 5 + t) (Real.pi / 5)
    have a2 := Real.sin_add (α - Real.pi / 5 + t) (Real.pi / 5)
    rw [show α - Real.pi / 5 + t - Real.pi / 5 = α - 2 * Real.pi / 5 + t by ring, hs] at a1
    rw [show α - Real.pi / 5 + t + Real.pi / 5 = α + t by ring, hs] at a2
    linear_combination a1 - a2
  refine inCone_of ?_ ?_ ?_
  · have e : (contactCenter x α).re =
        1 + Real.cos (α - 2 * Real.pi / 5) - x * Real.sin (α - Real.pi / 5) := by
      rw [contactCenter_eq]
      simp only [add_re, one_re, ex_re, mul_assoc, re_ofReal_mul, I_mul_re, ex_im]
      ring
    have e2 : Real.cos (α - 2 * Real.pi / 5) - 2 * sigma * Real.sin (α - Real.pi / 5) =
        Real.cos α := by
      rw [show α - 2 * Real.pi / 5 = (α - Real.pi / 5) - Real.pi / 5 by ring,
        show Real.cos α = Real.cos ((α - Real.pi / 5) + Real.pi / 5) by rw [sub_add_cancel],
        Real.cos_sub, Real.cos_add, hs]
      ring
    have c1 : 0 ≤ Real.cos (α - 2 * Real.pi / 5) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have c2 : 0 ≤ Real.cos α :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [e]
    rcases le_total (Real.sin (α - Real.pi / 5)) 0 with h | h
    · nlinarith [mul_nonneg hx.1 (neg_nonneg.2 h)]
    · nlinarith [mul_le_mul_of_nonneg_right hx.2 h]
  · rw [im]
    have c : 0 ≤ Real.cos (α - Real.pi / 5 + -(Real.pi / 5)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have s1 : Real.sin (α + -(Real.pi / 5)) ≤ Real.sin (Real.pi / 5) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_neg]
    linarith [two (-(Real.pi / 5)), mul_le_mul_of_nonneg_right hx.2 c]
  · rw [im]
    have c : 0 ≤ Real.cos (α - Real.pi / 5 + Real.pi / 5) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have s1 : Real.sin (-(Real.pi / 5)) ≤ Real.sin (α - 2 * Real.pi / 5 + Real.pi / 5) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_neg] at s1
    linarith [mul_nonneg hx.1 c]

lemma sin_two_pi_div_five' : Real.sin (2 * Real.pi / 5) = 2 * sigma * kappa := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]; rfl

/-- Seen from the receptor, the pointer is in the direction of the receptor edge, up to `π/5`. -/
lemma inCone_receptor {x α : ℝ} (hx : x ∈ Icc 0 (2 * sigma))
    (hα : α ∈ Icc 0 (2 * Real.pi / 5)) : InCone (ex (Real.pi / 5 - α) * contactCenter x α) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := hα
  have hk := kappa_pos
  have e : ex (Real.pi / 5 - α) * contactCenter x α =
      ex (Real.pi / 5 - α) + ex (-(Real.pi / 5)) + x * I := by
    have e1 : ex (Real.pi / 5 - α) * ex (α - 2 * Real.pi / 5) = ex (-(Real.pi / 5)) := by
      rw [← ex_add]; congr 1; ring
    have e2 : ex (Real.pi / 5 - α) * ex (α - Real.pi / 5) = 1 := by
      rw [← ex_add, ← ex_zero]; congr 1; ring
    rw [contactCenter_eq]; linear_combination e1 + x * I * e2
  have im (t : ℝ) : ((ex (Real.pi / 5 - α) + ex (-(Real.pi / 5)) + x * I) * ex t).im =
      Real.sin (Real.pi / 5 - α + t) + Real.sin (-(Real.pi / 5) + t) + x * Real.cos t := by
    rw [add_mul, add_mul, ← ex_add, ← ex_add]
    simp only [add_im, ex_im, mul_assoc, im_ofReal_mul, I_mul_im, ex_re]
  rw [e]
  refine inCone_of ?_ ?_ ?_
  · have c1 : 0 < Real.cos (Real.pi / 5 - α) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp only [add_re, ex_re, re_ofReal_mul, I_re, mul_zero, add_zero, Real.cos_neg]
    exact add_pos c1 hk
  · rw [im, show Real.pi / 5 - α + -(Real.pi / 5) = -α by ring,
      show -(Real.pi / 5) + -(Real.pi / 5) = -(2 * Real.pi / 5) by ring, Real.sin_neg,
      Real.sin_neg, Real.cos_neg, sin_two_pi_div_five']
    change -Real.sin α + -(2 * sigma * kappa) + x * kappa ≤ 0
    have := Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hx.2 hk.le]
  · rw [im, neg_add_cancel, Real.sin_zero, add_zero]
    exact add_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (mul_nonneg hx.1 hk.le)

lemma InnerAt.exists_pointer {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ}
    (h : InnerAt s P j Q k x α) :
    ∃ z, InCone z ∧ conjIf s Q.center - conjIf s P.center = frame s P j * z := by
  obtain ⟨hx, hα, hc, -⟩ := innerAt_iff.1 h
  exact ⟨_, inCone_contactCenter hx hα, by rw [hc]; ring⟩

lemma InnerAt.exists_pointer_not {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ}
    (h : InnerAt (!s) P j Q k x α) :
    ∃ z, InCone z ∧ conjIf s Q.center - conjIf s P.center = frame s P j * z := by
  obtain ⟨hx, hα, hc, -⟩ := innerAt_not_iff.1 h
  exact ⟨_, (inCone_contactCenter hx hα).conj, by rw [hc]; ring⟩

lemma InnerAt.exists_receptor {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ}
    (h : InnerAt s P j Q k x α) :
    ∃ z, InCone z ∧ conjIf s P.center - conjIf s Q.center = frame s Q k * -z := by
  obtain ⟨hx, hα, hc, hd⟩ := innerAt_iff.1 h
  refine ⟨_, inCone_receptor hx hα, ?_⟩
  have e : ex (α - Real.pi / 5) * ex (Real.pi / 5 - α) = 1 := by
    rw [← ex_add, ← ex_zero]; congr 1; ring
  rw [hc, hd]; linear_combination frame s P j * contactCenter x α * e

lemma InnerAt.exists_receptor_not {s : Bool} {P Q : Placed} {j k : Fin 5} {x α : ℝ}
    (h : InnerAt (!s) P j Q k x α) :
    ∃ z, InCone z ∧ conjIf s P.center - conjIf s Q.center = frame s Q k * -z := by
  obtain ⟨hx, hα, hc, hd⟩ := innerAt_not_iff.1 h
  refine ⟨_, (inCone_receptor hx hα).conj, ?_⟩
  have e : ex (Real.pi / 5 - α) * ex (α - Real.pi / 5) = 1 := by
    rw [← ex_add, ← ex_zero]; congr 1; ring
  rw [hc, hd, map_mul, conj_ex, neg_sub]
  linear_combination frame s P j * starRingEnd ℂ (contactCenter x α) * e

/-- If the angle between sides `b, c ∈ [2κ, 2]` is at most `π/5`, the third side is less
than `2κ`. -/
lemma short_side {a b c C : ℝ} (hk : 0.809016 < kappa ∧ kappa < 0.809018) (hb : 2 * kappa ≤ b)
    (hb' : b ≤ 2) (hc : 2 * kappa ≤ c) (hc' : c ≤ 2) (ha : 2 * kappa ≤ a) (hC : kappa ≤ C)
    (h : 2 * (b * c * C) = b ^ 2 + c ^ 2 - a ^ 2) : False := by
  obtain ⟨hk1, hk2⟩ := hk
  have h0 : 0 ≤ b * c := mul_nonneg (by linarith) (by linarith)
  have h1 : b * c ≤ 2 * 2 := mul_le_mul hb' hc' (by linarith) (by norm_num)
  have h2 : b * c * 0.809 ≤ b * c * C := mul_le_mul_of_nonneg_left (by linarith) h0
  have h3 : (b - c) ^ 2 ≤ 0.4 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h4 : 1.618 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith

/-- The angle of a triangle with sides between `2κ` and `2` is between `π/5` and `π/2`. -/
lemma exists_angle {p q r : ℂ} (h : 0 < cross p q r) (pq : 2 * kappa ≤ dist p q)
    (pq' : dist p q ≤ 2) (pr : 2 * kappa ≤ dist p r) (pr' : dist p r ≤ 2)
    (qr : 2 * kappa ≤ dist q r) (qr' : dist q r ≤ 2) :
    ∃ t θ : ℝ, 0 < t ∧ θ ∈ Ioo (Real.pi / 5) (Real.pi / 2) ∧ r - p = t * ((q - p) * ex θ) := by
  have hk := kappa_bounds
  have hpi := Real.pi_pos
  have hq : q - p ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.1 h0, dist_self] at pq; linarith
  have hr : r - p ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.1 h0, dist_self] at pr; linarith
  set z := (r - p) / (q - p) with hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 (div_ne_zero hr hq)
  have e : z = ‖z‖ * ex z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm
  have e' : r - p = ‖z‖ * ((q - p) * ex z.arg) := by
    have : r - p = z * (q - p) := (div_mul_cancel₀ _ hq).symm
    rw [this]; linear_combination (q - p) * e
  have N : 0 < normSq (q - p) := normSq_pos.2 hq
  have him : 0 < z.im := by
    have : z.im = cross p q r / normSq (q - p) := by
      rw [hz, div_im]; simp only [cross, sub_re, sub_im]; ring
    rw [this]; exact div_pos h N
  have d1 := dist_sq_eq p q
  have d2 := dist_sq_eq p r
  have d3 := dist_sq_eq q r
  have hsum : 2 * ((q - p).re * (r - p).re + (q - p).im * (r - p).im) =
      dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2 := by
    rw [d1, d2, d3]; simp only [sub_re, sub_im]; ring
  have hre : 0 < z.re := by
    have : z.re = ((q - p).re * (r - p).re + (q - p).im * (r - p).im) / normSq (q - p) := by
      rw [hz, div_re]; ring
    rw [this]; refine div_pos ?_ N
    nlinarith
  have hb := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have ha0 : 0 < z.arg := by
    by_contra! hc
    have : (z.arg : ℝ) < 0 ∨ z.arg = 0 := lt_or_eq_of_le hc
    rcases this with h1 | h1
    · exact absurd (Complex.arg_neg_iff.1 h1) (not_lt.2 him.le)
    · exact him.ne' (Complex.arg_eq_zero_iff.1 h1).2
  refine ⟨‖z‖, z.arg, hn, ⟨?_, hb.2⟩, e'⟩
  by_contra! hc
  have hcos : kappa ≤ Real.cos z.arg := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) hc
  -- The law of cosines gives a third side which is too short.
  have hlaw : (q - p).re * (r - p).re + (q - p).im * (r - p).im =
      dist p q * dist p r * Real.cos z.arg := by
    have h1 : z.re = ‖z‖ * Real.cos z.arg := by
      conv_lhs => rw [e, re_ofReal_mul, ex_re]
    have h2 : z.re * normSq (q - p) =
        (q - p).re * (r - p).re + (q - p).im * (r - p).im := by
      rw [hz, div_re]; field_simp
    have h3 : ‖z‖ * dist p q = dist p r := by
      rw [hz, norm_div, dist_comm p q, dist_comm p r, dist_eq_norm, dist_eq_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]
    have h4 : normSq (q - p) = dist p q ^ 2 := by
      rw [dist_comm, dist_eq_norm, Complex.sq_norm]
    rw [← h2, h1, h4, ← h3]; ring
  rw [hlaw] at hsum
  exact short_side hk pq pq' pr pr' qr hcos hsum

/-- Two contacts of a pentagon: the angle `β` between the vertices or edges in contact is between
`-π/5` and `9π/10`, up to a multiple of `2π`. -/
lemma exists_corner {p q r u z w : ℂ} {β t θ : ℝ} (hu : u ≠ 0) (hz : InCone z) (hw : InCone w)
    (hq : q - p = u * z) (hr : r - p = u * ex β * w) (ht : 0 < t)
    (hθ : θ ∈ Ioo (Real.pi / 5) (Real.pi / 2)) (h : r - p = t * ((q - p) * ex θ)) :
    ∃ n : ℤ, -(Real.pi / 5) < β + n * (2 * Real.pi) ∧
      β + n * (2 * Real.pi) < 9 * Real.pi / 10 := by
  obtain ⟨r₁, φ₁, h1, hφ₁, rfl⟩ := hz
  obtain ⟨r₂, φ₂, h2, hφ₂, rfl⟩ := hw
  have e : (r₂ : ℂ) * ex (β + φ₂) = (t * r₁ : ℝ) * ex (φ₁ + θ) := by
    refine mul_left_cancel₀ hu ?_
    rw [hr, hq] at h
    rw [ex_add, ex_add]; push_cast; linear_combination h
  have hn := congrArg norm e
  have n1 (a : ℝ) : ‖ex a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  rw [norm_mul, norm_mul, n1, n1, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (by positivity)] at hn
  rw [← hn] at e
  obtain ⟨n, hn⟩ := ex_eq_ex (mul_left_cancel₀ (by exact_mod_cast h2.ne') e)
  refine ⟨-n, ?_, ?_⟩ <;> push_cast <;> linarith [hφ₁.1, hφ₁.2, hφ₂.1, hφ₂.2, hθ.1, hθ.2]

/-- Three pentagons which touch each other without overlap. The centres are in counterclockwise
order iff `s = true`. -/
structure IsTriple (s : Bool) (P : Fin 3 → Placed) : Prop where
  nonOverlap : Pairwise fun i j ↦ NonOverlap (P i) (P j)
  touch : Pairwise fun i j ↦ Touch (P i) (P j)
  orient : 0 < (if s then 1 else -1) * cross (P 0).center (P 1).center (P 2).center

/-- The arrows form a cycle `P 0 → P 1 → P 2 → P 0`. The pentagon `P i` points with its vertex `j i`
and is met on its edge `k i`. -/
def Cyclic (s : Bool) (P : Fin 3 → Placed) (j k : Fin 3 → Fin 5) (x α : Fin 3 → ℝ) : Prop :=
  ∀ i, InnerAt s (P i) (j i) (P (i + 1)) (k (i + 1)) (x i) (α i)

/-- The arrows are `P 0 → P 1`, `P 1 → P 2` and `P 0 → P 2`. -/
structure Acyclic (s : Bool) (P : Fin 3 → Placed) (j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5)
    (x α : Fin 3 → ℝ) : Prop where
  source_middle : InnerAt s (P 0) j₁ (P 1) k₁ (x 0) (α 0)
  middle_sink : InnerAt s (P 1) j₂ (P 2) k₂ (x 1) (α 1)
  source_sink : InnerAt (!s) (P 0) j₃ (P 2) k₃ (x 2) (α 2)

section Orientation

variable {s : Bool} {P : Fin 3 → Placed}

lemma IsTriple.comp (h : IsTriple s P) (g : Equiv.Perm (Fin 3)) {s' : Bool}
    (ho : 0 < (if s' then 1 else -1) *
      cross (P (g 0)).center (P (g 1)).center (P (g 2)).center) : IsTriple s' (P ∘ g) :=
  ⟨fun _ _ hij ↦ h.nonOverlap (g.injective.ne hij), fun _ _ hij ↦ h.touch (g.injective.ne hij), ho⟩

lemma IsTriple.orient_one_two_zero (h : IsTriple s P) :
    0 < (if s then 1 else -1) * cross (P 1).center (P 2).center (P 0).center := by
  rw [cross_rotate]; exact h.orient

lemma IsTriple.orient_two_zero_one (h : IsTriple s P) :
    0 < (if s then 1 else -1) * cross (P 2).center (P 0).center (P 1).center := by
  rw [← cross_rotate (P 2).center]; exact h.orient

lemma orient_not {a : ℝ} (h : 0 < (if s then 1 else -1) * a) :
    0 < (if !s then 1 else -1) * -a := by cases s <;> simpa using h

lemma IsTriple.orient_one_zero_two (h : IsTriple s P) :
    0 < (if !s then 1 else -1) * cross (P 1).center (P 0).center (P 2).center := by
  rw [cross_swap]; exact orient_not h.orient

lemma IsTriple.orient_two_one_zero (h : IsTriple s P) :
    0 < (if !s then 1 else -1) * cross (P 2).center (P 1).center (P 0).center := by
  rw [cross_swap]; exact orient_not h.orient_one_two_zero

lemma IsTriple.orient_zero_two_one (h : IsTriple s P) :
    0 < (if !s then 1 else -1) * cross (P 0).center (P 2).center (P 1).center := by
  rw [cross_swap]; exact orient_not h.orient_two_zero_one

end Orientation

lemma PointsInto.exists_innerAt {A B : Placed} {x α : ℝ} (h : PointsInto A B x α) (s : Bool) :
    ∃ j k x' α', InnerAt s A j B k x' α' := by
  obtain ⟨j, k, hp⟩ := pointsInto_iff_exists_pointsAt.1 h
  cases s
  · refine ⟨j, k, 2 * sigma - x, 2 * Real.pi / 5 - α, ?_⟩
    change PointsAt A j B k _ _
    rwa [sub_sub_cancel, sub_sub_cancel]
  · exact ⟨j, k, x, α, hp⟩

lemma exists_innerAt {A B : Placed} (h : NonOverlap A B) (ht : Touch A B) (s : Bool) :
    (∃ j k x α, InnerAt s A j B k x α) ∨ ∃ j k x α, InnerAt (!s) B j A k x α := by
  rcases exists_pointsInto h ht with ⟨x, α, hp⟩ | ⟨x, α, hp⟩
  · exact Or.inr (hp.exists_innerAt _)
  · exact Or.inl (hp.exists_innerAt _)

lemma cyclic_of {s : Bool} {P : Fin 3 → Placed} {j₀ j₁ j₂ k₀ k₁ k₂ : Fin 5}
    {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ} (h0 : InnerAt s (P 0) j₀ (P 1) k₁ x₀ a₀)
    (h1 : InnerAt s (P 1) j₁ (P 2) k₂ x₁ a₁) (h2 : InnerAt s (P 2) j₂ (P 0) k₀ x₂ a₂) :
    Cyclic s P ![j₀, j₁, j₂] ![k₀, k₁, k₂] ![x₀, x₁, x₂] ![a₀, a₁, a₂] := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma acyclic_of {s : Bool} {P : Fin 3 → Placed} {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5}
    {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ} (h0 : InnerAt s (P 0) j₁ (P 1) k₁ x₀ a₀)
    (h1 : InnerAt s (P 1) j₂ (P 2) k₂ x₁ a₁) (h2 : InnerAt (!s) (P 0) j₃ (P 2) k₃ x₂ a₂) :
    Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ ![x₀, x₁, x₂] ![a₀, a₁, a₂] := ⟨h0, h1, h2⟩

/-- Three pentagons in contact have a cyclic or an acyclic pattern of arrows, after a
permutation. -/
lemma IsTriple.exists_pattern {s : Bool} {P : Fin 3 → Placed} (h : IsTriple s P) :
    ∃ (g : Equiv.Perm (Fin 3)) (s' : Bool), IsTriple s' (P ∘ g) ∧
      ((∃ j k x α, Cyclic s' (P ∘ g) j k x α) ∨
        ∃ j₁ k₁ j₂ k₂ j₃ k₃ x α, Acyclic s' (P ∘ g) j₁ k₁ j₂ k₂ j₃ k₃ x α) := by
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have n20 : (2 : Fin 3) ≠ 0 := by decide
  rcases exists_innerAt (h.nonOverlap n01) (h.touch n01) s with
    ⟨_, _, _, _, a⟩ | ⟨_, _, _, _, a⟩ <;>
  rcases exists_innerAt (h.nonOverlap n12) (h.touch n12) s with
    ⟨_, _, _, _, b⟩ | ⟨_, _, _, _, b⟩ <;>
  rcases exists_innerAt (h.nonOverlap n20) (h.touch n20) s with
    ⟨_, _, _, _, c⟩ | ⟨_, _, _, _, c⟩
  · exact ⟨Equiv.refl _, s, h, Or.inl ⟨_, _, _, _, cyclic_of a b c⟩⟩
  · exact ⟨Equiv.refl _, s, h, Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of a b c⟩⟩
  · exact ⟨Equiv.addRight 2, s, h.comp _ h.orient_two_zero_one,
      Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of c a b⟩⟩
  · rw [← Bool.not_not s] at a
    exact ⟨Equiv.subLeft 0, !s, h.comp _ h.orient_zero_two_one,
      Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of c b a⟩⟩
  · exact ⟨Equiv.addRight 1, s, h.comp _ h.orient_one_two_zero,
      Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of b c a⟩⟩
  · rw [← Bool.not_not s] at b
    exact ⟨Equiv.subLeft 1, !s, h.comp _ h.orient_one_zero_two,
      Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of a c b⟩⟩
  · rw [← Bool.not_not s] at c
    exact ⟨Equiv.subLeft 2, !s, h.comp _ h.orient_two_one_zero,
      Or.inr ⟨_, _, _, _, _, _, _, _, acyclic_of b a c⟩⟩
  · exact ⟨Equiv.subLeft 0, !s, h.comp _ h.orient_zero_two_one,
      Or.inl ⟨_, _, _, _, cyclic_of c b a⟩⟩

/-! ### Which patterns are possible

The sides of the triangle of centres are between `2κ` and `2`, so its angles are between `47°` and
`77°`. The contact on a pentagon is at most `36°` away from the direction of the other centre. This
leaves few possibilities for the vertices and edges in contact. -/

section Patterns

variable {s : Bool} {P : Fin 3 → Placed} {x α : Fin 3 → ℝ}

lemma cross_conjIf (s : Bool) (a b c : ℂ) : cross (conjIf s a) (conjIf s b) (conjIf s c) =
    (if s then 1 else -1) * cross a b c := by
  cases s <;> simp [conjIf, cross]; ring

lemma dist_conjIf (s : Bool) (a b : ℂ) : dist (conjIf s a) (conjIf s b) = dist a b := by
  cases s
  · exact Complex.dist_conj_conj a b
  · rfl

lemma dist_le_two_of_touch {P Q : Placed} (h : Touch P Q) : dist P.center Q.center ≤ 2 := by
  by_contra! hc
  obtain ⟨z, h1, h2⟩ := h
  exact Set.disjoint_left.1 (Placed.disjoint_of_two_lt hc) h1 h2

/-- The angle of the triangle of centres at `P i`. -/
lemma IsTriple.exists_angle (h : IsTriple s P) (i : Fin 3) : ∃ t θ : ℝ, 0 < t ∧
    θ ∈ Ioo (Real.pi / 5) (Real.pi / 2) ∧
    conjIf s (P (i + 2)).center - conjIf s (P i).center =
      t * ((conjIf s (P (i + 1)).center - conjIf s (P i).center) * ex θ) := by
  have n1 : i ≠ i + 1 := by revert i; decide
  have n2 : i ≠ i + 2 := by revert i; decide
  have n3 : i + 1 ≠ i + 2 := by revert i; decide
  refine PentagonPacking.exists_angle ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cross_conjIf]
    have h0 := h.orient
    fin_cases i
    · exact h0
    · change 0 < _ * cross (P 1).center (P 2).center (P 0).center
      rwa [cross_rotate]
    · change 0 < _ * cross (P 2).center (P 0).center (P 1).center
      rwa [← cross_rotate (P 2).center]
  all_goals rw [dist_conjIf]
  · exact Placed.two_kappa_le_dist (h.nonOverlap n1)
  · exact dist_le_two_of_touch (h.touch n1)
  · exact Placed.two_kappa_le_dist (h.nonOverlap n2)
  · exact dist_le_two_of_touch (h.touch n2)
  · exact Placed.two_kappa_le_dist (h.nonOverlap n3)
  · exact dist_le_two_of_touch (h.touch n3)

lemma steps_of_corner {m : Fin 5} {n : ℤ}
    (h1 : -(Real.pi / 5) < 2 * Real.pi / 5 * (m : ℕ) + n * (2 * Real.pi))
    (h2 : 2 * Real.pi / 5 * (m : ℕ) + n * (2 * Real.pi) < 9 * Real.pi / 10) :
    m = 0 ∨ m = 1 ∨ m = 2 := by
  have hpi := Real.pi_pos
  have a1 : (-2 : ℝ) < 4 * (m : ℕ) + 20 * n := by
    refine lt_of_mul_lt_mul_right (a := Real.pi / 10) ?_ (by positivity); linarith
  have a2 : (4 * (m : ℕ) + 20 * n : ℝ) < 9 := by
    refine lt_of_mul_lt_mul_right (a := Real.pi / 10) ?_ (by positivity); linarith
  have b1 : (-2 : ℤ) < 4 * (m : ℕ) + 20 * n := by exact_mod_cast a1
  have b2 : (4 * (m : ℕ) + 20 * n : ℤ) < 9 := by exact_mod_cast a2
  have hm := m.isLt
  have : (m : ℕ) = 0 ∨ (m : ℕ) = 1 ∨ (m : ℕ) = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

lemma steps_of_corner_pi {m : Fin 5} {n : ℤ}
    (h1 : -(Real.pi / 5) < 2 * Real.pi / 5 * (m : ℕ) + Real.pi + n * (2 * Real.pi))
    (h2 : 2 * Real.pi / 5 * (m : ℕ) + Real.pi + n * (2 * Real.pi) < 9 * Real.pi / 10) :
    m = 3 ∨ m = 4 := by
  have hpi := Real.pi_pos
  have a1 : (-2 : ℝ) < 4 * (m : ℕ) + 10 + 20 * n := by
    refine lt_of_mul_lt_mul_right (a := Real.pi / 10) ?_ (by positivity); linarith
  have a2 : (4 * (m : ℕ) + 10 + 20 * n : ℝ) < 9 := by
    refine lt_of_mul_lt_mul_right (a := Real.pi / 10) ?_ (by positivity); linarith
  have b1 : (-2 : ℤ) < 4 * (m : ℕ) + 10 + 20 * n := by exact_mod_cast a1
  have b2 : (4 * (m : ℕ) + 10 + 20 * n : ℤ) < 9 := by exact_mod_cast a2
  have hm := m.isLt
  have : (m : ℕ) = 3 ∨ (m : ℕ) = 4 := by omega
  rcases this with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- A pentagon `B` which is met by `A` and points into `C`. -/
lemma steps_middle {A B C : Placed} {j₁ k₁ j₂ k₂ : Fin 5} {x₁ α₁ x₂ α₂ t θ : ℝ}
    (hA : InnerAt s A j₁ B k₁ x₁ α₁) (hC : InnerAt s B j₂ C k₂ x₂ α₂) (ht : 0 < t)
    (hθ : θ ∈ Ioo (Real.pi / 5) (Real.pi / 2))
    (h : conjIf s A.center - conjIf s B.center =
      t * ((conjIf s C.center - conjIf s B.center) * ex θ)) :
    steps s j₂ k₁ = 3 ∨ steps s j₂ k₁ = 4 := by
  obtain ⟨z, hz, ez⟩ := hC.exists_pointer
  obtain ⟨w, hw, ew⟩ := hA.exists_receptor
  obtain ⟨n, h1, h2⟩ := exists_corner
    (β := 2 * Real.pi / 5 * (steps s j₂ k₁ : ℕ) + Real.pi) (frame_ne_zero s B j₂) hz hw ez
    (by rw [ew, frame_steps s B j₂ k₁, ex_add _ Real.pi, ex_pi]; ring) ht hθ h
  exact steps_of_corner_pi h1 h2

/-- In a cycle, the receptor edge of each pentagon contains its pointer vertex (`3`), or there is
one inner vertex between them (`4`). -/
lemma Cyclic.steps_eq {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α)
    (i : Fin 3) : steps s (j i) (k i) = 3 ∨ steps s (j i) (k i) = 4 := by
  obtain ⟨t, θ, ht, hθ, e⟩ := h.exists_angle i
  have h2 := hc (i + 2)
  have e3 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  rw [e3] at h2
  exact steps_middle h2 (hc i) ht hθ e

/-- Without a cycle: the steps between the pointer vertices of the source, the same condition as in
a cycle for the middle pentagon, and the steps between the receptor edges of the sink. -/
lemma Acyclic.steps_eq {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5} (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) :
    steps s j₁ j₃ ∈ ({0, 1, 2} : Set (Fin 5)) ∧ steps s j₂ k₁ ∈ ({3, 4} : Set (Fin 5)) ∧
      steps s k₃ k₂ ∈ ({0, 1, 2} : Set (Fin 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, θ, ht, hθ, e⟩ := h.exists_angle 0
    obtain ⟨z, hz, ez⟩ := ha.source_middle.exists_pointer
    obtain ⟨w, hw, ew⟩ := ha.source_sink.exists_pointer_not
    obtain ⟨n, h1, h2⟩ := exists_corner (frame_ne_zero s (P 0) j₁) hz hw ez
      (ew.trans (by rw [frame_steps s (P 0) j₁ j₃])) ht hθ e
    exact steps_of_corner h1 h2
  · obtain ⟨t, θ, ht, hθ, e⟩ := h.exists_angle 1
    exact steps_middle ha.source_middle ha.middle_sink ht hθ e
  · obtain ⟨t, θ, ht, hθ, e⟩ := h.exists_angle 2
    obtain ⟨z, hz, ez⟩ := ha.source_sink.exists_receptor_not
    obtain ⟨w, hw, ew⟩ := ha.middle_sink.exists_receptor
    obtain ⟨n, h1, h2⟩ := exists_corner (neg_ne_zero.2 (frame_ne_zero s (P 2) k₃)) hz hw
      (ez.trans (by ring)) (ew.trans (by rw [frame_steps s (P 2) k₃ k₂]; ring)) ht hθ e
    exact steps_of_corner h1 h2

/-- The frame of a pentagon which is met by `P` and points on. -/
lemma InnerAt.frame_next {A B : Placed} {j k j' : Fin 5} {x α : ℝ} (h : InnerAt s A j B k x α)
    {m : ℕ} (hm : (steps s j' k : ℕ) = m) :
    frame s B j' = frame s A j * ex (α - Real.pi / 5 - 2 * Real.pi / 5 * m) := by
  have h1 := frame_steps s B j' k
  rw [(innerAt_iff.1 h).2.2.2, hm] at h1
  have e : ex (2 * Real.pi / 5 * m) * ex (-(2 * Real.pi / 5 * m)) = 1 := by
    rw [← ex_add, add_neg_cancel, ex_zero]
  rw [sub_eq_add_neg _ (2 * Real.pi / 5 * (m : ℝ)), ex_add]
  linear_combination -(ex (-(2 * Real.pi / 5 * m))) * h1 - frame s B j' * e

lemma eq_of_frame {u : ℂ} (hu : u ≠ 0) {a b : ℝ} (h : u * ex a = u * ex b) :
    ∃ n : ℤ, a = b + n * (2 * Real.pi) := ex_eq_ex (mul_left_cancel₀ hu h)

/-- The sum of the angles in a cycle, where `n i` is the number of inner vertices of `P i`. -/
lemma Cyclic.angle_sum {j k : Fin 3 → Fin 5} {n : Fin 3 → ℕ} (_h : IsTriple s P)
    (hc : Cyclic s P j k x α) (hn : ∀ i, (steps s (j i) (k i) : ℕ) = 3 + n i) :
    α 0 + α 1 + α 2 = (2 * (n 0 + n 1 + n 2 : ℕ) + 1) * (Real.pi / 5) := by
  have hpi := Real.pi_pos
  have c0 : InnerAt s (P 0) (j 0) (P 1) (k 1) _ _ := hc 0
  have c1 : InnerAt s (P 1) (j 1) (P 2) (k 2) _ _ := hc 1
  have c2 : InnerAt s (P 2) (j 2) (P 0) (k 0) _ _ := hc 2
  have b (i : Fin 3) : α i ∈ Icc 0 (2 * Real.pi / 5) := (innerAt_iff.1 (hc i)).2.1
  have e : frame s (P 0) (j 0) * ex 0 = frame s (P 0) (j 0) *
      ex ((α 0 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n 1 : ℕ)) +
        (α 1 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n 2 : ℕ)) +
        (α 2 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n 0 : ℕ))) := by
    rw [ex_zero, mul_one, ex_add, ex_add, ← mul_assoc, ← mul_assoc, ← c0.frame_next (hn 1),
      ← c1.frame_next (hn 2), ← c2.frame_next (hn 0)]
  obtain ⟨N, hN⟩ := eq_of_frame (frame_ne_zero s _ _) e
  have l0 := (steps s (j 0) (k 0)).isLt
  have l1 := (steps s (j 1) (k 1)).isLt
  have l2 := (steps s (j 2) (k 2)).isLt
  rw [hn] at l0 l1 l2
  push_cast at hN ⊢
  have a1 : (0 : ℝ) ≤ 21 + 2 * (n 0 + n 1 + n 2) - 10 * N := by
    refine le_of_mul_le_mul_right (a := Real.pi / 5) ?_ (by positivity)
    linarith [(b 0).1, (b 1).1, (b 2).1]
  have a2 : (21 + 2 * (n 0 + n 1 + n 2) - 10 * N : ℝ) ≤ 6 := by
    refine le_of_mul_le_mul_right (a := Real.pi / 5) ?_ (by positivity)
    linarith [(b 0).2, (b 1).2, (b 2).2]
  have b1 : (0 : ℤ) ≤ 21 + 2 * (n 0 + n 1 + n 2) - 10 * N := by exact_mod_cast a1
  have b2 : (21 + 2 * (n 0 + n 1 + n 2) - 10 * N : ℤ) ≤ 6 := by exact_mod_cast a2
  have : N = 2 := by omega
  rw [this] at hN; push_cast at hN; linarith

/-- The sum of the angles without a cycle. -/
lemma Acyclic.angle_sum {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5} {m n l : ℕ} (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : (steps s j₁ j₃ : ℕ) = m)
    (hn : (steps s j₂ k₁ : ℕ) = 3 + n) (hl : (steps s k₃ k₂ : ℕ) = l) :
    α 0 + α 1 + α 2 = (2 * (m + n + l : ℕ) - 1) * (Real.pi / 5) := by
  have hpi := Real.pi_pos
  obtain ⟨s1, -, s3⟩ := ha.steps_eq h
  have hm2 : m ≤ 2 := by rw [← hm]; rcases s1 with e | e | e <;> rw [e] <;> decide
  have hl2 : l ≤ 2 := by rw [← hl]; rcases s3 with e | e | e <;> rw [e] <;> decide
  have l1 := (steps s j₂ k₁).isLt
  rw [hn] at l1
  obtain ⟨-, b0, -, -⟩ := innerAt_iff.1 ha.source_middle
  obtain ⟨-, b1, -, d1⟩ := innerAt_iff.1 ha.middle_sink
  obtain ⟨-, b2, -, d2⟩ := innerAt_not_iff.1 ha.source_sink
  have e : frame s (P 0) j₁ * ex ((α 0 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n : ℕ)) +
      (α 1 - Real.pi / 5)) = frame s (P 0) j₁ *
      ex (2 * Real.pi / 5 * m + (Real.pi / 5 - α 2) + 2 * Real.pi / 5 * l) := by
    rw [ex_add, ex_add, ex_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ha.source_middle.frame_next hn, ← d1, ← hm, ← frame_steps, ← d2, ← hl, ← frame_steps]
  obtain ⟨N, hN⟩ := eq_of_frame (frame_ne_zero s _ _) e
  push_cast at hN ⊢
  have a1 : (0 : ℝ) ≤ 9 + 2 * (m + n + l) + 10 * N := by
    refine le_of_mul_le_mul_right (a := Real.pi / 5) ?_ (by positivity)
    linarith [b0.1, b1.1, b2.1]
  have a2 : (9 + 2 * (m + n + l) + 10 * N : ℝ) ≤ 6 := by
    refine le_of_mul_le_mul_right (a := Real.pi / 5) ?_ (by positivity)
    linarith [b0.2, b1.2, b2.2]
  have c1 : (0 : ℤ) ≤ 9 + 2 * (m + n + l) + 10 * N := by exact_mod_cast a1
  have c2 : (9 + 2 * (m + n + l) + 10 * N : ℤ) ≤ 6 := by exact_mod_cast a2
  have : N = -1 := by omega
  rw [this] at hN; push_cast at hN; linarith

/-! ### The inner polygon is closed -/

/-- The sum of the vectors between the centres is zero. We take the component in one direction. -/
lemma re_mul_contactCenter (β φ x α : ℝ) : (ex β * contactCenter x α * ex φ).re =
    Real.cos (φ + β) + Real.cos (φ + β + α - 2 * Real.pi / 5) -
      x * Real.sin (φ + β + α - Real.pi / 5) := by
  have e : ex β * contactCenter x α * ex φ = ex (φ + β) + ex (φ + β + α - 2 * Real.pi / 5) +
      x * (I * ex (φ + β + α - Real.pi / 5)) := by
    rw [contactCenter_eq, show φ + β + α - 2 * Real.pi / 5 = φ + β + (α - 2 * Real.pi / 5) by ring,
      show φ + β + α - Real.pi / 5 = φ + β + (α - Real.pi / 5) by ring, ex_add (φ + β),
      ex_add (φ + β), ex_add]
    ring
  rw [e]; simp only [add_re, ex_re, re_ofReal_mul, I_mul_re, ex_im]; ring

lemma re_mul_conj_contactCenter (β φ x α : ℝ) :
    (ex β * starRingEnd ℂ (contactCenter x α) * ex φ).re =
    Real.cos (φ + β) + Real.cos (φ + β + 2 * Real.pi / 5 - α) +
      x * Real.sin (φ + β + Real.pi / 5 - α) := by
  have e : ex β * starRingEnd ℂ (contactCenter x α) * ex φ =
      starRingEnd ℂ (ex (-β) * contactCenter x α * ex (-φ)) := by
    simp only [map_mul, conj_ex, neg_neg]
  rw [e, conj_re, re_mul_contactCenter, show -φ + -β = -(φ + β) by ring, Real.cos_neg,
    show -(φ + β) + α - 2 * Real.pi / 5 = -(φ + β + 2 * Real.pi / 5 - α) by ring, Real.cos_neg,
    show -(φ + β) + α - Real.pi / 5 = -(φ + β + Real.pi / 5 - α) by ring, Real.sin_neg]
  ring

/-- `2σ` is the length of an edge. -/
lemma cos_sub_cos_step (t : ℝ) : Real.cos t - Real.cos (t + 2 * Real.pi / 5) =
    2 * sigma * Real.sin (t + Real.pi / 5) := by
  have hs : Real.sin (Real.pi / 5) = sigma := rfl
  have a1 := Real.cos_sub (t + Real.pi / 5) (Real.pi / 5)
  have a2 := Real.cos_add (t + Real.pi / 5) (Real.pi / 5)
  rw [add_sub_cancel_right, hs] at a1
  rw [show t + Real.pi / 5 + Real.pi / 5 = t + 2 * Real.pi / 5 by ring, hs] at a2
  linear_combination a1 - a2

/-- The contribution of a pentagon with `n` inner vertices. -/
lemma cos_corner (t : ℝ) {n : ℕ} (hn : n ≤ 1) :
    Real.cos (t - Real.pi / 5) + Real.cos (t - 2 * Real.pi / 5 * (3 + n : ℕ)) =
      -(2 * sigma * (n * Real.sin (t - 2 * Real.pi / 5))) := by
  interval_cases n
  · rw [show t - 2 * Real.pi / 5 * ((3 + 0 : ℕ) : ℝ) = t - Real.pi / 5 - Real.pi by
      push_cast; ring, Real.cos_sub_pi]
    simp
  · have h := cos_sub_cos_step (t - 3 * Real.pi / 5)
    rw [show t - 2 * Real.pi / 5 * ((3 + 1 : ℕ) : ℝ) = t - 3 * Real.pi / 5 - Real.pi by
      push_cast; ring, Real.cos_sub_pi]
    rw [show t - 3 * Real.pi / 5 + 2 * Real.pi / 5 = t - Real.pi / 5 by ring,
      show t - 3 * Real.pi / 5 + Real.pi / 5 = t - 2 * Real.pi / 5 by ring] at h
    push_cast; linear_combination -h

/-- The closed inner polygon in a cycle, projected to an arbitrary direction. -/
lemma Cyclic.proj {j k : Fin 3 → Fin 5} {n : Fin 3 → ℕ} (h : IsTriple s P)
    (hc : Cyclic s P j k x α) (hn : ∀ i, (steps s (j i) (k i) : ℕ) = 3 + n i) (φ t₁ t₂ : ℝ)
    (h1 : t₁ = φ + α 1 + 3 * Real.pi / 5 - 2 * Real.pi / 5 * n 1)
    (h2 : t₂ = t₁ + α 2 + 3 * Real.pi / 5 - 2 * Real.pi / 5 * n 2) :
    x 0 * Real.sin φ + x 1 * Real.sin t₁ + x 2 * Real.sin t₂ +
      2 * sigma * (n 1 * Real.sin (φ - 2 * Real.pi / 5) + n 2 * Real.sin (t₁ - 2 * Real.pi / 5) +
        n 0 * Real.sin (t₂ - 2 * Real.pi / 5)) = 0 := by
  have hs := hc.angle_sum h hn
  have c0 : InnerAt s (P 0) (j 0) (P 1) (k 1) _ _ := hc 0
  have c1 : InnerAt s (P 1) (j 1) (P 2) (k 2) _ _ := hc 1
  have c2 : InnerAt s (P 2) (j 2) (P 0) (k 0) _ _ := hc 2
  have hn1 (i : Fin 3) : n i ≤ 1 := by have := (steps s (j i) (k i)).isLt; rw [hn] at this; omega
  have f1 := c0.frame_next (hn 1)
  have f2 := c1.frame_next (hn 2)
  obtain ⟨-, -, e0, -⟩ := innerAt_iff.1 c0
  obtain ⟨-, -, e1, -⟩ := innerAt_iff.1 c1
  obtain ⟨-, -, e2, -⟩ := innerAt_iff.1 c2
  have hu := frame_ne_zero s (P 0) (j 0)
  set u := frame s (P 0) (j 0)
  rw [f1, mul_assoc] at f2
  rw [← ex_add] at f2
  rw [f1] at e1
  rw [f2] at e2
  set β₁ := α 0 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n 1 : ℕ) with hβ₁
  set β₂ := β₁ + (α 1 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n 2 : ℕ)) with hβ₂
  have key : ex 0 * contactCenter (x 0) (α 0) + ex β₁ * contactCenter (x 1) (α 1) +
      ex β₂ * contactCenter (x 2) (α 2) = 0 := by
    refine mul_left_cancel₀ hu ?_
    rw [ex_zero]; linear_combination -e0 - e1 - e2
  set ψ := φ + Real.pi / 5 - α 0 with hψ
  have r := congrArg (fun z ↦ (z * ex ψ).re) key
  simp only [add_mul, add_re, re_mul_contactCenter, zero_mul, zero_re] at r
  have k1 := cos_corner φ (hn1 1)
  have k2 := cos_corner t₁ (hn1 2)
  have k0 := cos_corner t₂ (hn1 0)
  push_cast at hβ₁ hβ₂ hs k0 k1 k2
  have tp (y : ℝ) (z : ℤ) : Real.cos (y + z * (2 * Real.pi)) = Real.cos y :=
    Real.cos_add_int_mul_two_pi y z
  have ts (y : ℝ) (z : ℤ) : Real.sin (y + z * (2 * Real.pi)) = Real.sin y :=
    Real.sin_add_int_mul_two_pi y z
  rw [show ψ + 0 + α 0 - 2 * Real.pi / 5 = φ - Real.pi / 5 by linarith,
    show ψ + 0 + α 0 - Real.pi / 5 = φ by linarith,
    show ψ + β₁ + α 1 - 2 * Real.pi / 5 = t₁ - Real.pi / 5 + (-1 : ℤ) * (2 * Real.pi) by
      push_cast; linarith, tp,
    show ψ + β₁ + α 1 - Real.pi / 5 = t₁ + (-1 : ℤ) * (2 * Real.pi) by push_cast; linarith, ts,
    show ψ + β₂ + α 2 - 2 * Real.pi / 5 = t₂ - Real.pi / 5 + (-2 : ℤ) * (2 * Real.pi) by
      push_cast; linarith, tp,
    show ψ + β₂ + α 2 - Real.pi / 5 = t₂ + (-2 : ℤ) * (2 * Real.pi) by push_cast; linarith, ts,
    show ψ + β₁ = φ - 2 * Real.pi / 5 * (3 + n 1) by linarith,
    show ψ + β₂ = t₁ - 2 * Real.pi / 5 * (3 + n 2) + (-1 : ℤ) * (2 * Real.pi) by
      push_cast; linarith, tp,
    show ψ + 0 = t₂ - 2 * Real.pi / 5 * (3 + n 0) by linarith] at r
  linear_combination -r + k0 + k1 + k2

/-- The closed inner polygon without a cycle, projected to an arbitrary direction. -/
lemma Acyclic.proj {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5} {m n l : ℕ} (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : (steps s j₁ j₃ : ℕ) = m)
    (hn : (steps s j₂ k₁ : ℕ) = 3 + n) (hl : (steps s k₃ k₂ : ℕ) = l) (φ t₁ t₂ y : ℝ)
    (h1 : t₁ = φ + α 1 + 3 * Real.pi / 5 - 2 * Real.pi / 5 * n)
    (h2 : t₂ = t₁ - 2 * Real.pi / 5 * l) (h3 : y = φ + Real.pi / 5 - α 0) :
    x 0 * Real.sin φ + x 1 * Real.sin t₁ + x 2 * Real.sin t₂ +
      2 * sigma * (n * Real.sin (φ - 2 * Real.pi / 5)) =
      (Real.cos (t₁ - Real.pi / 5) - Real.cos (t₂ + Real.pi / 5)) +
        (Real.cos y - Real.cos (y + 2 * Real.pi / 5 * m)) := by
  have hs := ha.angle_sum h hm hn hl
  have hn1 : n ≤ 1 := by have := (steps s j₂ k₁).isLt; rw [hn] at this; omega
  have f1 := ha.source_middle.frame_next hn
  have f3 := frame_steps s (P 0) j₁ j₃
  obtain ⟨-, -, e0, -⟩ := innerAt_iff.1 ha.source_middle
  obtain ⟨-, -, e1, -⟩ := innerAt_iff.1 ha.middle_sink
  obtain ⟨-, -, e2, -⟩ := innerAt_not_iff.1 ha.source_sink
  have hu := frame_ne_zero s (P 0) j₁
  rw [f1] at e1
  rw [f3, hm] at e2
  set β₁ := α 0 - Real.pi / 5 - 2 * Real.pi / 5 * (3 + n : ℕ) with hβ₁
  have key : ex 0 * contactCenter (x 0) (α 0) + ex β₁ * contactCenter (x 1) (α 1) =
      ex (2 * Real.pi / 5 * m) * starRingEnd ℂ (contactCenter (x 2) (α 2)) := by
    refine mul_left_cancel₀ hu ?_
    rw [ex_zero]; linear_combination -e0 - e1 + e2
  have r := congrArg (fun z ↦ (z * ex y).re) key
  simp only [add_mul, add_re, re_mul_contactCenter, re_mul_conj_contactCenter] at r
  have k1 := cos_corner φ hn1
  push_cast at hβ₁ hs k1
  have tp (y : ℝ) (z : ℤ) : Real.cos (y + z * (2 * Real.pi)) = Real.cos y :=
    Real.cos_add_int_mul_two_pi y z
  have ts (y : ℝ) (z : ℤ) : Real.sin (y + z * (2 * Real.pi)) = Real.sin y :=
    Real.sin_add_int_mul_two_pi y z
  rw [show y + 0 + α 0 - 2 * Real.pi / 5 = φ - Real.pi / 5 by linarith,
    show y + 0 + α 0 - Real.pi / 5 = φ by linarith,
    show y + β₁ + α 1 - 2 * Real.pi / 5 = t₁ - Real.pi / 5 + (-1 : ℤ) * (2 * Real.pi) by
      push_cast; linarith, tp,
    show y + β₁ + α 1 - Real.pi / 5 = t₁ + (-1 : ℤ) * (2 * Real.pi) by push_cast; linarith, ts,
    show y + β₁ = φ - 2 * Real.pi / 5 * (3 + n) by linarith,
    show y + 2 * Real.pi / 5 * m + 2 * Real.pi / 5 - α 2 = t₂ + Real.pi / 5 by linarith,
    show y + 2 * Real.pi / 5 * m + Real.pi / 5 - α 2 = t₂ by linarith, add_zero] at r
  linear_combination -r + k1

/-! ### The patterns of the five types

In each case the inner polygon is closed, which gives two linear equations for the lengths. -/

lemma InnerAt.inner {A B : Placed} {j k : Fin 5} {x α : ℝ} (h : InnerAt s A j B k x α) :
    InnerContact s A B x α := by
  cases s
  · exact pointsInto_iff_exists_pointsAt.2 ⟨j, k, h⟩
  · exact pointsInto_iff_exists_pointsAt.2 ⟨j, k, h⟩

/-- Ptolemy's identity for four angles with the sum `π`. -/
lemma sin_ptolemy {a b c d : ℝ} (h : a + b + c + d = Real.pi) :
    Real.sin a * Real.sin c + Real.sin b * Real.sin d = Real.sin (a + b) * Real.sin (b + c) := by
  rw [show d = Real.pi - (a + b + c) by linarith, Real.sin_pi_sub, Real.sin_add (a + b),
    Real.sin_add a, Real.sin_add b, Real.cos_add a]
  linear_combination -(Real.sin a * Real.sin c) * Real.sin_sq_add_cos_sq b

lemma sin_eq_of_add {a b : ℝ} (h : a + b = Real.pi) : Real.sin a = Real.sin b := by
  rw [← Real.sin_pi_sub]; congr 1; linarith

lemma Cyclic.has_pinwheel {j k : Fin 3 → Fin 5} (h : IsTriple (!s) P) (hc : Cyclic (!s) P j k x α)
    (hs : ∀ i, steps (!s) (j i) (k i) = 3) :
    ContactType.pinwheel.Has s (P 2) (P 1) (P 0) (α 0) (α 2) (x 1) := by
  have hpi := Real.pi_pos
  have hn : ∀ i, (steps (!s) (j i) (k i) : ℕ) = 3 + (fun _ ↦ 0 : Fin 3 → ℕ) i := fun i ↦ by
    rw [hs i]; rfl
  have sum := hc.angle_sum h hn
  push_cast at sum
  have b0 := (innerAt_iff.1 (hc 0)).2.1
  have b1 := (innerAt_iff.1 (hc 1)).2.1
  have b2 := (innerAt_iff.1 (hc 2)).2.1
  have hγ : Real.pi / 5 - (α 0 + α 2) = α 1 := by linarith
  set a := 2 * Real.pi / 5 - α 0 with ha
  set b := 2 * Real.pi / 5 - α 2 with hb
  set c := 2 * Real.pi / 5 - α 1 with hc'
  have hsa : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [b1.1, b2.1]) (by linarith [b0.1])
  have p1 := hc.proj h hn (Real.pi - a) (Real.pi + b) (2 * Real.pi)
    (by push_cast; linarith) (by push_cast; linarith)
  have p2 := hc.proj h hn 0 (Real.pi - c) (Real.pi + a)
    (by push_cast; linarith) (by push_cast; linarith)
  simp only [Real.sin_pi_sub, Real.sin_two_pi, add_comm Real.pi, Real.sin_add_pi, Real.sin_zero,
    Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add] at p1 p2
  have e0 : x 1 * (Real.sin b / Real.sin a) = x 0 := by field_simp; linarith
  have e2 : x 1 * (Real.sin c / Real.sin a) = x 2 := by field_simp; linarith
  have g : ContactType.pinwheel.gamma (α 0) (α 2) = α 1 := hγ
  have l : ContactType.pinwheel.lengths (α 0) (α 2) (x 1) = ![x 0, x 2, x 1] := by
    simp only [ContactType.lengths, g]; rw [← ha, ← hb, ← hc', e0, e2]
  simp only [ContactType.Has, l, g]
  exact ⟨(hc 0).inner, (hc 2).inner, (hc 1).inner⟩

lemma Cyclic.has_pinT {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α)
    (h0 : steps s (j 0) (k 0) = 3) (h1 : steps s (j 1) (k 1) = 4)
    (h2 : steps s (j 2) (k 2) = 4) :
    ContactType.pinT.Has s (P 2) (P 0) (P 1) (α 0) (α 1) (x 0) := by
  have hpi := Real.pi_pos
  have hn : ∀ i, (steps s (j i) (k i) : ℕ) = 3 + (![0, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  have sum := hc.angle_sum h hn
  have b0 := (innerAt_iff.1 (hc 0)).2.1
  have b1 := (innerAt_iff.1 (hc 1)).2.1
  have b2 := (innerAt_iff.1 (hc 2)).2.1
  have p := hc.proj h hn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero,
    Nat.cast_one, zero_mul, add_zero, one_mul, mul_one] at sum p
  push_cast at sum
  have hγ : Real.pi - (α 0 + α 1) = α 2 := by linarith
  set q := 2 * Real.pi / 5 with hq
  set a := q - α 0 with ha
  set b := q - α 1 with hb
  set c := q - α 2 with hc'
  have s1 : 0 < Real.sin (q + a) := Real.sin_pos_of_pos_of_lt_pi (by linarith [b0.2])
    (by linarith [b0.1])
  have s2 : 0 < Real.sin (q + a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [b0.2, b1.2])
    (by linarith [b2.2])
  have p1 := p (Real.pi - a) (2 * Real.pi - (q + a + b)) (2 * Real.pi) (by linarith) (by linarith)
  have p2 := p (q + b - Real.pi) 0 (q + a + b) (by linarith) (by linarith)
  rw [show Real.pi - a - q = Real.pi - (q + a) by ring,
    show 2 * Real.pi - (q + a + b) - q = c + Real.pi by linarith] at p1
  rw [show q + b - Real.pi - q = b - Real.pi by ring, zero_sub] at p2
  simp only [Real.sin_pi_sub, Real.sin_two_pi_sub, Real.sin_two_pi, Real.sin_add_pi,
    Real.sin_sub_pi, Real.sin_neg, Real.sin_zero, mul_zero, add_zero] at p1 p2
  have pt := sin_ptolemy (a := a) (b := q) (c := b) (d := Real.pi - (q + a + b)) (by ring)
  rw [Real.sin_pi_sub, add_comm a q] at pt
  have e1 : ((2 * sigma + x 0 * (Real.sin a / Real.sin (q + a))) * Real.sin (q + a) -
      2 * sigma * Real.sin c) / Real.sin (q + a + b) = x 1 := by
    rw [div_eq_iff s2.ne', add_mul, mul_assoc (x 0), div_mul_cancel₀ _ s1.ne']; linarith
  have e2 : x 0 * (Real.sin q / Real.sin (q + a)) +
      ((2 * sigma + x 0 * (Real.sin a / Real.sin (q + a))) * Real.sin b + 2 * sigma * Real.sin q) /
        Real.sin (q + a + b) = x 2 := by
    field_simp
    linear_combination x 0 * pt - Real.sin (q + a) * p2
  have g : ContactType.pinT.gamma (α 0) (α 1) = α 2 := hγ
  have l : ContactType.pinT.lengths (α 0) (α 1) (x 0) = ![x 0, x 1, x 2] := by
    simp only [ContactType.lengths, g]; rw [← hq, ← ha, ← hb, ← hc', e1, e2]
  simp only [ContactType.Has, l, g]
  exact ⟨(hc 0).inner, (hc 1).inner, (hc 2).inner⟩

/-- `Acyclic.proj` for adjacent pointer vertices of the source. -/
lemma Acyclic.proj_one {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5} {n l : ℕ} (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : steps s j₁ j₃ = 1)
    (hn : (steps s j₂ k₁ : ℕ) = 3 + n) (hl : (steps s k₃ k₂ : ℕ) = l) (φ t₁ t₂ : ℝ)
    (h1 : t₁ = φ + α 1 + 3 * Real.pi / 5 - 2 * Real.pi / 5 * n)
    (h2 : t₂ = t₁ - 2 * Real.pi / 5 * l) :
    x 0 * Real.sin φ + x 1 * Real.sin t₁ + x 2 * Real.sin t₂ +
      2 * sigma * (n * Real.sin (φ - 2 * Real.pi / 5)) =
      (Real.cos (t₁ - Real.pi / 5) - Real.cos (t₂ + Real.pi / 5)) +
        2 * sigma * Real.sin (φ + (2 * Real.pi / 5 - α 0)) := by
  have p := ha.proj (m := 1) h (congrArg Fin.val hm) hn hl φ t₁ t₂ _ h1 h2 rfl
  rw [Nat.cast_one, mul_one, cos_sub_cos_step,
    show φ + Real.pi / 5 - α 0 + Real.pi / 5 = φ + (2 * Real.pi / 5 - α 0) by ring] at p
  exact p

variable {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5}

lemma Acyclic.has_lj (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 1) (hn : steps s j₂ k₁ = 3) (hl : steps s k₃ k₂ = 1) :
    ContactType.lj.Has s (P 2) (P 0) (P 1) (α 0) (α 1) (x 0) := by
  have hpi := Real.pi_pos
  have hn' : (steps s j₂ k₁ : ℕ) = 3 + 0 := congrArg Fin.val hn
  have hl' : (steps s k₃ k₂ : ℕ) = 1 := congrArg Fin.val hl
  have sum := ha.angle_sum (m := 1) h (congrArg Fin.val hm) hn' hl'
  have p := ha.proj_one h hm hn' hl'
  push_cast at sum p
  have b0 := (innerAt_iff.1 ha.source_middle).2.1
  have b1 := (innerAt_iff.1 ha.middle_sink).2.1
  have b2 := (innerAt_not_iff.1 ha.source_sink).2.1
  have hγ : 3 * Real.pi / 5 - (α 0 + α 1) = α 2 := by linarith
  set q := 2 * Real.pi / 5 with hq
  set a := q - α 0 with ha'
  set b := q - α 1 with hb
  set c := q - α 2 with hc
  have s1 : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [b2.1])
    (by linarith [b2.2])
  have s2 : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p1 := p b Real.pi (Real.pi - q) (by linarith) (by linarith)
  have p2 := p (q + b - Real.pi) q 0 (by linarith) (by linarith)
  rw [show Real.pi - Real.pi / 5 = Real.pi - q + Real.pi / 5 by linarith, sub_self,
    add_comm b a] at p1
  rw [show q - Real.pi / 5 = 0 + Real.pi / 5 by linarith, sub_self,
    show q + b - Real.pi + a = -c by linarith] at p2
  simp only [Real.sin_pi_sub, Real.sin_pi, Real.sin_sub_pi, Real.sin_neg, Real.sin_zero, mul_zero,
    zero_mul, add_zero, zero_add] at p1 p2
  have pt := sin_ptolemy (a := a) (b := b) (c := q) (d := c) (by linarith)
  rw [add_comm b q] at pt
  have e2 : (2 * sigma - x 0 * (Real.sin b / Real.sin (a + b))) *
      (Real.sin (a + b) / Real.sin q) = x 2 := by
    field_simp; linear_combination -p1
  have e1 : x 0 * (Real.sin a / Real.sin (a + b)) -
      (2 * sigma - x 0 * (Real.sin b / Real.sin (a + b))) * (Real.sin c / Real.sin q) = x 1 := by
    field_simp; linear_combination x 0 * pt - Real.sin (a + b) * p2
  have g : ContactType.lj.gamma (α 0) (α 1) = α 2 := hγ
  have l : ContactType.lj.lengths (α 0) (α 1) (x 0) = ![x 0, x 1, x 2] := by
    simp only [ContactType.lengths, g]; rw [← hq, ← ha', ← hb, ← hc, e1, e2]
  simp only [ContactType.Has, l, g]
  exact ⟨ha.source_middle.inner, ha.middle_sink.inner, ha.source_sink.inner⟩

lemma Acyclic.has_tj (h : IsTriple (!s) P) (ha : Acyclic (!s) P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps (!s) j₁ j₃ = 1) (hn : steps (!s) j₂ k₁ = 4) (hl : steps (!s) k₃ k₂ = 1) :
    ContactType.tj.Has s (P 1) (P 0) (P 2) (α 2) (α 1) (x 0) := by
  have hpi := Real.pi_pos
  have hn' : (steps (!s) j₂ k₁ : ℕ) = 3 + 1 := congrArg Fin.val hn
  have hl' : (steps (!s) k₃ k₂ : ℕ) = 1 := congrArg Fin.val hl
  have sum := ha.angle_sum (m := 1) h (congrArg Fin.val hm) hn' hl'
  have p := ha.proj_one h hm hn' hl'
  push_cast at sum p
  have b0 := (innerAt_iff.1 ha.source_middle).2.1
  have b1 := (innerAt_iff.1 ha.middle_sink).2.1
  have b2 := (innerAt_not_iff.1 ha.source_sink).2.1
  have hγ : Real.pi - (α 2 + α 1) = α 0 := by linarith
  set q := 2 * Real.pi / 5 with hq
  set a := q - α 2 with ha'
  set b := q - α 1 with hb
  set c := q - α 0 with hc
  have s1 : 0 < Real.sin (q + c) := Real.sin_pos_of_pos_of_lt_pi (by linarith [b0.2])
    (by linarith [b0.1])
  have s2 : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin (q + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [b1.2])
    (by linarith [b1.1])
  have p1 := p (-(c + a)) q 0 (by linarith) (by linarith)
  have p2 := p (q + b - Real.pi) 0 (-q) (by linarith) (by linarith)
  rw [show q - Real.pi / 5 = 0 + Real.pi / 5 by linarith, sub_self,
    show -(c + a) - q = q + b - Real.pi by linarith, show -(c + a) + c = -a by ring] at p1
  rw [show 0 - Real.pi / 5 = -q + Real.pi / 5 by linarith, sub_self,
    show q + b - Real.pi - q = b - Real.pi by ring,
    show q + b - Real.pi + c = -(q + a) by linarith] at p2
  simp only [Real.sin_sub_pi, Real.sin_neg, Real.sin_zero, mul_zero, add_zero, zero_add,
    one_mul] at p1 p2
  have pt1 := sin_ptolemy (a := c) (b := a) (c := q + b) (d := q) (by linarith)
  rw [sin_eq_of_add (a := a + (q + b)) (b := q + c) (by linarith)] at pt1
  have pt2 := sin_ptolemy (a := q + c) (b := a) (c := q) (d := b) (by linarith)
  rw [sin_eq_of_add (a := q + c + a) (b := q + b) (by linarith), add_comm a q] at pt2
  have pt3 := sin_ptolemy (a := q) (b := b) (c := q + a) (d := c) (by linarith)
  rw [sin_eq_of_add (a := b + (q + a)) (b := q + c) (by linarith)] at pt3
  set r := 2 * sigma - x 0 * (Real.sin q / Real.sin (q + c)) with hr
  have hr' : r * Real.sin (q + c) = 2 * sigma * Real.sin (q + c) - x 0 * Real.sin q := by
    rw [hr]; field_simp
  set t := 2 * sigma + x 0 * (Real.sin c / Real.sin (q + c)) -
    r * (Real.sin a / Real.sin (q + b)) with ht
  have ht' : t * (Real.sin (q + b) * Real.sin (q + c)) =
      2 * sigma * (Real.sin (q + b) * Real.sin (q + c)) + x 0 * Real.sin c * Real.sin (q + b) -
        r * Real.sin (q + c) * Real.sin a := by
    rw [ht]; field_simp
  have e1 : t * (Real.sin (q + b) / Real.sin q) = x 1 := by
    rw [← mul_div_assoc, div_eq_iff s2.ne']
    refine mul_right_cancel₀ s1.ne' ?_
    linear_combination ht' - Real.sin a * hr' - Real.sin (q + c) * p1 + x 0 * pt1
  have e0 : r * (Real.sin (q + c) / Real.sin (q + b)) - t * (Real.sin b / Real.sin q) = x 2 := by
    have key : r * Real.sin (q + c) * Real.sin (q + c) * Real.sin q -
        t * (Real.sin (q + b) * Real.sin (q + c)) * Real.sin b =
        x 2 * (Real.sin q * (Real.sin (q + b) * Real.sin (q + c))) := by
      linear_combination (Real.sin (q + c) * Real.sin q + Real.sin a * Real.sin b) * hr' -
        Real.sin b * ht' + (2 * sigma * Real.sin (q + c) - x 0 * Real.sin q) * pt2 -
        x 0 * Real.sin (q + b) * pt3 + Real.sin (q + b) * Real.sin (q + c) * p2
    refine mul_right_cancel₀ (mul_pos s2 (mul_pos s3 s1)).ne' ?_
    rw [← key]; field_simp
  have g : ContactType.tj.gamma (α 2) (α 1) = α 0 := hγ
  have l : ContactType.tj.lengths (α 2) (α 1) (x 0) = ![x 2, x 1, x 0] := by
    simp only [ContactType.lengths, g]; rw [← hq, ← ha', ← hb, ← hc, ← hr, ← ht, e1, e0]
  simp only [ContactType.Has, l, g]
  refine ⟨?_, ha.middle_sink.inner, ha.source_middle.inner⟩
  have h3 := ha.source_sink.inner
  rwa [Bool.not_not] at h3

lemma Acyclic.has_delta (h : IsTriple (!s) P) (ha : Acyclic (!s) P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps (!s) j₁ j₃ = 1) (hn : steps (!s) j₂ k₁ = 3) (hl : steps (!s) k₃ k₂ = 0) :
    ContactType.delta.Has s (P 1) (P 0) (P 2) (α 2) (α 1) (x 2) := by
  have hpi := Real.pi_pos
  have hn' : (steps (!s) j₂ k₁ : ℕ) = 3 + 0 := congrArg Fin.val hn
  have hl' : (steps (!s) k₃ k₂ : ℕ) = 0 := congrArg Fin.val hl
  have sum := ha.angle_sum (m := 1) h (congrArg Fin.val hm) hn' hl'
  have p := ha.proj_one h hm hn' hl'
  push_cast at sum p
  have b0 := (innerAt_iff.1 ha.source_middle).2.1
  have b1 := (innerAt_iff.1 ha.middle_sink).2.1
  have b2 := (innerAt_not_iff.1 ha.source_sink).2.1
  have hγ : Real.pi / 5 - (α 2 + α 1) = α 0 := by linarith
  set q := 2 * Real.pi / 5 with hq
  set a := q - α 2 with ha'
  set b := q - α 1 with hb
  set c := q - α 0 with hc
  have s1 : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [b0.1, b2.1])
    (by linarith [b1.1])
  have p1 := p b Real.pi Real.pi (by linarith) (by linarith)
  have p2 := p 0 (Real.pi - b) (Real.pi - b) (by linarith) (by linarith)
  have cs (t : ℝ) : Real.cos (t - Real.pi / 5) - Real.cos (t + Real.pi / 5) =
      2 * sigma * Real.sin t := by
    have := cos_sub_cos_step (t - Real.pi / 5)
    rwa [sub_add_cancel, show t - Real.pi / 5 + 2 * Real.pi / 5 = t + Real.pi / 5 by ring] at this
  rw [cs, sin_eq_of_add (a := b + c) (b := a) (by linarith)] at p1
  rw [cs, zero_add c] at p2
  simp only [Real.sin_pi_sub, Real.sin_pi, Real.sin_zero, mul_zero, zero_mul, add_zero,
    zero_add] at p1 p2
  have e2 : 2 * sigma * (Real.sin a / Real.sin b) = x 0 := by field_simp; linarith
  have e1 : 2 * sigma * (Real.sin c / Real.sin b) + 2 * sigma - x 2 = x 1 := by
    field_simp; linarith
  have g : ContactType.delta.gamma (α 2) (α 1) = α 0 := hγ
  have l : ContactType.delta.lengths (α 2) (α 1) (x 2) = ![x 2, x 1, x 0] := by
    simp only [ContactType.lengths, g]; rw [← hq, ← ha', ← hb, ← hc, e1, e2]
  simp only [ContactType.Has, l, g]
  refine ⟨?_, ha.middle_sink.inner, ha.source_middle.inner⟩
  have h3 := ha.source_sink.inner
  rwa [Bool.not_not] at h3

end Patterns

/-! ### The other patterns

Five other patterns occur. In each of them two pentagons meet in a common vertex, and the
configuration also has one of the five types. -/

lemma sin_le_sin_of_le_of_le {t u : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ u) (h3 : t + u ≤ Real.pi) :
    Real.sin t ≤ Real.sin u := by
  rcases le_total u (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h2
  · rw [← Real.sin_pi_sub u]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

/-- The bounds of the paper for the coordinates, with Lemma A.5 for the type pin-`T`. -/
lemma ContactType.Has.mem_domain {τ : ContactType} {s : Bool} {A B C : Placed} {α β x : ℝ}
    (h : τ.Has s A B C α β x) : (α, β, x) ∈ τ.domain := by
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  have hκ := kappa_pos
  obtain ⟨hl, ha, hb, hc⟩ := h.mem
  cases τ
  · have hx : x ∈ Icc 0 (2 * sigma) := hl 2
    exact ⟨ha.1, hb.1, by linarith [show 0 ≤ Real.pi / 5 - (α + β) from hc.1], hx⟩
  · have hx : x ∈ Icc 0 (2 * sigma) := hl 0
    have hc' : Real.pi - (α + β) ∈ Icc 0 (2 * Real.pi / 5) := hc
    have hx1 := (hl 1).1
    have hx2 := (hl 2).2
    simp only [ContactType.lengths, ContactType.gamma, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val] at hx1 hx2
    set q := 2 * Real.pi / 5 with hq
    set a := q - α with ha'
    set b := q - β with hb'
    set c := q - (Real.pi - (α + β)) with hc''
    have s1 : 0 < Real.sin (q + a) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.2])
      (by linarith [ha.1, hc'.2, hb.2])
    have s2 : 0 < Real.sin (q + a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.2, hb.2])
      (by linarith [hc'.2])
    have pt := sin_ptolemy (a := a) (b := q) (c := b) (d := Real.pi - (q + a + b)) (by ring)
    rw [Real.sin_pi_sub, add_comm a q] at pt
    have pt2 := sin_ptolemy (a := q) (b := b) (c := q + a) (d := c) (by linarith)
    rw [show b + (q + a) = q + a + b by ring] at pt2
    set X₁ := ((2 * sigma + x * (Real.sin a / Real.sin (q + a))) * Real.sin (q + a) -
      2 * sigma * Real.sin c) / Real.sin (q + a + b) with h1
    set X₂ := x * (Real.sin q / Real.sin (q + a)) +
      ((2 * sigma + x * (Real.sin a / Real.sin (q + a))) * Real.sin b + 2 * sigma * Real.sin q) /
        Real.sin (q + a + b) with h2
    have p1 : X₁ * Real.sin (q + a + b) =
        x * Real.sin a + 2 * sigma * Real.sin (q + a) - 2 * sigma * Real.sin c := by
      rw [h1]; field_simp; ring
    have p2 : X₂ * Real.sin (q + a + b) =
        x * Real.sin (q + b) + 2 * sigma * Real.sin b + 2 * sigma * Real.sin q := by
      refine mul_right_cancel₀ s1.ne' ?_
      rw [h2]; field_simp; linear_combination x * pt
    -- the relation in the proof of Lemma A.5
    have rel : x * Real.sin q + X₁ * Real.sin b + 2 * sigma * Real.sin (q + b) =
        X₂ * Real.sin (q + a) := by
      refine mul_right_cancel₀ s2.ne' ?_
      linear_combination Real.sin b * p1 - Real.sin (q + a) * p2 + x * pt - 2 * sigma * pt2
    have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hb.2])
      (by linarith [hb.1])
    have sq : Real.sin q ≤ Real.sin (q + b) := sin_le_sin_of_le_of_le (by linarith)
      (by linarith [hb.2]) (by linarith [hc'.2, ha.2])
    have hq' : Real.sin q = 2 * sigma * kappa := sin_two_pi_div_five'
    have b1 : X₂ * Real.sin (q + a) ≤ 2 * sigma * 1 :=
      mul_le_mul hx2 (Real.sin_le_one _) s1.le (by linarith)
    have b2 : x * (2 * sigma * kappa) + 2 * sigma * (2 * sigma * kappa) ≤ 2 * sigma * 1 := by
      rw [← hq']
      linarith [mul_nonneg hx1 sb, mul_le_mul_of_nonneg_left sq (by linarith : 0 ≤ 2 * sigma)]
    have b3 : (x + 2 * sigma) * kappa ≤ 1 := by
      refine le_of_mul_le_mul_left (a := 2 * sigma) ?_ (by linarith); linarith
    -- the bound `1/κ - 2σ ≈ 0.0604975` is close to `0.0605`
    have b4 : 0.809016 < kappa := kappa_bounds.1
    have b5 : kappa < 0.8090171 := by nlinarith [kappa_quadratic]
    have b6 : 1.17557 < 2 * sigma := by nlinarith [sigma_quadratic]
    have b7 : x + 2 * sigma ≤ 4 * kappa - 2 := by
      refine le_of_mul_le_mul_right (b3.trans_eq ?_) hκ
      linear_combination -kappa_quadratic
    refine ⟨⟨by linarith [hc'.2, hb.2], ha.2⟩, ⟨by linarith [hc'.2, ha.2], hb.2⟩,
      by linarith [hc'.2], hx.1, ?_⟩
    change x ≤ 0.0605
    linarith
  · have hx : x ∈ Icc 0 (2 * sigma) := hl 0
    have hc' : Real.pi / 5 - (α + β) ∈ Icc 0 (2 * Real.pi / 5) := hc
    have hx1 : 2 * sigma * (Real.sin (2 * Real.pi / 5 - (Real.pi / 5 - (α + β))) /
        Real.sin (2 * Real.pi / 5 - β)) + 2 * sigma - x ≤ 2 * sigma := (hl 1).2
    refine ⟨ha.1, hb.1, by linarith [hc'.1], ?_, hx.2⟩
    have s1 : sigma ≤ Real.sin (2 * Real.pi / 5 - (Real.pi / 5 - (α + β))) :=
      sin_le_sin_of_le_of_le (by linarith) (by linarith [ha.1, hb.1]) (by linarith [hc'.1])
    have s2 : Real.sin (2 * Real.pi / 5 - β) ≤ 2 * sigma * kappa := by
      rw [← sin_two_pi_div_five']
      exact sin_le_sin_of_le_of_le (by linarith [hb.2]) (by linarith [hb.1]) (by linarith [hb.1])
    have s3 : 0 < Real.sin (2 * Real.pi / 5 - β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1, hc'.1]) (by linarith [hb.1])
    change sigma / kappa ≤ x
    have s4 : sigma / kappa ≤ 2 * sigma * (Real.sin (2 * Real.pi / 5 - (Real.pi / 5 - (α + β))) /
        Real.sin (2 * Real.pi / 5 - β)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hκ s3]
      nlinarith [mul_le_mul_of_nonneg_left s2 hσ.le,
        mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 2 * sigma * kappa)]
    linarith
  · have hx : x ∈ Icc 0 (2 * sigma) := hl 0
    have hc' : 3 * Real.pi / 5 - (α + β) ∈ Icc 0 (2 * Real.pi / 5) := hc
    have e1 : Real.pi / 5 ≤ α + β := by linarith [hc'.2]
    have e2 : α + β ≤ 3 * Real.pi / 5 := by linarith [hc'.1]
    exact ⟨ha, hb, ⟨e1, e2⟩, hx⟩
  · have hx : x ∈ Icc 0 (2 * sigma) := hl 2
    have hc' : Real.pi - (α + β) ∈ Icc 0 (2 * Real.pi / 5) := hc
    exact ⟨⟨by linarith [hc'.2, hb.2], ha.2⟩, ⟨by linarith [hc'.2, ha.2], hb.2⟩,
      by linarith [hc'.2], hx⟩

/-- The pentagons have one of the five types, for some order of the pentagons. -/
def HasSomeType (P : Fin 3 → Placed) : Prop :=
  ∃ (g : Equiv.Perm (Fin 3)) (s : Bool) (τ : ContactType) (α β x : ℝ),
    0 < (if s then 1 else -1) * cross (P (g 0)).center (P (g 1)).center (P (g 2)).center ∧
      τ.Has s (P (g 0)) (P (g 1)) (P (g 2)) α β x

section Degenerate

variable {s : Bool} {P : Fin 3 → Placed} {x α : Fin 3 → ℝ} {j₁ k₁ j₂ k₂ j₃ k₃ : Fin 5}

/-! We permute the pentagons with `i ↦ i + c` and `i ↦ c - i`. -/

lemma HasSomeType.of_comp (g : Equiv.Perm (Fin 3)) (h : HasSomeType (P ∘ g)) : HasSomeType P := by
  obtain ⟨g', s, τ, α, β, x, ho, hh⟩ := h
  exact ⟨g'.trans g, s, τ, α, β, x, ho, hh⟩

lemma hasSomeType_pinwheel {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α)
    (hs : ∀ i, steps s (j i) (k i) = 3) : HasSomeType P := by
  obtain ⟨t, rfl⟩ : ∃ t, s = !t := ⟨!s, (Bool.not_not s).symm⟩
  have o := h.orient_two_one_zero
  rw [Bool.not_not] at o
  exact ⟨Equiv.subLeft 2, t, .pinwheel, _, _, _, o, hc.has_pinwheel h hs⟩

lemma hasSomeType_pinT {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α)
    (h0 : steps s (j 0) (k 0) = 3) (h1 : steps s (j 1) (k 1) = 4)
    (h2 : steps s (j 2) (k 2) = 4) : HasSomeType P :=
  ⟨Equiv.addRight 2, s, .pinT, _, _, _, h.orient_two_zero_one, hc.has_pinT h h0 h1 h2⟩

lemma hasSomeType_lj (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 1) (hn : steps s j₂ k₁ = 3) (hl : steps s k₃ k₂ = 1) : HasSomeType P :=
  ⟨Equiv.addRight 2, s, .lj, _, _, _, h.orient_two_zero_one, ha.has_lj h hm hn hl⟩

lemma hasSomeType_tj (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 1) (hn : steps s j₂ k₁ = 4) (hl : steps s k₃ k₂ = 1) :
    HasSomeType P := by
  obtain ⟨t, rfl⟩ : ∃ t, s = !t := ⟨!s, (Bool.not_not s).symm⟩
  have o := h.orient_one_zero_two
  rw [Bool.not_not] at o
  exact ⟨Equiv.subLeft 1, t, .tj, _, _, _, o, ha.has_tj h hm hn hl⟩

lemma hasSomeType_delta (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 1) (hn : steps s j₂ k₁ = 3) (hl : steps s k₃ k₂ = 0) :
    HasSomeType P := by
  obtain ⟨t, rfl⟩ : ∃ t, s = !t := ⟨!s, (Bool.not_not s).symm⟩
  have o := h.orient_one_zero_two
  rw [Bool.not_not] at o
  exact ⟨Equiv.subLeft 1, t, .delta, _, _, _, o, ha.has_delta h hm hn hl⟩

lemma steps_not (s : Bool) (i j : Fin 5) : steps (!s) i j = steps s j i := by cases s <;> rfl

lemma steps_trans (s : Bool) (i j k : Fin 5) : steps s i k = steps s i j + steps s j k := by
  revert i j k; cases s <;> decide

lemma steps_symm (s : Bool) (i j : Fin 5) : steps s j i = -steps s i j := by
  revert i j; cases s <;> decide

lemma exists_steps (s : Bool) (i m : Fin 5) : ∃ j, steps s i j = m := by
  revert i m; cases s <;> decide

lemma Cyclic.mem {j k : Fin 3 → Fin 5} (hc : Cyclic s P j k x α) (i : Fin 3) :
    x i ∈ Icc 0 (2 * sigma) ∧ α i ∈ Icc 0 (2 * Real.pi / 5) :=
  ⟨(innerAt_iff.1 (hc i)).1, (innerAt_iff.1 (hc i)).2.1⟩

lemma Acyclic.mem (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (i : Fin 3) :
    x i ∈ Icc 0 (2 * sigma) ∧ α i ∈ Icc 0 (2 * Real.pi / 5) := by
  fin_cases i
  · exact ⟨(innerAt_iff.1 ha.source_middle).1, (innerAt_iff.1 ha.source_middle).2.1⟩
  · exact ⟨(innerAt_iff.1 ha.middle_sink).1, (innerAt_iff.1 ha.middle_sink).2.1⟩
  · exact ⟨(innerAt_iff.1 ha.source_sink).1, (innerAt_iff.1 ha.source_sink).2.1⟩

lemma cos_sub_cos_add (t : ℝ) : Real.cos (t - Real.pi / 5) - Real.cos (t + Real.pi / 5) =
    2 * sigma * Real.sin t := by
  have := cos_sub_cos_step (t - Real.pi / 5)
  rwa [sub_add_cancel, show t - Real.pi / 5 + 2 * Real.pi / 5 = t + Real.pi / 5 by ring] at this

/-- The type pin-`1` of the paper. The configuration has the type `LJ`. -/
lemma Cyclic.hasSomeType_of_one {j k : Fin 3 → Fin 5} (h : IsTriple s P)
    (hc : Cyclic s P j k x α) (h0 : steps s (j 0) (k 0) = 3) (h1 : steps s (j 1) (k 1) = 3)
    (h2 : steps s (j 2) (k 2) = 4) : HasSomeType P := by
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  have hn : ∀ i, (steps s (j i) (k i) : ℕ) = 3 + (![0, 0, 1] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  have sum := hc.angle_sum h hn
  have p := hc.proj h hn 0 (Real.pi - (2 * Real.pi / 5 - α 1)) (Real.pi + (2 * Real.pi / 5 - α 0))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero,
    Nat.cast_one, zero_mul, add_zero, zero_add, one_mul, mul_zero, sub_zero, Real.sin_zero] at sum p
  norm_num at sum
  have p := p (by ring) (by linarith)
  obtain ⟨b0, a0⟩ := hc.mem 0
  obtain ⟨b1, a1⟩ := hc.mem 1
  obtain ⟨b2, a2⟩ := hc.mem 2
  rw [Real.sin_pi_sub, show Real.pi - (2 * Real.pi / 5 - α 1) - 2 * Real.pi / 5 =
    α 1 + Real.pi / 5 by ring, add_comm Real.pi, Real.sin_add_pi] at p
  have s1 : 0 ≤ Real.sin (2 * Real.pi / 5 - α 1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a1.2]) (by linarith [a1.1])
  have s2 : 0 < Real.sin (α 1 + Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [a1.1]) (by linarith [a1.2])
  have s3 : Real.sin (2 * Real.pi / 5 - α 0) ≤ Real.sin (α 1 + Real.pi / 5) := by
    rw [← Real.sin_pi_sub (α 1 + Real.pi / 5)]
    exact sin_le_sin_of_le_of_le (by linarith [a0.2]) (by linarith [a0.1, a1.2])
      (by linarith [a2.2])
  -- the arrow from `P 2` to `P 0` ends at a vertex
  have hx : x 2 = 2 * sigma := by
    refine le_antisymm b2.2 (le_of_mul_le_mul_right ?_ s2)
    linarith [mul_nonneg b1.1 s1, mul_le_mul_of_nonneg_left s3 b2.1]
  have c2 : InnerAt s (P 2) (j 2) (P 0) (k 0) (x 2) (α 2) := hc 2
  rw [hx] at c2
  obtain ⟨j', hj'⟩ := exists_steps s (k 0) 3
  obtain ⟨k', hk'⟩ := exists_steps s (j 2) 3
  refine hasSomeType_lj h (acyclic_of (hc 0) (hc 1) (c2.reverse_two_sigma hj' hk')) ?_ h1 ?_
  · rw [steps_trans s _ (k 0), h0, hj']; rfl
  · change steps s k' (k 2) = 1
    rw [steps_trans s _ (j 2), steps_symm s (j 2), h2, hk']; rfl

/-- The type pin-`3` of the paper. The sum of the angles would be `7π/5`. -/
lemma Cyclic.not_three {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α)
    (hs : ∀ i, steps s (j i) (k i) = 4) : False := by
  have hn : ∀ i, (steps s (j i) (k i) : ℕ) = 3 + (fun _ ↦ 1 : Fin 3 → ℕ) i := fun i ↦ by
    rw [hs i]; rfl
  have sum := hc.angle_sum h hn
  push_cast at sum
  linarith [(hc.mem 0).2.2, (hc.mem 1).2.2, (hc.mem 2).2.2, Real.pi_pos]

/-- We may start the cycle at the next pentagon. -/
lemma Cyclic.rotate {j k : Fin 3 → Fin 5} (hc : Cyclic s P j k x α) :
    Cyclic s (P ∘ Equiv.addRight 1) (fun i ↦ j (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ x (i + 1))
      (fun i ↦ α (i + 1)) := fun i ↦ hc (i + 1)

/-- Every cycle has one of the types. -/
lemma Cyclic.hasSomeType {j k : Fin 3 → Fin 5} (h : IsTriple s P) (hc : Cyclic s P j k x α) :
    HasSomeType P := by
  have h' := h.comp (Equiv.addRight 1) h.orient_one_two_zero
  have h'' := h'.comp (Equiv.addRight 1) h'.orient_one_two_zero
  rcases hc.steps_eq h 0 with e0 | e0 <;> rcases hc.steps_eq h 1 with e1 | e1 <;>
    rcases hc.steps_eq h 2 with e2 | e2
  · exact hasSomeType_pinwheel h hc fun i ↦ by fin_cases i <;> assumption
  · exact hc.hasSomeType_of_one h e0 e1 e2
  · exact (hc.rotate.rotate.hasSomeType_of_one h'' e2 e0 e1).of_comp.of_comp
  · exact hasSomeType_pinT h hc e0 e1 e2
  · exact (hc.rotate.hasSomeType_of_one h' e1 e2 e0).of_comp
  · exact (hasSomeType_pinT h' hc.rotate e1 e2 e0).of_comp
  · exact (hasSomeType_pinT h'' hc.rotate.rotate e2 e0 e1).of_comp.of_comp
  · exact (hc.not_three h fun i ↦ by fin_cases i <;> assumption).elim

/-- If the pointer vertices of the source agree, the source and the sink meet in a common vertex. -/
lemma Acyclic.length_eq_zero (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 0) : x 2 = 0 := by
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  have hκ := kappa_pos
  have hm' : (steps s j₁ j₃ : ℕ) = 0 := congrArg Fin.val hm
  obtain ⟨b0, a0⟩ := ha.mem 0
  obtain ⟨-, a1⟩ := ha.mem 1
  obtain ⟨b2, a2⟩ := ha.mem 2
  have sq : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s0 : 0 ≤ Real.sin (α 1 + 3 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a1.1]) (by linarith [a1.2])
  have s1 : 0 ≤ Real.sin (α 1 + Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a1.1]) (by linarith [a1.2])
  have c0 : Real.cos (0 - Real.pi / 5) = kappa := by rw [zero_sub, Real.cos_neg]; rfl
  have c1 : Real.cos (-(2 * Real.pi / 5) + Real.pi / 5) = kappa := by
    rw [show -(2 * Real.pi / 5) + Real.pi / 5 = -(Real.pi / 5) by ring, Real.cos_neg]; rfl
  have c2 : Real.cos (-(4 * Real.pi / 5) + Real.pi / 5) < 0 := by
    rw [show -(4 * Real.pi / 5) + Real.pi / 5 = -(3 * Real.pi / 5) by ring, Real.cos_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have s4 : 0 ≤ Real.sin (4 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have m0 := mul_nonneg b0.1 s0
  have m1 := mul_nonneg b0.1 s1
  have m2 := mul_nonneg hσ.le s0
  have m4 := mul_nonneg b2.1 s4
  -- we project to the normal of the edge between the second and the third contact
  have p0 (l : ℕ) (hn : steps s j₂ k₁ = 3) (hl : (steps s k₃ k₂ : ℕ) = l) (t : ℝ)
      (ht : t = 2 * Real.pi / 5 * l) :
      -(x 0 * Real.sin (α 1 + 3 * Real.pi / 5)) - x 2 * Real.sin t =
        kappa - Real.cos (-t + Real.pi / 5) := by
    have p := ha.proj (n := 0) h hm' (congrArg Fin.val hn) hl (-(α 1 + 3 * Real.pi / 5)) 0 (-t) _
      (by push_cast; ring) (by rw [ht]; ring) rfl
    rw [c0] at p
    simp only [Real.sin_neg, Real.sin_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      sub_self] at p
    linarith
  have p1 (l : ℕ) (hn : steps s j₂ k₁ = 4) (hl : (steps s k₃ k₂ : ℕ) = l) (t : ℝ)
      (ht : t = 2 * Real.pi / 5 * l) :
      -(x 0 * Real.sin (α 1 + Real.pi / 5)) - x 2 * Real.sin t -
        2 * (sigma * Real.sin (α 1 + 3 * Real.pi / 5)) = kappa - Real.cos (-t + Real.pi / 5) := by
    have p := ha.proj (n := 1) h hm' (congrArg Fin.val hn) hl (-(α 1 + Real.pi / 5)) 0 (-t) _
      (by push_cast; ring) (by rw [ht]; ring) rfl
    rw [c0, show -(α 1 + Real.pi / 5) - 2 * Real.pi / 5 = -(α 1 + 3 * Real.pi / 5) by ring] at p
    simp only [Real.sin_neg, Real.sin_zero, Nat.cast_zero, Nat.cast_one, one_mul, mul_zero,
      add_zero, sub_self] at p
    linarith
  have fin (hx : x 2 * Real.sin (2 * Real.pi / 5) ≤ 0) : x 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left hx sq) b2.1
  obtain ⟨-, hn, hl⟩ := ha.steps_eq h
  rcases hn with hn | hn <;> rcases hl with hl | hl | hl
  · have sum := ha.angle_sum (n := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    linarith [a0.1, a1.1, a2.1]
  · have p := p0 1 hn (congrArg Fin.val hl) (2 * Real.pi / 5) (by push_cast; ring)
    rw [c1] at p
    exact fin (by linarith)
  · have p := p0 2 hn (congrArg Fin.val hl) (4 * Real.pi / 5) (by push_cast; ring)
    linarith
  · have sum := ha.angle_sum (n := 1) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    have p := p1 0 hn (congrArg Fin.val hl) 0 (by push_cast; ring)
    have s5 : 0 < Real.sin (α 1 + 3 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [a1.1]) (by linarith [a0.1, a2.1])
    have e : Real.cos (-0 + Real.pi / 5) = kappa := by rw [neg_zero, zero_add]; rfl
    rw [e, Real.sin_zero, mul_zero] at p
    linarith [mul_pos hσ s5]
  · have p := p1 1 hn (congrArg Fin.val hl) (2 * Real.pi / 5) (by push_cast; ring)
    rw [c1] at p
    exact fin (by linarith)
  · have p := p1 2 hn (congrArg Fin.val hl) (4 * Real.pi / 5) (by push_cast; ring)
    linarith

/-- Both pointer vertices of the source are the same vertex. We reverse the arrow from the source
to the sink and obtain a cycle. -/
lemma Acyclic.hasSomeType_of_source_zero (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : steps s j₁ j₃ = 0) : HasSomeType P := by
  have c := ha.source_sink
  rw [ha.length_eq_zero h hm] at c
  obtain ⟨j', hj'⟩ := exists_steps (!s) k₃ 2
  obtain ⟨k', hk'⟩ := exists_steps (!s) j₃ 2
  have r := c.reverse_zero hj' hk'
  rw [Bool.not_not] at r
  exact (cyclic_of ha.source_middle ha.middle_sink r).hasSomeType h

lemma cos_le_kappa {u : ℝ} (h1 : Real.pi / 5 ≤ u) (h2 : u ≤ Real.pi) : Real.cos u ≤ kappa :=
  Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h2 h1

/-- If the pointer vertices of the source are not adjacent, then the middle pentagon has no inner
vertex, the receptor edges of the sink are adjacent, and the pointer of the source meets the middle
pentagon in a vertex. -/
lemma Acyclic.source_two (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 2) : steps s j₂ k₁ = 3 ∧ steps s k₃ k₂ = 1 ∧ x 0 = 2 * sigma := by
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  have hκ := kappa_pos
  have hm' : (steps s j₁ j₃ : ℕ) = 2 := congrArg Fin.val hm
  obtain ⟨b0, a0⟩ := ha.mem 0
  obtain ⟨b1, a1⟩ := ha.mem 1
  obtain ⟨b2, a2⟩ := ha.mem 2
  have e0 : Real.sin (Real.pi / 2 - (3 * Real.pi / 5 - α 0)) = Real.cos (3 * Real.pi / 5 - α 0) :=
    Real.sin_pi_div_two_sub _
  have e2 : Real.sin (11 * Real.pi / 10 - α 2) = Real.cos (3 * Real.pi / 5 - α 2) := by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_two_sub]; congr 1; ring
  have ey : Real.cos (Real.pi / 10) - Real.cos (Real.pi / 10 + 2 * Real.pi / 5 * (2 : ℕ)) =
      4 * sigma * kappa := by
    rw [show Real.pi / 10 + 2 * Real.pi / 5 * (2 : ℕ) = Real.pi - Real.pi / 10 by push_cast; ring,
      Real.cos_pi_sub, ← Real.sin_pi_div_two_sub,
      show Real.pi / 2 - Real.pi / 10 = 2 * Real.pi / 5 by ring, sin_two_pi_div_five']
    ring
  have k0 : Real.cos (3 * Real.pi / 5 - α 0) ≤ kappa :=
    cos_le_kappa (by linarith [a0.2]) (by linarith [a0.1])
  have k2 : Real.cos (3 * Real.pi / 5 - α 2) ≤ kappa :=
    cos_le_kappa (by linarith [a2.2]) (by linarith [a2.1])
  have k2' : -Real.cos (3 * Real.pi / 5 - α 2) ≤ kappa := by
    rw [← Real.cos_pi_sub]; exact cos_le_kappa (by linarith [a2.1]) (by linarith [a2.2])
  have m0 := mul_le_mul_of_nonneg_left k0 b0.1
  have m0' := mul_le_mul_of_nonneg_right b0.2 hκ.le
  have m2 := mul_le_mul_of_nonneg_left k2 b2.1
  have m2' := mul_le_mul_of_nonneg_right b2.2 hκ.le
  have abs2 : (x 1 + x 2 - 2 * sigma) * Real.cos (3 * Real.pi / 5 - α 2) ≤
      2 * sigma * |Real.cos (3 * Real.pi / 5 - α 2)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [b1.1, b2.1], by linarith [b1.2, b2.2]⟩)
      (abs_nonneg _)
  have habs : |Real.cos (3 * Real.pi / 5 - α 2)| ≤ kappa := abs_le.2 ⟨by linarith, k2⟩
  obtain ⟨-, hn, hl⟩ := ha.steps_eq h
  rcases hn with hn | hn <;> rcases hl with hl | hl | hl
  · exfalso
    have sum := ha.angle_sum (n := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    have p := ha.proj (n := 0) (l := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
      (Real.pi / 2 - (3 * Real.pi / 5 - α 0)) (11 * Real.pi / 10 - α 2) (11 * Real.pi / 10 - α 2)
      (Real.pi / 10) (by push_cast; linarith) (by push_cast; ring) (by ring)
    rw [cos_sub_cos_add, ey, e0, e2, Nat.cast_zero, zero_mul, mul_zero, add_zero] at p
    -- one of the two cosines is less than `κ`
    have strict : Real.cos (3 * Real.pi / 10) < kappa :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rcases le_total (α 0) (3 * Real.pi / 10) with ho | ho
    · have q0 : Real.cos (3 * Real.pi / 5 - α 0) ≤ Real.cos (3 * Real.pi / 10) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [a0.1]) (by linarith)
      have q1 := mul_le_mul_of_nonneg_left q0 b0.1
      have q2 := mul_le_mul_of_nonneg_right b0.2
        (Real.cos_nonneg_of_mem_Icc (x := 3 * Real.pi / 10) ⟨by linarith, by linarith⟩)
      have q3 := mul_lt_mul_of_pos_left strict hσ
      have q4 := mul_le_mul_of_nonneg_left habs hσ.le
      linarith
    · have q0 : |Real.cos (3 * Real.pi / 5 - α 2)| ≤ Real.cos (3 * Real.pi / 10) := by
        refine abs_le.2 ⟨?_, ?_⟩
        · rw [neg_le, ← Real.cos_pi_sub]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [a2.2])
            (by linarith [a2.1])
        · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [a2.1])
            (by linarith [a1.1])
      have q3 := mul_lt_mul_of_pos_left strict hσ
      have q4 := mul_le_mul_of_nonneg_left q0 hσ.le
      linarith
  · refine ⟨hn, hl, ?_⟩
    have sum := ha.angle_sum (n := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    have p := ha.proj (n := 0) (l := 1) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
      (Real.pi / 2 - (3 * Real.pi / 5 - α 0)) (Real.pi / 2 - α 2 + Real.pi)
      (11 * Real.pi / 10 - α 2) (Real.pi / 10) (by push_cast; linarith) (by push_cast; ring)
      (by ring)
    rw [show Real.pi / 2 - α 2 + Real.pi - Real.pi / 5 = 11 * Real.pi / 10 - α 2 + Real.pi / 5 by
      ring, sub_self, ey, e0, e2, Real.sin_add_pi, Real.sin_pi_div_two_sub, Nat.cast_zero, zero_mul,
      mul_zero, add_zero] at p
    have c2 : 0 ≤ Real.cos (α 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [a2.1], by linarith [a2.2]⟩
    refine le_antisymm b0.2 (le_of_mul_le_mul_right ?_ hκ)
    linarith [mul_nonneg b1.1 c2]
  · have sum := ha.angle_sum (n := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    linarith [a0.2, a1.2, a2.2]
  · exfalso
    have sum := ha.angle_sum (n := 1) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    have p := ha.proj (n := 1) (l := 0) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
      (Real.pi / 2 - (3 * Real.pi / 5 - α 0)) (11 * Real.pi / 10 - α 2) (11 * Real.pi / 10 - α 2)
      (Real.pi / 10) (by push_cast; linarith) (by push_cast; ring) (by ring)
    rw [cos_sub_cos_add, ey, e0, e2, Nat.cast_one, one_mul,
      show Real.pi / 2 - (3 * Real.pi / 5 - α 0) - 2 * Real.pi / 5 =
        Real.pi / 2 - (Real.pi - α 0) by ring, Real.sin_pi_div_two_sub, Real.cos_pi_sub] at p
    have c0 : 0 < Real.cos (α 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [a0.1], by linarith [a0.2]⟩
    linarith [mul_pos hσ c0, mul_le_mul_of_nonneg_left habs hσ.le]
  · have sum := ha.angle_sum (n := 1) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    linarith [a0.2, a1.2, a2.2]
  · have sum := ha.angle_sum (n := 1) h hm' (congrArg Fin.val hn) (congrArg Fin.val hl)
    norm_num at sum
    linarith [a0.2, a1.2, a2.2]

/-- The pointer vertices of the source are not adjacent. This is Lemma 3.1 of the paper: the
pentagons then have a common point. The configuration has the type `TJ`. -/
lemma Acyclic.hasSomeType_of_source_two (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : steps s j₁ j₃ = 2) : HasSomeType P := by
  obtain ⟨hn, hl, hx⟩ := ha.source_two h hm
  have c := ha.source_middle
  rw [hx] at c
  obtain ⟨j', hj'⟩ := exists_steps s k₁ 3
  obtain ⟨k', hk'⟩ := exists_steps s j₁ 3
  have d := ha.middle_sink
  rw [← Bool.not_not s] at d
  refine (hasSomeType_tj (h.comp (Equiv.subLeft 1) h.orient_one_zero_two)
    (acyclic_of (c.reverse_two_sigma hj' hk') ha.source_sink d) ?_ ?_ ?_).of_comp
  · rw [steps_not, steps_trans s _ k₁, hn, hj']; rfl
  · rw [steps_not, steps_trans s _ j₁, steps_symm s j₁, hk', hm]; rfl
  · rw [steps_not, hl]

/-- The receptor edges of the sink agree, but the middle pentagon has an inner vertex. The
configuration has the type `LJ`. -/
lemma Acyclic.hasSomeType_of_sink_zero (h : IsTriple s P)
    (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α) (hm : steps s j₁ j₃ = 1) (hn : steps s j₂ k₁ = 4)
    (hl : steps s k₃ k₂ = 0) : HasSomeType P := by
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  obtain ⟨-, a0⟩ := ha.mem 0
  obtain ⟨b1, a1⟩ := ha.mem 1
  obtain ⟨b2, a2⟩ := ha.mem 2
  have sum := ha.angle_sum (m := 1) (n := 1) h (congrArg Fin.val hm) (congrArg Fin.val hn)
    (congrArg Fin.val hl)
  norm_num at sum
  have p := ha.proj_one (n := 1) (l := 0) h hm (congrArg Fin.val hn) (congrArg Fin.val hl) 0
    (α 1 + Real.pi / 5) (α 1 + Real.pi / 5) (by push_cast; ring) (by push_cast; ring)
  rw [cos_sub_cos_add, Real.sin_zero, zero_sub, Real.sin_neg, zero_add, Nat.cast_one] at p
  have s1 : 0 < Real.sin (α 1 + Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [a1.1]) (by linarith [a1.2])
  have s0 : 0 ≤ Real.sin (2 * Real.pi / 5 - α 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a0.2]) (by linarith [a0.1])
  have key : Real.sin (α 1 + Real.pi / 5) ≤
      Real.sin (2 * Real.pi / 5) + Real.sin (2 * Real.pi / 5 - α 0) := by
    rcases le_total (α 1) (Real.pi / 5) with ho | ho
    · have := sin_le_sin_of_le_of_le (t := α 1 + Real.pi / 5) (u := 2 * Real.pi / 5)
        (by linarith [a1.1]) (by linarith) (by linarith)
      linarith
    · have q0 : 0 ≤ Real.sin (α 1 - Real.pi / 5) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [a1.2])
      have q1 : Real.sin (α 1 - Real.pi / 5) ≤ Real.sin (2 * Real.pi / 5 - α 0) :=
        sin_le_sin_of_le_of_le (by linarith) (by linarith [a2.1]) (by linarith [a0.1, a1.2])
      have q2 : 0 ≤ Real.sin (2 * Real.pi / 5) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [show α 1 + Real.pi / 5 = 2 * Real.pi / 5 + (α 1 - Real.pi / 5) by ring, Real.sin_add]
      linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (α 1 - Real.pi / 5)) q2,
        mul_le_mul_of_nonneg_right (Real.cos_le_one (2 * Real.pi / 5)) q0]
  have hy : 2 * sigma ≤ x 1 + x 2 - 2 * sigma := by
    refine le_of_mul_le_mul_right ?_ s1
    linarith [mul_le_mul_of_nonneg_left key hσ.le]
  have hx : x 1 = 2 * sigma := le_antisymm b1.2 (by linarith [b2.2])
  have c := ha.middle_sink
  rw [hx] at c
  obtain ⟨j', hj'⟩ := exists_steps s k₂ 3
  obtain ⟨k', hk'⟩ := exists_steps s j₂ 3
  have d := ha.source_middle
  rw [← Bool.not_not s] at d
  refine (hasSomeType_lj (h.comp (Equiv.subLeft 0) h.orient_zero_two_one)
    (acyclic_of ha.source_sink (c.reverse_two_sigma hj' hk') d) ?_ ?_ ?_).of_comp
  · rw [steps_not, hm]
  · rw [steps_not, steps_trans s _ k₂, hl, hj']; rfl
  · rw [steps_not, steps_trans s _ j₂, steps_symm s j₂, hk', hn]; rfl

/-- The receptor edges of the sink are equal or adjacent. This is Lemma 3.3 of the paper. -/
lemma Acyclic.sink_ne_two (h : IsTriple s P) (ha : Acyclic s P j₁ k₁ j₂ k₂ j₃ k₃ x α)
    (hm : steps s j₁ j₃ = 1) : steps s k₃ k₂ ≠ 2 := by
  intro hl
  have hpi := Real.pi_pos
  have hσ := sigma_pos
  obtain ⟨b0, a0⟩ := ha.mem 0
  obtain ⟨b1, a1⟩ := ha.mem 1
  obtain ⟨b2, a2⟩ := ha.mem 2
  obtain ⟨-, hn | hn, -⟩ := ha.steps_eq h
  · have sum := ha.angle_sum (m := 1) (n := 0) h (congrArg Fin.val hm) (congrArg Fin.val hn)
      (congrArg Fin.val hl)
    norm_num at sum
    have p := ha.proj_one (n := 0) (l := 2) h hm (congrArg Fin.val hn) (congrArg Fin.val hl)
      (-(2 * Real.pi / 5 - α 0)) (Real.pi - (α 2 - Real.pi / 5))
      (2 * Real.pi / 5 - α 2) (by push_cast; linarith) (by push_cast; ring)
    have e := cos_sub_cos_step (3 * Real.pi / 5 - α 2)
    rw [show 3 * Real.pi / 5 - α 2 + 2 * Real.pi / 5 =
        Real.pi - (α 2 - Real.pi / 5) - Real.pi / 5 by ring,
      show 3 * Real.pi / 5 - α 2 = 2 * Real.pi / 5 - α 2 + Real.pi / 5 by ring] at e
    rw [Real.sin_neg, Real.sin_pi_sub, neg_add_cancel, Real.sin_zero, Nat.cast_zero] at p
    have s0 : Real.sin (2 * Real.pi / 5 - α 0) ≤ Real.sin (Real.pi / 5) :=
      sin_le_sin_of_le_of_le (by linarith [a0.2]) (by linarith [a1.2, a2.2]) (by linarith [a0.1])
    have s1 : 0 ≤ Real.sin (α 2 - Real.pi / 5) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a0.2, a1.2]) (by linarith [a2.2])
    have s2 : 0 ≤ Real.sin (2 * Real.pi / 5 - α 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a2.2]) (by linarith [a2.1])
    have s3 : Real.sin (2 * Real.pi / 5) ≤
        Real.sin (2 * Real.pi / 5 - α 2 + Real.pi / 5 + Real.pi / 5) :=
      sin_le_sin_of_le_of_le (by linarith) (by linarith [a2.2]) (by linarith [a0.2, a1.2])
    have s4 : Real.sin (Real.pi / 5) < Real.sin (2 * Real.pi / 5) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have s5 : 0 ≤ Real.sin (2 * Real.pi / 5 - α 0) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a0.2]) (by linarith [a0.1])
    linarith [mul_nonneg b1.1 s1, mul_nonneg b2.1 s2, mul_le_mul_of_nonneg_right b0.2 s5,
      mul_le_mul_of_nonneg_left (s0.trans (s4.le.trans s3)) hσ.le,
      mul_lt_mul_of_pos_left (s0.trans_lt (s4.trans_le s3)) hσ]
  · have sum := ha.angle_sum (m := 1) (n := 1) h (congrArg Fin.val hm) (congrArg Fin.val hn)
      (congrArg Fin.val hl)
    norm_num at sum
    linarith [a0.2, a1.2, a2.2]

end Degenerate

/-! ### Main results -/

/-- Three pentagons which touch each other have one of the five types. -/
theorem IsTriple.hasSomeType {s : Bool} {P : Fin 3 → Placed} (h : IsTriple s P) :
    HasSomeType P := by
  obtain ⟨g, s', h', ⟨j, k, x, α, hc⟩ | ⟨j₁, k₁, j₂, k₂, j₃, k₃, x, α, ha⟩⟩ := h.exists_pattern
  · exact (hc.hasSomeType h').of_comp
  · refine HasSomeType.of_comp g ?_
    obtain ⟨hm | hm | hm, hn, hl⟩ := ha.steps_eq h'
    · exact ha.hasSomeType_of_source_zero h' hm
    · rcases hl with hl | hl | hl
      · rcases hn with hn | hn
        · exact hasSomeType_delta h' ha hm hn hl
        · exact ha.hasSomeType_of_sink_zero h' hm hn hl
      · rcases hn with hn | hn
        · exact hasSomeType_lj h' ha hm hn hl
        · exact hasSomeType_tj h' ha hm hn hl
      · exact absurd hl (ha.sink_ne_two h' hm)
    · exact ha.hasSomeType_of_source_two h' hm

/-- Every triangle in triple contact has one of the five types. -/
theorem exists_contactType {T : PTriangle} (h : T.TripleContact) : HasSomeType T.P := by
  refine IsTriple.hasSomeType (s := true) ⟨T.disjoint_interior, fun i j hij ↦ ?_, ?_⟩
  · have key : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2 := by decide
    rcases key i j hij with rfl | rfl
    · exact (h j).1
    · exact (h j).2
  · rw [ite_eq_left rfl, one_mul]; exact T.ccw

/-- Lemma 4.9 for triple contact follows from an inequality for real functions on the domains of the
five types. The proof in `ShortTripleContact.lean` does not use this form. -/
theorem acrit_lt_of_short_of_bound
    (H : ∀ (τ : ContactType) (α β x : ℝ), (α, β, x) ∈ τ.domain →
      (∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) → (∀ i, τ.edges α β x i ≤ 1.72) →
      acrit < heron (τ.edges α β x 0) (τ.edges α β x 1) (τ.edges α β x 2))
    {T : PTriangle} (h : T.TripleContact) (hT : ∀ i, T.len i ≤ 1.72) : acrit < T.area := by
  obtain ⟨g, s, τ, α, β, x, -, hh⟩ := exists_contactType h
  obtain ⟨e0, e1, e2⟩ := hh.dist_eq
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide
  have hlen (a b : Fin 3) (hab : a ≠ b) : dist (T.P a).center (T.P b).center ≤ 1.72 := by
    have k : ∀ a b : Fin 3, a ≠ b →
        ∃ i, (a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1) := by decide
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := k a b hab
    · exact hT i
    · rw [dist_comm]; exact hT i
  have n01 : g 0 ≠ g 1 := g.injective.ne (by decide)
  have n12 : g 1 ≠ g 2 := g.injective.ne (by decide)
  have n02 : g 0 ≠ g 2 := g.injective.ne (by decide)
  have area : T.area = heron (dist (T.P (g 1)).center (T.P (g 2)).center)
      (dist (T.P (g 0)).center (T.P (g 2)).center)
      (dist (T.P (g 0)).center (T.P (g 1)).center) := by
    rw [T.area_eq_heron (g 0)]
    rcases key _ _ _ n01 n12 n02 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, dist_comm (T.P (g 0 + 2)).center (T.P (g 0)).center]
    · rw [h1, h2, heron_swap, dist_comm (T.P (g 0 + 2)).center (T.P (g 0)).center,
        dist_comm (T.P (g 0 + 2)).center (T.P (g 0 + 1)).center]
  rw [area, e0, e1, e2]
  refine H τ α β x hh.mem_domain hh.mem.1 fun i ↦ ?_
  fin_cases i
  · exact e0 ▸ hlen _ _ n12
  · exact e1 ▸ hlen _ _ n02
  · exact e2 ▸ hlen _ _ n01

end PentagonPacking
