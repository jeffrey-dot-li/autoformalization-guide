/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Clusters
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Heron

/-!
# Edge-to-edge triangulations as edge-length data

Sections 7–10 of Hales–Kusner (v010) argue about clusters using only the edge lengths
of the triangles, the adjacency across edges, and the "large angle" relation. We record
this in `EdgeData`, and derive the `TriangleData` of Section 2.2 from it.

`ClusterHyps` lists the facts about the Delaunay triangles of a saturated packing which
those sections use: elementary geometry (edges at least `2κ`, circumradius at most `2`,
the Delaunay angle condition), the computer-assisted lemmas, and the dimer theorem
(Theorem 6.1). They are proved for actual packings, from the computer results as
hypotheses, in `Bridge.lean`.
-/

@[expose] public section

namespace PentagonPacking

/-- Edge lengths and adjacency of the triangles of an edge-to-edge triangulation. The edges
of each triangle are numbered by `Fin 3`. -/
structure EdgeData (ι : Type*) where
  /-- `len T i` is the length of the `i`-th edge of `T`. -/
  len : ι → Fin 3 → ℝ
  /-- The triangle on the other side of the `i`-th edge of `T`. -/
  nb : ι → Fin 3 → ι
  /-- The number of the `i`-th edge of `T` as an edge of `nb T i`. -/
  ret : ι → Fin 3 → Fin 3
  nb_ret : ∀ T i, nb (nb T i) (ret T i) = T
  ret_ret : ∀ T i, ret (nb T i) (ret T i) = i
  len_ret : ∀ T i, len (nb T i) (ret T i) = len T i
  nb_ne : ∀ T i, nb T i ≠ T
  nb_injective : ∀ T, Function.Injective (nb T)
  /-- The (tie-broken) longest edge. -/
  long : ι → Fin 3
  len_le_long : ∀ T i, len T i ≤ len T (long T)
  /-- The angle is large along `(T, i)`, Definition 5.13. -/
  Large : ι → Fin 3 → Prop
  large_asymm : ∀ T i, Large T i → ¬ Large (nb T i) (ret T i)

namespace EdgeData

variable {ι : Type*} (E : EdgeData ι)

/-- The data of Section 2.2. -/
@[simps] noncomputable def toTriangleData : TriangleData ι where
  area T := heron (E.len T 0) (E.len T 1) (E.len T 2)
  longestEdge T := E.len T (E.long T)
  IsObtuse T := ∃ i, E.len T (i + 1) ^ 2 + E.len T (i + 2) ^ 2 < E.len T i ^ 2
  attach T := E.nb T (E.long T)

/-- The facts about the Delaunay triangles of a saturated packing used in Sections 7–10. -/
structure ClusterHyps : Prop where
  /-- Edges have length at least `2κ`. -/
  two_kappa_le : ∀ T i, 2 * kappa ≤ E.len T i
  /-- The lengths are those of a nondegenerate triangle. -/
  heronSq_pos : ∀ T, 0 < heronSq (E.len T 0 ^ 2) (E.len T 1 ^ 2) (E.len T 2 ^ 2)
  /-- The circumradius `abc / (4 area)` is at most `2`. -/
  circumradius_le : ∀ T, E.len T 0 * E.len T 1 * E.len T 2 ≤ 8 * E.toTriangleData.area T
  /-- The Delaunay condition: the angles opposite to a common edge have sum at most `π`,
  that is, the sum of their cosines is nonnegative. -/
  delaunay : ∀ T i,
    0 ≤ (E.len T (i + 1) ^ 2 + E.len T (i + 2) ^ 2 - E.len T i ^ 2) /
          (2 * E.len T (i + 1) * E.len T (i + 2)) +
        (E.len (E.nb T i) (E.ret T i + 1) ^ 2 + E.len (E.nb T i) (E.ret T i + 2) ^ 2 -
            E.len T i ^ 2) /
          (2 * E.len (E.nb T i) (E.ret T i + 1) * E.len (E.nb T i) (E.ret T i + 2))
  /-- Lemma 4.9. -/
  acrit_lt_of_short : ∀ T, (∀ i, E.len T i ≤ 1.72) → acrit < E.toTriangleData.area T
  /-- Lemma 4.11. -/
  aZero_lt : ∀ T, ¬ E.toTriangleData.IsObtuse T → aZero < E.toTriangleData.area T
  /-- Lemma 5.1. -/
  pseudo_shared : ∀ T₁ T₀, E.toTriangleData.IsPseudoDimer T₁ T₀ →
    E.toTriangleData.longestEdge T₁ < 1.8
  /-- Lemma 5.2. -/
  pseudo_egressive : ∀ T₁ T₀, E.toTriangleData.IsPseudoDimer T₁ T₀ →
    1.8 < E.toTriangleData.longestEdge T₀
  /-- Lemma 5.4. -/
  pseudo_area : ∀ T₁ T₀, E.toTriangleData.IsPseudoDimer T₁ T₀ →
    2 * acrit - epsM < E.toTriangleData.area T₁ + E.toTriangleData.area T₀
  /-- Lemma 5.5. -/
  pseudo_area3 : ∀ T₁ T₀, E.toTriangleData.IsPseudoDimer T₁ T₀ →
    ¬ E.toTriangleData.IsObtuse (E.toTriangleData.attach T₀) →
    3 * acrit + epsM < E.toTriangleData.area T₁ + E.toTriangleData.area T₀ +
      E.toTriangleData.area (E.toTriangleData.attach T₀)
  /-- The three-triangle cluster bound. -/
  pent3 : ∀ T₀ T T', T ≠ T' → ¬ E.toTriangleData.IsObtuse T₀ → ¬ E.toTriangleData.IsObtuse T →
    ¬ E.toTriangleData.IsObtuse T' → E.toTriangleData.attach T = T₀ →
    E.toTriangleData.attach T' = T₀ → E.toTriangleData.IsSubcritical T →
    E.toTriangleData.IsSubcritical T' →
    3 * acrit + epsM <
      E.toTriangleData.area T₀ + E.toTriangleData.area T + E.toTriangleData.area T'
  /-- The four-triangle cluster bound. -/
  pent4 : ∀ T₀, ¬ E.toTriangleData.IsObtuse T₀ →
    (∀ i, ¬ E.toTriangleData.IsObtuse (E.nb T₀ i) ∧ E.toTriangleData.attach (E.nb T₀ i) = T₀ ∧
      E.toTriangleData.IsSubcritical (E.nb T₀ i)) →
    4 * acrit < E.toTriangleData.area T₀ + E.toTriangleData.area (E.nb T₀ 0) +
      E.toTriangleData.area (E.nb T₀ 1) + E.toTriangleData.area (E.nb T₀ 2)
  /-- The two-triangle estimate for a long edge without large angle. -/
  not_large : ∀ T₁ T₀ i, ¬ E.toTriangleData.IsObtuse T₀ → ¬ E.toTriangleData.IsObtuse T₁ →
    E.toTriangleData.attach T₁ = T₀ → E.toTriangleData.IsSubcritical T₁ → E.nb T₀ i ≠ T₁ →
    1.8 < E.len T₀ i → ¬ E.Large T₀ i →
    2 * acrit + epsM < E.toTriangleData.area T₁ + E.toTriangleData.area T₀
  /-- Theorem 6.1 (its consequence for areas). -/
  dimer : ∀ T₁ T₀, E.toTriangleData.IsDimerPair T₁ T₀ →
    E.toTriangleData.area T₁ = acrit ∧ E.toTriangleData.area T₀ = acrit

/-! ### Bookkeeping for edges and attachment -/

lemma ret_eq_of_nb_eq {T T' : ι} {i j : Fin 3} (h : E.nb T i = T') (h' : E.nb T' j = T) :
    E.ret T i = j := by
  subst h
  exact E.nb_injective _ ((E.nb_ret T i).trans h'.symm)

/-- The edge of `attach T'` along which `T'` attaches. -/
def slot (T' : ι) : Fin 3 := E.ret T' (E.long T')

lemma nb_slot {T' T : ι} (h : E.toTriangleData.attach T' = T) : E.nb T (E.slot T') = T' := by
  subst h; exact E.nb_ret _ _

lemma len_slot {T' T : ι} (h : E.toTriangleData.attach T' = T) :
    E.len T (E.slot T') = E.toTriangleData.longestEdge T' := by
  subst h; exact E.len_ret _ _

lemma len_of_attach_nb {T : ι} {i : Fin 3} (h : E.toTriangleData.attach (E.nb T i) = T) :
    E.len T i = E.toTriangleData.longestEdge (E.nb T i) := by
  have := E.ret_eq_of_nb_eq (T := E.nb T i) (i := E.long (E.nb T i)) h rfl
  rw [← E.len_slot h, slot, this]

/-- For relations contained in attachment, `n₋(T)` counts edges of `T`. -/
lemma nMinus_eq_sum (S : ι → ι → Prop) [∀ a b, Decidable (S a b)] {T : ι}
    (h : ∀ T', S T' T → E.toTriangleData.attach T' = T) :
    (TriangleData.nMinus S T : ℝ) = ∑ i, if S (E.nb T i) T then 1 else 0 := by
  have : {T' | S T' T} = E.nb T '' ↑(Finset.univ.filter fun i ↦ S (E.nb T i) T) := by
    ext T'
    constructor
    · intro hT'
      have := E.nb_slot (h T' hT')
      exact ⟨E.slot T', by simpa [this] using hT', this⟩
    · rintro ⟨i, hi, rfl⟩; simpa using hi
  rw [TriangleData.nMinus, this, Set.ncard_image_of_injective _ (E.nb_injective T),
    Set.ncard_coe_finset, Finset.card_filter]
  push_cast; rfl

/-- For relations contained in attachment, `n₊(T)` is `0` or `1`. -/
lemma nPlus_eq_ite (D : TriangleData ι) (S : ι → ι → Prop) [∀ a b, Decidable (S a b)] {T : ι}
    (h : ∀ T', S T T' → D.attach T = T') :
    TriangleData.nPlus S T = if S T (D.attach T) then 1 else 0 := by
  split_ifs with hS
  · have : {T' | S T T'} = {D.attach T} := by
      ext T'; constructor
      · intro hT'; exact (h _ hT').symm
      · rintro rfl; exact hS
    rw [TriangleData.nPlus, this, Set.ncard_singleton]
  · exact TriangleData.nPlus_eq_zero fun T' hT' ↦ hS (by rwa [h _ hT'])

/-- Every edge index can be completed to an enumeration of the three edges. -/
lemma exists_enum (s : Fin 3) : ∃ i j : Fin 3, i ≠ s ∧ j ≠ s ∧ i ≠ j := by
  revert s; decide

lemma enum_cases {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) (k : Fin 3) :
    k = s ∨ k = i ∨ k = j := by
  revert s i j k; decide

lemma sum_enum {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) (f : Fin 3 → ℝ) :
    ∑ k, f k = f s + f i + f j := by
  have : (Finset.univ : Finset (Fin 3)) = {s, i, j} := by
    revert s i j; decide
  rw [this, Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair h3]; ring

lemma heron_enum {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) (f : Fin 3 → ℝ) :
    heron (f 0) (f 1) (f 2) = heron (f s) (f i) (f j) := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | rfl
    | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; unfold heron heronSq; ring_nf)

lemma nonobtuse_enum {T : ι} (hT : ¬ E.toTriangleData.IsObtuse T) {s i j : Fin 3}
    (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) :
    NonobtuseLengths (E.len T s) (E.len T i) (E.len T j) := by
  simp only [toTriangleData_IsObtuse, not_exists, not_lt] at hT
  have a := hT 0; have b := hT 1; have c := hT 2
  fin_cases s <;> fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | refine ⟨?_, ?_, ?_⟩ <;> first
      | exact a
      | exact b
      | exact c
      | (rw [add_comm]; first | exact a | exact b | exact c)

end EdgeData

end PentagonPacking
