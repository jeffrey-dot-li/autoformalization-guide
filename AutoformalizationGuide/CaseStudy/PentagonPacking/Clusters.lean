/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Constants

/-!
# Attachment, modified area and clusters

Section 2.2 of Hales–Kusner (v010), "Attachment, modified area, and clusters".

Every definition in that subsection uses only four pieces of data about the Delaunay
triangles: the area, the length of the longest edge, whether the triangle is obtuse,
and the attachment map `T ↦ T₀` ("`T` attaches to the triangle across its longest
edge", with a fixed tie-break). We record these in `TriangleData` and make the
definitions here, independent of the geometry. `Delaunay.lean` produces a
`TriangleData` from a Delaunay triangulation.

| Lean | Paper |
| --- | --- |
| `TriangleData.attach` | `T₁ ⇒ T₀` |
| `IsDimerPair`, `IsPseudoDimer` | `DP`, `PD` (Definitions in §2.2) |
| `nPlus`, `nMinus` | `n₊(T, 𝒮)`, `n₋(T, 𝒮)` |
| `NObtuse`, `NNonobtuse`, `N`, `M` | `𝒩_obtuse`, `𝒩_nonobtuse`, `𝒩`, `ℳ` |
| `b` | modified area `b(T)` |
| `ArrowB` | `T₁ ⇒_b T₀` |
| `cluster` | equivalence class of `≡_b` |

The constant `1.72` in `𝒩` and `ℳ` is the one of Lemma 4.9.
-/

@[expose] public section

namespace PentagonPacking

/-- The data about Delaunay triangles that Section 2.2 uses. -/
structure TriangleData (ι : Type*) where
  /-- `area(T)`. -/
  area : ι → ℝ
  /-- The length of the longest edge of `T`. -/
  longestEdge : ι → ℝ
  /-- `T` has an angle greater than `π/2`. -/
  IsObtuse : ι → Prop
  /-- `attach T` is the triangle that `T` attaches to: the neighbour across the
  (tie-broken) longest edge of `T`. -/
  attach : ι → ι

namespace TriangleData

variable {ι : Type*} (D : TriangleData ι)

/-- `T` is subcritical: `area(T) ≤ a_crit`. -/
def IsSubcritical (T : ι) : Prop := D.area T ≤ acrit

/-- A dimer pair `(T₁, T₀)`: both nonobtuse, `T₁ ⇒ T₀` with `T₁` subcritical,
`T₀ ⇒ T₁`, and `area{T₁, T₀} ≤ 2 a_crit`. -/
def IsDimerPair (T₁ T₀ : ι) : Prop :=
  ¬ D.IsObtuse T₀ ∧ ¬ D.IsObtuse T₁ ∧ D.attach T₁ = T₀ ∧ D.IsSubcritical T₁ ∧
    D.attach T₀ = T₁ ∧ D.area T₁ + D.area T₀ ≤ 2 * acrit

/-- A pseudo-dimer `(T₁, T₀)`: as a dimer pair, except that `T₀` does not attach
to `T₁`. -/
def IsPseudoDimer (T₁ T₀ : ι) : Prop :=
  ¬ D.IsObtuse T₀ ∧ ¬ D.IsObtuse T₁ ∧ D.attach T₁ = T₀ ∧ D.IsSubcritical T₁ ∧
    D.attach T₀ ≠ T₁ ∧ D.area T₁ + D.area T₀ ≤ 2 * acrit

/-- `n₊(T₊, 𝒮) = #{T₋ | (T₊, T₋) ∈ 𝒮}`. -/
noncomputable def nPlus (S : ι → ι → Prop) (T : ι) : ℕ := {T' | S T T'}.ncard

/-- `n₋(T₋, 𝒮) = #{T₊ | (T₊, T₋) ∈ 𝒮}`. -/
noncomputable def nMinus (S : ι → ι → Prop) (T : ι) : ℕ := {T' | S T' T}.ncard

/-- `𝒩_obtuse`: `T₋` obtuse, `T₊ ⇒ T₋`, `T₊` nonobtuse with longest edge `≥ 1.72`. -/
def NObtuse (Tp Tm : ι) : Prop :=
  D.IsObtuse Tm ∧ D.attach Tp = Tm ∧ ¬ D.IsObtuse Tp ∧ (1.72 : ℝ) ≤ D.longestEdge Tp

/-- `𝒩_nonobtuse`: `T₋` nonobtuse, `T₊ ⇒ T₋`, `T₊` nonobtuse with longest edge
`≥ 1.72`, and some obtuse `T ⇒ T₋` has `area(T) − n₋(T, 𝒩_obtuse) ε_N ≤ a_crit`. -/
def NNonobtuse (Tp Tm : ι) : Prop :=
  ¬ D.IsObtuse Tm ∧ D.attach Tp = Tm ∧ ¬ D.IsObtuse Tp ∧ (1.72 : ℝ) ≤ D.longestEdge Tp ∧
    ∃ T, D.IsObtuse T ∧ D.attach T = Tm ∧
      D.area T - nMinus D.NObtuse T * epsN ≤ acrit

/-- `𝒩 = 𝒩_obtuse ⊔ 𝒩_nonobtuse` (disjoint: the targets differ in obtuseness). -/
def N (Tp Tm : ι) : Prop := D.NObtuse Tp Tm ∨ D.NNonobtuse Tp Tm

/-- `ℳ`: `(T₊, T₋) ∉ 𝒩`, `T₊ ⇒ T₋`, longest edge of `T₊` at least `1.72`, and a
unique `T₁` with `(T₁, T₊)` a pseudo-dimer. -/
def M (Tp Tm : ι) : Prop :=
  ¬ D.N Tp Tm ∧ D.attach Tp = Tm ∧ (1.72 : ℝ) ≤ D.longestEdge Tp ∧
    ∃! T₁, D.IsPseudoDimer T₁ Tp

/-- The modified area
`b(T) = area(T) + ε_N (n₊(T) − n₋(T)) + ε_M (m₊(T) − m₋(T))`. -/
noncomputable def b (T : ι) : ℝ :=
  D.area T + epsN * ((nPlus D.N T : ℝ) - nMinus D.N T) +
    epsM * ((nPlus D.M T : ℝ) - nMinus D.M T)

/-- `T₁ ⇒_b T₀`: `T₁ ⇒ T₀` and `T₁` is `b`-subcritical. -/
def ArrowB (T₁ T₀ : ι) : Prop := D.attach T₁ = T₀ ∧ D.b T₁ ≤ acrit

/-- The cluster of `T`: its class under `≡_b`, the equivalence relation generated
by `⇒_b`. -/
def cluster (T : ι) : Set ι := {T' | Relation.EqvGen D.ArrowB T T'}

/-- The main inequality (2.13) for a finite set `C` of triangles, with constant `a`:
the average of `b` over `C` is at least `a`. Stated without division. -/
def MainInequality (a : ℝ) (C : Finset ι) : Prop :=
  a * C.card ≤ ∑ T ∈ C, D.b T

/-! ### Simple consequences of the definitions (Lemmas 2.7–2.11) -/

/-- Lemma 2.7. -/
lemma M_nonobtuse {Tp Tm : ι} (h : D.M Tp Tm) : ¬ D.IsObtuse Tp ∧ ¬ D.IsObtuse Tm := by
  sorry

/-- Lemma 2.8: an obtuse triangle only gives area, `b(T) = area(T) − ε_N n₋(T)`. -/
lemma b_of_isObtuse {T : ι} (hT : D.IsObtuse T) :
    D.b T = D.area T - epsN * nMinus D.N T := by
  sorry

/-- Corollary 2.9. -/
lemma exists_arrowB_of_NNonobtuse {Tp Tm : ι} (h : D.NNonobtuse Tp Tm) :
    ∃ T, D.IsObtuse T ∧ D.ArrowB T Tm := by
  sorry

/-- Lemma 2.10. -/
lemma mPlus_eq_zero_of_nPlus_pos {T : ι} (h : 0 < nPlus D.N T) : nPlus D.M T = 0 := by
  sorry

/-- Lemma 2.11. -/
lemma mMinus_eq_zero_of_nMinus_pos {T : ι} (h : 0 < nMinus D.N T) : nMinus D.M T = 0 := by
  sorry

end TriangleData

end PentagonPacking
