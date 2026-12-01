/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Kneser.BorsukUlam
public import Kneser.Connectivity
public import Kneser.NeighborhoodComplex

/-!
# Lovász's Theorem 2: connectivity of `𝒩(G)` bounds the chromatic number

> **Theorem 2.** If `𝒩̃(G)` is `(k - 2)`-connected then `G` is not `k`-colorable.

The printed statement in the journal reads "`(k + 2)`-connected". That is a misprint: the
abstract says `(k - 2)`, the remark after the corollary ("in the case `k = 2`: if the neighborhood
complex of `G` is connected then `G` is not bipartite") needs `(k - 2)`, and so does the proof,
which extends maps `Sʳ⁻¹ → 𝒩̃₁(G)` over `Bʳ` for `r ≤ k - 1`. (The proof's phrase "by the
assumption that `𝒩̃₁(G)` is `k`-connected" has the same misprint.)

In the shifted indexing of `Kneser.ConnectedBelow` (`ConnectedBelow X m` = "`X` is
`(m - 1)`-connected"), `(k - 2)`-connected is `ConnectedBelow _ (k - 1)`, and with `m = k - 1` the
theorem reads: `ConnectedBelow |𝒩(G)| m → ¬ G.Colorable (m + 1)`, i.e. `χ(G) ≥ m + 2`.

## Proof outline (Lovász §2)

1. `exists_nuEquivariant_sphereMap`: for `r ≤ m` there is `φᵣ : Sʳ → 𝒩̃₁(G)` with
   `φᵣ(-x) = ν̃(φᵣ(x))` (equation (2)), built by induction on `r` (equation (3)). The step uses
   `nuEquivariant_succ`, which extends `φᵣ` over the upper hemisphere of `Sʳ⁺¹` and reflects.
2. Given an `(m + 1)`-coloring, the sets `Fᵢ = φₘ⁻¹(𝒩̃ᵢ)` are closed, cover `Sᵐ`, and contain no
   antipodal pair (`Kneser.nuReal_notMem_colorRegion`), contradicting `Borsuk.borsuk_covering`.
-/

@[expose] public noncomputable section

open Metric AbstractSimplicialComplex

namespace Kneser

/-! ### Forgetting the last coordinate -/

/-- `ℝʳ⁺² → ℝʳ⁺¹`, forgetting the last coordinate. -/
def dropLast {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 fun i => x (Fin.castSucc i)

theorem continuous_dropLast {r : ℕ} : Continuous (dropLast (r := r)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (EuclideanSpace.proj (Fin.castSucc i)).continuous)

theorem dropLast_neg {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    dropLast (-x) = -dropLast x := rfl

theorem norm_sq_dropLast {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    ‖dropLast x‖ ^ 2 + x (Fin.last _) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_castSucc (fun i : Fin (r + 2) => x i ^ 2)]
  rfl

theorem norm_dropLast_le_of_mem_sphere {r : ℕ} {x : EuclideanSpace ℝ (Fin (r + 2))}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1) : ‖dropLast x‖ ≤ 1 := by
  have h := norm_sq_dropLast x
  rw [mem_sphere_zero_iff_norm.1 hx] at h
  nlinarith [norm_nonneg (dropLast x), sq_nonneg (x (Fin.last _))]

theorem norm_dropLast_of_mem_sphere {r : ℕ} {x : EuclideanSpace ℝ (Fin (r + 2))}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (r + 2))) 1) (h0 : x (Fin.last _) = 0) :
    ‖dropLast x‖ = 1 := by
  have h := norm_sq_dropLast x
  rw [mem_sphere_zero_iff_norm.1 hx, h0] at h
  nlinarith [norm_nonneg (dropLast x)]

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A map `Sʳ → 𝒩̃₁(G)` satisfying Lovász's equation (2): `φ(-x) = ν̃(φ(x))`. -/
def IsNuEquivariant {r : ℕ} (φ : C(Borsuk.Sphere r, Realization (neighborhoodSubdivision G))) :
    Prop :=
  ∀ x, φ (Borsuk.antipode x) = nuReal G (φ x)

/-- The base case `r = 0`: `φ₀(1) = ν̃(v)`, `φ₀(-1) = ν̃²(v)` for any point `v`. -/
theorem exists_nuEquivariant_zero [Nonempty (Realization (neighborhoodSubdivision G))] :
    ∃ φ : C(Borsuk.Sphere 0, Realization (neighborhoodSubdivision G)), IsNuEquivariant G φ := by
  obtain ⟨v⟩ := ‹Nonempty (Realization (neighborhoodSubdivision G))›
  -- On `S⁰ = {±1}` the only coordinate is nonzero.
  have hne : ∀ x : Borsuk.Sphere 0, x.val 0 ≠ 0 := by
    intro x h
    have hx : ‖x.val‖ = 1 := by simpa [Borsuk.Sphere] using x.property
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, h] at hx
    simp at hx
  let s : Set (Borsuk.Sphere 0) := {x | 0 < x.val 0}
  have hcont : Continuous fun x : Borsuk.Sphere 0 => x.val 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtypeVal
  have hs : IsClopen s := by
    refine ⟨?_, isOpen_lt continuous_const hcont⟩
    have : s = {x | 0 ≤ x.val 0} :=
      Set.ext fun x => ⟨fun h => le_of_lt (show (0 : ℝ) < x.val 0 from h),
        fun h => lt_of_le_of_ne (show (0 : ℝ) ≤ x.val 0 from h) (hne x).symm⟩
    rw [this]
    exact isClosed_le continuous_const hcont
  classical
  refine ⟨⟨s.piecewise (fun _ => nuReal G v) (fun _ => nuReal G (nuReal G v)),
    continuous_const.piecewise (by simp [hs.frontier_eq]) continuous_const⟩, fun x => ?_⟩
  have hax : (Borsuk.antipode x).val 0 = -x.val 0 := rfl
  simp only [ContinuousMap.coe_mk, Set.piecewise, s, Set.mem_ofPred_eq, hax]
  -- `φ₀(1) = ν̃ v` and `φ₀(-1) = ν̃² v`; `ν̃³ = ν̃` closes the loop.
  rcases (hne x).lt_or_gt with h | h
  · simp [h, h.le.not_gt, nuReal_nuReal_nuReal]
  · simp [h, h.le.not_gt]

/-- The inductive step, equation (3). If `𝒩̃₁(G)` is `r`-connected, a `ν̃`-equivariant
`φ : Sʳ → 𝒩̃₁(G)` extends to `ψ : Bʳ⁺¹ → 𝒩̃₁(G)`
(`ConnectedBelow.exists_extension_closedBall`); with `p : Sʳ⁺¹ → Bʳ⁺¹` the projection forgetting
the last coordinate, `φ'(x) = ν̃²(ψ(p x))` if `xᵣ₊₁ ≥ 0` and `ν̃(ψ(p(-x)))` if `xᵣ₊₁ ≤ 0` is a
`ν̃`-equivariant map `Sʳ⁺¹ → 𝒩̃₁(G)` (using `ν̃³ = ν̃`). -/
theorem nuEquivariant_succ {r : ℕ}
    (hconn : ConnectedBelow (Realization (neighborhoodSubdivision G)) (r + 1))
    {φ : C(Borsuk.Sphere r, Realization (neighborhoodSubdivision G))} (hφ : IsNuEquivariant G φ) :
    ∃ φ' : C(Borsuk.Sphere (r + 1), Realization (neighborhoodSubdivision G)),
      IsNuEquivariant G φ' := by
  obtain ⟨ψ, hψ⟩ := hconn.exists_extension_closedBall φ
  -- `P : Sʳ⁺¹ → Bʳ⁺¹` forgets the last coordinate.
  let P : C(Borsuk.Sphere (r + 1), closedBall (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) :=
    ⟨fun x => ⟨dropLast x.val,
        mem_closedBall_zero_iff.2 (norm_dropLast_le_of_mem_sphere x.property)⟩,
      (continuous_dropLast.comp continuous_subtypeVal).subtype_mk _⟩
  let ν := nuReal G
  let A : C(Borsuk.Sphere (r + 1), Realization (neighborhoodSubdivision G)) :=
    ν.comp (ν.comp (ψ.comp P))
  let B : C(Borsuk.Sphere (r + 1), Realization (neighborhoodSubdivision G)) :=
    ν.comp (ψ.comp (P.comp ⟨Borsuk.antipode, (continuous_neg.comp continuous_subtypeVal).subtype_mk
      _⟩))
  let last : C(Borsuk.Sphere (r + 1), ℝ) :=
    ⟨fun x => x.val (Fin.last _), (EuclideanSpace.proj _).continuous.comp continuous_subtypeVal⟩
  -- On the equator, `P x ∈ Sʳ` and `ψ = φ` there; both formulas give `ν̃²(φ(P x))`.
  have hAB : ∀ x, 0 = last x → A x = B x := by
    intro x hx
    have hs : dropLast x.val ∈ Borsuk.Sphere r :=
      mem_sphere_zero_iff_norm.2 (norm_dropLast_of_mem_sphere x.property hx.symm)
    have h1 : ψ (P x) = φ ⟨_, hs⟩ := hψ ⟨_, hs⟩
    have h2 : ψ (P (Borsuk.antipode x)) = φ (Borsuk.antipode ⟨_, hs⟩) := by
      refine (congrArg ψ (Subtype.ext ?_)).trans (hψ (Borsuk.antipode ⟨_, hs⟩))
      exact dropLast_neg x.val
    simp only [A, B, ContinuousMap.comp_apply]
    rw [h1]
    change ν (ν (φ _)) = ν (ψ (P (Borsuk.antipode x)))
    rw [h2, hφ]
  classical
  refine ⟨⟨fun x => if 0 ≤ last x then A x else B x,
    A.continuous.if_le B.continuous continuous_const last.continuous hAB⟩, fun x => ?_⟩
  have hlast : last (Borsuk.antipode x) = -last x := rfl
  have hPa : P (Borsuk.antipode (Borsuk.antipode x)) = P x :=
    congrArg P (Subtype.ext (neg_neg x.val))
  simp only [ContinuousMap.coe_mk, hlast, neg_nonneg]
  rcases lt_trichotomy (last x) 0 with h | h | h
  · -- `x` in the open lower hemisphere: `φ'(-x) = ν̃²(ψ(P(-x))) = ν̃(φ' x)`.
    simp only [h.le, ite_true, h.not_ge, ite_false]
    rfl
  · -- On the equator use `A = B`.
    simp only [h, le_refl, ite_true]
    rw [hAB x h.symm]
    rfl
  · -- `x` in the open upper hemisphere: `φ'(-x) = ν̃(ψ(P x)) = ν̃³(ψ(P x))`.
    simp only [h.not_ge, ite_false, h.le, ite_true]
    change ν (ψ (P (Borsuk.antipode (Borsuk.antipode x)))) = ν (ν (ν (ψ (P x))))
    rw [hPa]
    exact (nuReal_nuReal_nuReal G _).symm

/-- Lovász's maps `φᵣ`, `r = 0, …, m`, when `𝒩̃₁(G)` is `(m - 1)`-connected. -/
theorem exists_nuEquivariant_sphereMap {m : ℕ}
    (hconn : ConnectedBelow (Realization (neighborhoodSubdivision G)) m) {r : ℕ} (hr : r ≤ m) :
    ∃ φ : C(Borsuk.Sphere r, Realization (neighborhoodSubdivision G)), IsNuEquivariant G φ := by
  have := hconn.1
  induction r with
  | zero => exact exists_nuEquivariant_zero G
  | succ r ih =>
    obtain ⟨φ, hφ⟩ := ih (by omega)
    exact nuEquivariant_succ G (hconn.mono hr) hφ

/-- The Borsuk step: a `ν̃`-equivariant map `Sᵐ → 𝒩̃₁(G)` rules out an `(m + 1)`-coloring. -/
theorem not_colorable_of_nuEquivariant {m : ℕ}
    {φ : C(Borsuk.Sphere m, Realization (neighborhoodSubdivision G))} (hφ : IsNuEquivariant G φ) :
    ¬ G.Colorable (m + 1) := by
  rintro ⟨c⟩
  -- `Fᵢ = φ⁻¹(𝒩̃ᵢ)` are closed and cover `Sᵐ`; Borsuk gives an antipodal pair in one of them.
  obtain ⟨i, x, hx, y, hy, hxy⟩ := Borsuk.borsuk_covering (fun i => φ ⁻¹' colorRegion c i)
    (fun i => (isClosed_colorRegion c i).preimage φ.continuous)
    (fun x => exists_mem_colorRegion c (φ x))
  have hy' : y = Borsuk.antipode x := Subtype.ext hxy
  subst hy'
  -- But `φ(-x) = ν̃(φ x)` and `𝒩̃ᵢ ∩ ν̃(𝒩̃ᵢ) = ∅`.
  exact nuReal_notMem_colorRegion c hx (hφ x ▸ hy)

-- TODO(guide): phase 1 caught a misprint in the source. The journal's Theorem 2 reads
-- "`(k + 2)`-connected" (and the proof says "`k`-connected"); the abstract, the `k = 2` remark and
-- the proof all need `(k - 2)`. Our first outline, `Kneser/KneserConjecture.md`, copied the
-- misprint, and it surfaced only when the statement was checked against the base case `k = 2`
-- and the induction range `r ≤ k - 1` of the proof. Stating it with `(k + 2)` would have been a
-- true but much weaker theorem, too weak for Kneser (it would need `𝒩(KG)` to be
-- `(k + 3)`-connected).
omit [Fintype V] in
/-- **Lovász's Theorem 2.** If `𝒩̃(G)` is `(m - 1)`-connected, then `G` is not
`(m + 1)`-colorable, i.e. `χ(G) ≥ m + 2`. (The paper's "`(k - 2)`-connected ⇒ not
`k`-colorable", with `k = m + 1`.) -/
theorem lovasz_theorem2 [Finite V] {m : ℕ}
    (hconn : ConnectedBelow (Realization (neighborhoodComplex G)) m) :
    ¬ G.Colorable (m + 1) := by
  have := Fintype.ofFinite V
  obtain ⟨φ, hφ⟩ := exists_nuEquivariant_sphereMap G
    (hconn.of_homeomorph (neighborhoodSubdivisionHomeomorph G).symm) le_rfl
  exact not_colorable_of_nuEquivariant G hφ

omit [Fintype V] in
/-- **Corollary** (Lovász §1). The neighborhood complex of a finite graph is never contractible. -/
theorem not_contractibleSpace_neighborhoodComplex [Finite V] :
    ¬ ContractibleSpace (Realization (neighborhoodComplex G)) := by
  intro h
  classical
  have := Fintype.ofFinite V
  exact lovasz_theorem2 G (ConnectedBelow.of_contractibleSpace (Fintype.card V))
    (G.colorable_of_fintype.mono (Nat.le_succ _))

end Kneser
