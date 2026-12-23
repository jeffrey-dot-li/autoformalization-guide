/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Cardinal.Subfield
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Planar

/-!
# A generic height function on a countable set of points

Used to break ties among cocircular points in the construction of Delaunay triangulations.
-/

@[expose] public section

namespace PentagonPacking

open Set

private lemma countable_subfield_closure {S : Set ℝ} (hS : S.Countable) :
    Countable (Subfield.closure S) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  refine le_trans (Subfield.cardinalMk_closure_le_max S) ?_
  have hS' : Cardinal.mk (↑S : Type) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.Countable.to_subtype hS)
  rw [max_eq_right hS']

private lemma cross_mem_subfield (K : Subfield ℝ) {a b c : ℂ}
    (ha : a.re ∈ K) (hai : a.im ∈ K)
    (hb : b.re ∈ K) (hbi : b.im ∈ K)
    (hc : c.re ∈ K) (hci : c.im ∈ K) :
    cross a b c ∈ K := by
  unfold cross
  exact K.sub_mem
    (K.mul_mem (K.sub_mem hb ha) (K.sub_mem hci hai))
    (K.mul_mem (K.sub_mem hbi hai) (K.sub_mem hc ha))

/-- On a countable set of points there is an injective height function such that no four
different points, three of them not collinear, have coplanar lifts. -/
theorem exists_generic_height {X : Set ℂ} (hX : X.Countable) :
    ∃ ω : ℂ → ℝ, InjOn ω X ∧ ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ x ∈ X, cross a b c ≠ 0 →
      x ≠ a → x ≠ b → x ≠ c →
      cross a b c * ω x ≠ cross b c x * ω a + cross c a x * ω b + cross a b x * ω c := by
  classical
  let S : Set ℝ := Complex.re '' X ∪ Complex.im '' X
  have hS : S.Countable :=
    (hX.image Complex.re).union (hX.image Complex.im)
  let K : Subfield ℝ := Subfield.closure S
  have hK_countable : Countable K := countable_subfield_closure hS
  let ι := Module.Free.ChooseBasisIndex K ℝ
  let B : Module.Basis ι K ℝ := Module.Free.chooseBasis K ℝ
  have hι_infinite : Infinite ι := by
    by_contra h
    have : Finite ι := Finite.of_not_infinite h
    have : Countable ι := Finite.to_countable
    have : Countable (ι →₀ K) := inferInstance
    have hR : Countable ℝ :=
      Countable.of_equiv (ι →₀ K) B.repr.toEquiv.symm
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR)
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat (X : Type) hX.to_subtype
  let ν : ℕ ↪ ι := Infinite.natEmbedding ι
  let ω : ℂ → ℝ := fun z =>
    if hz : z ∈ X then B (ν (e ⟨z, hz⟩)) else 0
  refine ⟨ω, ?_, ?_⟩
  · intro z hz w hw hzw
    have hzw' : B (ν (e ⟨z, hz⟩)) = B (ν (e ⟨w, hw⟩)) := by
      simpa [ω, hz, hw] using hzw
    have h1 : ν (e ⟨z, hz⟩) = ν (e ⟨w, hw⟩) := B.injective hzw'
    have h2 : e ⟨z, hz⟩ = e ⟨w, hw⟩ := ν.injective h1
    have h3 : (⟨z, hz⟩ : X) = ⟨w, hw⟩ := he h2
    exact congrArg Subtype.val h3
  · intro a ha b hb c hc x hx hcross hxa hxb hxc heq
    have hsub : S ⊆ (K : Set ℝ) := Subfield.subset_closure
    have coord_mem : ∀ z ∈ X, z.re ∈ K ∧ z.im ∈ K := by
      intro z hz
      exact ⟨hsub (Or.inl ⟨z, hz, rfl⟩), hsub (Or.inr ⟨z, hz, rfl⟩)⟩
    have hma := coord_mem a ha
    have hmb := coord_mem b hb
    have hmc := coord_mem c hc
    have hmx := coord_mem x hx
    have hm_abc : cross a b c ∈ K :=
      cross_mem_subfield K hma.1 hma.2 hmb.1 hmb.2 hmc.1 hmc.2
    have hm_bcx : cross b c x ∈ K :=
      cross_mem_subfield K hmb.1 hmb.2 hmc.1 hmc.2 hmx.1 hmx.2
    have hm_cax : cross c a x ∈ K :=
      cross_mem_subfield K hmc.1 hmc.2 hma.1 hma.2 hmx.1 hmx.2
    have hm_abx : cross a b x ∈ K :=
      cross_mem_subfield K hma.1 hma.2 hmb.1 hmb.2 hmx.1 hmx.2
    have hab : a ≠ b := by
      intro h
      apply hcross
      subst h
      unfold cross
      ring
    have hbc : b ≠ c := by
      intro h
      apply hcross
      subst h
      unfold cross
      ring
    have hac : a ≠ c := by
      intro h
      apply hcross
      subst h
      unfold cross
      ring
    let ia : ι := ν (e ⟨a, ha⟩)
    let ib : ι := ν (e ⟨b, hb⟩)
    let ic : ι := ν (e ⟨c, hc⟩)
    let ix : ι := ν (e ⟨x, hx⟩)
    have hinj : ∀ {z w : ℂ} (hz : z ∈ X) (hw : w ∈ X),
        ν (e ⟨z, hz⟩) = ν (e ⟨w, hw⟩) → z = w := by
      intro z w hz hw h
      exact congrArg Subtype.val (he (ν.injective h))
    have hωa : ω a = B ia := by simp [ω, ia, ha]
    have hωb : ω b = B ib := by simp [ω, ib, hb]
    have hωc : ω c = B ic := by simp [ω, ic, hc]
    have hωx : ω x = B ix := by simp [ω, ix, hx]
    have hiab : ia ≠ ib := fun h => hab (hinj ha hb h)
    have hiac : ia ≠ ic := fun h => hac (hinj ha hc h)
    have hiax : ia ≠ ix := fun h => hxa (hinj ha hx h).symm
    have hibc : ib ≠ ic := fun h => hbc (hinj hb hc h)
    have hibx : ib ≠ ix := fun h => hxb (hinj hb hx h).symm
    have hicx : ic ≠ ix := fun h => hxc (hinj hc hx h).symm
    let f : Fin 4 → ι := ![ia, ib, ic, ix]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hli : LinearIndependent K (⇑B ∘ f) := B.linearIndependent.comp f hf
    let g : Fin 4 → K :=
      ![⟨-cross b c x, K.neg_mem hm_bcx⟩,
        ⟨-cross c a x, K.neg_mem hm_cax⟩,
        ⟨-cross a b x, K.neg_mem hm_abx⟩,
        ⟨cross a b c, hm_abc⟩]
    have heq' : cross a b c * B ix =
        cross b c x * B ia + cross c a x * B ib + cross a b x * B ic := by
      simpa [hωa, hωb, hωc, hωx] using heq
    have hsum : ∑ i, g i • (⇑B ∘ f) i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Function.comp_apply, f, g, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val]
      simp only [Subfield.smul_def, smul_eq_mul, neg_mul]
      linear_combination heq'
    have hg3 : g 3 = 0 := (Fintype.linearIndependent_iff.mp hli) g hsum 3
    have hzero : cross a b c = 0 := by
      simpa [g] using congrArg Subtype.val hg3
    exact hcross hzero

end PentagonPacking
