/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.LocalToGlobal
public import AutoformalizationGuide.CaseStudy.PentagonPacking.MainTheorem

/-!
# Periodic packings of optimal density

If something that lowers the density occurs in every disc of a fixed radius, then the density is
strictly smaller than the bound (`exists_grid` and `upperDensity_lt`). We use this twice for a
periodic packing `𝔓` of optimal density.

* `isSaturated_of_optimal`: `𝔓` is saturated. Otherwise the translates of a hole contain
  pentagons of a saturated packing which contains `𝔓`.
* `exists_good_disc`: there are arbitrarily large discs in which all triangles belong to dimer
  pairs. A cluster which is not a dimer pair satisfies the main inequality with an excess, and the
  excess is bounded from below, because the function `b` has finitely many values.

The paper argues on a torus, where equality in the bound gives equality for every cluster at once.
We have triangulations of the plane, which need not be periodic, and so we get large discs instead.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set Metric
open scoped ENNReal

/-! ### Density -/

/-- If every disc of radius `R` contains a point of `Y`, then a square of side `s` contains at
least `s² / (16 R²)` points of `Y`. -/
lemma exists_grid {Y : Set ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ z, ∃ y ∈ Y, dist y z < R) (f : ℂ ≃ᵢ ℂ)
    {s : ℝ} (hs : 4 * R ≤ s) :
    ∃ W : Finset ℂ, (∀ x ∈ W, x ∈ Y ∧ x ∈ box f 0 s) ∧ s ^ 2 ≤ 16 * R ^ 2 * W.card := by
  classical
  choose y hyY hy using h
  set k := ⌊s / (2 * R)⌋₊ with hk
  have hk1 : 2 * R * k ≤ s := by
    have := Nat.floor_le (show 0 ≤ s / (2 * R) from div_nonneg (by linarith) (by linarith))
    rwa [← hk, le_div_iff₀ (by linarith), mul_comm] at this
  have hk2 : s ≤ 4 * R * k := by
    have := Nat.lt_floor_add_one (s / (2 * R))
    rw [← hk, div_lt_iff₀ (by linarith)] at this
    linarith
  let g (p : ℕ × ℕ) : ℂ := y (f ⟨2 * R * p.1 + R, 2 * R * p.2 + R⟩)
  -- The coordinates of the chosen points.
  have hg (p : ℕ × ℕ) : (2 * R * p.1 < (f.symm (g p)).re ∧ (f.symm (g p)).re < 2 * R * (p.1 + 1)) ∧
      2 * R * p.2 < (f.symm (g p)).im ∧ (f.symm (g p)).im < 2 * R * (p.2 + 1) := by
    have h1 : ‖f.symm (g p) - ⟨2 * R * p.1 + R, 2 * R * p.2 + R⟩‖ < R := by
      rw [← dist_eq_norm, ← f.dist_eq, f.apply_symm_apply]; exact hy _
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)
    simp only [Complex.sub_re, Complex.sub_im] at h2 h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have cell {i j : ℕ} {x : ℝ} (h1 : 2 * R * i < x) (h2 : x < 2 * R * (j + 1)) : i ≤ j := by
    have : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_left (h1.trans h2) (by linarith)
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hinj : Function.Injective g := by
    intro p p' he
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hg p
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hg p'
    rw [← he] at b1 b2 b3 b4
    exact Prod.ext ((cell a1 b2).antisymm (cell b1 a2)) ((cell a3 b4).antisymm (cell b3 a4))
  refine ⟨((Finset.range k) ×ˢ (Finset.range k)).image g, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hg p
    have c1 : (p.1 : ℝ) + 1 ≤ k := by exact_mod_cast hp.1
    have c2 : (p.2 : ℝ) + 1 ≤ k := by exact_mod_cast hp.2
    have c3 : 2 * R * (p.1 + 1) ≤ 2 * R * k := mul_le_mul_of_nonneg_left c1 (by linarith)
    have c4 : 2 * R * (p.2 + 1) ≤ 2 * R * k := mul_le_mul_of_nonneg_left c2 (by linarith)
    have c5 : 0 ≤ 2 * R * p.1 := by positivity
    have c6 : 0 ≤ 2 * R * p.2 := by positivity
    exact ⟨hyY _, mem_box.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range]
    push_cast
    have := pow_le_pow_left₀ (by linarith) hk2 2
    linarith [show (4 * R * k) ^ 2 = 16 * R ^ 2 * (k * k) by ring]

lemma finite_centers_box {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (f : ℂ ≃ᵢ ℂ) (s : ℝ) :
    (centers 𝔓 ∩ box f 0 s).Finite := by
  refine (finite_centers_inter h𝔓 (f 0) (2 * s)).subset fun x hx ↦ ⟨hx.1, ?_⟩
  have h1 := mem_box.1 hx.2
  rw [mem_closedBall, ← f.symm.dist_eq, f.symm_apply_apply, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg h1.1.1, abs_of_nonneg h1.2.1]; linarith

/-- If the bound for the number of centres in a large square can be improved by a multiple of the
area of the square, then the upper density is strictly smaller than the bound. -/
lemma upperDensity_lt {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) {a c M s₀ : ℝ} (ha : 0 < a)
    (hc : 0 < c) (h : ∀ (f : ℂ ≃ᵢ ℂ) (s : ℝ), s₀ ≤ s → ∀ V : Finset ℂ,
      (∀ x, x ∈ V ↔ x ∈ centers 𝔓 ∧ x ∈ box f 0 s) →
        2 * a * V.card + c * s ^ 2 ≤ s ^ 2 + M * s) :
    upperDensity 𝔓 < ENNReal.ofReal (areaP / (2 * a)) := by
  have hP : 0 < areaP := areaP_pos
  have hb : 0 < areaP / (2 * a) := by positivity
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hb).2
    (show (1 - c / 2) * (areaP / (2 * a)) < areaP / (2 * a) by nlinarith))
  refine (iInf_le _ (max s₀ (2 * M / c))).trans
    (iSup_le fun f ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hs0 ↦ ?_)
  have hV : ∀ x, x ∈ (finite_centers_box h𝔓 f s).toFinset ↔ x ∈ centers 𝔓 ∧ x ∈ box f 0 s :=
    fun x ↦ by simp
  refine (windowDensity_le Subset.rfl h𝔓 f hs0 hV).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := h f s ((le_max_left _ _).trans hs) _ hV
  have h2 : 2 * M / c ≤ s := (le_max_right _ _).trans hs
  rw [div_le_iff₀ hc] at h2
  have h3 : 2 * a * (finite_centers_box h𝔓 f s).toFinset.card ≤ (1 - c / 2) * s ^ 2 := by
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have e : (1 - c / 2) * (areaP / (2 * a)) * s ^ 2 =
      (1 - c / 2) * s ^ 2 / (2 * a) * areaP := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hP.le
  rw [le_div_iff₀ (by positivity)]; linarith

lemma isNice {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (hsat : IsSaturated 𝔓)
    (D : DelaunayTriangulation (centers 𝔓)) : D.IsNice :=
  ⟨finite_centers_inter h𝔓, fun x hx y hy hxy ↦ by
    linarith [two_kappa_le_dist h𝔓 hx hy hxy, kappa_bounds.1], circumradius_le_two h𝔓 hsat D⟩

/-- The error term of `window_bound` for clusters with at most four triangles. -/
lemma window_error {s : ℝ} (hs : 8 ≤ s) :
    (s + 8 * (4 : ℕ)) ^ 2 + 8 * ((s + 8 * (4 : ℕ)) ^ 2 - (s - 8) ^ 2) ≤ s ^ 2 + 1800 * s := by
  push_cast; nlinarith

/-! ### Saturation -/

/-- A pentagon congruent to `P`, moved by a translation. -/
lemma IsUnitPentagon.translate {P : Set ℂ} (h : IsUnitPentagon P) (g : ℂ) :
    IsUnitPentagon ((g + ·) '' P) := by
  obtain ⟨Q, rfl⟩ := h.exists_placed
  rw [Placed.translate]; exact Placed.isUnitPentagon _

/-- A periodic packing of optimal density is saturated. -/
theorem isSaturated_of_optimal (H : Calculations) {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hper : IsPeriodic 𝔓) (hopt : upperDensity 𝔓 = ENNReal.ofReal iceRayDensity) :
    IsSaturated 𝔓 := by
  classical
  intro Q hQ
  by_contra! hno
  obtain ⟨Q, rfl⟩ := hQ.exists_placed
  obtain ⟨u, v, hli, hp⟩ := hper
  obtain ⟨𝔔, hsub, h𝔔, hsat⟩ := exists_saturated h𝔓
  obtain ⟨D⟩ := exists_delaunayTriangulation h𝔔 hsat
  set R := ‖u‖ + ‖v‖ + 2 with hR
  have hR0 : 0 < R := by positivity
  have hcsub : centers 𝔓 ⊆ centers 𝔔 := fun x hx ↦ by
    obtain ⟨P, hP, rfl⟩ := mem_centers.1 hx
    exact mem_centers.2 ⟨P, hsub hP, rfl⟩
  -- Near every point there is a centre of `𝔔` which is not a centre of `𝔓`.
  have hextra (z : ℂ) : ∃ y ∈ centers 𝔔 \ centers 𝔓, dist y z < R := by
    obtain ⟨m, n, hmn⟩ := exists_lattice_near hli (z - Q.center)
    set g : ℂ := m * u + n * v with hg
    obtain ⟨P, hP, w, hw1, hw2⟩ := hsat _ (Q.isUnitPentagon.translate g)
    obtain ⟨P, rfl⟩ := (h𝔔.isUnitPentagon P hP).exists_placed
    refine ⟨P.center, ⟨mem_centers.2 ⟨P, hP, rfl⟩, fun hc ↦ ?_⟩, ?_⟩
    · obtain ⟨P', hP', hc'⟩ := mem_centers.1 hc
      have hPP : P'.toSet = P.toSet := by
        by_contra hne
        have := Placed.two_kappa_le_dist (h𝔔.disjoint_interior (hsub hP') hP hne)
        rw [hc', dist_self] at this
        linarith [kappa_bounds.1]
      rw [hPP] at hP'
      -- The translate of `P` by `-g` belongs to `𝔓` and overlaps with `Q`.
      have h1 := (translate_lattice (fun P ↦ (hp P).1) (fun P ↦ (hp P).2) (-m) (-n) _).2 hP'
      have hint (h : ℂ) (S : Set ℂ) : interior ((h + ·) '' S) = (h + ·) '' interior S :=
        ((Homeomorph.addLeft h).image_interior S).symm
      have e : (((-m : ℤ) : ℂ) * u + ((-n : ℤ) : ℂ) * v) = -g := by rw [hg]; push_cast; ring
      rw [e] at h1
      have h2 := hno _ h1
      rw [hint] at h2
      rw [hint] at hw2
      obtain ⟨w', hw', rfl⟩ := hw2
      have : w' ∈ (-g + ·) '' interior P.toSet ∩ interior Q.toSet :=
        ⟨⟨g + w', hw1, by change -g + (g + w') = w'; ring⟩, hw'⟩
      rw [h2] at this; exact this
    · rw [Placed.translate] at hw2
      have h1 := interior_mono P.toSet_subset hw1
      have h2 := interior_mono (Placed.toSet_subset _) hw2
      rw [interior_closedBall _ one_ne_zero, mem_ball] at h1 h2
      have h3 : dist (g + Q.center) z ≤ ‖u‖ + ‖v‖ := by
        rw [dist_comm, dist_eq_norm]
        have : z - (g + Q.center) = z - Q.center - g := by ring
        rw [this]; exact hmn
      have h4 := dist_triangle_left P.center (g + Q.center) w
      have h5 := dist_triangle P.center (g + Q.center) z
      change dist w (g + Q.center) < 1 at h2
      linarith
  have hlt := upperDensity_lt h𝔓 acrit_pos (c := 2 * acrit / (16 * R ^ 2)) (M := 1800)
    (s₀ := max 8 (4 * R)) (by have := acrit_pos; positivity) (fun f s hs V hV ↦ by
      have hs8 := (le_max_left _ _).trans hs
      obtain ⟨W, hW, hWc⟩ := exists_grid hR0 hextra f ((le_max_right _ _).trans hs)
      have hV' : ∀ x, x ∈ (finite_centers_box h𝔔 f s).toFinset ↔
          x ∈ centers 𝔔 ∧ x ∈ box f 0 s := fun x ↦ by simp
      have h1 := (window_bound (isNice h𝔔 hsat D) acrit_pos.le
        (clustersSatisfyMainInequality_acrit H 𝔔 h𝔔 hsat D) f hs8 hV').trans (window_error hs8)
      have h2 : V.card + W.card ≤ (finite_centers_box h𝔔 f s).toFinset.card := by
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card fun x hx ↦ (hV' x).2 ?_
          rcases Finset.mem_union.1 hx with hx | hx
          · exact ⟨hcsub ((hV x).1 hx).1, ((hV x).1 hx).2⟩
          · exact ⟨(hW x hx).1.1, (hW x hx).2⟩
        · exact Finset.disjoint_left.2 fun x hx hx' ↦ (hW x hx').1.2 ((hV x).1 hx).1
      have h3 : (V.card + W.card : ℝ) ≤ (finite_centers_box h𝔔 f s).toFinset.card := by
        exact_mod_cast h2
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith [acrit_pos] : 0 ≤ 2 * acrit)
      have h5 : 2 * acrit / (16 * R ^ 2) * s ^ 2 ≤ 2 * acrit * W.card := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hWc (by linarith [acrit_pos] : 0 ≤ 2 * acrit)
        linarith
      linarith)
  rw [hopt, areaP_div_two_acrit] at hlt
  exact lt_irrefl _ hlt

/-! ### Finitely many values -/

lemma exists_gap {A : Set ℝ} (hA : A.Finite) : ∃ δ > 0, ∀ a ∈ A, 0 < a → δ ≤ a := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a A _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : 0 < a
    · refine ⟨min δ a, lt_min hδ ha, ?_⟩
      rintro b (rfl | hb) h0
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h b hb h0)
    · refine ⟨δ, hδ, ?_⟩
      rintro b (rfl | hb) h0
      · exact absurd h0 ha
      · exact h b hb h0

/-- If `g` has finitely many values, then so has the sum of `g` over the sets with `k`
elements. -/
lemma finite_sums {ι : Type*} {g : ι → ℝ} (hg : (range g).Finite) (k : ℕ) :
    {x | ∃ C : Finset ι, C.card = k ∧ x = ∑ S ∈ C, g S}.Finite := by
  classical
  induction k with
  | zero =>
    refine (finite_singleton (0 : ℝ)).subset ?_
    rintro x ⟨C, hC, rfl⟩
    rw [Finset.card_eq_zero.1 hC]; simp
  | succ k ih =>
    refine (hg.image2 (· + ·) ih).subset ?_
    rintro x ⟨C, hC, rfl⟩
    obtain ⟨a, C', ha, rfl, hC'⟩ := Finset.card_eq_succ.1 hC
    exact ⟨g a, ⟨a, rfl⟩, _, ⟨C', hC', rfl⟩, (Finset.sum_insert ha).symm⟩

section

variable {X : Set ℂ} {D : DelaunayTriangulation X}

/-- The triangles of a Delaunay triangulation of a periodic set have finitely many areas. -/
lemma finite_range_area (hD : D.IsNice) {u v : ℂ} (hli : LinearIndependent ℝ ![u, v])
    (hX : ∀ m n : ℤ, ∀ x ∈ X, m * u + n * v + x ∈ X) :
    (range D.toTriangleData.area).Finite := by
  have hF := hD.finite 0 (‖u‖ + ‖v‖ + 4)
  refine (((hF.prod hF).prod hF).image
    fun p : (ℂ × ℂ) × ℂ ↦ cross p.1.1 p.1.2 p.2 / 2).subset ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨m, n, hmn⟩ := exists_lattice_near hli (D.pt T 0)
  set g : ℂ := ((-m : ℤ) : ℂ) * u + ((-n : ℤ) : ℂ) * v with hg
  have mem (i : Fin 3) : g + D.pt T i ∈ X ∩ closedBall 0 (‖u‖ + ‖v‖ + 4) := by
    refine ⟨hX _ _ _ (D.pt_mem T i), ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 := hD.dist_hull (DelaunayTriangulation.pt_mem_hull T i)
      (DelaunayTriangulation.pt_mem_hull T 0)
    rw [dist_eq_norm] at h1
    have e : g + D.pt T i = (D.pt T 0 - (m * u + n * v)) + (D.pt T i - D.pt T 0) := by
      rw [hg]; push_cast; ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hmn h1)
  refine ⟨((g + D.pt T 0, g + D.pt T 1), g + D.pt T 2), ⟨⟨mem 0, mem 1⟩, mem 2⟩, ?_⟩
  change cross _ _ _ / 2 = (volume (D.hull T)).toReal
  rw [D.area_eq_cross]
  simp only [cross, Complex.add_re, Complex.add_im]; ring

/-- The numbers `n₊` and `n₋` are at most `3`. -/
lemma ncard_le_three {S : D.ι → D.ι → Prop}
    (hS : ∀ T T', S T T' → D.toTriangleData.attach T = T') (T : D.ι) :
    TriangleData.nPlus S T ≤ 3 ∧ TriangleData.nMinus S T ≤ 3 := by
  constructor
  · refine (ncard_le_ncard (t := {D.toTriangleData.attach T}) (fun T' h ↦ (hS _ _ h).symm)
      (finite_singleton _)).trans ?_
    rw [ncard_singleton]; norm_num
  · have h1 : {T' | S T' T} ⊆ D.nb T '' univ := by
      intro T' h
      have := hS _ _ h
      change D.nb T' (D.long T') = T at this
      exact ⟨D.ret T' (D.long T'), mem_univ _, by rw [← this]; exact D.nb_ret _ _⟩
    refine (ncard_le_ncard h1 (toFinite _)).trans ((ncard_image_le (toFinite _)).trans ?_)
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If the area has finitely many values, then so has `b`. -/
lemma finite_range_b (h : (range D.toTriangleData.area).Finite) :
    (range D.toTriangleData.b).Finite := by
  have hI : (Icc (0 : ℕ) 3).Finite := finite_Icc _ _
  refine ((h.prod ((hI.prod hI).prod (hI.prod hI))).image
    fun p : ℝ × (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1 + epsN * ((p.2.1.1 : ℝ) - p.2.1.2) +
      epsM * ((p.2.2.1 : ℝ) - p.2.2.2)).subset ?_
  rintro _ ⟨T, rfl⟩
  have h1 := ncard_le_three (D := D) (S := D.toTriangleData.N) (fun _ _ h ↦ h.attach_eq) T
  have h2 := ncard_le_three (D := D) (S := D.toTriangleData.M) (fun _ _ h ↦ h.2.1) T
  exact ⟨⟨D.toTriangleData.area T, ⟨_, _⟩, ⟨_, _⟩⟩,
    ⟨⟨T, rfl⟩, ⟨⟨Nat.zero_le _, h1.1⟩, ⟨Nat.zero_le _, h1.2⟩⟩,
      ⟨⟨Nat.zero_le _, h2.1⟩, ⟨Nat.zero_le _, h2.2⟩⟩⟩, rfl⟩

end

/-- The centres of a periodic packing are invariant under the lattice. -/
lemma centers_lattice {𝔓 : Set (Set ℂ)} {u v : ℂ} (hu : ∀ P, (u + ·) '' P ∈ 𝔓 ↔ P ∈ 𝔓)
    (hv : ∀ P, (v + ·) '' P ∈ 𝔓 ↔ P ∈ 𝔓) (m n : ℤ) {x : ℂ} (hx : x ∈ centers 𝔓) :
    m * u + n * v + x ∈ centers 𝔓 := by
  obtain ⟨P, hP, rfl⟩ := mem_centers.1 hx
  have := (translate_lattice hu hv m n _).2 hP
  rw [Placed.translate] at this
  exact mem_centers.2 ⟨_, this, rfl⟩

/-! ### Large discs of dimer pairs -/

/-- In a saturated periodic packing of optimal density there are arbitrarily large discs in which
all triangles belong to dimer pairs. -/
theorem exists_good_disc (H : Calculations) {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hper : IsPeriodic 𝔓) (hopt : upperDensity 𝔓 = ENNReal.ofReal iceRayDensity)
    (hsat : IsSaturated 𝔓) (D : DelaunayTriangulation (centers 𝔓)) {pent : ℂ → Placed}
    (hp1 : ∀ c ∈ centers 𝔓, (pent c).toSet ∈ 𝔓) (hp2 : ∀ c ∈ centers 𝔓, (pent c).center = c)
    {R : ℝ} (hR : 0 < R) :
    ∃ z, ∀ T, dist (D.pt T 0) z < R → ∃ S, D.toTriangleData.IsDimerPair T S := by
  classical
  by_contra! hbad
  obtain ⟨u, v, hli, hp⟩ := hper
  have hD := isNice h𝔓 hsat D
  have hfin := finite_range_b (finite_range_area hD hli fun m n x hx ↦
    centers_lattice (fun P ↦ (hp P).1) (fun P ↦ (hp P).2) m n hx)
  -- The excess `δ` of the clusters which are not dimer pairs.
  obtain ⟨δ, hδ, hgap⟩ := exists_gap ((finite_Iic 4).biUnion fun k _ ↦
    (finite_sums hfin k).image fun x ↦ x - acrit * k)
  set w : D.ι → ℝ := fun T ↦ if ∃ S, D.toTriangleData.IsDimerPair T S then 0 else δ / 4 with hw
  have hw0 (T : D.ι) : 0 ≤ w T := by simp only [hw]; split_ifs <;> linarith
  have hw1 (T : D.ι) : w T ≤ δ / 4 := by simp only [hw]; split_ifs <;> linarith
  have hcl (T : D.ι) : ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ 4 ∧
      acrit * C.card + ∑ S ∈ C, w S ≤ ∑ S ∈ C, D.toTriangleData.b S := by
    obtain ⟨C, h1, h2, h3, h4⟩ := exists_finset_strict_or_dimer H.computerResults
      (dimerTheorem H.computerResults H.toDimerComputations) h𝔓 hsat D hp1 hp2 T
    refine ⟨C, h1, h2, ?_⟩
    rcases h4 with h4 | h4
    · have h5 := hgap (∑ S ∈ C, D.toTriangleData.b S - acrit * C.card)
        (mem_biUnion (x := C.card) h2 ⟨_, ⟨C, rfl, rfl⟩, rfl⟩) (by linarith)
      have h6 : ∑ S ∈ C, w S ≤ C.card * (δ / 4) := by
        rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun S _ ↦ hw1 S
      have h7 : (C.card : ℝ) ≤ 4 := by exact_mod_cast h2
      nlinarith
    · rw [Finset.sum_eq_zero fun S hS ↦ by simp only [hw]; exact ite_eq_left (h4 S hS), add_zero]
      exact h3
  -- Every disc of radius `R` contains the vertex `0` of a triangle with positive weight.
  have hY (z : ℂ) : ∃ y ∈ {y | ∃ T, D.pt T 0 = y ∧ w T = δ / 4}, dist y z < R := by
    obtain ⟨T, hT, hT'⟩ := hbad z
    exact ⟨_, ⟨T, rfl, by simp only [hw]; exact ite_eq_right (by push Not; exact hT')⟩, hT⟩
  have : Nonempty D.ι := ⟨(DelaunayTriangulation.exists_mem_hull (D := D) 0).choose⟩
  have hlt := upperDensity_lt h𝔓 acrit_pos (c := δ / 4 / (16 * R ^ 2)) (M := 1800)
    (s₀ := max 8 (4 * R)) (by positivity) (fun f s hs V hV ↦ by
      have hs8 := (le_max_left _ _).trans hs
      obtain ⟨W, hW, hWc⟩ := exists_grid hR hY f ((le_max_right _ _).trans hs)
      choose! t ht ht' using fun y (hy : y ∈ W) ↦ (hW y hy).1
      have hinj : Set.InjOn t W := fun y hy y' hy' he ↦ by rw [← ht y hy, he, ht y' hy']
      have h1 := (window_bound_weighted hD acrit_pos.le hw0 hcl f hs8 hV (W := W.image t) (by
        intro T hT
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hT
        rw [ht y hy, ← ht y hy]
        exact (hV _).2 ⟨D.pt_mem _ _, by rw [ht y hy]; exact (hW y hy).2⟩)).trans
        (window_error hs8)
      rw [Finset.sum_image hinj, Finset.sum_congr rfl ht', Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : δ / 4 / (16 * R ^ 2) * s ^ 2 ≤ W.card * (δ / 4) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hWc (by linarith : 0 ≤ δ / 4)
        linarith
      linarith)
  rw [hopt, areaP_div_two_acrit] at hlt
  exact lt_irrefl _ hlt

end PentagonPacking
