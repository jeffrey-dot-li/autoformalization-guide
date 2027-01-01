# Case study: Hales–Kusner, packings of regular pentagons

Status, 2026-12-31: both parts of Theorem 1.1 are proved, assuming the computer calculations as one
explicit hypothesis. A separate file proves this hypothesis with `native_decide`. There is no `sorry`.

```lean
theorem upperDensity_le_iceRayDensity (H : SeparatedCalculations)
    {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal iceRayDensity

theorem iceRayUniqueness (H : SeparatedCalculations) : IceRayUniqueness
```

`iceRayDensity` is `(5 − √5)/3`. `IceRayUniqueness` says that every periodic packing with this
upper density is the image of the ice-ray under an isometry of the plane. Both theorems depend on
the axioms `propext`, `Classical.choice` and `Quot.sound` only.

`NativeCalculations.lean` has the same theorems without the hypothesis:

```lean
theorem separatedCalculations_native : SeparatedCalculations

theorem upperDensity_le_iceRayDensity_native {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal iceRayDensity

theorem iceRayUniqueness_native : IceRayUniqueness
```

These depend on 93 more axioms, one for each use of `native_decide`. Each axiom says that a compiled
program returned `true`. So here one has to trust the compiler and the runtime of Lean, and not only
its kernel. The default build does not include this file, because the searches take more than 40 hours
of processor time.

## Source

| | |
| --- | --- |
| Paper | Thomas Hales and Wöden Kusner, *Packings of regular pentagons in the plane*, arXiv:1602.07220 |
| Version used | manuscript v010, `paper/pentagon_v010.tex` (5,674 lines, 77 pages) |
| Repository | `thalesant/publications-of-thomas-hales`, `geometry/packings-of-regular-pentagons/pentagon_code`, commit `67d9aef6ef33` |
| Survey | <https://formalization-survey.vercel.app/survey/0oqKWSD_wIW2> |

We use v010, not arXiv v2 (2016). The repository's
`docs/pentagon_changes_2016v2_to_v010.md` lists statements that were repaired or
withdrawn between the two. Printed numbers below come from `paper/label-map.json`.

## What is assumed

`SeparatedCalculations` (`SeparatedCalculations.lean`) has 8 fields. Each is a statement about at most
three triangles with at most five pentagons. None of them mentions packings, Delaunay triangulations
or clusters. `O2C` means that the outer pentagon of a triangle touches the other two.

| Field | Paper | Configurations |
| --- | --- | --- |
| `pseudo_shared`, `pseudo_egressive` | Lemmas 5.1, 5.2 | `T₁` is `O2C` |
| `pseudo_area` | Lemma 5.4 | both are `O2C` |
| `pseudo_area3` | Lemma 5.5 | `T₁` and `T₂` are `O2C`, the area of `T₂` is at most `a_crit + 2 ε_M`, and the edge of `T₀` at `T₂` is longer than 1.8 |
| `pent3` | §5 | the two attached triangles are `O2C` |
| `pent4_hinge` | replaces `pent4` of §5 | the two attached triangles are `O2C`, and the edges of `T₀` are at least 1.72 |
| `not_large` | §5, `large` | `T₁` is `O2C` |
| `near_ice_ray` | replaces the computations of §6 | dimer pairs in which both triangles are `O2C` |

- The fields are not the computations of the paper. They are chosen for a different search, which
  needs fewer contacts (see `HANDOFF.md`). The authors' code is not used.
- Each field is reduced to a search on integers by a theorem with the three standard axioms
  (`pseudo_area_of_search` and so on). Only the run of the search uses `native_decide`.
- The calculations for Lemmas 4.9 and 4.11 and for stage 2 of §6 are not fields. They are proved with
  interval arithmetic which the kernel evaluates.
- `not_large` is stated for edges of length at least 1.8. The lemma in the paper has a strict
  inequality, but its proof in Appendix B uses the weak one.

Until 2026-12-31 the hypothesis was `Calculations` (`Calculations.lean`), with 10 fields which are
closer to the paper. The reductions from it are still in `Squeeze.lean`, `PseudoDimerArea.lean`,
`ThreeTriangles.lean` and `ReductionTheorem.lean`, but the main theorems do not use them.

## What is proved

| Paper | Lean | File |
| --- | --- | --- |
| constants, `a_crit = (3/16)√(5(5+2√5))`, `area_P / (2 a_crit) = (5−√5)/3` | `acrit_eq`, `areaP_div_two_acrit` | `Constants.lean` |
| area of the pentagon | `volume_stdPentagon` | `PentagonArea.lean` |
| every packing is contained in a saturated one | `exists_saturated` | `Window.lean` |
| circumradius ≤ 2, edges ≥ 2κ (§1) | `circumradius_le_two`, `two_kappa_le_dist` | `Delaunay.lean` |
| existence of Delaunay triangulations | `exists_delaunayTriangulation` | `DelaunayExistence.lean` |
| Lemmas 2.7, 2.8, Cor. 2.9, Lemmas 2.10, 2.11 | `M_nonobtuse`, `b_of_isObtuse`, … | `Clusters.lean` |
| Lemma 2.12 (no hypothesis on calculations) | `upperDensity_le_of_mainInequality` | `Counting.lean`, `Window.lean`, `MainTheorem.lean` |
| Lemmas 4.2, 4.6 and the area bounds of §4 that are used | | `Heron.lean`, `Dimers.lean`, `DimerMinimum.lean` |
| Lemma 4.8 | `LockedBy.face_le` | `ShortTriangle.lean` |
| Appendix A.1, coordinates of two pentagons in contact | `nonOverlap_and_touch_iff`, `ContactAt.dist_eq` | `ContactCoordinates.lean` |
| §3 and Appendix A, the five types of triple contact, their lengths and domains (with Lemma A.5) | `exists_contactType`, `ContactType.Has.dist_eq`, `ContactType.Has.mem_domain` | `TripleContactTypes.lean` |
| Lemma 4.9 (no hypothesis on calculations) | `PTriangle.acrit_lt_area_of_short` | `Reduction.lean` |
| reduction of Lemma 4.9 to triple contact | `Short.exists_triple_contact` | `ShortTriangle.lean` |
| Lemma 4.9 for triple contact, by computation: some edge is longer than 1.72 | `PTriangle.TripleContact.exists_len_gt`, `acrit_lt_of_short` | `IntervalArithmetic.lean`, `ShortTripleContact.lean` |
| Lemma 4.11 (no hypothesis on calculations) | `PTriangle.aZero_lt_area` | `Reduction.lean` |
| reduction of Lemma 4.11 to triple contact | `Apex.exists_triple_contact` | `AcuteTriangle.lean` |
| Lemma 4.11 for triple contact, by computation | `aZero_lt` | `IntervalArithmetic.lean`, `NonobtuseTripleContact.lean` |
| reductions of §5 (Appendix B), and Theorem 6.1 | `SeparatedCalculations.computerResults`, `SeparatedCalculations.isGammaPair_of_isDimerPair` | `CentralTriangle.lean`, `Reduction.lean`, `OuterPentagon.lean`, `DimerMinimum.lean`, `DimerTheorem.lean`, `SeparatedReduction.lean` |
| the same from the earlier hypothesis `Calculations` (not used by the main theorems) | `Calculations.computerResults`, `isGammaPair_of_isDimerPair` | `Squeeze.lean`, `PseudoDimerArea.lean`, `ThreeTriangles.lean`, `ReductionTheorem.lean`, `DimerTheorem.lean` |
| Theorem 1.1 without a hypothesis, with `native_decide` and so with 93 additional axioms (not part of the default build) | `separatedCalculations_native`, `upperDensity_le_iceRayDensity_native`, `iceRayUniqueness_native` | `NativeCalculations.lean` |
| Lemma 5.4 for outside double contact, reduced to a search on integers | `pseudo_area_of_search` | `OuterTriangle.lean`, `TriangleBox.lean`, `PseudoAreaSearch.lean`, `PseudoAreaParts.lean` |
| the same without the search as an assumption, with `native_decide` and so with 32 additional axioms (not part of the default build) | `pseudo_area_native` | `PseudoAreaRun.lean` |
| Lemma 5.5 for outside double contact, an edge of `T₀` longer than `1.8` and `T₂` of area at most `a_crit + 2 ε_M`, reduced to a search on integers | `pseudo_area3_of_search` | `HingeBox.lean`, `HingeSearch.lean` |
| the same without the search as an assumption, with `native_decide` and so with 8 additional axioms (not part of the default build) | `pseudo_area3_native` | `PseudoArea3Run.lean` |
| §5, `pent3` for outside double contact, with both attached triangles of area at most `a_crit`, reduced to a search on integers | `pent3_of_search` | `PentBox.lean`, `PentSearch.lean` |
| the same without the search as an assumption, with `native_decide` and so with 8 additional axioms (not part of the default build) | `pent3_native` | `Pent3Run.lean` |
| §5, the hinge inequality from which `pent4` follows, for outside double contact and edges of `T₀` of length at least `1.72`, reduced to a search on integers | `pent4_hinge_of_search` | `Pent4Box.lean`, `Pent4Search.lean` |
| the same without the search as an assumption, with `native_decide` and so with 8 additional axioms (not part of the default build) | `pent4_hinge_native` | `Pent4Run.lean` |
| §5, Lemmas 5.1 and 5.2 and the calculation `large`, for outside double contact of `T₁` and no contact of `T₀`, reduced to searches on integers | `pseudo_shared_of_search`, `pseudo_egressive_of_search`, `not_large_of_search` | `PairBox.lean`, `PairSearch.lean` |
| the same without the searches as an assumption, with `native_decide` and so with 9, 8 and 11 additional axioms (not part of the default build) | `pseudo_shared_native`, `pseudo_egressive_native`, `not_large_native` | `PseudoSharedRun.lean`, `PseudoEgressiveRun.lean`, `NotLargeRun.lean` |
| §6, a dimer pair with outside double contact is close to the ice-ray dimer, reduced to a search on integers | `near_ice_ray_of_search` | `IceRayBox.lean`, `NearIceRay.lean`, `NearIceRayGeometry.lean`, `IceRaySearch.lean` |
| the same without the search as an assumption, with `native_decide` and so with 9 additional axioms (not part of the default build) | `near_ice_ray_native` | `IceRayRun.lean` |
| §6, stages 3 to 7: a pair close to the ice-ray dimer, with outside double contact and total area at most `2 a_crit`, is the ice-ray dimer (no hypothesis on calculations) | `gammaAreaB_add_le`, `PTriangle.IsNearIceRay.isGammaPair` | `NearIceRayPolynomial.lean`, `NearIceRayEstimate.lean`, `NearIceRayArea.lean`, `NearIceRayPair.lean` |
| §6, stage 2, by computation (no hypothesis on calculations) | `acrit_lt_of_isosceles` | `IsoscelesContact.lean` |
| §7, §8 | | `Dimers.lean` |
| §9, Theorem 9.8 | `obtuse_main` | `ObtuseArea.lean`, `ClusterStructure.lean` |
| §10 | | `NonobtuseClusters.lean` |
| Theorem 2.15, inequality part | `clustersSatisfyMainInequality_acrit` | `Bridge.lean`, `MainTheorem.lean` |
| Theorem 2.15, equality case | `exists_finset_strict_or_dimer` | `ClusterStructure.lean`, `Bridge.lean` |
| Theorem 1.1, density bound | `upperDensity_le_iceRayDensity`, `upperDensity_le_iceRay` | `MainTheorem.lean`, `IceRay.lean` |
| the ice-ray is a periodic packing (no hypothesis on calculations) | `isPentagonPacking_iceRay`, `isPeriodic_iceRay` | `IceRay.lean` |
| the ice-ray has density at least `(5−√5)/3` (no hypothesis on calculations) | `iceRayDensity_le_upperDensity_iceRay` | `IceRay.lean` |
| Theorem 1.1, uniqueness | `iceRayUniqueness` | `Orientation.lean`, `Rigidity.lean`, `LocalToGlobal.lean`, `Excess.lean`, `Uniqueness.lean` |

Corollary 2.16 is not stated separately.

## Where the proof differs from the paper

- **Lemma 2.12.** The paper passes to periodic packings and counts triangles on a torus. We count
  in a large square. This needs a common bound for the sizes of the clusters, which Theorem 2.15
  gives. No periodicity and no invariance of the tie-break rule is needed. The result holds for
  every choice of a longest edge.
- **Existence of Delaunay triangulations.** The paper takes it for granted. We prove it by
  lifting the points, with a generic function to break ties.
- **Contact.** The paper distinguishes types of contact. We use separating lines
  (`Sep`, `LockedBy` in `Contact.lean`), so the motions need no case distinction by type.
- **Computations.** The paper uses meet-in-the-middle searches for pentagons in contact. We use other
  searches, which are easier to verify and do not need the contact of the shared pentagons.
- **Stage 3 of the dimer theorem.** The paper squeezes the triangles until the shared pentagons touch.
  Our proof does not need this motion.
- **Stage 2 of the dimer theorem.** The paper computes with angles between the edges of the triangle
  and the pentagons. We compute the centres of the pentagons as complex numbers.
- **Types of triple contact.** The paper treats degenerate contacts as limits. We treat them
  directly. Two pentagons then meet in a common vertex, and we reverse the arrow between them.
- **Reductions.** The paper follows a motion until it stops. We take a configuration of least
  area, which exists by compactness, and show that it is in contact.
- **Uniqueness.** On a torus, equality in the bound gives equality for every cluster at once. Our
  triangulations are of the plane and need not be periodic. We show instead that there are
  arbitrarily large discs in which all triangles belong to dimer pairs, that such a disc contains
  a piece of the ice-ray, and that this piece and the periods determine the packing. We also prove
  that the packing is saturated. That the dimers fit together in only one way follows from an
  invariant of the outer edges (`edgeInv_injective`).
- **Theorem 9.8, Case 1.** A deformation is replaced by algebra (`quad_right`).

## Figures

The figures are in `figures/`, and the docstrings refer to them. `figures/figures.py` draws them with
the formulas of the Lean definitions. It checks numerically that the pentagons do not overlap and
that the contacts shown hold.

| Figure | Shows | Lean |
| --- | --- | --- |
| `ice-ray.png` | the ice-ray with its lattice vectors | `iceRay` |
| `ice-ray-dimers.png` | the Delaunay triangles of the ice-ray, in dimer pairs | `IsDimerPair` |
| `gamma-curve.png` | three points of the curve `Γ` | `gammaB`, `gammaC`, `gammaD` |
| `triangle-pairs.png` | a dimer pair, a pseudo-dimer, an obtuse triangle of small area | `IsDimerPair`, `IsPseudoDimer`, `IsObtuse` |
| `separation.png` | separating lines | `Sep`, `LockedBy` |
| `triple-contact.png` | the five types of triple contact | `TripleContact` |
| `contact-coordinates.png` | the coordinates `(x, α)` | `PointsInto` |
| `extended-coordinates.png` | the change of the pointer at `α = 2π/5` | `ContactAt` |

## Conventions

- The plane is `ℂ`. Pentagons are isometric images of the convex hull of the fifth roots of
  unity (circumradius 1, as in the paper).
- Squares in the density have any position and orientation, following "an arbitrary square".
  Densities are in `ℝ≥0∞`.
- The definitions of §2.2 are made over an abstract `TriangleData`, and Sections 7–10 over
  `EdgeData` (edge lengths, adjacency, large angles). `Bridge.lean` connects them to the
  geometry.

`scripts/check-gates.sh` reports no problem in this directory.
