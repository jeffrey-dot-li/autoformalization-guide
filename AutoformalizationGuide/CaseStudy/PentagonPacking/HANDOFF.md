# Handoff: pentagon-packing formalization

Updated 2027-01-01, after the files for the earlier hypothesis `Calculations` were deleted.
Read this, then `README.md` in this directory, which lists what is assumed and what is proved.

## Goal

Formalize Hales–Kusner, *Packings of regular pentagons in the plane* (arXiv:1602.07220), working
from manuscript **v010**. The work is on branch `main` (Lean `v4.37.0-rc1`,
Mathlib at TauCeti's pin; see `lakefile.toml`). The user decided that the computer results may be
assumed as hypotheses and that the rest is to be formalized.

## State

- `upperDensity_le_iceRayDensity (H : SeparatedCalculations)` and
  `iceRayUniqueness (H : SeparatedCalculations)` are proved. No `sorry`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
- `NativeCalculations.lean` proves the hypothesis with `native_decide` and has both theorems without it
  (`…_native`), with 93 additional axioms. The default build does not include it. So steps 1 and 2 of the
  plan below are finished, and step 3 is open.
- The older sections below describe the work with the earlier hypothesis `Calculations`.
- `lake build` passes, without warnings in this directory. The proof-length check passes; the
  longest proof body here has 191 lines (`CornerAngles.lean`), and the limit is 200.
- `scripts/check-gates.sh` still exits with 1, because of 7 linter warnings in
  `CubicalSites/`. They are older than this work.
- The conditional core and uniqueness were committed on 2026-12-22, at the user's request. Commit
  only on request.

## Uniqueness (finished 2026-12-22)

On 2026-12-22 the user decided to keep `Calculations` as a hypothesis, not to work on certificates
for it now, and to prove uniqueness of the ice-ray (`IceRayUniqueness` in `IceRay.lean`).

The hypothesis `near_gamma` was made stronger for this. Before, its second alternative said that the
two areas are those of a point of `Γ`. Now it says that the pair is a point of `Γ` up to an isometry
(`PTriangle.IsGammaPair`). This is what the paper states ("unless the pair is a point of `Γ`"). The
areas alone do not determine the pentagons, so the old form cannot give uniqueness. The density
bound now also depends on the stronger form.

The new form was tested numerically: among dimer pairs with all contacts and total area at most
`2 a_crit + ε`, the largest distance found from the ice-ray dimer was 0.41, 0.029, 0.0045 and
0.0013 for `ε` = 1e-2, 1e-3, 1e-4 and 1e-5 (377 feasible points in total). This is evidence, not
proof.

The steps of the proof of `iceRayUniqueness` (`Uniqueness.lean`):

1. `isGammaPair_of_isDimerPair`: Theorem 6.1 with uniqueness.
2. `exists_finset_strict_or_dimer`: Theorem 2.15 with its equality case. A cluster satisfies the
   strict inequality or is a dimer pair. No new hypothesis was needed for the strict inequalities.
3. `isSaturated_of_optimal`: a periodic packing of optimal density is saturated. Otherwise the
   translates of a hole give a positive density of additional pentagons.
4. `exists_good_disc`: there are arbitrarily large discs in which all triangles belong to dimer
   pairs. The strict clusters have a uniform excess, because `b` has finitely many values.
5. `exists_local_iceRay`: such a disc contains a piece of the ice-ray. For the vector `d` of an
   outer edge and the orientation `q` at its source, `d⁵/q` is the same from both sides, and it has
   four different values for the four outer edges.
6. `eq_image_iceRay`: large pieces of the ice-ray and the periods determine the packing.

This replaces the argument on the torus in the paper, because we have triangulations of the plane
and not of a torus.

## Checks of the hypotheses

A false hypothesis would make the theorem worthless, so the hypotheses were tested numerically
(random starts, SLSQP, nonoverlap by separating axes). This is evidence, not proof. The numbers are
the least areas found. The tests were made for the stronger statements in `ComputerResults`,
`DimerTheorem` and `DimerComputations`, which imply the corresponding fields of `Calculations`.

| Statement | Least value found | Bound |
| --- | --- | --- |
| Lemma 4.11 | 1.23719 | 1.237 |
| `pseudo_shared` | 2.5959 | 2.5807 |
| `pseudo_egressive` | 2.5878 | 2.5807 |
| `pseudo_area` | 2.57382 | 2.57272 |
| `pseudo_area3` | 3.9380 | 3.8791 |
| `pent3` | 3.8998 | 3.8791 |
| `not_large` | 2.5992 | 2.5887 |
| dimer theorem | 2.580716 | 2.580716 (equality expected) |

- Lemma 4.9 has no test in this form. The smallest longest edge found was 1.7226, so there seem to
  be no triangles with all edges at most 1.72, and the hypothesis would be vacuous. With 1.725
  instead of 1.72 it is false (area 1.2848, and `a_crit` is 1.2904). An early version of this test
  reported no violation because it had found no triangle at all.
- `pent4`: no configuration satisfying all assumptions was found. With the bound for the attached
  triangles relaxed by 0.02 to 0.15, the least total was 5.277, and the bound is 5.161.
- `squeeze`: 478,401 random samples, no violation. `isosceles`: least area 1.32, bound 1.2904.
- With the opposite convention for "large angle", `not_large` fails (2.5738). So the orientation in
  `LargeAngle` matters and the one in Lean is consistent with the paper.

The scripts were in a temporary directory and are not in the repository.

## Source material

The paper is in the authors' repository, not in this one:
`thalesant/publications-of-thomas-hales`, directory
`geometry/packings-of-regular-pentagons/pentagon_code`, commit `67d9aef6ef33`.

- `paper/pentagon_v010.tex`, the paper. Section line numbers: §2 at 350, §2.2 at
  596, the main inequality at 888, §3 at 1007, §4 at 1493, §5 (computer lemmas) at
  1800, §6 at 2025, §7 at 2730, §8 at 2897, §9 at 3213, §10 at 3870, App. A at 4190,
  App. B at 5121.
- `paper/label-map.json`, which maps labels to printed numbers.
- `docs/METHOD_AND_ASSURANCE.md`, `docs/CALCULATIONS.md`,
  `docs/pentagon_changes_2016v2_to_v010.md`.

Fetch a file with:

```bash
gh api 'repos/thalesant/publications-of-thomas-hales/contents/geometry/packings-of-regular-pentagons/pentagon_code/paper/pentagon_v010.tex' \
  -H 'Accept: application/vnd.github.raw' > pentagon_v010.tex
```

Put downloads in the session scratchpad, not in the repository. The prior-art survey is at
<https://formalization-survey.vercel.app/survey/0oqKWSD_wIW2>.

## Open decisions (ask the user)

1. **Whether to compare the coordinates of the ice-ray with other sources.** The user confirmed them
   from a picture (`IceRay.lean`).
   - Circumradius 1: down-pentagons at the lattice generated by `(0, 1+κ)` and `(6κσ, 0)`, and
     up-pentagons at `T = (3κσ, σ²−2κ²)` plus that lattice. This is the placement in the source of
     Figure 1.1, with the exact `T` from the ice-ray dimer (`gammaB` and `gammaC` at `t = 0`).
   - Lean proves that it is a periodic packing of density at least `(5−√5)/3`. The lattice
     generated by `(0, 1+κ)` and `2T`, which an earlier version of this file proposed, has
     overlapping pentagons.
   - The coordinates have not been compared with Kusner's thesis or the OCaml code.
2. **How to discharge `Calculations`.** The options are interval arithmetic in Lean or a
   certificate checker. The original jobs took about 18 CPU-hours, so a direct port is not
   realistic. `aZero_lt` and `acrit_lt_of_short` (one triangle in triple contact, three
   parameters) are the smallest cases to try first.
   - The recorded run times (`evidence/timings.json` in the authors' repository) show that about 99%
     of the time is in the meet-in-the-middle jobs. `acrit_lt_of_short`, `aZero_lt`, `isosceles`,
     `squeeze` and `near_gamma` do not need this method, and their jobs take about five minutes in
     total. The largest is `pent3`, with 8.7 hours.
   - These five still need the contact coordinates of the paper's Appendix A in Lean, and the first
     two and `near_gamma` need the classification of triangles in triple contact.
   - Box count for these five (2026-12-22). We ran the authors' OCaml searches at commit
     `67d9aef6ef33`, with CRlibm replaced by floating point rounded outward by 2 ulps. This is enough
     for counting and is not a proof. All searches finished. The number of final boxes, which is the
     size of a certificate that follows the authors' subdivision:

     | Statement | Final boxes |
     | --- | --- |
     | `acrit_lt_of_short` | 278 |
     | `isosceles` | 4,263 |
     | `aZero_lt` | 9,009 |
     | `squeeze` | 99,634 (8,664 for the area, 90,970 for the signs) |
     | `near_gamma` | about 1.83 million (all but 986 outside the neighbourhood of the ice-ray) |

   - One box takes about 500 to 1,200 interval operations, and more for the sines, cosines and
     roots. For the first three statements and the area part of `squeeze`, rounding every result to
     20 binary digits changes the number of boxes by less than 12%. With 16 digits `aZero_lt` fails.
   - In a small test, `decide +kernel` took about 0.25 ms for one operation on intervals with 20
     binary digits, without extra axioms. With the authors' formulas this gives about 20 minutes for
     `aZero_lt` and about 70 hours for `near_gamma`, before the cost of the sines, cosines and roots.
     So `near_gamma` needs a better method than a direct port.

## Contact coordinates (finished 2026-12-23)

On 2026-12-22 the user agreed to start with `acrit_lt_of_short`, and first with the coordinates of
two touching pentagons (Appendix A.1). The user reviewed the statements, and they are proved in
`ContactCoordinates.lean`.

- `exists_sep_along_edge` assumes that the pentagons touch. The first draft did not. With this
  assumption one can turn the separating line until it lies along an edge.
- The coordinates are not unique if the pentagons share a segment or meet in a common vertex. This
  is no problem for a computation, which only has to cover all configurations.
- The difference to the paper in the next item is one of convention. The paper describes
  configurations up to congruence, so it is not an error, and we do not give a counterexample
  (decision of the user).

- The extended coordinates of the paper identify a pair with its mirror image: for `α ≥ 2π/5` the
  coordinates `(2σ - x, α - 2π/5)` give the reflected pair. We use `(x, 4π/5 - α)`. The distances
  are the same. The formulas of the paper for the angles `θ`, `θ'` have to be checked for this
  before they are used.
- Numerical tests: 20,000 random coordinates give pentagons that touch without overlap, at the
  distance given by `contactDist` and by the OCaml formula. 20,000 random touching pairs all have
  coordinates. The corrected rule at `α = 2π/5` held in 5,000 of 5,000 cases.
- Figures of the configurations are in `figures/` (2026-12-23, requested by the user). `README.md`
  lists them. After a change of a definition, run `figures/figures.py` again.
- Not formalized yet: the angles `θ`, `θ'`.

## Types of triple contact (finished 2026-12-23)

On 2026-12-23 the user agreed to draft the five types of triple contact, reviewed the definitions
and statements, and approved them. All statements in `TripleContactTypes.lean` are now proved, and
the approved statements did not change.

- Method: `Cyclic.proj` and `Acyclic.proj` say that the inner polygon is closed, projected to an
  arbitrary direction. Every length formula and every exclusion of a pattern follows from one or two
  choices of the direction.
- Two docstrings of the draft named the wrong type. The proofs give `TJ` if the pointer vertices of
  the source are not adjacent, and `LJ` in `Acyclic.hasSomeType_of_sink_zero`.
- The hypothesis `H` of `acrit_lt_of_short_of_bound` was the next step. The proof of
  `acrit_lt_of_short` in the next section does not use this theorem, so nothing depends on it now.

- We measure the coordinates of every contact from the side of the region between the pentagons. The
  three angles then have the sum `π/5`, `3π/5` or `π`, and this sum and the arrows give the type. The
  paper defines the types by the positions of the vertices. Its coordinates for the type `Δ` are
  measured from the other side, so there `x` becomes `2σ - x`.
- The paper shows that degenerate contacts are limits of the others. We treat them directly. In the numerical tests, five patterns of vertices and edges occurred besides the five types. In
  each of them two pentagons met in a common vertex, and the configuration also had one of the types.
- `acrit_lt_of_short_of_bound` is the aim. It leaves an inequality for real functions on five
  domains, which is the one of the 278 boxes.
- Numerical tests: every statement held for 2,400 random triple contacts, most of them degenerate,
  with all choices of arrows and indices. The formulas for the lengths agree with the OCaml code.
  Non-degenerate contacts of type pin-`T` and `Δ` did not occur in this sample. They were built from
  their coordinates (17 and 12 cases), and there only the types and the lengths were checked.

## Interval computation for Lemma 4.9 (finished 2026-12-23)

On 2026-12-23 the user agreed to start with `acrit_lt_of_short` and to draft the statements before any
proof. The proposed order after that is `aZero_lt`, `isosceles`, `squeeze`, `near_gamma`, and then the
statements about two to four triangles. For the statements about one triangle we proposed to use the
kernel of Lean and not `native_decide`, which adds an axiom that Lean Pool rejects. For the others
this is open until there are measurements.

The user reviewed the definitions and statements and approved them. They are proved in
`IntervalArithmetic.lean` and `ShortTripleContact.lean`. The field `acrit_lt_of_short` was removed from
`Calculations`, and `Reduction.lean` uses the theorem.

- The Taylor bounds for the sine hold for all `x ≥ 0` (`alternating`), by induction with derivatives.
- `ShortTripleContact.lean` took about 16 s to build. With the faster interval operations of the
  next section it takes 3 s.

- An equilateral triangle with edges `1.72` has an area of about `1.281`, less than `a_crit`. So
  `acrit_lt_of_short` holds only because no triple contact has all edges at most `1.72`. We state
  this directly (`exists_len_gt`). Areas and square roots are not needed.
- Angles are integers in units of `π/(5·2^20)`, so their sums are exact. With `x = 2σy` the factor `σ`
  cancels in the formulas for the lengths.
- In a scratch file, `decide +kernel` proved `check τ 20 Box.full = true` for all five types, in 17 s
  together with the start of Lean. The searches visit 305 boxes in total, 179 of them for the pinwheel,
  with depth at most 18.
- Control: with the bound `1.73` in place of `1.72` the search fails for the pinwheel, as it should. With
  `1.722` it still succeeds.
- Numerical test of the intervals for the lengths and distances: about 49,500 random points in random
  boxes, all contained.

## Interval computation for Lemma 4.11 (finished 2026-12-23)

On 2026-12-23 the user approved the draft of `aZero_lt` and the change of the interval operations
described below. The statements are proved in `NonobtuseTripleContact.lean`. The field `aZero_lt` was
removed from `Calculations`, which then had 11 fields.

- The square of four times the area is `heronSq` of the squared edges, and it is monotone on nonobtuse
  triangles. So the lower ends of the three intervals give a bound, without a square root.
- The search succeeds for all five types: pinwheel 6,237 boxes, `lj` 4,779, `tj` 1,839, pin-`T` 95,
  `Δ` 21, with depth at most 35. This counts all boxes, not only the final ones.
- Control: with `1.2372` in place of `1.237` it fails for pinwheel, `lj` and `tj`, as it should, because
  the least area is about `1.23719`.
- With the first definitions of the interval operations the kernel needed about 50 ms for a box, and
  `tj` alone exceeded 6 GB. One sine took 4.7 ms and one product 0.6 ms. The cost was in the
  operations and comparisons of `ℤ`, not in the method.
- Now `intLe`, `divDown`, `divUp` and `mul` match on the signs, and the sine is computed in `ℕ`
  (`taylorNat`). Powers such as `172 ^ 2` in `ℤ` are also slow in the kernel, so the tests contain the
  numbers. The statements about the operations did not change. `Iv.taylor` was replaced by
  `taylorNat`, and `sinAcute_mem` now assumes that the angle is at most `π/2`.
- One lemma has a limit for the work of the kernel (200,000 heartbeats), and the whole search for the
  pinwheel exceeds it. The archive does not allow `set_option`. So the searches for the pinwheel and
  `lj` are divided into nine lemmas (`search_of_halves`). This also keeps the memory below 4 GB.
- `NonobtuseTripleContact.lean` takes about 90 s to build, almost all of it for the computation. A
  scratch version with all operations in this style was about twice as fast.

## Interval computation for `isosceles` (finished 2026-12-23)

On 2026-12-23 the user agreed to draft `isosceles` next, reviewed the definitions and statements in
`IsoscelesContact.lean`, and approved them. They are proved. The field `isosceles` was removed from
`DimerComputations`, and `Calculations` now has 10 fields. `DimerTheorem.lean` uses the theorem
`acrit_lt_of_isosceles`.

- The approved statement had the assumption that `A` and `B` do not overlap. The proof does not need
  it, because it follows from `LockedBy`, so we removed it. This makes the theorem slightly stronger.
- The first two stages of the dimer theorem (`Outer.improve₁`, `Outer.exists_contact`) no longer
  depend on a hypothesis on calculations.
- The computation is divided into four lemmas, because of the limit for one lemma (see the previous
  section). The file takes 42 s to build.

- The paper computes with the angles `θ`, `θ'` between the edges of the triangle and the pentagons,
  which need arc cosines. We compute the centres of `B` and `C` as complex numbers in the frame of `A`.
- The condition that the midpoint of an edge of `B` belongs to `A` means that `A` points into `B` with
  `x = σ`, `α ≤ π/5` or with `α = 0`, `x ≤ σ`. These are the restrictions of the paper.
- `C` touches `A` or `B`, as pointer or receptor, at one of five vertices. This gives 20 cases and two
  domains for `(A, B)`, so 40 searches with three parameters each.
- If `C` touches `A`, the conditions on lengths and area are not enough: there are configurations in
  which `B` and `C` overlap. In all such points which we sampled, the vertex `2` of `B` is in the
  interior of `C`, at a distance of at least 0.07 from the lines through its edges. The search uses
  this vertex.
- Lemma 4.9 (`1.72`) is not needed.
- The search succeeds with 4,230 boxes in total, depth at most 19. The largest case has 1,757 boxes and
  takes 18 s in the kernel, with the start of Lean.
- Control: with `1.32`, `1.324`, `1.326` or `1.33` in place of `a_crit` the search does not finish. The
  least area in a random sample of allowed configurations was 1.325, so it has to fail for the last
  two. For the first two the reason may be that the vertex `2` does not detect every overlap.
- Numerical tests: the coordinates exist for 29,184 random locked pairs and 58,115 random contacts, and
  the rectangles contain the exact values for 20,000 random boxes and points.
- `DimerTheorem.lean` can import the file, because `Calculations.lean` does not import `DimerTheorem.lean`.

## Plan for the remaining calculations (decided 2026-12-24)

On 2026-12-24 the user decided on this order:

1. Separate the mathematics from the computation. Prove every step of the remaining fields that is an
   argument, so that each field which is left is only a computation. The number of fields may change,
   and they need not match the statements of the paper one to one. The first ones are `near_gamma`,
   `pseudo_area` and `pseudo_area3`.
2. Prove every field, with `native_decide` where the kernel is too slow. This is allowed as an
   intermediate step, only in a separate file which proves the hypothesis of the main theorems. The
   other files stay free of additional axioms.
3. Replace `native_decide` by the kernel, one field at a time, where this is possible. It is not known
   whether it is possible for all of them. Lean Pool does not accept `native_decide`.

On 2026-12-27 the user decided that the main theorems stay conditional also when all fields are
proved. They keep the hypothesis on the calculations as an explicit argument `H`. A separate file, which
the root file does not import, will prove the hypothesis from the runs and apply the main theorems to
it. So the mathematics can be checked without the searches and without additional axioms, and each search
can be checked without the main theorems.

Reasons and measurements:

- `native_decide` adds one axiom for each use, which says that the compiled code returned `true`. It is
  weaker than a check by the kernel, because one also has to trust the compiler and the runtime.
- The search for Lemma 4.11 has 12,971 boxes. The kernel needs about 7.6 ms for a box (measured for the
  type `tj`), `native_decide` about 90 µs, and compiled code 6 to 7 µs. By default `native_decide`
  interprets our definitions. The last number needs a library which is compiled in advance and does
  not import Mathlib.
- The proofs that the boxes cover all configurations and that the intervals are correct do not depend
  on how the check is run. So a checker should be a function on integers with a separate theorem.
- The meet-in-the-middle searches of the authors should not be ported directly before we have looked
  for a simpler method, because the proof that the matching misses nothing is a lot of work.
- We looked at Rattle and Aeneas and do not use them. A verified program gives "if it returns `true`,
  then the inequality holds", and its run is not a proof in Lean.

## A replacement for meet-in-the-middle (experiment, 2026-12-24)

On 2026-12-24 the user asked for a method which is easier to verify in Lean than the authors'
meet-in-the-middle, if possible one for several fields. We tested the following in C++ with floating
point numbers and without outward rounding. This is evidence and not a proof. The mathematics of
item 1 is proved in `OuterTriangle.lean`. No search has been run in Lean.

The state of an edge is `(d, a, c)`: its length and the rotations of its two pentagons relative to it.

1. *Bound for one attached triangle.* The outer pentagon lies beyond one of 10 lines for the first
   shared pentagon and one of 10 for the second. With outside double contact its centre is the
   crossing of two such lines. After multiplication with the denominator, "the area is at least `r`" is
   a sum of cosines of linear forms, and `cos (θ+h) ≥ cos θ - h sin θ - h²/2` gives a bound of first
   order. This is a search in `(d, a, c, ω)`. It needs no types of contact. Plain interval arithmetic
   was about ten times less precise.
2. *Two triangles.* We subdivide `(d, a, c)` only. The two sides are independent, so each has its own
   search in `ω`.
3. *Three triangles (hinge).* The states of the two edges at the common pentagon determine `T₀`. The
   search goes through pairs of boxes with a verified bound for each, and there is no hash table. The
   certificate may store which variable is divided.
4. *Four triangles.* If `(2/3) T₀ + T + T' > (8/3) a_crit` for each two of the three attached triangles,
   then the sum of the three inequalities gives `pent4`. So `pent4` is a hinge too.

All searches in this table finished without unresolved boxes. "Boxes" are tests for one triangle.

| Statement | Subdivision | Boxes |
| --- | --- | --- |
| `pent3` | 1,634,814 pairs | 17.3 million |
| `pseudo_area3` | 936,866 pairs | 12.5 million |
| `pent4_hinge` | 701,998 pairs | 14.0 million |
| `pseudo_area` | 65,445 shared boxes | 6.8 million |
| `pseudo_shared` | 18,723 | 1.8 million |
| `pseudo_egressive` | 18,969 | 2.6 million |
| `not_large` | 48,523 | 4.3 million |
| dimer pairs away from the ice-ray | 92,397 | 11.7 million |

- These are the counts of the second version. The first version had smaller counts, but its bound was
  wrong on some large boxes: it ignored a pair of lines if they were nearly parallel somewhere in the
  box, and not only if they were nearly parallel everywhere. A test with boxes of all sizes found this.
  The first tests had used small boxes only. In the second version all remainders are explicit, and
  there was no violation in 1.29 million comparisons.
- The searches for `pent3`, `pseudo_area3`, `pseudo_area` and the dimer pairs do not assume that shared
  pentagons or pentagons of `T₀` touch.
- The condition that the shared edge is a longest edge of the attached triangle is necessary. Without it
  `pent3` and `pent4` left millions of pairs.
- Controls. We raised the bounds and compared with the least areas found by direct sampling. The
  slack is the least area found minus the bound.

  | Statement | Slack | Succeeds with | Fails with |
  | --- | --- | --- | --- |
  | `pent3` | 0.0230 | +0.012 | +0.03 |
  | `pseudo_area3` | 0.0736 | +0.05 | +0.09 |
  | `pent4_hinge` | 0.0314 | 0 | +0.045 |
  | `pseudo_area` | 0.0014 | 0 | +0.002 |
  | `pseudo_shared` | 0.0152 | 0 | +0.017 |
  | `not_large` | 0.0158 | +0.014 | not finished |

- **Not covered:** the cases of `pseudo_shared`, `pseudo_egressive` and `not_large` in which the outer
  pentagon of `T₀` does not have double contact. They still need a search.
- Near the ice-ray, `gammaAreaB_add_le` also holds with a gap `g` between the shared pentagons. On a grid
  with 7.1 million configurations the least ratio is 0.0220, and we claim 0.01. If an outer pentagon
  is turned by more than 0.1, the area is larger by at least 0.0128.
- Time in Lean for one box: 8 µs compiled, 88 µs with `native_decide`, about 17 ms in the kernel. This was
  measured with a simpler test, which had the error of the first version and no side conditions, so
  it has to be measured again. With these times and 71 million boxes we get about two hours with
  `native_decide` and about two weeks of processor time in the kernel.
- The programs are in `prototype/`.

## Possible next steps

- On 2026-12-24 the user approved the statements in `OuterTriangle.lean` and this order: first
  `pseudo_area` from the bound for one triangle to the finished computation, with `native_decide`,
  because it tests every step on a field whose search is complete. Then the other fields.
  - `OuterTriangle.lean` is proved (2026-12-24), without changes to the approved statements. It has the
    state of an edge, the two lines and the criterion for a box. No other file imports it yet.
  - The integer checker is proved correct in `TriangleBox.lean` (one triangle) and
    `PseudoAreaSearch.lean` (the search), and the search has been run with `native_decide`
    (`PseudoAreaRun.lean`). So `pseudo_area` is finished for step 2 of the plan. See the next section.
- `SeparatedCalculations.lean` was a draft until 2026-12-31. See "From `SeparatedCalculations` to the main
  theorems" below for its present state.
  - This is the second version. It has 8 fields, chosen for the new search. `near_ice_ray`
    replaces `near_gamma` and does not assume that the shared pentagons touch. So `squeeze` and
    `dimer_isosceles` are not needed any more. `pent4_hinge` replaces `pent4`. The user agreed on
    2026-12-24 to simplify the first version in this way.
  - Stage 6 becomes an inequality for one triangle (`gammaAreaB_add_le`), to be proved by hand. The term
    `4/25 δ` has opposite signs for the two triangles and cancels. The neighbourhood has the size 0.05
    instead of 0.01. With `4/25` the inequality fails at the size 0.1.
- Find a search for the cases without double contact (see "Not covered" above).

## Integer checker for `pseudo_area` (finished 2026-12-24, with `native_decide`)

The user agreed to a draft with definitions and statements only, reviewed it, and approved the
definitions and the 20 statements on 2026-12-24. They are proved, with the three standard axioms.
`pseudo_area_of_search` says that `pseudo_area` follows from `EdgeBox.full.search n = true`.

The user agreed to the run on 2026-12-24. `EdgeBox.search_full` proves the equation for `n = 42`, and
`pseudo_area_native` is the field without its assumption that the shared pentagons touch or that `T₁`
has a second longest edge.

- `PseudoAreaParts.lean` divides the search into parts and proves that this is allowed, with the three
  standard axioms. The 32 files in `PseudoAreaRun/` check 16,384 parts, each file with one
  `native_decide`. `PseudoAreaRun.lean` combines them. It depends on 32 additional axioms.
- `pseudo_area` is still a field of `Calculations`. The root file does not import the run, so
  `lake build` and the CI do not run it. The main theorems have no new axioms.
- Any change to `TriangleBox.lean`, `PseudoAreaSearch.lean` or a file they import makes Lake run the
  search again. Build it only with limits:
  `systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0 -p CPUQuota=800% -- timeout 3600 taskset -c 0-7 lake build AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaRun`
- The run took 36 minutes on 8 cores, with 4.5 hours of processor time. The ranges were chosen from the
  time of each part in compiled code (44 minutes in total). A process needs up to about 2 GB, most of
  it shared.
- The files were written by a script, because they differ only in the range. With the module system,
  `native_decide` needs a `meta import` of the definitions.
- The linter of Mathlib gives a warning for each `native_decide`. We leave it, because it is correct.

Changes to the approved statements. The computable definitions and `pseudo_area_of_search` did not
change.

- `EdgeBox.lt_of_passes` and `EdgeBox.lt_of_search` have the new assumption `EdgeBox.Small`: the
  lengths in the box are not negative and their radius is at most `1`. The draft had forgotten it.
  It holds for `EdgeBox.full` and is preserved by subdivision.
- `TriBox.sideLow_le` and `Crossing.Rep.areaLow_le` lost assumptions which the proofs do not need.
- `PseudoPair` was renamed to `PseudoState`, because `PseudoDimerArea.lean` already uses the name.

- We compiled the definitions without Mathlib and ran the whole search outside of Lean's proofs. It
  succeeds: no box is left, about 176,000 boxes for the edge, depth at most 36, and 54 minutes of
  processor time. This is evidence and not a proof. The run was divided into parts. The first run of
  the final version reached its limit of 9 minutes, and we finished the remaining parts separately.
- The interpreter, which `native_decide` uses by default, was 4 to 6 times slower on three samples. So we
  expect about 4 to 5 hours of processor time. The search has to be divided into lemmas which are
  built in parallel, or compiled in advance. The parts are very uneven, and one of 512 took 7.5 minutes.
- *Gap in the prototype.* `prototype/box.h` uses one of the five cosines of `support` for a whole box,
  also if the maximum changes from one to another inside the box. There its bound is not rigorous.
  `TriBox.branches` goes through all cosines which can occur.
- The first draft used sums with exact numbers of more than 100 binary digits and needed about
  720 µs for a triangle. The second uses linear models with 20 digits (`Model`) and needs about 140 µs
  on the same random boxes.
- The first version of `Model.ofProd` counted the error of the sines too generously (by about 0.0005
  in the area), and the search failed on at least three boxes. The slack of `pseudo_area` is only about
  0.001, so rounding matters here.
- Tests: 200,000 bounds on random boxes, of which about 91,700 could be compared with a sampled
  triangle, no violation. 10,001 boxes with `overlaps`, no violation. `exists_line_le` in 100,000
  samples, no violation. For `PTriangle.len_mem`, the least area with an edge longer than `2.1` was
  `a_crit + 0.0023`.
- Control: at a configuration with slack 0.0032, the search succeeds with the bound raised by 0.0025 and
  fails with 0.0035.

## Search for `pseudo_area3` (finished 2026-12-26, with `native_decide`)

The user approved the definitions and 12 statements of the draft on 2026-12-26, with the additional
assumption `1.8 < T₀.len k` for the field in `SeparatedCalculations.lean`, which it now has. The
statements are proved with the three standard axioms. `pseudo_area3_of_search` says that the field
follows from `HingeBox.checkParts m n i 1 = true` for all `i < 2 ^ m`.

- The computable definitions are now in `HingeBox.lean`, and the proofs in `HingeSearch.lean`. The files
  of the run import only the first one, so a change in the proofs does not repeat the search. The
  definitions are those of the draft, except that `HingeBox.angle` is `protected`.
- Changes to the approved statements: `OuterAt.reflect` and `OuterAt.add_int` were removed, because the
  proof reflects the whole triangles instead (`PTriangle.mirror`) and does not need them.
  `HingeBox.not_excluded` lost the assumption `B.U.Small`, which its proof does not use.
- The run is divided into 8 files (`PseudoArea3Run/`), and not 32 as for `pseudo_area`. Every process
  computes the tree of bounds for the second edge again. In a sample with two small parts this
  took most of the time: 240 s, and we had expected about 30 s from the compiled run.
- The run succeeded on 2026-12-26, in 67 minutes on 8 cores, with 6.1 hours of processor time. The files
  took between 22 and 67 minutes, so the ranges were not well balanced. `HingeBox.checkParts_all`
  combines them, and `pseudo_area3_native` is the field. It depends on 8 additional axioms. The root
  file does not import the run, and the field in `SeparatedCalculations.lean` is still `sorry`.
- Any change to `HingeBox.lean` or a file it imports (`PseudoAreaParts.lean`, `PseudoAreaSearch.lean`,
  `TriangleBox.lean`) makes Lake run the search again. Build it only with limits:
  `systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0 -p CPUQuota=800% -- timeout 5400 taskset -c 0-7 lake build AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run`

- *Method.* The states of the two edges at the common pentagon determine `T₀`. A search goes through
  pairs of boxes. The bound for each attached triangle comes from `TriBox.sideLow` and is stored in a
  lazy tree (`Bounds`), so there is no table to verify. `TriangleBox.lean` does not change, so
  the search for `pseudo_area` need not be repeated.
- *Missing assumption.* The first version of the field `pseudo_area3` in `SeparatedCalculations.lean` did
  not say that `T₀` has an edge longer than `1.8`. The prototype used this, and the search needs it
  or a sharper argument: without it (and without the test for `C` and `D`) some boxes were left. The
  assumption follows from Lemma 5.2, which is available where the field is used.
- *Gap in the prototype.* `hinge.cpp` tried two values (`kk = 1, 2`) for the angle at the hinge, and in
  its coordinates `kk = 3` is possible too. We ran this case for all three jobs: 136 to 256 pairs, no
  failure. In the coordinates of the draft the values are `k = 0, 1, 2`.
- *Compiled run* (evidence, not a proof): all 1,024 parts succeed, 30.5 million pairs, depth at most 38,
  48 minutes of processor time. A program with the same tests as the draft was used. The definitions
  of the draft itself were run on 10 of the parts. Dividing with look-ahead needs about 30% fewer
  pairs but more time.
- *Tests.* 200,000 random triangles for the formulas of the angle, the position of `D`, the ten lines and
  the reflection, no violation. 41,342 boxes around valid states, none excluded, and no violation of the
  bound for `T₀`.
- *Control.* Near the least configuration, with the target and the bound for `T₂` raised together, the
  search succeeds up to 0.065 and does not from 0.069 on. The slack found by sampling is 0.0736.

## Search for `pent3` (finished 2026-12-26, with `native_decide`)

The user approved the definitions in `PentBox.lean` and the 9 statements in `PentSearch.lean` on
2026-12-26, and asked for the run in Lean. The statements are proved with the three standard axioms.
`pent3_of_search` says that the field follows from `HingeGoal.pent3.checkParts m n i 1 = true` for all
`i < 2 ^ m`.

- One approved statement changed: `HingeBox.areaLow_le_of_pos` lost the assumptions `0 < d` and `0 < e`,
  which its proof does not use. It is now in `HingeSearch.lean`, and `HingeBox.areaLow_le` follows from it.
- The run is divided into 8 files (`Pent3Run/`), and `Pent3Run.lean` combines them. The ranges come from
  a compiled run of these 8 ranges, which took 370 to 762 s each (78 minutes of processor time in total).
  Two small parts took 215 s with `native_decide` and 66 s in compiled code.
- The run succeeded on 2026-12-26, in 72 minutes on 8 cores, with 7.2 hours of processor time. The files
  took between 33 and 72 minutes. `HingeGoal.pent3_checkParts_all` combines them, and `pent3_native` is
  the field. It depends on 8 additional axioms. The root file does not import the run, and the field in
  `SeparatedCalculations.lean` is still `sorry`.
- Any change to `PentBox.lean` or a file it imports makes Lake run the search again. Build it only with
  limits:
  `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 -p CPUQuota=800% -- timeout 7200 taskset -c 0-7 lake build AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run`

- *Method.* It is the hinge search of `pseudo_area3`. Both triangles are attached and have area at most
  `a_crit`, so both have the same bound `EdgeBox.attachedLow`, and one tree of bounds is enough.
  `HingeBox.lean` does not change, so the search for `pseudo_area3` need not be repeated.
- *Symmetry.* The assumptions are symmetric in the two triangles. By reflection we may assume `d ≤ e`.
- *Parameters.* `HingeGoal` contains the three numbers in which `pent3` and `pent4_hinge` differ. They are
  parameters from the start, because a later change of the file would repeat the search.
- *Compiled run* (evidence, not a proof): all 1,024 parts succeed, 82.9 million pairs, depth at most 42,
  66 minutes of processor time and 9.5 minutes on 8 cores. The program uses the definitions of
  `PentBox.lean`, except that `search` is replaced by a copy which counts the pairs.
- *Tests.* About 93,000 boxes around random valid states: none was excluded, and there was no violation
  of the bound for `T₀`.
- *Control.* In a small box at the least configuration, the search for `pent3` succeeds with the bound
  raised by 0.0225, and from 0.023 on it did not finish in 40 s. The slack found by sampling is 0.0230.
  For `pent4_hinge` it succeeds with 0.020 and fails with 0.030. The slack there is 0.0314.

## Search for `pent4_hinge` (finished 2026-12-28, with `native_decide`)

`Pent4Box.lean` has one definition, `HingeGoal.pent4Hinge`, and `Pent4Search.lean` has one statement,
`pent4_hinge_of_search`. The user approved both on 2026-12-28 and asked for the run in Lean. The
statement is proved and did not change.

- The run is divided into 8 files (`Pent4Run/`), and `Pent4Run.lean` combines them. For the ranges we
  fitted the times of the files for `pent3` in Lean by the number of pairs and the compiled time.
- The run succeeded on 2026-12-28, in 71 minutes on 8 cores, with 8.4 hours of processor time. The files
  took between 52 and 71 minutes, so the ranges were better balanced than before.
  `HingeGoal.pent4Hinge_checkParts_all` combines them, and `pent4_hinge_native` is the field. It depends
  on 8 additional axioms. The root file does not import the run, and the field in
  `SeparatedCalculations.lean` is still a hypothesis.
- Any change to `Pent4Box.lean` or a file it imports makes Lake run the search again. Build it only with
  limits:
  `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 -p CPUQuota=800% -- timeout 7200 taskset -c 0-7 lake build AutoformalizationGuide.CaseStudy.PentagonPacking.Pent4Run`

- The search and its correctness proof are those of `pent3`, with other numbers. The third edge of `T₀`
  is at least `1.72` instead of `2κ`, which is an assumption of the field.
- The definition is in its own file, because a change of `PentBox.lean` repeats the search for `pent3`.
- Checked in Lean, in a scratch file: the statement has the type of the field, and the numbers are
  rounded in the right direction.
- *Compiled run* (evidence, not a proof): all 1,024 parts succeed, 103.4 million pairs, depth at most 34,
  69 minutes of processor time and 10 minutes on 8 cores. It used the same program as for `pent3`.

## Prototype for `pseudo_shared`, `pseudo_egressive` and `not_large` (2026-12-29)

On 2026-12-29 the user agreed to look for a search for the cases in which the outer pentagon of `T₀` does
not have double contact. This is a prototype outside of Lean's proofs, and there are no statements in Lean
yet. It is evidence and not a proof. It uses the compiled definitions of `HingeBox.lean`.

- *Method.* In these cases an outer edge of `T₀` has a known length: that of the shared edge, or `1.8`. So
  `T₀` is given by the states of two edges at a common pentagon, as in `pent3`. The search does not
  use that the pentagons of `T₀` touch. By reflection the second edge starts at the pentagon `A`.
- *Known second edge.* Three searches, in 256 parts each: equal to the shared edge, which is a longest
  edge (12.5 million pairs, 28 minutes of processor time); `1.8`, with no longer edge (one part of 256
  reached the depth limit 45, and it succeeds with the limit 60 after division into smaller parts);
  `1.8` and the angle not large (8.5 million pairs, 21 minutes).
- *Whole fields.* No contact of `T₀` is needed at all, also in place of double contact. The second edge
  then has any length in the range which the field allows. All 1,024 parts succeed for each field:

  | Field | Pairs | Depth | Processor time |
  | --- | --- | --- | --- |
  | `pseudo_shared` | 46.8 million | 44 | 26 minutes |
  | `pseudo_egressive` | 27.3 million | 52 | 30 minutes |
  | `not_large` | 71.0 million | 49 | 35 minutes |

  So these searches replace those with double contact in the table above. On 2026-12-30 the user decided
  to state the three fields without the contact of `T₀`, and `SeparatedCalculations.lean` is changed.
- *Slack found by sampling*, without contact of `T₀`: 0.0113, 0.0098 and 0.0105 with a known second edge.
  For the whole fields the least values were not smaller.
- *Control.* We followed the boxes around the least configurations. With the bound raised by 0.010, 0.009
  and 0.010 one of them passes, and with 0.0112, 0.010 and 0.0112 none does.
- *Tests.* 600,000 boxes around random valid triangles: none was excluded, and there was no violation of
  the bound for `T₀`.
- The range of the second edge ends at `2.2`. That longer edges cannot occur has to be proved.
- *In Lean* (2026-12-30). `PairBox.lean` has the definitions and `PairSearch.lean` the proofs. The user
  approved the definitions and the 13 statements on 2026-12-30. They are proved, with the three standard
  axioms. `pseudo_shared_of_search`, `pseudo_egressive_of_search` and `not_large_of_search` say that the
  fields follow from the searches. The searches have been run in Lean, see below. The three fields differ only
  in the numbers in `PairGoal`, so there is one search and one correctness proof.
  - The approved definitions did not change. `PairGoal.not_excluded`, `le_of_search` and `le_of_checkParts`
    lost the assumption `0 ≤ G.high`, which the proofs do not need.
  - `PTriangle.len_le_of_area` in `HingeSearch.lean` now assumes an area of at most `1.36` instead of `1.35`.
    No run imports this file for its computation.
  - The second edge ends at `2.1` and not at `2.2`. The comparison in `PTriangle.len_le_of_area` still works
    with an area of at most `1.36`, and `T₀` has at most about `1.352`.
  - *Compiled run* of these definitions (evidence, not a proof): all 1,024 parts succeed for each field.
    `pseudo_shared` has 36.9 million pairs and depth 43, `pseudo_egressive` 27.3 million and 52, and
    `not_large` 52.8 million and 48. It took 90 minutes of processor time in total. The longest part is
    number 618 of `pseudo_egressive`, with 786 s.
  - *Run in Lean* (started 2026-12-30 at the user's request). There are 28 files, in `PseudoSharedRun/`,
    `PseudoEgressiveRun/` and `NotLargeRun/`. On 8 samples `native_decide` took about 5.2 times the compiled
    time plus 30 s for each million pairs. The model fitted to `pent3` counts mostly pairs and was wrong here.
    So the ranges are balanced with the new numbers. Part 618 of `pseudo_egressive` needs more than an hour
    alone, so it has its own file.
  - *First run* (2026-12-30). It reached its limit of 2 hours with 27 of the 28 files finished. So
    `pseudo_shared_native` and `not_large_native` are proved, with 9 and 11 additional axioms, and they have
    the types of the fields. The missing file is `PseudoEgressiveRun/Part5.lean` (part 618). Lake does not
    keep the order in which the files are given, and it started 16 files at once on the 8 cores we allowed.
    So the longest file started only after about 48 minutes. We started it again alone, with the same limits.
  - *Second run* (2026-12-30). The last file succeeded in 86 minutes. We had expected 71. So the three
    fields are finished for step 2 of the plan: `pseudo_shared_native`, `pseudo_egressive_native` and
    `not_large_native` have the types of the fields and depend on 9, 8 and 11 additional axioms. The 28
    files took 10.4 hours of processor time, without the interrupted attempt. The root file does not
    import them, and the main theorems still have only the three standard axioms.
  - Any change to `PairBox.lean` or a file it imports makes Lake run the searches again. Build them only
    with limits, and `PseudoEgressiveRun.Part5` first and alone or together with few others:
    `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 -p CPUQuota=800% -- timeout 7200 taskset -c 0-7 lake build AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part5`
    and then the same with `PseudoSharedRun`, `PseudoEgressiveRun` and `NotLargeRun`.
  - There is no tree of bounds for the second edge, so the files of a run do not repeat work.
  - Checked in a scratch file: the statements have the types of the fields, and the numbers are rounded in
    the right direction. 300,000 boxes around random valid triangles: none was excluded, and there was no
    violation of the bound for `T₀`.

## Search for `near_ice_ray` (proved with `native_decide`, 2026-12-31)

This is the last of the 8 fields of `SeparatedCalculations`. `IceRayBox.lean` has the definitions and
`NearIceRay.lean` the neighbourhood of the ice-ray. The user approved the definitions and 13 statements
on 2026-12-30. The statements are proved in `NearIceRayGeometry.lean` (the conditions which need no
search) and `IceRaySearch.lean`, with the three standard axioms. `near_ice_ray_of_search` says that the
field follows from `EdgeBox.full.dimerCheckParts k n i 1 = true` for all `i < 2 ^ k`, and `IceRayRun.lean`
proves this with `native_decide`.

- One approved statement changed: `gap_nonneg` lost the assumption on `δ`, which its proof does not use.
  `gap_nonneg`, `norm_sub_gammaB_le` and `norm_sub_gammaD_le` are now in `NearIceRayGeometry.lean`.
- `norm_sub_gammaB_le` has little room (`0.308` and `1/3`). `nlinarith` did not find a proof, and neither
  did a search for sum-of-squares multipliers. The proof bounds the height of the triangle by a linear
  function of the squared edges, and then only the four corners of a square remain.

- *Method.* It is the search of `pseudo_area` over the states of the shared edge. Both triangles are
  attached and the bound is `2 a_crit`. The ice-ray has exactly this area, so for boxes around it the test
  shows instead that the pair is close to the ice-ray.
- *Gap in the prototype.* `near` in `prototype/pair.cpp` tests only the shared pentagons (`t`, `δ`, `g`).
  The field also says that the outer pentagons are turned by at most `0.1` and that their centres are close
  to the curve `Γ`. The new test covers the rotations (`TriBox.turnedLow`). In samples, a larger rotation
  costs at least 0.0169 in the area. The centres need no search: the lengths of the edges are enough
  (`norm_sub_gammaB_le`).
- *Changes to the statements about the neighbourhood.* They were made before anything was proved about it.
  - The outer centres are within `1/3` of the curve and not `1/4`. With `1/4` the argument with the lengths
    fails, because the distance can be 0.308.
  - `|t| ≤ 2/25` (`nearShift`) and not `1/20`. Along the curve the area grows only by `σ t²`, so with
    `1/20` the search has to separate areas which differ by 0.0015, and one small part had not finished
    after 75 s. With `2/25` the difference is 0.0038 and the same part takes 14 s.
  - The coefficient of `δ` in `gammaAreaB_add_le` and `gammaAreaD_add_le` is `9/50` and not `4/25`, because
    `4/25` is too small for the larger `|t|`. It cancels in the sum. The least ratio in samples is 0.0198,
    and the draft claimed 0.01. We proved 0.001, see the next section.
- *Tests* (evidence, not a proof). 40,000 random boxes with 12 points each, against the pentagons in the
  plane and the isometry of `IsNearIceRay`: no accepted box contains a state outside of the
  neighbourhood. `gap_nonneg`: 18.6 million samples with `g < 0`, all with overlap.
  `norm_sub_gammaB_le` and its reflection: 20 million samples, largest distance 0.308.
- *Compiled run* of these definitions (evidence, not a proof): all 1,024 parts succeed, 183,572 boxes for
  the edge, depth at most 21, 60 minutes of processor time and 12 minutes on 7 cores. The longest part is
  number 0, which contains the ice-ray, with 710 s. For a run in Lean it should be divided further.
- *Run in Lean* (finished 2026-12-31, with the limits 8 cores, 12 GB and 2 hours). It took 50 minutes. The
  build times of the 9 files add up to 5.9 hours, and the longest file took 50 minutes. The result is
  `near_ice_ray_native`, with 9 additional axioms. `IceRayRun.lean` combines the 9 files in `IceRayRun/`.
  Part 0 is divided into 64 parts for the first two files (`dimerCheckParts_of_parts`). `EdgeBox.part`
  uses the lowest bit of the index first, so these are the parts `1024 * j` of `2 ^ 16`, and not the
  first 64. Three samples took 5.2 to 6.2 times as long as the compiled search.
- *All 8 fields* of `SeparatedCalculations` are now proved with `native_decide`. In a scratch file the 8
  theorems give a term of this type, with 93 additional axioms and without `sorry`. The main theorems
  still use `Calculations`. The lemmas needed for the change are proved, see the next section.

## From `SeparatedCalculations` to the main theorems (lemmas proved 2026-12-31)

The 8 lemmas which had `sorry` in `SeparatedCalculations.lean` are proved, with the three standard axioms.
`SeparatedCalculations.lean` now contains only the structure. Its fields did not change. Later on the same
day the main theorems were changed to use it, see the next section.

- *One changed statement.* In `gammaAreaB_add_le` and `gammaAreaD_add_le` the coefficient of
  `|δ| + |ω| + g` is `1/1000` and not `1/100`. In samples `1/100` holds, but with little room (least ratio
  0.0161), and our estimates are not precise enough for it. Only a positive coefficient is needed: at total
  area at most `2 a_crit` it makes all parameters zero.
- *The area inequality.* Two separating lines, one for each shared pentagon, give a lower bound for the
  area. `exists_lineAngle_le` gives such a line also without contact, by moving the pentagon until it
  touches. Near the ice-ray only one of the five directions is possible for each line
  (`exists_lineA`, `exists_lineC`). What remains is an inequality in `t`, `δ`, `g` and `ω`
  (`NearIceRayEstimate.lean`): we replace it by a polynomial of low degree and bound the error. The
  polynomial inequality (`NearIceRayPolynomial.lean`) has 24 cases. A linear program found the products of
  the assumptions which prove each case, and `linarith` checks them. That file was written by a script.
- *The reductions are shorter than before* (`SeparatedReduction.lean`). In Theorem 6.1 the shared pentagons
  need not touch, so the squeezing motion of stage 3 is not used.
- *Lemma 5.4.* The first attempt moved the outer pentagon of `T₀` with `Apex.exists_contact`. This needs an
  area less than `2κ²`, about 1.309, and `T₀` can have about 1.344. `exists_central` covers this. Its second
  case, that the shared edge is a longest edge of `T₀`, contradicts Lemmas 5.1 and 5.2.
- *Check of the whole chain.* In a scratch file the 8 runs and `SeparatedReduction.lean` give
  `ComputerResults` and Theorem 6.1, with 93 additional axioms and the three standard ones.

## The main theorems with `SeparatedCalculations` (finished 2026-12-31)

The user agreed to this change on 2026-12-31. The statements in `MainTheorem.lean`, `Excess.lean`,
`IceRay.lean` and `Uniqueness.lean` have the hypothesis `SeparatedCalculations` in place of `Calculations`.
Nothing else in them changed. `NativeCalculations.lean` is the separate file which was decided on
2026-12-27.

- To build `NativeCalculations.lean`, first build the 8 runs one after the other, with the commands in the
  sections above (more than 40 hours of processor time in total). If they are already built, it takes less
  than a second.
- *Files which must not change.* Lake repeats the searches if a file changes which their parts import.
  This includes files which have nothing to do with the searches: `Calculations.lean`,
  `DimerComputations.lean`, `Reduction.lean`, `DimerTheorem.lean`, `ComputerResults.lean` and all files
  which they import. Some comments in them are out of date for this reason. For example,
  `Calculations.lean` still says that it is the only hypothesis of the main theorem.
- *Deleted files.* On 2027-01-01 the user decided to delete `Squeeze.lean`, `PseudoDimerArea.lean`,
  `ThreeTriangles.lean` and `ReductionTheorem.lean`, which contained the reductions from `Calculations`. The
  main theorems did not need them any more, and only `Imports.lean` imported them, so no search is
  repeated. They are in the git history up to commit `c01cc03`. `Calculations.lean` cannot be deleted, see
  the previous item. Comments in it and in `Reduction.lean` and `ComputerResults.lean` still mention the
  deleted files.

## How the work was done

- Four self-contained lemmas were proved by DeepSeek V4.1 Flash, run through `pi`, each in its own
  file and in one attempt, with the statement fixed beforehand: `volume_tri`
  (`VolumeTriangle.lean`), `two_mul_volume_corners_le` (`CornerAngles.lean`),
  `exists_generic_height` (`GenericHeight.lean`) and `volume_stdPentagon` (`PentagonArea.lean`).
  Claude checked them. All definitions and the other proofs are by Claude.
- Friction is recorded as `TODO(guide):` in `MainTheorem.lean`, `Calculations.lean` and
  `ShortTriangle.lean`.

## Lean gotchas

- `𝒫` is Mathlib's powerset notation and cannot be a variable name. Use `𝔓`.
- Definitions that mention the inner product on `ℂ` must be `noncomputable`.
- `+ᵥ` on `Set ℂ` needs the pointwise import. `(u + ·) '' P` avoids it.
- Write `∀ᶠ t : ℝ in 𝓝[>] 0`. Without the type, `(t : ℂ)` in the body makes `t` complex.
- `nlinarith` on the coordinates of three or four points times out. Prove an identity in a
  frame first (`dot_frame`, `det_frame` in `ShortTriangle.lean`), and then the bounds.
- After `fin_cases`, `dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]` normalizes the indices
  without a flexible `simp`.
- The shell is fish. Wrap commands in `bash -c '…'` when the exit status matters.

## Working rules from the user (standing)

- Before anything expensive is run, set limits for CPU, memory and time (2026-12-24), and time a
  sample first. For example:
  `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=1000% -- timeout 480 …`
- Commit only when asked. Work on `main` (decided 2026-12-22). The remote is the private repository
  `jeffrey-dot-li/autoformalization-guide` on GitHub.
- Subagents only for self-contained proofs with fixed statements, never for definitions or for
  proofs that will be extended. One attempt, then take over. The only model is DeepSeek V4.1
  Flash through `pi`.
- Guide prose follows the plain register of arXiv:2608.23721 (see `assistants.md`).
- Record friction as `TODO(guide):` comments as it happens.
