# Prototype of the search for the remaining calculations

C++ and Python programs from 2026-12-24. They use floating point numbers without outward rounding, so
they are numerical evidence and not a proof. No Lean file depends on them. The method and the results
are described in `../HANDOFF.md`, and the statements in Lean are in `../OuterTriangle.lean` and
`../SeparatedCalculations.lean`.

| File | Content |
| --- | --- |
| `geo.h` | pentagons, double contacts, distances |
| `box.h` | the test for one triangle on a box |
| `soundness.cpp` | compares the bound of `box.h` with sampled triangles, on boxes of all sizes |
| `pair.cpp` | the searches for two triangles |
| `hinge.cpp` | the searches for three triangles, in independent parts |
| `gap.cpp` | the inequality `gammaAreaB_add_le` on a grid |
| `min_two.cpp`, `min_three.cpp` | least areas by direct sampling, without the code of `box.h` |
| `statements.py`, `parallel.py` | the statements of `OuterTriangle.lean` on random data |

```bash
for f in soundness pair hinge gap min_two min_three; do g++ -O3 -fopenmp $f.cpp -o /tmp/$f; done
/tmp/soundness 1                # argument: seed
/tmp/pair 0                     # 0 to 5: pseudo_area, pseudo_shared, pseudo_egressive, not_large,
                                #         dimer_isosceles, dimer pairs away from the ice-ray
/tmp/hinge 0 0 28               # 0 pent3, 1 pseudo_area3, 2 pent4_hinge; then part and number of parts
```

`hinge` prints: job, part, pairs, failed pairs, bounds, boxes which prove them, failed boxes, leaves
excluded by area, leaves excluded by shape, boxes used in the search. `pair` and `hinge` take a last
argument which is added to the bound. Above the least value the search has to fail.
