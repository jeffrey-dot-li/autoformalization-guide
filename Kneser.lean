import Kneser.Basic
import Kneser.BorsukUlam
import Kneser.KneserCounterExample
import Kneser.Connectivity
import Kneser.NeighborhoodComplex
import Kneser.LovaszTheorem2
import Kneser.LovaszTheorem3
import Kneser.KneserConjecture

/-!
# Kneser's conjecture via Lovász's topological proof

Work in progress, moved from `lean-homology` (`HomologyLean/KneserConjecture/`).
The plan follows Lovász, *Kneser's conjecture, chromatic number, and homotopy* (1978):
see `Kneser/KneserConjecture.md`.

This library is **not** part of the guide's case study. It is not a default build target,
it is not scanned by `scripts/check-gates.sh`, and it contains `sorry`s (Borsuk–Ulam is
assumed for now, to be closed later from a vendored proof). Build it with
`lake build Kneser`.
-/
