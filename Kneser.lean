module

public import Kneser.Basic
public import Kneser.BorsukUlam
public import Kneser.KneserCounterExample
public import Kneser.Connectivity
public import Kneser.NeighborhoodComplex
public import Kneser.LovaszTheorem2
public import Kneser.LovaszTheorem3
public import Kneser.KneserConjecture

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
