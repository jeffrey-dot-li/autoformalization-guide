# Calibration

The survey skill is only worth publishing if it recovers answers that are already
known. This folder records the test protocol and the results.

## Protocol

1. Run the skill on a paper whose formalization exists, **without telling it about the
   formalization**. For this repository's own case study the agent must not read
   `AutoformalizationGuide/CaseStudy/` or the guide, so run it from a directory that
   does not contain them (see "Isolation").
2. Compare the report with the known outcome: which rows were found as existing
   prior art, which rows turned out to be work, and the actual size and cost.
3. Record the comparison in a table below, with every discrepancy explained.

## Isolation

The survey agent searches Mathlib and Lean Pool and must not see the formalization it
is being tested against. Copy the Mathlib and Lean Pool checkouts to a scratch
directory, or run the agent with a working directory that holds only those two
checkouts. Report which directory was used.

## Known outcomes

| Paper | Known outcome | Source | Caveat |
| --- | --- | --- | --- |
| Grandis–Mauri, *Cubical sets and their site* (TAC 11(8), 2003) | about 7,300 lines in 13 files, 12 days, about $40 of agent usage at list prices | `guide/main.tex`, section "Metrics and cost" | About 5,100 of the lines come from an earlier project whose cost is not included, so the cost figure covers only part of the lines. The formalization also found that Theorem 8.1 is false as printed, which a survey cannot be expected to predict. |

Further calibration papers are needed. A paper counts as one only if its formalization
exists, its size and effort are documented, and it is not in the skill's own training
or reference text. None has been chosen yet.

## Earlier unverified runs

Two surveys were run with a Haiku subagent before the skill existed, on
arXiv:2005.07603 (Campion–Kapulkin–Maehara, cubical model for (∞, n)-categories) and
arXiv:2212.13320 (Leininger–Rafi–Rouse–Shinkle–Verberne, fibered 3-manifolds and Veech
groups). Their Mathlib citations were spot-checked and held up. Their effort estimates
rest on a single reference point and have no known correct answer to compare against.
They are not calibration results.

## Results

None yet.
