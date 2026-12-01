title: Fibered 3-manifolds and Veech groups (arXiv:2212.13320)
summary: Leininger, Rafi, Rouse, Shinkle, Verberne. Almost nothing is in Lean; a conditional arithmetic core is within reach, while the geometric half needs theories that do not exist yet.
note: This report comes from an early run with a small model (Claude Haiku), made before the survey procedure was written down, and its format differs from current reports. Its Mathlib citations were checked by hand; its estimate has not been checked against anything.
order: 1
---
# Formalization survey: Fibered 3-manifolds and Veech groups

Source: arXiv:2212.13320 (v3), Christopher J. Leininger, Kasra Rafi, Nicholas Rouse, Emily Shinkle, Yvon Verberne. Published in AGT 25 (2025) 1897–1915. Text used: TeX source from `https://arxiv.org/e-print/2212.13320`; line numbers refer to its `main.tex`. Mathlib surveyed: v4.35.0-rc3.

## 1. What the paper proves

- **Theorem `T:locally finite parabolics`** (l.160, proof l.427–447), conditional on Lehmer's conjecture. For a fibered face $F$, the set of rational classes whose Veech group has a parabolic is discrete in $F$.
- **Theorem `T:finite parabolics`** (l.454, proof l.460), conditional on Lehmer. Under an extra accumulation hypothesis on stretch factors, that set is finite.
- **Theorem `T:non-orientable`** (l.469, proof l.472–476). The same discreteness holds without Lehmer on $F^\tau$, using Liechti–Strenner and Schinzel.
- **Theorem `T:lonely leaves`** (l.174, proof l.559–781). For irrational $\alpha \in F$, the group $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Aff}_+(X_\alpha, q_\alpha)$. This is the only unconditional geometric result; its proof uses Teichmüller maps, compactness of quasiconformal maps, bounded geometry of leaves, and a contraction argument.

## 2. Verdict

Almost every row is not found in any Lean library; Mathlib has the Mahler measure, Descartes' rule of signs (for positive roots) and totally real fields, and nothing on Teichmüller theory, quadratic differentials or the Thurston norm. A conditional arithmetic core, with Lehmer and the cited geometry as hypotheses, is about 600–2,500 lines. The full paper is 8,000–20,000 lines or more, because its objects have to be built first.

## 3. Prior-art table

| Row (label, line) | Statement | Depends on | Proved or cited | Class | Evidence |
| --- | --- | --- | --- | --- | --- |
| `T:lonely leaves` (174) | $H_\alpha$ has finite index in Aff | rows below | proves | D | none |
| `Prop:H_alphaFI` (561–621) | $H_\alpha^{\mathrm{Aff}}$ finite index in SAff | qc compactness, bounded geometry, Lie subgroups of $\mathfrak{sl}_2(\mathbb R)$ | proves | D | subalgebra classification of $\mathfrak{sl}_2$ not found in `Mathlib/Algebra/Lie/Classical.lean` |
| Aff = SAff (628–781) | $\mathrm{Aff}_+ = \mathrm{SAff}$ | bounded geometry, contraction | proves | D | none |
| `P:constant subsequences` (553–557) | compactness of uniformly qc affine maps | qc compactness | proves | D | Arzelà–Ascoli exists ([ArzelaAscoli.lean:30](https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc3/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean#L30)); quasiconformal maps not found |
| `C:bounded geometry` (524–545) | saddle lengths bounded below | compact flow | proves | D | none |
| Leafwise $(X_\alpha, q_\alpha)$, Veech group (249–270) | a quadratic differential on each leaf | McMullen | cites | D | no Riemann surfaces or quadratic differentials in Mathlib |
| `T:Thurston cone` (197) | Thurston norm is linear on fibered cones | Thurston | cites | D | not in Mathlib; Tau Ceti has the Euler-class inequality only |
| `T:Fried cone` (203) | $\log\lambda = h$, convex on the cone | Fried | cites | D | none |
| `T:Teich poly` (220) | $\lambda$ is a root of the Teichmüller polynomial | McMullen | cites | D | none |
| `T:Schinzel` (315) | Mahler bound for totally real algebraic integers | Schinzel | cites | D | not found |
| `conj:Lehmer` (309) | Mahler measure $\ge \mu > 1$ | open problem | hypothesis | D | Mahler measure exists, Lehmer does not |
| Mahler measure (300) | $M(p)$ | — | defines | A | [MahlerMeasure.lean:81](https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc3/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81) |
| Descartes bound (~418) | at most $2N-2$ real roots | Descartes | cites | A (partial) | [RuleOfSigns.lean:346](https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc3/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L346), positive roots only |
| `T:Hubert–Lanneau` (275) | parabolic ⇒ totally real trace field | HL06 | cites | D | totally real number fields exist in Mathlib; the theorem does not |

## 4. Estimate

| Scope | Lean lines | Days | Confidence |
| --- | --- | --- | --- |
| Conditional arithmetic core: Theorems 1.1 and 1.2 with Lehmer and the cited geometry as hypotheses | 600–2,500 | 6–20 | low |
| Full paper, including `T:lonely leaves` | 8,000–20,000 | 80–200+ | very low |

The geometric half needs quadratic differentials, Teichmüller maps, Riemann surfaces and flows on 3-manifolds, none of which exist in Lean. Stating the cited theorems of Thurston, Fried and McMullen as hypotheses does not avoid this, because the hypotheses are about those objects.

## 5. Decisions for the researcher

- Whether the cited theorems (Thurston, Fried, McMullen, Hubert–Lanneau) are assumed or formalized. Assuming them is only possible for the arithmetic part.
- Whether Lehmer's conjecture is a hypothesis or the conditional theorems are dropped.

## 6. Search log

- Mathlib (local checkout): Veech, pseudo-Anosov, Teichmüller, quasiconformal, Thurston norm, mapping torus, Mahler, Lehmer, Salem, Pisot, Descartes, totally real, trace field, quadratic differential, Schinzel, Riemann surface. "Teichmüller" hits are roots of unity and Witt vectors, not Teichmüller spaces.
- Mathlib pull requests: none on Veech, pseudo-Anosov, quasiconformal, Thurston norm, quadratic differentials.
- Lean Pool: no relevant project. The `dilatations` project is about a category-theoretic notion, a false friend.
- Tau Ceti: `EulerClass.lean` states Thurston's Euler-class inequality; partial prior art for the Thurston-norm row only.
- GitHub code search: "Veech" hits are about interval exchanges; one "pseudo-Anosov" hit is an arithmetic exercise with no geometric content. **Not finished**: the rate limit ran out before "stretch factor" and some other searches.
- Zulip: not reached directly; searched through the web only.
