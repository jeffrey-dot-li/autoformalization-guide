title: Fibered 3-manifolds and Veech groups (arXiv:2212.13320)
summary: Leininger, Rafi, Rouse, Shinkle, Verberne. Almost none of the geometry is in Lean; a conditional arithmetic core (the Mahler-measure argument under Lehmer's conjecture) is within reach, while the headline theorems need theories that do not exist yet.
note: This report was produced by the survey agent as a light investigation, for $0.04. It is shown as the agent wrote it; we checked that the theorem numbers match the paper, and nothing else by hand.
date: 2026-12-17
level: Light
query: https://arxiv.org/abs/2212.13320
sources: [{"name":"Mathlib","repo":"leanprover-community/mathlib4","sha":"863b4fa6ef1ceaa4cc239a10006b71955bb73dcd","date":"2026-12-16T22:31:33.000Z"},{"name":"Tau Ceti","repo":"TauCetiProject/TauCeti","sha":"3950d3e65adecfd7c8ff05aa7e8f406370c30566","date":"2026-12-16T22:36:01.000Z"},{"name":"Lean Pool","repo":"LeanPool/lean-pool","sha":"a864a6194e66b814518e0100f6bb29105097700e","date":"2026-12-16T23:07:43.000Z"},{"name":"Formal Papers","repo":"google-deepmind/formal-papers","sha":"6fbdced1be1cb1154052f19f5ca64052e32dc819","date":"2026-12-11T15:53:08.000Z"}]
order: 1
---
# Formalization survey: Fibered 3-manifolds and Veech groups

Source: arXiv:2212.13320v3, Christopher J. Leininger, Kasra Rafi, Nicholas Rouse, Emily Shinkle, Yvon Verberne. Text used: TeX source `main.tex` from the arXiv e-print (v3).  
Date of survey: 2026-12-17. Mathlib version surveyed: commit `863b4fa` (Lean `v4.37.0`). Also searched: TauCeti `3950d3e65`, Lean Pool `a864a6194`, Formal Papers PaperLib `6fbdced1b` (per-period checkouts e.g. formal-papers-2022 `a21e820`, formal-papers-2017 `292364b`), Formal Conjectures `a7990fd`.

## 1. What the paper proves

- **Theorem 1.3** (`T:locally finite parabolics`, `main.tex:160`): for a fibered face $F$ of an orientable fibered hyperbolic 3-manifold, assuming Lehmer's Conjecture, the set of rational points $\bar\alpha\in F_{\mathbb Q}$ whose Veech group contains a parabolic element is discrete in $F$.
- **Theorem 1.4** (`T:lonely leaves`, `main.tex:174`): if $F$ is a fibered face of a closed orientable fibered hyperbolic 3-manifold, then for every non-rational $\alpha\in F-F_{\mathbb Q}$ and every leaf $S_\alpha$ of $\mathcal F_\alpha$, the abelian group $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Aff}_+(X_\alpha,q_\alpha)$.
- **Secondary refinements**: Theorem 4.2 (`T:finite parabolics`, `main.tex:454`) gives finiteness under a stronger entropy-accumulation hypothesis; Theorem 4.3 (`T:non-orientable`, `main.tex:469`) removes Lehmer's Conjecture on the $\tau^*$-fixed part of the orientation double cover, using Schinzel's theorem.

## 2. Verdict

Almost none of the geometric theory needed by the paper exists in Mathlib or the core libraries: only Mahler measure (Mathlib, class A), the Lehmer statement (Formal Conjectures, statement only), trace-field/totally-real definitions, and closed-surface Teichmüller/mapping-class fragments are reusable; pseudo-Anosov and Teichmüller developments exist only in AI-generated unreviewed repositories outside the core libraries. Both main theorems are class E and need a whole theory built first. A conditional core assuming the cited deep theorems is roughly a 25–70 day project (6k–15k lines), while a full formalization from Mathlib is a multi-month to multi-year project (60k–200k+ lines).

## 3. Prior-art table

| Label (file:line) | Statement | Depends on | Proved or cited | Class (A–E) | Can it be stated in Lean? | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| Definition of Mahler measure (`main.tex:295`, Def 2.12) | For $p(x)=a_0\prod(x-\gamma_i)\in\mathbb C[x]$, $\mathcal M(p)=\lvert a_0\rvert\prod\max(1,\lvert\gamma_i\rvert)$. | — | Defined in paper | A | can be stated today | [`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:84`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L84), root formula at `:229`; also [`TauCeti/NumberTheory/Height/MahlerMeasure.lean:66`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L66), [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:38`](https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L38) |
| Conjecture 2.13 (`conj:Lehmer`, `main.tex:309`) | There is $\mu>1$ such that every $p\in\mathbb Z[x]$ with a root not a root of unity has $\mathcal M(p)\ge\mu$. | Mahler measure | Conjecture (assumed) | E | can be stated today | Statement only, with `sorry`, at [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:49`](https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L49)–`:58`; equivalence with $M(f)>1$ uses Kronecker ([`TauCeti/NumberTheory/Height/MahlerMeasure.lean:157`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L157)) |
| Theorem 2.14 (`T:Schinzel`, `main.tex:315`) | For a minimal polynomial of an algebraic integer $\notin\{0,\pm1\}$ with all roots real, $\mathcal M(p)\ge((1+\sqrt5)/2)^{\deg(p)/2}$. | Mahler measure | Cited from Schinzel | E | can be stated today | Not found in Mathlib, TauCeti, PaperLib, Formal Conjectures, Palomar, or GitHub code search; related Palomar entries are Smyth's non-reciprocal theorem, a different statement |
| Theorem 2.1 (`T:Thurston cone`, `main.tex:197`) | Fibered cones and the Thurston norm on $H^1(M_f)$ with $\lVert\alpha\rVert_T=-\chi(S_\alpha)$. | — | Cited from Thurston | E | needs a whole theory built first | TauCeti has mapping tori and a minimal-genus/Thurston-norm discussion, but not the theorem: [`TauCeti/Topology/VirtuallyFibered.lean:51`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/Topology/VirtuallyFibered.lean#L51), [`TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean:140`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L140) |
| Theorem 2.2 (`T:Fried cone`, `main.tex:203`) | A fibered cone and continuous convex homogeneous entropy function $\mathfrak h$ on it. | Thurston cone | Cited from Fried | E | needs a whole theory built first | Not found in local libraries or Palomar |
| Theorem 2.3 (`T:Teich poly`, `main.tex:220`) | For $\alpha\in\mathcal C_{\mathbb Z}$, the stretch factor is the largest-modulus root of the specialized Teichmüller polynomial. | Fried cone | Cited from McMullen | E | needs a whole theory built first | No Teichmüller polynomial found in Mathlib, TauCeti, PaperLib, Palomar, or GitHub Lean search |
| Corollary 2.4 (`main.tex:225`, unlabelled) | $\alpha\mapsto\lVert\alpha\rVert_T\mathfrak h(\alpha)$ is continuous and constant on rays. | Thurston cone, Fried cone | Cited/observed by McMullen | E | needs a whole theory built first | Not found |
| Corollary 2.5 (`C:asymptotics`, `main.tex:229`) | Distinct integral classes in the cone have $\lvert\chi(S_{\alpha_n})\rvert\to\infty$, and away from $\partial\mathcal C$, $\log\lambda\asymp 1/\lvert\chi\rvert\to0$. | Cor 2.4, Thurston cone | Cited from McMullen | E | needs a whole theory built first | Not found |
| Theorem 2.9 (`theorem: totally real trace field if parabolics`, `main.tex:275`) | If a nonelementary Veech group contains a parabolic element, its trace field is totally real. | — | Cited from Hubert–Lanneau | E | needs a whole theory built first | Trace field and totally real are definable/available: [`PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean:292`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292), [`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:49`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L49); the Veech-group theorem is absent |
| Theorem 2.10 (`T:pA trace generates`, `main.tex:282`) | For a Veech group containing a pseudo-Anosov, the trace field is $\mathbb Q(\lambda(f)+\lambda(f)^{-1})$. | — | Cited from McMullen / Kenyon–Smillie | E | needs a whole theory built first | Same trace-field definition available; no Veech-group formalization found |
| Lemma 3.1 (`L:Hironaka finite`, `main.tex:345`) | In the braid $\sigma_1\sigma_2^{-1}$ example, $\lambda(f_{\alpha_n})\to1$ for every sequence of distinct integral classes. | Teich poly, Fried cone | Proved in paper | E | needs a whole theory built first | Braid mapping torus and Teichmüller polynomial not found |
| Theorem 4.2 (`T:finite parabolics`, `main.tex:454`) | Under uniqueness of the accumulation point $1$ of stretch factors, assuming Lehmer, only finitely many rational points give parabolics. | Trace-field theorems, Teich poly, Mahler, Lehmer | Proved in paper | E | needs a whole theory built first | Not found |
| Theorem 4.3 (`T:non-orientable`, `main.tex:469`) | On the $\tau^*$-fixed part of the orientation double cover, parabolic rational points are discrete without assuming Lehmer. | Trace-field theorems, Teich poly, Schinzel, Mahler | Proved in paper | E | needs a whole theory built first | Not found |
| Lemma 5.1 (`L:compact flow`, `main.tex:493`) | For $\alpha\in F-F_{\mathbb Q}$ there is a compact subsurface $Z\subset S_\alpha$ with $M=\bigcup_{s\in[0,1]}\psi_s^\alpha(Z)$. | — | Proved in paper | E | needs a whole theory built first | No infinite-type leaf/Teichmüller flow development found |
| Corollary 5.2 (`C:compact translates`, `main.tex:513`) | $S_\alpha=\bigcup_{h\in H_\alpha^{\mathrm{Aff}}[0,1]}h(Z)$. | Lemma 5.1 | Proved in paper | E | needs a whole theory built first | Not found |
| Corollary 5.3 (`C:bounded geometry`, `main.tex:524`) | Uniform bounded geometry of $(X_\alpha,q_\alpha)$: saddle-connection length bound, bounded cone angles, completeness. | Cor 5.2 | Proved in paper | E | needs a whole theory built first | Not found |
| Proposition 5.5 (`P:constant subsequences`, `main.tex:553`) | Bounded quasi-conformal distortion sequences in $\mathrm{Aff}_+(X_\alpha,q_\alpha)$ stabilize after subsequence and left multiplication by $H_\alpha^{\mathrm{Aff}}[0,1]$. | Cor 5.2, Cor 5.3 | Proved in paper | E | needs a whole theory built first | Not found; quasi-conformal compactness absent from core libraries |
| Proposition 5.6 (`Prop:H_alphaFI`, `main.tex:561`) | $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{SAff}(X_\alpha,q_\alpha)$. | Prop 5.5 | Proved in paper | E | needs a whole theory built first | Not found |
| Proposition 5.7 (`main.tex:628`, unlabelled) | $\mathrm{Aff}_+(X_\alpha,q_\alpha)=\mathrm{SAff}(X_\alpha,q_\alpha)$. | Prop 5.6, Cor 5.3 | Proved in paper | E | needs a whole theory built first | Not found |
| Theorem 1.3 (`T:locally finite parabolics`, `main.tex:160`) | Assuming Lehmer, parabolic rational points form a discrete set in the fibered face. | Thm 2.9, Thm 2.10, Thm 2.3, Cor 2.5, Mahler, Lehmer | Proved in paper | E | needs a whole theory built first | No formalization of the theorem found in Formal Papers (checked arXiv `2212.13320`), Palomar, or GitHub |
| Theorem 1.4 (`T:lonely leaves`, `main.tex:174`) | For closed orientable fibered hyperbolic $M$ and $\alpha\in F-F_{\mathbb Q}$, $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Aff}_+(X_\alpha,q_\alpha)$. | Lemma 5.1, Cor 5.2, Cor 5.3, Prop 5.5, Prop 5.6, Prop 5.7 | Proved in paper | E | needs a whole theory built first | No formalization found; external AI library has pseudo-Anosov/Teichmüller pieces but no Veech groups/fibered faces |

**Reusable external material (not raising the class of any row):**

- Formal Papers PaperLib has `Matrix.GeneralLinearGroup.traceField` ([`PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean:292`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292)) and closed-genus `Fuchsian.TeichmullerSpace` ([`PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean:1263`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean#L1263)), plus substantial surface mapping-class code.
- TauCeti has `TauCeti.mahlerMeasure` ([`TauCeti/NumberTheory/Height/MahlerMeasure.lean:66`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L66)), Kronecker's theorem (`:157`), minimal genus/Thurston-norm discussion ([`TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean:140`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L140)), and a Descartes/Bernstein sign-variation bound ([`TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean:200`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean#L200)).
- The unreviewed, AI-generated repository `shuxuezhuyi/lean-low-dimensional-topology` at commit `32410dd4a6d25ba4f63e21e4a71680a7dfb45d85` (Lean/Mathlib v4.36.0, not registered in Palomar) contains `IsPseudoAnosov` (https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/PseudoAnosov.lean#L25), quadratic-differential natural coordinates, Teichmüller theory, Nielsen–Thurston classification, and an `Unproved/` directory; no Veech groups, fibered faces, or Teichmüller polynomials were found. Code search reported `sorry` in external files, and the repository has 13 files under `Unproved/`.

## 4. Estimate

| Scope | Lean lines | Files | Days | Agent cost | Confidence |
| --- | --- | --- | --- | --- | --- |
| Arithmetic-only package (Mahler measure API, Lehmer statement, Schinzel theorem, trace-field/totally-real glue) | 400–1,200 | 3–8 | 3–10 | $20–$100 | Medium |
| Conditional core: abstract interfaces for fibered cones, stretch factors, Teichmüller polynomials, Veech/affine groups and leaves; proofs of Sections 3–5 assuming cited theorems as axioms | 6,000–15,000 | 18–40 | 25–70 | $400–$2,000 | Low |
| Full formalization from Mathlib (all cited deep theorems proved, including Thurston/Fried/McMullen and infinite-type leaf geometry) | 60,000–200,000+ | 150–400+ | 12–36 calendar months | $15,000–$80,000+ | Low |

**Rows driving the estimate.** Theorem 2.1 (Thurston norm/fibered cones), Theorem 2.2 (Fried cone/entropy function), Theorem 2.3 (Teichmüller polynomial), and especially the infinite-type leaf machinery in Section 5 (Lemma 5.1, Corollary 5.3, Propositions 5.5–5.7). Even the conditional core needs non-trivial definitions of foliations, return-time groups, quadratic differentials on infinite-type surfaces, and affine homeomorphism groups.

**Risky rows.** Theorems 2.9/2.10 and 2.3 are cited without proof, so assuming them as axioms is the only realistic conditional route. Lemma 3.1 requires a specific braid mapping torus and specialized polynomial; it is peripheral to the main theorems but still a concrete geometry/algebra project. The bounded-geometry and quasi-conformal compactness arguments driving Proposition 5.5 rely on analysis absent from Mathlib.

**Reference point.** Grandis–Mauri, *Cubical sets and their site*, was about 7,300 lines in 13 files over 12 days with an AI agent (about 5,100 lines reused from an earlier project). This paper is much farther away: its core inputs are research-level low-dimensional topology and Teichmüller theory, not combinatorial algebra, and the available AI-generated low-dimensional-topology library is unreviewed and pinned to an older Mathlib.

## 5. Decisions for the researcher

- **Which cited theorems may be assumed.** Assuming Thurston's fibered-cone theorem, Fried's theorem, McMullen's Teichmüller-polynomial and trace-field theorems, Hubert–Lanneau, and Schinzel turns the problem into the conditional core (6k–15k lines); proving them moves to the full scope (60k–200k+ lines).
- **Arithmetic-only vs main theorems.** Restricting to Mahler measure, Lehmer, Schinzel, and trace-field definitions is 400–1,200 lines; including Theorems 1.3 and 1.4 requires the low-dimensional topology stack.
- **Use of external unreviewed code.** Porting `shuxuezhuyi/lean-low-dimensional-topology` from Mathlib v4.36.0 and checking its unproved/external dependencies could save substantial work on Teichmüller space and pseudo-Anosov definitions, but adds trust and maintenance risk; deciding against it increases the estimate.
- **Handling infinite-type leaves.** Encoding $(X_\alpha,q_\alpha)$ and $H_\alpha^{\mathrm{Aff}}$ as an abstract interface is enough for a conditional statement of Theorem 1.4 but not for its proof; building actual leaves/quadratic differentials is a major theory project.
- **Conventions.** Whether to use Mahler measure via Mathlib's analytic definition or the root product (they are proved equal), and whether derivatives of affine maps land in $\mathrm{SL}_2/\pm I$ or $\mathrm{GL}_2^+/\pm I$ (Remark 2.8), affect statement-level formalization.

## 6. Starting points for the formalization

- **Where to start.** The arithmetic side is ready: Mathlib's `Polynomial.mahlerMeasure` and `mahlerMeasure_eq_leadingCoeff_mul_prod_roots` ([`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:84`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L84), `:229`), TauCeti's algebraic Mahler measure and Kronecker theorem ([`TauCeti/NumberTheory/Height/MahlerMeasure.lean:66`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L66), `:157`), Formal Conjectures' Lehmer statement ([`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:49`](https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L49)), PaperLib's `traceField` ([`PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean:292`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292)), and Mathlib's `NumberField.IsTotallyReal` ([`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:49`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L49)) are the immediate building blocks. Schinzel's theorem is the main missing arithmetic result.
- **Possible shortcuts.** For Theorem 1.3, abstract the geometric inputs (Teichmüller polynomial term count, stretch factor as largest root, asymptotics, trace-field theorems) and formalize only the Descartes/Mahler contradiction. TauCeti has a Descartes sign-variation bound at [`TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean:200`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean#L200), though its exact application to the root-count bound in the paper was not verified. For closed-surface foundations, PaperLib's `TeichmullerSpace` is more trustworthy than the external AI repository, but it covers closed genus $\ge2$ surfaces, not the infinite-type leaves of Theorem 1.4.
- **Least certain.** The claim that `shuxuezhuyi/lean-low-dimensional-topology` contains no Veech/fibered-face material relies on GitHub code search, which is partial; the exact `sorry` status of its geometry files was not verified (a path-filtered code-search query returned no usable count). The Palomar absence claims rely on API keyword queries and might miss differently named entries.
- **Gaps in the paper.** The paper's proof of Theorem 1.4 uses quasiconformal compactness and the Lie-subalgebra classification with only sketches (e.g. `main.tex:553`–`main.tex:620`), and the proof of Theorem 2.9 for quadratic differentials is only explained by a remark (`main.tex:287`–`main.tex:293`). The stretch-factor convergence Lemma 3.1 is proved explicitly, but the Teichmüller polynomial specialization itself is imported from McMullen without construction.

## 7. Search log

1. **Local Mathlib/TauCeti/PaperLib searches** (`rg` for `mahlerMeasure`, `Lehmer`, `Veech`, `pseudoAnosov`, `Thurston`, `traceField`, `Teichmuller`, `QuadraticDifferential`): finished. Found Mahler measure, Kronecker, trace-field definition, totally-real definition, closed-genus Teichmüller space; no Veech groups/pseudo-Anosov in Mathlib/TauCeti/PaperLib.
2. **Formal Papers per-period checkouts**: searched `formal-papers-*/` `formalization.yaml` and `README.md` by paper title and author names, and `ls formal-papers-2022/arxiv/2212.13320`; finished. No formalization of this paper or its main theorem found; no pseudo-Anosov/Veech paper found.
3. **Formal Conjectures**: `rg` for `Lehmer`, `Mahler`, `Veech`, `pseudo-Anosov`; finished. Found Lehmer's conjecture statement with `sorry`, no proof; no Veech/pseudo-Anosov material.
4. **Lean Pool**: `rg` over [`LeanPool/projects/`](https://github.com/LeanPool/lean-pool/tree/a864a6194e66b814518e0100f6bb29105097700e/LeanPool/projects) and [`LeanPool/`](https://github.com/LeanPool/lean-pool/tree/a864a6194e66b814518e0100f6bb29105097700e/LeanPool) for `Lehmer`, `Veech`, `pseudo`, `fibered`, `Mahler`; finished. Found only unrelated `LehmerE10`, `classification-of-surfaces`, and generic pseudometric/mahler-compactness material.
5. **Palomar API**: queries `Veech`, `pseudo-Anosov`, `Anosov`, `fibered`, `Thurston`, `Schinzel`, `Mahler measure`, `mapping class`, `Teichmuller`, `Lehmer`, `totally real Mahler`, `low-dimensional topology`, `shuxuezhuyi`; finished. Found one interval-exchange/Veech-adjacent entry (`PALOMAR-2026-11-09-000010`, not this paper), many Mahler/Lehmer-related entries, and no entry for this paper or for `shuxuezhuyi/lean-low-dimensional-topology`. Note: the API response reports a global total rather than a per-query count; result inspection was limited to returned entries.
6. **GitHub code search**: queries `pseudoAnosov language:lean`, `VeechGroup language:lean`, `"Thurston norm" language:lean`, `Schinzel mahler language:lean`, `"golden ratio" mahler language:lean`, plus repo-restricted queries on `shuxuezhuyi/lean-low-dimensional-topology` (`Veech`, `fibered`, `trace field`, `mapping torus`, `Thurston`, `Affine homeomorphism`, `hyperbolic 3-manifold`, `IsPseudoAnosov`); finished. Found the external low-dimensional-topology repository and TauCeti's upstream Thurston-norm files; no Veech group or fibered-face Lean code. GitHub code search is rate-limited and index-dependent; absence is recorded as search-dependent.
7. **Mathlib pull requests**: `search/issues` for `Veech`, `pseudo-Anosov`, `Thurston norm`, `fibered face`; finished, no matching PRs.
8. **External repository inspection**: fetched `shuxuezhuyi/lean-low-dimensional-topology` README, `lean-toolchain`, `lakefile.toml`, commit SHA, file tree, and `PseudoAnosov.lean`; finished. It pins Lean/Mathlib v4.36.0, is AI-generated/unreviewed, and is not in the local checkouts.
9. **Descartes/Sturm search**: `rg` in Mathlib and TauCeti for `Descartes`, `signVariations`; finished. Found Mathlib Sturm sequences and TauCeti Bernstein/Descartes material.

## 8. Verification

Re-opened and checked: main.tex lines for all theorem/lemma statements and labels (`main.tex:143`–`:790`); [`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:57`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L57), `:84`, `:229`; [`TauCeti/NumberTheory/Height/MahlerMeasure.lean:66`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L66), `:157`; [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:38`](https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L38)–`:59`; [`PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean:292`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292); [`PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean:1263`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean#L1263); [`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:49`](https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L49); [`TauCeti/Topology/VirtuallyFibered.lean:51`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/Topology/VirtuallyFibered.lean#L51); [`TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean:140`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L140); [`TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean:200`](https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/RingTheory/Polynomial/Bernstein/Interval.lean#L200); `shuxuezhuyi/lean-low-dimensional-topology` README/toolchain and `PseudoAnosov.lean:25` at commit `32410dd4a6d25ba4f63e21e4a71680a7dfb45d85`.

Corrections made during verification: initially I treated Teichmüller space as absent outside TauCeti; corrected after finding [`PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean) and the external low-dimensional-topology repository. Unverified or removed claims: exact `sorry` count inside `shuxuezhuyi` geometry files (not established), and any claim of complete absence from GitHub search (recorded as search-dependent). Palomar entry `PALOMAR-2026-12-14-000028` was inspected only at the abstract/theorem-name level and does not contain Schinzel's theorem for totally real algebraic integers.

```survey-graph
{
 "nodes": [
  {
   "id": "D:mahler",
   "label": "Def 2.12 (Mahler measure)",
   "kind": "definition",
   "statement": "For $p(x)=a_0\\prod_i(x-\\gamma_i)\\in\\mathbb C[x]$, $\\mathcal M(p)=|a_0|\\prod_i\\max(1,|\\gamma_i|)$.",
   "status": "A",
   "proved_in_paper": false,
   "statable": "now",
   "source": "main.tex:295",
   "evidence": [
    {
     "text": "Polynomial.mahlerMeasure",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L84"
    },
    {
     "text": "mahlerMeasure_eq_leadingCoeff_mul_prod_roots",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L229"
    },
    {
     "text": "TauCeti.mahlerMeasure",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/NumberTheory/Height/MahlerMeasure.lean#L66"
    },
    {
     "text": "Formal Conjectures root-product definition",
     "ref": "https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L38"
    }
   ]
  },
  {
   "id": "C:lehmer",
   "label": "Conj 2.13 (Lehmer)",
   "kind": "conjecture",
   "statement": "There is $\\mu>1$ such that every $p\\in\\mathbb Z[x]$ with a root not a root of unity has $\\mathcal M(p)\\ge\\mu$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "now",
   "source": "main.tex:309",
   "evidence": [
    {
     "text": "LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem (statement with sorry)",
     "ref": "https://github.com/google-deepmind/formal-conjectures/blob/a7990fd952c136995473b4196aeb42fbe4eed81b/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L58"
    }
   ],
   "note": "Formal Conjectures has the equivalent statement 1 < lehmerConstant with no proof."
  },
  {
   "id": "T:schinzel",
   "label": "Thm 2.14 (Schinzel)",
   "kind": "theorem",
   "statement": "If $p$ is the minimal polynomial of an algebraic integer not in $\\{0,\\pm1\\}$ with all roots real, then $\\mathcal M(p)\\ge ((1+\\sqrt5)/2)^{\\deg(p)/2}$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "now",
   "source": "main.tex:315",
   "evidence": [
    {
     "text": "Searched Mathlib, TauCeti, PaperLib, Formal Conjectures, Palomar and GitHub code search; not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Schinzel"
    }
   ],
   "note": "Related Schinzel names in TauCeti/Palomar refer to Hypothesis H or non-reciprocal Mahler bounds, not this theorem."
  },
  {
   "id": "T:thurston-cone",
   "label": "Thm 2.1 (Thurston cone)",
   "kind": "theorem",
   "statement": "For $M=M_f$, there are finitely many open convex polyhedral cones in $H^1(M)$ whose integral points are exactly the fibration classes, and a Thurston norm linear on each cone with $\\|\\alpha\\|_T=-\\chi(S_\\alpha)$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:197",
   "evidence": [
    {
     "text": "TauCeti virtually fibered notion only",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/Topology/VirtuallyFibered.lean#L51"
    },
    {
     "text": "TauCeti minimal genus/Thurston norm discussion",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3950d3e65adecfd7c8ff05aa7e8f406370c30566/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L140"
    }
   ]
  },
  {
   "id": "T:fried-cone",
   "label": "Thm 2.2 (Fried cone)",
   "kind": "theorem",
   "statement": "There is a fibered cone $\\mathcal C$ such that integral sections correspond to $\\mathcal C$, with a continuous convex homogeneous degree-(-1) function $\\mathfrak h$ matching $\\log\\lambda(f_\\alpha)$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:203",
   "evidence": [
    {
     "text": "Not found in local libraries or Palomar",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=fibered"
    }
   ]
  },
  {
   "id": "T:teich-poly",
   "label": "Thm 2.3 (Teichmuller polynomial)",
   "kind": "theorem",
   "statement": "For $\\alpha\\in\\mathcal C_{\\mathbb Z}$, the stretch factor $\\lambda(f_\\alpha)$ is a root of the specialized Teichmuller polynomial with largest modulus.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:220",
   "evidence": [
    {
     "text": "No Teichmuller polynomial found in Mathlib, TauCeti, PaperLib or Palomar",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "C:ray-bound",
   "label": "Cor 2.4 (ray-homogeneous bound)",
   "kind": "corollary",
   "statement": "$\\alpha\\mapsto\\|\\alpha\\|_T\\mathfrak h(\\alpha)$ is continuous and constant on rays; bounded on $\\mathbb R_+K$ for compact $K\\subset\\mathcal C$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:225",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Thurston"
    }
   ]
  },
  {
   "id": "C:asymptotics",
   "label": "Cor 2.5 (asymptotics of stretch factors)",
   "kind": "corollary",
   "statement": "For distinct $\\alpha_n\\in\\mathcal C_{\\mathbb Z}$, $|\\chi(S_{\\alpha_n})|\\to\\infty$, and away from $\\partial\\mathcal C$, $\\log\\lambda(f_{\\alpha_n})\\asymp 1/|\\chi(S_{\\alpha_n})|\\to0$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:229",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Thurston"
    }
   ]
  },
  {
   "id": "T:parabolic-trace-field",
   "label": "Thm 2.9 (parabolic implies totally real trace field)",
   "kind": "theorem",
   "statement": "If a nonelementary Veech group contains a parabolic element, then its trace field is totally real.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:275",
   "evidence": [
    {
     "text": "Matrix.GeneralLinearGroup.traceField",
     "ref": "https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292"
    },
    {
     "text": "NumberField.IsTotallyReal",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/863b4fa6ef1ceaa4cc239a10006b71955bb73dcd/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L49"
    }
   ]
  },
  {
   "id": "T:pa-trace-field",
   "label": "Thm 2.10 (pseudo-Anosov generates trace field)",
   "kind": "theorem",
   "statement": "For a Veech group containing a pseudo-Anosov, the trace field is $\\mathbb Q(\\lambda(f)+\\lambda(f)^{-1})$.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "main.tex:282",
   "evidence": [
    {
     "text": "traceField definition available",
     "ref": "https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean#L292"
    }
   ]
  },
  {
   "id": "L:hironaka-finite",
   "label": "Lemma 3.1 (Hironaka example stretch factors)",
   "kind": "lemma",
   "statement": "For every sequence of distinct integral classes in the braid $\\sigma_1\\sigma_2^{-1}$ fibered cone, $\\lambda(f_{\\alpha_n})\\to1$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:345",
   "evidence": [
    {
     "text": "Braid mapping torus and Teichmuller polynomial not found in core libraries",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "T:finite-parabolics",
   "label": "Thm 4.2 (finite parabolics)",
   "kind": "theorem",
   "statement": "Under the hypothesis that $1$ is the only accumulation point of stretch factors, assuming Lehmer, only finitely many rational points in $F$ give Veech groups with parabolics.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:454",
   "evidence": [
    {
     "text": "Not found in Palomar or GitHub Lean search",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  },
  {
   "id": "T:non-orientable",
   "label": "Thm 4.3 (non-orientable case)",
   "kind": "theorem",
   "statement": "For the orientation double cover of a non-orientable fibered 3-manifold, parabolic rational points on the $\\tau^*$-fixed part are discrete without Lehmer, using Schinzel.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:469",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  },
  {
   "id": "L:compact-flow",
   "label": "Lemma 5.1 (compact flow subsurface)",
   "kind": "lemma",
   "statement": "For $\\alpha\\in F-F_{\\mathbb Q}$ there is a compact subsurface $Z\\subset S_\\alpha$ with $M=\\bigcup_{s\\in[0,1]}\\psi_s^\\alpha(Z)$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:493",
   "evidence": [
    {
     "text": "No formalization of infinite-type leaves or Teichmuller flow found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "C:compact-translates",
   "label": "Cor 5.2 (compact translates)",
   "kind": "corollary",
   "statement": "$S_\\alpha=\\bigcup_{h\\in H_\\alpha^{\\mathrm{Aff}}[0,1]}h(Z)$ for $Z$ as in Lemma 5.1.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:513",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "C:bounded-geometry",
   "label": "Cor 5.3 (bounded geometry)",
   "kind": "corollary",
   "statement": "Uniform bounded geometry of $(X_\\alpha,q_\\alpha)$: lower saddle-connection length bound, uniformly bounded cone angles, and completeness.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:524",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "P:constant-subsequences",
   "label": "Prop 5.5 (constant subsequences)",
   "kind": "proposition",
   "statement": "Bounded-distortion sequences in $\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)$ admit a subsequence with $h_{n_k}\\circ g_{n_k}=h_{n_0}\\circ g_{n_0}$ for $h_{n_k}\\in H_\\alpha^{\\mathrm{Aff}}[0,1]$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:553",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Teichmuller"
    }
   ]
  },
  {
   "id": "P:h-alpha-fi",
   "label": "Prop 5.6 (H_alpha finite index in SAff)",
   "kind": "proposition",
   "statement": "If $\\alpha\\in F-F_{\\mathbb Q}$, then $H_\\alpha^{\\mathrm{Aff}}$ has finite index in $\\mathrm{SAff}(X_\\alpha,q_\\alpha)$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:561",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  },
  {
   "id": "P:aff-saff",
   "label": "Prop 5.7 (Aff = SAff)",
   "kind": "proposition",
   "statement": "$\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)=\\mathrm{SAff}(X_\\alpha,q_\\alpha)$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:628",
   "evidence": [
    {
     "text": "Not found",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  },
  {
   "id": "T:locally-finite-parabolics",
   "label": "Thm 1.3 (locally finite parabolics)",
   "kind": "theorem",
   "statement": "Assuming Lehmer's Conjecture, for the fibered face of an orientable fibered hyperbolic 3-manifold, the rational points whose Veech group contains a parabolic are discrete in $F$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:160",
   "evidence": [
    {
     "text": "No formalization found in Formal Papers arXiv 2212.13320, Palomar, or GitHub",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  },
  {
   "id": "T:lonely-leaves",
   "label": "Thm 1.4 (lonely leaves)",
   "kind": "theorem",
   "statement": "For a closed orientable fibered hyperbolic 3-manifold and $\\alpha\\in F-F_{\\mathbb Q}$, $H_\\alpha^{\\mathrm{Aff}}$ has finite index in $\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)$.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "main.tex:174",
   "evidence": [
    {
     "text": "No formalization found in core libraries or Palomar",
     "ref": "https://data.palomar-registry.org/api/v1/results?q=Veech"
    }
   ]
  }
 ],
 "edges": [
  {
   "from": "C:lehmer",
   "to": "D:mahler"
  },
  {
   "from": "T:schinzel",
   "to": "D:mahler"
  },
  {
   "from": "T:fried-cone",
   "to": "T:thurston-cone"
  },
  {
   "from": "T:teich-poly",
   "to": "T:fried-cone"
  },
  {
   "from": "T:teich-poly",
   "to": "T:thurston-cone"
  },
  {
   "from": "C:ray-bound",
   "to": "T:fried-cone"
  },
  {
   "from": "C:ray-bound",
   "to": "T:thurston-cone"
  },
  {
   "from": "C:asymptotics",
   "to": "C:ray-bound"
  },
  {
   "from": "C:asymptotics",
   "to": "T:thurston-cone"
  },
  {
   "from": "L:hironaka-finite",
   "to": "T:teich-poly"
  },
  {
   "from": "L:hironaka-finite",
   "to": "T:fried-cone"
  },
  {
   "from": "T:finite-parabolics",
   "to": "T:parabolic-trace-field"
  },
  {
   "from": "T:finite-parabolics",
   "to": "T:pa-trace-field"
  },
  {
   "from": "T:finite-parabolics",
   "to": "T:teich-poly"
  },
  {
   "from": "T:finite-parabolics",
   "to": "D:mahler"
  },
  {
   "from": "T:finite-parabolics",
   "to": "C:lehmer"
  },
  {
   "from": "T:non-orientable",
   "to": "T:parabolic-trace-field"
  },
  {
   "from": "T:non-orientable",
   "to": "T:pa-trace-field"
  },
  {
   "from": "T:non-orientable",
   "to": "T:teich-poly"
  },
  {
   "from": "T:non-orientable",
   "to": "T:schinzel"
  },
  {
   "from": "T:non-orientable",
   "to": "D:mahler"
  },
  {
   "from": "C:compact-translates",
   "to": "L:compact-flow"
  },
  {
   "from": "C:bounded-geometry",
   "to": "C:compact-translates"
  },
  {
   "from": "P:constant-subsequences",
   "to": "C:compact-translates"
  },
  {
   "from": "P:constant-subsequences",
   "to": "C:bounded-geometry"
  },
  {
   "from": "P:h-alpha-fi",
   "to": "P:constant-subsequences"
  },
  {
   "from": "P:aff-saff",
   "to": "P:h-alpha-fi"
  },
  {
   "from": "P:aff-saff",
   "to": "C:bounded-geometry"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "T:parabolic-trace-field"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "T:pa-trace-field"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "T:teich-poly"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "C:asymptotics"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "D:mahler"
  },
  {
   "from": "T:locally-finite-parabolics",
   "to": "C:lehmer"
  },
  {
   "from": "T:lonely-leaves",
   "to": "L:compact-flow"
  },
  {
   "from": "T:lonely-leaves",
   "to": "C:compact-translates"
  },
  {
   "from": "T:lonely-leaves",
   "to": "C:bounded-geometry"
  },
  {
   "from": "T:lonely-leaves",
   "to": "P:constant-subsequences"
  },
  {
   "from": "T:lonely-leaves",
   "to": "P:h-alpha-fi"
  },
  {
   "from": "T:lonely-leaves",
   "to": "P:aff-saff"
  }
 ]
}
```
