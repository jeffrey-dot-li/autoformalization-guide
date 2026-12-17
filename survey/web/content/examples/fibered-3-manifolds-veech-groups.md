title: Fibered 3-manifolds and Veech groups (arXiv:2212.13320)
summary: Leininger, Rafi, Rouse, Shinkle, Verberne. Almost none of the geometry is in Lean; a conditional arithmetic core (the Mahler-measure argument under Lehmer's conjecture) is within reach, while the headline theorems need theories that do not exist yet.
note: This report was produced by the survey agent on 10 December 2026 as a light investigation, for $0.03, searching Mathlib, Tau Ceti, Lean Pool, Formal Papers, Palomar and Formal Conjectures. It is shown as the agent wrote it and has not been checked by hand.
order: 1
---
# Formalization survey: Fibered 3-manifolds and Veech groups

Source: arXiv:2212.13320, Christopher J. Leininger, Kasra Rafi, Nicholas Rouse, Emily Shinkle, Yvon Verberne. Text used: TeX source (`main.tex`, unpacked from `https://arxiv.org/e-print/2212.13320`). Date of survey: 2026-12-10. Checkouts: Mathlib `31ce06eaa`, Tau Ceti `9226c72a60`, Lean Pool `e1cc9f2f6`, Formal Papers `7308d778f`, Formal Conjectures `e45e048`.

## 1. What the paper proves

- **Thm 1.3** (`T:locally finite parabolics`, `main.tex:160`): assuming Lehmer's conjecture, the set of rational points $\bar\alpha\in F_{\mathbb{Q}}$ for which $\mathrm{Aff}_+(X_\alpha,q_\alpha)$ contains a parabolic element is discrete in the fibered face $F$.
- **Thm 1.4** (`T:lonely leaves`, `main.tex:174`): for every $\alpha\in F-F_{\mathbb{Q}}$ and every leaf $S_\alpha$, the abelian group $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Aff}_+(X_\alpha,q_\alpha)$.
- **Thm 5.1** (`T:finite parabolics`, `main.tex:454`): if $1$ is the only accumulation point of $\{\lambda(f_\alpha)\}$, then, assuming Lehmer, only finitely many $\bar\alpha\in F_{\mathbb{Q}}$ have a parabolic in $\mathrm{Aff}_+$.
- **Thm 5.2** (`T:non-orientable`, `main.tex:469`): for the orientation double cover of a non-orientable fibered 3-manifold, the same parabolic set is discrete in $F^\tau$, without assuming Lehmer.
- **Lemma 4.1** (`L:Hironaka finite`, `main.tex:345`): in the explicit Hironaka cone, every sequence of distinct integral classes has $\lambda(f_\alpha)\to1$.
- **Section 6** (`main.tex:493`–`main.tex:628`): six results constructing a compact flow-complete subsurface $Z$, proving bounded geometry of the leaf-wise quadratic differentials, and deducing that uniformly quasi-conformal affine maps have eventually constant subsequences, that $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Saff}$, and that $\mathrm{Aff}_+=\mathrm{Saff}$.

## 2. Verdict

The number-theoretic skeleton of Theorem 1.3 is close to Mathlib: Mahler measure, Descartes' rule of signs, and totally real number fields all exist ([`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:81`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81), [`Mathlib/Algebra/Polynomial/RuleOfSigns.lean:345`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L345), [`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:47`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L47)), while Schinzel's theorem is missing. Everything geometric is missing: Veech groups, quadratic differentials, pseudo-Anosov maps, the Thurston norm and fibered cones, the Teichmüller polynomial, and Teichmüller theory of infinite-type surfaces; Tau Ceti supplies only the ambient fibered/hyperbolic 3-manifold and mapping-class-group language. A conditional algebraic core is a few weeks of work, Theorem 1.3 with the geometric interface is months, and the full paper is a multi-year research program.

## 3. Prior-art table

| Label (source:line) | Statement | Depends on | Proved or cited | Class | Statable in Lean? | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| Def 3.3 Mahler measure (`main.tex:299`) | $\mathcal{M}(p)=\lvert a_0\rvert\prod_i\max(1,\lvert\gamma_i\rvert)$ | — | defined | **A** | now | [`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:81`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81), `:226`; [`Mathlib/NumberTheory/MahlerMeasure.lean:42`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/MahlerMeasure.lean#L42) |
| Conj 3.4 Lehmer (`main.tex:309`) | There is $\mu>1$ with $\mathcal{M}(p)\ge\mu$ for every integer $p$ having a non-root-of-unity root | Mahler | assumed | **E** | now | statement only: [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:58`](https://github.com/google-deepmind/formal-conjectures/blob/e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L58); [`LeanPool/projects/lehmer-e10.yaml:2`](https://github.com/LeanPool/lean-pool/blob/e1cc9f2f6ed63d47282e428d04ea84c9bd4b74e8/LeanPool/projects/lehmer-e10.yaml#L2) |
| Thm 3.5 Schinzel (`main.tex:315`) | Totally real minimal polynomial not $0,\pm1$ has $\mathcal{M}(p)\ge((1+\sqrt5)/2)^{\deg p/2}$ | Mahler | cited | **E** | now | not in Mathlib; Palomar has only Hypothesis H (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000092&version=1`); [`FormalConjectures/Wikipedia/Schinzel.lean:17`](https://github.com/google-deepmind/formal-conjectures/blob/e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/FormalConjectures/Wikipedia/Schinzel.lean#L17) is a false friend |
| Descartes bound (`main.tex:439`) | An $N$-term polynomial has at most $2N-2$ real roots | — | cited | **A** | now | [`Mathlib/Algebra/Polynomial/RuleOfSigns.lean:49`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L49), `:345` |
| Trace field (`main.tex:275`) | Subfield of $\mathbb{C}$ generated by the traces of the Veech group | Veech group | defined | **E** | after definitions | [`Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean:36`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean#L36); no trace-field declaration in Mathlib |
| Thm 3.1 Hubert–Lanneau (`main.tex:275`) | A nonelementary Veech group with a parabolic has totally real trace field | trace field, Veech | cited | **E** | needs a theory | [`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:47`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L47); no formalization found |
| Thm 3.2 McMullen (`main.tex:282`) | Trace field of a Veech group containing a pseudo-Anosov $f$ is $\mathbb{Q}(\lambda(f)+\lambda(f)^{-1})$ | trace field, pseudo-Anosov | cited | **E** | needs a theory | no pseudo-Anosov/stretch-factor declaration in Mathlib or Tau Ceti |
| Thm 2.1 Thurston (`main.tex:197`) | Fibered classes are integral points of finitely many polyhedral cones; Thurston norm is linear on each and equals $-\chi$ of the fiber | fibered 3-manifold | cited | **E** | needs a theory | [`TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean:45`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L45) (minimal genus only); [`TauCeti/Geometry/Manifold/Foliation/EulerClass.lean:330`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Foliation/EulerClass.lean#L330) |
| Thm 2.2 Fried (`main.tex:203`) | Fibered cone with continuous convex homogeneous entropy $\mathfrak h$, $\mathfrak h(\alpha)=\log\lambda(f_\alpha)$ | Thurston cone | cited | **E** | needs a theory | no formalization found |
| Thm 2.3 McMullen (`main.tex:220`) | $\lambda(f_\alpha)$ is the largest-modulus root of $\Theta_{\mathcal{C}}^\alpha$ | Fried | cited | **E** | needs a theory | `https://github.com/FawadHa1der/theorem-atlas/blob/main/CommonGround/Verification/McMullenTeichmullerPolynomialDilatationBridge.lean` is vacuous Nat arithmetic, a false friend |
| Cor 2.5 asymptotics (`main.tex:229`) | $\lvert\chi(S_{\alpha_n})\rvert\to\infty$ and $\log\lambda(f_{\alpha_n})\asymp1/\lvert\chi(S_{\alpha_n})\rvert$ off $\partial\mathcal C$ | Teichmüller polynomial | cited | **E** | needs a theory | no formalization found |
| Veech group (`main.tex:261`) | $D_\alpha(\mathrm{Aff}_+(X_\alpha,q_\alpha))\subset\mathrm{GL}_2^+(\mathbb R)/\pm I$ | quadratic differential | defined | **E** | needs a theory | `https://github.com/AxiomMath/paucity/blob/main/Paucity/Defs/Lat.lean` treats the property as an opaque predicate; IETFree `https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000010&version=1` is Rauzy–Veech theory, a different subject |
| Pseudo-Anosov (`main.tex:136`) | Homeomorphism with transverse measured foliations stretched by $\lambda,\lambda^{-1}$ | measured foliations | defined | **E** | needs a theory | [`PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean:10`](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean#L10), [`PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean:1263`](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean#L1263); no pseudo-Anosov definition |
| Fibered hyperbolic 3-manifold (`main.tex:148`) | Closed orientable 3-manifold fibering over $S^1$ with a hyperbolic metric | mapping torus, hyperbolic metric | defined | **B** | now | [`TauCeti/Topology/MappingTorus/Basic.lean:340`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/MappingTorus/Basic.lean#L340), `:354`; [`TauCeti/Geometry/Manifold/Riemannian/Hyperbolic.lean:70`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Riemannian/Hyperbolic.lean#L70) |
| Lemma 6.1 (`main.tex:493`) | Compact $Z\subset S_\alpha$ with $M=\bigcup_{s\in[0,1]}\psi_s^\alpha(Z)$ | leaf foliation | proved | **E** | needs a theory | [`TauCeti/Geometry/Manifold/Foliation/EulerClass.lean:330`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Foliation/EulerClass.lean#L330) (foliations only, no leafwise $q$) |
| Cor 6.2 (`main.tex:513`) | $S_\alpha=\bigcup_{h\in H_\alpha^{\mathrm{Aff}}[0,1]}h(Z)$ | Lemma 6.1 | proved | **E** | needs a theory | no formalization found |
| Cor 6.3 (`main.tex:524`) | Uniform saddle-connection bound, bounded cone angles, completeness | Cor 6.2 | proved | **E** | needs a theory | no quadratic-differential formalization in Mathlib |
| Prop 6.4 (`main.tex:553`) | Uniformly quasi-conformal affine sequence has eventually constant subsequence after $H_\alpha^{\mathrm{Aff}}[0,1]$ | Cor 6.3 | proved | **E** | needs a theory | no quasi-conformal compactness theorem found |
| Prop 6.5 (`main.tex:561`) | $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Saff}$ | Prop 6.4 | proved | **E** | needs a theory | no formalization found |
| Prop 6.6 (`main.tex:628`) | $\mathrm{Aff}_+=\mathrm{Saff}$ | Prop 6.5 | proved | **E** | needs a theory | no formalization found |
| Thm 1.3 (`main.tex:160`) | Parabolic locus is discrete in $F$ under Lehmer | Lehmer, 3.1, 3.2, 2.5, Descartes, Mahler | proved | **E** | needs a theory | Mahler/RuleOfSigns/IsTotallyReal exist; geometry does not |
| Thm 5.1 (`main.tex:454`) | Finitely many parabolic points under the accumulation hypothesis | Thm 1.3 | proved | **E** | needs a theory | no formalization found |
| Lemma 4.1 (`main.tex:345`) | $\lambda(f_\alpha)\to1$ in the Hironaka cone | Thm 2.3 | proved | **E** | after definitions | polynomial core is elementary ([`Mathlib/Algebra/Polynomial/RuleOfSigns.lean:345`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L345)) |
| Thm 5.2 (`main.tex:469`) | Parabolic locus discrete on $F^\tau$ without Lehmer | Schinzel, Liecht–Strenner, Thm 1.3 method | proved | **E** | needs a theory | no formalization found |
| Liecht–Strenner Thm 1.10 (`main.tex:475`) | Stretch-factor minimal polynomial of a non-orientable fibration has no unit-circle roots | pseudo-Anosov | cited | **E** | needs a theory | no formalization found |
| Thm 1.4 (`main.tex:174`) | $H_\alpha^{\mathrm{Aff}}$ has finite index in $\mathrm{Aff}_+$ for all non-rational $\alpha$ | Prop 6.5, Prop 6.6 | proved | **E** | needs a theory | no infinite-type Teichmüller theory in Mathlib |

## 4. Estimate

| Scope | Lean lines | Files | Days | Agent cost | Confidence |
| --- | --- | --- | --- | --- | --- |
| A: number-theoretic core of Thm 1.3 (Schinzel + Descartes + Mahler + trace-field identity assumed as hypotheses) | 700–1,500 | 3–5 | 4–8 | $20–60 | Medium |
| B: conditional Thm 1.3 with an interface for fibered cone, Teichmüller polynomial and asymptotics | 3,000–6,000 | 10–20 | 25–50 | $150–350 | Low–medium |
| C: Theorems 1.3, 5.1, 5.2 with the Hironaka example, still assuming Thurston/Fried/McMullen | 10,000–25,000 | 40–80 | 120–240 | $2,000–5,000 | Low |
| D: full paper, including Theorem 1.4 and Section 6 | 40,000–100,000 | 150–400 | 500–1,200 | $10,000–30,000 | Low |

Rows driving the estimate: A is driven by Mahler measure, Descartes and Schinzel, plus the manipulation of `minpoly` and `IsTotallyReal`; B by the Teichmüller polynomial and the asymptotics corollary; C by Theorems 2.1–2.3 and Lemma 4.1; D by Props 6.4–6.6, which require quasi-conformal compactness, bounded geometry and infinite-type surface theory. Risky rows are Schinzel (class E), the Teichmüller polynomial theorem, Lemma 6.1, and all of Section 6. The main proof is not combinatorial: apart from the polynomial argument, it is Teichmüller geometry and 3-manifold topology, exactly what Mathlib and Tau Ceti lack. Reference point: Grandis–Mauri produced about 7,300 lines in 13 files over 12 days for about $40, with 5,100 lines inherited; this paper is far from that regime because almost every definition must be built, so do not scale linearly from it.

## 5. Decisions for the researcher

- **Scope A, B, C or D.** A changes the project into a number-theory formalization and avoids all geometry; B adds a large interface but still proves only a conditional statement; C and D are research programs.
- **Assume Lehmer or formalize the conditional.** The paper already assumes Lehmer; keeping it as an explicit hypothesis costs almost nothing and makes the dependence visible. Formalizing Lehmer is impossible (open).
- **Assume Schinzel or formalize it.** Schinzel's theorem is only class E. Formalizing it adds perhaps 400–900 lines and 4–8 days; assuming it is the cheaper and more honest option for scope A/B.
- **Assume Thurston, Fried and McMullen, or formalize them.** Assuming them is what makes B possible. Formalizing Theorem 2.1 alone is a multi-year project and would change C/D by an order of magnitude.
- **Define Veech groups or use an abstract predicate.** An abstract predicate (as in `AxiomMath/paucity`) makes the statements writable in days but proves only lemmas about the interface, not about quadratic differentials. This decision changes D from years to weeks and changes what is actually proved.
- **Conventions.** The paper defines Mahler measure over $\mathbb{C}[x]$; Mathlib's analytic definition is equivalent by `mahlerMeasure_eq_leadingCoeff_mul_prod_roots`. The paper never defines "trace field" explicitly, and "generic" in Conjecture 1.1 is left informal and is not used by the theorems.

## 6. Search log

| Place | Query | Result | Finished? |
| --- | --- | --- | --- |
| arXiv API | `id_list=2212.13320` | title, authors, journal reference | yes |
| arXiv e-print | `2212.13320` | tar archive with `main.tex` and three PDFs | yes |
| Mathlib | `mahlerMeasure`, `Mahler` | [`Mathlib/Analysis/Polynomial/MahlerMeasure.lean`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean), [`Mathlib/NumberTheory/MahlerMeasure.lean`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/MahlerMeasure.lean) | yes |
| Mathlib | `veech`, `teichm`, `thurston`, `pseudo-anosov`, `mapping torus`, `fibered` | only Teichmüller lifts and fibered categories; no match | yes |
| Mathlib | `Descartes`, `sign variation` | [`Mathlib/Data/List/SignVariations.lean`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/List/SignVariations.lean), [`Mathlib/Algebra/Polynomial/RuleOfSigns.lean`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean) | yes |
| Mathlib | `IsTotallyReal`, `traceField`, `PSL2R` | `IsTotallyReal` and `ProjectiveSpecialLinearGroup`; no trace field | yes |
| Tau Ceti | `veech`, `teichm`, `thurston`, `pseudo-anosov`, `fibered`, `quadratic differential` | mapping torus, fibering, hyperbolic, minimal genus, foliations; no Veech/pseudo-Anosov/quadratic differential | yes |
| Lean Pool | `projects/*.yaml`, [`candidates/decisions.jsonl`](https://github.com/LeanPool/lean-pool/blob/e1cc9f2f6ed63d47282e428d04ea84c9bd4b74e8/candidates/decisions.jsonl) for `veech`, `teichm`, `thurston`, `mahler`, `3-manifold` | `lehmer-e10`; no Veech match | yes |
| Formal Papers (PaperLib) | `veech`, `teichm`, `thurston`, `pseudo-anosov`, `fibered`, `mahler` | `SurfaceMappingClass/TeichmullerSpace.lean`, `DehnTwist.lean`; no Veech group | yes |
| Formal Papers (papers) | `google-deepmind/formal-papers@7308d778f-*/arxiv/2212.13320` ([`google-deepmind/formal-papers@7308d778f`](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181)), `rg` over `formalization.yaml` for `2212.13320`, `veech`, `leininger`, `fibered 3-manifolds` | absent; 2022 has only 2212.13300, 2212.13305, 2212.13358 | yes |
| Formal Conjectures | `Mahler`, `Lehmer`, `Schinzel` | Lehmer statement (no proof); Schinzel is Hypothesis H, unrelated | yes |
| Palomar API | `veech` | one entry, IETFree, `PALOMAR-2026-11-09-000010`, version 1, commit `94c4455c3243ff4229cd5e0c58af6f97879777b7` | yes |
| Palomar API | `thurston` | binary-tree rotation (Sleator–Tarjan–Thurston), false friend | yes |
| Palomar API | `mahler`, `schinzel`, `Lehmer`, `Mahler measure`, `totally real` | Mahler-constant and Smyth-type entries; no Schinzel totally-real theorem | yes |
| Palomar API | `teichmuller`, `pseudo-anosov`, `fibered`, `Leininger`, `Rafi`, `Veech groups`, `fibered 3-manifolds` | no entries | yes |
| Mathlib PRs | `gh search prs ... "Mahler measure"` | merged Mahler-measure work (#33336, #31732, etc.) | yes |
| Mathlib PRs | `"Veech"`, `"Thurston norm"` | no relevant PRs | yes |
| Mathlib PRs | `"Teichmuller"` | only the Teichmüller character, false friend | yes |
| GitHub code | `"Veech group"` | `AxiomMath/paucity` (opaque predicate) | yes |
| GitHub code | `"Thurston norm"`, `"pseudo-Anosov"` | Tau Ceti `EulerClass`/`MinimalGenus`; vacuous theorem-atlas file | yes |
| GitHub code | `"Teichmuller polynomial"` | only Teichmüller-lift false positives | yes |
| GitHub code | `"fibered cone"`, `"fibered face"` | HTTP 403 rate limit | **no** |

## 7. Verification

Re-opened every cited checkout path and line with `sed -n`: [`Mathlib/Analysis/Polynomial/MahlerMeasure.lean:81`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81), `:226`; [`Mathlib/Algebra/Polynomial/RuleOfSigns.lean:49`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L49), `:345`; [`Mathlib/NumberTheory/MahlerMeasure.lean:42`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/MahlerMeasure.lean#L42), `:122`; [`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:47`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L47); [`Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean:36`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean#L36); [`FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean:58`](https://github.com/google-deepmind/formal-conjectures/blob/e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L58); [`TauCeti/Topology/MappingTorus/Basic.lean:340`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/MappingTorus/Basic.lean#L340), `:354`; [`TauCeti/Geometry/Manifold/Riemannian/Hyperbolic.lean:70`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Riemannian/Hyperbolic.lean#L70); [`TauCeti/Topology/VirtuallyFibered.lean:56`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/VirtuallyFibered.lean#L56); [`TauCeti/Topology/Homotopy/Isotopy/MappingClassGroup.lean:130`](https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/Homotopy/Isotopy/MappingClassGroup.lean#L130); [`PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean:1263`](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean#L1263); [`PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean:10`](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean#L10); and the paper labels at `main.tex:143`, `160`, `174`, `197`, `203`, `220`, `229`, `275`, `282`, `299`, `309`, `315`, `345`, `454`, `469`, `493`, `513`, `524`, `553`, `561`, `628`. The Palomar entry URL returns HTTP 200. Claims removed: none. Marked unverified: the assertion that no GitHub repository formalizes a fibered cone or breaded face, because the GitHub code search for those terms was rate-limited and did not finish.

```survey-graph
{
 "nodes": [
  {
   "id": "mahler",
   "label": "Def 3.3 (Mahler measure)",
   "kind": "definition",
   "statement": "For $p(x)=a_0\\prod_i(x-\\gamma_i)\\in\\mathbb{C}[x]$, $\\mathcal{M}(p)=|a_0|\\prod_i\\max(1,|\\gamma_i|)$.",
   "status": "A",
   "provedInPaper": true,
   "statable": "now",
   "source": "main.tex:299",
   "evidence": [
    {
     "text": "Polynomial.mahlerMeasure",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81"
    },
    {
     "text": "mahlerMeasure_eq_leadingCoeff_mul_prod_roots",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L226"
    },
    {
     "text": "one_le_mahlerMeasure_of_ne_zero for integer polynomials",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/MahlerMeasure.lean#L42"
    }
   ]
  },
  {
   "id": "lehmer",
   "label": "Conj 3.4 (Lehmer)",
   "kind": "conjecture",
   "statement": "There is $\\mu>1$ such that every $p\\in\\mathbb{Z}[x]$ with a root not a root of unity has $\\mathcal{M}(p)\\ge\\mu$.",
   "status": "E",
   "provedInPaper": false,
   "statable": "now",
   "source": "main.tex:309",
   "note": "The paper assumes Lehmer; Formal Conjectures only states it, so this is E despite the statement being available.",
   "evidence": [
    {
     "text": "LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem (statement only, sorry)",
     "ref": "https://github.com/google-deepmind/formal-conjectures/blob/e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean#L58"
    },
    {
     "text": "Lean Pool project lehmer-e10 computes M(L) but does not prove Lehmer",
     "ref": "https://github.com/LeanPool/lean-pool/blob/e1cc9f2f6ed63d47282e428d04ea84c9bd4b74e8/LeanPool/projects/lehmer-e10.yaml#L2"
    }
   ]
  },
  {
   "id": "schinzel",
   "label": "Thm 3.5 (Schinzel)",
   "kind": "cited",
   "statement": "If $p$ is the minimal polynomial of a totally real algebraic integer not $0,\\pm1$, then $\\mathcal{M}(p)\\ge((1+\\sqrt5)/2)^{\\deg p/2}$.",
   "status": "E",
   "provedInPaper": false,
   "statable": "now",
   "source": "main.tex:315",
   "evidence": [
    {
     "text": "not found in Mathlib",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    },
    {
     "text": "not found in Palomar; the only Schinzel entry is Hypothesis H",
     "ref": "https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000092&version=1"
    },
    {
     "text": "FormalConjectures/Wikipedia/Schinzel.lean is Hypothesis H, a false friend",
     "ref": "https://github.com/google-deepmind/formal-conjectures/blob/e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/FormalConjectures/Wikipedia/Schinzel.lean#L17"
    }
   ]
  },
  {
   "id": "descartes",
   "label": "Descartes bound (proof of Thm 1.3)",
   "kind": "lemma",
   "statement": "A polynomial with at most $N$ nonzero terms has at most $2N-2$ real roots, counted with multiplicity.",
   "status": "A",
   "provedInPaper": false,
   "statable": "now",
   "source": "main.tex:439",
   "note": "Mathlib proves the positive-root form; the negative roots follow by applying it to P(-X). The paper cites Descartes.",
   "evidence": [
    {
     "text": "Polynomial.signVariations",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L49"
    },
    {
     "text": "Polynomial.roots_countP_pos_le_signVariations",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L345"
    }
   ]
  },
  {
   "id": "tracefield",
   "label": "Trace field (Sec. 3)",
   "kind": "definition",
   "statement": "The trace field of a Veech group is the subfield of $\\mathbb{C}$ generated by the traces of its elements.",
   "status": "E",
   "provedInPaper": true,
   "statable": "after definitions",
   "source": "main.tex:275",
   "note": "The paper defines it only implicitly. A definition via Subfield.closure of traces is moderate work, but all theorems about it need Veech groups.",
   "evidence": [
    {
     "text": "PSL(2,R) exists",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean#L36"
    },
    {
     "text": "no trace-field declaration in Mathlib",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    }
   ]
  },
  {
   "id": "totallyreal",
   "label": "Thm 3.1 (Hubert-Lanneau)",
   "kind": "cited",
   "statement": "If a nonelementary Veech group contains a parabolic element, then its trace field is totally real.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:275",
   "evidence": [
    {
     "text": "NumberField.IsTotallyReal exists",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L47"
    },
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "tracegen",
   "label": "Thm 3.2 (McMullen)",
   "kind": "cited",
   "statement": "The trace field of a Veech group containing a pseudo-Anosov $f$ is $\\mathbb{Q}(\\lambda(f)+\\lambda(f)^{-1})$.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:282",
   "evidence": [
    {
     "text": "no pseudo-Anosov or stretch-factor declaration in Mathlib or Tau Ceti",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    }
   ]
  },
  {
   "id": "thurstoncone",
   "label": "Thm 2.1 (Thurston)",
   "kind": "cited",
   "statement": "Fibered classes are the integral points of finitely many open convex polyhedral cones, and the Thurston norm is linear on each cone and equals $-\\chi$ of the dual fiber.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:197",
   "note": "Tau Ceti has minimal genus and foliations but no Thurston norm function and no fibered cone.",
   "evidence": [
    {
     "text": "TauCeti.minimalGenus, a partial 3-manifold invariant",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/AlgebraicTopology/Singular/MinimalGenus.lean#L45"
    },
    {
     "text": "Thurston's Euler class conjecture, stated not proved",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Foliation/EulerClass.lean#L330"
    }
   ]
  },
  {
   "id": "fried",
   "label": "Thm 2.2 (Fried)",
   "kind": "cited",
   "statement": "There is a fibered cone $\\mathcal{C}$ whose integral classes are exactly the sections, with a continuous convex homogeneous degree $-1$ entropy function $\\mathfrak{h}$ satisfying $\\mathfrak{h}(\\alpha)=\\log\\lambda(f_\\alpha)$.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:203",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "teichpoly",
   "label": "Thm 2.3 (McMullen)",
   "kind": "cited",
   "statement": "For integral $\\alpha$ in the fibered cone, the stretch factor $\\lambda(f_\\alpha)$ is the largest-modulus root of the specialization $\\Theta_{\\mathcal{C}}^\\alpha(t)$ of the Teichmuller polynomial.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:220",
   "note": "The theorem-atlas file has a MechanismCarrier of Nat counters and no Teichmuller polynomial; a false friend.",
   "evidence": [
    {
     "text": "no formalization found; this theorem-atlas file is vacuous arithmetic",
     "ref": "https://github.com/FawadHa1der/theorem-atlas/blob/main/CommonGround/Verification/McMullenTeichmullerPolynomialDilatationBridge.lean"
    }
   ]
  },
  {
   "id": "asymptotics",
   "label": "Cor 2.5 (McMullen asymptotics)",
   "kind": "cited",
   "statement": "For distinct $\\alpha_n$ in the cone, $|\\chi(S_{\\alpha_n})|\\to\\infty$; if the rays do not accumulate on $\\partial\\mathcal{C}$, then $\\log\\lambda(f_{\\alpha_n})\\asymp 1/|\\chi(S_{\\alpha_n})|$, hence $\\lambda\\to1$.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:229",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "veech",
   "label": "Veech group (Sec. 2.3)",
   "kind": "definition",
   "statement": "The Veech group of $(X_\\alpha,q_\\alpha)$ is the derivative image $D_\\alpha(\\mathrm{Aff}_+(X_\\alpha,q_\\alpha))\\subset\\mathrm{GL}_2^+(\\mathbb{R})/\\pm I$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:261",
   "note": "Both hits are false friends for this paper's Veech group: one is an opaque predicate, the other is the Rauzy-Veech theory of interval exchanges.",
   "evidence": [
    {
     "text": "Paucity.LatPred treats 'Veech group is a lattice' as an opaque predicate, never defines the group",
     "ref": "https://github.com/AxiomMath/paucity/blob/main/Paucity/Defs/Lat.lean"
    },
    {
     "text": "IETFree formalizes interval exchanges, Rauzy-Veech induction and Veech rigidity, not Veech groups of quadratic differentials",
     "ref": "https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000010&version=1"
    }
   ]
  },
  {
   "id": "pa",
   "label": "Pseudo-Anosov (Sec. 1)",
   "kind": "definition",
   "statement": "A pseudo-Anosov homeomorphism is one with a pair of transverse measured foliations stretched by $\\lambda>1$ and $\\lambda^{-1}$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:136",
   "evidence": [
    {
     "text": "PaperLib has mapping class groups and Dehn twists",
     "ref": "https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean#L10"
    },
    {
     "text": "PaperLib has Teichmuller space of closed hyperbolic surfaces",
     "ref": "https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/SurfaceMappingClass/TeichmullerSpace.lean#L1263"
    },
    {
     "text": "no pseudo-Anosov or measured-foliation declaration found",
     "ref": "https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib"
    }
   ]
  },
  {
   "id": "manifold",
   "label": "Fibered hyperbolic 3-manifold",
   "kind": "definition",
   "statement": "A closed orientable 3-manifold that fibers over $S^1$ and carries a hyperbolic metric.",
   "status": "B",
   "provedInPaper": true,
   "statable": "now",
   "source": "main.tex:148",
   "note": "The ambient object can be stated, but nothing about its fibered face or Teichmuller polynomial can.",
   "evidence": [
    {
     "text": "MappingTorusPresentation",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/MappingTorus/Basic.lean#L340"
    },
    {
     "text": "FibersOverCircle",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Topology/MappingTorus/Basic.lean#L354"
    },
    {
     "text": "IsHyperbolic",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Riemannian/Hyperbolic.lean#L70"
    }
   ]
  },
  {
   "id": "compactflow",
   "label": "Lemma 6.1 (compact flow)",
   "kind": "lemma",
   "statement": "For $\\alpha\\in F-F_{\\mathbb{Q}}$ there is a compact subsurface $Z\\subset S_\\alpha$ with $M=\\bigcup_{s\\in[0,1]}\\psi_s^\\alpha(Z)$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:493",
   "evidence": [
    {
     "text": "TauCeti has foliations and flows, but no leafwise quadratic differential",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/9226c72a60ba8620de520d1c88df8581ec8e8077/TauCeti/Geometry/Manifold/Foliation/EulerClass.lean#L330"
    }
   ]
  },
  {
   "id": "compacttrans",
   "label": "Cor 6.2 (compact translates)",
   "kind": "corollary",
   "statement": "$S_\\alpha=\\bigcup_{h\\in H_\\alpha^{\\mathrm{Aff}}[0,1]}h(Z)$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:513",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "boundedgeom",
   "label": "Cor 6.3 (bounded geometry)",
   "kind": "corollary",
   "statement": "Every leaf $(X_\\alpha,q_\\alpha)$ has a uniform lower bound on saddle connections, uniformly bounded cone angles and is complete.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:524",
   "evidence": [
    {
     "text": "no formalization of quadratic differentials found",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    }
   ]
  },
  {
   "id": "constsubseq",
   "label": "Prop 6.4 (constant subsequences)",
   "kind": "proposition",
   "statement": "A uniformly quasi-conformal sequence in $\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)$ has a subsequence made eventually constant by multiplying by elements of $H_\\alpha^{\\mathrm{Aff}}[0,1]$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:553",
   "evidence": [
    {
     "text": "no quasi-conformal compactness theorem found",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    }
   ]
  },
  {
   "id": "halphafi",
   "label": "Prop 6.5 (finite index)",
   "kind": "proposition",
   "statement": "For $\\alpha\\in F-F_{\\mathbb{Q}}$, $H_\\alpha^{\\mathrm{Aff}}$ has finite index in $\\mathrm{SAff}(X_\\alpha,q_\\alpha)$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:561",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "affsaff",
   "label": "Prop 6.6 (Aff = SAff)",
   "kind": "proposition",
   "statement": "$\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)=\\mathrm{SAff}(X_\\alpha,q_\\alpha)$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:628",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "localfin",
   "label": "Thm 1.3 (locally finite parabolics)",
   "kind": "theorem",
   "statement": "Assuming Lehmer's conjecture, the set of $\\bar\\alpha\\in F_{\\mathbb{Q}}$ for which $\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)$ contains a parabolic element is discrete in $F$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:160",
   "evidence": [
    {
     "text": "Mahler measure, Rule of Signs and IsTotallyReal exist; the geometric objects do not",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L81"
    }
   ]
  },
  {
   "id": "finiteparab",
   "label": "Thm 5.1 (finite parabolics)",
   "kind": "theorem",
   "statement": "If $1$ is the only accumulation point of $\\{\\lambda(f_\\alpha)\\}$, then, assuming Lehmer, only finitely many $\\bar\\alpha\\in F_{\\mathbb{Q}}$ have a parabolic in $\\mathrm{Aff}_+$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:454",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "hironaka",
   "label": "Lemma 4.1 (Hironaka family)",
   "kind": "lemma",
   "statement": "For the cone $b>0$, $-b<a<b$ and $\\Theta=t^{2b}-t^{b+a}-t^b-t^{b-a}+1$, every sequence of distinct integral classes has $\\lambda(f_\\alpha)\\to1$.",
   "status": "E",
   "provedInPaper": true,
   "statable": "after definitions",
   "source": "main.tex:345",
   "evidence": [
    {
     "text": "the polynomial inequality is elementary once the specialization is given; Mathlib has the algebra",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L345"
    }
   ]
  },
  {
   "id": "nonorient",
   "label": "Thm 5.2 (non-orientable)",
   "kind": "theorem",
   "statement": "For the orientation double cover $M\\to N$ of a non-orientable fibered 3-manifold, the set of $\\bar\\alpha\\in F^\\tau_{\\mathbb{Q}}$ with a parabolic in $\\mathrm{Aff}_+$ is discrete in $F^\\tau$, without assuming Lehmer.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:469",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "liestrenner",
   "label": "Liecht-Strenner Thm 1.10 (cited)",
   "kind": "cited",
   "statement": "For a pseudo-Anosov arising from a non-orientable fibration, the minimal polynomial of its stretch factor has no roots on the unit circle.",
   "status": "E",
   "provedInPaper": false,
   "statable": "needs a theory",
   "source": "main.tex:475",
   "evidence": [
    {
     "text": "no formalization found",
     "ref": "https://palomar-registry.org"
    }
   ]
  },
  {
   "id": "lonelyleaves",
   "label": "Thm 1.4 (lonely leaves)",
   "kind": "theorem",
   "statement": "For every $\\alpha\\in F-F_{\\mathbb{Q}}$ and every leaf $S_\\alpha$, $H_\\alpha^{\\mathrm{Aff}}<\\mathrm{Aff}_+(X_\\alpha,q_\\alpha)$ has finite index.",
   "status": "E",
   "provedInPaper": true,
   "statable": "needs a theory",
   "source": "main.tex:174",
   "evidence": [
    {
     "text": "needs Teichmuller theory of infinite-type surfaces and affine groups, none of which exists",
     "ref": "https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib"
    }
   ]
  }
 ],
 "edges": [
  {
   "from": "lehmer",
   "to": "mahler"
  },
  {
   "from": "schinzel",
   "to": "mahler"
  },
  {
   "from": "totallyreal",
   "to": "tracefield"
  },
  {
   "from": "totallyreal",
   "to": "veech"
  },
  {
   "from": "tracegen",
   "to": "tracefield"
  },
  {
   "from": "tracegen",
   "to": "pa"
  },
  {
   "from": "thurstoncone",
   "to": "manifold"
  },
  {
   "from": "fried",
   "to": "thurstoncone"
  },
  {
   "from": "fried",
   "to": "manifold"
  },
  {
   "from": "teichpoly",
   "to": "fried"
  },
  {
   "from": "asymptotics",
   "to": "teichpoly"
  },
  {
   "from": "veech",
   "to": "pa"
  },
  {
   "from": "compactflow",
   "to": "veech"
  },
  {
   "from": "compacttrans",
   "to": "compactflow"
  },
  {
   "from": "boundedgeom",
   "to": "compacttrans"
  },
  {
   "from": "constsubseq",
   "to": "boundedgeom"
  },
  {
   "from": "halphafi",
   "to": "constsubseq"
  },
  {
   "from": "affsaff",
   "to": "halphafi"
  },
  {
   "from": "localfin",
   "to": "lehmer"
  },
  {
   "from": "localfin",
   "to": "totallyreal"
  },
  {
   "from": "localfin",
   "to": "tracegen"
  },
  {
   "from": "localfin",
   "to": "asymptotics"
  },
  {
   "from": "localfin",
   "to": "descartes"
  },
  {
   "from": "localfin",
   "to": "mahler"
  },
  {
   "from": "finiteparab",
   "to": "localfin"
  },
  {
   "from": "hironaka",
   "to": "teichpoly"
  },
  {
   "from": "nonorient",
   "to": "schinzel"
  },
  {
   "from": "nonorient",
   "to": "liestrenner"
  },
  {
   "from": "nonorient",
   "to": "localfin"
  },
  {
   "from": "liestrenner",
   "to": "pa"
  },
  {
   "from": "lonelyleaves",
   "to": "affsaff"
  },
  {
   "from": "lonelyleaves",
   "to": "halphafi"
  }
 ]
}
```
