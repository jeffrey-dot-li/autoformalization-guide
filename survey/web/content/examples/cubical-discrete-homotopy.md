title: Cubical setting for discrete homotopy theory, revisited (arXiv:2202.03516)
summary: Carranza and Kapulkin. Nothing from the paper was found in Lean: Mathlib has simplicial Kan complexes and graphs, Tau Ceti has topological homotopy groups and Hurewicz, but cubical sets with connections, graph nerves and A-homotopy groups would all have to be built.
note: This report was produced by the survey agent as a light investigation, for $0.07. It is shown as the agent wrote it; we checked that the theorem numbers match the paper and that its GitHub links open, and nothing else by hand.
date: 2026-12-17
level: Light
query: https://arxiv.org/abs/2202.03516
sources: [{"name":"Mathlib","repo":"leanprover-community/mathlib4","sha":"a9579791846fd8b9cadd516216c2092eeda99397","date":"2026-12-17T21:09:10.000Z"},{"name":"Tau Ceti","repo":"TauCetiProject/TauCeti","sha":"3777c6a468d492b6097421881649945511866ae7","date":"2026-12-17T21:48:42.000Z"},{"name":"Lean Pool","repo":"LeanPool/lean-pool","sha":"62166401702a90f12b421650580426be6f393f8f","date":"2026-12-17T23:05:43.000Z"},{"name":"Formal Papers","repo":"google-deepmind/formal-papers","sha":"6fbdced1be1cb1154052f19f5ca64052e32dc819","date":"2026-12-11T15:53:08.000Z"}]
order: 2
---
# Formalization survey: Cubical setting for discrete homotopy theory, revisited

Source: arXiv `2202.03516v3`, Daniel Carranza and Chris Kapulkin (Compos. Math. 160 (2024), no. 12, 2856–2903). Text used: TeX source (`paper*.tex`). Date of survey: 2026-12-17. Checkouts surveyed: Mathlib `a9579791846f`, Tau Ceti `3777c6a468d4`, Lean Pool `62166401702a`, Formal Papers `6fbdced1be1c`, Formal Papers 2024 `ddfd8d4fc615`, Formal Conjectures `03130077df83`.

## 1. What the paper proves

- **Theorem 4.1** (`thm:main`, `4-main-thm.tex:5`): for every graph $G$, the cubical nerve $\mathrm{N}G$ is a Kan complex and the inclusion $\mathrm{N}_1 G \to \mathrm{N}G$ is anodyne.
- **Theorem 4.5** (`thm:nerve_kan`, `4-main-thm.tex:886`): the same Kan-complex statement for $\mathrm{N}G$, proved separately via the explicit lifting construction.
- **Theorem 4.6** (`thm:a_eq_cset_pi`, `4-main-thm.tex:925`): for a pointed graph $(G,v)$, there is a natural group isomorphism $A_n(G,v) \cong \pi_n(\mathrm{N}G,v)$.
- **Theorem 5.1** (`thm:conj-bbdll`, `5-consequences.tex:6`): the Babson–Barcelo–de Longueville–Laubenbacher conjecture, $A_n(G,v) \cong \pi_n(\lvert \mathrm{N}_1 G\rvert,v)$.
- **Theorem 5.8** (`graph-hurewicz`, `5-consequences.tex:108`): the discrete Hurewicz theorem for pointed connected graphs.
- **Theorem 5.9** (`thm:fibcat`, `5-consequences.tex:120`): the category of graphs carries a Brown fibration-category structure with weak equivalences detected by A-groups and fibrations detected by $\mathrm{N}$.
- **Theorem 5.27** (`thm:graph_loopsp_exact`, `5-consequences.tex:543`): the loop-graph functor on pointed graphs is exact for this fibration-category structure.
- **Theorem 5.36** (`thm:graph-locally-kan`, `5-consequences.tex:646`): the cubically enriched category of graphs is locally Kan.
- Further results in §5 include the long exact sequence of A-groups (Theorem 5.22, `5-consequences.tex:213`) and the equivalence of $m$-fibrations with fibrations (Theorem 5.25, `5-consequences.tex:451`).

## 2. Verdict

No formalization of this paper, its companion cubical-homotopy papers, or its main theorems was found in Mathlib, Tau Ceti, Lean Pool, Formal Papers, Palomar, or Formal Conjectures. Only fragmentary prior art exists: Mathlib's `SimpleGraph` and simplicial Kan complexes, Tau Ceti's singular cubical chains and topological homotopy/Hurewicz theory, a tiny 2017 Lean 3 repository with cubical-set definitions, and an unregistered recent repository containing partial cubical presheaves. The full argument requires building a cubical-sets-with-connections theory, a graph category with tensor product and A-groups, the nerve/realization adjunction, the technical combinatorial Kan/anodyne argument, and the §5 homotopy-theoretic consequences; estimates are 15,000–25,000 lines (45–90 days) for a conditional core assuming companion results, 25,000–40,000 lines (80–150 days) for the full paper with those results assumed, and 45,000–75,000 lines (150–300 days) if the companion results are proved too.

## 3. Prior-art table

Class key: A Mathlib; B core library outside Mathlib; C other Lean repository; D other proof assistant; E not found. "Whole theory" abbreviates "needs a whole theory built first", "few definitions" abbreviates "needs a few definitions first".

| Label (file:line) | Statement | Depends on | Proved or cited | Class | Can it be stated in Lean? | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| Def 1.1 (`1-graphs.tex:25`) | Graph as a presheaf on $\mathsf G$ whose source-target map is monic. | — | proved | E | few definitions | Not in checkouts; Mathlib `SimpleGraph` differs on edge-contracting maps ([`Mathlib/Combinatorics/SimpleGraph/Basic.lean:92`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L92)). |
| Prop 1.2 (`1-graphs.tex:77`) | Inclusion $\mathsf{Graph}\hookrightarrow\widehat{\mathsf G}$ has a left adjoint; $\mathsf{Graph}$ is (co)complete. | 1.1 | proved | E | few definitions | Not found in Mathlib/TauCeti/Lean Pool/Formal Papers. |
| Def 1.4 (`1-graphs.tex:103`) | Graphs $I_m$, $C_m$, $I_\infty$. | 1.1 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.6 (`1-graphs.tex:172`) | Inclusion of graphs into presheaves preserves filtered colimits. | 1.1, 1.2 | proved | E | few definitions | Not found in checkouts. |
| Cor 1.7 (`1-graphs.tex:198`) | Finite graphs are compact for $\mathsf{Graph}(G,-)$. | 1.6 | proved | E | few definitions | Not found in checkouts. |
| Def 1.8 (`1-graphs.tex:227`) | Internal hom graph $\hom^\otimes(G,H)$. | 1.1, 1.2, 1.4 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.9 (`1-graphs.tex:238`) | $(\mathsf{Graph},\otimes,I_0,\hom^\otimes)$ is closed symmetric monoidal. | 1.8 | proved | E | few definitions | Not found in checkouts. |
| Def 1.10 (`1-graphs.tex:245`) | A-homotopy $G\otimes I_m\to H$. | 1.4, 1.8 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.11 (`1-graphs.tex:252`) | Graph homotopy is an equivalence relation. | 1.10 | cited [Malle Prop. 2.1] | E | few definitions | Not found in checkouts. |
| Def 1.12 (`1-graphs.tex:257`) | Relative graph maps. | 1.1 | proved | E | few definitions | Not found in checkouts. |
| Def 1.13 (`1-graphs.tex:278`) | Relative graph homotopy. | 1.4, 1.12 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.15 (`1-graphs.tex:306`) | Relative homotopy is an equivalence relation. | 1.13 | proved | E | few definitions | Not found in checkouts. |
| Def 1.16 (`1-graphs.tex:313`) | Stability of maps $I_\infty^{\otimes n}\to G$ in directions. | 1.4, 1.8 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.17 (`1-graphs.tex:324`) | Based graph homotopy is an equivalence relation. | 1.16 | cited [Malle Prop. 3.2] | E | few definitions | Not found in checkouts. |
| Def 1.18 (`1-graphs.tex:329`) | A-homotopy groups $A_n(G,v)$. | 1.16, 1.17 | proved | E | few definitions | Not found in checkouts. |
| Def 1.19 (`1-graphs.tex:346`) | Path graph $PG$. | 1.8, 1.16 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.20 (`1-graphs.tex:352`) | $PG \cong \operatorname{colim}\hom^\otimes(I_m,G)$. | 1.19 | proved | E | few definitions | Not found in checkouts. |
| Def 1.21 (`1-graphs.tex:380`) | Loop graph $\Omega(G,v)$. | 1.19 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.22 (`1-graphs.tex:384`) | Pullback square defining $\Omega(G,v)$. | 1.21 | proved | E | few definitions | Not found in checkouts. |
| Def 1.23 (`1-graphs.tex:395`) | Iterated loop graphs $\Omega^n(X,x)$. | 1.21 | proved | E | few definitions | Not found in checkouts. |
| Prop 1.24 (`1-graphs.tex:403`) | $A_n(G,v)\cong A_0(\Omega^n(G,v))$. | 1.18, 1.23 | cited [BBDLL Prop. 7.4] | E | few definitions | Not found in checkouts. |
| Def 2.1 (`2-csets.tex:67`) | Cube category $\Box$ with positive/negative connections; cubical sets, $\square^n$, boundary, open box. | — | proved | E | whole theory | Not in Mathlib/TauCeti; `javra/cubes` and SerrePositivity are partial (see §7). |
| Def 2.3 (`2-csets.tex:112`) | Cubical Kan fibration and Kan complex. | 2.1 | proved | E | whole theory | Mathlib has only simplicial `KanComplex` ([`Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean:42`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean#L42)). |
| Prop 2.4 (`2-csets.tex:130`) | Singular cubical set of a space is Kan. | 2.1, 2.3 | proved | E | whole theory | Tau Ceti has topological singular cubes ([`TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean:80`](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean#L80)), not this presheaf. |
| Def 2.5 (`2-csets.tex:141`) | Weak equivalence via geometric realization. | 2.1 | proved | E | whole theory | Tau Ceti has topological weak homotopy equivalences only ([`TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean:156`](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean#L156)). |
| Def 2.6 (`2-csets.tex:145`) | Brown fibration category. | — | cited [Brown Def. 1.1] | E | few definitions | Not found in Mathlib/TauCeti/PaperLib. |
| Prop 2.7 (`2-csets.tex:158`) | $\mathsf{Top}$ is a fibration category with Serre fibrations. | 2.5, 2.6 | cited [Hovey Thm. 2.4.19] | E | few definitions | Fibration-category definition absent; Tau Ceti has Serre fibrations/weak equivalences only. |
| Def 2.8 (`2-csets.tex:165`) | Exact functor between fibration categories. | 2.6 | proved | E | few definitions | Not found in checkouts. |
| Prop 2.9 (`2-csets.tex:168`) | Slice under terminal object is a fibration category; projection exact. | 2.6 | proved | E | few definitions | Not found in checkouts. |
| Prop 2.10 (`2-csets.tex:182`) | Category of cubical Kan complexes is a fibration category. | 2.3, 2.5, 2.6, 2.9 | proved | E | whole theory | Not found in checkouts. |
| Def 2.11 (`2-csets.tex:199`) | Saturated class of morphisms. | — | proved | E | few definitions | Mathlib has `MorphismProperty` ([`Mathlib/CategoryTheory/MorphismProperty/Basic.lean:38`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L38)) but no this definition. |
| Def 2.12 (`2-csets.tex:226`) | Saturation of a set of morphisms. | 2.11 | proved | E | few definitions | Not found in checkouts. |
| Prop 2.13 (`2-csets.tex:230`) | Saturated classes closed under coproducts. | 2.11, 2.12 | cited [Hovey Lem. 2.1.13] | E | few definitions | Not found in checkouts. |
| Def 2.14 (`2-csets.tex:237`) | Anodyne maps as saturation of open-box inclusions. | 2.1, 2.12 | proved | E | whole theory | Mathlib has simplicial anodyne extensions ([`Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean:80`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean#L80)). |
| Thm 2.15 (`2-csets.tex:242`) | Anodyne maps lift against Kan fibrations. | 2.3, 2.14 | cited [DKLS Thm. 1.34] | E | whole theory | Only simplicial analogue in Mathlib. |
| Prop 2.16 (`2-csets.tex:256`) | Anodyne iff monomorphism and weak equivalence. | 2.3, 2.5, 2.14 | proved | E | whole theory | Only simplicial analogue in Mathlib. |
| Cor 2.17 (`2-csets.tex:263`) | Anodyne maps induce homotopy-group isomorphisms after realization. | 2.14, 2.5 | proved | E | whole theory | Not found in checkouts. |
| Def 2.18 (`2-csets.tex:315`) | Cubical homotopy $X\otimes\square^1\to Y$. | 2.1 | proved | E | whole theory | Not found in checkouts. |
| Def 2.19 (`2-csets.tex:335`) | Relative cubical homotopy. | 2.1, 2.18 | proved | E | whole theory | Not found in checkouts. |
| Prop 2.20 (`2-csets.tex:358`) | Relative homotopy to Kan complexes is an equivalence relation. | 2.3, 2.19 | cited [Carranza–Kapulkin Prop. 2.30] | E | whole theory | Companion arXiv `2202.03511` not formalized. |
| Def 2.21 (`2-csets.tex:404`) | Homotopy groups $\pi_n(X,x)$ of pointed Kan complexes. | 2.1, 2.3, 2.20 | cited [Carranza–Kapulkin Cor. 3.16] | E | whole theory | Mathlib has topological `HomotopyGroup` only ([`Mathlib/Topology/Homotopy/HomotopyGroup.lean:442`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L442)). |
| Def 2.22 (`2-csets.tex:409`) | Concatenation square and concatenation of 1-cubes. | 2.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 2.23 (`2-csets.tex:421`) | Concatenation defines a group structure on $\pi_1$. | 2.21, 2.22 | cited [Carranza–Kapulkin Thm. 3.11] | E | whole theory | Not found in checkouts. |
| Def 2.24 (`2-csets.tex:428`) | Loop space of a pointed Kan complex. | 2.1, 2.3 | proved | E | whole theory | Not found in checkouts. |
| Prop 2.25 (`2-csets.tex:444`) | $\pi_n(X,x)\cong \pi_{n-k}(\Omega^k(X,x))$. | 2.21, 2.24 | cited [Carranza–Kapulkin Cor. 3.16] | E | whole theory | Not found in checkouts. |
| Thm 2.26 (`2-csets.tex:452`) | $\pi_n(X,x)\cong \pi_n(\lvert X\rvert,x)$. | 2.21, 2.24 | cited [Carranza–Kapulkin Thm. 3.25] | E | whole theory | Not found in checkouts. |
| Thm 2.27 (`2-csets.tex:459`) | Loop-space functor on pointed Kan complexes is exact. | 2.24, 2.6 | cited [Carranza–Kapulkin Thm. 3.6] | E | whole theory | Not found in checkouts. |
| Def 3.1 (`3-nerves.tex:22`) | $m$-realization $\lvert-\rvert_m$ and $m$-nerve $\mathrm N_m$. | 1.4, 1.8, 2.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.5 (`3-nerves.tex:229`) | $\mathrm N G\cong\operatorname{colim}\mathrm N_m G$. | 3.1, 1.4 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.6 (`3-nerves.tex:238`) | $\lvert X\otimes Y\rvert_m\cong \lvert X\rvert_m\otimes\lvert Y\rvert_m$. | 3.1, 2.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.7 (`3-nerves.tex:262`) | Adjointness isomorphisms for $\hom_L,\mathrm N_m$. | 3.1, 1.8 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.8 (`3-nerves.tex:283`) | $\mathrm N$ preserves finite limits. | 3.1, 1.1, 2.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.9 (`3-nerves.tex:291`) | $\mathrm N_m$ and $\mathrm N$ preserve filtered colimits. | 3.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.10 (`3-nerves.tex:307`) | $\mathrm N(P_X G)\cong\hom_L(X,\mathrm N G)\cong\hom_R(X,\mathrm N G)$. | 3.1, 3.7, 1.19 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.11 (`3-nerves.tex:352`) | Concatenation of based maps corresponds to addition in A-groups. | 1.18, 3.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.12 (`3-nerves.tex:389`) | Nerve functors reflect isomorphisms. | 3.1, 1.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 3.13 (`3-nerves.tex:425`) | $\mathrm N_m$ reflects limits. | 3.1, 1.1 | proved | E | whole theory | Not found in checkouts. |
| Thm 4.1 (`4-main-thm.tex:5`) | Main theorem: $\mathrm N G$ is Kan and $\mathrm N_1G\to \mathrm NG$ is anodyne. | 4.5, 4.13 | proved | E | whole theory | Not found in checkouts. |
| Lem 4.4 (`4-main-thm.tex:847`) | Commutativity of the open-box lifting diagram. | 3.1, 1.4, 1.8, 2.1 | proved | E | whole theory | Not found in checkouts. |
| Thm 4.5 (`4-main-thm.tex:886`) | For every graph $G$, $\mathrm N G$ is a Kan complex. | 3.5, 2.3, 4.4 | proved | E | whole theory | Not found in checkouts. |
| Thm 4.6 (`4-main-thm.tex:925`) | $A_n(G,v)\cong\pi_n(\mathrm NG,v)$ naturally. | 1.18, 2.21, 3.11, 4.1 | proved | E | whole theory | Not found in checkouts. |
| Lem 4.8 (`4-main-thm.tex:1153`) | Face factorization of $\overline\lambda^n_{m,j}$ away from missing face. | 3.1, 1.4 | proved | E | whole theory | Not found in checkouts. |
| Lem 4.9 (`4-main-thm.tex:1198`) | Special face factorization for $l^{\otimes n}$ and $r^{\otimes n}$. | 3.1, 1.4 | proved | E | whole theory | Not found in checkouts. |
| Lem 4.10 (`4-main-thm.tex:1246`) | Subobject generated by $l$-cubes and boundary is anodyne. | 3.1, 1.4, 2.11, 2.14 | proved | E | whole theory | Not found in checkouts. |
| Lem 4.11 (`4-main-thm.tex:1271`) | Subobject generated by $r$-cubes and boundary is anodyne. | 3.1, 1.4, 2.11, 2.14 | proved | E | whole theory | Not found in checkouts. |
| Thm 4.12 (`4-main-thm.tex:1384`) | $l^*,r^*:\mathrm N_mG\to\mathrm N_{m+1}G$ are anodyne. | 4.8, 4.9, 4.10, 4.11, 2.14 | proved | E | whole theory | Not found in checkouts. |
| Cor 4.13 (`4-main-thm.tex:1497`) | $\mathrm N_1G\to\mathrm NG$ is anodyne. | 3.5, 4.12 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.1 (`5-consequences.tex:6`) | $A_n(G,v)\cong\pi_n(\lvert\mathrm N_1G\rvert,v)$. | 4.6, 2.26, 4.1, 2.17 | proved | E | whole theory | Not found in checkouts. |
| Def 5.2 (`5-consequences.tex:44`) | Reduced cubical homology functor $\widetilde H_*$. | 2.1 | proved | E | whole theory | Tau Ceti has singular cubical chains on spaces ([`TauCeti/AlgebraicTopology/Singular/Cubical/Normalized.lean:215`](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Singular/Cubical/Normalized.lean#L215)), not abstract cubical sets. |
| Def 5.3 (`5-consequences.tex:56`) | Reduced discrete homology $\widetilde{DH}_*$. | 5.2, 1.1, 3.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 5.4 (`5-consequences.tex:63`) | Weak equivalences induce homology isomorphisms. | 5.2, 2.5 | cited [Carranza–Kapulkin–Tonks Thm. 3.11] | E | whole theory | Companion arXiv `2207.12500` not formalized. |
| Cor 5.5 (`5-consequences.tex:69`) | $\widetilde H_*(\mathrm N_1G)\cong\widetilde H_*(\mathrm NG)$. | 5.4, 4.1, 3.1 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.6 (`5-consequences.tex:89`) | Cubical Hurewicz theorem for pointed connected Kan complexes. | 5.2, 2.21, 2.3 | cited [Carranza–Kapulkin–Tonks Thm. 4.16] | E | whole theory | Tau Ceti proves topological Hurewicz ([`TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Absolute.lean:164`](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Absolute.lean#L164)), not this cubical-Kan statement. |
| Def 5.7 (`5-consequences.tex:95`) | Discrete Hurewicz homomorphism $A_n(G,v)\to\widetilde{DH}_n(G,v)$. | 4.6, 5.6, 5.5, 5.3 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.8 (`5-consequences.tex:108`) | Discrete Hurewicz theorem. | 5.7, 5.6 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.9 (`5-consequences.tex:120`) | Fibration-category structure on $\mathsf{Graph}$. | 2.6, 2.10, 4.1, 5.10, 5.13 | proved | E | whole theory | Not found in checkouts. |
| Lem 5.10 (`5-consequences.tex:134`) | Nerve of $PG\to G\to G\times G$ factors diagonal as weak equivalence then fibration. | 3.7, 4.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 5.11 (`5-consequences.tex:162`) | Criterion for graph fibrations via lift after $c_*^k$. | 2.3, 3.1, 4.1 | proved | E | whole theory | Not found in checkouts. |
| Prop 5.12 (`5-consequences.tex:196`) | $\mathrm N$ reflects weak equivalences. | 4.6, 2.5 | proved | E | whole theory | Not found in checkouts. |
| Prop 5.13 (`5-consequences.tex:204`) | $\mathrm N:\mathsf{Graph}\to\mathsf{cSet}$ is exact. | 3.8, 5.11, 5.12 | proved | E | whole theory | Not found in checkouts. |
| Prop 5.26 (`5-consequences.tex:481`) | $\mathrm N\Omega(G,v)\cong \Omega(\mathrm NG,v)$. | 1.21, 2.24, 3.10 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.27 (`5-consequences.tex:543`) | Loop-graph functor is exact. | 5.13, 2.27, 5.26, 3.13 | proved | E | whole theory | Not found in checkouts. |
| Lem 5.28 (`5-consequences.tex:562`) | $\mathrm N_m$ and $\mathrm N$ are lax monoidal. | 3.6, 3.1, 1.9 | proved | E | whole theory | Mathlib has `LaxMonoidal` ([`Mathlib/CategoryTheory/Monoidal/Functor.lean:68`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Monoidal/Functor.lean#L68)), no nerve functor. |
| Cor 5.30 (`5-consequences.tex:604`) | $\mathrm N$ preserves homotopy equivalences. | 5.28 | proved | E | whole theory | Not found in checkouts. |
| Def 5.31 (`5-consequences.tex:610`) | Enriched category over a monoidal category. | — | proved | A | can be stated today | [`Mathlib/CategoryTheory/Enriched/Basic.lean:62`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Enriched/Basic.lean#L62). |
| Def 5.33 (`5-consequences.tex:625`) | $\mathsf{Graph}$ is enriched over itself. | 1.9 | proved | E | few definitions | Not found in checkouts. |
| Def 5.35 (`5-consequences.tex:642`) | Locally Kan cubically enriched category. | 2.1, 2.3 | proved | E | whole theory | Not found in checkouts. |
| Thm 5.36 (`5-consequences.tex:646`) | Cubically enriched category of graphs is locally Kan. | 5.28, 5.33, 5.35, 4.1 | proved | E | whole theory | Not found in checkouts. |

## 4. Estimate

| Scope | Lean lines | Files | Days | Agent cost | Confidence |
| --- | --- | --- | --- | --- | --- |
| Conditional core: definitions, graph/cubical categories, nerve/realization, Theorems 4.1/4.6, assuming companion cubical homotopy results as interface axioms | 15,000–25,000 | 35–60 | 45–90 | $150–$450 | Low–medium |
| Full paper with companion results 2.20, 2.25–2.27, 5.4, 5.6 assumed | 25,000–40,000 | 60–90 | 80–150 | $300–$800 | Low |
| Full paper plus companion cubical-homotopy/Hurewicz papers (`2202.03511`, `2207.12500`) | 45,000–75,000 | 110–170 | 150–300 | $600–$1,500 | Low |

Rows driving the estimate: the box category with both connections and cubical presheaf theory (2.1–2.27), the graph category with tensor product and A-groups (1.1–1.24), the nerve/realization infrastructure (3.1–3.13), and the explicit combinatorial Kan/anodyne construction (4.4–4.13). Risky rows are 2.26 and 5.6 (cited companion theorems with no formalization), 5.2–5.8 (cubical homology and Hurewicz theory), and 5.9–5.13 plus the fiber-bundle block (fibration-category theory absent from Mathlib/Tau Ceti). The proof is mostly combinatorial and categorical (finite cubes/intervals, presheaf colimits, saturation/pushouts), not analytic; topology enters through geometric realization and homotopy groups of spaces, where Tau Ceti already supplies substantial material. The Grandis–Mauri reference point (about 7,300 lines in 13 files over 12 days, 5,100 lines reused from earlier work, about $40 at list prices) is for the cubical site alone; scaling linearly gives roughly 3–10× that size here, but the scaling is unreliable because this paper also requires homotopy theory, graph theory, and companion-paper results absent from that project.

## 5. Decisions for the researcher

- **Companion papers assumed or proved**: assuming the results of arXiv `2202.03511` and `2207.12500` saves roughly 20,000–35,000 lines and 2–3 months, but they must be exposed as trusted axioms/interfaces; proving them raises accuracy and cost sharply.
- **Include or defer §5 consequences**: the fibration-category, fiber-bundle/LES, loop-space, and enrichment results (5.9–5.36) add roughly 8,000–15,000 lines and 1–2 months on top of the headline theorems.
- **Graph representation**: use the paper's presheaf half-edge definition for exact functoriality and closed monoidal structure, or start from Mathlib `SimpleGraph`; the latter has different morphisms (adjacency-preserving, no edge contraction) and would require a bridge or restatement of every graph-map theorem.
- **Cube category variant**: keep both positive and negative connections as in the paper; dropping or altering connections changes the degeneracy/anodyne arguments and invalidates comparison with the paper's lemmas and with existing partial repositories.
- **Homology convention**: quotient by degeneracies only versus degeneracies and connections; the paper notes quasi-isomorphism, and the choice affects the proof of 5.4/5.6 and the compatibility with Tau Ceti's topological cubical chains.
- **Axiom policy for standard cited background**: Brown fibration categories, Hovey's coproduct lemma, and the cubical anodyne lifting theorem can be formalized or assumed; assuming them reduces early infrastructure but leaves holes in the exact theorem statements.

## 6. Starting points for the formalization

- **Where to start**: define the box category with faces, degeneracies, and both connections as a small category, then its presheaf category and the representables/open boxes, because every cubical notion and the nerve functors wait on this. In parallel, define the graph presheaf category and the intervals $I_m$; the closed symmetric monoidal structure and internal hom are the first substantial categorical layer.
- **Possible shortcuts**: Mathlib's presheaf limits/colimits, Kan extensions, monoidal/enriched category theory, and simplicial anodyne/Kan machinery provide patterns but not cubical results. Tau Ceti's `HomotopyGroup.bijective_hurewicz` and singular cubical chain complex may let one replace the cited cubical Hurewicz theorem (5.6) by the topological Hurewicz theorem after proving the homology/realization comparison; this shortcut is unchecked. `javra/cubes` is a tiny Lean 3 development with definitions only, and `unaoya/SerrePositivity` has a recent cubical presheaf construction with only a max connection; both are leads, not dependencies.
- **Least certain**: the exact commit, completeness, and build status of `unaoya/SerrePositivity` were not checked; the claim that `javra/cubes` is Lean 3 rests on syntax and 2017 date, not a build; the classification "E" for every row is based on searches listed in §7, and GitHub code search is not exhaustive. The detailed combinatorial lemmas 4.8–4.11 were read only at statement level, so their exact hypotheses and dependencies are less certain than the main theorem statements.
- **Gaps in the paper**: Theorem 4.6's proof says the bijection and group homomorphism checks are "straightforward" (`4-main-thm.tex:925–940`) and relies on 3.11 for multiplicativity; the paper also omits several proofs with `\noproof`, especially cited companion results, so the formalizer should treat those as explicit interfaces. The paper's remark after 3.10 and the uses of finiteness of non-degenerate cubes of open boxes in 4.5 need careful finite-generation lemmas in Lean.

## 7. Search log

- Local checkouts: `rg` over [`Mathlib/`](https://github.com/leanprover-community/mathlib4/tree/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib), [`TauCeti/`](https://github.com/TauCetiProject/TauCeti/tree/3777c6a468d492b6097421881649945511866ae7/TauCeti), [`LeanPool/`](https://github.com/LeanPool/lean-pool/tree/62166401702a90f12b421650580426be6f393f8f/LeanPool), [`PaperLib/`](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib), [`FormalConjectures/`](https://github.com/google-deepmind/formal-conjectures/tree/03130077df83b7682951510be104c24549272283/FormalConjectures) for `cubical`, `discrete homotopy`, `Kan complex`, `A-homotopy`, `graph homotopy`, `fibration category`, `anodyne`, `saturated class`, `cubical set`, `CubeCategory`, `connections`. Results: Mathlib has simplicial Kan/anodyne/extensions, `SimpleGraph`, topological `HomotopyGroup`, enriched/monoidal categories; Tau Ceti has singular cubical chains on spaces, topological homotopy groups/Hurewicz/Serre fibrations; no presheaf cubical sets, no graph discrete homotopy, no fibration categories, no A-groups. Finished.
- Formal Papers: searched all `formal-papers-*/**/formalization.yaml` and `README.md` for `cubical`, `discrete homotopy`, `Carranza`, `Kapulkin`, `Babson`, exact arXiv IDs `2202.03516`, `2202.03511`, `2207.12500`. The paper and both companion papers are absent. [`arxiv/2401.10553/`](https://github.com/google-deepmind/formal-papers-2024/tree/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2401.10553) is about single-set cubical categories, unrelated to presheaf cubical sets. Finished (Lean files were not searched, per instructions).
- Lean Pool: searched project YAML cards and `ghapi "search/issues?q=repo:LeanPool/lean-pool+is:issue+cubical"` and `...homotopy+graphs`; results were unrelated issues/updates, no relevant card. Finished.
- Palomar: API queries for `cubical`, `discrete homotopy`, `Carranza`, `Kapulkin`, `cubical homotopy`, `Kan complex`, `cubical set`, `homotopy groups`, `discrete homotopy graph`, and the two companion-paper titles. No matching entry; only unrelated cubical-polytope/Hodge entries. Finished.
- GitHub API: `search/code` for `"cubical set"`, `"discrete homotopy"`, `"Kan fibration"`, `"A-homotopy"`, `"cubical Kan"`, `Carranza`, `Kapulkin`, `"cubical connection"`, `"discrete homology"`, `"graph nerve"`, `"cube category" connections`; found `javra/cubes` (`cset.lean`, `kan.lean`, etc., 2017, Lean 3 syntax, definitions only) and `unaoya/SerrePositivity` (`SerrePositivity/KST/SConstruction/CubicalPresheaf.lean`, cubical presheaves on a cube category with a max connection; repository updated 2026-11-17, not checked for builds/sorries). Repo searches for `"discrete homotopy" lean`, `cubical sets lean4`, `Grandis Mauri cubical`, `cubical site lean` returned empty or no relevant hits. Code search is not exhaustive. Finished.
- Mathlib PRs/issues: `ghapi "search/issues?q=repo:leanprover-community/mathlib4+is:pr+cubical"` returned no results. Finished.
- arXiv API: verified metadata for `2202.03516v3` (Carranza, Kapulkin; title; journal reference) and found companion IDs `2202.03511v3` ("Homotopy groups of cubical sets") and `2207.12500v2` ("The Hurewicz theorem for cubical homology"). Finished.
- Formal Conjectures: searched for `discrete homotopy`, `A-group`, `A_homotopy`, `cubical nerve`, `graph Kan`, `Carranza`, `Kapulkin`; no matching statements. Finished.
- No network failures or timeouts occurred; searches marked "not found" are reported as not found in the listed sources, not as proof of nonexistence.

## 8. Verification

Re-opened and checked: arXiv API metadata for `2202.03516`; TeX source labels and line numbers in `paper{1-graphs,2-csets,3-nerves,4-main-thm,5-consequences}.tex`; printed numbering in numbering.txt; Mathlib paths/lines [`Mathlib/Combinatorics/SimpleGraph/Basic.lean:92`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L92), [`Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean:42`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean#L42), [`Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean:80`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean#L80), [`Mathlib/Topology/Homotopy/HomotopyGroup.lean:442`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L442), [`Mathlib/CategoryTheory/Enriched/Basic.lean:62`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Enriched/Basic.lean#L62), [`Mathlib/CategoryTheory/Monoidal/Functor.lean:68`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Monoidal/Functor.lean#L68), [`Mathlib/CategoryTheory/MorphismProperty/Basic.lean:38`](https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L38); Tau Ceti paths/lines [`TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean:80`](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean#L80), `.../Normalized.lean:215`, `.../Homotopy/Hurewicz/Absolute.lean:164`, `.../HomotopyGroup/WeakHomotopyEquivalence.lean:156`; raw GitHub files for `javra/cubes` (`cset.lean`, `kan.lean`, `readme.md`) and `unaoya/SerrePositivity` head of `CubicalPresheaf.lean`. No cited claim was removed; the exact implementation status, commit, and `sorry` count of `unaoya/SerrePositivity`, and the build/Lean-version status of `javra/cubes`, remain unverified.

```survey-graph
{
 "nodes": [
  {
   "id": "1.1",
   "label": "Def 1.1",
   "kind": "definition",
   "statement": "A graph is a presheaf G on the edge/vertex category such that (Gs,Gt): G_E -> G_V x G_V is monic.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:25",
   "evidence": [
    {
     "text": "Mathlib SimpleGraph is related, but its homs preserve adjacency and do not contract edges",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L92"
    },
    {
     "text": "No exact formalization found in TauCeti/LeanPool/FormalPapers/Palomar (search log §7)",
     "ref": "1-graphs.tex:25"
    }
   ]
  },
  {
   "id": "1.2",
   "label": "Prop 1.2",
   "kind": "proposition",
   "statement": "The inclusion of graphs into presheaves has a left adjoint; the graph category is complete and cocomplete.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:77",
   "evidence": [
    {
     "text": "Not found in Mathlib/TauCeti/LeanPool/FormalPapers/Palomar (search log §7)",
     "ref": "1-graphs.tex:77"
    }
   ]
  },
  {
   "id": "1.4",
   "label": "Def 1.4",
   "kind": "definition",
   "statement": "The m-interval I_m, m-cycle C_m, and infinite interval I_infty.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:103",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:103"
    }
   ]
  },
  {
   "id": "1.6",
   "label": "Prop 1.6",
   "kind": "proposition",
   "statement": "The inclusion of graphs into presheaves preserves filtered colimits.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:172",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:172"
    }
   ]
  },
  {
   "id": "1.7",
   "label": "Cor 1.7",
   "kind": "corollary",
   "statement": "For a finite graph G, the functor Graph(G,-) preserves filtered colimits.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:198",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:198"
    }
   ]
  },
  {
   "id": "1.8",
   "label": "Def 1.8",
   "kind": "definition",
   "statement": "The internal hom graph hom^otimes(G,H).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:227",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:227"
    }
   ]
  },
  {
   "id": "1.9",
   "label": "Prop 1.9",
   "kind": "proposition",
   "statement": "(Graph, tensor, I_0, hom^otimes) is a closed symmetric monoidal category.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:238",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:238"
    }
   ]
  },
  {
   "id": "1.10",
   "label": "Def 1.10",
   "kind": "definition",
   "statement": "An A-homotopy between graph maps is a map G tensor I_m -> H restricting to the maps at endpoints.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:245",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:245"
    }
   ]
  },
  {
   "id": "1.11",
   "label": "Prop 1.11",
   "kind": "proposition",
   "statement": "Graph homotopy is an equivalence relation.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "1-graphs.tex:252",
   "evidence": [
    {
     "text": "Cited to Malle Prop. 2.1; not formalized (search log §7)",
     "ref": "1-graphs.tex:252"
    }
   ]
  },
  {
   "id": "1.12",
   "label": "Def 1.12",
   "kind": "definition",
   "statement": "Relative graph maps between graph monomorphisms.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:257",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:257"
    }
   ]
  },
  {
   "id": "1.13",
   "label": "Def 1.13",
   "kind": "definition",
   "statement": "Relative graph homotopy between relative graph maps.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:278",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:278"
    }
   ]
  },
  {
   "id": "1.15",
   "label": "Prop 1.15",
   "kind": "proposition",
   "statement": "Relative graph homotopy is an equivalence relation.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:306",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:306"
    }
   ]
  },
  {
   "id": "1.16",
   "label": "Def 1.16",
   "kind": "definition",
   "statement": "A map I_infty^otimes n -> G is stable in direction (i,epsilon).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:313",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:313"
    }
   ]
  },
  {
   "id": "1.17",
   "label": "Prop 1.17",
   "kind": "proposition",
   "statement": "Based graph homotopy is an equivalence relation.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "1-graphs.tex:324",
   "evidence": [
    {
     "text": "Cited to Malle Prop. 3.2; not formalized (search log §7)",
     "ref": "1-graphs.tex:324"
    }
   ]
  },
  {
   "id": "1.18",
   "label": "Def 1.18",
   "kind": "definition",
   "statement": "The nth A-homotopy group A_n(G,v) as based homotopy classes of stable maps.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:329",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:329"
    }
   ]
  },
  {
   "id": "1.19",
   "label": "Def 1.19",
   "kind": "definition",
   "statement": "The path graph PG is the subgraph of hom^otimes(I_infty,G) of stable maps.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:346",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:346"
    }
   ]
  },
  {
   "id": "1.20",
   "label": "Prop 1.20",
   "kind": "proposition",
   "statement": "PG is isomorphic to the colimit of hom^otimes(I_m,G) along l* and r*.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:352",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:352"
    }
   ]
  },
  {
   "id": "1.21",
   "label": "Def 1.21",
   "kind": "definition",
   "statement": "The loop graph Omega(G,v) consists of stable paths with both endpoints v.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:380",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:380"
    }
   ]
  },
  {
   "id": "1.22",
   "label": "Prop 1.22",
   "kind": "proposition",
   "statement": "Omega(G,v) is the pullback of PG over (v,v): I_0 -> G x G.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:384",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:384"
    }
   ]
  },
  {
   "id": "1.23",
   "label": "Def 1.23",
   "kind": "definition",
   "statement": "Iterated loop graphs Omega^n(X,x).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "1-graphs.tex:395",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "1-graphs.tex:395"
    }
   ]
  },
  {
   "id": "1.24",
   "label": "Prop 1.24",
   "kind": "proposition",
   "statement": "A_n(G,v) is isomorphic to A_0(Omega^n(G,v)).",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "1-graphs.tex:403",
   "evidence": [
    {
     "text": "Cited to Babson-Barcelo-de Longueville-Laubenbacher Prop. 7.4; not formalized",
     "ref": "1-graphs.tex:403"
    }
   ]
  },
  {
   "id": "2.1",
   "label": "Def 2.1",
   "kind": "definition",
   "statement": "Box category with positive and negative connections; cubical sets, combinatorial cubes, boundary, open boxes.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:67",
   "evidence": [
    {
     "text": "Only partial cubical presheaf infrastructure with max connection found",
     "ref": "https://github.com/unaoya/SerrePositivity/blob/main/SerrePositivity/KST/SConstruction/CubicalPresheaf.lean"
    },
    {
     "text": "Tiny Lean 3 cubical-set definitions",
     "ref": "https://github.com/javra/cubes/blob/master/cset.lean"
    }
   ]
  },
  {
   "id": "2.3",
   "label": "Def 2.3",
   "kind": "definition",
   "statement": "Kan fibration and Kan complex of cubical sets via the right lifting property against open boxes.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:112",
   "evidence": [
    {
     "text": "Mathlib has simplicial Kan complex only",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean#L42"
    }
   ]
  },
  {
   "id": "2.4",
   "label": "Prop 2.4",
   "kind": "proposition",
   "statement": "The singular cubical set of a topological space is a Kan complex.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:130",
   "evidence": [
    {
     "text": "Tau Ceti has topological singular cubes, not the singular cubical presheaf",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean#L80"
    }
   ]
  },
  {
   "id": "2.5",
   "label": "Def 2.5",
   "kind": "definition",
   "statement": "A cubical map is a weak equivalence if its geometric realization is a weak homotopy equivalence.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:141",
   "evidence": [
    {
     "text": "Tau Ceti has topological weak homotopy equivalence only",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean#L156"
    }
   ]
  },
  {
   "id": "2.6",
   "label": "Def 2.6",
   "kind": "definition",
   "statement": "Brown fibration category axioms.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "2-csets.tex:145",
   "evidence": [
    {
     "text": "No fibration-category definition found in Mathlib/TauCeti/PaperLib",
     "ref": "2-csets.tex:145"
    }
   ]
  },
  {
   "id": "2.7",
   "label": "Prop 2.7",
   "kind": "proposition",
   "statement": "Top is a fibration category with Serre fibrations and weak homotopy equivalences.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "2-csets.tex:158",
   "evidence": [
    {
     "text": "No fibration category found; Tau Ceti has Serre fibrations and weak homotopy equivalences",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/Topology/Homotopy/HomotopyGroup/WeakHomotopyEquivalence.lean#L156"
    }
   ]
  },
  {
   "id": "2.8",
   "label": "Def 2.8",
   "kind": "definition",
   "statement": "Exact functor between fibration categories.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "2-csets.tex:165",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:165"
    }
   ]
  },
  {
   "id": "2.9",
   "label": "Prop 2.9",
   "kind": "proposition",
   "statement": "The slice category under a terminal object of a fibration category is a fibration category and the projection is exact.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "2-csets.tex:168",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:168"
    }
   ]
  },
  {
   "id": "2.10",
   "label": "Prop 2.10",
   "kind": "proposition",
   "statement": "The category of cubical Kan complexes is a fibration category; topological singular cubical sets form an exact functor.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:182",
   "evidence": [
    {
     "text": "Not found in checkouts; requires cubical Kan complexes",
     "ref": "2-csets.tex:182"
    }
   ]
  },
  {
   "id": "2.11",
   "label": "Def 2.11",
   "kind": "definition",
   "statement": "Saturated class of morphisms (closed under pushouts, retracts, transfinite composition).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "2-csets.tex:199",
   "evidence": [
    {
     "text": "Mathlib has MorphismProperty but not this saturated-class definition",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L38"
    }
   ]
  },
  {
   "id": "2.12",
   "label": "Def 2.12",
   "kind": "definition",
   "statement": "The saturation Sat(S) of a set of morphisms.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "2-csets.tex:226",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:226"
    }
   ]
  },
  {
   "id": "2.13",
   "label": "Prop 2.13",
   "kind": "proposition",
   "statement": "Saturated classes are closed under coproducts.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "after definitions",
   "source": "2-csets.tex:230",
   "evidence": [
    {
     "text": "Cited to Hovey Lem. 2.1.13; not formalized",
     "ref": "2-csets.tex:230"
    }
   ]
  },
  {
   "id": "2.14",
   "label": "Def 2.14",
   "kind": "definition",
   "statement": "Anodyne cubical maps are the saturation of open-box inclusions.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:237",
   "evidence": [
    {
     "text": "Mathlib has simplicial anodyne extensions only",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean#L80"
    }
   ]
  },
  {
   "id": "2.15",
   "label": "Thm 2.15",
   "kind": "theorem",
   "statement": "Anodyne maps have the left lifting property against Kan fibrations.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:242",
   "evidence": [
    {
     "text": "Only simplicial analogue in Mathlib",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean#L80"
    }
   ]
  },
  {
   "id": "2.16",
   "label": "Prop 2.16",
   "kind": "proposition",
   "statement": "A cubical map is anodyne iff it is a monomorphism and a weak equivalence.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:256",
   "evidence": [
    {
     "text": "Only simplicial analogue in Mathlib",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean#L80"
    }
   ]
  },
  {
   "id": "2.17",
   "label": "Cor 2.17",
   "kind": "corollary",
   "statement": "Anodyne maps induce isomorphisms on homotopy groups of geometric realizations.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:263",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:263"
    }
   ]
  },
  {
   "id": "2.18",
   "label": "Def 2.18",
   "kind": "definition",
   "statement": "Cubical homotopy H: X tensor cube^1 -> Y.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:315",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:315"
    }
   ]
  },
  {
   "id": "2.19",
   "label": "Def 2.19",
   "kind": "definition",
   "statement": "Relative cubical homotopy between relative cubical maps.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:335",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:335"
    }
   ]
  },
  {
   "id": "2.20",
   "label": "Prop 2.20",
   "kind": "proposition",
   "statement": "Relative homotopy of maps into Kan complexes is an equivalence relation.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:358",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin Prop. 2.30 (arXiv 2202.03511); not formalized",
     "ref": "2-csets.tex:358"
    }
   ]
  },
  {
   "id": "2.21",
   "label": "Def 2.21",
   "kind": "definition",
   "statement": "Homotopy groups pi_n(X,x) of a pointed Kan complex as relative homotopy classes of maps (cube^n, boundary) -> (X,x).",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:404",
   "evidence": [
    {
     "text": "Mathlib has topological HomotopyGroup only",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L442"
    },
    {
     "text": "Cited to Carranza-Kapulkin Cor. 3.16 (arXiv 2202.03511)",
     "ref": "2-csets.tex:404"
    }
   ]
  },
  {
   "id": "2.22",
   "label": "Def 2.22",
   "kind": "definition",
   "statement": "Concatenation square and concatenation of 1-cubes.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:409",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:409"
    }
   ]
  },
  {
   "id": "2.23",
   "label": "Prop 2.23",
   "kind": "proposition",
   "statement": "Concatenation gives a well-defined group structure on pi_1 of a pointed Kan complex.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:421",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin Thm. 3.11 (arXiv 2202.03511); not formalized",
     "ref": "2-csets.tex:421"
    }
   ]
  },
  {
   "id": "2.24",
   "label": "Def 2.24",
   "kind": "definition",
   "statement": "The loop space Omega(X,x) of a pointed Kan complex as a pullback.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "2-csets.tex:428",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "2-csets.tex:428"
    }
   ]
  },
  {
   "id": "2.25",
   "label": "Prop 2.25",
   "kind": "proposition",
   "statement": "pi_n(X,x) is isomorphic to pi_{n-k}(Omega^k(X,x)).",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:444",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin Cor. 3.16; not formalized",
     "ref": "2-csets.tex:444"
    }
   ]
  },
  {
   "id": "2.26",
   "label": "Thm 2.26",
   "kind": "theorem",
   "statement": "pi_n(X,x) is naturally isomorphic to pi_n(|X|,x).",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:452",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin Thm. 3.25 (arXiv 2202.03511); not formalized",
     "ref": "2-csets.tex:452"
    }
   ]
  },
  {
   "id": "2.27",
   "label": "Thm 2.27",
   "kind": "theorem",
   "statement": "The loop-space functor on pointed Kan complexes is exact.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "2-csets.tex:459",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin Thm. 3.6; not formalized",
     "ref": "2-csets.tex:459"
    }
   ]
  },
  {
   "id": "3.1",
   "label": "Def 3.1",
   "kind": "definition",
   "statement": "The m-realization functor | - |_m and its right adjoint m-nerve N_m.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:22",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:22"
    }
   ]
  },
  {
   "id": "3.5",
   "label": "Prop 3.5",
   "kind": "proposition",
   "statement": "N G is the colimit of the sequence of m-nerves N_m G.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:229",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:229"
    }
   ]
  },
  {
   "id": "3.6",
   "label": "Prop 3.6",
   "kind": "proposition",
   "statement": "m-realization preserves the geometric tensor product of cubical sets.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:238",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:238"
    }
   ]
  },
  {
   "id": "3.7",
   "label": "Prop 3.7",
   "kind": "proposition",
   "statement": "Adjointness isomorphisms hom_L(X,N_m G) and hom_R(X,N_m G) with N_m(hom^otimes(|X|_m,G)).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:262",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:262"
    }
   ]
  },
  {
   "id": "3.8",
   "label": "Prop 3.8",
   "kind": "proposition",
   "statement": "The nerve functor N: Graph -> cSet preserves finite limits.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:283",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:283"
    }
   ]
  },
  {
   "id": "3.9",
   "label": "Prop 3.9",
   "kind": "proposition",
   "statement": "N_m and N preserve filtered colimits.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:291",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:291"
    }
   ]
  },
  {
   "id": "3.10",
   "label": "Prop 3.10",
   "kind": "proposition",
   "statement": "For cubical sets with finitely many nondegenerate cubes, N(P_X G) is isomorphic to hom_L(X,N G) and hom_R(X,N G).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:307",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:307"
    }
   ]
  },
  {
   "id": "3.11",
   "label": "Prop 3.11",
   "kind": "proposition",
   "statement": "Concatenation of based stable graph maps induces addition in A-groups.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:352",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:352"
    }
   ]
  },
  {
   "id": "3.12",
   "label": "Prop 3.12",
   "kind": "proposition",
   "statement": "The nerve functors reflect isomorphisms.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:389",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:389"
    }
   ]
  },
  {
   "id": "3.13",
   "label": "Prop 3.13",
   "kind": "proposition",
   "statement": "The m-nerve functor reflects limits.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "3-nerves.tex:425",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "3-nerves.tex:425"
    }
   ]
  },
  {
   "id": "4.1",
   "label": "Thm 4.1",
   "kind": "theorem",
   "statement": "For every graph G, N G is a Kan complex and N_1 G -> N G is anodyne.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:5",
   "evidence": [
    {
     "text": "Main theorem; not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:5"
    }
   ]
  },
  {
   "id": "4.4",
   "label": "Lem 4.4",
   "kind": "lemma",
   "statement": "The constructed map I_{3m}^n -> |open box|_m makes the open-box diagram commute.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:847",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:847"
    }
   ]
  },
  {
   "id": "4.5",
   "label": "Thm 4.5",
   "kind": "theorem",
   "statement": "For every graph G, N G is a Kan complex.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:886",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:886"
    }
   ]
  },
  {
   "id": "4.6",
   "label": "Thm 4.6",
   "kind": "theorem",
   "statement": "For a pointed graph (G,v), A_n(G,v) is naturally isomorphic to pi_n(N G,v).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:925",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:925"
    }
   ]
  },
  {
   "id": "4.8",
   "label": "Lem 4.8",
   "kind": "lemma",
   "statement": "Face factorization of the map lambda-bar^n_{m,j} away from the missing face.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1153",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1153"
    }
   ]
  },
  {
   "id": "4.9",
   "label": "Lem 4.9",
   "kind": "lemma",
   "statement": "Special face factorizations of lambda-bar^n_{m,j} through l^tensor n and r^tensor n.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1198",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1198"
    }
   ]
  },
  {
   "id": "4.10",
   "label": "Lem 4.10",
   "kind": "lemma",
   "statement": "The subobject of N_{m+1}G generated by l-cubes and the boundary is anodyne.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1246",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1246"
    }
   ]
  },
  {
   "id": "4.11",
   "label": "Lem 4.11",
   "kind": "lemma",
   "statement": "The subobject of N_{m+1}G generated by r-cubes and the boundary is anodyne.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1271",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1271"
    }
   ]
  },
  {
   "id": "4.12",
   "label": "Thm 4.12",
   "kind": "theorem",
   "statement": "The maps l*,r*: N_m G -> N_{m+1} G are anodyne.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1384",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1384"
    }
   ]
  },
  {
   "id": "4.13",
   "label": "Cor 4.13",
   "kind": "corollary",
   "statement": "The natural map N_1 G -> N G is anodyne.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "4-main-thm.tex:1497",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "4-main-thm.tex:1497"
    }
   ]
  },
  {
   "id": "5.1",
   "label": "Thm 5.1",
   "kind": "theorem",
   "statement": "A_n(G,v) is naturally isomorphic to pi_n(|N_1 G|,v).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:6",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:6"
    }
   ]
  },
  {
   "id": "5.2",
   "label": "Def 5.2",
   "kind": "definition",
   "statement": "Reduced cubical homology H~_* on pointed cubical sets.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:44",
   "evidence": [
    {
     "text": "Tau Ceti has singular cubical chains on spaces only",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Singular/Cubical/Normalized.lean#L215"
    }
   ]
  },
  {
   "id": "5.3",
   "label": "Def 5.3",
   "kind": "definition",
   "statement": "Reduced discrete homology DH~_* of pointed graphs as cubical homology of N_1 G.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:56",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:56"
    }
   ]
  },
  {
   "id": "5.4",
   "label": "Prop 5.4",
   "kind": "proposition",
   "statement": "Weak equivalences of pointed cubical sets induce isomorphisms on reduced cubical homology.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "5-consequences.tex:63",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin-Tonks Thm. 3.11 (arXiv 2207.12500); not formalized",
     "ref": "5-consequences.tex:63"
    }
   ]
  },
  {
   "id": "5.5",
   "label": "Cor 5.5",
   "kind": "corollary",
   "statement": "N_1 G -> N G induces an isomorphism on reduced cubical homology.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:69",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:69"
    }
   ]
  },
  {
   "id": "5.6",
   "label": "Thm 5.6",
   "kind": "theorem",
   "statement": "The Hurewicz homomorphism pi_n(X,x) -> H~_n(X,x) is an isomorphism for n-connected pointed Kan complexes.",
   "status": "E",
   "proved_in_paper": false,
   "statable": "needs a theory",
   "source": "5-consequences.tex:89",
   "evidence": [
    {
     "text": "Cited to Carranza-Kapulkin-Tonks Thm. 4.16; Tau Ceti proves only the topological-space Hurewicz theorem",
     "ref": "https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Absolute.lean#L164"
    }
   ]
  },
  {
   "id": "5.7",
   "label": "Def 5.7",
   "kind": "definition",
   "statement": "The discrete Hurewicz homomorphism A_n(G,v) -> DH~_n(G,v).",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:95",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:95"
    }
   ]
  },
  {
   "id": "5.8",
   "label": "Thm 5.8",
   "kind": "theorem",
   "statement": "For a pointed connected graph with vanishing lower A-groups, the discrete Hurewicz map is an isomorphism.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:108",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:108"
    }
   ]
  },
  {
   "id": "5.9",
   "label": "Thm 5.9",
   "kind": "theorem",
   "statement": "Graph carries a Brown fibration-category structure with weak equivalences detected by A-groups and fibrations detected by N.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:120",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:120"
    }
   ]
  },
  {
   "id": "5.10",
   "label": "Lem 5.10",
   "kind": "lemma",
   "statement": "N applied to PG -> G -> G x G factors the diagonal as a weak equivalence followed by a fibration.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:134",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:134"
    }
   ]
  },
  {
   "id": "5.11",
   "label": "Prop 5.11",
   "kind": "proposition",
   "statement": "Characterization of graph fibrations via lifting of squares after composing with c_*^k.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:162",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:162"
    }
   ]
  },
  {
   "id": "5.12",
   "label": "Prop 5.12",
   "kind": "proposition",
   "statement": "The nerve functor N reflects weak equivalences.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:196",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:196"
    }
   ]
  },
  {
   "id": "5.13",
   "label": "Prop 5.13",
   "kind": "proposition",
   "statement": "The nerve functor N: Graph -> cSet is exact.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:204",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:204"
    }
   ]
  },
  {
   "id": "5.26",
   "label": "Prop 5.26",
   "kind": "proposition",
   "statement": "N of the loop-graph square is isomorphic to the loop-space square of N G.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:481",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:481"
    }
   ]
  },
  {
   "id": "5.27",
   "label": "Thm 5.27",
   "kind": "theorem",
   "statement": "The loop-graph functor on pointed graphs is exact.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:543",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:543"
    }
   ]
  },
  {
   "id": "5.28",
   "label": "Lem 5.28",
   "kind": "lemma",
   "statement": "N_m and N are lax monoidal functors.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:562",
   "evidence": [
    {
     "text": "Mathlib has LaxMonoidal but no graph nerve functor",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Monoidal/Functor.lean#L68"
    }
   ]
  },
  {
   "id": "5.30",
   "label": "Cor 5.30",
   "kind": "corollary",
   "statement": "The nerve functor preserves homotopy equivalences.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:604",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:604"
    }
   ]
  },
  {
   "id": "5.31",
   "label": "Def 5.31",
   "kind": "definition",
   "statement": "Enriched category over a monoidal category.",
   "status": "A",
   "proved_in_paper": true,
   "statable": "now",
   "source": "5-consequences.tex:610",
   "evidence": [
    {
     "text": "Mathlib EnrichedCategory",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Enriched/Basic.lean#L62"
    }
   ]
  },
  {
   "id": "5.33",
   "label": "Def 5.33",
   "kind": "definition",
   "statement": "The graph category is enriched over itself via the internal hom graph.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "after definitions",
   "source": "5-consequences.tex:625",
   "evidence": [
    {
     "text": "Graph category absent; Mathlib has enriched categories and closed monoidal categories",
     "ref": "https://github.com/leanprover-community/mathlib4/blob/a9579791846fd8b9cadd516216c2092eeda99397/Mathlib/CategoryTheory/Enriched/Basic.lean#L62"
    }
   ]
  },
  {
   "id": "5.35",
   "label": "Def 5.35",
   "kind": "definition",
   "statement": "A cubically enriched category is locally Kan if all morphism cubical sets are Kan complexes.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:642",
   "evidence": [
    {
     "text": "Not found in checkouts; requires cubical Kan complexes",
     "ref": "5-consequences.tex:642"
    }
   ]
  },
  {
   "id": "5.36",
   "label": "Thm 5.36",
   "kind": "theorem",
   "statement": "The cubically enriched category of graphs is locally Kan.",
   "status": "E",
   "proved_in_paper": true,
   "statable": "needs a theory",
   "source": "5-consequences.tex:646",
   "evidence": [
    {
     "text": "Not found in checkouts (search log §7)",
     "ref": "5-consequences.tex:646"
    }
   ]
  }
 ],
 "edges": [
  {
   "from": "1.2",
   "to": "1.1"
  },
  {
   "from": "1.4",
   "to": "1.1"
  },
  {
   "from": "1.6",
   "to": "1.1"
  },
  {
   "from": "1.6",
   "to": "1.2"
  },
  {
   "from": "1.7",
   "to": "1.6"
  },
  {
   "from": "1.8",
   "to": "1.1"
  },
  {
   "from": "1.8",
   "to": "1.2"
  },
  {
   "from": "1.8",
   "to": "1.4"
  },
  {
   "from": "1.9",
   "to": "1.8"
  },
  {
   "from": "1.10",
   "to": "1.4"
  },
  {
   "from": "1.10",
   "to": "1.8"
  },
  {
   "from": "1.11",
   "to": "1.10"
  },
  {
   "from": "1.12",
   "to": "1.1"
  },
  {
   "from": "1.13",
   "to": "1.4"
  },
  {
   "from": "1.13",
   "to": "1.12"
  },
  {
   "from": "1.15",
   "to": "1.13"
  },
  {
   "from": "1.16",
   "to": "1.4"
  },
  {
   "from": "1.16",
   "to": "1.8"
  },
  {
   "from": "1.17",
   "to": "1.16"
  },
  {
   "from": "1.18",
   "to": "1.16"
  },
  {
   "from": "1.18",
   "to": "1.17"
  },
  {
   "from": "1.19",
   "to": "1.8"
  },
  {
   "from": "1.19",
   "to": "1.16"
  },
  {
   "from": "1.20",
   "to": "1.19"
  },
  {
   "from": "1.21",
   "to": "1.19"
  },
  {
   "from": "1.22",
   "to": "1.21"
  },
  {
   "from": "1.23",
   "to": "1.21"
  },
  {
   "from": "1.24",
   "to": "1.18"
  },
  {
   "from": "1.24",
   "to": "1.23"
  },
  {
   "from": "2.3",
   "to": "2.1"
  },
  {
   "from": "2.4",
   "to": "2.1"
  },
  {
   "from": "2.4",
   "to": "2.3"
  },
  {
   "from": "2.5",
   "to": "2.1"
  },
  {
   "from": "2.7",
   "to": "2.5"
  },
  {
   "from": "2.7",
   "to": "2.6"
  },
  {
   "from": "2.8",
   "to": "2.6"
  },
  {
   "from": "2.9",
   "to": "2.6"
  },
  {
   "from": "2.10",
   "to": "2.3"
  },
  {
   "from": "2.10",
   "to": "2.5"
  },
  {
   "from": "2.10",
   "to": "2.6"
  },
  {
   "from": "2.10",
   "to": "2.9"
  },
  {
   "from": "2.12",
   "to": "2.11"
  },
  {
   "from": "2.13",
   "to": "2.11"
  },
  {
   "from": "2.13",
   "to": "2.12"
  },
  {
   "from": "2.14",
   "to": "2.1"
  },
  {
   "from": "2.14",
   "to": "2.12"
  },
  {
   "from": "2.15",
   "to": "2.3"
  },
  {
   "from": "2.15",
   "to": "2.14"
  },
  {
   "from": "2.16",
   "to": "2.3"
  },
  {
   "from": "2.16",
   "to": "2.5"
  },
  {
   "from": "2.16",
   "to": "2.14"
  },
  {
   "from": "2.17",
   "to": "2.14"
  },
  {
   "from": "2.17",
   "to": "2.5"
  },
  {
   "from": "2.18",
   "to": "2.1"
  },
  {
   "from": "2.19",
   "to": "2.1"
  },
  {
   "from": "2.19",
   "to": "2.18"
  },
  {
   "from": "2.20",
   "to": "2.3"
  },
  {
   "from": "2.20",
   "to": "2.19"
  },
  {
   "from": "2.21",
   "to": "2.1"
  },
  {
   "from": "2.21",
   "to": "2.3"
  },
  {
   "from": "2.21",
   "to": "2.20"
  },
  {
   "from": "2.22",
   "to": "2.1"
  },
  {
   "from": "2.23",
   "to": "2.21"
  },
  {
   "from": "2.23",
   "to": "2.22"
  },
  {
   "from": "2.24",
   "to": "2.1"
  },
  {
   "from": "2.24",
   "to": "2.3"
  },
  {
   "from": "2.25",
   "to": "2.21"
  },
  {
   "from": "2.25",
   "to": "2.24"
  },
  {
   "from": "2.26",
   "to": "2.1"
  },
  {
   "from": "2.26",
   "to": "2.21"
  },
  {
   "from": "2.27",
   "to": "2.24"
  },
  {
   "from": "2.27",
   "to": "2.6"
  },
  {
   "from": "3.1",
   "to": "1.4"
  },
  {
   "from": "3.1",
   "to": "1.8"
  },
  {
   "from": "3.1",
   "to": "2.1"
  },
  {
   "from": "3.5",
   "to": "3.1"
  },
  {
   "from": "3.5",
   "to": "1.4"
  },
  {
   "from": "3.6",
   "to": "3.1"
  },
  {
   "from": "3.6",
   "to": "2.1"
  },
  {
   "from": "3.7",
   "to": "3.1"
  },
  {
   "from": "3.7",
   "to": "1.8"
  },
  {
   "from": "3.8",
   "to": "3.1"
  },
  {
   "from": "3.8",
   "to": "1.1"
  },
  {
   "from": "3.8",
   "to": "2.1"
  },
  {
   "from": "3.9",
   "to": "3.1"
  },
  {
   "from": "3.10",
   "to": "3.1"
  },
  {
   "from": "3.10",
   "to": "3.7"
  },
  {
   "from": "3.10",
   "to": "1.19"
  },
  {
   "from": "3.11",
   "to": "1.18"
  },
  {
   "from": "3.11",
   "to": "3.1"
  },
  {
   "from": "3.12",
   "to": "3.1"
  },
  {
   "from": "3.12",
   "to": "1.1"
  },
  {
   "from": "3.13",
   "to": "3.1"
  },
  {
   "from": "3.13",
   "to": "1.1"
  },
  {
   "from": "4.1",
   "to": "4.5"
  },
  {
   "from": "4.1",
   "to": "4.13"
  },
  {
   "from": "4.4",
   "to": "3.1"
  },
  {
   "from": "4.4",
   "to": "1.4"
  },
  {
   "from": "4.4",
   "to": "1.8"
  },
  {
   "from": "4.4",
   "to": "2.1"
  },
  {
   "from": "4.5",
   "to": "3.5"
  },
  {
   "from": "4.5",
   "to": "2.3"
  },
  {
   "from": "4.5",
   "to": "4.4"
  },
  {
   "from": "4.6",
   "to": "1.18"
  },
  {
   "from": "4.6",
   "to": "2.21"
  },
  {
   "from": "4.6",
   "to": "3.11"
  },
  {
   "from": "4.6",
   "to": "4.1"
  },
  {
   "from": "4.8",
   "to": "3.1"
  },
  {
   "from": "4.8",
   "to": "1.4"
  },
  {
   "from": "4.9",
   "to": "3.1"
  },
  {
   "from": "4.9",
   "to": "1.4"
  },
  {
   "from": "4.10",
   "to": "3.1"
  },
  {
   "from": "4.10",
   "to": "1.4"
  },
  {
   "from": "4.10",
   "to": "2.11"
  },
  {
   "from": "4.10",
   "to": "2.14"
  },
  {
   "from": "4.11",
   "to": "3.1"
  },
  {
   "from": "4.11",
   "to": "1.4"
  },
  {
   "from": "4.11",
   "to": "2.11"
  },
  {
   "from": "4.11",
   "to": "2.14"
  },
  {
   "from": "4.12",
   "to": "4.8"
  },
  {
   "from": "4.12",
   "to": "4.9"
  },
  {
   "from": "4.12",
   "to": "4.10"
  },
  {
   "from": "4.12",
   "to": "4.11"
  },
  {
   "from": "4.12",
   "to": "2.14"
  },
  {
   "from": "4.13",
   "to": "3.5"
  },
  {
   "from": "4.13",
   "to": "4.12"
  },
  {
   "from": "5.1",
   "to": "4.6"
  },
  {
   "from": "5.1",
   "to": "2.26"
  },
  {
   "from": "5.1",
   "to": "4.1"
  },
  {
   "from": "5.1",
   "to": "2.17"
  },
  {
   "from": "5.2",
   "to": "2.1"
  },
  {
   "from": "5.3",
   "to": "5.2"
  },
  {
   "from": "5.3",
   "to": "1.1"
  },
  {
   "from": "5.3",
   "to": "3.1"
  },
  {
   "from": "5.4",
   "to": "5.2"
  },
  {
   "from": "5.4",
   "to": "2.5"
  },
  {
   "from": "5.5",
   "to": "5.4"
  },
  {
   "from": "5.5",
   "to": "4.1"
  },
  {
   "from": "5.5",
   "to": "3.1"
  },
  {
   "from": "5.6",
   "to": "5.2"
  },
  {
   "from": "5.6",
   "to": "2.21"
  },
  {
   "from": "5.6",
   "to": "2.3"
  },
  {
   "from": "5.7",
   "to": "4.6"
  },
  {
   "from": "5.7",
   "to": "5.6"
  },
  {
   "from": "5.7",
   "to": "5.5"
  },
  {
   "from": "5.7",
   "to": "5.3"
  },
  {
   "from": "5.8",
   "to": "5.7"
  },
  {
   "from": "5.8",
   "to": "5.6"
  },
  {
   "from": "5.9",
   "to": "2.6"
  },
  {
   "from": "5.9",
   "to": "2.10"
  },
  {
   "from": "5.9",
   "to": "4.1"
  },
  {
   "from": "5.9",
   "to": "5.10"
  },
  {
   "from": "5.9",
   "to": "5.13"
  },
  {
   "from": "5.10",
   "to": "3.7"
  },
  {
   "from": "5.10",
   "to": "4.1"
  },
  {
   "from": "5.11",
   "to": "2.3"
  },
  {
   "from": "5.11",
   "to": "3.1"
  },
  {
   "from": "5.11",
   "to": "4.1"
  },
  {
   "from": "5.12",
   "to": "4.6"
  },
  {
   "from": "5.12",
   "to": "2.5"
  },
  {
   "from": "5.13",
   "to": "3.8"
  },
  {
   "from": "5.13",
   "to": "5.11"
  },
  {
   "from": "5.13",
   "to": "5.12"
  },
  {
   "from": "5.26",
   "to": "1.21"
  },
  {
   "from": "5.26",
   "to": "2.24"
  },
  {
   "from": "5.26",
   "to": "3.10"
  },
  {
   "from": "5.27",
   "to": "5.13"
  },
  {
   "from": "5.27",
   "to": "2.27"
  },
  {
   "from": "5.27",
   "to": "5.26"
  },
  {
   "from": "5.27",
   "to": "3.13"
  },
  {
   "from": "5.28",
   "to": "3.6"
  },
  {
   "from": "5.28",
   "to": "3.1"
  },
  {
   "from": "5.28",
   "to": "1.9"
  },
  {
   "from": "5.30",
   "to": "5.28"
  },
  {
   "from": "5.33",
   "to": "1.9"
  },
  {
   "from": "5.35",
   "to": "2.1"
  },
  {
   "from": "5.35",
   "to": "2.3"
  },
  {
   "from": "5.36",
   "to": "5.28"
  },
  {
   "from": "5.36",
   "to": "5.33"
  },
  {
   "from": "5.36",
   "to": "5.35"
  },
  {
   "from": "5.36",
   "to": "4.1"
  }
 ]
}
```
