---
title: "Plane Keller maps whose first coordinate is a field generator"
author: "Daniil Kiselev"
date: "Version 2, 7 December 2026. Unreviewed manuscript: a claimed proof, not yet read by a specialist"
---

| Status (7 December 2026) | |
|---|---|
| **Main statement** | Theorem 1.1: $k$ algebraically closed of characteristic $0$; $(F,G)$ a Keller pair in $k[x,y]$; $F$ a field generator. Then $(F,G)$ is an automorphism. |
| **Hand proof** | Sections 2 to 9 (elementary: valuation rings of $k(x,y)$, one chart per valuation, polynomial identities). Section 10 outlines a second proof over $\mathbb C$, conditional on Chau's theorem (Theorem 10.1, whose printed proofs leave steps to the reader), with full details in the unpublished [v1], refereed by AI agents only; it shares Section 9 and the one-pole case (Theorem 5.1) with the main proof. |
| **Machine-checked** | The statement of Theorem 1.1, as a Lean 4 theorem `RationalFibre.ThreeP.keller_fieldGenerator_isAut` (Mathlib), with only the standard axioms. The formal proof follows Sections 2 to 9 with the departures listed in Remarks 7.3 and 8.8. Section 11. |
| **Checked by whom** | AI agents only. The hand proofs from which Sections 2–9 were written (Theorem IC, Theorem 1P, Theorem 2L, the chart lemmas, Lemma PR, Lemma PP, Theorem 3P$'$) were each read by one AI referee (verdicts 'holds' or 'holds with corrections', corrections incorporated). The text of this manuscript was then read by one further AI referee. Several arguments appear here in hand form for the first time: Lemma 4.3 and Theorem 4.4 (previously only in Lean), the proof of Lemma 8.1 as written, Steps 0 and 2–4 of Theorem 8.3 in the form given, and the bound in Lemma 5.4; these have been read by that one referee only. The Lean files of Theorem IC, Theorem 1P and Theorem 2L were rebuilt by AI referees; those of Lemma PR and of the chart and path lemmas were compiled and audited at that stage, and rebuilt from source only in the final rebuild of all 72 modules (see **Not checked**). The Lean assembly and the Lean proof of Theorem 3P$'$ were checked by two further AI referees (statement fidelity, step-by-step map to the hand proof, axiom audit). |
| **Not checked** | No specialist and no human mathematician has read any part of the proof. The Lean files of the chart and path lemmas (`Chart/*`, `Path/*`) and of Lemma PR were compiled and audited but not read line by line by a referee. **Rebuilt and replayed:** on 7 December 2026 an AI referee that had not written the proof rebuilt all 72 modules of the import closure from source (every module exit 0; the fresh build outputs are byte-identical to the working ones), confirmed that the final theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and replayed all 72 modules through the kernel checker `leanchecker` (non-fresh mode) without error. Mathlib and the toolchain were used as built and were not replayed; no second kernel was run. Mathlib and the Lean toolchain are trusted. |
| **Prior art** | The statement is recorded as open by Chau (arXiv:0804.3172v3, 2010, §5). Two printed sources call it known, citing a replaced preprint and a conjecture (Section 1.2). Special cases are in print. We found no proof of the general statement that we could check; several sources were not opened (Section 1.3). We do not claim priority. |

## Abstract

Let $k$ be an algebraically closed field of characteristic $0$ and let $F,G\in k[x,y]$ have Jacobian determinant $F_xG_y-F_yG_x$ equal to a nonzero constant. Suppose that $F$ is a field generator: $k(F,t)=k(x,y)$ for some $t\in k(x,y)$; over such $k$ this is the same as asking that the generic fibre of $F$ be a rational curve. We give a proof that $(F,G)$ is then a polynomial automorphism of the plane. No hypothesis is made on $G$ or on the fibres of $F$. The proof is elementary. Write $K=k(F)$, so that $k(x,y)=K(t)$. A short local computation in a chart attached to each valuation ring at which $G$ has a pole shows that every such pole is a $K$-rational point of the $t$-line (Lemma PR). After a Möbius change of $t$ over $K$, either $G$ is a polynomial in $t$, or $G$ is a Laurent polynomial in $t$ with poles at $0$ and $\infty$, or $G$ has poles at $t=0,1,\infty$. The first case gives an automorphism (Theorem 1P), the second is impossible (Theorem 2L), and in the third $\deg F$ divides $\deg G$ (Theorem 3P$'$). The classical shear descent $G\mapsto G-cF^k$ finishes the proof. Theorem 3P$'$ is proved by following, for each of the three poles, a path of monomial valuations from the degree valuation to the pole, and comparing at the Gauss point of $t$ the residues read along two of these paths. Theorem 1.1 has been proved in Lean 4 with Mathlib along the same route, with the departures listed in Remarks 7.3 and 8.8. The hand proof has been read by AI agents only; the Lean proof has been checked by the Lean kernel. The statement has been listed as open (Chau, arXiv 2010), earlier claimed proofs were withdrawn or replaced, and we do not claim priority; the present proof should be read as a claim until a specialist has read it. Section 10 outlines, as a second and conditional proof, the route of the first version of this manuscript through Chau's theorem on the non-proper value set.

## 1. Introduction

### 1.1 Statement

Throughout, $k$ is an algebraically closed field of characteristic $0$, $R=k[x,y]$, $L=k(x,y)$, and for $P,Q\in R$
$$J(P,Q)=P_xQ_y-P_yQ_x .$$
A *Keller pair* is a pair $(F,G)$ of elements of $R$ with $J(F,G)\in k^\times$. The pair is an *automorphism* if the $k$-algebra map $k[u,v]\to R$, $u\mapsto F$, $v\mapsto G$, is bijective, that is, if $k[F,G]=R$. We write $K=k(F)\subset L$ and call $F$ a *field generator* if $L=K(t)$ for some $t\in L$ (equivalently $k(F,t)=L$).

**Theorem 1.1.** *Let $(F,G)$ be a Keller pair over an algebraically closed field $k$ of characteristic $0$. If $F$ is a field generator, then $(F,G)$ is an automorphism; in particular $F$ is a coordinate of $k[x,y]$.*

**Corollary 1.2.** *If a Keller pair over $k$ is not an automorphism, then neither coordinate is a field generator.* (Apply Theorem 1.1 to $(F,G)$ and to $(G,F)$, which is again a Keller pair.)

*Remark 1.3 (field generators and rational fibres).* This remark is for orientation and is not used in the proof. Over $k$ algebraically closed of characteristic $0$, a polynomial $F$ is a field generator if and only if, for all but finitely many $\lambda\in k$, the curve $F=\lambda$ is irreducible and rational; see Cassou-Noguès and Daigle [CND19, Definition 1.1 and Remark 1.4] (read on ar5iv by a literature-scout agent; the statement is quoted from its report). For a Keller pair one can also see it as follows. The field $K$ is algebraically closed in $L$ [v1, Lemma 2.1], so $L$ is the function field of a smooth projective geometrically integral curve $X_\eta$ over $K$, the generic fibre of $F$. If $L=K(t)$ then $X_\eta\cong\mathbb P^1_K$. Conversely, if $X_\eta$ has genus $0$, it has a $K$-rational point by Tsen's theorem ($K=k(F)$ is a $C_1$ field, [Stacks, Tag 03RD]; tag not opened by us), hence $X_\eta\cong\mathbb P^1_K$ and $L=K(t)$. So the hypothesis of Theorem 1.1 is the hypothesis "the generic fibre of $F$ has genus $0$" of the first version of this manuscript [v1] and of the literature [Cha10]. The formal statement in Section 11 uses the field-generator form.

### 1.2 What is in print

The statement of Theorem 1.1 with $k=\mathbb C$ is recorded as an open question by Nguyen Van Chau in the third arXiv version of arXiv:0804.3172 [Cha10, Section 5] (dated 23 May 2010): it "remains open" whether a Keller map with a rational component is invertible. The published paper [Cha14] (Vietnam J. Math. 42 (2014), 401–406) has a different title, "Jacobian pairs of two rational polynomials are automorphisms", and a different reference list; we could not open it, so we do not know whether that sentence survives in print. Lê [Le07, §3.2, p. 299] states the general rational case as a conjecture and proves it for simple polynomials (this paper was read by a literature-scout agent, not by us).

*Two printed sources say the statement is known; both rest on sources that do not prove it.* D. Joe [Joe10, Theorem 6, p. 216] states that a Keller map has an inverse if one coordinate is a rational polynomial, citing the second arXiv version of arXiv:0804.3172 [ChaV2]. That version was replaced by version 3 [Cha10], which proves only the case in which both coordinates are rational, and whose acknowledgement says that the earlier versions contained serious mistakes, pointed out by P. Cassou-Noguès. Sigray's thesis [Sig08] attributes the rational case to Lê [Le07], where (as said above) it is stated as a conjecture. We record these two attributions because a reader may meet them; we did not find a proof behind either.

The following special cases are proved in the literature.

| Source | Hypotheses besides the Keller condition | Field | Opened by us? |
|---|---|---|---|
| Razar 1979 [Raz79, Theorem 3(b), pp. 103–104] | for some $a\in k$, every curve $F+aG+b=0$ ($b\in k$) is irreducible, and this pencil has genus $0$; with $a=0$: $F$ rational with all fibres irreducible. The irreducibility enters through [Raz79, Lemma 5] ($K[x,y]^\times=K^\times$ iff every $F-c$ is irreducible) | alg. closed, char. $0$ | yes (read in full) |
| Heitmann 1990 [Hei90, Theorem 2.5], corrected in [Hei93] | [Hei90] states the equivalence of the Jacobian conjecture with \"if $dy/F_x$ is exact, the generic fibre has genus $0$\" without an irreducibility hypothesis, and disposes of reducible fibres as \"vacuous\". The corrigendum [Hei93] restricts Theorem 2.5 to $F$ with every $F-\gamma$ irreducible, withdraws the reducible case, and says of it that it \"may very well be true, I do not know how to show it\" | $\mathbb C$ | [Hei93] in full; [Hei90] from a text extract (see §1.3) |
| Lê–Weber 1995 [LW95] | $F$ rational with irreducible fibres (zbMATH review) | $\mathbb C$ | no |
| Lê 2008 [Le08, Theorem 3.2, Corollary 3.8] | $F$ rational and *simple* (every dicritical of the pencil at infinity has degree one) | $\mathbb C$ | by the scout |
| Chau 2008 [Cha08, Theorem 2] | $F$ simple, any genus | $\mathbb C$ | yes |
| Chau 1999 [Cha99, Theorem 4.6] | some fibre of a coordinate has at most two punctures, or the generic fibre of a coordinate has at most three punctures; any genus | $\mathbb C$ | yes |
| Chau 2010 [Cha10, Theorem 2]; published as [Cha14] | $F$ and $G$ both rational | $\mathbb C$ | arXiv v3 yes; published text no |

Friedland [Fri99, Theorem 2.11, p. 231; Corollary 5.2, p. 242] needs all fibres irreducible. Kaliman [Kal93] reduces the plane Jacobian conjecture to the case where every fibre of the first coordinate is irreducible, but the reduction composes with an automorphism of the target and so does not preserve rationality of $F$ (Friedland's restatement [Fri99, p. 242]; [Kal93] not opened). Némethi–Sigray [NS02] verify the conjecture for maps whose generic fibre "is either rational or elliptic" according to the zbMATH summary, which states no irreducibility hypothesis; Sigray's thesis describes the paper as the $n$-variable form of the irreducible-fibre result. We have not opened [NS02], and we flag the exact hypotheses of [NS02] as unresolved. Lê–Weber [LW94] (read in full) does not mention the rational case: its results concern locally trivial fibrations and dicritical components. In each result that we could check, either all fibres of $F$ are irreducible, or $F$ is simple, or both coordinates are rational, or the number of punctures is small. Theorem 1.1 has none of these hypotheses.

*Withdrawn and replaced attempts.* Three public preprints claiming at least the statement of Theorem 1.1 were withdrawn: Chau, arXiv:0801.4138 (2008; withdrawn "due to a crucial error in the last lines in the proof of Lemma 3.3"); Assi, arXiv:1807.03991 (2018; withdrawn in 2019 "due to an incomplete argument in the main result (page 4)"); and Joe, arXiv:1306.3314 (2013; a stronger claim, which would give the whole plane Jacobian conjecture; withdrawn "due to a crucial error in the proposition 1"). In addition, versions 1 and 2 of arXiv:0804.3172 [ChaV1, ChaV2] claimed the statement and were not withdrawn but replaced by version 3 [Cha10]. Section 9 of [v1] describes these attempts and where the present argument differs from them.

*The shape of the reduction was announced by Chau.* [Cha10, Section 5] asserts, without proof, that a counterexample would have exactly two polar branches and $\deg F\nmid\deg G$. In the language of this paper, a counterexample with $\deg F\nmid\deg G$ cannot have three poles (Theorem 3P$'$), and two rational poles is the Laurent case, which Theorem 2L excludes. So the reduction used here (to one, two or three rational poles, with the two-pole case as the remaining configuration) was announced by Chau; to our knowledge he did not publish a proof of it, and the exclusion of the two-pole configuration is not in [Cha10].

*Ingredients that are in print.* The number $s$ of poles of $G$ on the generic fibre of $F$ is Chau's $\#\mathrm{Pol}(f,F)$ [Cha99, Corollary 3.7], and [Cha99, Theorem A] shows that the plane Jacobian conjecture is equivalent to "$s=1$ for every Keller pair". The statement of Lemma PR (every pole of $G$ is $K$-rational) is known over $\mathbb C$: it follows from Chau's theorem on the non-proper value set [Cha99, Theorem 3.6(iii), Corollary 3.7], [Cha10, Theorem 4]. Heitmann [Hei90, proof of Theorem 2.5] asserts, for a pair with $J(F,G)=1$ over $\mathbb C$, that each pole of $G$ on the generic fibre of $F$ \"must be a rational point\" of that curve, citing his Theorem 2.19, which is stated and proved under the hypothesis that $(F,G)$ is a minimal counterexample; this is an antecedent of Lemma 4.1 (see Remark 4.1A), although the residue-field statement it needs could not be located in [Hei90, Theorem 2.19] in the text extract we read. Section 3 of [Hei90] (\"An example\") is a heuristic search for a counterexample of genus one with three poles of $dy/F_x$; Heitmann reports that the search failed and that this does not rule out other counterexamples. It contains no statement that three poles force $\deg F\mid\deg G$, and no genus-$0$ result. Version 2 of arXiv:0804.3172 [ChaV2, Lemma 4.7] contains a statement of the same logical shape as Theorem 3P$'$ (if $\deg F\nmid\deg G$ there are at most two "sections"); version 3 does not keep it. Heitmann [Hei90, Theorem 2.19(3)] shows, for a minimal counterexample over $\mathbb C$, that at a suitable valuation the leading form of $F$ is $z^rw^c\Theta(z^aw^b)$ and that $a$ divides $p$ or $q$, where $p/q=\deg F/\deg G$ in lowest terms; he uses it to prove $\gcd(\deg F,\deg G)\ge16$ [Hei90, Theorem 2.23]. It is a divisibility statement of a different kind from Theorem 3P$'$. Shear descent and the top-form lemma (Lemma 9.1) are classical. The polynomial parametrisation behind Theorem IC is due to Jelonek and Lasoń [JL, Theorem 3.2] in the analytic setting.

*Formalisations.* We found no formalisation of the rational-fibre case. Other plane special cases have Lean formalisations: the repository `github.com/alok/jacobian-two` (README read, source not inspected) treats cases in which one coordinate has low degree in $y$. So the Lean proof described in Section 11 is, as far as we found, the first formalisation of the rational-fibre case, not of every plane case.

### 1.3 What is claimed, and how far the search went

We do not claim priority. We claim only that we found no proof of Theorem 1.1 in the literature that we could check, that two printed attributions of the statement ([Joe10], [Sig08]) trace back to a replaced preprint and to a conjecture, and that the proof below has not yet been read by a specialist. Several relevant sources could not be opened (list below); a specialist should check at least the published text [Cha14], [NS02], [Kal93] and the residue-field step behind [Hei90, Theorem 2.19] in the printed paper before any claim about the literature is made. The search was made by two independent literature-scout agents (7 December 2026), followed by a reading at source of Razar, Heitmann and Lê–Weber by a third agent, and covered a local library of cached papers, web and arXiv searches (2009–2026), the zbMATH API for Kaliman, Razar, Heitmann, Lê–Weber and Némethi–Sigray, and the OpenAlex lists of works citing [Raz79], [Cha14], [Le08], [Kal93], [NS02] and [Fri99] (none claims the case of one rational coordinate). MathSciNet was not searched.

*Opened and compared with the use made of them here* (by the AI agents that prepared this or the previous version, by the literature scouts, or by a separate AI citation checker; no human has repeated the comparison): [Cha99] (Theorems A, 3.6, 4.4, 4.6, Corollary 3.7); [Cha04]; [Cha08]; [Cha10] (arXiv:0804.3172v3, in full) and the replaced versions [ChaV1, ChaV2]; [Joe10]; [Le07] and [Le08] (by the second scout, in full); [Sig08] (thesis and summary, by the second scout); [Raz79] (in full, from an obtained copy; Theorem 3 needs irreducible fibres); [Hei93] (in full); [Hei90] (from a text extract: the introduction, the definitions of Section 1 used later, all of Section 2 through Theorem 2.23 with Theorem 2.25 and Corollary 2.26, and Section 3; not read: the proofs of Propositions 1.3–1.11; formulas in the extract are partly garbled); [Ass18]; [LW94] (in full); [Fri99]; [NN98]; [Jel93]; [JL]; [GR58]; [Hat, Prop. 2B.1]; [Mat86, Theorems 9.1, 9.2, 10.2, 10.3] and [Har77, Theorem I.1.3A] (obtained copies, checked for this version); [CND19, Definition 1.1, Remark 1.4].

*Not opened:* Kaliman [Kal93]; the published text of Chau's paper [Cha14]; Némethi–Sigray [NS02] (zbMATH summary only; hypotheses unresolved, see above); Lê–Weber [LW95] (zbMATH review only); [EGA IV]; [Stacks, Tag 03RD].

### 1.4 Plan of the proof

Fix a Keller pair $(F,G)$ and a generator $t$, $L=K(t)$. A *pole place* of $G$ is a valuation ring $V$ of $L$ with $K\subset V$ and $G\notin V$.

1. *Poles are rational* (Lemma PR, Section 7). At a pole place $V$ the residue field of $V$ is the image of $K$. Hence $t\equiv a\pmod{\mathfrak m_V}$ for some $a\in K$, or $t\notin V$.
2. *Trichotomy* (Theorem 4.4). By step 1 and a Möbius change of $t$ over $K$, one of the following holds: $G\in K[t]$ for some generator $t$ (*polynomial form*); $G\,t^n=p(t)$ for some generator $t$, $n\ge1$ and $p\in K[X]$ with $n<\deg p$, $p(0)\ne0$ (*Laurent form*); or $G$ has pole places at $t=0$, $t=1$ and $t=\infty$ for some generator $t$ (*three poles*).
3. *Polynomial form gives an automorphism* (Theorem 1P, Section 5).
4. *Laurent form is impossible* (Theorem 2L, Section 6; this does not even need $t$ to be a generator).
5. *Three poles force $\deg F\mid\deg G$* (Theorem 3P$'$, Section 8).
6. *Shear descent* (Section 9): replacing $G$ by $G-cF^k$ keeps all hypotheses, and when $\deg F\mid\deg G$ some such replacement lowers $\deg G$.

The tools are common to all steps and are collected in Sections 2 and 3: valuation rings of $L$ attached to prime factors of $F-c$ ("vertical places"), a theorem on residues at non-plane valuation rings (Theorem IC), root lifting over valuation rings of an algebraically closed field, and a chart attached to a single valuation ring together with a path of monomial valuations leading to it (Lemma C and Lemmas L2, L3). The Jacobian condition enters in a small number of polynomial identities: the divisibility facts of Lemma 2.3, the Keller identities of Sections 5 and 6, the two-form identity in the chart (Section 7), and the identity along the path (Lemma L3). Nothing in Sections 2 to 9 uses topology, resolution of singularities, Puiseux series, the non-proper value set, or Chau's theorem.

Section 10 outlines the route of [v1] over $\mathbb C$, conditional on Chau's theorem on the non-proper value set, with full details in the unpublished [v1]: pole sections of the normalised target, a logarithmic two-form for two poles, and a topological separation lemma for three poles. Section 11 describes the formalisation, Section 12 lists open questions, among them the case of genus one.

## 2. Set-up: Keller pairs, vertical places, residues

### 2.1 Conventions and standard facts

$k$, $R$, $L$, $J$ are as in Section 1.1; $\deg$ is the total degree and $P_+$ the homogeneous part of top degree of $P\in R$. For a Keller pair $(F,G)$ we write $j_0=J(F,G)\in k^\times$, $u=F$, $K=k(F)$ and $\beta=\deg G/\deg F$.

A *valuation ring* of a field $E$ is a subring $V\subsetneq E$ such that $a\in V$ or $a^{-1}\in V$ for every $a\in E^\times$. We write $\mathfrak m_V$ for its maximal ideal, $\kappa_V=V/\mathfrak m_V$, $a\mapsto\bar a$ for the residue map and $v=v_V:E^\times\to\Gamma_V$ for the valuation, written additively ($v(a)\ge0\iff a\in V$). If $k\subset V$ then $k\cap\mathfrak m_V=0$ and $k\subset\kappa_V$. For fields $E\subset E'$, a valuation ring $V'$ of $E'$ *lies over* a valuation ring $V$ of $E$ if $V'\cap E=V$; then $\mathfrak m_{V'}\cap V=\mathfrak m_V$, $\kappa_V\subset\kappa_{V'}$, and $v_{V'}$ restricts to $v_V$. A valuation ring $V$ of $L$ is *plane* if $R\subset V$.

We use the following standard facts.

* **(S1)** [Mat86, Theorem 10.2] *Let $E$ be a field, $A\subset E$ a subring and $\mathfrak p$ a prime ideal of $A$. There is a valuation ring $V$ of $E$ with $A\subset V$ and $\mathfrak m_V\cap A=\mathfrak p$.* Two consequences. (S1a) If $E\subset E'$ are fields and $V$ is a valuation ring of $E$, there is a valuation ring $V'$ of $E'$ lying over $V$: apply (S1) to $A=V\subset E'$ and $\mathfrak p=\mathfrak m_V$; then $V'\cap E$ is a valuation ring of $E$ containing $V$ whose maximal ideal contains $\mathfrak m_V$, and it equals $V$ (if $a\in V'\cap E$, $a\notin V$, then $a^{-1}\in\mathfrak m_V\subset\mathfrak m_{V'}$, impossible). (S1b) If $A\subset E$ is a subring and $a\in A$ is not a unit of $A$, there is a valuation ring $V\supset A$ of $E$ with $a\in\mathfrak m_V$ (take for $\mathfrak p$ a maximal ideal of $A$ containing $a$).
* **(S2)** [Mat86, Theorem 10.3] *A valuation ring is integrally closed in its field.* (If $a\notin V$ satisfies $a^n+c_1a^{n-1}+\dots+c_n=0$ with $c_i\in V$, then $1=-(c_1a^{-1}+\dots+c_na^{-n})\in\mathfrak m_V$.)
* **(S3)** *Gauss's lemma for valuations.* For a valuation ring $V$ of $E$ and $h=\sum h_iT^i\in E[T]$, $h\neq0$, put $c(h)=\min_iv(h_i)$. Then $c(h_1h_2)=c(h_1)+c(h_2)$. (Divide $h_i$ by a coefficient of least value; the reductions of the normalised polynomials are nonzero in $\kappa_V[T]$, a domain.)
* **(S4)** [Mat86, Theorems 9.1 and 9.2] *The elements of a ring $B\supset A$ that are integral over $A$ form a subring; an element of a ring that is finitely generated as an $A$-module is integral over $A$. If $A$ is an integrally closed domain with fraction field $E$ and $a$ is algebraic over $E$ and integral over $A$, the minimal polynomial of $a$ over $E$ has coefficients in $A$.*
* **(S5)** *Hilbert's Nullstellensatz* [Har77, Theorem I.1.3A]. Consequence used: a nonzero finitely generated $k$-algebra $D$ has a $k$-algebra homomorphism $D\to k$. (Write $D=k[X_1,\dots,X_n]/\mathfrak a$ with $\mathfrak a\ne(1)$; by the Nullstellensatz the zero set of $\mathfrak a$ is not empty, and a point of it gives the homomorphism.)
* **(S6)** If $z,t\in L$ are algebraically independent over $k$, then $[L:k(z,t)]<\infty$ ($x$ and $y$ are algebraic over $k(z,t)$ because $L$ has transcendence degree $2$).
* **(S7)** For a field $\kappa$ of characteristic $0$, $f\in\kappa[X]$ nonzero and a root $\gamma$ of $f$ of multiplicity $n\ge1$, the multiplicity of $\gamma$ as a root of $f'$ is $n-1$. Units of $\kappa[X]$ are the nonzero constants; units of $R$ are $k^\times$.

### 2.2 Keller pairs

**Lemma 2.1.** *Let $(F,G)$ be a Keller pair. Then $F$ and $G$ are nonconstant and algebraically independent over $k$; $G$ is transcendental over $K$; and if $L=K(t)$ then $t$ is transcendental over $K$.*

*Proof.* $J(F,G)\ne0$ forces $F,G\notin k$. Let $a\in k[U,V]$ be a nonzero polynomial of least degree with $a(F,G)=0$. Differentiating, $a_U(F,G)F_x+a_V(F,G)G_x=0$ and $a_U(F,G)F_y+a_V(F,G)G_y=0$; the determinant of this system is $j_0\ne0$, so $a_U(F,G)=a_V(F,G)=0$, and by minimality $a_U=a_V=0$. In characteristic $0$ this makes $a$ a nonzero constant, which is absurd. So $F,G$ are algebraically independent; $G$ is transcendental over $k(F)$; and $L=K(t)$ has transcendence degree $1$ over $K$, so $t\notin\overline K$. $\square$

**Lemma 2.2 (rings of fractions).** For $(F,G)$ Keller put $\mathcal S=\{s(F):s\in k[X]\smallsetminus0\}$ and $A=\mathcal S^{-1}R=\{a/s(F)\}\subset L$. Then $K\subset A$, and for $f\in K[X]$ there are $q\in k[X]$ with $q(F)\ne0$ and $P_i\in k[X]$ with $q(F)f_i=P_i(F)$ for all coefficients $f_i$ of $f$. (Common denominator.) $\square$

**Lemma 2.3 (divisibility).** *Let $(F,G)$ be a Keller pair, $C\in R$ a non-unit, $c,\gamma\in k$.*

*(a) If $C\mid P$ and $C\mid Q$ then $C\mid J(P,Q)$.*
*(b) If $C\mid F-c$ then $C\nmid G-\gamma$.*
*(c) $C^2\nmid F-c$.*
*(d) If $C$ is prime and $C\mid F-c$, then $C\mid J(F,C)$.*
*(e) If $p\in R$ is prime, $h\in k[X]\smallsetminus0$, $P\in R$ and $p\mid h(P)$, then $p\mid P-c'$ for a root $c'$ of $h$. In particular, if $C$ is prime, $C\mid F-c$ and $h(c)\neq0$, then $C\nmid h(F)$.*
*(f) If every prime factor of $b\in R\smallsetminus0$ divides some $F-c$ ($c\in k$), then $b\mid s(F)$ for some $s\in k[X]\smallsetminus0$.*

*Proof.* (a) $J(CA,CB)=C\,[B\,J(A,C)+A\,J(C,B)+C\,J(A,B)]$. (b) Otherwise $C\mid J(F-c,G-\gamma)=j_0$ by (a). (c) If $F-c=C^2E$, then $J(F-c,G)=2CE\,J(C,G)+C^2J(E,G)$ is divisible by $C$ and equals $j_0$. (d) Write $F-c=CE$; then $0=J(F,F-c)=J(F,C)E+C\,J(F,E)$, and $C\nmid E$ by (c), so $C\mid J(F,C)$. (e) $h=\mathrm{lc}(h)\prod(X-c_i)$ over $k$, so $h(P)=\mathrm{lc}(h)\prod(P-c_i)$ and the prime $p$ divides one factor. If $C\mid F-c$ and $C\mid F-c'$ with $c'\ne c$, then $C\mid c-c'\in k^\times$. (f) If $p$ is a prime factor of $b$ of multiplicity $e$ and $p\mid F-c_p$, then $p^e\mid(F-c_p)^e$; take $s=\prod_p(X-c_p)^{e_p}$. $\square$

### 2.3 Vertical places

For a prime element $C$ of $R$ put
$$V_C=\{a/b:\ a,b\in R,\ C\nmid b\}\subset L .$$

**Lemma 2.4.** *Let $(F,G)$ be a Keller pair, $c\in k$, $C$ a prime factor of $F-c$, and $\pi=F-c$.*

*(i) $V_C$ is a valuation ring of $L$ containing $R$, with $\mathfrak m_{V_C}=\{a/b: C\mid a,\ C\nmid b\}$.*
*(ii) Every $z\in L^\times$ is $z=\pi^m\tau$ with $m\in\mathbb Z$ and $\tau\in V_C^\times$; so $\mathfrak m_{V_C}=\pi V_C$ and $V_C$ is a discrete valuation ring with uniformiser $\pi$.*
*(iii) $V_C\cap K=O_c:=k[F]_{(F-c)}$: for $z=p_1(F)/q_1(F)$ write $p_1=(X-c)^{a}p_0$, $q_1=(X-c)^{b}q_0$ with $p_0(c)q_0(c)\ne0$; then $z=\pi^{a-b}\cdot(\text{unit of }V_C)$. In particular $V_C\cap K$ depends only on $c$, and every $z\in V_C\cap K$ is congruent modulo $\mathfrak m_{V_C}$ to an element of $k$ (namely $0$ if $a>b$ and $p_0(c)/q_0(c)$ if $a=b$).*
*(iv) $G\in V_C$, and $G-\gamma\notin\mathfrak m_{V_C}$ for every $\gamma\in k$.*
*(v) If $C_1,C_2$ are non-associated primes, then $V_{C_1}\neq V_{C_2}$.*

*Proof.* (i) $R$ is factorial; write $z\in L^\times$ in lowest terms $a/b$; then $C\nmid b$ or $C\nmid a$, so $z\in V_C$ or $z^{-1}\in V_C$. Sums and products stay in $V_C$ because $C$ is prime. (ii) Pull the $C$-parts out of numerator and denominator, $z=C^{m}\tau'$ with $\tau'\in V_C^\times$, and replace $C$ by $\pi/E$, where $F-c=CE$ and $C\nmid E$ (Lemma 2.3(c)), so $E\in V_C^\times$. (iii) By Lemma 2.3(e), $p_0(F),q_0(F)$ are not divisible by $C$, hence are units of $V_C$. If $a=b$, the numerator of $z-p_0(c)/q_0(c)$, namely $q_0(c)p_0(F)-p_0(c)q_0(F)$, vanishes at $F=c$ and so is divisible by $F-c$. (iv) $G\in R\subset V_C$, and $C\nmid G-\gamma$ by Lemma 2.3(b). (v) $C_2$ is a unit of $V_{C_1}$ and lies in $\mathfrak m_{V_{C_2}}$. $\square$

### 2.4 Valuation rings of an algebraically closed field

In this subsection $\Omega$ is an algebraically closed field, $O'$ a valuation ring of $\Omega$, $\mathfrak m'$ its maximal ideal and $\kappa$ its residue field.

**Lemma 2.5.** *$\kappa$ is algebraically closed.*

*Proof.* Lift a monic polynomial over $\kappa$ to a monic polynomial over $O'$; it has a root in $\Omega$, which is integral over $O'$, hence lies in $O'$ by (S2); its residue is a root of the given polynomial. $\square$

**Lemma 2.6 (root lifting).** *Let $P\in O'[X]$ have nonzero reduction $\bar P\in\kappa[X]$ and let $\bar\gamma\in\kappa$ be a root of $\bar P$. Then $P$ has a root $\sigma\in O'$ with $\bar\sigma=\bar\gamma$.*

*Proof.* Lift $\bar\gamma$ to $\gamma\in O'$ and put $Q(X)=P(X+\gamma)$; then $\bar Q\ne0$ and $\bar Q(0)=0$. Factor $Q=\mathrm{lc}(Q)\prod_j(X-\delta_j)$ in $\Omega[X]$. If no $\delta_j$ lies in $\mathfrak m'$, then every $\delta_j\ne0$ and $\delta_j^{-1}\in O'$, and $Q=Q(0)\prod_j(1-X/\delta_j)$ with the product in $O'[X]$ and constant term $1$. As $\bar Q(0)=0$, $Q(0)\in\mathfrak m'$, so every coefficient of $Q$ lies in $\mathfrak m'$ and $\bar Q=0$: a contradiction. So some $\delta_j\in\mathfrak m'$, and $\sigma=\gamma+\delta_j$ works. $\square$

**Lemma 2.7.** *Let $\kappa$ be algebraically closed of characteristic $0$ and $f\in\kappa[X]$ a polynomial with two distinct roots. Then there is $\gamma\in\kappa$ with $f'(\gamma)=0$ and $f(\gamma)\neq0$.*

*Proof.* Otherwise every root of $f'$ is a root of $f$, and by (S7) $\deg f-1=\deg f'=\sum_{f'(\gamma)=0}\mathrm{mult}_\gamma f'\le\sum_{f(\alpha)=0}(\mathrm{mult}_\alpha f-1)=\deg f-\#\{\text{roots of }f\}\le\deg f-2$. $\square$

**Lemma 2.8 (Laurent form of Lemma 2.7).** *Let $\kappa$ be algebraically closed of characteristic $0$ and $\psi=\sum_{i=i_1}^{i_2}e_i\sigma^i\in\kappa[\sigma,\sigma^{-1}]$ with $i_1<i_2$, $i_1\ne0\ne i_2$ and $e_{i_1}e_{i_2}\ne0$ (other coefficients arbitrary, a constant term allowed). Then there is $\sigma_1\in\kappa^\times$ with $\psi'(\sigma_1)=0$ and $\psi(\sigma_1)\ne0$.*

*Proof.* Put $P=\sigma^{-i_1}\psi\in\kappa[\sigma]$, so $P(0)=e_{i_1}\ne0$ and $D:=\deg P=i_2-i_1\ge1$, and $Q_1=i_1P+\sigma P'=\sigma^{1-i_1}\psi'$. $Q_1$ has degree $D$ (leading coefficient $i_2\,\mathrm{lc}(P)\ne0$) and $Q_1(0)=i_1P(0)\ne0$, so its roots are nonzero and are exactly the zeros of $\psi'$ in $\kappa^\times$. Suppose every root of $Q_1$ is a root of $P$. Write $P=\mathrm{lc}(P)\prod_{l=1}^q(\sigma-\alpha_l)^{n_l}$ with distinct $\alpha_l\neq0$, $q\ge1$. At $\alpha_l$ write $P=(\sigma-\alpha_l)^{n_l}S$ with $S(\alpha_l)\neq0$; then $Q_1=(\sigma-\alpha_l)^{n_l-1}[\sigma(n_lS+(\sigma-\alpha_l)S')+i_1(\sigma-\alpha_l)S]$ and the bracket takes the value $\alpha_ln_lS(\alpha_l)\ne0$ at $\alpha_l$. So $\mathrm{mult}_{\alpha_l}Q_1=n_l-1$ and $D=\deg Q_1\le\sum_l(n_l-1)=D-q<D$, a contradiction. $\square$

**Lemma 2.9 (a critical point with a unit value).** *Assume $\kappa$ has characteristic $0$. Let $P\in O'[X]$ have a coefficient in $O'^\times$, and suppose $\bar P(0)=0$ and $\bar P(\bar s_1)=0$ for some $s_1\in O'^\times$. Then there is $\sigma\in O'$ with $P'(\sigma)=0$ and $P(\sigma)\in O'^\times$.*

*Proof.* $\bar P\ne0$ has the distinct roots $0$ and $\bar s_1$. By Lemmas 2.5 and 2.7 there is $\bar\gamma$ with $\bar P'(\bar\gamma)=0\ne\bar P(\bar\gamma)$. The reduction of $P'$ is $\bar P'\neq0$ (characteristic $0$, $\bar P$ nonconstant). Lemma 2.6 applied to $P'$ gives $\sigma\in O'$ with $P'(\sigma)=0$ and $\bar\sigma=\bar\gamma$, so $\overline{P(\sigma)}=\bar P(\bar\gamma)\ne0$. $\square$

### 2.5 Residues at non-plane valuation rings (Theorem IC)

**Theorem 2.10 (IC).** *Let $F,G\in R$ be algebraically independent over $k$. Let $V$ be a valuation ring of $L$ with $k\subset V$, $F,G\in V$ and $R\not\subset V$, and suppose that $\bar F$ is transcendental over $k$. Then there is $p\in k[U][T]$, monic in $T$, with $p(F,G)\in\mathfrak m_V$; that is, $\bar G$ is integral over $k[\bar F]$.*

For a Keller pair the hypotheses hold whenever $V$ is a non-plane valuation ring with $K\subset V$ and $G\in V$: a nonzero $h(F)$ is then a unit of $V$, so $\bar F$ is transcendental. The proof is an algebraic version of the argument of Jelonek and Lasoń [JL, Theorem 3.2], with "sequence tending to infinity" replaced by "valuation ring not containing $R$". It uses neither the Jacobian nor the characteristic.

*Proof.* *Step 1 (an algebraically closed valued extension).* Let $\Omega$ be an algebraic closure of $L$ and $\mathcal V$ a valuation ring of $\Omega$ lying over $V$ (S1a), with valuation $\mathrm{val}$ and residue field $\kappa'\supset\kappa_V$. The composite $k\to\kappa'$ is injective.

*Step 2 (relations).* Since $x$ and $y$ are algebraic over $k(F,G)$, there are nonzero $\mathcal A=a_0X^n+\dots+a_n\in k[U,V][X]$ and $\mathcal B=b_0Y^{n'}+\dots\in k[U,V][Y]$ with $\mathcal A(F,G,x)=0$, $\mathcal B(F,G,y)=0$, $a_0,b_0\ne0$; and $n,n'\ge1$ by algebraic independence.

*Step 3 (rays and rescaling).* In $R[T]$ write $F((1+T)x,(1+T)y)=\sum_{i=0}^dc_iT^i$ and $G((1+T)x,(1+T)y)=\sum_{i=0}^{d'}c'_iT^i$, so $c_0=F$, $c'_0=G$. Let $\mathcal P$ be the set of pairs $(i,e)$ with $i\ge1$ and $e\in\{c_i,c'_i\}\smallsetminus\{0\}$. It is finite, and not empty: otherwise $F((1+T)x,(1+T)y)=F$, and $T=-1$ gives $F\in k$. For each $(i,e)\in\mathcal P$ choose $\mu_{i,e}\in\Omega$ with $\mu_{i,e}^i=e^{-1}$, and let $\lambda=\mu_{i_0,e_0}$ be one of largest value. Then $\mathrm{val}(e\lambda^i)\ge0$ for all $(i,e)\in\mathcal P$, with equality for $(i_0,e_0)$.

*Step 4 (the reduced curve).* Put $\Phi(S)=F((1+\lambda S)x,(1+\lambda S)y)=F+\sum_{i\ge1}c_i\lambda^iS^i$ and $\Psi(S)$ likewise for $G$; their coefficients lie in $\mathcal V$. Let $l_1,l_2\in\kappa'[S]$ be the reductions. Then $l_1(0)=\bar F$, $l_2(0)=\bar G$, and $l_1,l_2$ are not both constant (the coefficient $e_0\lambda^{i_0}$ is a unit). For $s_0\in k$, evaluation at $s_0$ commutes with reduction.

*Step 5.* At most one $s_0\in k$ has $1+\lambda s_0\in\mathfrak m_{\mathcal V}$: if $s_0\ne s_1$ both did, then $\lambda(s_0-s_1)\in\mathfrak m_{\mathcal V}$, so $\lambda\in\mathfrak m_{\mathcal V}$ and $1\in\mathfrak m_{\mathcal V}$. Since $R\not\subset V$, $x\notin V$ or $y\notin V$; say $x\notin V$ (otherwise use $y$ and $\mathcal B$). Then $\mathrm{val}(x)<0$, and for every other $s_0\in k$ the element $z=(1+\lambda s_0)x$ has $\mathrm{val}(z)<0$.

*Step 6.* For such $s_0$ apply the $k$-algebra map $x\mapsto(1+\lambda s_0)x$, $y\mapsto(1+\lambda s_0)y$ to $\mathcal A(F,G,x)=0$: $\sum_ja_j(\Phi(s_0),\Psi(s_0))z^{n-j}=0$ with all coefficients in $\mathcal V$ and $z\notin\mathcal V$. Dividing by $z^n$ shows $a_0(\Phi(s_0),\Psi(s_0))\in\mathfrak m_{\mathcal V}$, so $a_0(l_1(s_0),l_2(s_0))=0$. This holds for all but one $s_0\in k$, and $k$ is infinite, so $a_0(l_1(S),l_2(S))=0$ in $\kappa'[S]$.

*Step 7 (an irreducible factor).* Factor $a_0=c\,h_1\cdots h_r$ in $k[U,V]$ ($a_0$ is not constant, since it vanishes on $(l_1,l_2)$); some irreducible $h=h_j$ has $h(l_1,l_2)=0$, hence $h(\bar F,\bar G)=0$. If $l_1$ were constant, then $l_1=\bar F$, $l_2$ is nonconstant and hence transcendental over $\kappa'$, so $h(\bar F,T)=0$ in $\kappa'[T]$; as $\bar F$ is transcendental over $k$ this forces $h=0$. So $l_1$ is not constant.

*Step 8 (specialisation).* Let $\gamma$ be the leading coefficient of $l_1$ and $D\subset\kappa'$ the $k$-algebra generated by $\gamma^{-1}$ and the coefficients of $l_1,l_2$. By (S5) there is a $k$-algebra map $\varphi:D\to k$. Put $\tilde l_i=\varphi(l_i)\in k[S]$. Then $\deg\tilde l_1=\deg l_1\ge1$ (because $\varphi(\gamma)\varphi(\gamma^{-1})=1$) and $h(\tilde l_1,\tilde l_2)=0$.

*Step 9 (integrality).* Make $k[S]$ a $k[U]$-algebra by $U\mapsto\tilde l_1(S)$; this is injective. $S$ is a root of $\varepsilon^{-1}(\tilde l_1(T)-U)$, monic in $T$, where $\varepsilon=\mathrm{lc}(\tilde l_1)$; so $k[S]$ is a finite $k[U]$-module and $\vartheta:=\tilde l_2(S)$ is integral over $k[U]$ (S4). Let $M\in k(U)[T]$ be the minimal polynomial of $\vartheta$ over $k(U)$; by (S4) $M\in k[U][T]$, monic, of degree $\ge1$. Since $h(U,\vartheta)=0$ and $M$ is monic, division in $k[U][T]$ gives $h=MN+r$ with $\deg_Tr<\deg M$ and $r(\vartheta)=0$, so $r=0$ by minimality. As $h$ is irreducible in $k[U,T]$ and $M$ is not a unit, $N\in k^\times$. Thus $p:=N^{-1}h$ is monic in $T$, and $p(\bar F,\bar G)=0$, i.e. $p(F,G)\in\mathfrak m_V$. $\square$

## 3. The valuative chart and the path of monomial valuations

This section attaches to a valuation ring $V$ of $L$ with transcendental residue field a chart (Lemma C) and a path of monomial valuations from the degree valuation to $V$ (Lemmas L2 and L3). It follows the strategy of Chau's proof of the degree ratio [Cha04] (a path of truncations and the Jacobian identity along it), with the resolution of singularities and the analytic chart replaced by a chart read off from $V$ itself.

### 3.1 Discreteness and the chart

**Lemma 3.1 (DVR).** *Let $V$ be a valuation ring of $L$ with $k\subset V$ and $\kappa_V$ not algebraic over $k$. Then $\Gamma_V\cong\mathbb Z$: $V$ is a discrete valuation ring.*

*Proof.* (a) Pick $z\in V$ with $\bar z$ transcendental over $k$. For $0\ne h\in k[Z]$ the residue of $h(z)$ is $h(\bar z)\ne0$, so $K_0:=k(z)\subset V$ and $K_0^\times\subset V^\times$. An element of $L^\times$ algebraic over $K_0$ is, with its inverse, integral over $K_0\subset V$, hence a unit of $V$ by (S2). (b) Fix $t\in\mathfrak m_V\smallsetminus0$. By (a), $t$ is transcendental over $K_0$, so $n_t:=[L:K_0(t)]<\infty$ by (S6). (c) If $t_1=t,t_2,\dots,t_r\in L$ satisfy $v(t_1)>v(t_2)>\dots>v(t_r)>0$, then they are linearly independent over $K_0(t)$, so $r\le n_t$. Indeed, suppose $\sum\varphi_it_i=0$ with $\varphi_i\in K_0[t]$ not all divisible by $t$; write $\varphi_i=a_i+t\psi_i$, $a_i\in K_0$, and let $j$ be the largest index with $a_j\ne0$. Then $v(\varphi_jt_j)=v(t_j)$; for $i>j$, $v(\varphi_it_i)\ge v(t)+v(t_i)>v(t_1)\ge v(t_j)$; for $i<j$, $v(\varphi_it_i)\ge v(t_i)>v(t_j)$. So the sum cannot vanish. (d) $\Gamma_V$ is archimedean: if $\gamma,\delta>0$ and $(i-1)\gamma<\delta$ for all $i$, elements $t_i$ with $v(t_i)=\delta-(i-1)\gamma$, $i=1,\dots,n_t+1$, $t_1$ of value $\delta$ in $\mathfrak m_V$, contradict (c) (the argument of (b), (c) applies to any nonzero element of $\mathfrak m_V$ in place of $t$). (e) By (c), $\Gamma_V$ has a least positive element $\gamma_0$, and by (d) every $\gamma\ge0$ is $N\gamma_0$ for the largest $N$ with $N\gamma_0\le\gamma$. $\square$

This is the elementary argument for valuations of function fields of one variable (compare Stichtenoth's book [Sti, §1.1], which we have not opened). It does not use Abhyankar's inequality.

**Lemma 3.2 (U).** *Let $V$ be a discrete valuation ring of a field $E$ with uniformiser $\pi$, $n\ge1$ an integer that is nonzero in $\kappa_V$, $\varepsilon\in V^\times$, $E'=E(\eta)$ with $\eta^n=\varepsilon$, and $V'$ a valuation ring of $E'$ lying over $V$. Then $\Gamma_{V'}=\Gamma_V=\mathbb Z$ and $\pi$ is a uniformiser of $V'$.*

*Proof.* (1) $\eta\in V'^\times$, as $\eta^n=\varepsilon$ is a unit. (2) Let $f$ be the minimal polynomial of $\eta$ over $E$, $d=\deg f$, and $T^n-\varepsilon=fg$. By (S3) and monicity, $f,g\in V[T]$. (3) $W:=V[\eta]\cong V[T]/(f)$, $W/\pi W\cong\kappa_V[T]/(\bar f)$, and every $z\in E'$ is $w/s$ with $w\in W$, $0\ne s\in V$. (4) $\bar f$ is squarefree: a square factor $\bar h^2$ of $T^n-\bar\varepsilon$ divides $nT^{n-1}$, hence $T^{n-1}$, hence $\bar\varepsilon$. So $\bar f=\bar f_1\cdots\bar f_r$ with distinct monic irreducible factors. (5) $\mathfrak m:=\mathfrak m_{V'}\cap W$ is a prime containing $\pi$, so its image in $\kappa_V[T]/(\bar f)$ corresponds to one factor $\bar f_{i_0}$. Let $s\in W$ lift $\prod_{i\ne i_0}\bar f_i$; then $s\in V'^\times$, and $sw\in\pi W$ for every $w\in\mathfrak m$. (6) Values on $E'^\times$ are rational multiples of integers: if $\sum_{i\le D}a_iz^i=0$ with $a_i\in E$ not all zero, the least value of a nonzero term is attained twice. (7) For $0\neq w\in W$, $v'(w)\in\mathbb Z$, by induction on an integer bound $b\ge v'(w)$ (which exists by (6)): if $w\notin\mathfrak m$ then $v'(w)=0$; if $w\in\mathfrak m$ then $sw=\pi w_1$ with $v'(w_1)=v'(w)-1$. (8) Hence $v'(z)=v'(w)-v(s)\in\mathbb Z$ for $z=w/s$. $\square$

**Lemma 3.3 (C, the valuative chart).** *Let $V$ be a valuation ring of $L$ with $k\subset V$, $\kappa_V$ not algebraic over $k$, $x\notin V$ and $y/x\in V$. Then:*

*(a) $V$ is a discrete valuation ring; with $v$ normalised to $v(L^\times)=\mathbb Z$, $m:=-v(x)\ge1$.*
*(b) There are a field $L'=L(\tau)$ with $\tau^m=x^{-1}$ and a valuation ring $V'$ of $L'$ lying over $V$ with $v'(L'^\times)=\mathbb Z$ and $v'(\tau)=1$.*
*(c) There are an integer $N\ge0$, constants $c_0,\dots,c_{N-1}\in k$ and $\xi\in V'$ with $\bar\xi\in\kappa_{V'}$ transcendental over $k$ such that*
$$y=\tau^{-m}\,(c_0+c_1\tau+\dots+c_{N-1}\tau^{N-1}+\xi\tau^N).$$

*Proof.* (a) Lemma 3.1. (b) Let $\pi$ be a uniformiser and $\varepsilon=x^{-1}\pi^{-m}\in V^\times$. Adjoin a root $\eta$ of $T^m-\varepsilon$, take $V'$ over $V$ (S1a) and $\tau=\eta\pi$. Lemma 3.2 applies because $m\ne0$ in $\kappa_V\supset k$ (characteristic $0$), and $v'(\tau)=0+1$. (c) Since $k=\bar k$, every element of $\kappa_{V'}$ algebraic over $k$ lies in $k$. Put $g_0=y/x\in V'$. Given $g_0=c_0+\dots+c_{j-1}\tau^{j-1}+\tau^jg_j$ with $g_j\in V'$: if $\bar g_j$ is transcendental, stop with $N=j$, $\xi=g_j$. Otherwise $c_j:=\bar g_j\in k$, $v'(g_j-c_j)\ge1$ because $v'$ is $\mathbb Z$-valued, and $g_{j+1}=\tau^{-1}(g_j-c_j)\in V'$. The process stops: otherwise every nonzero $a=h(\tau,g_0)\in k[\tau,g_0]$ ($h\in k[T,U]$) has the form $\tau^e(\alpha+\tau\beta)$ with $\alpha\in k^\times$, $\beta\in V'$ (choose $j>v'(a)$, compare $a$ with $h(\tau,s_j)$ where $s_j=\sum_{i<j}c_i\tau^i$; their difference lies in $\tau^jV'$, so $h(\tau,s_j)\ne0$ has value $v'(a)$); since $L'=k(\tau,g_0)$ this gives $\kappa_{V'}=k$, against $\kappa_V\subset\kappa_{V'}$ being transcendental over $k$. $\square$

**Corollary 3.4 (C$'$, reading values and residues).** *Keep the data of Lemma 3.3 and let $\Phi:R\to k[Z][S,S^{-1}]$ be the $k$-algebra map $x\mapsto S^m$, $y\mapsto\sum_{i<N}c_iS^{m-i}+ZS^{m-N}$. For $0\ne\Theta=\sum_e\theta_e(Z)S^e$ let $e_{\rm top}(\Theta)=\max\{e:\theta_e\ne0\}$. Then for $0\neq P\in R$: $\Phi(P)\ne0$, $v(P)=-e_{\rm top}(\Phi P)$, and for every integer $e\ge e_{\rm top}(\Phi P)$ the residue of $\tau^eP$ in $\kappa_{V'}$ is $\theta_e(\bar\xi)$, where $\theta_e$ is the $S^e$-coefficient of $\Phi(P)$. In particular $P\in V$ iff $\Phi(P)$ has no positive power of $S$, and then $\bar P=\theta_0(\bar\xi)$.*

*Proof.* Evaluating $Z\mapsto\xi$, $S\mapsto\tau^{-1}$ sends $\Phi(P)$ to $P$ (Lemma 3.3(c)). Each $\theta(\xi)$ with $0\ne\theta\in k[Z]$ is a unit of $V'$ with residue $\theta(\bar\xi)$, so the terms $\theta_e(\xi)\tau^{-e}$ have pairwise distinct values $-e$, and $\tau^eP=\sum_{e'}\theta_{e'}(\xi)\tau^{e-e'}$ has residue $\theta_e(\bar\xi)$. $\square$

### 3.2 The path ring and the path

From here to the end of Section 3 the chart data are abstract: integers $m\ge1$, $N\ge1$ and $c_0,\dots,c_{N-1}\in k$; put $\alpha_E=N/m$.

Let $\mathcal A=k[Z][x^{\mathbb Q}]$ be the group algebra of $(\mathbb Q,+)$ over $k[Z]$: finite sums $\sum_e\theta_e(Z)x^e$, $e\in\mathbb Q$. For $a\ne0$ let $\deg_xa$ be the largest $e$ with $\theta_e\ne0$ and $\mathrm{lc}(a)=\theta_{\deg_xa}\in k[Z]\smallsetminus0$. Since $k[Z]$ is a domain, $\deg_x(ab)=\deg_xa+\deg_xb$ and $\mathrm{lc}(ab)=\mathrm{lc}(a)\mathrm{lc}(b)$; $\mathcal A$ is a domain, and $\nu:=-\deg_x$ extends to a valuation of its fraction field.

For rational $\alpha\in[0,\alpha_E]$ put
$$\psi_\alpha=\sum_{0\le i<\alpha m}c_ix^{1-i/m}+Zx^{1-\alpha}\in\mathcal A,$$
so $\psi_0=Zx$ and, under $S\leftrightarrow x^{1/m}$, $P(x,\psi_{\alpha_E})=\Phi(P)$. For $0\ne P\in R$ let $A_P(\alpha)=\deg_xP(x,\psi_\alpha)$ and $p_{P,\alpha}=\mathrm{lc}\,P(x,\psi_\alpha)$ (well defined by Lemma 3.5(ii)). Let $c_\alpha=c_i$ if $\alpha=i/m$ with $0\le i<N$, and $c_\alpha=0$ otherwise. We call $c_\alpha$ the *path coefficient* at $\alpha$.

**Lemma 3.5 (L2).** *Let $0\ne P\in R$.*

*(i) $A_P(0)=\deg P$ and $p_{P,0}(Z)=P_+(1,Z)$.*

*(ii) Fix $k_0\in\{0,\dots,N-1\}$ and $I=[k_0/m,(k_0+1)/m]$. There are a finite nonempty set $\mathcal J\subset\mathbb N$ and, for $j\in\mathcal J$, $\rho_j\in\frac1m\mathbb Z$ and $r_j\in k^\times$ such that for every rational $\alpha\in I$, with $\ell_j(\alpha)=\rho_j+j(1-\alpha)$ and $M(\alpha)=\{j:\ell_j(\alpha)=\max_{\mathcal J}\ell\}$: $A_P(\alpha)=\max_j\ell_j(\alpha)$, and $p_{P,\alpha}=\sum_{j\in M(\alpha)}r_j(Z-c_{k_0})^j$ if $\alpha=k_0/m$, $p_{P,\alpha}=\sum_{j\in M(\alpha)}r_jZ^j$ if $k_0/m<\alpha\le(k_0+1)/m$. In both cases $\max M(\alpha)=\deg p_{P,\alpha}$, and $\min M(\alpha)=\mathrm{mult}_{c_\alpha}(p_{P,\alpha})$ when $\alpha<(k_0+1)/m$.*

*(iii) (Pieces.) If $k_0/m\le\beta<\beta'\le(k_0+1)/m$ are rationals such that no two distinct $\ell_j$ agree at a point of $(\beta,\beta')$, then $A_P$ is affine on the rationals of $[\beta,\beta']$ with slope $-j^*$, where*
$$j^*=\mathrm{mult}_{c_\beta}(p_{P,\beta})=\deg p_{P,\beta'} .$$
*So the right slope of $A_P$ at $\beta$ is $-\mathrm{mult}_{c_\beta}(p_{P,\beta})$ and the left slope at $\beta'$ is $-\deg p_{P,\beta'}$.*

*Proof.* (i) $P(x,Zx)=\sum_iP_i(1,Z)x^i$ over the homogeneous parts $P_i$, and $P_+(1,Z)\ne0$. (ii) Let $\pi_{k_0}=\sum_{i\le k_0}c_ix^{1-i/m}$ and expand $P(x,\pi_{k_0}+z)=\sum_jP_j(x)z^j$ with $P_j\in k[x^{\frac1m\mathbb Z}]$; let $\mathcal J=\{j:P_j\ne0\}$ (nonempty), $\rho_j=\deg_xP_j$ and $r_j$ the top coefficient of $P_j$. For $k_0/m<\alpha\le(k_0+1)/m$, $\psi_\alpha=\pi_{k_0}+Zx^{1-\alpha}$; for $\alpha=k_0/m$, $\psi_\alpha=\pi_{k_0}+(Z-c_{k_0})x^{1-\alpha}$. Substituting $z=(Z-c')x^{1-\alpha}$ gives $P(x,\psi_\alpha)=\sum_jP_j(x)(Z-c')^jx^{j(1-\alpha)}$; the top exponent of the $j$-th term is $\ell_j(\alpha)$ with coefficient $r_j(Z-c')^j$, and the polynomials $(Z-c')^j$ are linearly independent. The multiplicity of $c'$ in $\sum_{j\in M}r_j(Z-c')^j$ is $\min M$ and its degree is $\max M$; for $\alpha<(k_0+1)/m$ one has $c'=c_\alpha$. (iii) Distinct $\ell_j$ have distinct slopes, so on $(\beta,\beta')$ one of them, $\ell_{j^*}$, is strictly largest; by continuity $A_P=\ell_{j^*}$ on $[\beta,\beta']$ and $j^*\in M(\beta)\cap M(\beta')$. A $j\in M(\beta)$ with $j<j^*$ would exceed $\ell_{j^*}$ just right of $\beta$; so $j^*=\min M(\beta)$, and symmetrically $j^*=\max M(\beta')$. $\square$

For every rational $\alpha\in[0,\alpha_E)$ we may take $k_0=\lfloor\alpha m\rfloor\le N-1$; then $\alpha<(k_0+1)/m$, so the formula $\min M(\alpha)=\mathrm{mult}_{c_\alpha}(p_{P,\alpha})$ of (ii), and with it the right-slope statement of (iii), holds at every rational $\alpha\in[0,\alpha_E)$.

*The grid.* Two distinct $\ell_j$ meet in at most one point, $1+(\rho_j-\rho_{j'})/(j-j')\in\frac1{m(j-j')}\mathbb Z$, and $|j-j'|\le D$ because $j\le\deg_yP\le D$. For a finite set $\mathcal P$ of nonzero polynomials of degree at most $D$, put $\Delta=\mathrm{lcm}(1,\dots,D)$; the grid $\gamma_i=i/(m\Delta)$, $0\le i\le N\Delta$, therefore satisfies the hypothesis of Lemma 3.5(iii) on every interval $[\gamma_i,\gamma_{i+1}]$ for every $P\in\mathcal P$. Consequently each $A_P$ is the restriction to the rationals of a continuous piecewise affine function on $[0,\alpha_E]$ with integer slopes $\le0$ and rational break points, and for $P\in\mathcal P$ the slopes $s_i(P)$ on consecutive grid intervals are nondecreasing, that is, $A_P$ is convex:
$$s_i(P)=-\deg p_{P,\beta_{i+1}}\le-\mathrm{mult}_{c_{\beta_{i+1}}}(p_{P,\beta_{i+1}})=s_{i+1}(P).\tag{3.1}$$

**Lemma 3.6 (L3, the Jacobian identity along the path).** *Let $P,Q\in R$ with $J(P,Q)=j_0\in k^\times$, let $\alpha\in[0,\alpha_E]$ be rational, $A=A_P(\alpha)$, $B=A_Q(\alpha)$, $p=p_{P,\alpha}$, $q=p_{Q,\alpha}$ and $\Lambda=A+B+\alpha-2$. Then $\Lambda\ge0$; if $\Lambda>0$ then $Apq'-Bp'q=0$; if $\Lambda=0$ then $Apq'-Bp'q=j_0$ ($'=d/dZ$).*

*Proof.* On $\mathcal A$ let $\partial_x$ be the $k[Z]$-linear derivation with $\partial_xx^e=ex^{e-1}$ and $\partial_Z$ the derivation $d/dZ$ on coefficients. For any $k$-derivation $D$ and polynomial $P$, $D(P(a,b))=P_x(a,b)Da+P_y(a,b)Db$. With $a=x$, $b=\psi_\alpha$ ($\partial_Z\psi_\alpha=x^{1-\alpha}$), $G_1=P(x,\psi_\alpha)$, $G_2=Q(x,\psi_\alpha)$:
$$\partial_xG_1\,\partial_ZG_2-\partial_ZG_1\,\partial_xG_2=J(P,Q)(x,\psi_\alpha)\,x^{1-\alpha}=j_0x^{1-\alpha}.$$
The left side is $(Apq'-Bp'q)x^{A+B-1}+(\text{lower exponents})$. Compare exponents with $1-\alpha$. $\square$

*Consequences.* Let $\mu,\nu$ be the multiplicities of $c\in k$ as a root of $p,q$. (a) If $\Lambda>0$ then $A\nu=B\mu$: if $\mu+\nu\ge1$, write $p=(Z-c)^\mu p_1$, $q=(Z-c)^\nu q_1$; then $Apq'-Bp'q=(Z-c)^{\mu+\nu-1}[(A\nu-B\mu)p_1q_1+(Z-c)(\dots)]$. (b) If $\Lambda=0$ then $\mu=0$ or $\nu=0$, since $Apq'-Bp'q$ would vanish at $c$.

### 3.3 Path valuations

**Lemma 3.7.** *(i) For rational $\alpha\in[0,\alpha_E]$ the map $P\mapsto P(x,\psi_\alpha)$ is an injective $k$-algebra map $R\to\mathcal A$, and $v_\alpha(P):=-A_P(\alpha)$ extends uniquely to a valuation $v_\alpha$ of $L$ with values in $\mathbb Q$, trivial on $k$; it is the restriction of $\nu$ along the embedding $\iota_\alpha:L\to\operatorname{Frac}\mathcal A$, $y\mapsto\psi_\alpha$. (ii) $v_0=-\deg$. (iii) If the chart data come from Lemma 3.3 for $V$, then $v_{\alpha_E}=v_V/m$. (iv) For $f\in L^\times$, $\alpha\mapsto v_\alpha(f)$ is the restriction to the rationals of a continuous piecewise affine function on $[0,\alpha_E]$ with rational break points and integer slopes; its right slope at $\alpha<\alpha_E$ is $\mathrm{ord}_{c_\alpha}$ of the rational function $p_{N',\alpha}/p_{D,\alpha}\in k(Z)$, where $f=N'/D$ with $N',D\in R$.*

*Proof.* (i) Lemma 3.5(ii) shows $P(x,\psi_\alpha)\neq0$ for $P\ne0$, and $\deg_x$ is additive. (ii) Lemma 3.5(i). (iii) $A_P(\alpha_E)=e_{\rm top}(\Phi P)/m=-v_V(P)/m$ by Corollary 3.4. (iv) $v_\alpha(f)=A_D(\alpha)-A_{N'}(\alpha)$; apply Lemma 3.5(iii) to $N'$ and $D$ on a common grid: the right slope is $-\mathrm{mult}_{c_\alpha}(p_{D,\alpha})+\mathrm{mult}_{c_\alpha}(p_{N',\alpha})$. $\square$

## 4. The pole trichotomy

In Sections 4 to 9, $(F,G)$ is a Keller pair over $k$ (algebraically closed, characteristic $0$), $u=F$, $K=k(F)$, $j_0=J(F,G)$. A *pole place* of $G$ is a valuation ring $V$ of $L$ with $K\subset V$ and $G\notin V$. (In the formalisation this is the set `poleSet F G`, Section 11.)

### 4.1 Rationality of the poles

The following lemma is proved in Section 7. Its proof uses only Lemmas 3.1 to 3.4 and the Jacobian; it does not use Sections 4 to 6.

**Lemma 4.1 (PR, poles are rational).** *Let $V$ be a pole place of $G$. Then $\kappa_V$ is the image of $K$: for every $f\in V$ there is $\psi\in K$ with $f-\psi\in\mathfrak m_V$.*

*Remark 4.1A (an antecedent in Heitmann).* In the proof of [Hei90, Theorem 2.5] Heitmann asserts, for a pair $(F,G)$ over $\mathbb C$ with $J(F,G)=1$, that each pole of $G$ (equivalently of the exact differential $dy/F_x$) on the generic fibre of $F$ "must be a rational point" of that curve, and attributes this to his Theorem 2.19. Theorem 2.19, like everything from his Theorem 2.15 on, is stated and proved under the hypothesis that $(F,G)$ is a minimal counterexample to the Jacobian conjecture. We read this in a text extract of [Hei90]; there we could not locate the residue-field statement that the assertion needs in Theorem 2.19 itself, its nearest ingredients being his Lemma 2.13 and Theorem 2.14 (the degree $[K^*:K]$ of the residue field at a pole, counted against the poles of $y$). So Lemma 4.1 has an antecedent in [Hei90], in the setting of a minimal counterexample over $\mathbb C$. Our proof in Section 7 is independent of it: it uses only the chart of Lemma 3.3 and the Jacobian two-form, and it works over any algebraically closed field of characteristic $0$, for every Keller pair, without the minimal-counterexample hypothesis.

**Corollary 4.2.** *Assume $L=K(t)$. For every pole place $V$ of $G$, either $t\in V$ and $t-a\in\mathfrak m_V$ for some $a\in K$, or $t\notin V$.*

*Proof.* If $t\in V$, Lemma 4.1 gives $a\in K$ with $t-a\in\mathfrak m_V$. $\square$

(The corollary is all that is used. One can add that $V=K[t]_{(t-a)}$, resp. $V=K[1/t]_{(1/t)}$, but no uniqueness of the place over a point is needed below, and the formal proof does not use it.)

### 4.2 Two criteria

**Lemma 4.3.** *Let $w\in L$ be transcendental over $K$ with $K(w)=L$, and let $z\in L$.*

*(C1) If every valuation ring $V$ of $L$ with $K\subset V$ and $w\in V$ contains $z$, then $z\in K[w]$.*

*(C2) Suppose that every valuation ring $V\supset K$ of $L$ with $w\in V$ and $z\notin V$ has $w\in\mathfrak m_V$, and that there exist valuation rings $V_0,V_\infty\supset K$ with $z\notin V_0$, $w\in\mathfrak m_{V_0}$, and $z\notin V_\infty$, $w\notin V_\infty$. Then $z\,w^n=p(w)$ for some $n\ge1$ and $p\in K[X]$ with $n<\deg p$ and $p(0)\ne0$.*

*Proof.* Write $z=f(w)/h(w)$ with $f,h\in K[X]$ coprime and $h$ monic.

(C1) Suppose $\deg h\ge1$ and let $q$ be an irreducible factor of $h$. Then $q(w)$ is not a unit of $K[w]$, and by (S1b) there is a valuation ring $V\supset K[w]$ with $q(w)\in\mathfrak m_V$. From $1=\alpha q+\beta f$ in $K[X]$ we get $\beta(w)f(w)\equiv1\pmod{\mathfrak m_V}$, so $f(w)\in V^\times$; and $z\,h(w)=f(w)$ with $h(w)\in\mathfrak m_V$ gives $z\notin V$. This contradicts the hypothesis. So $h=1$.

(C2) Let $q$ be an irreducible factor of $h$ and $V\supset K[w]$ with $q(w)\in\mathfrak m_V$, as in (C1); then $z\notin V$ and $w\in V$, so $w\in\mathfrak m_V$ by hypothesis, and $q(0)\in\mathfrak m_V\cap K=0$. So every irreducible factor of $h$ is associate to $X$, and $h=X^n$ with $n\ge0$. If $n=0$ then $z\in K[w]\subset V_0$, which is false; so $n\ge1$, and $p:=f$ has $p(0)\ne0$ by coprimality. If $\deg p\le n$, then $z=\sum_ip_iw^{i-n}$ with all $i-n\le0$ lies in $V_\infty$ (which contains $w^{-1}$), which is false. So $n<\deg p$. $\square$

### 4.3 The trichotomy

Say that $(F,G)$ has *polynomial form* if $G\in K[t]$ for some $t$ with $K(t)=L$; *Laurent form* if $G\,t^n=p(t)$ for some $t\in L$, $n\ge1$ and $p\in K[X]$ with $n<\deg p$ and $p(0)\neq0$; and *three poles* if there are $s\in L$ with $K(s)=L$ and pole places $V_0,V_1,V_\infty$ of $G$ with $s\in\mathfrak m_{V_0}$, $s-1\in\mathfrak m_{V_1}$ and $s\notin V_\infty$. (The three places are then distinct.)

**Theorem 4.4 (trichotomy).** *If $F$ is a field generator, then $(F,G)$ has polynomial form, Laurent form, or three poles.*

*Proof.* Fix $t$ with $L=K(t)$; $t$ is transcendental over $K$ (Lemma 2.1). By Corollary 4.2 each pole place $V$ has a *position*: $a\in K$ with $t-a\in\mathfrak m_V$, or $\infty$ if $t\notin V$. (The position $a$ is unique: $a-a'\in\mathfrak m_V\cap K=0$.) Let $P\subset K$ be the set of finite positions. Note that if a pole place $V$ has position $a$, then for $b\in K\smallsetminus\{a\}$ the element $t-b$ is a unit of $V$. We use Möbius changes $w=(\alpha t+\beta)/(\gamma t+\delta)$ over $K$; they satisfy $K(w)=L$, and $w$ is transcendental over $K$.

1. $P=\emptyset$. Every valuation ring $V\supset K$ with $t\in V$ contains $G$, since a pole place containing $t$ would have a finite position. By (C1) with $w=t$, $G\in K[t]$: polynomial form.
2. $P=\{a\}$, $\infty$ not a position. Put $w=1/(t-a)$. A pole place $V$ has position $a$, so $t-a\in\mathfrak m_V$ and $w\notin V$. Hence every $V\supset K$ with $w\in V$ contains $G$, and (C1) gives $G\in K[w]$: polynomial form.
3. $P=\{a\}$, $\infty$ a position. Put $w=t-a$. A pole place with $w\in V$ has position $a$, so $w\in\mathfrak m_V$; pole places with $w\in\mathfrak m_V$ and with $w\notin V$ exist. (C2) gives Laurent form.
4. $P=\{a,b\}$ with $a\ne b$, $\infty$ not a position. Put $w=(t-a)/(t-b)$. A pole place of position $a$ has $w\in\mathfrak m_V$; one of position $b$ has $w^{-1}=(t-b)/(t-a)\in\mathfrak m_V$, so $w\notin V$; there are no others. (C2) gives Laurent form.
5. $P\supset\{a,b\}$ with $a\neq b$ and $\infty$ a position. Put $s=(t-a)/(b-a)$. Places of positions $a$, $b$, $\infty$ have $s\in\mathfrak m_V$, $s-1=(t-b)/(b-a)\in\mathfrak m_V$, and $s\notin V$: three poles.
6. $P\supset\{a,b,c\}$ distinct and $\infty$ not a position. Put $s=\frac{(b-c)(t-a)}{(b-a)(t-c)}$, so that $s-1=\frac{(a-c)(t-b)}{(b-a)(t-c)}$. At position $a$: $s\in\mathfrak m_V$; at position $b$: $s-1\in\mathfrak m_V$ (as $t-c$ is a unit); at position $c$: $s^{-1}\in\mathfrak m_V$, so $s\notin V$. Three poles.

These cases exhaust the possibilities. $\square$

*Remark 4.5.* Cases 1 to 4 are where $G$ has at most two pole places up to position. Without Lemma 4.1 a pole place could have a residue field of degree $>1$ over $K$, and the count of positions would not control the geometric number of poles; in [v1] this was the role of Chau's theorem (Lemma 3.1(ii) of [v1]). The formal proof follows the six cases above (`Bridge.trichotomy`, Section 11).

## 5. Polynomial form gives an automorphism (Theorem 1P)

**Theorem 5.1 (1P).** *Let $(F,G)$ be a Keller pair, $t\in L$ with $K(t)=L$, and $g\in K[X]$ with $G=g(t)$. Then $k[F,G]=k[x,y]$.*

The proof replaces the topological "one pole" argument of [v1, §4] by divisibility in $R$, the vertical places of Section 2.3, and a discrete two-disc lemma. Throughout, $n=\deg g\ge1$ ($G\notin K$ by Lemma 2.1), $A=\mathcal S^{-1}R$ (Lemma 2.2), and $H(P)=J(F,P)$, a $k[F]$-linear derivation of $R$.

### 5.1 The global part

**Lemma 5.2.** *(a) $t=a/s(F)$ with $a\in R$ and $s\in k[X]\smallsetminus0$; in particular $t\in A$.*
*(b) (Keller identity) $J(F,a)\,g'(t)=s(F)\,j_0$ in $L$.*

*Proof.* (a) Write $t=a_1/b$ with $a_1,b\in R$ coprime. Let $p$ be a prime factor of $b$, and suppose $p$ divides no $F-c$. With Lemma 2.2 for $g$: $q(F)b^nG=\sum_{i\le n}P_i(F)a_1^ib^{n-i}$ in $R$. Since $n\ge1$, $p$ divides the left side and every term with $i<n$, so $p\mid P_n(F)a_1^n$; $p\nmid a_1$, and $P_n\ne0$, so by Lemma 2.3(e) $p\mid F-c$ for a root $c$ of $P_n$: a contradiction. By Lemma 2.3(f), $b\mid s(F)$ for some $s\ne0$, and $t=a/s(F)$ with $a=a_1s(F)/b$.

(b) With Lemma 2.2: $q(F)s(F)^nG=\Phi:=\sum_iP_i(F)s(F)^{n-i}a^i$ in $R$. Apply $H$, which kills $k[F]$: $q(F)s(F)^nj_0=J(F,a)\sum_iiP_i(F)s(F)^{n-i}a^{i-1}$. Divide by $q(F)s(F)^n$ in $L$; the sum becomes $q(F)s(F)^{n-1}g'(t)$. $\square$

**Lemma 5.3 (units of $A$).** *Assume that $F-c$ is prime in $R$ for every $c\in k$. If $z\in L^\times$ and $z,z^{-1}\in A$, then $z\in K$.*

*Proof.* Write $z=r_1/s_1(F)$, $z^{-1}=r_2/s_2(F)$; then $r_1r_2=(s_1s_2)(F)$. It suffices to show: if $r\mid s(F)$ with $s\neq0$, then $r=s'(F)$ for some $s'\in k[X]$. Induct on $\deg s$. If $s=(X-c)s_0$ and $F-c\mid r$, cancel it; otherwise $F-c$, being prime, is coprime to $r$, and $r\mid s_0(F)$. If $\deg s=0$, $r$ divides a nonzero constant and lies in $k^\times$. $\square$

### 5.2 A Gauss coordinate at each vertical place

Fix $c\in k$, a prime $C\mid F-c$, $\pi=F-c$, $V=V_C$ and $O=O_c=V\cap K$ (Lemma 2.4). Let $v$ be the valuation of $V$ with $v(\pi)=1$; on $K$ it is the order of vanishing at $u=c$.

**Lemma 5.4 (N).** *There are $a\in K$ and $r\in\mathbb Z$ such that $t_1:=(t-a)/\pi^r$ lies in $V$ and $t_1-\gamma\notin\mathfrak m_V$ for every $\gamma\in k$.*

*Proof.* Let $\Sigma=\{r\in\mathbb Z:\ v(t-a)\ge r\text{ for some }a\in K\}$; it contains $v(t)$. Let $-M=\min_iv(g_i)$ and $n_0=\min(v(t),0)$. If $r\ge0$ and $v(t-a)\ge r$, then $v(a)\ge\min(v(t),v(t-a))\ge n_0$, and $g(t)=\sum_j(D^jg)(a)(t-a)^j$ with $(D^jg)(a)=\sum_i\binom ij g_ia^{i-j}$ of value $\ge-M+n\,n_0$. If moreover $r>M-n\,n_0$, then $G-g(a)\in\mathfrak m_V$; as $g(a)\in V\cap K=O$ is congruent to some $\gamma\in k$ (Lemma 2.4(iii)), $G-\gamma\in\mathfrak m_V$, contradicting Lemma 2.4(iv). So $\Sigma$ is bounded above by $\max(0,M-n\,n_0)$. Let $r=\max\Sigma$ with witness $a$. If $t_1-\gamma\in\mathfrak m_V=\pi V$ for some $\gamma\in k$, then $v(t-a-\gamma\pi^r)\ge r+1$ and $r+1\in\Sigma$. $\square$

**Lemma 5.5.** *Let $t_1=(t-a)/\lambda$ with $a\in K$, $\lambda\in K^\times$, and suppose $t_1\in V$ and $t_1-\gamma\notin\mathfrak m_V$ for all $\gamma\in k$.*

*(GT) For every $f\in O[X]$ with a coefficient in $O^\times$, $f(t_1)\in V^\times$.*
*(E) If $\lambda=\pi^r$ is as in Lemma 5.4, then $e(X):=g(a+\lambda X)$ (so $e(t_1)=G$) has all coefficients in $O$ and a coefficient in $O^\times$ in some degree $j\ge1$.*
*(GU) Let $V_1,V_2$ be vertical places (for primes $C_1\mid F-c$, $C_2\mid F-c$ with the same $c$) such that $t_1$ satisfies the hypothesis above for both. Then $V_1=V_2$.*
*(Shift) If $t_2=\varepsilon t_1+b$ with $\varepsilon\in O^\times$, $b\in O$, and $t_2$ satisfies the hypothesis for $V$, so does $t_1$.*

*Proof.* (GT) Reduce the coefficients to $k$ (Lemma 2.4(iii)): $f(t_1)=\bar f(t_1)+(\text{element of }\mathfrak m_V)$ with $0\ne\bar f\in k[X]$, $\bar f=\lambda_0\prod(X-\gamma_j)$, and each $t_1-\gamma_j$ is a unit. (E) Let $\beta$ be a coefficient of $e$ of least value and $e=\beta e_0$; then $e_0\in O[X]$ has a unit coefficient, $e_0(t_1)\in V^\times$ by (GT), and $G=\beta e_0(t_1)\in V$ gives $\beta\in O$. If $\beta\in\mathfrak m_V$ then $G\in\mathfrak m_V$; if all $e_j$ with $j\ge1$ lie in $\mathfrak m_V$, then $G-e(0)\in\mathfrak m_V$, and $e(0)\in O$ is congruent to some $\gamma\in k$, so $G-\gamma\in\mathfrak m_V$. Both contradict Lemma 2.4(iv). (GU) Every $z\in L^\times$ is $f(t_1)/h(t_1)$ with $f,h\in K[X]$. Write $f=c_ff_0$, $h=c_hh_0$ with $f_0,h_0\in O[X]$ having a unit coefficient. By (GT), $f_0(t_1),h_0(t_1)$ are units of both $V_i$, so $z\in V_i\iff c_f/c_h\in O$, for $i=1,2$. (Shift) First, $t_1=\varepsilon^{-1}(t_2-b)\in V$. If $t_1-\gamma\in\mathfrak m_V$ then $t_2-(b+\varepsilon\gamma)\in\mathfrak m_V$, and $b+\varepsilon\gamma\in O$ is congruent to an element of $k$. $\square$

### 5.3 Critical values and the two-disc lemma

Let $\Omega$ be an algebraic closure of $K$ and $O'$ a valuation ring of $\Omega$ lying over $O=O_c$ (S1a), with maximal ideal $\mathfrak m'$ and residue field $\kappa\supset k$ of characteristic $0$.

**Lemma 5.6 (CV, critical values are integral).** *If $\theta\in\Omega$ and $g'(\theta)=0$, then $g(\theta)$ is a root of a monic polynomial over $k[F]$; hence $g(\theta)\in O'$.*

*Proof.* Let $\mu$ be the minimal polynomial of $\theta$ over $K$ and $\psi:K[X]\to L$, $X\mapsto t$ (injective, Lemma 2.1). Since $\deg\mu\ge1$, $\psi(\mu)$ is not a unit of $K[t]$; by (S1b) there is a valuation ring $V\supset K[t]$ of $L$ with $\mu(t)\in\mathfrak m_V$. Then $K\subset V$ and $G=g(t)\in V$. *$V$ is not plane:* otherwise $J(F,a)\in V$, $s(F)^{-1}\in K\subset V$, and $g'(t)\in\mu(t)K[t]\subset\mathfrak m_V$ because $\mu\mid g'$; Lemma 5.2(b) then puts $j_0\in\mathfrak m_V$. By Theorem 2.10 there is $p\in k[U][T]$ monic in $T$ with $p(F,G)\in\mathfrak m_V$. Put $\tilde p(X)=p(F,g(X))\in K[X]$, so $\psi(\tilde p)=p(F,G)$. If $\tilde p(\theta)\ne0$ then $\mu$ and $\tilde p$ are coprime and $1=\alpha\mu+\beta\tilde p$ gives $1\in\mathfrak m_V$. So $p(F,g(\theta))=0$, and $g(\theta)\in O'$ by (S2), since $k[F]\subset O\subset O'$. $\square$

**Lemma 5.7 (TD, two discs).** *Let $a_1,a_2\in K$ and $\lambda_1,\lambda_2\in K^\times$ be such that for $i=1,2$ the polynomial $e_i(X)=g(a_i+\lambda_iX)$ has all coefficients in $O$ and a coefficient in $O^\times$ in some degree $\ge1$. Then $\lambda_1/\lambda_2\in O^\times$ and $(a_1-a_2)/\lambda_1\in O$.*

*Proof.* By symmetry $\lambda_2/\lambda_1\in O$. Put $\delta=a_1-a_2$, and $\mu=\lambda_1$ if $\delta/\lambda_1\in O$, $\mu=\delta$ otherwise (then $\lambda_1/\delta\in\mathfrak m_O$). In both cases $\lambda_1/\mu$, $\delta/\mu$, $\lambda_2/\mu\in O$.

*Case A: $\mu/\lambda_2\in O$.* If $\mu=\lambda_1$, then $\lambda_1/\lambda_2\in O^\times$ and $\delta/\lambda_1\in O$, as claimed. If $\mu=\delta$, then $\lambda_2/\delta=(\lambda_2/\lambda_1)(\lambda_1/\delta)\in\mathfrak m_O$, contradicting $\mu/\lambda_2\in O$.

*Case B: $\lambda_2/\mu\in\mathfrak m_O$.* Let $P(X)=g(a_2+\mu X)$, so $e_2(X)=P((\lambda_2/\mu)X)$. (B1) If $P\in O[X]$, every coefficient of $e_2$ of degree $\ge1$ lies in $\mathfrak m_O$, against the hypothesis. (B2) Otherwise let $\beta$ be a coefficient of $P$ of least value, so $\beta\in K\smallsetminus O$, and $P_0=P/\beta\in O[X]$ has a unit coefficient. Then $P_0(0)=e_2(0)/\beta\in\mathfrak m_O$, and with $s_1=\delta/\mu\in O$, $P_0(s_1)=g(a_1)/\beta=e_1(0)/\beta\in\mathfrak m_O$. If $s_1\in O^\times$, Lemma 2.9 gives $\sigma\in O'$ with $P_0'(\sigma)=0$ and $P_0(\sigma)\in O'^\times$; then $\theta=a_2+\mu\sigma$ has $g'(\theta)=\beta P_0'(\sigma)/\mu=0$ and $g(\theta)=\beta P_0(\sigma)\notin O'$ (as $\beta\notin O=O'\cap K$), contradicting Lemma 5.6. If $s_1\in\mathfrak m_O$, then $\mu=\lambda_1$ (in the other branch $s_1=1$) and $P(X)=e_1(X-s_1)\in O[X]$, contradicting (B2). $\square$

The hand proof of Lemma 5.7 was checked numerically on random examples over $\mathbb Q(u)$ by the agent who wrote it (60 polynomials $g$ of degree 2–3; inequivalent good coordinates occurred only with a non-integral critical value).

### 5.4 Proof of Theorem 5.1

*Step 1: every $F-c$ is prime.* $F-c$ is a nonzero non-unit. Suppose it is not prime; take a prime $C_1\mid F-c$ and write $F-c=C_1E$. $E$ is not a unit, so it has a prime factor $C_2$, not associate to $C_1$ by Lemma 2.3(c). By Lemma 2.4(iii) both $V_{C_1}$ and $V_{C_2}$ meet $K$ in $O_c$. Lemma 5.4 gives $(a_i,r_i)$ for $V_{C_i}$, and by Lemma 5.5(E) the pairs $(a_i,\pi^{r_i})$ satisfy the hypothesis of Lemma 5.7. Hence $\pi^{r_1-r_2}\in O^\times$, so $r_1=r_2=:r$, and $b:=(a_1-a_2)/\pi^r\in O$. Then $t_2:=(t-a_2)/\pi^r=t_1+b$, so by Lemma 5.5(Shift) $t_1$ satisfies the hypothesis for $V_{C_2}$ too, and by Lemma 5.5(GU) $V_{C_1}=V_{C_2}$, contradicting Lemma 2.4(v).

*Step 2: $\deg g=1$.* $K\subset A$ and $t\in A$ (Lemma 5.2(a)), so $g'(t)\in A$; by Lemma 5.2(b), $g'(t)^{-1}=J(F,a)/(s(F)j_0)\in A$. By Lemma 5.3 and Step 1, $g'(t)\in K$. As $t$ is transcendental over $K$, $g'$ is constant, and $g=\alpha X+\beta$ with $\alpha\in K^\times$ (characteristic $0$).

*Step 3: $x,y\in K[t]$.* Let $z\in\{x,y\}$; then $z\in A\cap K(t)$. Write $z=f(t)/h(t)$ with $f,h\in K[X]$ and $\deg h$ minimal. If $\deg h\ge1$, let $p$ be an irreducible factor of $h$. If $p\mid f$, cancel it, against minimality. Otherwise $\alpha'p+\beta'f=1$, and from $h(t)z=f(t)$, $1=p(t)\,[\beta'(t)(h/p)(t)z+\alpha'(t)]$; so $p(t),p(t)^{-1}\in A$, and Lemma 5.3 gives $p(t)\in K$, i.e. $\deg p=0$: a contradiction.

*Step 4: $x,y\in k[F,G]$.* By Steps 2 and 3, $z=\tilde f(G)$ for some $\tilde f\in K[X]$. Clearing denominators (Lemma 2.2), $d(F)z=\sum_ib_i(F)G^i$ in $R$ with $0\ne d\in k[X]$; take $d$ of least degree. If $d$ has a root $c$, then the prime $F-c$ divides $\sum_ib_i(F)G^i$ and hence $h(G)$ with $h=\sum_ib_i(c)Y^i$ (as $F-c\mid b_i(F)-b_i(c)$). If $h\ne0$, Lemma 2.3(e) gives $F-c\mid G-\gamma$, against Lemma 2.3(b). So $h=0$, $X-c$ divides every $b_i$, and cancelling $F-c$ lowers $\deg d$. Hence $d\in k^\times$ and $z\in k[F,G]$.

*Step 5.* $F,G$ are algebraically independent (Lemma 2.1), so $k[X,Y]\to k[F,G]$ is an isomorphism, and $k[F,G]=k[x,y]$ by Step 4. $\square$

*Remark 5.8.* In [v1, §4] the case of one pole was settled by a different, shorter argument over $\mathbb C$. The argument above follows the blueprint written for the formalisation; its Lean counterpart is `OnePole.isAut_of_poly_in_generator` (Section 11). It uses Theorem 2.10 only at the valuation ring of Lemma 5.6.

## 6. Laurent form is impossible (Theorem 2L)

**Theorem 6.1 (2L).** *Let $(F,G)$ be a Keller pair. There are no $t\in L$, $n\ge1$ and $p\in K[X]$ with $n<d:=\deg p$, $p(0)\neq0$ and $G\,t^n=p(t)$.*

The hypothesis $K(t)=L$ is not needed. Suppose $t,n,p$ exist. Write $g_i=p_{i+n}$ for $-n\le i\le d-n$, so $G=\sum_ig_it^i$ with $g_{-n}=p(0)\ne0$ and $g_{d-n}=\mathrm{lc}(p)\ne0$, and put
$$\Theta=\sum_i i\,g_it^i=\frac{t\,p'(t)-n\,p(t)}{t^n}.$$
A prime $C$ of $R$ is *vertical* if $C\mid F-c$ for some $c\in k$ and *horizontal* otherwise. For a horizontal prime $q$, the ring $V_q$ of Section 2.3 contains $K$ (Lemma 2.3(e): $q\nmid s(F)$ for $s\ne0$).

### 6.1 The global half

(a) $t\ne0$, and $t$ is transcendental over $K$: otherwise $G=p(t)/t^n$ would be algebraic over $K$, against Lemma 2.1.

(b) *Write $t=a/b$ in lowest terms. Every prime factor of $a$ and of $b$ is vertical.* Clearing denominators, $G\,a^nb^{d-n}=\sum_{i=0}^dp_ia^ib^{d-i}$. If a horizontal $q$ divides $b$ (so $q\nmid a$), then in $V_q$ the left side and every term with $i<d$ lie in $\mathfrak m_{V_q}$ (as $d-n\ge1$ and $p_i\in K\subset V_q$), so $p_da^d\in\mathfrak m_{V_q}$; but $p_d\in K^\times$ and $a$ are units of $V_q$. If a horizontal $q$ divides $a$, the same argument with the terms $i\ge1$ (as $n\ge1$) gives $p_0b^d\in\mathfrak m_{V_q}$, again impossible.

By Lemma 2.3(f), $a\mid s_1(F)$ and $b\mid s_2(F)$ for nonzero $s_1,s_2$. With $bb'=s_2(F)$ and $\mathsf A:=ab'$ we get $t=\mathsf A/s_2(F)$, every prime factor of $\mathsf A$ is vertical (Lemma 2.3(e) for those of $b'$), and $t^{-1}=b\,a'/s_1(F)$ with $aa'=s_1(F)$. Hence $t,t^{-1}\in A=\mathcal S^{-1}R$, and $\Theta\in A$.

(c) *(Keller identity) $j_0\,\mathsf A=J(F,\mathsf A)\,\Theta$.* The derivation $J(F,-)$ of $R$ kills $k[F]$, so it extends to a derivation $D$ of $A$ with $D(c/m(F))=J(F,c)/m(F)$, $D(G)=j_0$, $D(t)=J(F,\mathsf A)/s_2(F)$, $D|_K=0$. Apply $D$ to $G\,t^n=p(t)$ and use $G=p(t)/t^n$: $j_0t^n=(p'(t)-np(t)/t)D(t)$, i.e. $j_0t=\Theta D(t)$; multiply by $s_2(F)$.

(d) *$\mathsf A\mid J(F,\mathsf A)$.* Induct on a prime factorisation of $\mathsf A$: $J(F,C\mathsf A')=J(F,C)\mathsf A'+C\,J(F,\mathsf A')$ and $C\mid J(F,C)$ for vertical primes (Lemma 2.3(d)). Write $J(F,\mathsf A)=H\mathsf A$ with $H\in R$; then
$$j_0=H\,\Theta .\tag{6.1}$$

(e) *$H$ has a vertical prime factor.* If $H$ were a unit, $\Theta=j_0/H\in k$; but $t$ is transcendental over $K$ and $\Theta t^n=tp'(t)-np(t)$, where $Xp'-np$ has the coefficient $(d-n)p_d\ne0$ at $X^d$ with $d\ge1$. So $H$ has a prime factor $C$. Writing $\Theta=Q/s'(F)$ (by (b)), (6.1) gives $j_0s'(F)=HQ$, so $C\mid s'(F)$ and $C$ is vertical (Lemma 2.3(e)). Fix $c$ with $C\mid F-c$ and put $\pi=F-c$, $V=V_C$, $O=O_c=V\cap K$ (Lemma 2.4).

It remains to show $\Theta\in V$: then (6.1) puts $j_0=H\Theta$ in $\mathfrak m_V$ (as $C\mid H$), which is absurd.

### 6.2 Critical values and the local lemma

Let $\Omega$ be an algebraic closure of $K$ and $O'$ a valuation ring of $\Omega$ lying over $O$ (S1a); its residue field $\kappa$ is algebraically closed (Lemma 2.5) of characteristic $0$. Every $z\in K^\times$ is $\pi^e w$ with $e\in\mathbb Z$ and $w\in O^\times\subset O'^\times$ (Lemma 2.4(iii)).

**Lemma 6.2 (CV).** *If $\theta\in\Omega^\times$ and $\sum_iig_i\theta^i=0$, then $g(\theta):=\sum_ig_i\theta^i\in O'$.*

*Proof.* Let $\mu$ be the minimal polynomial of $\theta$ over $K$; then $\mu(0)\ne0$ and $\mu\mid Xp'-np$. Let $\psi:K[X]\to L$, $X\mapsto t$ (injective by 6.1(a)) and $B=K[t,t^{-1}]$. Then $\mu(t)$ is not a unit of $B$: $\mu(t)r(t)t^{-j}=1$ would give $\mu\mid X^j$, so $\mu\sim X$. By (S1b) there is a valuation ring $V'\supset B$ with $\mu(t)\in\mathfrak m_{V'}$; it contains $K$, $t^{\pm1}$ and $G=p(t)/t^n$. It is not plane: otherwise $H\in V'$ and $\Theta=(tp'(t)-np(t))/t^n\in\mu(t)V'\subset\mathfrak m_{V'}$, so $j_0=H\Theta\in\mathfrak m_{V'}$ by (6.1). Theorem 2.10 gives $P\in k[U][T]$ monic in $T$, of degree $e$, with $P(F,G)\in\mathfrak m_{V'}$. Put $\mathcal Z=X^{ne}P(F,p(X)/X^n)\in K[X]$; then $\psi(\mathcal Z)=t^{ne}P(F,G)\in\mathfrak m_{V'}$. If $\mathcal Z(\theta)\ne0$, then $\mu$ and $\mathcal Z$ are coprime and $1\in\mathfrak m_{V'}$. So $P(F,g(\theta))=0$ and $g(\theta)\in O'$ by (S2). $\square$

**Lemma 6.3 (2L.A).** *Let $\Omega$ be algebraically closed, $O'\subset\Omega$ a valuation ring with algebraically closed residue field $\kappa$ of characteristic $0$, and $\pi\in\mathfrak m'\smallsetminus0$. Let $a,b\ge1$ and $\beta_i\in\Omega$ ($-a\le i\le b$) with $\beta_{-a}\ne0\ne\beta_b$, every nonzero $\beta_i$ of the form $\pi^{\nu_i}\cdot(\text{unit of }O')$ with $\nu_i\in\mathbb Z$. Put $\varphi(X)=\sum_i\beta_iX^i$ and assume*

*(CV) for every $\vartheta\in\Omega^\times$ with $\sum_ii\beta_i\vartheta^i=0$, $\varphi(\vartheta)\in O'$.*

*Then either every $\beta_i\in O'$, or $\nu_{\min}:=\min\nu_i<0$ is attained at exactly one index.*

*Proof.* Facts: (F1) $\pi^ew\in O'$ iff $e\ge0$, and $\in\mathfrak m'$ iff $e\ge1$ ($w$ a unit); (F2) if $x\in\Omega$ and $x^q\in O'$ (resp. $\mathfrak m'$) for some $q\ge1$, then $x\in O'$ (resp. $\mathfrak m'$), by (S2); (F3) a polynomial over $\kappa$ with nonzero coefficients in two different degrees has a root in $\kappa^\times$.

Suppose $\nu_{\min}<0$ is attained on a set $I$ with $|I|\ge2$; let $i_1=\min I<i_2=\max I$.

*Case A: $i_1\ne0\ne i_2$.* Pick $j\in I$, $c=\beta_j$. All $\beta_i/c\in O'$, and the reduction of $\varphi/c$ is $\sum_{i\in I}\overline{\beta_i/c}\,\sigma^i$. Lemma 2.8 gives $\sigma_1\in\kappa^\times$ with $\psi'(\sigma_1)=0\ne\psi(\sigma_1)$ for this reduction $\psi$. The polynomial $T(X)=X^{a+1}(\varphi/c)'(X)=\sum_{i\ne0}i(\beta_i/c)X^{i+a}\in O'[X]$ has reduction $\sigma^{a+1}\psi'\ne0$ with root $\sigma_1$; Lemma 2.6 gives $s\in O'$ with $\bar s=\sigma_1$ and $T(s)=0$. Then $s\in O'^\times$, $\sum_ii\beta_is^i=0$, and $\varphi(s)=c\cdot(\text{unit})\notin O'$, against (CV).

*Case B: $i_1=0$.* For $i$ with $\beta_i\ne0$ and rational $\lambda$ put $T_i(\lambda)=\nu_i+i\lambda$. Let $\mathcal P=\{i>0:\beta_i\ne0\}$ and $\mathcal N=\{i<0:\beta_i\ne0\}$ (both nonempty), and for $i\in\mathcal N$, $j\in\mathcal P$ let $\lambda_{ij}=(\nu_i-\nu_j)/(j-i)$, so that $T_i(\lambda)\ge T_j(\lambda)$ iff $\lambda\le\lambda_{ij}$. Choose $j^*\in\mathcal P$ maximising $m(j):=\min_{i\in\mathcal N}\lambda_{ij}$, and $i^*\in\mathcal N$ with $\lambda_{i^*j^*}=m(j^*)=:\lambda_1$. Then: $T_{i^*}(\lambda_1)=T_{j^*}(\lambda_1)=:M_1$; $T_i(\lambda_1)\ge M_1$ for $i\in\mathcal N$; $T_j(\lambda_1)\ge M_1$ for $j\in\mathcal P$ (if $i_j$ attains $m(j)$, then $\lambda_1\ge m(j)=\lambda_{i_jj}$, so $T_j(\lambda_1)\ge T_{i_j}(\lambda_1)\ge M_1$); and $\lambda_1>0$, because for $j_0\in I\smallsetminus\{0\}$ every $i\in\mathcal N$ has $\nu_i>\nu_{j_0}$, so $m(j_0)>0$. Hence $M_1>\nu_{j^*}\ge\nu_0$. Let $q=j^*-i^*\ge2$, $w\in\Omega^\times$ with $w^q=\beta_{i^*}/\beta_{j^*}$, $c=\beta_{j^*}w^{j^*}=\beta_{i^*}w^{i^*}$, and $c_i=\beta_iw^i/c$ for $i\ne0$. Then $c_i^q=(\beta_i/\beta_{j^*})^q(\beta_{i^*}/\beta_{j^*})^{i-j^*}$ is $\pi^{q(T_i(\lambda_1)-M_1)}$ times a unit, with an integer exponent $\ge0$, so $c_i\in O'$ by (F1), (F2); $c_{i^*}=c_{j^*}=1$; and likewise $c/\beta_0\in\mathfrak m'$. The polynomial $T(X)=\sum_{i\ne0}ic_iX^{i+a}\in O'[X]$ has reduction with nonzero coefficients in the degrees $i^*+a\ne j^*+a$, so by (F3) and Lemma 2.6 it has a root $s\in O'^\times$. Then $\vartheta=ws\ne0$ has $\sum_ii\beta_i\vartheta^i=cs^{-a}T(s)=0$ and $\varphi(\vartheta)=\beta_0\bigl(1+(c/\beta_0)\sum_{i\ne0}c_is^i\bigr)=\beta_0\cdot(\text{unit})\notin O'$, against (CV).

*Case B$'$: $i_2=0$.* Apply Case B to $\tilde\beta_i=\beta_{-i}$ (critical points $\vartheta\leftrightarrow\vartheta^{-1}$ with the same values). $\square$

### 6.3 End of the proof

By Lemma 2.4(ii), $t=\pi^r\tau$ with $r\in\mathbb Z$ and $\tau\in V^\times$. Put $\beta_i=g_i\pi^{ri}\in K$ (these $\beta_i$ are unrelated to $\beta=\deg G/\deg F$); then $G=\sum_i\beta_i\tau^i$ and $\Theta=\sum_ii\beta_i\tau^i$. Hypothesis (CV) of Lemma 6.3 holds: if $\vartheta\in\Omega^\times$ and $\sum_ii\beta_i\vartheta^i=0$, then $\theta=\pi^r\vartheta$ satisfies Lemma 6.2. If every $\beta_i\in O'$, then every $\beta_i\in O'\cap K=O\subset V$ and $\Theta\in V$, which is what we needed. Otherwise $\nu_j<0$ is the unique minimum; then $\beta_i/\beta_j\in\mathfrak m_V$ for $i\ne j$, so $\beta_j^{-1}\tau^{-j}G=1+\sum_{i\ne j}(\beta_i/\beta_j)\tau^{i-j}\in1+\mathfrak m_V$, while the left side lies in $\mathfrak m_V$ because $G\in V$ and $\beta_j^{-1}\in\mathfrak m_V$. So $1\in\mathfrak m_V$, a contradiction. $\square$

*Remark 6.4.* The hand proof was refereed once (verdict: accept with presentation fixes, applied). The case $s=2$ of [v1, §5] was proved over $\mathbb C$ with a logarithmic two-form and Chau's theorem; Theorem 6.1 replaces it and needs neither. The Lean counterpart is `RationalFibre.no_laurent_form` (Section 11).

## 7. Poles are rational (proof of Lemma 4.1)

*Notation.* In Sections 7 and 8, $m$ and $N$ are the chart integers of Lemma 3.3 and $g=-v_V(G)\ge1$ is the pole order of $G$ at $V$; this $g$ is unrelated to the polynomial $g$ of Section 5, and $m$ to the exponent in Lemma 2.4(ii).

Let $V$ be a pole place of $G$. As $G\in R$ and $G\notin V$, $R\not\subset V$. So $\min(v(x),v(y))<0$. If $v(y)<v(x)$ we exchange $x$ and $y$ (which changes the sign of $J$); so we may assume $v(x)\le v(y)$ and $v(x)<0$, that is, $x\notin V$ and $y/x\in V$. Since $K\subset V$, every nonzero $h(F)$ is a unit of $V$, so $\bar F$ is transcendental over $k$. Lemma 3.3 and Corollary 3.4 apply: we get $m=-v(x)\ge1$, $\tau$, $V'$, $N$, $c_0,\dots,c_{N-1}$, $\xi$ and the map $\Phi:R\to k[Z][S^{\pm1}]$ ($S\leftrightarrow\tau^{-1}$).

*The two-form identity.* $\partial_S$ and $\partial_Z$ are $k$-derivations of $k[Z][S^{\pm1}]$ and $\Phi$ is a substitution, so by the chain rule
$$\partial_S\Phi F\cdot\partial_Z\Phi G-\partial_Z\Phi F\cdot\partial_S\Phi G=\Phi(J(F,G))\,(\partial_SS^m\cdot\partial_Z\Phi y-0)=m\,j_0\,S^{2m-N-1}.\tag{7.1}$$

*Top terms.* $F\in V$, so $\Phi F=\sum_{e\le0}f_eS^e$, and $\bar F=f_0(\bar\xi)$ (Corollary 3.4); $p:=f_0\notin k$ because $\bar F$ is transcendental. $G\notin V$, so $\Phi G=\sum_{e\le g}g_eS^e$ with $g=-v(G)\ge1$ and $g_g\ne0$. Now $\partial_S\Phi F$ has $S$-degrees $\le-2$ and $\partial_Z\Phi G$ has $S$-degrees $\le g$, so the first product in (7.1) has degrees $\le g-2$; $\partial_Z\Phi F=p'+(\text{degrees}\le-1)$ with $p'\ne0$ (characteristic $0$); $\partial_S\Phi G=g\,g_gS^{g-1}+(\text{lower})$. So the left side of (7.1) is $-g\,p'g_g\,S^{g-1}+(\text{lower})$, with nonzero top coefficient ($k[Z]$ is a domain, $g\ne0$ in $k$). Comparing with the right side,
$$N=2m-g\qquad\text{and}\qquad -g\,p'\,g_g=m\,j_0\in k^\times .$$
The units of $k[Z]$ are the nonzero constants, so $p'\in k^\times$: $p=\alpha Z+\alpha_0$ with $\alpha\ne0$ (here characteristic $0$ is used once more: in characteristic $\ell>0$, $p'$ constant does not force $p$ linear).

*Residues.* Let $f=P/Q\in V$ with $P,Q\in R$, and $e=e_{\rm top}(\Phi Q)=-v(Q)$; then $e_{\rm top}(\Phi P)\le e$, and by Corollary 3.4 the residue of $f$ in $\kappa_{V'}$ is $\theta^P_e(\bar\xi)/\theta^Q_e(\bar\xi)\in k(\bar\xi)$. Since $\bar F=\alpha\bar\xi+\alpha_0$, $k(\bar\xi)=k(\bar F)$, so the residue is $\psi_0(\bar F)$ for some $\psi_0\in k(Z)$; its denominator does not vanish at $\bar F$, so $\psi:=\psi_0(F)\in K\subset V$ and $f-\psi\in\mathfrak m_{V'}\cap L=\mathfrak m_V$. $\square$

*Remark 7.1 (where the hypotheses enter).* $J\in k^\times$ is used only in (7.1); characteristic $0$ in Lemmas 3.2 and 3.3 ($m\ne0$), in $p'\ne0$, $g\ne0$ and "$p'$ constant $\Rightarrow$ $p$ linear"; $k=\bar k$ in Lemma 3.3(c). Neither Theorem IC nor $L=K(t)$ is used. A by-product is the relation $N=2m-g$ at every pole place, which reappears in Lemma 8.1.

*Remark 7.2 (controls).* For the non-Keller pair $F=x^2y^2-x$, $G=y$ ($J=2xy^2-1$) the two geometric poles of $G$ on the generic fibre are conjugate over $K$ (one pole place of residue degree $2$), and the chart gives $p=Z^2$: only the constancy of $J$ fails. Characteristic $0$ cannot be dropped: in characteristic $\ell>0$ the pair $F=x+x^\ell$, $G=y$ has $J=1$, and $G$ has a pole place of degree $\ell$ over $K$; the chart has $m=N=1$ and $\Phi F=Z+Z^\ell$, so $p'=1$ but $p$ is not linear (observed by the referee of Lemma 4.1, who checked it for $\ell=3,5$). The first control was computed exactly over $\mathbb Q$ by the agent who found the proof.

*Remark 7.3 (the formal proof).* The Lean proof (`RationalFibre.PR.lemmaPR`, `PR.lemmaPRStatement_holds`) follows this argument with three changes of route: it normalises the coordinates by a shear $x\mapsto x+ly$ instead of a swap (the same shear serves Section 8, see Remark 8.8(4)); it differentiates in the path ring $k[Z][x^{\mathbb Q}]$ with the operator $x\partial_x$ instead of in $k[Z][S^{\pm1}]$; and it states the residue conclusion as congruences in $V$ rather than as an identification of residue fields. Neither Heitmann's assertion (Remark 4.1A) nor Chau's theorem was used.

## 8. Three poles force $\deg F\mid\deg G$ (Theorem 3P$'$)

### 8.1 The path to a pole

**Lemma 8.1 (PP, path to a pole).** *Let $(F,G)$ be a Keller pair and $V$ a pole place of $G$ with $x\notin V$ and $y/x\in V$. Let $m,N,c_i,\alpha_E=N/m$ be the chart data of Lemma 3.3, $g=-v_V(G)$, $\beta=\deg G/\deg F$, $A_F,A_G$ the functions of Section 3.2 and $\Lambda=A_F+A_G+\alpha-2$. Then $N\ge1$, and:*

*(1) $A_F(\alpha_E)=0$, $A_F$ is strictly decreasing, and $A_F>0$ on $[0,\alpha_E)$; $A_G\ge g/m>0$.*
*(2) The set of zeros of $\Lambda$ in $[0,\alpha_E]$ is nonempty; its least element $x^*$ is rational and $x^*<\alpha_E$.*
*(3) $A_G=\beta A_F$ on $[0,x^*]$.*
*(4) On $[x^*,\alpha_E]$: $\Lambda\equiv0$, $A_G\equiv g/m$, and $A_F$ has slope $-1$. Hence $\deg p_{F,\alpha}=1$ for $\alpha\in(x^*,\alpha_E]$ and $\mathrm{mult}_{c_\alpha}(p_{F,\alpha})=1$ for $\alpha\in[x^*,\alpha_E)$.*
*(5) $N=2m-g$ and $x^*=2-\frac gm\bigl(1+\frac1\beta\bigr)$.*

*Proof.* Choose a grid for $\{F,G\}$ (Section 3.2), refined if necessary to contain any finitely many given rationals; $A_F,A_G$ are convex, piecewise affine, with integer slopes $\le0$ (3.1). By Corollary 3.4 and Lemma 3.7(iii), $A_F(\alpha_E)=-v_V(F)/m=0$ and $p_{F,\alpha_E}=\theta_0$ with $\theta_0(\bar\xi)=\bar F$ transcendental, so $p_{F,\alpha_E}$ is nonconstant. (Here $\kappa_V$ is transcendental over $k$ because $K\subset V$, so Lemma 3.3 applies.) Moreover $N\ge1$: if $N=0$, then $\Phi F=F(S^m,ZS^m)$ has top exponent $m\deg F>0$, against $v_V(F)=0$. The last slope of $A_F$ is $-\deg p_{F,\alpha_E}<0$ (Lemma 3.5(iii)), so by convexity all slopes of $A_F$ are negative, which gives (1) for $F$. $A_G(\alpha_E)=g/m>0$ and the slopes of $A_G$ are $\le0$, which gives (1) for $G$.

By Lemma 3.6, $\Lambda\ge0$. Where $\Lambda>0$, consequence (a) of Lemma 3.6 with $c=c_\alpha$ gives $A_F\,\mathrm{mult}_{c_\alpha}(p_{G,\alpha})=A_G\,\mathrm{mult}_{c_\alpha}(p_{F,\alpha})$, that is, by Lemma 3.5(iii), $A_F\,s^+_G=A_G\,s^+_F$ for the right slopes $s^+$. On a grid interval on which $A_F=a_0+a_1\alpha$, $A_G=b_0+b_1\alpha$, the derivative of $A_G/A_F$ is a constant multiple of $b_1a_0-a_1b_0$, so it vanishes on the whole interval if it vanishes at its left end. Hence $A_G/A_F$ is constant on every interval $[0,\gamma]$ on which $\Lambda>0$ except possibly at $\gamma$, and by continuity it equals $A_G(0)/A_F(0)=\beta$ there. If $\Lambda>0$ on $[0,\alpha_E)$, then $A_G=\beta A_F$ on $[0,\alpha_E)$, and letting $\alpha\to\alpha_E$ gives $g/m=0$: a contradiction. So $\Lambda$ vanishes somewhere in $[0,\alpha_E)$; the zero set of the continuous piecewise affine function $\Lambda$ (rational data) is closed, its least element $x^*$ is rational, $x^*<\alpha_E$, and (3) holds.

At $x^*$, $\Lambda=0$, so by consequence (b) of Lemma 3.6, $c_{x^*}$ is not a common root of $p_{F,x^*}$ and $p_{G,x^*}$. The right slope of $A_F$ at $x^*$ is negative, so $\mathrm{mult}_{c_{x^*}}(p_{F,x^*})\ge1$, hence $\mathrm{mult}_{c_{x^*}}(p_{G,x^*})=0$ and the right slope of $A_G$ at $x^*$ is $0$. By convexity and slopes $\le0$, $A_G$ is constant on $[x^*,\alpha_E]$, equal to $g/m$. On $[x^*,\alpha_E]$, $\Lambda$ then has slope (slope of $A_F$)$+1\le0$, with $\Lambda(x^*)=0$ and $\Lambda\ge0$; so $\Lambda\equiv0$ there and $A_F$ has slope $-1$. The statements on $p_{F,\alpha}$ follow from Lemma 3.5(iii). (5): $\Lambda(\alpha_E)=0$ gives $g/m+N/m-2=0$; and $A_F(x^*)=\alpha_E-x^*$, $A_G(x^*)=g/m=\beta A_F(x^*)$, so $x^*=\alpha_E-g/(m\beta)$. $\square$

The relation $N=2m-g$ recovers the by-product of Section 7 from Lemma 3.6 alone. The agent who found Lemma 8.1 checked items (1)–(5) by exact computation on twelve automorphisms (where every pole place can be computed); if Theorem 1.1 holds, no Keller pair with two or more poles exists to test it on. For the non-Keller pair $F=xy(x-1)$, $G=y$ ($J=2xy-y$) the analogue of (3) fails along the path to the pole at $x=0$: there $\Lambda>0$ throughout and the ratio breaks, because Lemma 3.6 does not apply.

### 8.2 The Gauss valuation of $t$ and its classes

Assume $L=K(t)$. On $K=k(u)$ let $\mathrm{ord}_\infty=-\deg_u$. Define $\zeta$ on $K[t]\smallsetminus0$ by $\zeta(\sum a_it^i)=\min_i\mathrm{ord}_\infty(a_i)$; by (S3) it extends to a valuation of $L$, the *Gauss valuation* of $t$, with value group $\mathbb Z$, $\zeta(u)=-1$, $\zeta(t)=0$. Its residue field is $\kappa_\zeta=k(\bar t)$ with $\bar t$ transcendental over $k$: the residue of $f/h$ ($f,h\in K[t]$ normalised to have $\zeta=0$) is the quotient of their reductions in $k[\bar t]$.

**Lemma 8.2 (classes).** *Let $w$ be a valuation of $L$, trivial on $k$, with $w(u)=-1$. Define classes $C_e=\{w:\ w(t-e)>0\}$ for $e\in k$ and $C_\infty=\{w:\ w(t)<0\}$. Then $w=\zeta$, or $w$ lies in exactly one class; and $\zeta$ lies in no class.*

*Proof.* $w$ restricted to $K$ is $\mathrm{ord}_\infty$: $w(u-c)=w(u)=-1$ for $c\in k$, so $w(h(u))=-\deg h$. The classes are disjoint: $w(t-e)>0$ and $w(t-e')>0$ give $w(e-e')>0$, so $e=e'$; and $w(t-e)>0$ forces $w(t)\ge0$. If $w(t)\ge0$ and the residue of $t$ is not in $k$, it is transcendental over $k$ ($k=\bar k$), and for $a_i\in K$, dividing $\sum a_it^i$ by a coefficient $a_j$ of least value leaves an element whose residue is a nonzero polynomial in the residue of $t$; so $w(\sum a_it^i)=\min w(a_i)=\zeta(\sum a_it^i)$ and $w=\zeta$. Otherwise the residue is some $e\in k$ ($w\in C_e$) or $w(t)<0$ ($w\in C_\infty$). $\square$

### 8.3 Theorem 3P$'$

**Theorem 8.3 (3P$'$).** *Let $(F,G)$ be a Keller pair, $t\in L$ with $K(t)=L$, and $V_0,V_1,V_\infty$ pole places of $G$ with $t\in\mathfrak m_{V_0}$, $t-1\in\mathfrak m_{V_1}$, $t\notin V_\infty$. Then $\deg F\mid\deg G$.*

*Proof.* *Step 0 (common coordinates).* For $l\in k$ the linear change $\sigma_l:(x,y)\mapsto(x+ly,y)$ has Jacobian determinant $1$; it preserves the Keller condition, the degrees, the field $K$ up to the induced automorphism of $L$, and the hypotheses of the theorem. For a valuation ring $V$ of $L$ with $R\not\subset V$, the new coordinate $x_l=x+ly$ satisfies $x_l\notin V$ and $y/x_l\in V$ for all but at most one $l$. Indeed, if $y/x\in V$ (so $x\notin V$) with residue $r$, then $x_l/x=1+l\,(y/x)$ is a unit unless $r\in k^\times$ and $l=-1/r$, and when it is a unit, $x_l\notin V$ and $y/x_l\in V$; if $y/x\notin V$, then $x/y\in\mathfrak m_V$, $x_l/y=x/y+l$ is a unit for $l\ne0$, so $x_l$ has the value of $y$, which is negative, and $y/x_l\in V^\times$. Choose $l$ good for the three places and rename $x_l$ as $x$. From now on $x\notin V_a$ and $y/x\in V_a$ for $a=0,1,\infty$, and $V_a$ has a chart (Lemma 3.3) with data $m_a,N_a,c^{(a)}_i$, path $\psi^{(a)}_\alpha$, functions $A^{(a)}_P$, path valuations $v^{(a)}_\alpha$ (Lemma 3.7) and break point $x^*_a$ (Lemma 8.1).

*Step 1 (normalised path valuations).* For $\alpha\in[0,\alpha^{(a)}_E)$ put $w^{(a)}_\alpha=v^{(a)}_\alpha/A^{(a)}_F(\alpha)$, a $\mathbb Q$-valued valuation of $L$, trivial on $k$, with $w^{(a)}_\alpha(u)=-1$ (Lemmas 3.7 and 8.1(1)). For $f\in L^\times$, $\alpha\mapsto w^{(a)}_\alpha(f)$ is continuous, and piecewise a quotient of affine functions with rational data. At $\alpha=0$, $w^{(a)}_0=-\deg/\deg F$ for every $a$ (Lemma 3.7(ii)). Near $\alpha^{(a)}_E$, $w^{(a)}_\alpha\in C_a$: $v^{(a)}_\alpha(t-a)\to v_{V_a}(t-a)/m_a>0$ (for $a=\infty$ use $t^{-1}$) while $A^{(a)}_F(\alpha)\to0^+$.

*Step 2 (two paths meet $\zeta$).* The valuation $w_0:=-\deg/\deg F$ lies in at most one class (Lemma 8.2). So at least two of $a\in\{0,1,\infty\}$ have $w_0\notin C_a$. For such $a$ let $h(\alpha)=w^{(a)}_\alpha(t-a)$ (resp. $-w^{(a)}_\alpha(t)$ for $a=\infty$); then $h(0)\le0$ and $h>0$ near $\alpha^{(a)}_E$. Let $\alpha_a=\sup\{\alpha:h(\alpha)\le0\}<\alpha^{(a)}_E$. Since $h$ is continuous and piecewise a quotient of affine functions with rational coefficients, $h(\alpha_a)=0$ and $\alpha_a$ is rational (it is a break point or the zero of a rational affine function). If $w^{(a)}_{\alpha_a}$ lay in a class $C_e$ with $e\in k$, $e\ne a$, then $w^{(a)}_\alpha(t-e)>0$ for $\alpha$ near $\alpha_a$ (continuity), which gives $w^{(a)}_\alpha(t-a)=0$ for finite $a$ and $w^{(a)}_\alpha(t)\ge0$ for $a=\infty$, so $h\le0$ near $\alpha_a$ in both cases, against $h>0$ on $(\alpha_a,\alpha^{(a)}_E)$. If $a$ is finite and $w^{(a)}_{\alpha_a}\in C_\infty$, then $h(\alpha_a)=w(t)<0$; and $w^{(a)}_{\alpha_a}\notin C_a$ because $h(\alpha_a)=0$. By Lemma 8.2, $w^{(a)}_{\alpha_a}=\zeta$. *This is the only place where three poles are used:* with two poles only one path is guaranteed to start outside its class.

*Step 3 (residues at $\zeta$).* Fix $a$ from Step 2 and write $\alpha=\alpha_a$, $A_P=A^{(a)}_P$, $p_P=p^{(a)}_{P,\alpha}$. Then $v^{(a)}_\alpha=A_F(\alpha)\,\zeta$, so $\zeta(x)=-1/A_F(\alpha)$, and $d:=1/A_F(\alpha)$ is a positive integer because $\zeta$ is $\mathbb Z$-valued. Let $\iota_a:L\to\operatorname{Frac}\mathcal A$, $y\mapsto\psi^{(a)}_\alpha$; then $\nu\circ\iota_a=v^{(a)}_\alpha=\zeta/d$ (Lemma 3.7(i)). The residue field of $\nu=-\deg_x$ on $\operatorname{Frac}\mathcal A$ is $k(Z)$ (the residue of a quotient of two elements of equal $\deg_x$ is the quotient of their leading coefficients). So $\iota_a$ maps the valuation ring of $\zeta$ into that of $\nu$ and its maximal ideal into the maximal ideal, and induces a field embedding $\kappa_\zeta=k(\bar t)\hookrightarrow k(Z)$, $\bar t\mapsto R_a(Z)$, with $R_a$ nonconstant. Put $\tilde X=$ the residue of $x/u^d$ in $k(\bar t)$ (note $\zeta(x/u^d)=0$). Since $F(x,\psi^{(a)}_\alpha)=p_F(Z)x^{1/d}+(\text{lower})$,
$$\tilde X(R_a(Z))=p_F(Z)^{-d}.\tag{8.1}$$

*Step 4 (if $\alpha_a$ lies beyond $x^*_a$).* Suppose $x^*_a<\alpha_a$. By Lemma 8.1(4), $\deg p_F=1$ and $c_a:=c_{\alpha_a}$ is a root of $p_F$, so $p_F=\lambda(Z-c_a)$ with $\lambda\in k^\times$. By (8.1), $\tilde X\circ R_a$ is a nonconstant rational function whose only pole on $\mathbb P^1(k)$ is $c_a$. Since $R_a:\mathbb P^1(k)\to\mathbb P^1(k)$ is surjective ($k=\bar k$), every pole of $\tilde X$ is $R_a(z_0)$ for a pole $z_0$ of $\tilde X\circ R_a$; so $\tilde X$ has exactly one pole, at $R_a(c_a)$.

*Step 5 ($R_a(c_a)=a$).* Write $t-a=N'/D$ with $N',D\in R$ (for $a=\infty$ use $t^{-1}$). The function $\alpha\mapsto v^{(a)}_\alpha(t-a)$ vanishes at $\alpha_a$ (as $\zeta(t-a)=0$) and is positive just to the right of $\alpha_a$ (as $h>0$ there). By Lemma 3.7(iv), its right slope at $\alpha_a$ is $\mathrm{ord}_{c_a}(p_{N'}/p_D)>0$. At $\alpha_a$, $A_{N'}=A_D$, so $p_{N'}/p_D$ is the image of the residue of $t-a$, namely $R_a(Z)-a$. Hence $R_a(c_a)=a$ (for $a=\infty$: $1/R_a$ vanishes at $c_a$, so $R_a(c_a)=\infty$).

*Step 6 (conclusion).* Let $a\ne b$ be the two indices of Step 2. If both $x^*_a<\alpha_a$ and $x^*_b<\alpha_b$, then by Steps 4 and 5 the unique pole of $\tilde X$ (the same $\tilde X\in k(\bar t)$ for both paths: $x$ and $u$ are common to both charts, and $d=-\zeta(x)$ does not depend on the path) equals $a$ and $b$: a contradiction. So for one of them, say $a$, $\alpha_a\le x^*_a$, and Lemma 8.1(3) gives $A_G(\alpha_a)=\beta A_F(\alpha_a)$, i.e. $\zeta(G)=\beta\,\zeta(u)=-\beta$. As $\zeta$ is $\mathbb Z$-valued, $\beta\in\mathbb Z$, that is, $\deg F\mid\deg G$. $\square$

*Remark 8.4 (where the hypotheses enter).* $J\in k^\times$: only through Lemma 3.6 inside Lemma 8.1 (and Lemma 2.1). Three poles: only Step 2. $L=K(t)$: the Gauss valuation $\zeta$ with value group $\mathbb Z$ and residue field $k(\bar t)$ (Steps 1–6). $k=\bar k$: Lemma 3.3, Lemma 8.2, Step 4. Characteristic $0$: Lemmas 3.2, 3.3, 3.6. The poles need not be known to be rational for Theorem 8.3 itself: its hypotheses give three $K$-rational positions; Lemma 4.1 is used only to reach this configuration (Theorem 4.4).

*Remark 8.5 (controls).* For $F=xy(x-1)$, $G=x+y$ (not Keller), in the generator $t=x$ one has $G=t+u/(t(t-1))$ with poles at $t=0,1,\infty$, $\beta=1/3$ but $-\zeta(G)=1$; what fails is Lemma 8.1, the only step that uses the Keller condition. (For $G=y=u/(t(t-1))$ there are only two poles.) The Lean referee compiled two further controls showing that neither hypothesis of the formal statement of Theorem 8.3 can be dropped: without the Keller condition ($F=xy(x-1)$, $G=x+y$, $s=x$) and without the three poles ($F=y+x^2$, $G=x$, $s=x$) the conclusion fails (Section 11).

*Remark 8.6 (relation to [v1]).* In [v1, §6], the three-pole case was proved over $\mathbb C$ by a topological separation lemma, with Chau's degree ratio as input; Section 10 recalls it. Step 2 above plays the role of the separation lemma, and Lemma 8.1(3) plays the role of the degree ratio: a Keller pair "freezes" the ratio $A_G/A_F=\beta$ along the path until the first point where $\Lambda=0$. The degree ratio of [Cha04] can itself be derived from Lemma 3.6 and the chart (an internal note, refereed once; not used here).

*Remark 8.7.* The referee of the hand proof found no error in the statements. It asked for a proof of Step 0 and for the rationality of $\alpha_a$ (both supplied above, in our words), for the three subcases of Step 2 to be spelled out (done), and it corrected a mislabelled control (the three-pole control is $G=x+y$, Remark 8.5).

*Remark 8.8 (the formal proof).* The Lean proof of Theorem 8.3 (`RationalFibre.ThreeP.theorem3P_holds`, 14 files) follows Steps 0–6, with six departures, each checked on paper by the fidelity referee:

1. Step 3 is not stated with residue fields. Writing $t=P_0/Q_0$ and letting $\tilde X=\mathsf A(t)/\mathsf B(t)$ in lowest terms, the formal proof shows that the coefficient of $x^{1+nq}$ in $x\,\mathsf B_{\rm hom}(P_0,Q_0)-F^d\mathsf A_{\rm hom}(P_0,Q_0)$ along the path vanishes, which is (8.1) with denominators cleared.
2. The root $c_a$ of $p_F$ is taken to be the path coefficient by the right-slope formula, and $\deg p_F=1$ from Lemma 8.1(4), exactly as above; in Lean these are separate lemmas.
3. The case $\alpha_a\le x^*_a$ is handled directly from Lemma 8.1(3), before the single-pole argument.
4. Common coordinates are obtained by one shear $x\mapsto x+ly$ serving all three places (`PR.exists_good`, `totalDegree_shear_symm`), as in Step 0.
5. "$\tilde X$ has a single pole" is used in preimage form: every projective zero of $\mathsf B_{\rm hom}$ is $(N'(c):D(c))$, and one exists.
6. $A_F>0$ on $[0,\alpha_E)$ is derived from Lemma 8.1 items (1)–(4) rather than from convexity alone.

The final Lean statement also uses the Keller condition a second time, weakly (algebraic independence of $F$ and $G$, to see that a generator is transcendental over $K$).

## 9. Shear descent and the proof of Theorem 1.1

**Lemma 9.1 (top forms).** *Let $F,G\in R$ with $J(F,G)\in k$, $\deg F=p\ge1$, $\deg G=q\ge1$ and $p+q>2$. Then $G_+^{\,p}=\lambda F_+^{\,q}$ for some $\lambda\in k^\times$. If $q=lp$ with $l\in\mathbb Z$, then $G_+=\lambda'F_+^{\,l}$ with $\lambda'\in k^\times$.*

*Proof.* $J(F_+,G_+)$ is the homogeneous part of degree $p+q-2>0$ of the constant $J(F,G)$, so it vanishes. Let $\rho=G_+^{\,p}/F_+^{\,q}\in L$, homogeneous of degree $0$. Then $J(F_+,\rho)=0$ (Leibniz rule) and $x\rho_x+y\rho_y=0$ (Euler). The determinant of this linear system in $(\rho_x,\rho_y)$ is $-(xF_{+,x}+yF_{+,y})=-pF_+\neq0$, so $\rho_x=\rho_y=0$ and $\rho\in k$ (characteristic $0$). If $q=lp$, then $(G_+/F_+^{\,l})^p\in k^\times$, so $G_+/F_+^{\,l}$ is algebraic over $k$; as $k$ is algebraically closed in $L$, it lies in $k^\times$. $\square$

**Proposition 9.2 (shear descent).** *Fix $F\in R$ and a property $\mathsf S$ of elements of $R$ such that $\mathsf S(G)$ implies $\mathsf S(G-cF^l)$ for all $c\in k$, $l\ge0$. Suppose that $\deg F\mid\deg G$ for every $G$ with $\mathsf S(G)$ for which $(F,G)$ is a Keller pair. Then $(F,G)$ is an automorphism for every such $G$.*

*Proof.* Induction on $\deg G$. Let $(F,G)$ be Keller with $\mathsf S(G)$; then $\deg F,\deg G\ge1$ (Lemma 2.1) and $\deg G=l\deg F$. If $\deg F+\deg G\le2$, both are of degree $1$ and $(F,G)$ is an affine change of coordinates. Otherwise Lemma 9.1 gives $\lambda'$ with $\deg(G-\lambda'F^l)<\deg G$. The pair $(F,G-\lambda'F^l)$ is Keller with the same Jacobian, satisfies $\mathsf S$, and is an automorphism by induction; since $k[F,G]=k[F,G-\lambda'F^l]$, so is $(F,G)$. $\square$

*Proof of Theorem 1.1.* Let $(F,G)$ be a Keller pair with $F$ a field generator. If $(F,G)$ has polynomial form, it is an automorphism by Theorem 5.1. It does not have Laurent form, by Theorem 6.1. Let $\mathsf S(G')$ be "$(F,G')$ has neither polynomial nor Laurent form". It is preserved by $G'\mapsto G'-cF^l$, since $cF^l\in K$: $G'\in K[t]$ iff $G'-cF^l\in K[t]$, and $G't^n=p(t)$ iff $(G'-cF^l)t^n=p(t)-cF^lt^n$, with the same $n$, the same degree and the same constant term. For a Keller pair $(F,G')$ with $\mathsf S(G')$, Theorem 4.4 gives three poles, and Theorem 8.3 gives $\deg F\mid\deg G'$. By Proposition 9.2, $(F,G)$ is an automorphism. $\square$

The formal proof has exactly this structure (`RationalFibre.keller_fieldGenerator_isAut_split` with `shear_descent`, Section 11). In [v1, Proposition 6.6] the descent was applied to a $G'$ of least degree among the $G-q(F)$; the induction above is the same argument.

## 10. A second proof over $\mathbb C$, conditional on Chau's theorem

This section outlines a second proof over $\mathbb C$, conditional on Chau's theorem (Theorem 10.1, whose printed proofs leave steps to the reader), with full details in the unpublished [v1], refereed by AI agents only; it shares Section 9 and the one-pole case (Theorem 5.1) with the main proof. Lemma 10.2 and the case $s\ge3$ are given as sketches; Lemma 10.2 also uses [EGA IV, 8.8.2, 8.10.5] (not opened). [v1, Appendix A] supplied a complete proof of Theorem 10.1 along Chau's lines, which is not reproduced here. We include it because the two proofs differ in the configurations that matter ($s=2$ and $s\ge3$). Throughout, $(F,G)$ is a Keller pair over $\mathbb C$, $\Phi=(F,G)$, $u=F$, $v=G$.

### 10.1 The normalised target and Chau's theorem

Let $Z$ be the normalisation of $\mathbb A^1_u\times\mathbb P^1_v$ in $L$, $f:Z\to\mathbb A^1_u$ the projection and $W\subset Z$ the part over $\mathbb A^2_{uv}$. By Zariski's main theorem $\mathbb A^2_{xy}$ is an open subset of $W$ [v1, 2.2(a)], and its complement maps onto the set $\mathcal N\subset\mathbb A^2_{uv}$ of points at which $\Phi$ is not proper [Jel93]; $\Phi$ is an automorphism iff $\mathcal N=\emptyset$ [v1, 2.2(d)].

**Theorem 10.1 (Chau [Cha99, Theorem 4.4 (E1)], [Cha04, Theorem 1]).** *Every irreducible component of $\mathcal N$ is the image of a polynomial map $\xi\mapsto(a(\xi),b(\xi))$ with $\deg a\ge1$, $\deg b\ge1$ and $\deg b/\deg a=\deg G/\deg F$.*

[v1, §2] discusses the hypotheses of the two printed statements and the steps their proofs leave to the reader. An AI agent of this project has since derived Theorem 10.1 from the chart of Section 3 (over any algebraically closed field of characteristic $0$); that derivation was refereed once and is not part of this paper. *Consequences* [v1, Cor. 2.4]: the closure of $\mathcal N$ in $\mathbb A^1_u\times\mathbb P^1_v$ does not meet $v=\infty$; and there are $0<\Lambda_1<\Lambda_2$, $\varrho>0$ with $\Lambda_1|c|^\beta\le|b|\le\Lambda_2|c|^\beta$ for all $(c,b)\in\mathcal N$ with $|c|\ge\varrho$, where $\beta=\deg G/\deg F$.

### 10.2 Pole sections

**Lemma 10.2 ([v1, Lemma 3.1]).** *(i) Every point of $Z_\infty=f^{-1}(\mathbb A^1\times\{\infty\})$ has an analytic neighbourhood with coordinates $(u,w)$ in which $1/v=w^e$. (ii) $Z_\infty$ is the disjoint union of $s$ sections $S_1,\dots,S_s$ of $f$; their generic points are $K$-rational points of the generic fibre and are all the poles of $G$ on it.*

*Proof (outline).* Near $(c,\infty)$ the map $Z\to\mathbb A^1\times\mathbb P^1$ is étale off $v=\infty$, because the closure of $\mathcal N$ misses $(c,\infty)$; a finite connected covering of a punctured bidisc is $1/v=w^e$, and $w$ extends across $v=\infty$ by the Riemann extension theorem on normal spaces [GR58, Satz 22]. So $Z_\infty\to\mathbb A^1$ is finite étale, hence trivial. $\square$

So over $\mathbb C$, Lemma 4.1 (in the weaker form "the poles are $K$-rational") follows from Theorem 10.1. With Lemma 10.2, $s$ is the number of poles, $L=K(t)$ for a coordinate $t$ of the generic fibre $\mathbb P^1_K$, and the poles sit at $s$ $K$-rational values of $t$.

### 10.3 The three cases

*$s=1$.* After a Möbius change over $K$ the single pole is $t=\infty$, so $G\in K[t]$ (Lemma 4.3(C1)) and Theorem 5.1 applies. ([v1, §4] instead used the bundle $f_*\mathcal O_Z(S_1)$ and Lemma 3.2 of [v1].)

*$s=2$* ([v1, Lemma 5.1, Proposition 5.2]). Choose $t$ with divisor $[S_1]-[S_2]$ on the generic fibre and define $h\in L^\times$ by $du\wedge dt/t=h\,dx\wedge dy$, i.e. $h=(F_xt_y-F_yt_x)/t$; it does not change if $t$ is multiplied by an element of $K^\times$. *Claim: $h$ has no zero or pole along any irreducible curve $\Gamma\subset\mathbb A^2_{xy}$.* If $F$ is not constant on $\Gamma$, the local ring of $\Gamma$ is a local ring of the generic fibre at a point that is not a pole of $G$; there $t$ is a unit and a coordinate, $dG=g\,dt$ with $g$ a unit (because $dx,dy$ are polynomial combinations of $dF,dG$), and $j_0\,dx\wedge dy=g\,t\,h\,dx\wedge dy$. If $\Gamma$ is a component $C$ of $F=c$, write $t=(u-c)^m\tau$ with $\tau$ a unit at $C$; then $du\wedge d\tau/\tau=h\,dx\wedge dy$, and $\tau|_C$ is not constant: the closure of $C$ in $Z$ meets $Z_\infty$ at a point of exactly one section, where by Lemma 10.2(i) $\tau^{\pm1}$ vanishes. At a general point $z$ of $C$, $(u-c,\tau-\tau(z))$ are local coordinates, so $h$ is a unit at $z$. *End.* The divisor of $h$ on $\mathbb A^2$ is zero, so $h\in\mathbb C^\times$. Since the poles of $G$ are $t=0,\infty$, $G=\sum_ig_i(u)t^i$, and $j_0=h\sum_iig_i(u)t^i$; but $t$ is transcendental over $K$ and the right side has no term of degree $0$ in $t$. So $s\neq2$. (The control $(x^2y+x,\,x+y)$, not Keller, shows that Lemma 10.2 cannot be dropped here [v1, §5, Remark (2)].)

*$s\ge3$* ([v1, Lemmas 6.1–6.3, Proposition 6.4]). Choose $t$ sending three pole sections to $0,1,\infty$ and write $G=N_H(t,u)/D_H(t,u)$ with $N_H,D_H\in\mathbb C[u,t]$ coprime; let $m_H=\deg_uN_H-\deg_uD_H$. For all $c$ outside a finite set, $t$ identifies $Z_c$ with $\mathbb P^1$ and $G|_{Z_c}$ with $H_c=H(\cdot,c)$, which has poles at $0,1,\infty$ [v1, Lemma 6.1, using EGA IV 8.8.2, 8.10.5]. Every finite critical value $b$ of $H_c$ has $(c,b)\in\mathcal N$, because over the complement of $\mathcal N$ the fibre is the smooth curve $F=c$ in $\mathbb A^2$ and $dF\wedge dG\neq0$ [v1, Lemma 6.2]. So for large $|c|$ all finite critical values have size between $\Lambda_1|c|^\beta$ and $\Lambda_2|c|^\beta$. *Separation lemma* [v1, Lemma 6.3]: under these conditions $m_H=\beta$. Sketch: take a connected compact graph $\Gamma$ in the $t$-line, two small circles around $0$ and $1$ joined by an arc, so that $0,1,\infty$ lie in three different components of $\mathbb P^1\smallsetminus\Gamma$; on $\Gamma$, $|H_c|$ is of size $|c|^{m_H}$. If $m_H<\beta$, the disc $|v|<\Lambda_1|c|^\beta$ contains no critical value, so $\Gamma$ lies in one sheet over a closed disc, a closed topological disc whose complement is connected [Hat, Prop. 2B.1] and contains $0,1,\infty$: a contradiction. If $m_H>\beta$, the same argument with a neighbourhood of $v=\infty$ in which the only critical value is $\infty$ puts $\Gamma$ in a disc around a single pole, whose complement contains the two other poles. Hence $\beta=m_H\in\mathbb Z$ [v1, Proposition 6.4]. Proposition 9.2 then finishes as in Section 9.

### 10.4 Comparison

| Step | Sections 4–9 | Section 10 |
|---|---|---|
| poles are $K$-rational | Lemma 4.1 (chart, two-form) | Lemma 10.2 (Chau's theorem, analytic coverings) |
| one pole | Theorem 5.1 | Theorem 5.1 (or [v1, §4]) |
| two poles | Theorem 6.1 (vertical places, critical values) | logarithmic two-form, $h$ a unit |
| three poles | Theorem 8.3 (paths of valuations, Gauss point) | separation lemma and Chau's degree ratio |
| descent | Proposition 9.2 | Proposition 9.2 |

Section 10 is an outline, conditional on Theorem 10.1 (and on [EGA IV] through Lemma 10.2). The full proofs over $\mathbb C$ are in the unpublished [v1], were refereed by AI agents only, and are not formalised. The mathematics of this section was not checked by the referee of this manuscript.

## 11. Formalisation

### 11.1 The statement

The Lean 4 theorem is
```lean
theorem RationalFibre.ThreeP.keller_fieldGenerator_isAut
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G
```
with the definitions (namespace `RationalFibre`)
```lean
abbrev Poly2 (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
def jac (F G : Poly2 K) : Poly2 K := pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G
def IsKeller (F G : Poly2 K) : Prop := IsUnit (jac F G)
def polyMap (F G : Poly2 K) : Poly2 K →ₐ[K] Poly2 K := aeval ![F, G]
def IsAut (F G : Poly2 K) : Prop := Function.Bijective (polyMap F G)
abbrev FunField (K : Type*) [Field K] := FractionRing (Poly2 K)
def IsFieldGenerator (F : Poly2 K) : Prop :=
  ∃ t : FunField K, IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F, t} = ⊤
```
Unfolded: for an algebraically closed field $k$ of characteristic $0$ and $F,G\in k[x_0,x_1]$, if $\partial_0F\,\partial_1G-\partial_1F\,\partial_0G$ is a unit of $k[x_0,x_1]$ and some $t$ in the fraction field satisfies $k(F,t)=k(x_0,x_1)$, then the $k$-algebra endomorphism $x_0\mapsto F$, $x_1\mapsto G$ of $k[x_0,x_1]$ is bijective. This is Theorem 1.1. (A unit of $k[x_0,x_1]$ is a nonzero constant. A bijective endomorphism is an automorphism, and $k[F,G]=k[x,y]$.) An AI referee restated the theorem with all project definitions unfolded to Mathlib and checked that the restatement is accepted by definition. The hypothesis is the field-generator form, not literally "genus $0$" (Remark 1.3).

The short name `RationalFibre.keller_fieldGenerator_isAut` belongs to an older, conditional theorem over $\mathbb C$ (with a structure of unproved geometric inputs) that is still in the library; the unconditional theorem is the one in the namespace `RationalFibre.ThreeP`. The intermediate statement `RationalFibre.ThreeP.theorem3P_holds : Theorem3PStatement k` is Theorem 8.3 with total degrees, and `RationalFibre.keller_fieldGenerator_isAut_of_threeP` derives Theorem 1.1 from it.

### 11.2 Map from the paper to the Lean files

| Paper | Lean declaration (file) |
|---|---|
| Theorem 2.10 (IC) | `RationalFibre.inputIC_of_isKeller` (`IC/Theorem.lean`) |
| Theorem 5.1 (1P) | `RationalFibre.isAut_of_poly_in_generator` (`MainC.lean`, with `B/*`, `OnePole/*`) |
| Theorem 6.1 (2L) | `RationalFibre.no_laurent_form` (`C/Main2L.lean`, with `C/*`) |
| Lemmas 3.1–3.4 (chart) | `Chart/{DVRCore,DVR,Unram,LemmaC,CorC}`; `RationalFibre.Chart.lemmaC_of_baseField` |
| Lemmas 3.5–3.7 (path) | `Path/{Ring,L2Top,L2,L3,PL,KAlg,PPSeq}` |
| Lemma 8.1 (PP) | `RationalFibre.Path.lemmaPP_keller` (`Path/PP.lean`) |
| Lemma 4.1 (PR) | `RationalFibre.PR.lemmaPR`, `RationalFibre.PR.lemmaPRStatement_holds` (`PR/*`) |
| Lemma 4.3, Theorem 4.4 | `RationalFibre.Bridge.poly_of_no_finite_pole`, `RationalFibre.Bridge.laurent_of_poles_zero_inf` (`Bridge/Forms.lean`); `RationalFibre.Bridge.trichotomy` (`Bridge/Split.lean`) |
| Theorem 8.3 (3P$'$) | `RationalFibre.ThreeP.theorem3P_holds` (`ThreeP/*`, 14 files, 3006 lines) |
| Proposition 9.2, Lemma 9.1 | `RationalFibre.shear_descent` (`Main.lean`), `RationalFibre.exists_shear_lowering_degree` (`TopForm.lean`) |
| Proof of Theorem 1.1 | `RationalFibre.keller_fieldGenerator_isAut_split` (`C/MainPatch2L.lean`), `RationalFibre.keller_fieldGenerator_isAut_of_threeP` (`Bridge/FinalPR.lean`), `RationalFibre.ThreeP.keller_fieldGenerator_isAut` (`ThreeP/Statement.lean`) |

The formal proofs depart from the hand proofs at the places listed in Remarks 7.3 and 8.8. Elsewhere the formal proofs follow the blueprints from which Sections 2, 3, 5 and 6 were written; Lemma 3.1's Lean proof and the Lean form of Lemma 3.3 were not compared line by line with the text above.

### 11.3 Size, toolchain, axioms

The import closure of `RationalFibre.ThreeP.Statement` consists of 72 modules of the project with 15,268 source lines in total (count of 7 December 2026 over the module list of the rebuild referee). The count includes files that are imported but whose content is not needed for the final theorem, such as the older conditional assembly `Main.lean` (from which only `shear_descent` is used). The toolchain is Lean `v4.35.0-rc3` with Mathlib at revision `c55e6e786f49471c72fbddbec5415808896aec1e` (as recorded by the rebuild referee). `#print axioms` for the final theorem and for `theorem3P_holds` gives `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `extern` or `opaque` occurs in the 72 files; there is one `set_option maxHeartbeats 1000000` (`C/Vert2L.lean`).

### 11.4 What the referees checked, and what they did not

* *Bridge referee* (assembly). Checked that the definitions mean what they should (by `Iff.rfl` and sanity lemmas: $(x,y)$ and $(x,y+x^2)$ are Keller automorphisms, $(x^2,y)$ and $(x,xy)$ are neither, $x$ is a field generator); that the six-case split is formal and exhaustive; that `Theorem3PStatement` matches the hand Theorem 8.3; and that the remaining input was equivalent to the main theorem only in the unavoidable sense (it proved `threeP_iff_main` in Lean). It also showed, in Lean, that the formal Theorem 8.3 fails without the Keller condition ($F=xy(x-1)$, $G=x+y$, $s=x$) and without the pole hypotheses ($F=y+x^2$, $G=x$, $s=x$). Axiom audit of the bridge; unsafe-construct scan over the then import closure.
* *Fidelity referee* (Theorem 8.3 and the final theorem). Read the 14 `ThreeP` files in full and the statements of the upstream lemmas they use, mapped each step to the hand proof, checked the six departures of Remark 8.8 on paper, checked that no structure is assumed rather than constructed and that the only contradiction comes from the hypotheses, compiled the non-Keller control, and restated the final theorem with definitions unfolded. Verdict: confirmed with remarks.
* *Earlier referees* rebuilt the Lean files of Theorem IC, Theorem 5.1 and Theorem 6.1 from source when they were written. The Lean files of Lemma 4.1 and of the chart and path lemmas were compiled and audited by the referee of Lemma 4.1, but not rebuilt from source at that stage (staleness was judged by timestamps only); the rebuild referee later rebuilt them with all other modules.
* *Not checked by any referee:* the internal proofs of the upstream Lean files `Path/*`, `Chart/*` and `PR/*` were compiled and their statements read, but they were not read line by line (soundness does not depend on this, since they are compiled theorems, but fidelity of intermediate statements to the text above was checked only for the statements used); the Lean toolchain and Mathlib; a kernel replay of Mathlib's compiled files (the 72 project modules were replayed, Mathlib's were loaded as built).
* *Clean rebuild from source.* On 7 December 2026 an AI referee that had not written the proof rebuilt all 72 modules of the import closure from source (every module exit 0; the fresh build outputs are byte-identical to the working ones), confirmed that the final theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and replayed all 72 modules through the kernel checker `leanchecker` (non-fresh mode) without error. Mathlib and the toolchain were used as built and were not replayed; no second kernel was run.

As far as we found (Section 1.2), this is the first formalisation of the rational-fibre case of the plane Jacobian conjecture. It is not a formalisation of the plane Jacobian conjecture, and other plane special cases have been formalised independently.

## 12. Open questions

1. *A specialist reading.* No part of the proof has been read by a human mathematician. The steps we consider most in need of scrutiny are Lemma 8.1 (the "freezing" of $A_G/A_F$), Step 2 and Steps 4–5 of Theorem 8.3, and Lemma 6.3. The literature questions of Section 1.3 (the published [Cha14], [NS02], [Kal93], the residue-field step behind [Hei90, Theorem 2.19]) should be settled at source.
2. *Genus one.* Which parts of the proof survive when the generic fibre of $F$ has genus $1$? Lemmas 3.1–3.7, Lemma 4.1 (in the form "$\kappa_V$ is the image of $K$") and Lemma 8.1 use no property of the generic fibre; Theorem 2.10 holds for any algebraically independent $F,G$. The hypothesis $L=K(t)$ first enters in Corollary 4.2 and in the Gauss valuation $\zeta$ of Section 8.2. So in every genus every pole of $G$ is a $K$-rational point of the generic fibre $X_\eta$, and along the path to each pole the ratio $A_G/A_F$ is frozen up to $x^*$. What replaces the Gauss point of $t$ and the classes $C_e$ on a curve of genus $1$? (Known: Friedland [Fri99, Corollary 5.2] excludes genus $\le1$ when all fibres are irreducible; results of this project in genus $1$, all conditional or refereed once, are not part of this paper.)
3. *Two poles without Theorem 6.1.* With two poles one path still meets $\zeta$, and Steps 3–5 of Theorem 8.3 give: either $\beta=-\zeta(G)$, or $\tilde X$ has a single pole, at the far pole. Does this, with Lemma 4.1, give a second proof of Theorem 6.1?
4. *A numerical constraint.* Lemma 8.1(5) and $x^*\ge0$ give $g/m\le2\beta/(\beta+1)$ at every pole place. An AI agent of this project derived from it a bound on the geometric degree, $[L:k(F,G)]\le2\deg F\deg G/(\deg F+\deg G)$ (refereed once; not part of this paper). Is it known?
5. *Heitmann's Theorem 2.19.* Its hypotheses are now known: like all of [Hei90, 2.15–2.23] it assumes a minimal counterexample over $\mathbb C$, not irreducible fibres, and the corrigendum [Hei93] leaves it unchanged. Open: where exactly [Hei90] proves the rationality of the poles asserted in the proof of its Theorem 2.5 (Remark 4.1A), and whether that argument extends beyond the minimal-counterexample setting.
6. *Positive characteristic.* Lemma 4.1 fails in characteristic $\ell$ (Remark 7.2). Which other steps fail, and is there a counterexample to Theorem 1.1 in characteristic $\ell$ with $\ell\nmid\deg F\deg G$?
7. *Kernel replay.* The 72 project modules were replayed through `leanchecker` in non-fresh mode (Section 11). A fresh-mode replay that includes Mathlib, and a check by a second, independent kernel, have not been done.

## Status and scope

*Kind of proof.* Theorem 1.1 and every numbered statement in Sections 2–9 are hand proofs; Section 10 is a second, conditional proof. The proof of Sections 2–9 is also a Lean proof (Section 11). Exact computations on examples were made by the agents for several lemmas (Lemmas 5.7 and 8.1, Lemma 4.1, the controls); they support the proof and prove nothing.

*Review.* The hand proofs were written by AI research agents (Anthropic Claude), from earlier work by AI agents (OpenAI Codex and Anthropic Claude). AI agents only. The hand proofs from which Sections 2–9 were written (Theorem IC, Theorem 1P, Theorem 2L, the chart lemmas, Lemma PR, Lemma PP, Theorem 3P$'$) were each read by one AI referee (verdicts 'holds' or 'holds with corrections', corrections incorporated). The text of this manuscript was then read by one further AI referee (verdict 'holds with corrections'; no mathematical error found in Sections 2–9; the corrections are incorporated). Several arguments appear here in hand form for the first time: Lemma 4.3 and Theorem 4.4 (previously only in Lean), the proof of Lemma 8.1 as written, Steps 0 and 2–4 of Theorem 8.3 in the form given, and the bound in Lemma 5.4; these have been read by that one referee only. Proposition 9.2 is the classical shear descent in the form of the Lean `shear_descent`; its text has likewise been read by that referee only. The Lean proofs were checked by AI referees as described in Section 11.4. **No specialist and no human mathematician has reviewed any part of it; a specialist reading is owed.**

*Scope.* Fields: algebraically closed of characteristic $0$. Dimension two, Jacobian a nonzero constant, first coordinate a field generator. Nothing is claimed about positive genus, positive characteristic, or the Jacobian conjecture in general.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

* [Ass18] A. Assi, *The plane Jacobian conjecture for rational curves*, arXiv:1807.03991, versions 1–2 (2018); withdrawn in version 3 (2019).
* [Cha99] Nguyen Van Chau, *Non-zero constant Jacobian polynomial maps of $\mathbb C^2$*, Ann. Polon. Math. 71 (1999), 287–310.
* [Cha04] Nguyen Van Chau, *Note on the Jacobian condition and the non-proper value set*, Ann. Polon. Math. 84 (2004), 203–210; arXiv:math/0305088.
* [Cha08] Nguyen Van Chau, *Plane Jacobian conjecture for simple polynomials*, Ann. Polon. Math. 93 (2008), 247–251; arXiv:0711.3894.
* [ChaV1, ChaV2] Nguyen Van Chau, *Plane Jacobian conjecture for rational polynomials*, arXiv:0804.3172v1 (April 2008) and v2 (December 2008); replaced by [Cha10]. See also arXiv:0801.4138 (withdrawn).
* [Cha10] Nguyen Van Chau, *Plane Jacobian conjecture for rational polynomials*, arXiv:0804.3172v3 (23 May 2010). Theorem and section numbers refer to this version.
* [Cha14] Nguyen Van Chau, *Jacobian pairs of two rational polynomials are automorphisms*, Vietnam J. Math. 42 (2014), no. 3, 401–406, doi:10.1007/s10013-014-0088-9. (Not opened; differs from [Cha10] in title and references.)
* [CND19] P. Cassou-Noguès and D. Daigle, arXiv:1906.08614 (2019); Definition 1.1 and Remark 1.4 read on ar5iv by the literature scout. (Title not recorded here.)
* [EGA IV] A. Grothendieck, *Éléments de géométrie algébrique IV, troisième partie*, Publ. Math. IHÉS 28 (1966), §8. (Not opened; used only in Section 10 via [v1].)
* [Fri99] S. Friedland, *Monodromy, differential equations and the Jacobian conjecture*, Ann. Polon. Math. 72 (1999), 219–249.
* [GR58] H. Grauert and R. Remmert, *Komplexe Räume*, Math. Ann. 136 (1958), 245–318.
* [Har77] R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977. (Theorem I.1.3A checked in an obtained copy.)
* [Hat] A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
* [Hei90] R. Heitmann, *On the Jacobian conjecture*, J. Pure Appl. Algebra 64 (1990), 35–72. [Hei93] Corrigendum, J. Pure Appl. Algebra 90 (1993), 199–200. (Corrigendum read in full; [Hei90] read from a text extract, see Section 1.3. Obtained copies.)
* [Jel93] Z. Jelonek, *The set of points at which a polynomial map is not proper*, Ann. Polon. Math. 58 (1993), 259–266.
* [JL] Z. Jelonek and M. Lasoń, *Quantitative properties of the non-properness set of a polynomial map*, arXiv:1411.5011v2.
* [Joe10] D. Joe, Bull. Korean Math. Soc. 47 (2010), 211–219. (Read by the literature scout; Theorem 6, p. 216.)
* [Kal93] S. Kaliman, *On the Jacobian conjecture*, Proc. Amer. Math. Soc. 117 (1993), 45–51. (Not opened.)
* [Le07] Lê Dũng Tráng, *The Jacobian conjecture for rational polynomials*, Acta Math. Vietnam. 32 (2007), 295–301. (Read by the literature scout.)
* [Le08] Lê Dũng Tráng, *Simple rational polynomials and the Jacobian conjecture*, Publ. Res. Inst. Math. Sci. 44 (2008), 641–659. (Read by the literature scout.)
* [LW94] Lê Dũng Tráng and C. Weber, *A geometrical approach to the Jacobian conjecture for $n=2$*, Kodai Math. J. 17 (1994), 374–381. (Read in full.)
* [LW95] Lê Dũng Tráng and C. Weber, *Polynômes à fibres rationnelles et conjecture jacobienne à 2 variables*, C. R. Acad. Sci. Paris 320 (1995), 581–584. (Not opened.)
* [Mat86] H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge University Press, 1986. (Theorems 9.1, 9.2, 10.2, 10.3 checked in an obtained copy.)
* [NN98] W. D. Neumann and P. Norbury, *Nontrivial rational polynomials in two variables have reducible fibres*, Bull. Austral. Math. Soc. 58 (1998), 501–503.
* [NS02] A. Némethi and I. Sigray, *On the monodromy representation of polynomial maps in $n$ variables*, Studia Sci. Math. Hungar. 39 (2002), 361–367. (Not opened.)
* [Raz79] M. Razar, *Polynomial maps with constant Jacobian*, Israel J. Math. 32 (1979), 97–106. (Read in full from an obtained copy.)
* [Sig08] I. Sigray, PhD thesis, Eötvös Loránd University, Budapest, 2008. (Read by the literature scout.)
* [Stacks] The Stacks project, tag 03RD (not opened).
* [Sti] H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009. (Not opened; mentioned for orientation only.)
* [v1] D. Kiselev, *Plane Keller maps with one coordinate of rational generic fibre*, version 1, 6 December 2026, unpublished manuscript, distributed with this version as `first-version-v1.pdf`.
