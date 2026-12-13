Model: GPT-6 Astra (Codex). Reasoning effort: xhigh.

# K10 — accepted canonical ordinary mathematical proof

## Amendment 2026-11-08 (Fable review folded in)

Model: GPT-6 Astra (Codex). Reasoning effort: xhigh. Date checked with `date -Is`: `2026-11-08T23:29:30+01:00`.

The independent zero-context Fable review, `~/s6-notes/review/algebra-K10-FABLE-REVIEW.md`, has SHA-256 `5b4b50f70373269b206a5b1b57d188edd4191da191833c8ce46829542ceae998` and verdict **ACCEPT WITH LISTED CORRECTIONS (2)**, both wording/scope. Both corrections are incorporated; **rejected corrections: none**. The pre-amendment accepted textbook has SHA-256 `5d380471e1954c418c1af34850be56d5e210d79aa9dd06dd6b353d292cd9313d`.

- Correction 1: P001, P002, P033f, P037 and P042 now state that first-choice puncture compatibility has been adopted. The exact replacement paragraph from the review is in P033f.
- Correction 2: P019 contains the review's replacement text fixing the complement and both bases and excluding complement independence. P042 names the splitting with its bases and the fan with its edge directions.
- Added P042a is the requested single scope remark for the papers: complement transvections, the scalar edge-direction condition, the native centralizer shear, and the non-scalar change from the landed complement to the filling-vector complement. It supplies no new theorem or hypothesis.

**Every changed existing proof paragraph:** P001, P002, P019, P033f, P037, P042. **Only added proof paragraph:** P042a. All other accepted proof paragraphs and their order are preserved byte-for-byte. The earlier acceptance record below is preserved as history; its pending-amendment wording is superseded by this amendment.

The puncture amendment landed at `a772addc4879c5b628632d89b77eeaabc8c03b61`, an ancestor of the inspected seat HEAD `b284e6783c38a2d6cce47e8a528e4df9f2dc7d62`. Its landed declarations are `C5CorrectedFilling.PunctureCompatible`, `native_filled_comparison_puncture_exists`, `initialPunctureComparison`, `initialComparison` (the value of that same subtype choice), and `initialComparison_punctureCompatible`. C5 and C6 are re-frozen at `fc226c86b6dabb074216e3573645f6bfe739a4119f55c379230edfa74909365f` and `3e818bed34ce97db60c3f5b716f5f800c33036c98b0903e58cad971cdb5a0bdf`. This closes S5-C6-PC; K10's typed alignment remains separate.

Fable §6's canonical-quotient-per-radius and canonical-complement proposals are **not adopted**. Their full reasoning is retained in the decomposition's not-commissioned register. The K10 ledger and all supplier ledgers are untouched.

### Original acceptance record (preserved)

2026-11-08. Accepted after the second independent ordinary mathematical review, **ACCEPT WITH LISTED CORRECTIONS**, with its one numbered correction and the coordinator-adopted §6 proof incorporated. This accepts ordinary mathematics at the revised K10 scope; it does not certify implementation or identity with the old selected C6 value. Paragraph labels and proof order are retained, with sub-labels for the added comparison steps.

| Artifact | SHA-256 |
|---|---|
| Reviewed rewritten draft: `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK_DRAFT.md` | `6c45f3bf99e6f3dcbbcfb176385c73432b63bcaff2db587c92bfa3092865ad54` |
| Historical first REJECT review: `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK_REVIEW.md` | `d9900dd1f53c52b165fcc9f750c443876170b09ba533ed9124c95484b3e809f8` |
| Governing second review: `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK_REVIEW_2.md` | `379dc4883456537b3e193616781520f422277af21b73f305f2abd8bb06a0730d` |

The preserved first draft `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK_DRAFT_v1.md` has SHA-256 `475c04bc61f951b9001b2241c12056b1ff77fcf2f50eb904ef1c19e42d2b919a`. The first review's six corrections were resolved in the rewrite and are retained here as follows.

| Review and correction | Resolution in the canonical text |
|---|---|
| First review 1 — puncture-marked comparison | P026–P029 fix the quotient and puncture; P029a gives the sign bridge; P033a retains (PC); P033b–P033e prove the two filled biholomorphisms, (R1) and the gluing square; P036–P039 evaluate and compare the compatible selections. P033f states the exact first-choice boundary. |
| First review 2 — comparison over literal p₀ | Resolved **by coordinator-authorized scope removal**, not by a proof: P001–P002/P041; P038 proves the equation over p_D and distinguishes p₀. The first review's Rank 3 is preserved verbatim as not commissioned in decomposition §5. |
| First review 3 — factor-freeness | P003–P004 make the property mandatory and prove its certificate; P010/P023/P025/P042 retain it. |
| First review 4 — periods versus completion | P010/P023 specify the fixed curve, cusp and compact truncations; P024–P025 give the general local theorem and the effective finite-rotation premise; P026/P032 require positive rank. The second review's residual holomorphic-action correction is incorporated below. |
| First review 5 — native label inversion | P029a proves (S), including the unchanged exponential representative; P033–P033e use it. |
| First review 6 — full-dimensional toric height | P011 gives the full-dimensional product and lower-dimensional unit factor; P011a/P026 retain the hypotheses. |
| Second review 1 — biholomorphic base action | The exact replacement action sentences are in P023 and P025; the exact input-summary addition is in P042. Covariance alone is not a holomorphic-action hypothesis. |

Coordinator rulings incorporated: the first review's Rank 1 (canonical quotient and puncture before relative deformation) remains P026–P029/P033–P037; Rank 2 (one logarithmic estimate, including the whole pure tube) remains P011a–P012/P027–P028; literal-p₀ comparison (30) stays outside scope. The second review's §6 is now the **primary argument** in P033b–P033e: retain (PC) at the first choice, derive biholomorphicity of its quotient presentation and of the existing smaller-cap embedding, then recover the square. S5-C6-PC is narrowed to that first puncture property; the first extra Bihol field and the stronger second choice are deleted from the request. The residual C6 N11 amendment, with its field and replacement text, is in decomposition §3.6.

**Rejected corrections: none.** Existing paragraphs changed relative to the reviewed rewritten draft: P001, P023, P025, P033a, P035, P036, P037, P039, P042. Added sub-paragraphs: P033b, P033c, P033d, P033e, P033f. The opening historical rewrite notice is replaced by this acceptance record; all other proof paragraphs retain their text and order. No supplier ledger or repository source is amended by this document.

# Realization of marked affine and periodic toric data

FREE means independent of the particular native lattice; CHARGED means a native substitution or a named native supplier. Assertions about an atlas mean assertions about its maximal atlas. The companion decomposition records the inspected formal statements and the remaining formal work.

**P001 — Conventions and the scope of comparison [CHARGED].** We retain the ordered lattice basis \((e_\gamma,e_u,e_w,e_\delta)\), its dual \((\gamma,u,w,\delta)\), rightmost-first composition, \(a_0=(a_1a_2)^{-1}\), \(T_i=(A_i^{-1})^{\mathsf t}\), the native radial collar and \(R=1/2\). Pullback by the torus map is instead \(A_i^{\mathsf t}\). Write \(N_\Lambda=M-I\), never an unqualified nilpotent. The **positive** polynomial is \(k(s)=sc_0+s(s-1)N_\Lambda c_0/2\); both real and holomorphic untwisting subtract it. Write \(\nu\in\Lambda\) for the attachment vector, \(S_\nu\) for its positive winding shear, and attach on the cap side by \(fS_\nu^{-1}\). Thus the paper's \(f\circ s_\ell\) means \(s_\ell=S_{\ell e_\gamma}^{-1}\). The logarithmic block is \(B_c=-B_0\), and P029a gives the required label inversion against the positive-block native action. These equations fix the dictionary without changing the peripheral generator or marking.

The analytic comparison is over the new projection \(p_D\) on the native carrier: \(p_DQ_D=p_{Y_D}\). The coordinator's ruling of 8 November removes comparison (30) over the literal native projection \(p_0\) from K10. We keep the native radial collar and do not identify \(p_D\) with \(p_0\). P041 states exactly what the papers' stronger literal-projection wording would additionally require. The compatible selected construction proved below uses a fixed explicit cap and puncture; the first C6 selection carries (PC) by its adopted definition (P033f). No equality with the old unconstrained selection is assumed.

**P002 — Conclusions and supplied mathematics [FREE/CHARGED].** Finite integral data satisfying factor-freeness give a topological and smooth assembly. A full extendible admissible period germ gives an intrinsic analytic assembly over the fixed compactified base. We prove the affine quotient, finite-neighborhood, gluing, naturality, native topological evaluation and zero-member smooth evaluation. For the native constructed admissible-constant family we first fix the canonical corrected quotient and exponential puncture, then choose a relative equal-height deformation and a supported exterior correction. The two-piece gluing theorem evaluates this intrinsic assembly on the existing native carrier. For the canonical C6 data the same theorem evaluates their selected gluing and identifies it with our intrinsic assembly: the first C6 selection carries (PC) by its adopted definition (P033f).

We use K1 outputs (i)–(iii): marked-extension reconstruction, simultaneous splitting change and affine deck extension; K3: polynomial untwisting and the full translation-winding classification; K4 synthesis outputs N4–N6: native affine action, cusp marking and retained diagram; C1: holomorphic covering quotients and open-cover atlases; C2: period atlases; C3–C4: the native constructed periods and their finite restrictions; C5: corrected periodic quotient families and relative deformation at fixed height; C6: the direct two-cover atlas and quotient evaluation for any admissible local comparison data. Their mathematical hypotheses are stated below, and exact source interfaces are recorded in the decomposition. No other analytic threefold or homology vanishing is an input. The intrinsic assembly is available for every extendible germ with the stated fixed-base hypotheses; the comparison identified with the native C3–C6 construction is stated for its constructed family, not advertised as a landed theorem for all germs.

## Finite affine data and their quotients

**P003 — The small affine datum [FREE definition].** Let \(m_1,m_2\ge2\), \(G=C_{m_1}*C_{m_2}\), and let \(S\) be a nonempty Hausdorff second-countable smooth manifold with a smooth \(G\)-action. Assume compact transporters are finite: for compact \(K,L\subset S\), only finitely many \(g\) satisfy \(gK\cap L\ne\varnothing\). Let \(\Lambda\) be a finite-rank free abelian group, \(E=\mathbb R\otimes_{\mathbb Z}\Lambda\), and \(T=E/\Lambda\). Give automorphisms \(A_i\), vectors \(v_i\), and equations \(A_i^{m_i}=1\), \(A_iv_i=v_i\). Assume, for each \(i\), that there exists an integral linear form \(\chi_i:\Lambda\to\mathbb Z\) with \(\chi_iA_i=\chi_i\) and \(\gcd(\chi_i(v_i),m_i)=1\). Its choice need not be retained in the marked datum: the existence property is mandatory, and the quotient formula does not depend on a choice of certificate. A common invariant character is one sufficient certificate. Alternatively one may assume directly that each induced cyclic factor action on \(T\) is free; P004 proves the displayed criterion for that hypothesis. The action on \(S\) need not be faithful, and its dimension need not be two.

**P004 — Affine cyclic freeness [FREE theorem; corrected A04 Theorem 2, first part].** Put \(c_i=v_i/m_i\) in \(E\) and \(g_i[x]=[A_ix+c_i]\). These are diffeomorphisms of \(T\), satisfy \(g_i^{m_i}=1\), and generate a \(G\)-action. Every nonidentity element of each cyclic factor acts freely. Indeed induction gives \(g_i^j[x]=[A_i^jx+jv_i/m_i]\). At \(j=m_i\) this equals \([x]\). If \(0<j<m_i\) fixed \([x]\), then \((A_i^j-I)x+jv_i/m_i\in\Lambda\). Applying the real extension of \(\chi_i\) gives an integer \(j\chi_i(v_i)/m_i\). Coprimality forces \(m_i\mid j\), a contradiction. The two homomorphisms from the cyclic factors therefore extend uniquely by the free-product universal property. Notice that exact order of \(A_i\) is unnecessary; exact order of \(g_i\) follows from freeness.

**P005 — Freeness of the entire diagonal action [FREE theorem].** A finite-order nonidentity element of a free product is conjugate into a factor. Here is the normal-form argument needed for this fact. Conjugating a reduced word whose first and last syllables lie in the same factor shortens it after combining those syllables; repetition gives either a one-syllable word or a cyclically reduced word with first and last syllables in different factors. Powers of the latter word have no cancellation at the joins, so have unbounded positive length and cannot be the identity. Thus finite order forces a one-syllable conjugate. Now an element fixing \((z,t)\in S\times T\) fixes \(z\). Its powers lie in the stabilizer of \(z\), which is finite by the compact-transporter condition applied to \(\{z\}\). The normal-form fact and conjugation reduce its fixed point to a nonidentity factor element fixing a torus point. P004 excludes that. The diagonal action is free. Compact transporters on \(S\times T\) are finite because their images under projection to \(S\) have finite transporters. This proves proper discontinuity, with no additional assertion about base stabilizer types required.

**P006 — Quotient charts and separation [FREE theorem].** For a free action with finite compact transporters on a locally compact Hausdorff manifold, every point has an open neighborhood disjoint from all its nonidentity translates. To prove this, choose a compact neighborhood \(K\) of the point \(x\). Only finitely many \(g\) return \(K\) to itself. For each nonidentity such \(g\), separate \(x\) and \(gx\), and intersect the resulting neighborhoods and their inverse translates. Intersect also with the interior of \(K\). The resulting neighborhood has the required property. The orbit map is open: the inverse image of the image of an open set is its union of translates. It restricts on each such neighborhood to a homeomorphism onto an open subset of the quotient.

The quotient is Hausdorff. For points in different orbits, choose compact neighborhoods upstairs. There are finitely many possible returning elements between them; shrink the two neighborhoods to exclude each of these finitely many unwanted incidences. Their saturated open images are disjoint. Images of a countable base upstairs form a countable base downstairs. Transport smooth charts through the local quotient homeomorphisms. On a sufficiently small overlap, two lifts differ by one fixed group element, so their transition is smooth. These charts give the unique maximal smooth atlas making the quotient map a local diffeomorphism. The identical proof works for biholomorphic actions and gives a complex atlas. In particular
\[
 O(D)=(S\times T)/G
\]
is a smooth manifold of dimension \(\dim S+\operatorname{rank}\Lambda\). This concludes A04 Theorem 2 in greater base generality.

**P007 — The affine extension and quotient in two stages [FREE theorem].** Form the group generated by lattice translations and the pairs \((a_i,x\mapsto A_ix+c_i)\) in \(G\times\operatorname{Aff}(E)\). Denote it by \(\widetilde G\). Projection to \(G\) is onto, and
\[
 1\longrightarrow\Lambda\longrightarrow\widetilde G\longrightarrow G\longrightarrow1,
 \quad \widetilde a_i^{m_i}=t_{v_i},\quad
 \widetilde a_i t_\lambda\widetilde a_i^{-1}=t_{A_i\lambda}.
\]
The kernel consists exactly of translations: move translations to the left using the displayed conjugation relation, and reduce the projected word to free-product normal form. A cancellation of a full factor power contributes only an integral translation. A projected identity therefore leaves just such a translation. Distinct lattice translations act differently on \(E\), giving injectivity at the left. This also proves the usual presentation: a word acting trivially in the pair group reduces to a zero translation.

The map \((z,x)\mapsto[z,[x]]\) has exactly the \(\widetilde G\)-orbits as fibres. One implication follows on generators; for the other, lift the word witnessing equality in the torus quotient and correct its final difference by a lattice translation. Both quotient maps are open, including \(E\to T\), so the induced bijection
\[
 (S\times E)/\widetilde G\ \longrightarrow\ (S\times T)/G                 \tag{1}
\]
is a homeomorphism. The lifted action is free: its projected element fixes a point of \(S\times T\), hence is the identity, and then a fixing translation is zero. It is properly discontinuous: only finitely many projected elements return compact base sets; for a fixed projected element any two lifts differ by a lattice translation, of which only finitely many return compact fibre sets. The quotient smooth charts prove that (1) is a diffeomorphism. If the base action is faithful, this pair group identifies with its image in the homeomorphisms of \(S\times E\). That last hypothesis is needed only for this identification with a group of transformations.

**P008 — Precisely invariant neighborhoods [FREE theorem; A04 Theorem 3].** Let \(z\in S\), \(H=G_z\). There is an \(H\)-invariant open neighborhood \(U\) of \(z\) such that \(gU\cap U\ne\varnothing\) implies \(g\in H\). The proof repeats P006, omitting the elements of \(H\) from the finite exclusions, then intersects the finitely many translates by \(H\). When the action is isometric and sufficiently small closed balls about \(z\) are compact, all sufficiently small balls work: exclude each of the finitely many positive distances \(d(z,gz)\), \(g\notin H\), by taking less than half their minimum. The map
\[
 (U\times T)/H\longrightarrow O(D),\qquad [u,t]\longmapsto[u,t]          \tag{2}
\]
is an open embedding. Equality of two images gives a group element carrying one representative to the other; precise invariance puts it in \(H\), proving injectivity. Openness follows from the open orbit maps and the open inclusion \(U\times T\subset S\times T\). Its image is exactly the inverse image of the base neighborhood \(U/H\).

The fibre over \([z]\) is \(T/H\). This is a homeomorphism, not just a set bijection: the induced continuous bijection has compact source \(T/H\) and Hausdorff target, since the latter is a subspace of the Hausdorff open quotient. A continuous bijection from a compact space to a Hausdorff space is closed and hence a homeomorphism. For \(U'\subset U\), the inclusions in (2) commute literally on representatives. Consequently no selected radius is part of the completed object. The collection of these neighborhoods is cofinal under shrinking.

**P009 — Affine functoriality [FREE theorem].** An integral isomorphism \(u:\Lambda\to\Lambda'\) with \(uA_i=A_i'u\) and \(uv_i=v_i'\) gives \((z,[x])\mapsto(z,[u_\mathbb R x])\). It is equivariant, has the similarly equivariant inverse, and descends to a diffeomorphism of open quotients over \(S/G\). On the universal-fibre presentation it conjugates translations and both affine lifts, so the square with (1) commutes. It carries every map (2) to the corresponding map for the same base neighborhood. Identity and composition hold on representatives and therefore on quotients. More generally the same proof permits a specified equivariant base diffeomorphism. Only isomorphisms are asserted; no extension of arbitrary lattice maps over a fan is implicit.

## The marked cusp and gluing

**P010 — Fixed base and finite cusp data [CHARGED base; FREE cusp algebra].** For global completion fix \(S=\mathbb H\) with the native proper biholomorphic \(C_3*C_4\)-action, its marked finite orbits, a precisely invariant cusp horoball, positive generator \(\zeta\mapsto\zeta+1\), and its Hausdorff compact complex curve compactification. The complements of sufficiently small cusp discs are compact truncations of the base. At each marked finite point the indicated cyclic stabilizer acts effectively by a primitive rotation in a local complex coordinate. These are supplied native base theorems. A generic completion theorem may instead assume a connected complex curve with exactly these proper-action, cusp and compact-truncation properties. A general connected complex manifold alone does not supply them. Retain a rank-four lattice and the affine datum of P003, including its factor-freeness hypothesis. Set \(g=2\) for this fixed native completion. For the cusp algebra set \(M=(A_1A_2)^{-1}\). Retain a decomposition \(\Lambda=U\oplus L\), with ordered bases of both rank-two summands, and require
\[
 M(z,y)=(z,y+Bz),\qquad B:U\xrightarrow{\sim}L.
\]
Retain the periodic fan whose maximal height-one simplices are
\[
 (a,b),(a+1,b),(a,b+1),\qquad
 (a+1,b),(a,b+1),(a+1,b+1)                              \tag{3}
\]
for \((a,b)\in\mathbb Z^2\), in the chosen basis of \(L\). Finally retain \(\nu\in\Lambda\), an attachment representative. These are finitely many integers and equations, together with one fixed finite periodic combinatorial rule. The base and radius convention are fixed background. No invariant alternating form, Noether splitting vector, residue orbit or analytic function is used by the construction of the space. They can be retained as decorations whose forgetful map precedes realization.

In particular the more elaborate datum of A04 maps to this one. Its square-zero and primitive-image assumptions imply \(\ker N_\Lambda=\operatorname{im}N_\Lambda=L\): the latter is contained in the former, their ranks are two, and the finite quotient embeds in the torsion-free group \(\Lambda/L\). Its chosen splitting gives the displayed block form, with unimodular \(B\). The original signed character remains useful for reading the charge, but no second presentation of the extension is stored.

**P011 — The toric background used [FREE supplied theorem; CHARGED fan substitution].** A countable smooth rational fan with the pairwise common-face condition has a Hausdorff second-countable complex toric manifold obtained from its character charts. A cone of dimension \(k\) in an ambient rank-\(d\) lattice has chart \(\mathbb C^k\times(\mathbb C^*)^{d-k}\); face overlaps invert the appropriate coordinates. Charts are open embeddings and cover. Lattice isomorphisms carrying cones to cones induce holomorphic monomial isomorphisms, compatible with composition. These are the countable character-chart construction and separation theorem, not a finite-fan completeness or projectivity theorem.

For the product-height assertion assume **every cone is a face of a full-dimensional maximal cone**, and the integral height character takes value one on every primitive ray. In a full-dimensional smooth cone its primitive ray generators form an integral basis. The coefficients of height in the dual basis are therefore all one, so \(t=x_1\cdots x_d\). For a lower-dimensional cone height is the product of the vanishing coordinates times an invertible monomial in the remaining coordinates. This is the toric background of the accepted C5 P003 and P005–P014, with the full-dimensional condition stated explicitly.

For the retained triangulation (3), subtracting one ray column from the other two gives determinant \(\pm1\). Its maximal cones have dimension three; every face lies in one. The triangulation covers \(\mathbb R^2\), is locally finite and has two maximal triangles modulo translation. The theorem therefore applies. Chart transitions are \(\chi^m=\prod x_j^{\langle m,v_j\rangle}\), with negative powers only on inverted coordinates. This fan is marked input: subdivision can change the completion while preserving the dense torus.

**P011a — One quantitative logarithmic estimate [FREE theorem].** Let \(g\ge1\) and let \(\Sigma\) be the height-one fan of a complete locally finite integral unimodular triangulation of \(\mathbb R^g\), periodic under \(\mathbb Z^g\) with finitely many simplices modulo translation. Thus the full-dimensional condition in P011 holds with \(d=g+1\). Suppose an action \(T_m\), \(m\in\mathbb Z^g\), by height-preserving biholomorphisms is defined on the filled tube \(|q|<R\), where \(0<R\le1\), and its logarithmic position on the dense torus satisfies
\[
 p(T_m(u,q))=p(u,q)+L(q)m,\qquad
 p(u,q)=\frac{\log|u|}{\log|q|}.
\]
Assume constants \(A<\infty\), \(s>0\) satisfy \(\|L(q)\|\le A\) and \(\|L(q)v\|\ge s\|v\|\) for \(0<|q|<R\). Then the filled action is free and properly discontinuous, its quotient is Hausdorff and second countable with the quotient complex atlas, and the descended height is proper over \(\Delta_R\). The same assertions hold jointly over a compact real parameter interval if the action is smooth in that parameter and these bounds are uniform.

Here is the entire estimate, used for both pure and corrected caps. Choose \(0<\rho<R\), so \(\rho<1\). In a maximal chart with vertices \(a_0,\ldots,a_g\), bound all coordinates by \(M\ge1\). At nonzero height put \(\ell=\log|q|<0\) and \(\alpha_j=\log|x_j|/\ell\). The character equations give
\[
 \sum_j\alpha_j=1,\qquad p=\sum_j\alpha_ja_j,\qquad
 -b\le\alpha_j\le1+gb,\quad b=\frac{\log M}{|\log\rho|}.
\]
The lower bound follows by dividing \(\log|x_j|\le\log M\) by the negative number \(\ell\le\log\rho\); the upper bound follows from the sum. Hence \(\|p\|\le C_\sigma\) on this bounded chart neighborhood, for a constant depending only on its vertices, \(M\) and \(\rho\). If a translate of one such neighborhood meets another at nonzero height, then
\[
 s\|m\|\le\|L(q)m\|\le C_\sigma+C_\tau.
\]
Only finitely many integral labels satisfy this. If the intersection occurs at height zero, the intersection of the two open sets is nonempty and meets the dense torus; the same label bound applies there. Two compact sets lie below some \(\rho<R\) and have finite bounded chart covers. This proves finite compact transporters. Stabilizers are finite subgroups of the torsion-free group \(\mathbb Z^g\), hence trivial. P006 supplies the quotient and its atlas.

For compactness, fix \(0<\eta<R\). For a point of nonzero height choose \(m\in\mathbb Z^g\) with \(L(q)^{-1}p+m\in[0,1]^g\), by subtracting coordinatewise integer parts. The translated position lies in \(L(q)[0,1]^g\), hence in the ball of radius \(A\sqrt g\). Only finitely many closed simplices meet this compact ball, by local finiteness. Completeness supplies a containing simplex. Its barycentric coefficients are nonnegative, and the same character equations give \(|x_j|=|q|^{\alpha_j}\le1\). Consequently the images of finitely many compact sets
\[
 \{(x_0,\ldots,x_g): |x_j|\le1,\ |x_0\cdots x_g|\le\eta\}
\]
cover the nonzero-height sublevel. Their union has compact, hence closed, image in the Hausdorff quotient. Perturbing the zero coordinates in a maximal chart approximates every central point by points of arbitrarily small positive height. Thus the image covers the whole closed sublevel. The inverse image of any compact subset of \(\Delta_R\) is a closed subset of one such compact sublevel, proving properness.

For a smooth parameter family, apply the same finite-return proof to the product of the tube and parameter interval. Local sheets give product charts. The finitely many compact polydisc pieces just used, multiplied by the compact parameter interval, give joint compactness. There is no second divisor-limit argument. No positive polarization is used anywhere in this estimate.

**P012 — The pure cap on the whole tube [FREE corollary; CHARGED retained fan].** In the fan of (3), translation by \(a\in L\) is \((u,t)\mapsto(ut^a,t)\) on the dense torus and extends by fan translations. Its logarithmic matrix is the identity. Apply P011a with \(R=1\), \(A=s=1\). The action is free and properly discontinuous on the **whole** tube \(|t|<1\), and its quotient \(N^0\) is a complex threefold with compact closed inner height sublevels. Equivalently, labelling translations by \(B_cm\), for any unimodular \(B_c\), gives \(L=B_c\), \(A=\|B_c\|\) and \(s=\|B_c^{-1}\|^{-1}\) on the same whole tube. This includes the pure case \(C=0\) of P026 without any shrinking. The full interval \(0<r<1\) in the native collar of P014 is therefore retained; a small-radius existence theorem alone would not give this conclusion.

**P013 — Affine cusp coordinates and polynomial [FREE theorem].** The actual affine peripheral lift is
\[
 c_0=-M(c_1+A_1c_2),\qquad (x,s)\longmapsto(Mx+c_0,s+1).
\]
Let \(A_c\) be its quotient on \(T\times\mathbb R\). It is a compact smooth mapping torus: \(T\times[0,1]\) surjects onto it, with the two ends identified by a diffeomorphism. Since \(N_\Lambda^2=0\), direct expansion gives
\[
 k(s)=sc_0+\tfrac12s(s-1)N_\Lambda c_0,\quad
 k(s+1)=Mk(s)+c_0.                                    \tag{4}
\]
Thus \(x-k(s)\) changes by \(M\) under the peripheral action. Formula (4) is valid over \(\mathbb C\) also. Its sign is forced by this covariance; adding the positive polynomial to \(x\) would produce an extra \(2c_0\).

**P014 — The exact pure collar [FREE theorem].** Write \(x-k(s)=(z',y')\) and \(L_r=\log r+2\pi is\). Define
\[
 f([x,s],r)=\bigl[\exp(-L_rBz'+2\pi iy'),\,re^{2\pi is}\bigr],
 \qquad 0<r<1.                                        \tag{5}
\]
Changing \(x\) by an integral vector \((a,b)\) changes the toric representative by the fan translation labelled \(-Ba\); \(b\) exponentiates to one. Changing \((x,s)\) to \((Mx+c_0,s+1)\) replaces \(y'\) by \(y'+Bz'\), and replaces \(L_r\) by \(L_r+2\pi i\), leaving the exponential unchanged. Hence (5) descends. It is a diffeomorphism onto \(N^0\setminus\{t=0\}\). To invert locally, choose an argument of \(t\), set \(r=|t|\), solve \(\log|u|=-(\log r)Bz'\) for \(z'\), and solve the arguments for \(y'\). Different choices change precisely the integral and peripheral representatives already quotiented. Since \(\log r\ne0\), these inverse formulas are smooth. This proves bijectivity and both local smooth directions, rather than merely asserting a parametrization.

**P015 — Winding and the inverse attachment [FREE theorem].** For \(\nu\in\Lambda\) put
\[
 b_\nu(s)=s\nu+\tfrac12s(s-1)N_\Lambda\nu,
 \quad S_\nu[x,s]=[x+b_\nu(s),s].
\]
Then \(b_\nu(s+1)-Mb_\nu(s)=\nu\), so \(S_\nu\) is well-defined on \(A_c\), with inverse \(S_{-\nu}\). A lifted translation \(b\) has constant integral defect \(b(s+1)-Mb(s)\); constancy follows from continuity into a discrete lattice. Replacing its lift by \(b+\lambda\) changes the defect by \((I-M)\lambda\). Thus its winding is a class in \(\Lambda/(I-M)\Lambda\). Exact zero defect gives the isotopy \([x,s]\mapsto[x+u b(s),s]\). Conversely an isotopy lifts on \(\mathbb R\times[0,1]\); its integral defect is constant in both variables. If two defect classes agree, change one lift by an integral constant so that the two defects agree as vectors. Their difference is then exactly covariant under \(M\), and scaling it gives an isotopy between the translations. Every class is represented by \(b_\nu\). This proves precisely the translation-isotopy classification, not a classification of arbitrary boundary maps.

We define the attachment using \(fS_\nu^{-1}\). This preserves the positive class \([\nu]\) assigned to the named shear, and the native framing convention; the attaching map itself uses the negative lift. In the native coordinates \((I-M)\Lambda=L\) and \([(a,b,c,d)]\mapsto(a,b)\) identifies the full quotient with \(\mathbb Z^2\). The named shear for \(\nu=\ell e_\gamma\) has class \((\ell,0)\).

**P016 — Open gluing and its universal property [FREE theorem; A04 Theorem 6].** Let \(e:A\to O\), \(j:A\to C\) be open embeddings, and let \(X\) be the quotient of \(O\amalg C\) generated by \(e(a)\sim j(a)\). The two piece maps are injective open embeddings. Indeed a finite chain of generating identifications reduces by injectivity: consecutive crossings returning to one summand cancel, leaving either equality or a single crossing. In particular
\[
 i_O(o)=i_C(c)\ \Longleftrightarrow\ \exists a:\ e(a)=o,\ j(a)=c.       \tag{6}
\]
The quotient map is open because saturation of an open pair of subsets adds their images through the open partial homeomorphism \(je^{-1}\) and its inverse. A function out of \(X\) is continuous exactly when its two restrictions are continuous and agree on \(A\). This follows from the quotient topology and also proves uniqueness.

If \(O,C\) are Hausdorff and the graph \(\{(e(a),j(a))\}\subset O\times C\) is closed, then \(X\) is Hausdorff. The total equivalence relation is the union, in the four clopen summands of the product, of two diagonals and this graph and its reverse. It is closed. The product of the open surjective quotient map with itself is an open quotient map. The inverse image of the diagonal of \(X\) is the closed relation; hence that diagonal is closed. Images of countable bases give second countability. Compact subsets of the pieces whose images cover give compactness of \(X\).

**P017 — Smooth and complex gluing; functor laws [FREE theorem].** If \(O,C\) are smooth manifolds and \(je^{-1}\) is a diffeomorphism of the two open images, transport their charts through \(i_O,i_C\). Same-piece transitions are old transitions; mixed transitions are precisely charts composed with \(je^{-1}\) or its inverse. This gives the unique maximal compatible smooth atlas. The proof with biholomorphisms gives the complex version. Hausdorffness is supplied by P016 or independently; open gluing alone does not imply it.

A diagram isomorphism consists of homeomorphisms \(u_O,u_C\) and a bijection \(u_A\) with \(u_Oe=e'u_A\), \(u_Cj=j'u_A\). The formula on the two pieces descends by P016. The inverse diagram gives its continuous inverse. If piece maps are diffeomorphisms or biholomorphisms, locality gives the same conclusion for the descended map. Identity and composition hold on both pieces, so uniqueness proves the functor laws. The topological statement needs no topology on \(A\) and no separation assumption once the quotient spaces have been defined. With projections to a fixed base, the descended map is over that base whenever both piece maps are. This is the exact level of functoriality required below.

**P018 — Integral completion [FREE theorem with fixed CHARGED base].** The marked cusp of the fixed base gives an open embedding \(e:A_c\times(0,1)\to O(D)\). In coordinates \(W=-1/(z-(1+\sqrt2))\), it is represented by \(W=s/2+iR/r\). Precise invariance of the horoball supplies the embedding. Define
\[
 X(D,\nu)=O(D)\amalg_{e,\,fS_\nu^{-1}}N^0.                              \tag{7}
\]
It has a projection to the fixed compactified base, using the open base projection and, on the cap, the radial base map with cusp coordinate
\[
 q=\eta_R(t),\qquad \eta_R(re^{2\pi is})=e^{-4\pi R/r}e^{2\pi is}.   \tag{8}
\]
The two formulas agree because \(S_\nu\) preserves angle and radius. The graph is closed: a graph limit with cap height nonzero remains on the graph by continuity of the collar inverse; a limit with cap height zero would project to the missing cusp of the open base, which cannot be the projection of an open-piece point. This argument works with nets and uses Hausdorffness of the compactified base.

The open quotient over a compact truncated base is compact. Cover that compact set by finitely many local stabilizer neighborhoods with relatively compact smaller closures, using P008; the corresponding compact sets are images of a compact base closure times the compact torus. Add a compact inner cap with an overlapping radial interval. Their images cover (7), so P016 gives compactness. Equations (4)–(5), the smooth horoball coordinate, and the smooth shear give the mixed smooth transitions. Thus (7) is a compact smooth manifold. Its dimension is six in rank four. We need only the zero-member smooth identification with the installed native atlas, not a newly selected atlas on every native framing.

**P019 — The groupoid and the smaller datum [FREE theorem].** Use integral isomorphisms preserving the affine action, the two filling vectors, the cusp decomposition and its marked bases, and \(\nu\). They carry the fan by its stated character rule. They carry \(M,c_0,k,b_\nu\) to the corresponding target expressions, since these are polynomial formulas in the preserved data. P009 supplies the open map; the toric monomial map supplies the cap map; (5) supplies the collar square. P017 therefore makes \(D\mapsto X(D,\nu)\) a functor on this groupoid. The groupoid of changing a Noether splitting is included by transporting the same geometric cusp markings, rather than choosing new ones independently. A filling shear that does not preserve these markings is outside this groupoid unless a separate extension theorem supplies its cap map. The groupoid also fixes the complement `U` and both ordered bases. Changing `U` by an integral `φ: U → L` replaces the attachment by the fibre-linear transvection `(z,y) ↦ (z, y − φz)` of the end `A_c`, that is `(p,θ) ↦ (p, θ + φB^{-1}p)` in logarithmic position and argument. Such a map extends fibre-linearly over the toric cap only when `φB^{-1}` preserves every edge direction of the fan, which for (3) forces a scalar, and it acts on the open piece only when `φ = zγ⊗e_δ`, the residue shear of the filling vectors. Independence of `X(D,ν)` from the complement is therefore neither asserted nor known here; the complement is marked data on the same footing as the fan.

Forgetting an invariant form, a presentation of \(\ker\gamma\), or an exterior generator does not change any formula in P004, P012–P018. Hence realization factors through the small datum of P010. This is a mathematical factorization: the identity on representatives gives the natural identification. It does not assert that the forgotten data are reconstructible from the resulting unmarked manifold.

## Native evaluation

**P020 — The native arithmetic [CHARGED].** In the native basis take the landed matrices, equivalently the dual matrices
\[
 T_1=\begin{pmatrix}1&0&-6&2\\0&-1&1&1\\0&-1&0&1\\0&0&0&1\end{pmatrix},\quad
 T_2=\begin{pmatrix}1&6&0&-3\\0&0&-1&1\\0&1&0&0\\0&0&0&1\end{pmatrix},\quad A_i=(T_i^{-1})^{\mathsf t}.
\]
Take \(v_1=(1,2,-4,0)\), \(v_2=(-1,-3,3,0)\), \(\gamma(x)=x_0\), \(U=\langle e_\gamma,e_u\rangle\), \(L=\langle e_w,e_\delta\rangle\). Multiplication gives
\[
 M(z,y)=(z,y+B_0z),\quad B_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
 c_0=\tfrac1{12}(-1,1,-1,4),\quad N_\Lambda c_0=\tfrac1{12}(0,0,1,1).
\]
The powers are \(A_1^3=A_2^4=1\), the vectors are fixed, and their charges are \(1,-1\). These are the native algebraic inputs, also exported by K4; each displayed identity can be checked by integral matrix multiplication. The signed charge theorem gives \(p(\ell)=12\ell-1\), so \(p(0)=-1\). Neither \(c_0\) nor the full winding class is replaced by this scalar.

**P021 — Independent evaluation maps [CHARGED theorem; A04 Theorem 7].** At the data of P020 and \(\nu=\ell e_\gamma\), (7) is canonically homeomorphic to the existing native closed family, preserving the open and cap inclusions and its projection. This is not a definition of (7) by naming that family. Its open piece was constructed as a torus quotient in P006. The native open piece is a universal-fibre quotient by its generated affine transformations. P007 supplies the homeomorphism on these different presentations, by the same representative \((z,x)\). The native fan rays and face characters in each chart are exactly (3); sending each character point to the same point in the native chart gives compatible local isomorphisms. The inverse sends native charts back by the same formulas. Thus they glue and descend, with the same fan translations, to a cap homeomorphism. On representatives both collars equal (5) with \(x-k(s)\), and both sheared attachments use \(S_\nu^{-1}\). These are the two commuting squares required in P017. Their induced map has the two claimed restrictions and is unique by P016. Its projection equality follows from the independently defined piecewise projections in P018, not by defining the source projection to be the target projection composed with this map.

**P022 — The zero smooth atlas and splitting coherence [CHARGED theorem].** At \(\ell=0\), the map in P021 is a diffeomorphism for the existing native smooth zero atlas. On the open piece the smooth quotient charts agree by P007. On the cap the monomial charts and quotient sheets agree by P011–P012. On their overlap (5) and the horoball coordinates are the very transitions used to install the native atlas. P017's uniqueness of maximal atlas proves the claim.

For a Noether splitting \(s\) with \(\gamma(s)=1\), the integral reconstruction map is \((k,a)\mapsto k+as\), with inverse \(x\mapsto(x-\gamma(x)s,\gamma(x))\). Conjugating \(A_g\) gives \((k,a)\mapsto(R_gk+a\eta_g,a)\), \(\eta_g=A_gs-s\). A new splitting \(s+t\) changes these to \(\eta_g+(R_g-I)t\) and \(k_i-\ell_i t\), simultaneously. The realification conjugates both finite affine lifts. Transport the *same* cusp decomposition through that map. The preceding evaluation then identifies its reconstructed closed space with the native family. For splittings \(s,t\), the comparison is \(E_t^{-1}E_s\), where \(E_s\) is the evaluation. Thus \(E_u^{-1}E_t E_t^{-1}E_s=E_u^{-1}E_s\), and the identity case is immediate. This proves coherence without identifying the reconstruction with its evaluation by definition.

## Periods and corrected analytic completion

**P023 — Analytic input and separated scopes [FREE period definition; CHARGED fixed base].** For the global analytic completion retain exactly the fixed marked base of P010, with \(S=\mathbb H\), the specified proper biholomorphic \(C_3*C_4\)-action, precisely invariant logarithmic cusp, positive generator \(\zeta\mapsto\zeta+1\), compactified complex curve and compact truncations. Take zero attachment \(\nu=0\), \(g=2\), and rank-two cusp summands \(U,L\). No analytic realization of every nonzero framing is asserted. P029–P031 use this fixed base, or an explicitly supplied curve with all the same cusp and compact-truncation properties.

Separately, the local period-atlas and affine-covariance statements of P024–P025 are FREE for **any Hausdorff second-countable complex base and finite \(g\ge1\)**. Let \(E\) have real dimension \(2g\), with full lattice \(\Lambda\). An admissible plane is a holomorphic map \(P:S\to\operatorname{Gr}_g(E_\mathbb C)\) with \(E_\mathbb C=P_z\oplus\overline{P_z}\). The plane is the negative eigenspace of the resulting complex structure; its annihilator row space is a different object. When a group action is present in the complex quotient theorem, assume that G acts on S by biholomorphisms, that its action has finite compact transporters, and that A_h P_z = P_hz for every h and z. Retain the finite affine relations and factor-freeness property of P003. The period-atlas construction without a group action requires none of these action hypotheses.

On the fixed marked cusp the required exact expression is
\[
 P_\zeta=\ker F(\zeta),\quad F(\zeta)=[-\zeta B+C(q),I_g],\quad
 q=e^{2\pi i\zeta},                                    \tag{9}
\]
with \(C\) holomorphic on a disc including zero. An *extendible admissible germ* is such a marked germ for which a global transverse equivariant plane with this expression exists. Existence is an assertion about the input, not a consequence of monodromy. Continuation on a connected base is unique. Indeed the set where two such holomorphic maps agree on a neighborhood is nonempty and open. At a limit point continuity and the Hausdorff Grassmannian give equality of their values; choose a connected coordinate polydisc whose two images lie in one Grassmannian chart. The coordinate identity theorem extends their equality from a nonempty open subset to this polydisc, so that set is closed as well. Connectedness proves equality everywhere. Thus the germ and its extendibility do not specify a second independent global plane. The germ carries full analytic information.

**P024 — Period atlases [FREE theorem; A04 Theorem 9].** Locally choose a constant complement to \(P_z\) and let \(F_z:E_\mathbb C\to\mathbb C^g\) be the resulting holomorphic quotient frame. The restriction \(F_z|E\) is an isomorphism of real vector spaces: a real vector in its kernel lies in both \(P_z\) and \(\overline{P_z}\), so is zero, and dimensions agree. Its inverse depends smoothly on \(z\), by real matrix inversion. Therefore
\[
 (z,x)\longmapsto(z,F_zx)
\]
are smooth coordinates on \(S\times E\). Two frames differ by a holomorphic invertible matrix \(H(z)\), giving holomorphic transitions \((z,w)\mapsto(z,H(z)w)\). Translation by \(\lambda\in\Lambda\) becomes addition of the holomorphic section \(F_z\lambda\). In the real marking the lattice acts freely and properly discontinuously; bounded differences of compact subsets of \(E\) meet the lattice in finitely many points. P006 gives a complex structure on the same topological product \(S\times T\). Its underlying real smooth structure is the product one, since the displayed charts are smooth with smooth inverses.

The construction fixes the horizontal marking: constant real sections are holomorphic. Fibre structures and a holomorphic projection alone would not characterize it. For example pulling the product atlas on \(\mathbb C\times\mathbb C\) back by \((z,w)\mapsto(z,w+\bar z)\) keeps those two properties but changes the total complex structure. We use the explicit period atlas, so this ambiguity never enters.

**P025 — Affine covariance and finite neighborhoods [FREE theorem].** If \(b:S\to S'\) is biholomorphic, \(A:E\to E'\) is a real linear isomorphism carrying lattices to lattices and \(A_\mathbb CP_z=P'_{b(z)}\), then \((z,x)\mapsto(b(z),Ax+c)\), for constant real \(c\), is biholomorphic for the period atlases. In quotient frames it is
\[
 (z,w)\longmapsto(b(z),H(z)w+F'_{b(z)}c).
\]
Here \(F'_{b(z)}A=H(z)F_z\); a holomorphic right inverse of \(F_z\) proves holomorphy of \(H\), and the inverse formula has the same form. This also proves the identity and composition laws. A varying real translation is allowed only if all its quotient-frame coordinates are holomorphic; arbitrary smooth translations are insufficient.

For a group quotient assume that the G-action on the complex base is biholomorphic, has finite compact transporters, and satisfies the period covariance and mandatory factor-freeness hypotheses just stated. Apply the affine-covariance theorem to the finite generators, whose base maps are biholomorphic, and then the holomorphic quotient theorem of P006. The entire open quotient, including its finite regions, acquires a complex structure. Each map (2) is biholomorphic onto its image and commutes with shrinking. For the multiplicity assertion additionally suppose the base is a complex curve and the stabilizer is the indicated cyclic factor of order \(m_i\), acting faithfully in a local coordinate by a primitive \(m_i\)-th root of unity. The coarse transverse coordinate is then \(z^{m_i}\). Locally upstairs the total projection is \(z\); since the free quotient map is a local biholomorphism, the reduced central fibre is smooth and the coarse fibre has multiplicity \(m_i\). It is not a submersion there. No separate constant complex torus is inserted as a finite filling.

**P026 — General corrected periodic action [FREE theorem; A04 Theorem 10, first part].** Fix \(g\ge1\) and rank-\(g\) cusp summands. Let a countable height-one smooth fan come from a complete locally finite integral unimodular triangulation of \(\mathbb R^g\), invariant under \(\mathbb Z^g\), with finitely many simplices modulo translation. Every cone is a face of a full-dimensional cone of dimension \(g+1\), as required in P011. These local filling hypotheses do not presume a global base curve. Let \(B_c\in\mathrm{GL}_g(\mathbb Z)\) and \(C\) be holomorphic on \(\Delta_{\rho_0}\), \(0<\rho_0<1\). On the height tube define
\[
 T_m^C(u,q)=(u q^{B_cm}\exp(2\pi iC(q)m),q),\quad m\in\mathbb Z^g.       \tag{10}
\]
Fan translation extends \(q^{B_cm}\); the remaining factors are nonvanishing holomorphic units and act by the horizontal torus action, including on the divisor. Height is fixed, so the factors multiply according to \(m+n\). Thus (10) extends to a holomorphic action on the filled tube. The hypotheses include the fan and its translation action, not merely a nilpotent operator.

**P027 — Applying the one estimate to the corrected action [FREE theorem].** Choose \(\rho_1<\rho_0\); the entries of \(C\) are bounded on \(|q|\le\rho_1\). On the dense torus action (10) changes logarithmic position by \(L(q)m\), where
\[
 L(q)=B_c-\frac{2\pi\operatorname{Im}C(q)}{\log|q|}.
\]
Use a Euclidean operator norm. Since \(|\log|q||\to\infty\) as \(q\to0\), choose \(0<\rho<\rho_1\) with
\[
 \left\|\frac{2\pi\operatorname{Im}C(q)}{\log|q|}\right\|
 \le(2\|B_c^{-1}\|)^{-1}\quad(0<|q|<\rho).
\]
The triangle inequality gives a least-singular-value bound \(\|L(q)v\|\ge\|v\|/(2\|B_c^{-1}\|)\), and the same inequality gives a uniform upper bound. P011a now gives free proper action, quotient atlas and proper height for the explicit orbit quotient
\[
 N_C^{\rm can}=Y_{\Sigma,|q|<\rho}/(T_m^C).
\]
For \(aC\) the estimate is uniform on any fixed compact real interval slightly larger than \([0,1]\), after multiplying the correction bound by \(\max|a|\) and shrinking once. The joint conclusion of P011a applies. For \(C=0\) the matrix is constantly \(B_c\) on \(0<|q|<1\), giving P012's full-radius result. No separate pure-cap proof or loss of its radius is introduced.

**P028 — The canonical puncture of the corrected quotient [FREE theorem].** Proper height and compact inner sublevels of \(N_C^{\rm can}\) were proved once in P011a and applied in P027. Local quotient sheets preserve the chart formula \(q=\prod_{j=0}^g x_j\). At a divisor point absorb the nonzero factors into one vanishing coordinate; the resulting coordinate change has nonzero Jacobian. Thus height has reduced local normal crossings. At nonzero height all chart coordinates are nonzero, so this entire puncture is represented in the dense torus.

Put \(Q(\zeta)=\zeta B_c+C(e^{2\pi i\zeta})\). Let \(\mathcal P_C^*\) be the quotient of pairs \((\zeta,w)\), \(\operatorname{Im}\zeta>-(\log\rho)/(2\pi)\), by \(w\mapsto w+n+Q(\zeta)m\), \(n,m\in\mathbb Z^g\), and by \((\zeta,w)\mapsto(\zeta+1,w)\). The latter respects the lattice relation since \(Q(\zeta+1)-Q(\zeta)=B_c\) is integral. Exponentiation
\[
 [\zeta,w]\longmapsto[\exp(2\pi iw),\exp(2\pi i\zeta)]
\]
is a biholomorphism onto \(N_C^{\rm can,*}\). It respects the relations by (10). Conversely choose logarithms of height and horizontal coordinates. Equality of the toric orbits gives an integral height shift and a label \(m\); the remaining difference of fibre logarithms is exactly an integral \(n\). This proves bijectivity, and local logarithms give holomorphic inverse expressions. Since \(\operatorname{Im}Q=-\log|q|\,L(q)/(2\pi)\) is invertible, the periods form a full real lattice; the fibres are compact complex tori. No positivity is required.

Equivalently let \(Q_C^*\) denote the punctured toric quotient in the same horizontal and height coordinates. The canonical puncture map
\[
 \iota_C:N_C^{\rm can,*}\longrightarrow Q_C^*,\qquad
 \iota_C([u,q])=[u,q]                                  \tag{CP}
\]
is fixed by representatives, and agrees with the preceding exponential uniformization. In particular it is fixed **before** any filled deformation is chosen. Its restriction to every smaller disc is the canonical puncture there, with the identical representative formula.

**P029 — Holomorphic untwisting and attachment [FREE theorem].** In (9) use \(B_c=-B\). Then \(F(\zeta+1)M=F(\zeta)\). Equation (4), extended complex-linearly, gives
\[
 F(\zeta+1)(Mx+c_0-k(\zeta+1))=F(\zeta)(x-k(\zeta)).
\]
Thus \(w'=F(\zeta)(x-k(\zeta))\) untwists the affine peripheral action. This is holomorphic in period coordinates: it subtracts the holomorphic section \(F(\zeta)k(\zeta)\). It respects the lattice relations. Combining with the fixed canonical puncture of P028 gives the exact cusp map
\[
 G_{\rm can}[\zeta,x]=[\exp(2\pi i F(\zeta)(x-k(\zeta))),q].                    \tag{11}
\]
It is defined for representatives in the specified logarithmic horoball, not for arbitrary representatives without a domain condition. Precise invariance and a horoball representative theorem identify this quotient with the open cusp. Consequently (11) is a biholomorphism on the whole specified punctured overlap.

**P029a — Native label inversion [CHARGED dictionary; FREE quotient consequence].** At the native input \(B=B_0\), the positive-block presentation stores the action
\[
 T^{\rm land}_m(u,q)=\bigl(uq^{B_0m}\exp(-2\pi iC(q)m),q\bigr).
\]
The action (10) used here has \(B_c=-B_0\) and correction \(+C\), and satisfies
\[
                  T^{\rm here}_m=T^{\rm land}_{-m}.     \tag{S}
\]
This follows on the dense torus by the displayed formulas, and on the filled toric manifold by continuity and density in a Hausdorff space. The two orbit relations are therefore identical. Identity on tube representatives induces a height-preserving biholomorphism of their quotients: on local quotient sheets the map and its inverse are identity in toric coordinates. In the positive-block real-period convention the corresponding coordinates are \((n,m)\mapsto(n,-m)\). This only reindexes the acting lattice. It neither reverses the positive peripheral generator nor changes the native marking. The point \((\exp(2\pi iw),q)\), and hence its canonical exponential puncture, is unchanged.

**P030 — Analytic assembly and shrinking [FREE theorem].** Under the fixed-base hypotheses of P010/P023, glue the period open quotient to \(N_C^{\rm can}\) along the fixed map \(G_{\rm can}\) of (11). Denote the resulting complex space by \(Y(D,P)\), with projection \(p_Y\) to the fixed complex compactified base. The graph is closed by the same base argument as P018, now using actual holomorphic height \(q\); compactness follows from a compact truncated open part and a compact corrected inner cap. P016–P017 give a compact complex manifold and a holomorphic projection, since its two local projections agree. In native rank it is a threefold.

Shrinking to any smaller positive height disc does not change this assembly. The discarded part of the larger cap has nonzero height and is already represented in the open piece by \(G_{\rm can}^{-1}\). The identity on the open piece and the cap inclusion give a bijective continuous open map between the two gluings: surjectivity follows from that observation, injectivity from (6), and openness from the piece charts. Its inverse is holomorphic by locality. Further shrinkings compose by uniqueness on these open pieces. Thus germ inputs define the object up to these specified coherent isomorphisms; a strict representative functor may retain a disc representative and radius. We do not pretend that choosing a radius produces literal equality for two different representatives of a germ.

**P031 — Analytic functoriality [FREE theorem].** Restrict the marked integral isomorphisms of P019 to those carrying the period planes and their cusp expressions to each other. The open map is biholomorphic by P025. In the marked cusp bases the corresponding monomial map intertwines (10), including its holomorphic units, and intertwines (11) because it carries \(k\) to \(k'\). The induced glued map is biholomorphic by P017, and over the fixed base. Identity and composition again hold on both pieces. This is a functor on marked presentations and is compatible with the canonical germ comparisons of P030. It is not a recognition theorem for unmarked complex manifolds, nor a claim that arbitrary integral filling gauges act holomorphically.

**P032 — No finite jet suffices [FREE theorem].** Fix finite \(g\ge1\). For any \(j\ge0\), take \(Q^{(0)}(z)=iI_g\) and \(Q^{(1)}(z)=iI_g+z^{j+1}E_{11}\) on a small disc. Their imaginary parts are invertible and their \(j\)-jets agree. A marking-preserving fibre biholomorphism between \(\mathbb C^g/(\mathbb Z^g+Q^{(0)}\mathbb Z^g)\) and \(\mathbb C^g/(\mathbb Z^g+Q^{(1)}\mathbb Z^g)\), after subtracting its value at zero, lifts to a holomorphic map with lattice-periodic derivative. That derivative is bounded on a compact fundamental parallelepiped and therefore everywhere. Liouville's theorem on every complex line makes it constant. The lift is linear, and preservation of the first \(g\) marked periods makes it the identity. Preservation of the remaining periods forces \(Q^{(0)}=Q^{(1)}\), false at nonzero small \(z\). Thus the marked family germ is not determined by a finite jet. This statement does not deny a finite-parameter *normalized subfamily*: the native construction supplies one, with retained constant and logarithmic lift. No scalar theta modulus is used here.

## Comparison with the landed native analytic object

**P033 — Fix the native analytic cap before choosing its comparison [CHARGED construction].** For every native admissible constant \(c\), C3 supplies a global equivariant transverse period plane and its exact marked cusp correction \(C\); C4 supplies its finite neighborhoods as restrictions of the same open atlas. Use P026–P029 to construct \(N_C^{\rm can}\), its quotient atlas, \(\iota_C\), and the exponential attachment \(G_{\rm can}\). Use (S) to express this same quotient in the native positive-block presentation. The pure endpoint is identified with the restriction of the already constructed \(N^0\) by the integral relabelling \(a=B_cm\) and identity on toric points. This identification is holomorphic in quotient sheets and preserves height.

Apply the relative deformation theorem of P034 to these very quotients. Choose **only** the equal-height diffeomorphism \(H\), with its prescribed real-period formula on a closed annulus strictly inside the puncture. Later the supported exterior correction is auxiliary as well. Neither choice changes the cap, its quotient atlas, its puncture map or its attachment. This produces compatible data to which the existing general C6 two-cover construction applies. The construction is native and uses no retired analytic realization.

**P033a — Retain the canonical puncture at the first choice [CHARGED theorem].** Let a native filled comparison have filling \(F\), carrier \(C_F\), height \(q_F\), quotient-presentation homeomorphism and puncture biholomorphism \(\rho_F:C_F^*\to Q_C^*\). Define \(b_F:N_C^{\rm can}\to C_F\) to be the identity-on-representatives sign bridge of P029a followed by that quotient-presentation homeomorphism. It is a fixed height-preserving homeomorphism, not an additional selected map. Retain just the representative equation
\[
 \rho_F\bigl(b_F([u,q])\bigr)=[u,q]\quad(q\ne0).       \tag{PC}
\]
For the explicit native filling this is a theorem: its puncture is inverse period uniformization followed by exponentiation, whose composite sends the dense-torus representative to itself by P028. The action-congruence quotient and (S) do not change that representative. Every point at nonzero height has a dense-torus representative, so (PC) is exactly \(\rho_F b_F|_*=\iota_C\). The explicit filling used in the relative-deformation existence proof has this property. Consequently choosing a comparison together with (PC) is inhabited; it adds no hypothesis to the finite datum or the period germ. The holomorphicity assertions needed for the filled comparisons will now be derived from the existing fields and (PC).

**P033b — Continuous removability across a normal-crossing divisor [FREE theorem].** Let \(M,N\) be finite-dimensional complex manifolds and let \(Z\subset M\) be a locally normal-crossing divisor. If \(f:M\to N\) is continuous and holomorphic on \(M\setminus Z\), then it is holomorphic on \(M\). Here locally normal crossing means that in source coordinates \(Z=\{z_1\cdots z_k=0\}\) for some \(k\) no greater than the complex dimension; the empty-divisor case is immediate.

Fix a source point and a target chart about its image. Continuity permits a sufficiently small source polydisc whose image lies in a relatively compact subset of that chart. Each target coordinate of \(f\) is therefore continuous and bounded there. First keep \(z_2,\ldots,z_k\) nonzero. For a small fixed circle \(|\xi|=r\) in the first coordinate, the one-variable removable-singularity theorem and Cauchy's formula give the extension in \(z_1\) by
\[
 \widetilde f_j(z_1,z')=\frac{1}{2\pi i}
       \int_{|\xi|=r}\frac{f_j(\xi,z')}{\xi-z_1}\,d\xi,
       \qquad |z_1|<r.
\]
The integrand is holomorphic in the other coordinates on neighborhoods with the remaining designated coordinates nonzero; integration on the fixed compact circle gives holomorphic dependence on all these parameters. The extension agrees with the original coordinate function off \(z_1=0\), and with its continuous value on that hyperplane. Repeat with \(z_2\), then the other designated coordinates, on smaller polydiscs if necessary. At every step the function is the original continuous bounded function, so the hypotheses persist. After finitely many steps all coordinate functions are holomorphic. The extension still takes values in the target chart because it equals \(f\), first on the dense complement and then everywhere by continuity. This proves the assertion. This local scalar argument is the normal-crossing case of the [Riemann extension theorem, Lebl, Theorem 1.6.1](https://www.jirka.org/scv/scv.pdf#page=40). Continuity on the filled domain is essential; no extension of an arbitrary punctured automorphism is claimed.

**P033c — Biholomorphicity of the first quotient presentation [CHARGED application of FREE locality].** The existing filling fields say that the composite of \(b_F\) with the canonical toric quotient map is holomorphic. The latter quotient map has local biholomorphic sheets by P027. On each sheet, composing with its holomorphic inverse proves that \(b_F\) is holomorphic. Thus its forward holomorphicity follows from the quotient field, not a new selection field. On the puncture, (PC) gives
\[
                    b_F^{-1}|_* = \iota_C^{-1}\rho_F.
\]
Both factors are biholomorphic by P028 and the supplied puncture field. The inverse \(b_F^{-1}\) is continuous on all of \(C_F\), since \(b_F\) was already a homeomorphism. The existing height charts of \(F\) make \(q_F^{-1}(0)\) a locally normal-crossing divisor: at a given point absorb the nonzero factors of the product-height expression into one vanishing coordinate, as in P028. Apply P033b on \(C_F\) to \(b_F^{-1}\). It is holomorphic everywhere. Hence \(b_F\) is a height-preserving biholomorphism, derived from the old filling fields and (PC).

**P033d — The existing smaller-cap embedding is biholomorphic [CHARGED application of FREE removability].** Keep any local data \(D\) satisfying the existing restriction specification for that first comparison. Write \(\delta\) for its radius, \(H_D:N^0_{\delta}\to C_D\) for its native-cap homeomorphism, and \(G_D:U_D\to V_D\) for its overlap biholomorphism. The specification supplies a holomorphic open embedding
\[
 j:C_D\longrightarrow C_F,
 \qquad j(C_D)=W:=\{y\in C_F:|q_F(y)|<\delta\},
\]
with \(jH_D=H_F|_{N^0_{\delta}}\), \(jG_D=A_F|_{U_D}\), and the corresponding projection equation; \(H_F\) is the first comparison and \(A_F\) its holomorphic attachment onto \(C_F^*\). The range condition makes \(j:C_D\to W\) a homeomorphism, so its inverse on \(W\) is continuous.

The height equation for \(H_F\) gives \(q_F(jH_D(n))=t(n)\). Since \(H_D\) is onto and the native small collar is exactly the nonzero-height part of \(N^0_{\delta}\), the existing equation \(V_D=H_D(\operatorname{im}f_{\delta})\) implies
\[
                 V_D=\{x\in C_D:q_F(jx)\ne0\},
                 \qquad j(V_D)=W\setminus q_F^{-1}(0).
\]
On this puncture the attachment equation and the surjectivity of \(G_D\) show that \(A_F^{-1}(y)\in U_D\) and
\[
                 j^{-1}(y)=G_D\bigl(A_F^{-1}(y)\bigr).             \tag{RI}
\]
Indeed write \(j^{-1}(y)=G_D(u)\); then \(y=A_F(u)\), so \(u=A_F^{-1}(y)\). The restriction specification also identifies the open atlas of \(D\) with the constructed open atlas used by \(A_F\). Both factors in (RI), with these open-end restrictions and that common atlas, are therefore biholomorphic. The divisor in the source \(W\subset C_F\) has the normal crossings supplied by \(F\), and \(j^{-1}\) is continuous on all of \(W\). P033b makes it holomorphic there. Thus \(j:C_D\to W\) is biholomorphic for **every** local data set satisfying the old restriction specification. This argument does not require (PC); it uses the old attachment and height fields. In particular the second existence statement and its second choice need no strengthening.

**P033e — Recover the canonical smaller-cap square [CHARGED comparison theorem].** Height preservation lets P033c restrict to a biholomorphism from \(N_C^{\rm can}|_{\Delta_\delta}\) onto \(W\). With \(j^{-1}\) from P033d set
\[
 b=j^{-1}\circ b_F|_{\Delta_\delta},\qquad
 \rho_D=\rho_F\circ j|_{V_D}.
\]
Here the target of \(\rho_D\) is the punctured quotient restricted to \(|q|<\delta\). Both maps are biholomorphic, and
\[
 j\circ b=b_F|_{\Delta_\delta},\qquad
 b:N_C^{\rm can}|_{\Delta_\delta}\xrightarrow{\ \cong_{\rm bihol}\ }C_D,
 \qquad \rho_D\circ b|_* =\iota_C|_{\Delta_\delta^*}.             \tag{R1}
\]
The last equality is (PC) restricted. For a point \(u\in U_D\), the canonical exponential formula (11) and the first attachment's exponential equation give
\(\rho_F b_FG_{\rm can}(u)=\rho_FA_F(u)\); using the whole-end representative theorem of P029 makes this valid on all of \(U_D\). Injectivity of \(\rho_F\) gives \(b_FG_{\rm can}(u)=A_F(u)=jG_D(u)\), and injectivity of \(j\) gives **\(bG_{\rm can}=G_D\)**. This is the required gluing square. It also gives the cap projection square. On the puncture, the exponential and attachment-over-base equations identify both projections with the base value of \(u=G_{\rm can}^{-1}(x)\); on the central divisor both projections take the value of the cusp, by height preservation and the supplied zero-height projection equation. Thus \(p_{C_D}b=p_{N_C^{\rm can}}\) on the whole small cap. Further restriction retains the same puncture equation. No new marked cap or restriction witness was selected.

**P033f — Adopted first-choice puncture compatibility [CHARGED boundary].** The earlier first C6 choice retained a quotient homeomorphism, a holomorphic quotient map, height charts and a separate puncture biholomorphism, but did not retain (PC). The explicit witness in its existence proof satisfies (PC) by P033a; an arbitrary choice from the weaker existence statement need not. The adopted first existence/choice retains (PC), deriving the ordinary comparison by forgetting the property from that same choice. P033c then proves its quotient presentation biholomorphic. The second restriction specification and second choice remain unchanged: P033d applies to every inhabitant of that specification, and P033e derives (R1) and the attachment square.

The residual amendment is precisely the puncture property at the first selection, and it has been adopted: the first C6 choice now selects a comparison together with (PC) and forgets to the ordinary comparison from that same choice, so P033c applies to the selected quotient presentation, and P033d–P033e apply to the unchanged second choice. Consequently the canonical C6 realization is the compatible selection of P037, and the evaluation `E_D` of P037 and the projection equation of P038 hold for it. No comparison with the earlier unconstrained selection is asserted or needed.

**P034 — Why equal-height deformation is a theorem [FREE supplied theorem, with mechanism].** In the hypotheses of P026–P028, use corrections \(a_0C\) on an open real interval containing \([0,1]\). The uniform estimates construct a smooth quotient family with local coordinates \((x,a_0)\) and height \(\prod x_j\), proper jointly over a smaller height disc and a compact parameter interval. In these coordinates the vector \(\partial_{a_0}\) has \(da_0=1\), annihilates height, and is tangent to each divisor branch. A smooth partition of unity produces a global vector field with these three properties; they are affine or linear conditions and survive the weighted sum. Choose a closed annulus \(0<a\le |q|\le b<\rho\) and a slightly larger compact annulus inside the puncture for the cutoff. In real period coordinates \(w=n+(\zeta B_c+a_0C(q))m\), the base transition under \(\zeta\mapsto\zeta+1\) is integral and independent of the real deformation parameter \(a_0\). On the larger annulus prescribe the vector field keeping \((n,m,q)\) fixed. Its height is fixed and its parameter speed is one; a cutoff combines it with the previous vector field while keeping those identities. The endpoint map therefore satisfies \(H[\zeta,n+\zeta B_cm]=[\zeta,n+(\zeta B_c+C(q))m]\) on the closed prescribed annulus. Flow from parameter zero to one exists because each trajectory stays in a compact joint height/parameter inverse image. The inverse is reverse flow. Smooth dependence, uniqueness of flow and tangency give a height-preserving diffeomorphism preserving the local divisor strata and the prescribed annular coordinates. This is precisely the relative filled-deformation theorem used here. The background facts are smooth partitions of unity and existence, uniqueness, continuation and smooth dependence for ordinary differential equations; no claim about a radial map through a crossing is contained in this argument.

**P035 — The zero winding calculation and its limit [FREE calculation, CHARGED substitution].** At \(\zeta=s+i/r\), let \(k\) be the positive polynomial (4), and set
\[
 E(s,r)=F_\mathbb R(\zeta)^{-1}F(\zeta)(k(\zeta)-k(s)). \tag{E}
\]
Since \(k(\zeta+1)-k(s+1)=M(k(\zeta)-k(s))\) and \(F(\zeta+1)M=F(\zeta)\), one has \(E(s+1,r)=ME(s,r)\) exactly over \(\mathbb R\). Because the puncture and attachment are fixed as in P028–P033e, comparing real and holomorphic subtraction of \(k\) shows that the actual equal-height comparison on the prescribed annulus has discrepancy \([x,s]\mapsto[x+E(s,r),s]\) in this positive-polynomial convention. Indeed \(F(x+E-k(\zeta))=F(x-k(s))\). Scaling \(E\) gives an isotopy with inverse obtained by subtraction. Its integral defect is zero, so the full native class is \((0,0)\), not merely zero charge. Using the negative polynomial instead reverses both occurrences of this sign, leaving the same map.

Equal height here compares the native collar at radius \(F_0(r)=e^{-2\pi/r}\) with the open cusp at physical radius \(r\). It does **not** compare the native collar at radius \(r\) to that cusp over its literal projection. This distinction explains why the zero-winding proof does not establish the stronger over-\(p_0\) comparison.

**P036 — Compatible local data and the supported exterior correction [CHARGED application of FREE end extension].** Write \(X_0=O\amalg_{e,f}N^0\) for the native zero member, with inclusions \(j_O,j_N\). Choose a common height radius \(\rho\) for P033 and write \(F_0(r)=e^{-2\pi/r}\), \(a=-2\pi/\log\rho\). Shrink so \(a<1/2\). Define \(\psi_r\) for \(0<r<a\) by
\[
 G_{\rm can}^{-1}Hf(m,F_0(r))=e(\psi_r(m),r).
\]
Equal complex height makes this a family of homeomorphisms of the affine mapping torus preserving its circle coordinate; both it and its inverse depend continuously on \(r\). On the annulus P035 identifies it exactly with translation by (E), isotopic to identity over the circle.

Here are explicit end-extension details. Choose an annular radius \(b\) and \(d\) with \(b<d<a\), with \(e(A_c\times(0,d])\) closed in \(O\). Such closed truncated ends follow from the native cusp coordinate and compactness of \(A_c\): a convergent sequence in this end whose radii tend to zero would project to the missing cusp, impossible in the open base; away from zero use a compact radius interval. Choose an isotopy \(I_u\) over the circle from \(I_0=\mathrm{id}\) to \(I_1=\psi_b\). Extend \(\psi_r\) by the path \(I_{(d-r)/(d-b)}\) for \(b\le r\le d\), and by identity for \(r\ge d\). The formulas agree at the seams, and the inverse family is continuous. Applying this family to the first collar coordinate and extending by identity outside the end gives a homeomorphism \(K_0\) of \(O\); closed support proves continuity at the exterior boundary.

Choose \(0<b_0<b\) and an increasing homeomorphism \(\widetilde F:(0,1)\to(0,1)\) equal to \(F_0\) for \(r\le b_0\) and identity for \(r\ge b\). It exists by linear interpolation between \((b_0,F_0(b_0))\) and \((b,b)\), since \(F_0(b_0)<b_0<b\); the limit at zero is zero. The collar change \(e(m,r)\mapsto e(m,\widetilde F^{-1}(r))\), extended by identity, gives \(K_r\) by the same closed-support argument. Set \(K=K_0K_r\). For \(r\le b_0\),
\[
                  K e(m,F_0(r))=e(\psi_r(m),r).
\]
Take \(0<\delta<F_0(b_0)\), restrict \(H\) to \(N_\delta=\{|t|<\delta\}\), and let \(C_D=N_C^{\rm can}|_{\Delta_\delta}\). Then, writing \(A_\delta=A_c\times(0,\delta)\),
\[
 U=K(e(A_\delta)),\quad V=H(f(A_\delta))=C_D^*,\quad
 G_D:U\xrightarrow{\ \cong_{\rm bihol}\ }V,\quad
 G_DKe=Hf,\qquad p_CG_D=p_O|U.                         \tag{12}
\]
Indeed \(U\) is the physical cusp end of radius \(F_0^{-1}(\delta)\), and \(G_D\) is the restriction of \(G_{\rm can}\). In a separately named canonical quotient presentation it is \(bG_{\rm can}\), by (R1). The corrected height satisfies \(q_CH=t\). All these equations hold on the entire remaining overlap, not merely one annulus. Both exterior maps are identity away from the cusp, so the finite markings are retained. Neither \(p_OK=p_O\) nor \(p_CH=p_N\) is asserted. This is exactly the common-height local shape accepted by the general C6 construction, now with its canonical puncture comparison retained. For local data obtained from the existing second choice, use its supplied embedding \(j\) and P033d–P033e: the derived map \(b\) gives the same square (12), with the selected \(H_D,G_D\). There is no need to identify its cap carrier literally with the height subtype or to replace that second choice.

**P037 — Direct atlas and honest analytic evaluation [FREE theorem, CHARGED application].** Define
\[
 \alpha=j_OK^{-1}:O\to X_0,\qquad
 \beta=j_NH^{-1}:C_D\to X_0.                            \tag{13}
\]
They are open embeddings and cover: the native open piece and any positive small cap already cover \(X_0\). Equation (6) and (12) give the exact equivalence
\[
 \alpha(o)=\beta(n)\quad\Longleftrightarrow\quad o\in U\text{ and }n=G_D(o). \tag{14}
\]
For the forward implication, the native equality supplies \(a\) with \(K^{-1}o=e(a)\), \(H^{-1}n=f(a)\); (12) then gives the right side. The reverse implication follows by applying (12) and the native gluing relation. Transport the piece charts along (13). Their mixed transitions are \(G_D\) and \(G_D^{-1}\), so P017's atlas proof gives a complex structure \(J_D\) on the existing \(X_0\), unique for these parameterizations.

Independently form the analytic quotient \(Y_D=O\amalg_{G_D} C_D\). Define \(Q_D:Y_D\to X_0\) by \(\alpha\) and \(\beta\). Equation (14) proves well-definedness and injectivity; coverage proves surjectivity. Its piece formulas prove continuity and openness. It and its inverse are holomorphic in piece charts, so \(Q_D\) is a biholomorphism onto \((X_0,J_D)\). This is an evaluation theorem about two previously constructed objects. It is not the definition of \(Y_D\) as \(X_0\). For the compatible construction, (R1) gives a commuting diagram with identity on \(O\) and \(b\) on the small canonical cap. P017 therefore gives a biholomorphism from the small-radius intrinsic assembly to \(Y_D\). Compose with P030's canonical shrinking isomorphism and with \(Q_D\) to obtain
\[
             \mathcal E_D:Y(D,P)\xrightarrow{\ \cong_{\rm bihol}\ }(X_0,J_D).
\]
Its formulas are \(j_OK^{-1}\) on the open piece and \(j_NH^{-1}b\) on the retained small cap. They agree because \(bG_{\rm can}=G_D\), and determine the map uniquely. Thus this is an evaluation into a C6 two-cover atlas constructed by its existing theorem, with the source independently fixed in P026–P030. Taking the native selected admissible constant gives the canonical C6 realization: the first C6 selection carries (PC) by its adopted definition (P033f). Thus the evaluation \(\mathcal E_D\) and the projection equation of P038 hold for it. No comparison with the earlier unconstrained selection is asserted or needed.

**P038 — Projection equation for the actual evaluation [FREE theorem, CHARGED application].** There is a unique map \(p_D:X_0\to B\) satisfying
\[
 p_D\alpha=p_O,\qquad p_D\beta=p_C.                    \tag{15}
\]
Equation (14) and \(p_CG_D=p_O\) prove consistency; the cover proves uniqueness. Its two restrictions are holomorphic, hence it is holomorphic. The quotient projection \(p_{Y_D}\) is defined from \(p_O,p_C\), so
\[
 p_D Q_D=p_{Y_D}.                                         \tag{16}
\]
This is the landed two-cover comparison over the fixed base with projection \(p_D\). For the compatible selection, composing with the proved intrinsic-assembly comparison gives \(p_D\mathcal E_D=p_Y\) as well. For the literal native projection,
\[
 p_Dj_N(n)=p_C(Hn),\qquad q(p_Dj_N(n))=t(n),\qquad
 q(p_0j_N(n))=\eta_{1/2}(t(n))                         \tag{17}
\]
on a small cap. For \(0<|t|<1\), \(e^{-2\pi/|t|}<|t|\): use \(e^{2\pi/r}>2\pi/r>1/r\). Such points exist at arbitrarily small positive height by the collar (5). Thus the last two values differ at every such point. In particular \(p_D\ne p_0\), and the *specific* homeomorphism \(Q_D^{-1}:X_0\to Y_D\) is not over \(p_0\). This disproves that strengthened description of this particular evaluation map; it does not disprove existence of a different over-base homeomorphism.

**P039 — Choice dependence with a proved common source [FREE consequence].** The intrinsic assembly is independent, by its specified biholomorphisms, of quotient sheets, period frames and sufficiently small cusp radii. For any two **compatible** selections of relative deformation and exterior correction in P033–P036, P033a–P033f and P034–P037 prove that both evaluations have this same source. Hence \(\mathcal E_{D'}\mathcal E_D^{-1}\) is a biholomorphism \((X_0,J_D)\to(X_0,J_{D'})\), and \(p_{D'}\mathcal E_{D'}\mathcal E_D^{-1}=p_D\). The three-choice composition law follows by cancellation. This supplies the premise that the first draft had merely assumed. It does not assert that the map is identity, that the selected atlases are equal, or that the old unconstrained C6 selection is among these compatible selections. Intrinsic marked naturality is P031; transport through these actual evaluations gives functorial maps on the selected carriers, which need not be the independent integral smooth maps of P019.

## The interface boundary

**P040 — The literal collar and the differential obstruction [FREE theorem; A04 Theorem 11].** In the open holomorphic base coordinate \(W=x+iy\) the literal native cap height is \(t(W)=(R/y)e^{4\pi ix}\). Its antiholomorphic derivative is
\[
 \partial_{\bar W}t=\tfrac{it}{2}(4\pi-1/y),
\]
nonzero for \(y>R=1/2\). The period family has local holomorphic sections of its base projection. If the literal attachment to the pure toric cap were holomorphic, composing its holomorphic height and one such section would make this nonholomorphic function holomorphic, a contradiction.

Extend \(\eta_R(0)=0\). It is a filled-disc homeomorphism onto its image, with inverse radius \(-4\pi R/\log|q|\). Moreover \(|\eta_R(t)|/|t|\to0\), so its real derivative at zero is zero. Suppose a local \(C^1\) diffeomorphism \(J\) to a corrected cap satisfies \(q_CJ=\eta_Rt\), and its image point is a smooth point of the reduced divisor. There \(dq_C\) has real rank two, since height is a nonzero unit times one transverse complex coordinate. The chain rule gives \(dq_C\,dJ=0\), impossible for invertible \(dJ\). Such smooth divisor points exist by perturbing a product chart so that exactly one coordinate vanishes. This is an obstruction to the stipulated marked smooth comparison. It neither refutes an unmarked diffeomorphism nor applies to the common-height \(H\), which satisfies a different equation.

**P041 — Literal-projection comparison (30): outside the commissioned scope.** The coordinator has removed the literal-\(p_0\) assertion from K10. The valid comparison furnished here, and by the landed C6 two-cover theorem for its own quotient, is over \(p_D\), as in (16). The stronger wording in the papers would additionally require, at its advertised quantifiers, a marked homeomorphism
\[
 J:(X_0,p_0)\longrightarrow(Y(D,P),p_Y),\qquad p_YJ=p_0,             \tag{18}
\]
preserving the retained finite markings and having full boundary class \((0,0)\). It is not a consequence of (16), and is not needed by the two-field analytic-realization input of the bare sphere endpoint.

A sufficient additional theorem would provide a filled cap homeomorphism \(J_N\) with \(q_CJ_N=\eta_{1/2}t\), an open-piece homeomorphism \(J_O\) with \(p_OJ_O=p_O\), and exact agreement \(G_{\rm can}J_Oe=J_Nf\) on the whole remaining overlap. P017 would then give (18). The relative radial lifting theorem proposed as Rank 3 in the review supplies a possible route and is reproduced verbatim in the decomposition's non-goals as **not commissioned**. It is neither assumed nor proved here. A claim for all extendible germs would also have to verify its fixed-base hypotheses and annular matching for that full family, rather than cite a constructed-constant supplier. The coordinator is to report this wording consequence to the owner. No mathematical hypothesis encoding (18) is inserted into the realization datum.

**P042 — Data versus theorems [FREE/CHARGED conclusion].** The finite data are \(\Lambda,A_i,v_i\), the marked cusp splitting \(\Lambda=U\oplus L\) with its ordered bases, and the fan with its edge directions, and \(\nu\). Factor-freeness is a mandatory property of general input; coprime invariant characters certify it without being extra choices in the quotient formula. Power, fixed-vector and unimodularity equations are also hypotheses on general input and proved at the native input. The fixed base is supplied once with its proper action, effective finite rotations, precise cusp geometry and compact truncations. In the general complex quotient theorem the base action is required to be biholomorphic; P003's smooth-action hypothesis is sufficient only for its smooth quotient theorem. The Noether presentation, affine extension, quotient charts, smooth gluing, signed native charge and native evaluation are constructions and theorems from these data.

A full extendible marked period germ is additional analytic input. C3 proves existence for its normalized admissible-constant family, with the fixed marked native period datum and its logarithmic lift. The general local period results hold for any finite positive rank and complex base as in P023; global completion uses the fixed curve hypotheses. The canonical corrected cap, canonical exponential puncture and holomorphic attachment are constructions from the germ and fan. Equal-height deformation, the exact zero defect (E), supported end correction and two-cover evaluation are theorems. The first selection retains the proved puncture equation, not a new premise about an unknown completion. P033b–P033e derive both filled biholomorphisms and the attachment square; the second selection uses its existing specification unchanged. The first C6 selection carries (PC) by its adopted definition (P033f), so the intrinsic evaluation of P037 and its projection equation in P038 hold for the canonical C6 atlas. No completed manifold or comparison map is data of the smaller realization functor.

The only homological premise of the bare native sphere endpoint is \(H_k(X_0;\mathbb Z)=0\) for \(2\le k\le5\). Simple connectivity, degree-one vanishing and top integral homology are separate native theorems; the realization functor does not prove the remaining vanishing. The endpoint is topological and needs an analytic atlas, not comparison (18) or smooth compatibility with the native radial collar. Literal Leray statements concern their actual projection: (16) does not transport the page of \(p_0\). General recognition, holomorphic filling-gauge equivalence, arbitrary-center extraction and the not-commissioned literal-projection comparison remain outside this functor's conclusions.

**P042a — Cusp complement and the papers' scope [remark].** The datum retains the splitting \(\Lambda=U\oplus L\) with both ordered bases, as well as the fan. Replacing \(U\) by the graph of an integral \(\varphi:U\to L\) changes the attachment by \((z,y)\mapsto(z,y-\varphi z)\), or \((p,\theta)\mapsto(p,\theta+\psi p)\) with \(\psi=\varphi B^{-1}\). A fibre-linear extension over the retained \(A_2\) cap must preserve every edge direction; the two coordinate directions and the diagonal direction \((-1,1)\) force \(\psi\) to be scalar. For the native open action, the permitted transvection is only the centralizer residue shear \(\varphi=z\gamma\otimes e_\delta\); its \(\psi=\operatorname{diag}(0,-z)\) fails the diagonal-edge condition when \(z\ne0\). The native filling vectors span a complement \(\langle v_1,v_2\rangle\), since their images modulo \(L\) have determinant \(-1\), but it differs from the landed \(\langle e_\gamma,e_u\rangle\) by the non-scalar \(\psi=\begin{pmatrix}1&6\\0&0\end{pmatrix}\). Independence of \(X(D,\nu)\) from the complement is therefore neither asserted nor known here. The papers must retain this splitting and its bases in their datum, or supply a separate independence theorem; a genuine filling-gauge extension likewise requires its separate theorem and cannot be inferred from the fibre-linear formula. This is a scope remark, not a new theorem or a new hypothesis.
