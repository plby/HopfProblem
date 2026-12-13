Model: GPT-6 (Codex). Reasoning effort: xhigh.

# CENTER_NATIVE_CUSP_INWARD_PUSH — accepted canonical ordinary mathematical proof

2026-10-22. Accepted after independent ordinary mathematical review, with all four required corrections incorporated. Original draft: [CENTER_NATIVE_CUSP_INWARD_PUSH_TEXTBOOK_DRAFT.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_INWARD_PUSH_TEXTBOOK_DRAFT.md), SHA-256 `fc9df4f41acc58045eafc66fb26d13876e9dab0000e6a7c8af941ede39945a1f`. Independent review: [CENTER_NATIVE_CUSP_INWARD_PUSH_TEXTBOOK_REVIEW.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_INWARD_PUSH_TEXTBOOK_REVIEW.md), SHA-256 `020dd55d241b3c9f62cc6bf87e5e39333c7f3ae3c6c893488d3d5f51999b3ecd`.

Corrections incorporated:

1. P046/P046a and P061 distinguish homological invariance from the dual-prism proof of cohomological invariance, with no homology-freeness hypothesis on the tubes.
2. P054/P054a–P054b fix the ordered projective-line ratios, prove the particular planar homeomorphism and compute its six opposite-side translations.
3. P054c proves coverage, local finiteness and every overlap of the actual translated hexagons before P054d pastes the lifted boundary map.
4. P071a/P074/P075 explicitly replace the all-degree section, including its degree-one branch, and retire the old prescribed degree-one and degree-three/four choices and universally quantified relative-product comparison as requirements of this proof.

Rejected corrections: none. The uniform collar parameter is explicitly chosen below its collar radius, and the coefficient-product representative comparison is made explicit, as noted in the review's checks. Original paragraph labels P046–P076 are retained; added labels are P046a, P054a–P054d and P071a. The review's §6 alternatives remain proposals for the owner's choice; they are not required corrections and are not substituted for the reviewed conditional cup proof here.

Acceptance is of the ordinary mathematical theorem actually stated: the marked tube homotopy and actual specialization equality are proved, while the higher-degree cup conclusions remain conditional on the open geometric formula CF2. No native sheaf conclusion or final topological endpoint is thereby discharged. This header supersedes the draft status and freezes ordinary mathematics only; it asserts no typed-interface or formal-proof readiness. Inspected source revision: `ab39a9dfed4b3a006171139996433c4d15c64770`.

# The marked cusp homotopy by inward pushes, and higher specialization by cup products

Accepted ordinary mathematical proof. The marked homotopy below is proved from the retained native cap hypotheses. The higher-degree theorem is conditional on the explicitly stated degree-two geometric formula in P064. That formula remains open here; CF2 is not discharged. No theorem is inferred from the existence of an interface for it.

Paragraphs P046–P076 and their sublabels are new. Paragraph numbers P001–P045, including their existing sublabels, refer to [the accepted cusp textbook](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FIBRE_TEXTBOOK.md). Their exact replacement and retention are specified in P075. This document supplies the new proofs; the synthesis and the reviews are not mathematical authorities. “CHARGED” includes the toric coordinates and marking in this document, as required by this task; general inward-push, covering, ring and lattice lemmas are FREE. This convention does not retroactively reclassify the retained standard-model results.

## Conventions and reusable topology

**P046 — Objects and retained inputs (FREE background; CHARGED identification).** All homology and cohomology have integral coefficients and are singular. Products of classes mean cup products. Products of spaces and their fundamental classes are ordered base first, angular factor second. Write \(T_\Lambda=\Lambda_\mathbb R/\Lambda\) for the torus of a free lattice. An exterior monomial is ordered by the indicated ordered lattice basis, not by its displayed name in a different coordinate system.

We use the native fan, character charts and quotient satisfying P002–P002a; the positive hexagon and its stabilizer and opposite-side identifications of P009, P011, P013–P015; the homology and natural evaluation results of P016–P021; and the compatible retraction of P023–P025a. These results remain inputs, with their original statements and proofs. The optional branch calculation P022–P022d is not an input. The independent sheaf and complete-preimage comparisons retain P032a and P040–P044c; only their invocation of the marked homotopy and specialization changes. No analytic construction of a different space is used.

The standard covering theorem used below is the covering homotopy theorem, including uniqueness, [Hatcher, *Algebraic Topology*, Proposition 1.30](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). Homological homotopy invariance is Hatcher, Theorem 2.10; cohomological homotopy invariance is the dual prism argument in §3.1, printed p. 201, spelled out in P046a; the universal coefficient theorem is Theorem 3.2; cup naturality is Proposition 3.10; the integral torus exterior ring is Example 3.16 following Theorem 3.15. Evaluation is natural: \(\langle f^*a,x\rangle=\langle a,f_*x\rangle\). The torus assertion includes evaluation of ordered character products on ordered coordinate subtori. These are the only external algebraic-topological facts used in the replacement proofs. In particular no duality theorem for the singular fibre is used.

**P046a — Cohomological homotopy invariance without homology hypotheses (FREE).** Let \(f,g:X\to Y\) be continuous maps and let a continuous homotopy join them. The singular prism operator is a family \(P_n:C_n(X;\mathbb Z)\to C_{n+1}(Y;\mathbb Z)\) satisfying
\[
 g_\#-f_\#=\partial P+P\partial.
\]
Dualize the chain groups into \(\mathbb Z\). The operators \(P^*\) lower cochain degree by one and satisfy
\[
 g^\#-f^\#=P^*\delta+\delta P^*.
\]
For a cocycle \(a\), the first term on the right vanishes and the second is a coboundary. Thus \(g^*[a]=f^*[a]\) in every cohomological degree. This is the cohomological prism argument in the cited §3.1. It needs no freeness or computation of the spaces' homology, so it applies in particular to the tube homotopies used in P061.

**P047 — A supported push in one corner chart (FREE).** Let \(P\) be Hausdorff, let \(P^\circ\) be its specified interior, and let a boundary chart identify an open subset \(U\) with a relatively open subset \(O\) of
\[
 Q=[0,\infty)^k\times\mathbb R^{n-k},\qquad k\geq1.
\]
Assume that \(P^\circ\cap U\) corresponds exactly to the points with all the first \(k\) coordinates positive. Given \(p\in U\) and an open neighbourhood \(V\) of \(p\), shrink \(U\) inside \(V\). Choose \(a<b<c\) positive so that the closed relative ball of radius \(c\) about the chart image of \(p\) lies in \(O\). Let
\[
 \chi(x)=\max\{0,\min\{1,(b-\|x-x_p\|)/(b-a)\}\}.
\]
It is one on the relative \(a\)-ball and has compact support in the relative closed \(b\)-ball. Set \(v=(1,\ldots,1,0,\ldots,0)\), with \(k\) ones. Choose \(d>0\) with \(d\|v\|<c-b\). For \(s\in[0,1]\) define in the chart
\[
 x\longmapsto x+s d\chi(x)v,                                      \tag{IP1}
\]
and define the map to be the identity outside the chart. If \(\chi(x)\ne0\), its segment lies in the relative \(c\)-ball and hence in the chart; otherwise it is fixed. The compact support, transferred to the Hausdorff space \(P\), is closed and contained in \(U\). Off that support the formula is the identity in a neighbourhood, so the extension is jointly continuous in \((s,p)\), including at the edge of \(U\).

This homotopy starts at the identity, preserves \(P^\circ\), and preserves \(V\). For \(s>0\), a boundary point with \(\chi>0\) goes to \(P^\circ\), because every zero constrained coordinate becomes positive. Therefore, if a boundary point has boundary image, the map fixed that point. This last assertion is stronger than merely preserving the interior and is indispensable in the next proof. A point outside \(U\) is fixed, and a point of \(U\) stays in \(U\); these observations justify the preservation of \(V\) without a bound on cumulative displacement.

**P048 — A compact boundary moves into the interior (FREE).** Suppose every point of \(B=P\setminus P^\circ\) has such a chart, with its specified interior, and \(B\) is compact. For every open \(V\supset B\) there is a continuous
\[
 H:[0,1]\times P\longrightarrow P
\]
which starts at the identity, fixes \(P\setminus V\), preserves \(V\) and \(P^\circ\), and satisfies
\[
 H(s,B)\subset V\cap P^\circ\quad(0<s\leq1).                       \tag{IP2}
\]
Choose the charts and cutoffs of P047 so that their sets \(\{\chi_j>0\}\) cover \(B\), and extract a finite subcover. Compose their homotopies in a fixed order at the same parameter:
\[
 H_s=\psi_{m,s}\circ\cdots\circ\psi_{1,s}.
\]
Finite composition is jointly continuous. Its support and preservation statements follow by induction. Fix \(s>0\). If the final image of a point of \(B\) were in \(B\), no intermediate image could be interior, since every subsequent map preserves the interior. Each step therefore had boundary input and boundary output, and P047 says it fixed its input. All intermediate points would equal the original point. One of the cutoffs is positive there, so that step must send it to the interior, a contradiction. This proves (IP2) simultaneously for every positive parameter. If \(B\) is empty, the identity suffices.

There is no injectivity or monotonicity assertion about \(H_s\). In particular it need not preserve a depth function or give a collar. The proof only needs boundary-compatible topological charts, not differentiability, a vector field, or a partition of unity.

**P049 — The collared-boundary version (FREE).** The same boundary homotopy follows if a compact closed subset \(B\) already has a collar \(h:B\times[0,a)\to P\), with \(h(b,0)=b\) and \(h(b,t)\in P^\circ\) for \(t>0\). For an open \(V\supset B\), the inverse image of \(V\) contains \(B\times[0,d]\) for some \(0<d<a\), by a finite subcover of \(B\) and the product topology. Then \((s,b)\mapsto h(b,sd)\) is the required homotopy on \(B\). This is an alternative hypothesis, not a collar-existence theorem used in P048.

**P050 — Equivariance survives a lifted homotopy (FREE).** Let \(p:E\to X\) be a covering, with a group \(\Gamma\) acting on \(E\) by deck transformations. Let \(A\) carry an action by homeomorphisms of a group \(\Delta\), let \(d:\Delta\to\Gamma\) be a homomorphism, and suppose
\[
 f_0:A\to E,\quad f_0(\delta a)=d(\delta)f_0(a),
\]
are continuous data. Suppose \(K:[0,1]\times A\to X\) starts at \(pf_0\) and satisfies \(K(s,\delta a)=K(s,a)\). The covering homotopy theorem gives its unique lift \(\widetilde K\) starting at \(f_0\). The two functions \(\widetilde K(s,\delta a)\) and \(d(\delta)\widetilde K(s,a)\) lift the same homotopy and have the same initial values. Uniqueness gives
\[
 \widetilde K(s,\delta a)=d(\delta)\widetilde K(s,a).                \tag{IP3}
\]
No construction of equivariant cutoff functions is required: the pushes are made on the quotient and their homotopy is then lifted. A restriction of a covering to the inverse image of any subspace is a covering, since each evenly covered neighbourhood restricts to the corresponding subspace neighbourhood. We will use this observation for the positive part.

**P051 — Equal lattice displacements give a straight homotopy (FREE).** Let \(\Lambda\subset\mathbb R^m\), \(L\subset\mathbb R^n\) be full lattices and let \(d:\Lambda\to L\) be a homomorphism. If continuous functions \(f_0,f_1:\mathbb R^m\to\mathbb R^n\) satisfy
\[
 f_i(x+\lambda)=f_i(x)+d(\lambda),
\]
then \((1-s)f_0(x)+sf_1(x)\) has the same displacement, because \((1-s)d(\lambda)+sd(\lambda)=d(\lambda)\). It descends to a homotopy of maps \(T_\Lambda\to T_L\). No equality of their values at a basepoint is needed. The quotient projection is open, so its product with the interval is a quotient map; this proves joint continuity after descent. Keeping an independent torus coordinate fixed gives the product version. This argument scales the difference of two equally equivariant lifts; it does not scale a nonzero integral defect of a single torus map.

## Positive toric coordinates and the actual marking

**P052 — The marked lattices and the toric tube (CHARGED).** Fix \(L=\mathbb Zw\oplus\mathbb Zd\), \(B=\mathbb Zg\oplus\mathbb Zu\), and
\[
 B_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
 B_0g=-d,\quad B_0u=w,
 \qquad F=T_B\times T_L.
\]
The toric lattice is \(N=L\oplus\mathbb Z\). The rays are \((a,b,1)\), and the maximal cones are the up and down unit triangles in P002. Their three rays are an integral basis. On a chart with coordinates \((x_0,x_1,x_2)\) the height is \(t=x_0x_1x_2\); on the dense torus write its characters as \((U_0,U_1,t)\). Translation by \(\mu\in L\) acts by
\[
 (U_0,U_1,t)\longmapsto(U_0t^{\mu_0},U_1t^{\mu_1},t).              \tag{IP4}
\]
Let \(\mathcal N=\{|t|<1\}/L\), \(W=\{t=0\}\), \(\mathcal N_\varepsilon=\{|t|<\varepsilon\}\), and \(i_\varepsilon:W\hookrightarrow\mathcal N_\varepsilon\) be the literal inclusion. Denote the collapse of P015 by \(c:F\to W\). The prescribed nearby marking is
\[
 j_r(z,y)=\big[(e^{-(\log r)B_0\widetilde z+2\pi i\widetilde y},r)\big],
 \qquad 0<r<1.                                                    \tag{IP5}
\]
A change \(\widetilde z\mapsto\widetilde z+\beta\) induces (IP4) with
\[
 d(\beta)=-B_0\beta=(-\beta_1,\beta_0);                            \tag{IP6}
\]
a change of angular lift by an integer leaves the complex coordinates unchanged. Thus (IP5) is a well-defined map on \(F\).

**P053 — Positive charts with the actual subspace topology (CHARGED).** Let \(\widetilde P\) be the union in \(\{|t|<1\}\) of the nonnegative real octants in the toric charts, and let \(P=\widetilde P/L\subset\mathcal N\). Taking the modulus of each chart coordinate commutes with every monomial transition on its domain: modulus commutes with products and integer powers, and a coordinate occurring with a negative exponent is nonzero there. It also commutes with deck translation, viewed as translation of the chart label. Hence positivity is independent of the chart and deck representative.

Here is the local statement needed for P047, including its topology. Around any lift of a positive point choose an injective quotient neighbourhood for the free properly discontinuous action, contained in a toric chart. In that neighbourhood the positive locus is exactly the intersection with the nonnegative real octant. Indeed transition to any other positive representative and its inverse are monomials in nonnegative variables with every inverted variable positive. Restrict the complex chart homeomorphism to this locus. Its restriction is a homeomorphism for the subspace topology. It is open relative to \(P\), because its ambient quotient neighbourhood is open. At a point with \(k\) zero coordinates, shrink the other coordinates into positive open intervals. The resulting positive chart is an open subset of \([0,\infty)^k\times\mathbb R^{3-k}\). On overlaps the set of zero coordinates, equivalently the incident toric divisors, is preserved. Shared zero coordinates differ by multiplication by positive units; the remaining coordinates are positive monomials. In particular the locus with all coordinates positive is independent of the chart.

Consequently \(P\) satisfies P048 with \(P^\circ=\{t>0\}\) and boundary \(B^+=\{t=0\}\cap P\). This uses the specified corner interior, not the interior of \(P\) in the complex threefold. The depth \(\rho=t|_P\) is continuous and nonnegative. The compact positive sublevel of P027, whose compactness proof is retained, gives compactness of \(B^+\): it is the closed zero set inside that compact sublevel. The ambient cap is Hausdorff, so \(P\) is Hausdorff. These checks establish all the hypotheses of P048. No smooth atlas needs to be constructed.

**P054 — The fixed planar hexagon and base coordinates (CHARGED).** Let \(S^+\) be the positive divisor of the ray \((0,0,1)\). We fix below a particular planar realization of this divisor; an unspecified homeomorphism of a disc with a hexagon would not determine the marked translations. Its planar image is
\[
 H=\{(X,Y): |X|\leq1,\ |Y|\leq1,\ |Y-X|\leq1\}.
\]
The base-coordinate map and its inverse are
\[
 G(z_0,z_1)=(2z_1-z_0,z_1-2z_0),\qquad
 G^{-1}(X,Y)=((X-2Y)/3,(2X-Y)/3).
\]
Substitution verifies both inverse identities. The normalization in P054a and the paired-side computation in P054b determine exactly which map to \(H\) is used.

**P054a — The normalized positive-divisor homeomorphism (CHARGED).** In the three ordered projective line coordinates of the retained three-point blowup presentation, write \([a_i:b_i]\), with nonnegative real representatives, and put
\[
 \lambda_i=\frac{a_i^2}{a_i^2+b_i^2},\qquad
 X=\lambda_0-\lambda_1,\quad Y=\lambda_2-\lambda_1.
\]
The denominator is positive, and the ratio is independent of the representative. On the positive dense torus the ordered line coordinates are \([U_0:1]\), \([1:U_0U_1]\), and \([U_1:1]\). These directions extend over the boundary in the blowup presentation. Their relation is
\[
 \lambda_0\lambda_1\lambda_2=(1-\lambda_0)(1-\lambda_1)(1-\lambda_2).
\]
They identify \(S^+\) with this locus in \([0,1]^3\). In its interior one recovers
\[
 U_0=\sqrt{\lambda_0/(1-\lambda_0)},\qquad
 U_1=\sqrt{\lambda_2/(1-\lambda_2)},
\]
and the relation fixes the middle line coordinate. On the boundary at least one coordinate is zero and one is one: a zero factor on one side of the relation forces a zero factor on the other side. The remaining direction \([\sqrt{\lambda_i}:\sqrt{1-\lambda_i}]\) parametrizes the corresponding blowup boundary interval. Its endpoints are the corresponding torus-fixed points. The retained boundary charts identify those endpoints precisely at adjacent intervals. Thus the line data reconstruct one positive point, including at every boundary point, and every triple in the displayed locus occurs.

For \((X,Y)\in H\), write the triple as \((X+t,t,Y+t)\). Its allowed interval is
\[
 \max(0,-X,-Y)\leq t\leq\min(1,1-X,1-Y).
\]
Each lower bound is at most each upper bound by the three hexagon inequalities, so this interval is nonempty. At the left endpoint the product of the three coordinates is zero; at the right endpoint the product of their complements is zero. Their difference is continuous. On a nondegenerate allowed interval it is strictly increasing: if \(t<t'\), all coordinates at \(t'\) are positive and strictly larger than those at \(t\), so their product strictly increases; the complement product is nonincreasing. The intermediate value theorem therefore gives exactly one zero. If the interval is a singleton, both products are zero there, so it again gives exactly one zero. This proves bijectivity of the planar map. It is continuous, its source is compact, and its target is Hausdorff, so it is a homeomorphism. Write \(h(P)\in S^+\) for its inverse at \(P\in H\). Every later use of \(h(P)\) refers to this fixed realization.

**P054b — Opposite sides in the fixed realization (CHARGED).** In clockwise side order the triples are
\[
 (0,1,t),\ (0,t,1),\ (t,0,1),\ (1,0,t),\ (1,t,0),\ (t,1,0),
 \qquad 0\leq t\leq1.
\]
The opposite-side deck identification preserves the free projective coordinate, hence preserves \(t\). For the first three sides, subtracting \((X,Y)\) from its opposite-side value gives respectively \((2,1),(1,-1),(-1,-2)\); the other three differences are their negatives. The same calculation includes the endpoints. These are exactly \(G(n_k)\) for the six base translation vectors below.

The six opposite-side translation vectors in the \(z\)-plane and the six boundary rays, in order, are
\[
\begin{array}{c|c|c|c}
 k&n_k&r_k&-B_0n_k=-r_k\\\hline
0&(0,1)&(1,0)&(-1,0)\\
1&(1,1)&(1,-1)&(-1,1)\\
2&(1,0)&(0,-1)&(0,1)\\
3&(0,-1)&(-1,0)&(1,0)\\
4&(-1,-1)&(-1,1)&(1,-1)\\
5&(-1,0)&(0,1)&(0,-1)
\end{array}                                                       \tag{IP7}
\]
The opposite-side identification says precisely that, whenever \(P\) and \(P+G(n_k)\) lie on the paired sides,
\[
 h(P+G(n_k))=\operatorname{deck}_{-r_k}h(P).
\]
This is an equality in the toric covering space, before taking the cap quotient. It follows from translating the component of ray \(r_k\) to the component of ray zero. The surviving boundary character is unchanged; its positive value identifies the two side parameters. The retained opposite-side theorem asserts the same equality, including endpoints.

**P054c — Coverage, local finiteness and all overlaps (CHARGED fixed-lattice calculation).** Put \(D_H=G^{-1}(H)\) and
\[
 Q(z)=z_0^2-z_0z_1+z_1^2,\qquad
 B_Q(z,v)=z_0v_0-\tfrac12(z_0v_1+z_1v_0)+z_1v_1.
\]
Thus \(Q(z)=B_Q(z,z)\). The inequalities defining \(D_H\) are
\[
 2|B_Q(z,e_0)|\leq1,\quad 2|B_Q(z,e_1)|\leq1,\quad
 2|B_Q(z,e_0+e_1)|\leq1.
\]
Indeed the doubled forms are \(-Y,X,X-Y\), respectively. Since
\(Q(z)=\tfrac12(z_0^2+z_1^2)+\tfrac12(z_0-z_1)^2\), it is positive definite and proper. For a fixed \(z\), the set of lattice points \(n\) satisfying \(Q(z-n)\leq Q(z)\) is nonempty and finite. Choose a minimum there; it is a global minimum on \(\mathbb Z^2\). For \(w=z-n\) and \(v=e_0,e_1,e_0+e_1\), comparison with \(n+v\) and \(n-v\), and the identity \(Q(v)=1\), give
\[
 0\leq Q(w\mp v)-Q(w)=1\mp2B_Q(w,v).
\]
Hence \(w\in D_H\). This proves that the translates \(n+D_H\) cover \(\mathbb R^2\).

The formula for \(G^{-1}\) gives \(D_H\subset[-1,1]^2\). A bounded neighbourhood can therefore meet \(n+D_H\) only for lattice points \(n\) in its difference with \([-1,1]^2\), a bounded set containing finitely many lattice points. This proves local finiteness. Each translated cell is closed, because \(H\) is closed and \(G\) is continuous.

To classify every overlap, suppose \(P,P+G(m)\in H\). Subtract their three defining inequalities to obtain
\[
 |2m_1-m_0|\leq2,\quad |m_1-2m_0|\leq2,\quad |m_0+m_1|\leq2.
\]
Using
\[
 3m_0=(m_0+m_1)-(m_1-2m_0),\qquad
 3m_1=(2m_1-m_0)+(m_0+m_1),
\]
integrality gives \(|m_0|,|m_1|\leq1\). Of the nine possibilities, the first two inequalities exclude \((1,-1)\) and \((-1,1)\). Thus \(m=0\) or \(m\) is one of (IP7)'s six vectors. Substituting those six vectors into the inequalities for both \(P\) and \(P+G(m)\) forces \(P\), respectively, onto
\[
 X=-1,\quad Y-X=1,\quad Y=1,\quad X=1,\quad Y-X=-1,\quad Y=-1.
\]
P054b's checked opposite-side equality therefore applies on every overlap, including vertex overlaps. Coverage, closedness and local finiteness now supply the exact hypotheses for the closed-set pasting below. No polygon homology-class normalization has entered this calculation.

**P054d — The boundary map and its exact deck lift (CHARGED).** On the translate indexed by \(n\in\mathbb Z^2\), define
\[
 \widetilde b(z)=\operatorname{deck}_{-B_0n}\,h(G(z-n)).             \tag{IP8}
\]
On two intersecting translates, the hexagon points differ by \(G(n-n')\). P054c gives one of the side cases in (IP7), or equality; thus their deck discrepancy is \(-B_0(n-n')\). Multiplying by \(\operatorname{deck}_{-B_0n'}\) makes the two expressions in (IP8) identical. This also covers a vertex shared by three cells, by applying the same pairwise equality. Local finiteness and the closed-set pasting lemma prove continuity. Replacing \(n\) by \(n+\beta\) gives
\[
 \widetilde b(z+\beta)=\operatorname{deck}_{-B_0\beta}\widetilde b(z).
                                                                    \tag{IP9}
\]
It descends to \(b:T_B\to B^+\), and the definition of the collapse gives
\[
 c(z,y)=y\cdot b(z).                                                \tag{IP10}
\]
In particular its displacement is (IP6), with its minus sign; an arbitrary homeomorphism of an unmarked torus would not suffice.

For clarity, \(b\) is onto: a positive central point has a zero ray, which can be translated to zero; it is then a positive point of this divisor. It is one-to-one: the positive polar-fibre identification reduces equality to the stated side identifications, and their \(G^{-1}\)-coordinates differ by integers. A continuous bijection from compact \(T_B\) to Hausdorff \(B^+\) is a homeomorphism. This also gives a second proof of boundary compactness. This paragraph does not compute the homology coordinates of the polygon class.

**P055 — The angular action descends on the whole positive tube (CHARGED).** The angular torus \(T_L\) acts on a toric chart by multiplying its \(i\)-th coordinate by the unit complex number obtained by evaluating the dual ray character at \(y\). These formulas agree under monomial transitions. Their product is one, since the sum of the three dual ray characters is the height character and the latter is trivial on \(T_L\). Thus the action preserves height. It is jointly continuous by the chart formulas. Translation of a ray adds only a multiple of the height character to its dual character, so it leaves this phase unchanged. Therefore the action commutes with (IP4), and descends to \(\mathcal N\). Restricting gives a continuous map \(T_L\times P\to\mathcal N\). This proves the action needed in (IP10) also at zero coordinates; an argument that only defines phases on the dense torus would be insufficient.

**P056 — Positive logarithmic coordinates (CHARGED).** For \(0<t<\varepsilon<1\), all three chart coordinates are nonzero. The dense torus has the unique character coordinates \((U_0,U_1,t)\). On its positive part define
\[
 q=(\log U_0,\log U_1)/\log t\in\mathbb R^2.
\]
The denominator is nonzero. Under (IP4), \(q\) changes to \(q+\mu\). Hence
\[
 P^\circ\cap\mathcal N_\varepsilon\ \cong\ T_L\times(0,\varepsilon),
 \qquad [(U,t)]\longmapsto([q],t),                                \tag{IP11}
\]
with inverse \(([q],t)\mapsto[(e^{(\log t)q},t)]\). Both directions are continuous: their lifted formulas are continuous and equivariant, and the open quotient maps give continuity on the quotients. Choosing a different representative \(q+\mu\) changes the inverse by exactly (IP4). This proves inverse well-definedness as well as both inverse identities. These are positive-interior coordinates only; no logarithm is used at height zero.

**P057 — Pushing the actual collapse (CHARGED application of P048).** Fix any \(0<\varepsilon<1\). Apply P048 with \(V=\{\rho<\varepsilon\}\subset P\). Define
\[
 K(s,z,y)=y\cdot H(s,b(z)).                                       \tag{IP12}
\]
P055 gives continuity into \(\mathcal N_\varepsilon\); P054d gives \(K(0,-)=i_\varepsilon c\). At \(s=1\) write \(H(1,b(z))\) in (IP11) as \((f(z),a(z))\), with \(f:T_B\to T_L\) and \(a:T_B\to(0,\varepsilon)\) continuous. We have kept the angular coordinate \(y\) unchanged. This operation is made on \(T_B\times T_L\). It is not required to descend through the stabilizer quotient defining \(W\) at intermediate positive times; those stabilizers are precisely what disappear upon entering the interior.

**P058 — Lifted displacement of the pushed map (CHARGED application of P050).** The positive deck cover \(\widetilde P\to P\) is the restriction of the cap's deck covering, by positivity being invariant under charts and deck translations. Lift \((s,z)\mapsto H(s,b([z]))\), starting at (IP8). By P050 and (IP9) the lift has displacement \(-B_0\beta\) at every time. At time one its height is \(a([z])>0\); let \(\widetilde U(z)\) be its two positive torus characters. Then
\[
 \widetilde U_i(z+\beta)=\widetilde U_i(z)a([z])^{(-B_0\beta)_i}.
\]
Consequently the continuous function
\[
 \widetilde f(z)=\log\widetilde U(z)/\log a([z])
\]
is a lift of \(f\) and satisfies
\[
 \widetilde f(z+\beta)=\widetilde f(z)-B_0\beta.                    \tag{IP13}
\]
This establishes the exact integral displacement of the actual pushed map, rather than identifying only its rational homology action.

**P059 — The marked homotopy in every tube (CHARGED theorem).** For every \(0<r<\varepsilon<1\),
\[
 i_\varepsilon c\simeq j_r:F\longrightarrow\mathcal N_\varepsilon. \tag{IP14}
\]
First use (IP12). Next, in the coordinates (IP11), keep \(f(z)\) fixed and replace its height by
\[
 a_s(z)=(1-s)a(z)+sr.
\]
Both endpoints lie strictly between zero and \(\varepsilon\); so does every convex combination. Multiplying by the unchanged angular coordinate gives a homotopy inside the tube to the constant-height map with positive coordinate \(f\). Finally apply P051 to \(\widetilde f\) and \(z\mapsto-B_0z\), using (IP13), at that constant height and with angular coordinate fixed. Its endpoint is exactly (IP5). Concatenate the three homotopies on the three equal closed subintervals of \([0,1]\). Their endpoint equalities give continuity by pasting. This proves (IP14).

The statement asks for a homotopy separately for each tube. It needs neither one homotopy simultaneously chosen for all \(\varepsilon\), nor a family of homeomorphisms of the positive fibres. The bound \(\varepsilon<1\) is enough for this theorem; the retraction bound enters only in P061.

**P060 — The native marking (CHARGED).** The native cap identification is the identity in the marked character charts, preserves height and deck translation, and sends the model collapse to the native collapse. Before the affine correction, the native collar at angle \(s\) has exponent
\[
 (-(\log r+2\pi is)z_1+2\pi iz_2,
    (\log r+2\pi is)z_0+2\pi iz_3).
\]
Let \(c_0\in\mathbb R^4\) be the specified affine cusp shift, and let \(M_0\) be the integral shear displayed in P061. The native formula replaces the full lift \(z\) by \(z+k(s)\), where
\[
 k(s)=-s c_0-\tfrac12s(s-1)(M_0-I)c_0.
\]
At \(s=0\), \(k(0)=0\), so the marking used in the native tube is literally (IP5) under the native cap identification. At a fixed other angle a translation by \(k(s)\) is homotopic to the identity via translation by \(u k(s)\), \(0\leq u\leq1\). This latter assertion is only at a fixed angle; it does not scale a mapping-torus defect. The native horocyclic collar uses real coordinate \(s/2\) and imaginary coordinate \(R/r\); it introduces no change to these toric angular or lattice coordinates. Transporting (IP14) gives the native marked tube homotopy with exactly its prescribed inclusion. Forgetting the tube gives the corresponding homotopy in the full cap.

**P061 — Specialization and monodromy (CHARGED application of FREE homotopy invariance).** Suppose additionally \(\varepsilon\) is at most the positive bound of the retained compatible retraction, and let \(R_\varepsilon:\mathcal N_\varepsilon\to W\) be its endpoint. Since \(R_\varepsilon i_\varepsilon=1_W\), applying it to (IP14) gives \(R_\varepsilon j_r\simeq c\). By P046a, therefore, in every degree
\[
 \operatorname{sp}^b=j_r^*R_\varepsilon^*=c^*.                     \tag{IP15}
\]
The equality applies to the actual maps. Compatibility of the retained retractions under decreasing \(\varepsilon\) proves independence of the tube. The equation also proves independence of the chosen inward pushes.

For the circuit let
\[
 M_0=\begin{pmatrix}1&0&0&0\\0&1&0&0\\0&1&1&0\\-1&0&0&1\end{pmatrix}.
\]
The sector formula obtained by replacing \(\log r\) with \(\log r+2\pi is\) satisfies \(J_{r,s+1}M_0=J_{r,s}\). Indeed the angular increment \(B_0z\) cancels the additional logarithmic exponent. Thus \(s\mapsto J_{r,s}\) joins \(j_r\) to \(j_rM_0^{-1}\) within \(\mathcal N_\varepsilon\). Cohomological homotopy invariance from P046a and (IP15) imply
\[
 (M_0^{-1})^*c^*a=c^*a.                                          \tag{IP16}
\]
The cohomological matrix is \(T_0=(M_0^{-1})^{\mathsf t}\). Nothing here uses a continuous scaling of the torus shear.

## Low degrees and the cup argument

**P062 — Bases and evaluation, with the polygon distinguished (CHARGED conventions).** Order the homology basis of \(H_1(F)\) as \((g,u,w,d)\), and its dual cohomology basis as \((\gamma,u,w,\delta)\). In degree two use
\[
 E_2=(g\wedge u,g\wedge w,g\wedge d,u\wedge w,u\wedge d,w\wedge d),
 \quad E^2=(\gamma u,\gamma w,\gamma\delta,uw,u\delta,w\delta).
\]
In degree three use \((g\wedge u\wedge w,g\wedge u\wedge d,g\wedge w\wedge d,u\wedge w\wedge d)\) and its ordered dual. The top homology class is \(g\wedge u\wedge w\wedge d\), dual to \(\gamma uw\delta\).

Let \(z_P\in H_2(W)\) be the polygon class: the image of the signed polygon chain crossed with the point of angular coordinate zero. It is the first generator in the currently constructed central homology coordinates. Let \(D_1,D_2,D_3\) be the images of the first three complex-oriented boundary projective lines, and set
\[
 C_2:H_2(W)\overset\sim\longrightarrow\mathbb Z^4,
 \qquad (z_P,[D_1],[D_2],[D_3])\longmapsto(e_0,e_1,e_2,e_3).
\]
The retained relative-pair construction supplies this basis and free homology in all degrees. Write \(\xi_0,\xi_1,\xi_2,\xi_3\in H^2(W)\) for its evaluation-dual basis. Define separately \(z_B=c_*[T_B\times\{0\}]\). We do not identify \(z_P\) with \(z_B\) by a choice of notation. Their required equality is one of the outstanding geometric comparisons below. This distinction corrects a possible overreading of the accepted notation (5). P021’s geometric base-class basis and its free-rank conclusions are retained; equation (5) does not identify that basis with the polygon-based coordinates used here.

**P063 — Degrees zero and one without graph-coordinate choices (CHARGED, using FREE splitting).** Let \(p:W\to T_B\) and \(s:T_B\to W\) be the retained base projection and base section. Their actual equations are \(ps=1\), \(s(z)=c(z,0)\), and \(pc(z,y)=z\). As \(H_1(W)\) and \(H_1(T_B)\) are free of rank two, the split surjection \(p_*\) is an isomorphism. Indeed \(H_1(W)=\ker p_*\oplus s_*H_1(T_B)\); tensoring with \(\mathbb Q\) shows that \(\ker p_*\) has rank zero, and a subgroup of a free abelian group has no nonzero element of rank zero. Thus \(s_*p_*=1\). The displayed equation for \(pc\) now implies \(c_*=s_*\operatorname{pr}_{B*}\) in degree one.

If \(\gamma_B,u_B\) are the coordinate classes of \(T_B\), define
\[
 a=p^*\gamma_B,\qquad b=p^*u_B.
\]
Then \(c^*a=\gamma\), \(c^*b=u\), and \(a,b\) are an integral basis of \(H^1(W)\). This does not identify that basis with any separately chosen theta-graph coordinate isomorphism. Both \(F\) and \(W\) are path connected by the retained geometry; the induced degree-zero map preserves the point-class augmentation and is an isomorphism. These conclusions are independent of P064.

**P064 — The exact low-degree geometric matrix formula (CHARGED, OPEN).** The required remaining assertion is the equality of actual homology maps
\[
 C_2(c_*x)=A(E_2(x))\quad(x\in H_2(F)),\qquad
 A(x_0,\ldots,x_5)=(x_0,-x_2,-x_1-x_2+x_3+x_4,x_3).               \tag{CF2}
\]
Here \(E_2(x)\) means the coordinates in the ordered basis of P062. Explicitly the six geometric column assertions are
\[
\begin{array}{c|rrrrrr}
 &g\wedge u&g\wedge w&g\wedge d&u\wedge w&u\wedge d&w\wedge d\\\hline
 z_P&1&0&0&0&0&0\\
 D_1&0&0&-1&0&0&0\\
 D_2&0&-1&-1&1&1&0\\
 D_3&0&0&0&1&0&0
\end{array}                                                       \tag{IP17}
\]
The first column requires \(z_B=z_P\). The last column follows from the already proved nullhomotopy of the angular torus in \(W\): move its base point along a path to a theta vertex, where the angular torus is collapsed. The four middle columns require the actual mixed-cycle comparison; they are not consequences of the displayed integer matrix.

**P065 — What the missing geometric comparison must prove (CHARGED, OPEN).** Put
\[
 \theta_1(v)=v_1,\quad\theta_2(v)=-v_0-v_1,\quad\theta_3(v)=v_0.
\]
These are the boundary characters in the actual orientation convention. For the second one the chosen representative ray is \(d-w\), opposite to the second boundary side's ray \(w-d\); using a ray normal without checking the surviving character would reverse a sign. The mixed identity to be proved is
\[
 c_*(\beta\times v)=\sum_{k=1}^3\theta_k(B_0\beta)\theta_k(v)[D_k]. \tag{IP18}
\]
Since \(B_0\beta=(\beta_1,-\beta_0)\), its coefficients are
\[
 (-\beta_0v_1,\ -\beta_0v_0-\beta_0v_1+\beta_1v_0+\beta_1v_1,
      \beta_1v_0).
\]
Thus (IP18), the first-column comparison and angular vanishing imply every column of (IP17), by taking \(\beta=g,u\) and \(v=w,d\). Conversely (CF2) implies these identities by bilinearity. This is an exact reduction of the obligation.

The retained arithmetic of the oriented dual graph gives displacements
\[
 E_1=(1/3,-2/3),\quad E_2=(1/3,1/3),\quad E_3=(-2/3,1/3),
\]
and \(\sum a_kE_k=(-a_3,-a_1)\) when \(\sum a_k=0\). With displacement \(-B_0\beta\), this gives the proposed edge coefficients \(a_k=\theta_k(B_0\beta)\). What is still needed is the comparison of those graph coefficients with the actual singular cycles of the chosen base map, followed by the image of each edge crossed with an angular circle. Over edge \(k\), the surviving character must have degree \(\theta_k(v)\), with the interval oriented by increasing logarithm of that character; the induced relative two-cycle must be the corresponding positive generator in \(H_2(D_k,\{P,Q\})\). The map from absolute to this relative group is an isomorphism, by the pair sequence for two points. One must also identify the polygon chain with the image of the ordered base fundamental class, including its absolute class rather than only its relative image. A relative equality alone could differ by double-sphere classes. Those comparisons are precisely the missing statements; the numerical graph formula alone proves none of them. We leave (CF2) open and use it as a named hypothesis from P066 onward.

**P066 — The degree-two pullback, conditional on (CF2) (CHARGED matrix application; FREE duality).** Natural evaluation and the free preceding homology identify \(c^*\) with the transpose of the actual map in (CF2). Hence a class with coordinates \((z_0,z_1,z_2,z_3)\) in the \(\xi\)-basis pulls back to
\[
 (z_0,-z_2,-z_1-z_2,z_2+z_3,z_2,0)\quad\hbox{in }E^2.             \tag{IP19}
\]
This is proved by evaluating on each of the six basis cycles: the \(i\)-th value is the dot product of \(z\) with the \(i\)-th column of (IP17). In particular
\[
 c^*\xi_0=\gamma u,\quad c^*\xi_1=-\gamma\delta,
 \quad c^*\xi_2=-\gamma w-\gamma\delta+uw+u\delta,
 \quad c^*\xi_3=uw.                                               \tag{IP20}
\]
Set \(C=\xi_3\), \(D=-\xi_1\); then \(c^*C=uw\), \(c^*D=\gamma\delta\).

The matrix \(A\) has the section
\[
 S(y_0,y_1,y_2,y_3)=(y_0,0,-y_1,y_3,y_2-y_1-y_3,0),
\]
since substitution gives \((y_0,y_1,y_2,y_3)\). Its dual is injective. The fixed-lattice calculation P038 identifies degree-two fixed vectors by \(x_5=0\), \(x_4=-x_1\). Conversely such an \(x\) has the unique preimage
\[
 (x_0,x_1-x_2,x_4,x_3-x_4)
\]
under (IP19). This proves the integral isomorphism onto the full fixed lattice, conditional on (CF2), without deducing the geometric formula from the section identity. For example, the preimage of \(\gamma w-u\delta\) is \(\xi_1-\xi_2+\xi_3\). Every coefficient here is integral.

**P067 — Cup-generation surjectivity (FREE).** Let \(f:A^*\to R^*\) be a degree-preserving unital homomorphism of graded algebras over a commutative coefficient ring. Let \(I^*\subset R^*\) be a graded subalgebra containing the image. Suppose \(I^n\) is additively generated by homogeneous monomials \(v_{j1}\cdots v_{jk_j}\), and that each factor \(v_{ji}\) has a preimage of the same degree under \(f\). Then \(f:A^n\to I^n\) is surjective. Indeed a preimage of that monomial is the ordered product of the chosen preimages; take the same finite linear combination for any element of \(I^n\). Constants lift through the unit and coefficient map. This also covers an empty generating family, when the target is zero. No commutativity beyond that used to state the chosen monomials is required, so the lemma applies in particular to graded-commutative cohomology rings. For invariants of a graded ring automorphism, the invariants form a graded subring because the automorphism preserves multiplication and addition.

If both source and target in degree \(n\) are free abelian of the same finite rank, this surjection is an isomorphism. Choose lifts of a target basis to split it. The resulting kernel is a subgroup of a free group and has rank zero after tensoring with \(\mathbb Q\); hence it vanishes. Surjectivity and equal rational ranks alone would not suffice if the source had torsion.

**P068 — Integral test pairings give homology sections (FREE).** Let \(f:X\to Y\), let \(H_n(Y)\) be free of finite rank \(r\), and suppose classes \(\alpha_1,\ldots,\alpha_r\in H^n(Y)\), \(q_1,\ldots,q_r\in H_n(X)\) satisfy
\[
 \langle f^*\alpha_i,q_j\rangle=\delta_{ij}.                       \tag{IP21}
\]
Define \(e:H_n(Y)\to\mathbb Z^r\) by evaluation on the \(\alpha_i\), and \(t:\mathbb Z^r\to H_n(Y)\) by \(t(e_j)=f_*q_j\). Naturality of evaluation gives \(et=1\). Thus \(H_n(Y)=\ker e\oplus\operatorname{im}t\); the same rank-zero argument proves \(\ker e=0\), so \(te=1\). It follows that
\[
 \sigma(x)=\sum_i\langle\alpha_i,x\rangle q_i,
 \qquad f_*\sigma=1_{H_n(Y)}.                                    \tag{IP22}
\]
The images \(f_*q_i\) are an integral homology basis. If evaluation identifies \(H^n(Y)\) with the integral dual of \(H_n(Y)\), then \(\alpha_i\) are its dual basis. This is ordinary finite-free algebra, not Poincaré duality, and does not construct a continuous section of \(f\).

**P069 — Why coefficient and coordinate comparisons preserve the products used (FREE).** If \(\vartheta:R\to\mathbb Z\) is a ring isomorphism, applying it to values of singular cochains gives a cochain isomorphism. It commutes with the coboundary because it preserves finite sums and signs, with pullback because that is precomposition, and with the cup cochain because that is multiplication of the front-face and back-face values. It therefore preserves cup products, evaluation and pullback on cohomology. In particular, on cocycle representatives the transported product is represented by the actual front-face/back-face cup cochain; product compatibility by transport alone is not being substituted for this representative equality. This applies to a lifted copy of the integers as well as to the integers themselves.

In contrast, the universal coefficient isomorphism is used here only as an additive evaluation isomorphism. To compare the multiplicative torus marking with additive exterior coordinates, evaluate an ordered character product on every coordinate subtorus. The torus ring theorem gives the determinant of the character evaluations, hence the Kronecker matrix for the coordinate characters. The additive exterior coordinates are defined by these same evaluations. Their equality follows because evaluation is injective. Thus the products in P070 really have the displayed coordinates; no arbitrary additive equivalence is being treated as a ring equivalence.

**P070 — The two higher degrees by cups (CHARGED application, conditional on (CF2)).** By P063 and P066 choose the already specified \(a,b,C,D\), with pullbacks \(\gamma,u,uw,\gamma\delta\). Cup naturality gives
\[
 c^*(aC)=\gamma uw,
 \qquad c^*(bD)=u\gamma\delta=-\gamma u\delta,
 \qquad c^*(DC)=\gamma\delta uw=\gamma uw\delta.                   \tag{IP23}
\]
The middle sign is one interchange of two degree-one factors; the last sign is positive because \(\delta\) passes two degree-one factors. These identities are computed in the exterior ring, so square-zero is the actual torus relation, not an illicit division by two in graded commutativity.

By P038 the first two displayed degree-three elements, with either sign on the second, are an integral basis of the full invariant lattice, and the degree-four element is its positive generator. By (IP16) every pullback is invariant. Apply P067: \(c^*\) surjects onto the invariant lattices in degrees three and four. P021 supplies free source ranks two and one, respectively. They equal the invariant ranks, so P067 proves isomorphisms. This proof uses no higher-degree relative-cycle image calculation and no source rank deduced from specialization.

**P071 — Sections represented by coordinate subtori (CHARGED application, conditional on (CF2)).** Let
\[
 q_1=g\wedge u\wedge w,\quad q_2=g\wedge u\wedge d\in H_3(F),
 \qquad q_4=g\wedge u\wedge w\wedge d\in H_4(F).
\]
They are the fundamental classes of the ordered coordinate subtori. Let
\[
 \alpha_1=aC,\quad\alpha_2=-bD,\quad\alpha_4=DC.
\]
The torus evaluation pairing and (IP23) give (IP21), with \((\alpha_1,\alpha_2;q_1,q_2)\) in degree three and \((\alpha_4;q_4)\) in degree four. Thus P068 gives the concrete homology sections
\[
 \sigma_3(x)=\langle aC,x\rangle q_1-\langle bD,x\rangle q_2,
 \qquad \sigma_4(x)=\langle DC,x\rangle q_4.                       \tag{IP24}
\]
In particular the collapse is split surjective on integral homology in these degrees. These are sections on homology, represented by geometric subtori; they are not sections of the continuous map. The proof also shows that \((aC,-bD)\) and \(DC\) are integral bases of the respective central cohomology groups. The subtorus classes are supplied by the already existing torus calculation; no new geometric construction in the singular fibre occurs.

**P071a — The replacement all-degree section (CHARGED, conditional on (CF2)).** For a single all-degree section use the inverse of the degree-zero map, \(\operatorname{incl}_{B*}p_*\) in degree one, \(E_2^{-1}SC_2\) in degree two, and (IP24) in degrees three and four. Their right-inverse laws follow from P063, (CF2), and P068. No assertion identifies (IP24) with the old sections defined using relative fibre coordinates. Such an identification would reintroduce the very relative comparison being removed. The new degree-one branch uses the actual base projection. The former degree-one coordinate choice, the former degree-three/four relative-coordinate formulas, and the universally quantified relative-product comparison justifying those old choices are retired as requirements of this proof. No equality with the former all-degree section is asserted. The old definitions or stronger assertions may remain independently, but the right-inverse law proved here refers to the section just specified.

**P072 — The unchanged specialization conclusions (CHARGED, conditional on (CF2)).** Combining P061, P063, P066 and P070 proves
\[
 \operatorname{sp}^b=c^*:H^b(W)\overset\sim\longrightarrow
       (\textstyle\bigwedge^b H^1(F))^{T_0},\quad 0\leq b\leq4.    \tag{IP25}
\]
The coordinate of the map in degree two is (IP19). Its maps, not just its abstract groups, agree with nearby restriction by (IP15). Transport through the chartwise native identification gives the same statements for the native central fibre and marking, and transports \(C_2\) without a basis change. The first homology is free, so its required projectivity follows. Therefore (CF2), once proved for this collapse and these coordinates, supplies the native degree-two collapse data as well as the conclusions of old N38–N39. The conclusion of N39 is retained, not postulated as an input to P070.

**P073 — Exactly what the later sheaf argument receives (CHARGED comparison).** The retained compatible retraction gives the actual stalk evaluation in P043–P043a. For a central class represented on a small tube by \(R_\varepsilon^*a\), evaluation on a nearby marked fibre is \(j_r^*R_\varepsilon^*a=c^*a\), by P061. Thus the invocation of the old collar chain in P044a is replaced by (IP15). The invariant-section target, its colimit, and the local sheaf argument of P044–P044c keep their statements and proofs. Applying their isomorphism conclusion still requires (CF2) through (IP25). The present proof does not mark the remaining sheaf comparisons as already constructed merely because their algebraic source and target are known.

## Simpler mathematics

**P074 — The additional reductions and their limits (FREE principle; CHARGED application).** The first replaced theorem is the existence of a level collar and a fibrewise homeomorphic polar family. P047–P059 prove the only needed conclusion directly, and in fact give the tube homotopy for every \(0<r<\varepsilon<1\). A variable positive endpoint height is sufficient; convex interpolation in positive logarithmic coordinates replaces a first-hit construction. The smooth field, its flow, hitting-time functions, level collar, and positive-fibre homeomorphism family are no longer prerequisites. They may remain independent mathematical objects, but no statement about them is proved here.

A second reduction, beyond merely using cups, is P063. The actual base retraction and the already proved rank two give the degree-one isomorphism without identifying theta-graph coordinates first. The former prescribed degree-one section is replaced along with the prescribed higher-degree sections; this change is explicit in P071a. The graph-coordinate comparison remains relevant to the mixed formula and any separate coordinate export, so it is not declared dead everywhere. P068 and P071 recover the homology sections from unit evaluation pairings; thus one can keep the existential split-surjectivity conclusion while retiring the old prescribed high-degree section formulas. These are complete proofs of the weaker requirements, with (CF2) visibly retained as a hypothesis where needed.

The physical-source comparison remains net growth. The reviewed estimate was roughly 120 existing lines containing four principal types for the polar interfaces, replaced by 500–1,200 lines of proof and adapters, and 20–35 old high-degree lines replaced by 120–300 lines of cup and coordinate proof. This document does not provide a measured implementation contradicting those ranges. Explicit boundary-lift, coefficient and basis comparisons may use the upper ends; retaining existing generic objects would increase net growth further. On the optimistic assumption that all counted old lines can be removed, the combined arithmetic is 465–1,360 added lines. It excludes proving (CF2), the remaining sheaf statements, and unrelated source work. The degree-one retraction argument adds only a small adapter but removes one coordinate comparison from this particular proof. The gain is fewer required geometric objects and simpler arguments, not a proved reduction in source length.

**P075 — Exact replacement of the accepted paragraphs and frozen nodes (CHARGED specification).** P026's statement is retained with its proof now P059 and with the explicit bound shown there. Replace P027 by P053–P056, retaining its proved compactness input. Retire P028, P029 and P030 as requirements of specialization. Replace the proofs of P031, P031a and P032 by P058–P061, retaining their conclusions. P003a–P003b retain their marking and circuit conclusions, with the zero-angle clarification in P060.

Re-decompose P035–P036 into the open actual-map assertions P064–P065 and the proved conditional arithmetic P066. Their geometric conclusions remain required, not silently assumed. Replace P037's degree-three/four proof by P070–P071; its zero/one conclusions are kept, with the shorter proof P063. Replace P039's higher-degree proof and proof organization by P066–P072; retain its integral isomorphism and degree-two formula. Retain P039a's conclusion by P072. P044a and R001 retain their conclusions, using P061/P073 and the explicit condition (CF2); neither is claimed discharged by the present documents.

In the frozen cusp ledger this replaces the smooth-field portion of N26, the existence requirements of N27–N28, and the proofs and bound premise of N29–N31. It preserves the already constructed collapse, marking, retraction and inclusion maps. It re-decomposes the missing actual-map part of N34–N35 and replaces the chosen all-degree section of N36. In N36 we retain the degree-zero bijectivity and the degree-one collapse formula. We replace the prescribed all-degree section by the section of P071a, including its new degree-one branch \(\operatorname{incl}_{B*}p_*\). Its right-inverse law refers to this new section. We retire, as requirements of this specialization proof, the former degree-one coordinate choice, the former degree-three/four relative-coordinate section formulas, and the universally quantified relative-product comparison used to justify those old choices. We assert no equality of the new section with the former section. The old definitions or stronger formulas may be retained as independent objects or assertions, but are not supplied by this argument. N38–N39 and N50–N52 require the actual collapse pullback and its isomorphism, not equality with the former chosen section; their conclusions remain unchanged. N37 is used unchanged. All other nodes N01–N25, N32–N33 and N40–N52 are retained with their existing statements; retaining them does not mean every deferred statement has been proved. Their former dependency on N26–N31 or on the high-degree section proof is replaced by the corresponding conclusions here. The optional branch nodes N18–N21 remain independent of this route.

All accepted paragraphs not explicitly treated in this paragraph are kept at their original labels and are incorporated by citation, not rewritten. In particular P004–P005a, P008–P025a, P032a–P034, P038 and P040–P044c retain the content specified above; only P044a's cited proof supplier changes. P006's smooth-flow background becomes unnecessary for this replacement. The contextual references in P045 and R001 are read with this exact substitution. No result about a different analytic construction, or any endpoint stronger than the stated topological Challenge, is introduced.

**P076 — Logical status (CHARGED).** The new inward-push lemma, equivariance lemma, interpolation lemma, marked tube homotopy and equality (IP15) are proved here from the retained cap geometry. The cup-generation and integral test-pairing lemmas are proved at library generality. The high-degree isomorphisms and sections are proved under precisely (CF2), using the retained source homology and torus ring; they do not assume the desired specialization isomorphism. The open item is the actual degree-two formula (CF2), including its mixed-cycle and polygon/base comparisons in P065. An identity for the integer matrix and its section is not a proof of this item. CF2 therefore remains open. The decomposition distinguishes these ordinary mathematical proofs from the additional work of constructing their formal counterparts and comparing every retained coordinate interface.
