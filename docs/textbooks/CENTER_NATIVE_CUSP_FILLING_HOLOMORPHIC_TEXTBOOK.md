Model: GPT-6 (Codex). Reasoning effort: xhigh.

## Amendment 2026-11-01 (simplification: visibility, one fan, N19 endpoint, binder drops, N15 via psi)

AUTHOR CANDIDATE; independent review and re-freeze pending. Baseline HEAD `568648e9c5b78893db21a756e1b60c82dd7d4ea2`; no Lean source edit, move, commit or freeze is made here. Exact `.before` bytes are in `~/seats/amend-complex-C5-C6-simplification/before/`. The receipt is `COMPLEX_C5_C6_SIMPLIFICATION_AMENDMENT_RECEIPT.md`. Earlier dated headers, archived signatures and execution transcripts describe their own historical states; this header and the explicit amendments below govern the candidate. The signed fan's block −B₀ and every correction, marking and collar convention are unchanged.

**A — C5 visibility: APPLIED as a public-interface promise.** Publish the twelve listed
helpers of `CompletedCuspComparison.lean` under N28 and the model-change pair under N16;
only `private` is removed. The actual second name at HEAD is `attachmentFillingAtlas`, not
`fillingAtlas` (the latter is the C6 copy). Statements and bodies are preserved. Each helper
has its verbatim importing `#check` certificate below; consumers are C6 N15/N16 (and N21 via
its retained C6 wrappers). Under N22, replace the two private crossing twins by K5 N30a's
public lemmas and expose the dense-torus lemma for an arbitrary periodic fan with the native
underlying fan; retain the exact native and signed conventions.

**B — One native periodic fan: NOT APPLIED.** The proposed definition is
`nativePeriodicFan := BlockSignReindex.negBlock FixedCarrier.signedNativePeriodicFan`.
The source import closure of `Center.Native.Complex.PeriodicFan` excludes CuspAttachment and
all later C5 filling/comparison modules, so CuspAttachment could import it directly; no move
of the signed definition is needed. Scratch `FanDefeq.lean` certifies `.fan` and `.heightOne`
by `rfl`, but `.block = B₀` fails: the new block is `-(-B₀)` and double negation is propositional,
not definitional, here. Even the proposed equality of shear structures is ill-typed before
transport along that block equality. `FanEvidence.lean` proves the mathematical fan equality
by `fan_block_ext` and `neg_neg`, which is deliberately not used to bypass the brief's `rfl`
condition. The landed four field probes stay valid and are quoted in the receipt. Therefore
C5 N16's definition and C6 N08's definition stay unchanged; the derived-label representation
and K5's approximately 40-line cast removal are not authorized by this candidate.

**C — N19 endpoint and C5 N31 retirement: APPLIED at ledger level, 2026-11-01.**
C6 N19 is canonical because it constructs the atlas on X₀ itself, with `atlas_unique` and
holomorphic nonconstant `constructedCenterProjection`. The endpoint uses
`mathoverflow_1973_of_native P Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`.
C5 N31 is RETIRED under ruling (g); its two proved declarations remain a retirement archive
pending a verbatim 52-line move to `Unused/Geometry/Complex/Surface/CuspAnalyticRealization.lean`.
Keep `native_completed_comparison` and the completion/compactness/projection results.
W4W1 is the placeholder register's circuit, not another ledger. Change its import to
`Center.Native.Complex.NativeRealization`, its two explanatory references and its wrapper body;
change the import-only edge in `CuspCompactness.lean` to `CompletedCuspComparison`.
Remove the old Center root/audit import, register the Unused module and move all four check/axiom
probe lines into `Unused.lean` (the existing Unused audit context). The receipt supplies exact P11-row, Inhabitation-row and coordinator-note wording.
Only W4W1's wrapper mathematically consumes the retired inhabitant; the second N31 theorem is
used only inside N31. `nativeSphere` and `_homology` consume neither N31 theorem.

Stage 1–3 mathematics: the comparison discrepancy is already the common-height family
constructed in P036; publishing it does not alter that proof. The completion and its
projection remain as proved. P038's atlas pullback is retained as the proved alternate
construction; it no longer supplies the canonical endpoint. The direct two-cover atlas of
C6 supplies that endpoint on the same fixed topological carrier, and the existing recognition
theorem applies to this inhabitant with exactly the same conclusion. No claim of equality
between independently chosen atlas values or projection maps is needed.

## Coordinated amendment 2026-10-28 — common-height comparison

AUTHOR CANDIDATE for one joint independent mathematical review and re-freeze of C5/C6. The scope is a native complex atlas on the existing closed zero center and its transported holomorphic map. The earlier acceptance headers below are historical: they do not certify the changed paragraphs. The N16 horoball repair is retained. Positive generators, lattice, affine lift, base, toric height and native smooth structure keep their original conventions. The literal topological projection remains available, but its holomorphy in this new atlas and a comparison over that projection are no longer conclusions.

# C5 — canonical ordinary mathematical proof; joint amendment candidate

## Amendment 2026-10-28 (N16 return)

Author candidate for independent Stage-2 review and Stage-5 re-freeze. P020 now specifies that the exponential formula is evaluated on representatives in the horoball. P020a gives the representative-selection proof. All lattice, cusp, sign, affine-lift, fan and radius conventions are unchanged. The prior acceptance applies to the prior bytes; it is not a review of this amendment.

2026-10-20. Accepted after independent ordinary mathematical review, with all seven numbered corrections incorporated. The review verdict is **ACCEPT WITH LISTED CORRECTIONS**.

Original draft: [CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_TEXTBOOK_DRAFT.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_TEXTBOOK_DRAFT.md), SHA-256 `1614cb1e186b9d9a731455db12b040d4b1c2393affcbbfde57010fbfabf2cb31`.

Independent review: [CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_TEXTBOOK_REVIEW.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FILLING_HOLOMORPHIC_TEXTBOOK_REVIEW.md), SHA-256 `fde8b543993a062850de74cff5b6bb1da2aaafaa797d54998572d85823676603`.

Corrections incorporated:

1. P001a, P019a, P037a, P038 and P038a identify the native analytic-realization receipt, the paper component, the compactified complex base, holomorphy of the pulled-back projection, and compactness, connectedness and nonconstancy of the completed family.
2. P004a and P018a name the native toric-atlas, proper-action, cusp-coordinate, affine-lift and collar theorems supplying the topological inputs.
3. P008–P008a provide the explicit uniform margin on [−ε,1+ε] required by the filled deformation in P027.
4. P018 and P041 distinguish the integral nilpotent kernel and image from their real and complex extensions.
5. P019 fixes the gauge references to C3 P039–P040 and the exponential relabelling to C3 P041, equation (27), with the imported version identified.
6. P024 distinguishes the additive period increment I₂ from the full nontrivial unipotent monodromy.
7. P034–P036 state the product-end, closedness, angle-radius and joint inverse-continuity hypotheses explicitly; P035a verifies them for the native end before the gluing comparison is applied.

Rejected corrections: **none**. All original paragraph labels P001–P048 are retained; additions use sub-labels. The text states the receipts and source theorems in ordinary mathematics. Their exact repository declarations, including the analytic-realization type, are identified in the third section of the accompanying decomposition, preserving the requested separation from Lean.

This acceptance concerns C5's ordinary proof from its explicitly imported C3 theorem. It does not independently accept C3's proof or certify a formal implementation. The C3 paragraph references are those of the version inspected by the reviewer, SHA-256 `435710e452d1cd055f0e0cbb820acbf41785be10b3b4ee0aaeeadf6f3dde60d9`; the imported assertions are stated explicitly below. The historical draft's review-status language is superseded by this header. The draft and review themselves are preserved unchanged.

# Holomorphic cusp filling, full periods, and the native zero attachment

**P001 — Scope and conclusion.** The literal conjunction in the question requires a correction. The natural complex structure on the fixed native cap has pure logarithmic periods. A cusp period plane with a holomorphic remainder generally gives a different complex quotient of the same toric manifold. Exponentiation identifies that cusp with the **corrected** quotient, not automatically with the fixed quotient. Moreover, no holomorphic attaching map from the natural native cap can preserve its specified projection to the native base: that projection has a nonholomorphic radial formula. These are proved obstructions, not missing applications of a degeneration theorem.

This text proves the general corrected filling theorem, the holomorphic affine untwisting, and a common-height cap comparison and a supported topological comparison with the native zero attachment. The last comparison is a direct native argument: its translation defect has a real lift with exact monodromy covariance. Consequently it needs no comparison with an earlier threefold. The native application uses the C3 period-plane theorem, whose complete author draft became available during this work. P019 identifies its exact normalized periods and verifies all conventions; it is a cited CHARGED theorem, not a new unproved existence hypothesis. The fixed-cap claim is not asserted; sphere recognition is used only with its independently established topological hypotheses. The explicit marked receipt, including its zero integral boundary defect, is P039–P045. The accepted C5 conclusions are relative to that explicitly imported C3 theorem. This acceptance does not independently review C3 or assert formal verification.

**P001a — Exact analytic-realization receipt and scope.** The paper component addressed here is the analytic rank-two cusp filling and holomorphic overlap in the subsection “The analytic import,” Interface “Analytic Center Realization,” label int:analytic-center, clauses (iv)–(v), together with the topological comparison required by the native construction. The exact native analytic-realization receipt for the closed zero center means a complex atlas on its existing topological carrier, modelled on \(\mathbb C^3\), with complex \(C^1\) transitions. We additionally construct a holomorphic map to the same compact base, by transporting the corrected completion projection. This new map is not identified with the literal native projection. This is distinct from the stronger marked, modulus-dependent diffeomorphism package in the paper's definition def:holomorphic-center; that package is not a conclusion here.

Let \(S\) denote the native compactified coarse base, with the Riemann-surface structure supplied by C3's marked-triangle quotient theorem P010 and its native application P019. It is a Riemann sphere, and \(q\) is its holomorphic cusp coordinate. P019a records this input explicitly. Give the actual open center the complex structure of C3 P035/P049. P020–P021 construct the complex threefold \(\widehat X_C\) with holomorphic projection \(\widehat\pi:\widehat X_C\to S\); P031–P036 construct a homeomorphism \(\mathcal H:X_0\to\widehat X_C\). P037a–P038 pull back the atlas and projection and supply the stated receipt. Compactness, connectedness and nonconstancy, used later in P046, are proved in P038a.

**P002 — Conventions; FREE definitions.** A complex manifold is Hausdorff and second countable. A lattice in a real vector space is a discrete subgroup with compact quotient. All vectors are columns. Exponentials of vectors, powers of torus coordinates, and products of torus coordinates are componentwise. Write
\[
 \Delta_\rho=\{q\in\mathbb C:|q|<\rho\},\quad
 \Delta_\rho^*=\Delta_\rho\setminus\{0\},\quad
 H_\rho=\{\zeta:\operatorname{Im}\zeta>-(2\pi)^{-1}\log\rho\}.
\]
The covering coordinate is always \(q=e^{2\pi i\zeta}\), with positive deck transformation \(\zeta\mapsto\zeta+1\). An isotopy of homeomorphisms means a family whose evaluations and inverse evaluations are jointly continuous. Over a fixed base means that the two projection maps commute with the homeomorphism, without a change of base. When two disc coordinates differ, their relation is specified explicitly.

**P003 — Smooth toric atlases and free quotients; FREE theorem.** Let a Hausdorff second-countable toric space have the usual character charts of a smooth fan. Its charts are \(\mathbb C^k\times(\mathbb C^*)^{d-k}\). Then it is a complex manifold. Every character regular on the charts is holomorphic. A discrete group acting freely and properly discontinuously by holomorphic toric automorphisms has a complex-manifold quotient; invariant holomorphic functions descend holomorphically.

Here smoothness of a cone means that its primitive ray generators extend to an integral basis. In the dual basis its semigroup algebra is a polynomial algebra in \(k\) variables and a Laurent polynomial algebra in the others; this proves the stated chart description. On an overlap the coordinate functions are integer monomials. A coordinate with a negative exponent is nonzero on the overlap, so the functions and their inverse transition functions are holomorphic. A regular character is a monomial in these charts.

For completeness, proper discontinuity here means that only finitely many translates of one compact set meet another compact set. A relatively compact neighborhood of a point has only finitely many returning translates. Freeness and Hausdorff separation permit shrinking it to avoid every nonidentity return. Its projection is an open homeomorphism onto its image. Two quotient charts differ locally by one group element and hence holomorphically. For distinct orbits choose relatively compact neighborhoods; finitely many possible intersections can all be excluded by shrinking. This proves Hausdorffness of the quotient. Images of a countable base form a countable base because the quotient map is open. Invariant holomorphic functions descend in these local charts. This proves the theorem. The Hausdorff topology of the native toric space is an established toric input, not a conclusion inferred merely from holomorphic transitions.

**P004 — Native substitution; CHARGED.** The native fan is the fan over the triangles
\[
 ((a,b),(a+1,b),(a,b+1)),\qquad
 ((a+1,b),(a,b+1),(a+1,b+1)),\quad a,b\in\mathbb Z,
\]
at height one. Subtracting the first ray from the other two shows that each ray matrix has determinant \(\pm1\). The native character charts, their Hausdorff gluing, and their countability are fixed data. The height character is \(t=x_0x_1x_2\) in each chart. Translation of the fan by \(\mu\in\mathbb Z^2\) acts on its dense torus by
\[
 (u,t)\longmapsto(u\,t^\mu,t).
\]
The established native action on \(|t|<1\) is free and properly discontinuous. P003 therefore proves, once and for all, that the native cap \(N_0=Y_{|t|<1}/\mathbb Z^2\), with its natural toric atlas, is a complex threefold and \(t\) is holomorphic. Nothing about the attachment to the open center follows from this assertion.

**P004a — Named native topological inputs; CHARGED provenance.** The native **toric-atlas theorem** (“The toric threefold,” the open-character-chart theorem and its separation and countability theorems) supplies open character charts, Hausdorffness and second countability of \(Y\). The native **proper-action theorem** (“The lattice action on the toric threefold”) supplies proper discontinuity on \(|t|<1\). The native **freeness and quotient-covering theorem** (“Freeness of the lattice action”) supplies freeness and the covering quotient. These are the topological inputs to P003 and P004. Holomorphic monomial transitions alone do not prove them. Their precise native source declarations are listed in the decomposition's third section.

The native **cusp-coordinate theorem**, **horocyclic base-coordinate theorem**, **affine cusp-lift theorem**, and **affine toric-collar theorem** fix the positive coordinate, actual affine element and overlap used in P018. Their exact mathematical statements and logarithmic parametrization are recorded in P018a. The native **closed cusp-end theorem** and **compact gluing theorem** are used separately in P035a and P038a. None of these topological inputs imports an earlier analytic family.

**P005 — Periodic toric data; FREE definition.** The filling theorem will be stated in arbitrary fibre dimension \(g\ge1\). Let \(\mathcal T\) be a locally finite triangulation of \(\mathbb R^g\) by integral unimodular simplices, invariant under \(\mathbb Z^g\), with finitely many simplices modulo translation. Let \(Y\) be the Hausdorff toric manifold of the cones over these simplices at height one. There are countably many maximal charts, each \(\mathbb C^{g+1}\). Write \(h\) for height. If a simplex has vertices \(a_0,\ldots,a_g\), then on its dense torus
\[
 u_i=\prod_{j=0}^g x_j^{(a_j)_i},\qquad h=\prod_{j=0}^g x_j.
\]
The subset \(h\ne0\) is exactly \((\mathbb C^*)^g\times\mathbb C^*\): in each maximal chart a nonzero product means every coordinate is nonzero. Fan translation \(\tau_a\) acts by \((u,q)\mapsto(uq^a,q)\). The horizontal torus \((\mathbb C^*)^g\) also acts on \(Y\), preserving height and every torus orbit. These actions commute, as their dense-torus formulas show; equality extends to all points by continuity and density.

**P006 — Full logarithmic periods; FREE definition.** Fix \(B\in GL_g(\mathbb Z)\), \(0<\rho_0<1\), and a holomorphic matrix function \(C:\Delta_{\rho_0}\to M_g(\mathbb C)\). Put
\[
 Q(\zeta)=\zeta B+C(e^{2\pi i\zeta}).
\]
On the tube of radius \(\rho_0\), define
\[
 T_m^C(y)=\exp(2\pi iC(h(y))m)\cdot\tau_{Bm}(y),\qquad m\in\mathbb Z^g. \tag{1}
\]
The dot is the horizontal torus action. It is defined even on the central divisor: all its multipliers are nonzero holomorphic functions. The transformations are holomorphic, preserve height, and satisfy \(T_m^CT_n^C=T_{m+n}^C\), with inverse \(T_{-m}^C\). On the dense torus,
\[
 T_m^C(u,q)=(u\,q^{Bm}\exp(2\pi iC(q)m),q). \tag{2}
\]
In general statements below, \(N_0\) denotes the quotient for zero correction and this same fan, restricted to the stated radius; in native statements it is the cap of P004. The dependence on \(q\) usually makes (1) a holomorphic automorphism rather than a toric automorphism in the stricter algebraic sense. The quotient-chart part of P003 only needs holomorphic automorphisms.

**P007 — Corrected toric filling; FREE theorem.** For the data of P005–P006 there is \(0<\rho<\rho_0\) such that the action (1) on \(Y_{|h|<\rho}\) is free and properly discontinuous. Its quotient \(N_C\) is a complex manifold of dimension \(g+1\), and height induces a proper holomorphic map \(h_C:N_C\to\Delta_\rho\). Its central divisor is reduced with local normal crossings. Its punctured part is biholomorphic over \(\Delta_\rho^*\) to the period family with fibres
\[
 \mathbb C^g/(\mathbb Z^g+Q(\zeta)\mathbb Z^g).
\]
The biholomorphism is induced by \((\zeta,v)\mapsto(e^{2\pi iv},e^{2\pi i\zeta})\). No symmetry, positive polarization, or Siegel period domain is assumed. P008–P014 prove every assertion.

**P008 — Radius and real lattice; FREE proof.** Use the maximum norm and its operator norm. Write \(\ell=\log|q|<0\), \(D(q)=-2\pi\operatorname{Im}C(q)\), and
\[
 L(q)=B+D(q)/\ell,\qquad c=(2\|B^{-1}\|)^{-1}.
\]
On a smaller closed disc \(C\) is bounded. Fix \(\epsilon>0\) and choose \(\rho\) so small that
\[
 (1+\epsilon)\|D(q)/\ell\|\le c=(2\|B^{-1}\|)^{-1}
 \qquad(0<|q|<\rho).
\]
This is possible because the numerator is bounded and \(-\ell\to\infty\). For the original correction it gives
\[
 \|L(q)v\|\ge c\|v\|,\qquad \|L(q)\|\le\|B\|+c,
 \qquad \operatorname{Im}Q=-\ell L(q)/(2\pi).
\]
Thus \(\operatorname{Im}Q\) is invertible. For any such matrix \(Q\), the real-linear map \((n,m)\mapsto n+Qm\) is invertible, with inverse
\[
 m=(\operatorname{Im}Q)^{-1}\operatorname{Im}v,\qquad
 n=\operatorname{Re}v-(\operatorname{Re}Q)m.
\]
It takes \(\mathbb Z^{2g}\) onto a full lattice; its compact real unit parallelepiped maps onto the quotient. This proves discreteness and compactness without a positivity assumption. The uniform conclusion for the extended deformation interval is stated and proved in P008a.

**P008a — Uniform margin beyond the deformation endpoints; FREE lemma.** For the radius and \(\epsilon\) chosen in P008 and every \(a\in[-\epsilon,1+\epsilon]\), put
\[
 Q_a(\zeta)=\zeta B+aC(q),\qquad L_a(q)=B+aD(q)/\ell.
\]
Then
\[
 \|L_a(q)v\|\ge c\|v\|,\qquad
 \|L_a(q)\|\le\|B\|+c,\qquad
 \operatorname{Im}Q_a=-\ell L_a(q)/(2\pi).
\]
Indeed \(|a|\le1+\epsilon\), so the perturbation has norm at most \(c\), while \(\|Bv\|\ge\|B^{-1}\|^{-1}\|v\|=2c\|v\|\). The reverse triangle inequality gives the lower bound and the triangle inequality gives the upper bound. Thus P008's real inverse and lattice conclusion hold uniformly on this closed interval. The return bounds and compact representatives in P009–P011 consequently hold uniformly there as well. Restricting to the open interval \((-\epsilon,1+\epsilon)\) gives the smooth family needed in P027, with both endpoints 0 and 1 in its interior. This adds no analytic hypothesis; it only shrinks the disc.

**P009 — Finite returns including the divisor; FREE proof.** For a dense-torus point define
\[
 p(u,q)=\log|u|/\log|q|\in\mathbb R^g.
\]
In the chart of vertices \(a_j\), it equals \(\sum_j\alpha_ja_j\), where \(\alpha_j=\log|x_j|/\ell\) and \(\sum\alpha_j=1\). In a chart neighborhood \(|x_j|<S\), \(S\ge1\), inside \(|q|<\rho\), put \(b=\log S/(-\log\rho)\). Then \(-b\le\alpha_j\le1+gb\). Consequently \(p\) is bounded there by a constant depending only on that chart and \(S\). Under \(T_m^C\) it changes by \(L(q)m\). If a translate of one such neighborhood meets another at positive height, P008 bounds \(\|m\|\) by the sum of their position bounds divided by \(c\).

The same bound holds if the initial intersection is at height zero: the intersection is open and nonempty in \(Y\), so contains a dense-torus point. Compact sets are covered by finitely many bounded chart neighborhoods. Only finitely many integer \(m\) can give an intersection. This proves proper discontinuity on the whole tube. Every stabilizer is finite, and a finite subgroup of the torsion-free group \(\mathbb Z^g\) is trivial. Hence the action is free. The estimates are uniform for the parameter interval in P008, so they also prove proper discontinuity of the joint action on \(Y_{|h|<\rho}\) times that interval.

**P010 — Quotient and local equation; FREE proof.** Apply the quotient-chart argument of P003 to P009. It gives a Hausdorff second-countable complex manifold. In any quotient chart height is still \(\prod_{j=0}^g x_j\). At a central point the factors nonzero there are units. Multiplying one vanishing coordinate by their product gives a local coordinate change with nonzero Jacobian and puts height in the form \(z_1\cdots z_k\). Each exponent is one. Thus the divisor is locally reduced normal crossings; the assertion allows global identifications between its branches. Away from zero all coordinates are nonzero, so height is a submersion.

**P011 — Proper height; FREE proof.** Solve \(L(q)a=p\) and choose \(m\in\mathbb Z^g\) so that \(a+m\in[0,1]^g\). The translated position lies in a fixed bounded cube, since \(\|L(q)\|\le\|B\|+c\). Only finitely many simplices of \(\mathcal T\) meet that cube. In a simplex containing the position, all barycentric coordinates are nonnegative; the associated toric chart coordinates satisfy \(|x_j|=|q|^{\alpha_j}\le1\).

For \(0<\eta<\rho\), the images of the finitely many compact sets
\[
 \{|x_j|\le1\ (0\le j\le g),\ |\prod x_j|\le\eta\}
\]
therefore contain every nonzero-height point with \(|h_C|\le\eta\). Their image in the Hausdorff quotient is compact and closed. Every central point is a limit of positive-height points with heights tending to zero, by perturbing its zero chart coordinates. Thus their image is exactly the whole sublevel \(|h_C|\le\eta\). Any compact subset of the base lies in such a closed smaller disc, and its inverse image is closed in this compact sublevel. This proves properness. The same proof, using these compact sets times the closed parameter interval, proves joint properness of height and parameter for the deformation of P008.

**P012 — The period quotient; FREE construction.** On \(H_\rho\times\mathbb C^g\) take the equivalence relation generated by
\[
 (\zeta,v)\sim(\zeta,v+n+Q(\zeta)m),\quad n,m\in\mathbb Z^g,
 \qquad (\zeta,v)\sim(\zeta+1,v). \tag{3}
\]
It is consistent because \(Q(\zeta+1)=Q(\zeta)+B\). Denote the quotient by \(\mathcal A_C^*\). It has a complex atlas: on a small logarithmic base disc, the real lattice is uniformly nondegenerate by P008. If two vectors stay in fixed compact sets and differ by \(n+Qm\), the inverse formula of P008 uniformly bounds \(m,n\). Only finitely many labels return, and no nonzero label fixes a vector. The covering-chart construction applies. Integer base translations are also properly discontinuous; equivalently first use small base discs in \(\Delta_\rho^*\) and glue them by the holomorphic integer changes in (3). This constructs a Hausdorff second-countable complex family with the stated compact fibres.

**P013 — Exact exponential uniformization; FREE proof.** Define
\[
 U_C:[\zeta,v]\longmapsto[(e^{2\pi iv},e^{2\pi i\zeta})]. \tag{4}
\]
Integer \(n\) disappears under exponentiation, and
\(e^{2\pi iQm}=q^{Bm}e^{2\pi iC(q)m}\); base translation changes neither exponential. Thus (4) descends. Every point of \(N_C\) with nonzero height lies in the dense torus. Choose logarithms of all its coordinates to obtain a preimage in (4). If two images agree, first adjust their logarithmic heights by an integer. Their torus coordinates then differ by (2), so their fibre logarithms differ by exactly \(Qm+n\). This proves injectivity as well as surjectivity.

Local logarithms are holomorphic: on a disc avoiding zero, integrate \(dz/z\) and choose the additive constant to exponentiate to the given coordinate. Its exponential has derivative equal to itself and is locally invertible. Applied to each coordinate, these logarithms give holomorphic local inverses for (4). Both quotient maps are local biholomorphisms, so (4) and its inverse are holomorphic. The equality of heights is literal, not asymptotic; both angular and multiplicative integral periods are respected.

**P014 — Classical interpretation; FREE conclusion.** P008–P013 prove P007. This is the convergent analytic form of the multiplicative-period construction in the present toric setting. It retains both the orders of vanishing \(Bm\) and the units \(e^{2\pi iC(q)m}\). Mumford's *An analytic construction of degenerating abelian varieties over complete rings*, Theorem (3.10), constructs projective quotients of infinitesimal thickenings; Corollary (4.7) retains the torus and its periods in its independence assertion. Neither result identifies families after discarding the units. We use our analytic proof rather than assume algebraization or polarization. [Mumford, 1972, pp. 252, 258](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1972b--AnalConstrDegAV-Numdam.pdf).

**P015 — Affine cusp untwisting; FREE theorem.** Let \(M=I+N\in GL_{2g}(\mathbb Z)\), \(N^2=0\), and \(c\in\mathbb R^{2g}\). Suppose a holomorphic matrix \(F(\zeta):\mathbb C^{2g}\to\mathbb C^g\) restricts to a real-linear isomorphism and satisfies
\[
 F(\zeta+1)M=F(\zeta).
\]
The affine cusp generator in the coordinate \(w=F(\zeta)x\) is
\((\zeta,w)\mapsto(\zeta+1,w+F(\zeta+1)c)\). Put
\[
 k(\zeta)=-\zeta c-\tfrac12\zeta(\zeta-1)Nc,\qquad b(\zeta)=F(\zeta)k(\zeta). \tag{5}
\]
Then \((\zeta,w)\mapsto(\zeta,w+b(\zeta))\) conjugates this generator to \((\zeta,w')\mapsto(\zeta+1,w')\), and respects the lattice quotients.

Indeed expansion and \(N^2=0\) give \(k(\zeta+1)=Mk(\zeta)-c\). Hence \(F(\zeta+1)c+b(\zeta+1)=b(\zeta)\). Addition of \(b\) commutes with every lattice translation. Its inverse subtracts \(b\); both maps are holomorphic. This proves the theorem, without claiming that this punctured translation extends to a compactification.

**P016 — From a plane to an exact matrix; FREE lemma.** Decompose \(\mathbb R^{2g}=V\oplus W\), with integral bases, and let \(N(z,y)=(0,Az)\), \(A\in GL_g(\mathbb Z)\). Let \(\mathcal P_\zeta\) be holomorphic \(g\)-planes satisfying \(\mathcal P_{\zeta+1}=M\mathcal P_\zeta\), where \(M=I+N\). Suppose
\(\Psi(q)=e^{-\zeta N}\mathcal P_\zeta\) extends holomorphically to zero, and \(\Psi(0)\cap W_\mathbb C=0\). Then, on a smaller disc, there is a holomorphic matrix \(C(q)\) such that
\[
 \mathcal P_\zeta=\ker F(\zeta),\qquad
 F(\zeta)(z,y)=y+Q(\zeta)z,\qquad Q(\zeta)=-\zeta A+C(q). \tag{6}
\]

To prove this, projection of \(\Psi(0)\) onto \(V_\mathbb C\) is invertible. Its determinant remains nonzero nearby. In this Grassmannian chart \(\Psi(q)\) is the graph \(y=-C(q)z\), with holomorphic \(C\) obtained by matrix inversion. Applying \(I+\zeta N\) gives (6). The plane and its conjugate are complementary exactly when \(\operatorname{Im}Q\) is invertible: a vector in both graphs has \((Q-\overline Q)z=0\). This is also exactly real invertibility of \(F\). Finally (6) gives \(F(\zeta+1)M=F(\zeta)\).

**P017 — Removability is a precise analytic assertion; FREE lemma.** If a holomorphic matrix \(Q\) obeys \(Q(\zeta+1)=Q(\zeta)+B\) and \(Q-\zeta B\) is bounded on a fundamental cusp strip, then it descends to a bounded holomorphic matrix on \(\Delta_\rho^*\) and extends to zero. Descent uses local logarithms and the translation law. For each scalar entry, its negative Laurent coefficient of order \(n>0\) has modulus at most \(Mr^n\) on a circle of radius \(r\); letting \(r\to0\) kills that coefficient. The remaining Taylor series is the required holomorphic extension. This supplies a possible way of proving the hypothesis of P016 from an actual estimate. A bare symbol \(\mathcal P_\zeta\approx e^{\zeta N}\mathcal P_0\) does not specify such an estimate or the limiting transversality. No polarized nilpotent-orbit theorem is being applied to an indefinite conserved form.

**P018 — Native affine and base formulas; CHARGED.** Write \(x=(z,y)=(x_0,x_1;x_2,x_3)\) and
\[
 A=B_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
 M_0(z,y)=(z,y+B_0z),\quad c_0=(-1/12,1/12,-1/12,1/3).
\]
Set \(L=\mathbb Ze_2\oplus\mathbb Ze_3\). The integral endomorphism \(N_\Lambda=M_0-I:\Lambda\to\Lambda\) satisfies \(N_\Lambda^2=0\) and \(\ker N_\Lambda=\operatorname{im}N_\Lambda=L\); the subgroup \(L\) is primitive because projection to the first two coordinates identifies \(\Lambda/L\) with \(\mathbb Z^2\). For its real extension \(N_{\mathbb R}\), both kernel and image are \(L\otimes_{\mathbb Z}\mathbb R\); for its complex extension they are \(L\otimes_{\mathbb Z}\mathbb C\). These assertions follow from \(N(x_0,x_1,x_2,x_3)=(0,0,x_1,-x_0)\) over each coefficient ring. We write \(N\) for the appropriate extension when its domain is specified; the plane and exponential formulas use the complex extension. The native positive cusp lift is \(g_0x=M_0x+c_0\). For an arithmetic check, the finite shifts are \((1,2,-4,0)/3\) and \((-1,-3,3,0)/4\); their product shift is \((1/12,-1/12,1/6,-1/4)\), and applying \(-M_0\) gives \(c_0\). Thus zero framing does not set the affine shift to zero.

Let \(A_c\) denote the affine mapping torus
\[
 (\mathbb T^4\times\mathbb R)/((x,s)\sim(M_0x+c_0,s+1)).
\]
The native end is \(e:A_c\times(0,1)\to X^\circ\). Its holomorphic horocyclic coordinate is \(W=s/2+iR/r\), with \(R=1/2\). Thus
\[
 \zeta=2W=s+2iR/r,\quad q=e^{2\pi i\zeta}=F_R(r)e^{2\pi is},\quad F_R(r)=e^{-4\pi R/r}. \tag{7}
\]
If \(k\) is (5) for \(c_0,N\), the native zero collar into \(N_0\) is
\[
 f([x,s],r)=[(\exp(2\pi iF^0(\zeta_t)(x+k(s))),t)],\quad
 t=re^{2\pi is},\quad \zeta_t=s-\frac{i\log r}{2\pi},\quad
 F^0(\zeta_t)(z,y)=y-\zeta_tB_0z. \tag{8}
\]
The identity \(k(s+1)=M_0k(s)-c_0\) and \(F^0(\zeta_t+1)M_0=F^0(\zeta_t)\) prove mapping-torus descent. Integer shifts of \(z\) give deck label \(-B_0m\); integer shifts of \(y\) exponentiate to one. These are precisely the native zero collar formulas, with positive loop and sign fixed.

**P018a — Native coordinate and collar suppliers; CHARGED input identification.** The cusp-coordinate theorem gives
\[
 W=-1/(z-(1+\sqrt2)),\qquad W(a_0z)=W(z)+1/2.
\]
The horocyclic base-coordinate theorem identifies its horoball with \(\mathbb R\times(0,1)\) by \(s=2\operatorname{Re}W\), \(r=R/\operatorname{Im}W\). Thus its inverse is \(W=s/2+iR/r\), exactly (7). The affine cusp-lift theorem identifies the literal lift \((\widetilde a_1\widetilde a_2)^{-1}\) with \(M_0x+c_0\), using the shifts of the native open-center action; the entire vector \(c_0\) is computed in P018 and P043.

The logarithmic toric-parametrization theorem defines
\[
 \operatorname{logparam}(x,s,r)
  =(2\pi i x_2-x_1L_r,\ 2\pi i x_3+x_0L_r,\ L_r),
 \qquad L_r=\log r+2\pi i s,
\]
and the torus parametrization is its componentwise exponential. Its affine form replaces \(x\) by \(x-sc_0-s(s-1)Nc_0/2=x+k(s)\). Since \(L_r=2\pi i\zeta_t\), the first two coordinates exponentiate to precisely (8), including the sign \(-B_0\). The native toric-collar theorem proves this descended map is an open embedding onto the nonzero-height locus. The native closed-center gluing uses the specified shear on this collar; at zero the shear and its inverse are the identity, so the zero sheared collar is literally (8). These named results, with the exact declarations identified in the decomposition, supply the global end identification and collar; C5 does not infer them merely from local logarithmic formulas.

**P019 — C3 normal form and its native normalization; CHARGED input theorem and verification.** The C3 author draft, [*The native period plane of the (3,4,∞) center*](~/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK_DRAFT.md), P035, P037–P044 and P048–P049, supplies a complex structure on the actual open center and its holomorphic projection. Its global period frame is
\[
 \Pi=\begin{pmatrix}6\mu&\tau&1&0\\\beta_c&\mu&0&1\end{pmatrix}.
\]
Its cusp coordinate, called \(s\) in C3, is our \(\zeta=2W=-2/(z-(1+\sqrt2))\). The same theorem gives, on one common disc,
\[
 \tau=-\zeta+h(q),\quad \mu=m(q),\quad
 \beta_c=\zeta-h(q)+b(q),\qquad q=e^{2\pi i\zeta},
\]
where \(h,m,b\) are holomorphic including at zero. Thus direct substitution, with no frame or lattice change, gives
\[
 F(\zeta)=[Q(\zeta),I_2],\quad Q(\zeta)=-\zeta B_0+C(q),\qquad
 C(q)=\begin{pmatrix}6m(q)&h(q)\\b(q)-h(q)&m(q)\end{pmatrix}. \tag{9}
\]
The first two columns are the original \(e_0,e_1\) periods and the last two are the original \(e_2,e_3\) periods. C3 proves real invertibility on the whole open base and holomorphy of the actual affine action. In particular its positive cusp lift is exactly \((\zeta,x)\mapsto(\zeta+1,M_0x+c_0)\), not its inverse. Substituting (9) gives \(F(\zeta+1)M_0=F(\zeta)\). The graph and removable-untwisting interpretations are also P016–P017.

There are two harmless notation differences to check. C3 P039–P040 calls the positive polynomial \(\zeta c_0+\zeta(\zeta-1)Nc_0/2\) its gauge and **subtracts** its image under \(F\); we call its negative \(k\) and **add** \(Fk\). The maps are identical. C3 P041, equation (27), uses label \(\lambda=-m\), multiplier \(q^{B_0\lambda}\exp(-2\pi iC(q)\lambda)\); our label \(m\) gives \(q^{-B_0m}\exp(2\pi iC(q)m)\). These are the same group of automorphisms, with the exact integral relabelling stated. The analytic existence of these functions is the C3 theorem, proved there by the marked triangle lift, two affine Cousin problems and a global discriminant bound; no earlier analytic construction is used here as its substitute. This paragraph states the imported period assertion and proves its normalization in the C5 conventions. The accompanying complex-base input is P019a. All C3 paragraph references use the reviewer-inspected version identified in the acceptance header; the named formulas and assertions reproduced here determine the input even if a later C3 revision renumbers its paragraphs.

**P019a — The compactified complex base; CHARGED input theorem.** C3 P010, applied to the native triangle in C3 P019, gives a Riemann-surface structure on the native compactified coarse base \(S\), a biholomorphism \(S\cong\mathbb P^1\), and the primitive holomorphic coordinate \(q=e^{2\pi i\zeta}\) at its cusp. In particular the original open coarse base is \(S\) minus that cusp. C3 P035 and P049 give the complex structure on the actual open quotient and holomorphy of its projection to this coarse base, including the finite-stabilizer fibres. This is an explicit imported theorem about this same base and quotient; the compactified complex base is not introduced without a supplier. At the cusp its holomorphic coordinate is exactly (7), so the local height in P020 and the global projection in P021 agree as maps to \(S\).

**P020 — Native holomorphic attachment to the corrected cap; CHARGED application of P019.** Take \(B=-B_0\) in P006 and the \(C\) of (9). P007 applies because \(B\) is integral unimodular and the fan is the one in P004. Choose a collar radius \(0<\delta<1\) sufficiently small that \(\rho=\exp(-2\pi/\delta)\) lies inside the corrected period disc. The fixed native collar has \(R=1/2\). The attachment consists of the corrected cap with nonempty central divisor and height radius \(\rho\), a biholomorphism from the native end \(e(A_c\times(0,\delta))\) onto its nonzero-height locus, and its holomorphic projection to the compactified base. The projection agrees with the open-center projection on the overlap and sends the central divisor to the cusp. Its exponential identity is required for every representative \((z,x)\) with \(\operatorname{Im}\zeta(z)>1/\delta\); for such a representative, equivalently for a collar representative with \(0<r<\delta\), define
\[
 G(e([x,s],r))=
 [(\exp(2\pi iF(\zeta)(x+k(\zeta))),q)]\in N_C^*,\quad
 \zeta=s+2iR/r. \tag{10}
\]
This is a biholomorphism onto the full punctured cap of the chosen radius and satisfies \(h_CG=q\). Indeed P015 changes the affine cusp quotient to (3), and P013 is the biholomorphism (4). P018 supplies exactly the lattice, affine lift, orientation, and sign needed in those two theorems. Restricting the cusp to \(r<-4\pi R/\log\rho\) gives exactly \(0<|q|<\rho\). The inverse of (10) is the holomorphic attaching map from \(N_C^*\) to the open center. No claim of a radius-one analytic continuation is made: a germ at the cusp warrants a smaller disc. The right-hand side of (10) is evaluated only on these horoball representatives. Membership of an orbit in the native end does not impose this inequality on every representative of that orbit.

**P020a — Representatives of the native end; CHARGED elementary identification.** Put \(w=\zeta/2\). The native collar is obtained from the horoball \(\operatorname{Im}w>1/2\) by dividing by its peripheral affine group, with radius \(r=(1/2)/\operatorname{Im}w=1/\operatorname{Im}\zeta\). If an orbit lies in \(e(A_c\times(0,\delta))\), choose a point of \(A_c\times(0,\delta)\) mapping to it and lift its inverse collar image to the horoball product. The radius identity then gives a representative \((z,x)\) with \(\operatorname{Im}\zeta(z)>1/\delta\). Conversely such a representative lies in the original horoball since \(\delta<1\), and its collar radius is in \((0,\delta)\), so its orbit belongs to the end. This proves existence of a suitable representative, not a condition on all representatives. Two representatives in this horoball of the same full deck orbit differ by the peripheral subgroup: precise invariance forces their base deck transformation to be a power of the cusp generator, and the remaining fibre transformation is a lattice translation. P015 and P013 therefore identify their images in (10), proving that the formula defines the attaching map on the entire end.

For each permitted representative, \(|q|=\exp(-2\pi\operatorname{Im}\zeta)<\exp(-2\pi/\delta)=\rho\). The two fibre exponentials and \(q\) are nonzero, so the displayed point belongs to the toric open set of the original period disc and indeed to the punctured cap of radius \(\rho\). Every use of (10) for an arbitrary end point first makes the preceding choice. In the annular comparison the representative already has \(\zeta=s+i/r\), with \(r<\delta\); its translated fibre coordinate has the same \(\zeta\). Thus the zero-framing calculation, the boundary defect and the gluing use precisely the asserted domain. Subsequent transport of topology and complex atlases uses the resulting maps on the end, without an additional assertion about representatives.

**P021 — Holomorphic attachment; FREE theorem and proof.** Let \(E\to S\setminus\{p\}\) be a holomorphic map of complex manifolds, where \(S\) is a Riemann surface. Suppose the full preimage of a punctured coordinate disc at \(p\) is biholomorphic over that disc to \(N_C^*\). Gluing \(N_C\) to \(E\) by this biholomorphism produces a complex manifold \(\widehat E\) with holomorphic projection to \(S\).

Both inclusions are open embeddings, since gluing uses open subsets and a homeomorphism. Two points represented together in one piece have disjoint open neighborhoods in that piece, whose images remain disjoint and open. Two points not represented together must consist of a central point and a point outside the cap region; disjoint base neighborhoods separate them. Thus the gluing is Hausdorff. Countable bases of the pieces give a countable base. Their complex atlases have holomorphic cross transitions, giving the claimed complex structure. Height and the exterior projection agree on the overlap and hence define a holomorphic map. Its restriction over every smaller cusp disc is proper by P011. If the exterior projection is proper away from \(p\), the whole map is proper, by a finite relatively compact neighborhood cover of each compact base subset.

**P022 — The fixed quotient has pure periods; FREE calculation.** For \(C=0\), \(Bm\) ranges over all of \(\mathbb Z^g\). Thus \(N_{C=0}\) is the restriction of the uncorrected quotient. Its nonzero fibres are
\[
 \mathbb C^g/(\mathbb Z^g+\zeta B\mathbb Z^g)
 =\mathbb C^g/(\mathbb Z^g+\zeta\mathbb Z^g)=E_\zeta^g.
\]
For the native ordered \((z,y)\)-marking the frame is \([-\zeta B_0,I_2]\). This identifies the zero-correction specialization of P020. It supplies no equality with a nonzero correction.

**P023 — Isomorphism test for complex tori; FREE lemma.** Every biholomorphism between complex tori lifts to an affine map \(v\mapsto Lv+b\), with complex-linear invertible \(L\) carrying one lattice bijectively onto the other. To prove it, lift to the simply connected vector-space cover. Its differences under lattice translations are constant lattice vectors. Its derivative is therefore periodic, bounded on a compact fundamental parallelepiped and hence everywhere. Each derivative entry is an entire bounded function; the Cauchy estimate on each complex line makes it constant. The inverse map forces \(L\) invertible and the induced lattice homomorphism bijective.

For families, take local holomorphic lifts; their derivatives give holomorphic \(L\). The integer lattice matrix is continuous, hence locally constant. With periods ordered as \([I,Q]\), the test is
\[
 L(\zeta)[I,Q(\zeta)]=[I,Q'(\zeta)]S,\qquad S\in GL_{2g}(\mathbb Z). \tag{11}
\]
It is also sufficient, since the affine linear inverse descends. For preservation of the entire ordered marking, \(S=I\), the first block forces \(L=I\), and then \(Q=Q'\).

**P024 — Equal nilpotent limits do not identify even the unmarked families; FREE counterexample.** In dimension two put
\[
 Q_0(\zeta)=\zeta I_2,\qquad
 Q_1(\zeta)=\zeta I_2+q\begin{pmatrix}1&0\\0&0\end{pmatrix}.
\]
Both satisfy \(Q_i(\zeta+1)=Q_i(\zeta)+I_2\), so they have the same nontrivial unipotent integral monodromy in the common ordered period marking. Their corrections have value zero at the origin. Their imaginary parts are invertible on a sufficiently deep cusp, since their distance from \((\operatorname{Im}\zeta)I_2\) is at most \(|q|\). Nevertheless there is no biholomorphism of these families over a punctured disc, even without fixing the marking.

Suppose one existed from the family of \(Q_1\) to that of \(Q_0\). Pull back to \(H_\rho\). The integral map in (11) is one constant block matrix \(S=\left(\begin{smallmatrix}A&B'\\D&E\end{smallmatrix}\right)\). Equation (11) gives \(L=A+\zeta D\) and
\[
 \zeta^2D+\zeta(A-E)-B'+q(A+\zeta D)\begin{pmatrix}1&0\\0&0\end{pmatrix}=0.
\]
Along \(\zeta=iY\), the last term tends to zero exponentially times a linear polynomial. A polynomial tending to zero on this ray is identically zero, entry by entry. Hence \(D=0\), \(E=A\), \(B'=0\). The remaining equation forces the first column of \(A=L\) to vanish, contradicting invertibility. This proves the assertion and refutes a general inference from a nilpotent-orbit approximation to the fixed toric quotient. Relabelling the two period blocks by a unimodular \(B\) changes none of this example's substance.

**P025 — Native base obstruction; CHARGED corollary of a FREE calculation.** The native projection on the punctured cap, expressed in the holomorphic coordinate of the open base, is
\[
 \eta_R(t)=e^{-4\pi R/|t|}\,t/|t|. \tag{12}
\]
For any \(a>0\), \(\eta(t)=e^{-a/|t|}t/|t|\) is not holomorphic on any nonempty punctured annulus. If it were, \(\eta(t)/t=e^{-a/r}/r\) would be a real-valued holomorphic function, hence constant by the Cauchy–Riemann equations. Its derivative with respect to \(r\) is \(e^{-a/r}(a-r)/r^3\), which is not identically zero on any interval.

The uncorrected punctured quotient has a holomorphic section \(t\mapsto[(1,\ldots,1,t)]\). If any attaching map from its natural complex structure to the open cusp were holomorphic and preserved the **specified native base projection**, composing that section with the attachment and with \(q\) would give the forbidden holomorphic function (12). This excludes every such base-preserving holomorphic attachment, not just formula (8). It also excludes an isotopy through maps over that fixed base ending at a holomorphic attachment from that natural cap. The amended construction instead compares caps of equal height and changes the punctured exterior coordinates. It constructs a new holomorphic projection on the same closed carrier; neither obstruction is evaded by changing a native convention.

There is a second native obstruction even if one discards (12) and instead identifies the holomorphic parameters by \(t=q\). For the actual C3 construction the correction in (9) is not identically zero. If it were, its diagonal entries would give \(m=0\), so the holomorphic function \(\mu\) would vanish on an open cusp region and hence on the connected upper half-plane. But C3 P023 proves \(\mu(a_2z)=1+\mu(z)/\tau(z)\), which would then say \(0=1\). By P023, therefore, there is no biholomorphism to the fixed cap over \(t=q\) preserving the specified integral period marking. An isotopy starting with the identity marking preserves the induced maps on each fibre's first homology, so it cannot bypass this obstruction by an unrecorded integral change of marking. This second assertion uses C3; the first base obstruction does not.

**P026 — Smooth tools; FREE background with proofs of the needed mechanisms.** A second-countable smooth manifold admits smooth partitions of unity subordinate to an open cover. Choose a countable locally finite refinement by coordinate balls with closures in the original cover, smaller balls still covering, and nonnegative smooth bumps supported in the larger balls and positive on the smaller ones. The sum is locally finite and positive; division by the sum gives the partition. Smooth vector fields have unique local flows with smooth dependence: in a coordinate ball the integral equation \(x(t)=x_0+\int_0^tV(x(s))ds\) is a contraction on a sufficiently short interval because the derivative of \(V\) is bounded on a smaller closed ball. Iteration proves existence and uniqueness; differentiating this integral equation gives smooth dependence, successively in all derivatives. Uniqueness joins the local solutions and gives the inverse by backward time. A solution cannot cease to exist while staying in a fixed compact set: finitely many local flow neighborhoods supply a uniform additional time. These are the mechanisms used below; for the precise standard statements see Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 2.23, Theorem 9.12, and Lemma 9.19. [Lee, second edition](https://pierre.ag.gerard.web.ulb.be/textbooks/books/Introduction_To_Smooth_Manifolds.pdf).

**P027 — Filled deformation at fixed height; FREE theorem.** Under P005–P006, after shrinking the radius, there is a diffeomorphism \(D:N_0|_{\Delta_\rho}\to N_C\) preserving height and local divisor strata. On any specified compact annulus in \(\Delta_\rho^*\), it may be chosen to preserve the real period coordinates. Here the latter coordinates are \((n,m)\) in \(v=n+(\zeta B+aC(q))m\); their integer base transition is independent of \(a\).

Proof. Form the quotient of \(Y_{|h|<\rho}\times(-\epsilon,1+\epsilon)\) by the action with correction \(aC\). P008a supplies the interval and uniform margin; P009–P011 then give a smooth Hausdorff quotient, with charts \((x,a)\), parameter \(p=a\), height \(h=\prod x_j\), and compact inverse images of compact subsets of \([0,1]\times\Delta_\rho\). In every chart the vector field \(\partial_a\) satisfies \(dp(V)=1\), \(dh(V)=0\), and is tangent to every local divisor branch. Patch by P026. These equations and tangencies survive because they are linear in \(V\) and the weights sum to one. On the prescribed positive-height annulus, holding \((n,m,q)\) fixed gives another smooth field satisfying the same two equations. A smooth cutoff depending on \(|q|\), supported away from zero, makes the patched field agree with this field on a neighborhood of the annulus.

A trajectory starting at parameter zero has \(p=t\) and fixed height. For \(0\le t\le1\) it stays in a compact inverse image. P026 continues it to time one. Forward and backward flows give inverse smooth endpoint maps. Tangency and uniqueness preserve each local divisor stratum. This proves the theorem, including the prescription. It does not assert that the direct real period formula extends at the divisor.

**P028 — A supported scalar collar change; FREE theorem.** Let 0<a₀<b<1 and let φ:(0,a₀]→(0,b) be continuous and strictly increasing, with limit zero at zero. Assume φ(a₀)<b. Define φ̃ on (0,1) by φ(r) for r≤a₀, by

φ(a₀)+(b−φ(a₀))(r−a₀)/(b−a₀)

for a₀≤r≤b, and by r for r≥b. The formulas agree at both seams. The middle slope is positive, and the endpoint values and strict increase on each piece prove strict increase across pieces as well. The resulting function is continuous, with endpoint limits zero and one. For each y∈(0,1), the intermediate value theorem on a closed subinterval with endpoint values straddling y gives a preimage; strict increase gives uniqueness. Its inverse is continuous: if r₁<r<r₂, the interval (φ̃(r₁),φ̃(r₂)) pulls back into (r₁,r₂). Thus φ̃ is a homeomorphism of the open unit interval, equal to the prescribed function near zero and to identity for r≥b. Its inverse also tends to zero at zero: φ̃(r)≥φ̃(ε)>0 whenever r≥ε. No differentiability at a seam is required.

**P029 — Supported regluing; FREE theorem and proof.** Let e:A→O be an open embedding, j:A→C continuous, and ψ:A→A a homeomorphism equal to identity outside S⊂A. Assume e(S) is closed in O. Define K(e(a))=e(ψ⁻¹(a)) and K(x)=x outside e(A). This is well-defined because e is injective. A point fixed by ψ is fixed by ψ⁻¹, so K is identity outside e(S). On the open set e(A) the formula is continuous. Every point outside e(A) lies outside the closed set e(S) and has a neighborhood on which K is identity. These two observations prove continuity everywhere. Replacing ψ⁻¹ by ψ gives a continuous inverse by the same argument. Hence K is a homeomorphism.

Let Glue(e,j) be the quotient of O⊔C by e(a)∼j(a). There is a homeomorphism

R:Glue(e,j)→Glue(e,j∘ψ)

whose exterior restriction is K and whose cap restriction is identity. Indeed the generating pair e(a),j(a) maps to e(ψ⁻¹(a)),j(a), which is precisely the new generating pair indexed by ψ⁻¹(a). The continuous maps on the two summands therefore descend through the quotient topology. Applying the same argument to K⁻¹ and identity gives an inverse: on each summand both composites are identity, so surjectivity of the quotient map proves they are identity everywhere. This proves the statement without any separation assumption on the quotient. The inverse in K is forced by this equation.

For A=M×(0,1), take ψ(m,r)=(m,φ̃(r)). If the image of a truncated end e(M×(0,d]) is closed, with b<d<1, that set supplies S and the preceding proof applies. In the native case P035a supplies d=1/2; choose b<min(a,1/2) when support inside an attachment end of radius a is required. Both K and K⁻¹ are then identity outside that end.

**P030 — The native exponential specialization; CHARGED.** Keep R=1/2, ζ=s+i/r and F(r)=exp(−2π/r). On 0<r<1 this function is positive, strictly increasing and less than r. For the last claim, exp(2π/r)>2π/r and 2π>1 give exp(−2π/r)<r/(2π)<r. Its limit at zero is zero and its inverse on its image is −2π/log u, whose limit at zero is zero. Apply P028 with 0<a₀<b<min(a,1/2), so φ=F. Let Ψ(m,r)=(m,F̃(r)) and use P029 to re-glue by f∘Ψ.

On r≤a₀ put f_F(m,r)=f(m,F(r)). Substituting log(F(r))=−2π/r into (8) gives exactly

ζ_t=s−i log(F(r))/(2π)=s+i/r=ζ,

and t(f_F([x,s],r))=F(r)exp(2πis)=q. Thus the complex heights, including the angle, agree. There is no radial map on the filled cap in this step: the cap restriction of R is identity. The prescribed physical annulus is chosen below a₀; choosing the support cutoff after that annulus is possible because its outer radius is strictly below a.

**P031 — Comparison at the same height; CHARGED application of P019 and P027.** Choose the attachment with physical radius a and height radius ρ=F(a). At correction zero the integral relabelling m↦−B₀m identifies the zero-correction action with the natural cap action: this is an invertible integral map, and the correction multiplier is exactly one. The natural toric identification is equivariant for this relabelling, preserves height, and is biholomorphic in every toric chart. It descends to a height-preserving biholomorphism between the zero-correction quotient of radius ρ and N₀|{|t|<ρ}; local quotient sheets prove both holomorphic directions. Merely knowing a homeomorphism of the upstairs carrier would not suffice for this descent.

Apply P027 to the canonical joint quotient for the correction uC, prescribing real period coordinates on the compact height annulus [F(r₋),F(r₊)] for 0<r₋<r_b<r₊<a. In the joint quotient the covering charts restrict on each parameter slice to the same quotient charts used to define its complex atlas. Thus their induced real structures agree; inverse smoothness and the divisor-stratum assertion of P027 apply to these atlases. Composing with the zero-correction identification gives a diffeomorphism

D:N₀|{|t|<ρ}→N_C|{|q|<ρ},  h_C∘D=t.

On the prescribed physical annulus,

D f_F([x,s],r)=[(exp(2πiF_ζ(x+k(s))),q)].                         (13)

This follows from the exact parameter identity in P030 and the real-period prescription. The unmodified f at physical radius r would have height r exp(2πis), so cannot replace f_F. Every sufficiently small requested physical radius r_b can be included: first choose a valid filling and radius a, set ε<min(a,1/2), and then choose r₋,r₊ around each 0<r_b<ε inside (0,a). The deformation and supported scalar cutoffs may depend on r_b. This is the order ∃ε>0, ∀r_b∈(0,ε), ∃comparison, not a prescription for every independently chosen attachment. On deeper levels D is the actual filled deformation, with no assertion that the period formula extends to zero.

**P032 — Exact real translation defect; FREE lemma.** Under P015 let \(\zeta=s+iY\), where \(Y>0\) depends continuously on a radius. Denote by \(F_\mathbb R(\zeta)\) the real-linear isomorphism obtained by restriction. Define the real vector
\[
 E(s,r)=F_\mathbb R(\zeta)^{-1}\bigl(F(\zeta)(k(\zeta)-k(s))\bigr). \tag{14}
\]
Then \(E(s+1,r)=ME(s,r)\), as an equality in \(\mathbb R^{2g}\), not just modulo the lattice. Indeed the difference inside parentheses at \(s+1\) is \(M(k(\zeta)-k(s))\); multiplication by \(F(\zeta+1)\) gives the original complex vector. The real restrictions satisfy \(F_\mathbb R(\zeta+1)M=F_\mathbb R(\zeta)\), proving the claim.

Consequently
\[
 I_u([x,s],r)=([x-uE(s,r),s],r),\qquad 0\le u\le1, \tag{15}
\]
is an isotopy of the affine mapping-torus end over its angle and radius. It respects the affine gluing because the added vectors have exact covariance. Its inverse adds \(uE\). Both are jointly continuous, since matrix inversion is continuous where the determinant is nonzero. No boundedness of \(E\) as \(r\to0\) is needed for this statement on the punctured end. An integer-valued covariance defect would obstruct this simple scaling argument; the exact equality is essential.

**P033 — Zero framing is proved, not assigned; CHARGED.** Compare (10) and (13). On their common annulus (14) gives the exact identity
\[
 D f_F([x,s],r)=G e([x-E(s,r),s],r). \tag{16}
\]
Indeed \(F(\zeta)E=F(\zeta)(k(\zeta)-k(s))\), so the two exponents agree before quotienting. Thus the boundary comparison \(e^{-1}G^{-1}D f_F\) is the endpoint of the explicit isotopy (15). The collar f_F is the reparametrized zero-shear collar of P030. P029 identifies its completion with the original zero attachment, and (16) identifies its remaining boundary discrepancy with (15). No finite-end adjustment is used: the exterior is the actual native open center throughout, with its assumed C3 complex structure. This is the simplification unavailable when comparing two independently constructed exteriors.

**P034 — Extending a boundary isotopy through the end; FREE lemma.** Let \(A\to S^1\) be a compact space over the circle and \(e:A\times(0,a)\to O\) an open end embedding. Assume \(e(A\times(0,d])\) is closed in \(O\) for each sufficiently small \(d\). Suppose \(\Psi_r\), \(0<r<a\), is a jointly continuous family of homeomorphisms of \(A\) over \(S^1\), with jointly continuous inverses. If \(\Psi_b\) is isotopic to the identity over \(S^1\), then the family for \(r\le b\) extends to a base-preserving homeomorphism \(K\) of \(O\), equal to the identity outside a slightly larger end.

There is also an isotopy of the entire punctured end: at fixed physical radius \(r\), first replace \(\Psi_r\) by \(\Psi_{(1-u)r+ub}\), then use the reverse of the given isotopy from \(\Psi_b\) to identity. Every stage preserves angle and physical radius, and the inverse formulas are jointly continuous. No extension of this isotopy to the central fibre is asserted.

If necessary replace \(b\) by a smaller radius: the path \(r\mapsto\Psi_r\), with its jointly continuous inverses, transports its isotopy to every smaller radius. Choose \(b<d<a\) in the range where the stated closedness holds, an isotopy \(I_u\) from identity to \(\Psi_b\), and a continuous cutoff \(\chi:[b,d]\to[0,1]\) equal to one at \(b\) and zero near \(d\). Use \(\Psi_r\) for \(r\le b\), \(I_{\chi(r)}\) for \(b\le r\le d\), and identity for \(r\ge d\) and off the end. The formulas agree at the seams and preserve radius; the identical construction with inverse evaluations proves inverse continuity. Outside the end, the closedness assumption provides a neighborhood on which the map is identity. This proves the assertion.

**P035 — Glued comparison; FREE theorem and proof.** Let \(O\) have an open end embedding \(e:A\times(0,a)\to O\), where \(A\) is compact and equipped with a map to \(S^1\), and suppose \(e(A\times(0,d])\) is closed in \(O\) for all sufficiently small \(d\). Assume the base map on this end is the specified angle-radius map. Let two completions attach punctured caps \(N\setminus Z\) and \(N'\setminus Z'\) onto this end over that base, with the central sets mapping to its missing endpoint. Let \(H:N\to N'\) be a homeomorphism over the same base, whose transported map on the end is
\[
 (x,r)\longmapsto(\Psi_r(x),r),
\]
where each \(\Psi_r\) preserves the circle projection and both evaluations and inverse evaluations are jointly continuous. If \(\Psi_b\) is isotopic to the identity over \(S^1\), then the two completions are homeomorphic over the base. A smaller boundary radius may be used as explained in P034.

P034 gives a homeomorphism \(K\) of the exterior agreeing with that difference on \(0<r\le b\). Restrict both caps to a radius strictly below \(b\). This does not change either completed space: every removed cap point already lies in the exterior, while the central fibre is retained. On this restricted overlap the maps \(K\) and \(H\) agree exactly. They therefore induce a continuous map on the quotient gluing. Their inverses agree too and induce its inverse. Both preserve the base, proving the theorem. This also specifies an actual homeomorphism rather than only an equality of homotopy types.

**P035a — Native product end and closedness; CHARGED verification.** The native cusp-end theorem identifies the full end with \(A_c\times(0,1)\) by the open embedding \(e\) of P018; its base map is the circle coordinate \([s]\) and radius \(r\) of (7). The affine mapping torus \(A_c\) is compact: its quotient map sends the compact set \(\mathbb T^4\times[0,1]\) onto it, since the affine monodromy is invertible and shifts every real parameter into that interval.

The native closed cusp-end theorem states that the image of the closed horoball \(\operatorname{Im}W\ge2R\) in the actual open quotient is closed. Its hypotheses are the already proved precise invariance of the chosen native horoball; the assertion is established before any complex filling. Under the horocyclic identification this closed image is \(e(A_c\times(0,1/2])\). The inverse of the end embedding makes its radius coordinate continuous. For \(0<d\le1/2\), the subset with radius at most \(d\) is therefore closed in this closed image, and hence in the whole open center. Thus every closedness hypothesis of P029 and P034–P035 holds independently of the analytic attachment. For the common-height caps the radius functions used in P035 are F⁻¹(|t|) and F⁻¹(|h_C|), with value zero at the divisor. They are continuous there by P030 and equal the physical exterior radius on the reparametrized overlap. The base coordinate on that overlap is the common complex height. These are the radius and base data to which the unchanged conditional theorem P035 is applied. No sequential compactness or unmentioned metrizability argument is needed.

**P036 — Application to the native closed zero center; CHARGED.** Form the corrected completion X̂_C from P020–P021. First use P029 to identify X₀=Glue(e,f) with Glue(e,f∘Ψ), taking the inverse scalar extension on the exterior and identity on the cap. For a comparison already supplied, first transport its boundary isotopy to a radius below min(a,1/2), using the actual discrepancy path as in P034. Choose Ψ to equal (m,F(r)) near and below that smaller boundary, and to be identity strictly before min(a,1/2). For packages chosen in P031 the original prescribed annulus can already be taken in this range.

On that smaller punctured end define the actual discrepancy by e⁻¹G⁻¹D f_F. The equal complex heights in P031 imply that it preserves angle and physical radius F⁻¹(|q|). Its inverse is the composite of the inverse maps, so both evaluations vary continuously. P033 gives its boundary isotopy. P035a supplies compactness and closedness; P034 extends the discrepancy with a cutoff inside a. Restrict the caps to common height δ>0 so small that F⁻¹(δ) lies in the agreement range. The radius functions in P035a tend continuously to zero. Hence P035 applies to these reparametrized completions, giving a comparison which equals D on the smaller cap. Compose it with the first regluing. We obtain

ℋ:X₀≃X̂_C,   p_new:=π̂∘ℋ.                                      (17)

For some 0<δ<ρ, ℋ agrees with D on native cap points of height modulus less than δ. Its exterior restriction is an exterior homeomorphism K, identity outside the physical end of radius a: both factors were supported there. Equation (17) defines a new map to the original compact base. No equation p_new=π₀ follows; on the small cap its cusp coordinate is t, whereas the literal π₀ has cusp coordinate (12). No convention has changed.

**P037 — Topological consequences; FREE theorem.** A homeomorphism over a base induces isomorphisms of fundamental groups, integral singular homology and cohomology, and the integral Leray spectral sequences of the two projections, respecting their differentials. For fundamental groups compose loops and homotopies with the homeomorphism and its inverse. For singular chains compose every singular simplex; these are inverse chain maps commuting with boundary, and dualizing gives cochains and cup products.

For Leray, write \(\widehat\pi H=\pi\). Direct image by the homeomorphism \(H\) is an exact equivalence of categories of sheaves of abelian groups, with inverse direct image by \(H^{-1}\). It takes the constant sheaf to the constant sheaf and injectives to injectives, since an exact equivalence and its inverse preserve the lifting property defining injectivity. For an injective resolution \(I^\bullet\) upstairs, the complexes \(\widehat\pi_*H_*I^\bullet\) and \(\pi_*I^\bullet\) are canonically identical on every open subset of the base. Their truncations, connecting maps, and resulting spectral sequences are identified. Thus this is identification of the literal Leray differentials, not merely of the ranks of its second page. Chosen generator signs are transported by these isomorphisms; no independent generator convention is silently imposed. For (17), this Leray statement applies to p_new and π̂. Fundamental groups and singular (co)homology transport along ℋ without a base condition. Identifying the Leray sequence of literal π₀ with that of p_new would require a separate base-reindexing theorem; it is not asserted here.

**P037a — Pullback of a complex atlas and projection; FREE lemma.** Let \(Y\) be a complex manifold of dimension \(n\), \(X\) a topological space, \(H:X\to Y\) a homeomorphism, and \(p:Y\to S\) a holomorphic map to a complex manifold. The charts \(\varphi\circ H\), for charts \(\varphi\) of \(Y\), give a complex atlas on the given topology of \(X\). They cover because \(H\) is a homeomorphism, and their transitions are exactly \(\varphi\circ\psi^{-1}\). Thus they are holomorphic and in particular complex \(C^1\). The map \(p\circ H\) is holomorphic for this atlas: in any pulled-back chart its coordinate expression is \(p\circ\varphi^{-1}\), the same holomorphic expression as on \(Y\). The topology remains Hausdorff and second countable because these properties transport by the homeomorphism. This is a statement about a complex atlas on a topological space, with no assertion about a previously chosen real smooth structure.

**P038 — The native analytic realization and its holomorphic map; CHARGED.** Pull back the completion atlas along ℋ using P037a. Its charts have exactly the completion transitions, hence give the required complex threefold atlas on the existing native carrier. The map p_new is holomorphic because it is π̂∘ℋ. This is a native construction from P019–P021 and the common-height comparison, with no input from an earlier threefold. Fundamental groups and singular (co)homology transport along ℋ; independent recognition hypotheses retain their original hypotheses. The comparison has no fixed-base conclusion for π₀, and no such conclusion is needed for the analytic-realization receipt.

The newly constructed cap comparison D is smooth in both directions for its specified atlases by P031. The old differential-rank argument applies conditionally to a map J satisfying h_CJ=η_R(t) at a smooth divisor point: dη_R at zero is zero, while dh_C has rank two, so such a J cannot have invertible differential there. That hypothesis is absent for D, which satisfies h_CD=t. The conditionally valid obstruction therefore says nothing against this D. Compatibility of the full transported atlas with a separately fixed native smooth atlas remains a separate question about both parameterizations, including the exterior map.

**P038a — Compact connected completion and nonconstant projection; CHARGED consequence.** The native compact gluing theorem for the closed center gives compactness of \(X_0\). The homeomorphism (17) therefore makes \(\widehat X_C\) compact. The actual open center is connected: \(\mathbb H\times\mathbb R^4\) is path connected, and its continuous surjective quotient map has connected image. Its image in the completion is dense. Indeed, every point of a central toric chart is a limit of points where all vanishing coordinates have been replaced by small nonzero coordinates; at such points the height product is nonzero. Passing to the cap quotient and the gluing maps shows that every central point belongs to the closure of the open center. The closure of a connected subspace is connected: a separation of the closure into two nonempty relatively open disjoint sets would, by density, give a separation of the subspace. Hence the completion is connected. Its projection is nonconstant because P020 identifies its punctured cusp restriction with a family surjecting onto \(\Delta_\rho^*\). P019a supplies the complex Riemann sphere as target. These are all the compactness, connectedness and nonconstancy hypotheses used in P046.

**P039 — The integral boundary defect; FREE theorem.** Let \(V\) be a finite-dimensional real vector space, \(\Lambda\subset V\) a full lattice, \(M\in GL(V)\) satisfy \(M\Lambda=\Lambda\), and \(c\in V\). Write \(T=V/\Lambda\) and form the affine mapping torus by \((x,s)\sim(Mx+c,s+1)\). A continuous fibre-translation section is a continuous map \(\sigma:\mathbb R\to T\) with \(\sigma(s+1)=M\sigma(s)\). It defines the homeomorphism \([x,s]\mapsto[x+\sigma(s),s]\), whose inverse subtracts \(\sigma\). For any continuous lift \(\widetilde\sigma:\mathbb R\to V\), the vector
\[
 n_\sigma=\widetilde\sigma(s+1)-M\widetilde\sigma(s)\in\Lambda
\]
is constant. Its class
\[
 \partial\sigma=[n_\sigma]\in\Lambda/(I-M)\Lambda                    \tag{18}
\]
is independent of the lift. Two such sections are isotopic through fibre translations if and only if their classes agree. In particular \(\partial\sigma=0\) if and only if \(\sigma\) has an exactly covariant real lift, and then scaling that lift gives a fibre-preserving isotopy to the identity. This theorem concerns translation isotopies; no classification of arbitrary homeomorphisms is asserted.

Here are all the lifting and invariance details. Choose a norm on \(V\) and a ball whose distinct lattice translates are disjoint. Projection restricts to a homeomorphism on this ball, and its translates give evenly covered neighborhoods of \(T\). A path on a compact interval lifts by subdivision into these neighborhoods; the choice of its initial value determines the lift uniquely. Apply this successively on the intervals with integral endpoints to lift \(\sigma\) on \(\mathbb R\). The defect lies in the discrete lattice and depends continuously on \(s\), so is constant. Two lifts differ by one constant \(\lambda\in\Lambda\); their defects differ by \((I-M)\lambda\). If (18) vanishes, choose \(\lambda\) so that \(n_\sigma+(I-M)\lambda=0\). Then \([x,s]\mapsto[x+u(\widetilde\sigma(s)+\lambda),s]\), \(0\le u\le1\), and the formula with a minus sign give jointly continuous maps and inverses respecting the affine equivalence. This proves sufficiency.

For necessity, a translation isotopy gives a map \(\mathbb R\times[0,1]\to T\). Lift it by the covering just described: path lifting from one point is independent of path because a homotopy of paths can be subdivided into rectangles mapping into evenly covered neighborhoods, and each rectangle has a unique compatible lift. The strip is simply connected, so this constructs a continuous lift on the strip. Its defect is a continuous lattice-valued function on the connected strip and hence constant. Thus the endpoint classes agree. Applied to the difference of two sections, the sufficiency argument proves the converse for any two sections. Every class is realized: for \(n\in\Lambda\), choose a path \(a:[0,1]\to V\) from zero to \(n\), and extend by \(a(s+1)=Ma(s)+n\). The endpoint equations agree, giving a continuous function whose projection is a section with defect \(n\). This also proves that (18) classifies translation sections up to translation isotopy. For an additional radius in an interval, the same proof works on the product strip; the class is constant in radius. An explicitly given exactly covariant real lift, as below, avoids all choices of covering lifts.

**P040 — The native defect group and the shear detector; CHARGED calculation.** For the ordered native lattice of P018,
\[
 (I-M_0)(a,b,c,d)=(0,0,-b,a),\qquad
 (I-M_0)\Lambda=\mathbb Ze_2\oplus\mathbb Ze_3.
\]
Indeed every vector in the image has its first two coordinates zero, and \((0,0,u,v)=(I-M_0)(v,-u,0,0)\). Projection to the first two coordinates is surjective with this kernel. Consequently the specified isomorphism is
\[
 \Lambda/(I-M_0)\Lambda\xrightarrow{\ \cong\ }\mathbb Z^2,
 \quad[(a,b,c,d)]\longmapsto(a,b).                              \tag{19}
\]
The native shear is translation by
\(a_\ell(s)=(\ell s,0,0,-\ell s(s-1)/2)\).
Direct subtraction using the displayed \(M_0\) gives
\[
 a_\ell(s+1)-M_0a_\ell(s)=\ell e_0,
 \qquad\partial[a_\ell]=(\ell,0).                              \tag{20}
\]
Thus zero in the full group (19), not merely zero in a scalar quotient or in rational cohomology, is the boundary value needed here. The second coordinate is retained even though the given one-parameter shear changes only the first.

**P041 — Marked cusp receipt for the native family; CHARGED theorem.** Fix one of the admissible constants in C3 and the resulting native period plane in P019. Incorporate that constant into \(b(q)=\beta_c+\tau\). After shrinking the cusp disc, this **same** family has the following simultaneous receipt. There is no unproved boundary condition among its conclusions.

| Datum | Value in the native marking |
|---|---|
| Positive peripheral circuit | \(g_0=(\widetilde a_1\widetilde a_2)^{-1}\), with \(\zeta=2W\), \(\zeta(g_0z)=\zeta(z)+1\), \(q=e^{2\pi i\zeta}\) |
| Ordered integral splitting | \(\Lambda=\langle e_0,e_1\rangle\oplus L\), \(L=\mathbb Ze_2\oplus\mathbb Ze_3=\ker N_\Lambda=\operatorname{im}N_\Lambda\), \(N_\Lambda=M_0-I\) on \(\Lambda\) |
| Nilpotent exchange and toric exchange | \(N_\Lambda:\Lambda/L\to L\) has matrix \(B_0=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\); the logarithmic period coefficient is \(B=-B_0\) |
| Exact normalized periods | \(F(\zeta)=[-\zeta B_0+C(q),I_2]\), \(C(q)=\left(\begin{smallmatrix}6m(q)&h(q)\\b(q)-h(q)&m(q)\end{smallmatrix}\right)\), where \(h=\tau+\zeta\), \(m=\mu\), \(b=\beta_c+\tau\) are holomorphic at zero |
| Untwisted plane | \(e^{-\zeta N}P_\zeta=\ker[C(q),I_2]\), with frame \(\left(\begin{smallmatrix}I_2\\-C(q)\end{smallmatrix}\right)\) and \(C(q)-C(0)=qC_1(q)\), \(C_1\) holomorphic |
| Actual real affine lift | \((\zeta,x)\mapsto(\zeta+1,M_0x+c_0)\), \(c_0=(-1,1,-1,4)/12\) |
| Actual complex affine lift | \((\zeta,w)\mapsto(\zeta+1,w+\alpha(\zeta))\), where \(\alpha(\zeta)=\frac1{12}(-\zeta-2-6m+h,\ 3-\zeta-b+h+m)\) |
| Holomorphic untwisting | \(w'=w+F(\zeta)k(\zeta)\), \(k(\zeta)=\frac1{24}(2\zeta,-2\zeta,3\zeta-\zeta^2,-\zeta^2-7\zeta)\); the resulting peripheral action fixes \(w'\) |
| Corrected toric action | \((u,q)\mapsto(uq^{-B_0j}\exp(2\pi iC(q)j),q)\), \(j\in\mathbb Z^2\) |
| Boundary lift and its defect | \(\widetilde\sigma(s,r)=-F_{\mathbb R}(\zeta)^{-1}F(\zeta)(k(\zeta)-k(s))\), \(\zeta=s+2iR/r\); \(n_\sigma=0\in\Lambda\), so \(\partial\sigma=(0,0)\) under (19) |

All entries involving \(m,h,b\) are evaluated at the same \(q\). In the plane, frame and exponential entries, \(N\) is the complex extension of \(N_\Lambda\); in the real affine and boundary entries it is its real extension, as specified in P018. The boundary row refers to D f_F prescribed in P030–P031 on its positive-height annulus; the signed real lift and its zero defect are unchanged. It gives the native zero attaching class by P039; P034–P036 extend the comparison through the whole end and the filled space. The next three paragraphs prove the formulas and the last paragraph verifies the complete marked assertion. No Taylor coefficient or admissible constant has been selected from an older family.

**P042 — Proof of the holomorphic remainder and the signed exchange; CHARGED.** The functions in the table are the functions constructed in C3, with their stated cusp extensions; P019 identifies them on the actual native base. Substitution in its original-column frame \(\Pi\) gives the stated \(C\). Thus this is an explicit remainder of the constructed period functions, not an arbitrary matrix posited to have a removable singularity. If \(C(q)=\sum_{j\ge0}D_jq^j\), define \(C_1(q)=\sum_{j\ge1}D_jq^{j-1}\); the series converges on the same disc. On any smaller closed disc it is bounded, proving the uniform \(O(|q|)\) assertion.

Matrix multiplication, using \(N^2=0\), gives
\[
 F(\zeta)e^{\zeta N}=[C(q),I_2],\qquad
 P_\zeta=e^{\zeta N}\operatorname{im}
       \begin{pmatrix}I_2\\-C(q)\end{pmatrix}.                   \tag{21}
\]
The displayed frame has rank two even at zero because its first block is the identity. The two columns belonging to \(L\) in \(F\) are literally the standard complex basis, so their independence and normalization require no choice of a varying frame. The first two columns are those of the original integral basis; there is no integral conjugation suppressed in (21). The nonzero block of \(N\) is \(+B_0\), whereas \(F(\zeta+1)M_0=F(\zeta)\) forces the period coefficient \(-B_0\). Exponentiating a lattice translation by \((j,0)\), \(j\in\mathbb Z^2\), gives the table's action. Relative to the fan translation label \(\nu\), the precise change is \(\nu=-B_0j\). Both blocks are integral unimodular. C3 obtained its frame directly from the native matrices; the identities with those matrices in C3 P018, recalled in P019 here, fix the marking without a comparison intertwiner. The limit in (21) is a Grassmannian limit; it is not asserted to define a positive polarization or a complementary real plane at zero.

**P043 — Proof of the actual affine lift; CHARGED.** Composition and inversion of affine maps give
\[
 (\widetilde a_1\widetilde a_2)(x)=A_1A_2x+p,
 \qquad p=A_1c_2+c_1=(1,-1,2,-3)/12,
 \qquad g_0(x)=M_0x-M_0p.
\]
For an explicit check from the native generators,
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},
 \quad c_1=(1,2,-4,0)/3,\quad c_2=(-1,-3,3,0)/4;
\]
thus \(A_1c_2=(-1,-3,6,-1)/4\), giving the displayed \(p\) and \(-M_0p=(-1,1,-1,4)/12=c_0\). This computation is in \(\mathbb R^4\), before any lattice quotient. In particular it fixes the actual element \(g_0\); it has not been replaced by \(t_\lambda g_0\) for a lattice translation \(t_\lambda\).

Put \(w=F(\zeta)x\). Exact covariance gives
\[
 F(\zeta+1)(M_0x+c_0)=w+F(\zeta+1)c_0.
\]
Writing \(c_0=(z_c,y_c)\), with \(z_c=(-1,1)/12\), \(y_c=(-1,4)/12\), gives
\[
 \alpha(\zeta)=F(\zeta+1)c_0
 =\frac{(-1,4)-(\zeta+1)(1,1)+C(q)(-1,1)}{12},               \tag{22}
\]
which expands to the table's two entries. Since \(Nc_0=(0,0,1,1)/12\), the polynomial from P015 is exactly the displayed \(k\). Its identities
\[
 k(\zeta+1)=M_0k(\zeta)-c_0,\qquad
 \alpha(\zeta)+F(\zeta+1)k(\zeta+1)=F(\zeta)k(\zeta)        \tag{23}
\]
prove the holomorphic untwisting. They hold in the vector space, not merely modulo periods. This specifies what an affine lift on the period-plane family means: the plane transforms by the linear part, \(M_0P_\zeta=P_{\zeta+1}\); the associated affine quotient \(\mathbb C^4/P_\zeta\), in the coordinate \(F\), transforms by (22). Translation need not preserve a linear plane through the origin. The nonzero fractional shift is retained throughout; its first coordinate remains \(-1/12\).

**P044 — Proof that the native boundary defect is zero; CHARGED.** On the annulus prescribed in P031, let \(\zeta=s+2iR/r\), \(R=1/2\), and use the actual native lift \(c_0\) and polynomial \(k\) just computed. Define two real sections
\[
 h_{\rm nat}(s,r)=-k(s),\qquad
 h_{\rm hol}(s,r)=-F_{\mathbb R}(\zeta)^{-1}(F(\zeta)k(\zeta)).
\]
They satisfy, exactly in \(\mathbb R^4\),
\[
 h_{\rm nat}(s+1,r)=M_0h_{\rm nat}(s,r)+c_0,
 \qquad
 h_{\rm hol}(s+1,r)=M_0h_{\rm hol}(s,r)+c_0.                \tag{24}
\]
For the first identity use (23) with real \(s\). For the second use
\(F_{\mathbb R}(\zeta+1)^{-1}=M_0F_{\mathbb R}(\zeta)^{-1}\)
and
\(F(\zeta+1)k(\zeta+1)=F(\zeta)k(\zeta)-F(\zeta+1)c_0\).
The inverse on the last term returns \(c_0\), since that vector is real. Thus (24) is proved before applying the exponential or taking a torus quotient.

Their difference is the specified real lift
\[
 \widetilde\sigma=h_{\rm hol}-h_{\rm nat}
 =-F_{\mathbb R}(\zeta)^{-1}F(\zeta)(k(\zeta)-k(s))=-E(s,r).
\]
Subtracting (24) now gives
\[
 n_\sigma:=\widetilde\sigma(s+1,r)-M_0\widetilde\sigma(s,r)
       =c_0-c_0=0.                                       \tag{25}
\]
The equality to zero in (25) proves integrality without an additional choice. To give an entirely explicit real inverse, set \(Q=Q_{\rm re}+iQ_{\rm im}\) and \(v=F(\zeta)(k(\zeta)-k(s))\). Then
\[
 E_z=Q_{\rm im}^{-1}\operatorname{Im}v,\qquad
 E_y=\operatorname{Re}v-Q_{\rm re}E_z.
\]
The inverse exists by P008 or the real nondegeneracy in C3. These formulas also prove joint continuity. P033 gives the exact boundary equation \(e^{-1}G^{-1}D f_F([x,s],r)=([x+\widetilde\sigma(s,r),s],r)\). Therefore (25) computes the defect of the actual comparison, rather than of an abstractly chosen torus section. Under (19) its value is \((0,0)\). Scaling \(\widetilde\sigma\) gives the required isotopy and its inverse. By (20) the defect of the native \(\ell\)-shear is \((\ell,0)\); the present computation selects the zero attachment. No lattice vector has been chosen afterward to cancel a nonzero defect.

**P045 — The six marked assertions and the resulting attachment; CHARGED conclusion.** P041–P044 prove all six assertions requested in R03 M024, including the four marked conditions in R05 §2.12. The positive primitive coordinate is (7). The actual integral lattice and both signed exchanges are (19)–(21). The vanishing-lattice periods are the two identity columns. The holomorphic remainder is the explicitly defined matrix in P041 and its extension is supplied by the constructed C3 functions, as verified in P042. The actual affine lift, its vector-valued cocycle and its holomorphic untwisting are (22)–(23). Finally the exterior is the native open quotient itself, its exponential identification is (10), and its boundary comparison has the exact real sections (24) and the zero class (25). These statements hold for every admissible constant of C3 after a sufficiently small common shrink; the size of the shrink can depend on that constant. No uniqueness of the resulting complex family is asserted.

Applying the FREE corrected filling theorem P007 to this receipt gives the holomorphic cap and attachment of P020. Applying P039 and the filled comparison P031 gives the isotopy of P033, and P034–P036 give the homeomorphism (17) to the native closed zero center. Fundamental groups and singular (co)homology transport; the conditional Leray theorem compares the newly defined p_new with π̂. No identification with the literal native projection or its Leray differentials is asserted. This is a proved marked cusp receipt for the C3 native family; no separate normal-form, affine-lift, or boundary-vanishing assumption remains within C5. The ordinary proof of the global period existence remains the stated C3 input, and the distinction from the literal natural-cap holomorphic attachment in P025 remains necessary.

**P046 — Algebraic dimension and the earlier obstruction claim; FREE implication and source correction.** A compact connected complex manifold with a nonconstant holomorphic map to \(\mathbb P^1\) has algebraic dimension at least one. Indeed composition with the standard rational coordinate is a meromorphic function; if it were constant on its domain of definition, the identity theorem would make the original map constant. The completion projection in P021, or its transported map p_new in P036, has precisely this consequence, with all its hypotheses supplied by P019a and P038a. It does not provide a contradiction without an independently valid theorem forcing algebraic dimension zero.

The earlier version of this paragraph invoked Campana–Demailly–Peternell, Corollary 2.3, as an unconditional obstruction. That conclusion is withdrawn. The supplied synthesis §3 identifies the disputed torsion-free reduction, and the current primary account explicitly records the holomorphic projection in conflict with the older algebraic-dimension assertion: [Engel, *Complex structures on S⁶*, §1.1](https://arxiv.org/html/2609.38442v1#S1.SS1). Neither that account nor the disputed global assertion is an input to the native construction here. No step about the native periods, the cap, or the marking is taken from another construction. The topological consequences remain exactly those of P037–P038 and P045; any independent sphere recognition applies with its original hypotheses.

**P047 — Mathematical status.** P003–P014 prove the general toric and corrected analytic filling statements. P015–P017 prove the needed affine and graph normalizations. P020, P031, P033, and P036 prove the native applications from the precisely identified C3 assertion P019, including the previously separate relative attachment assertion. P023–P025 disprove the proposed shortcut to the fixed natural cap and the literal fixed-base holomorphic attachment. The native analytic existence used in P019 is supplied by the C3 author theorem, rather than by unipotent monodromy or an assumed polarization. Its proof remains located in C3; the local filling and the relative native comparison are proved here. P039–P045 now compute the complete native marked receipt, including the actual affine lift and zero boundary class. P046 corrects the earlier unrelated global obstruction claim; it imposes no additional hypothesis on this construction. The accepted corrections additionally identify all native suppliers in P004a and P018a, the complex base in P019a, the extended uniform margin in P008a, the full end hypotheses in P035–P035a, and the exact analytic-realization receipt and compact connected endpoint in P037a–P038a.

**P048 — Sources and independence.** The toric topology and all native collar formulas used here are the native data, not a comparison with another analytic construction. R03 suggested keeping the unit correction and the two filled comparisons; R09 helped separate equality of an attachment from its isotopy class; R01 and R06 identify the indefinite period-plane problem. R04 supplied the earlier global-obstruction pointer; the synthesis and the primary source cited in P046 require withdrawing that categorical conclusion. R03 M024 and R05 §2.12 specify the marked receipt proved in P039–P045. The complete C3 author draft was read when it became available; P019 identifies precisely the theorem imported from it. The other memos were consulted for the scope of the topology and finite fillings. The earlier analytic source construction and the analytic-comparison textbook were not used as mathematical inputs or consulted to choose periods. All new filling, affine, scalar-collar, and attachment calculations are proved here. No theorem of Hatcher or Bredon is needed for these direct homeomorphism arguments, and no numbered Fulton theorem is claimed as a substitute for the stated toric-atlas hypotheses. No computation in a proof assistant is asserted.

