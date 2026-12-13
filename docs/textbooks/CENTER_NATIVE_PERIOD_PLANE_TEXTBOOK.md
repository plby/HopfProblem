Model: GPT-6 (Codex). Reasoning effort: xhigh.

## Amendment 2026-10-28 (Stage-6 review)

P015 paragraph 2 now follows the index-preserving finite-chart reduction; its uniqueness paragraph names the cocompact-limit Liouville theorem. P027 states the direct uniqueness argument for root-sign independence; P033 obtains vanishing increments by substitution at fixed points. These are the only proof-text edits. No other paragraph changes.

Model: GPT-6 (Codex). Reasoning effort: xhigh.

## Amendment 2026-10-26 — shared compactification and germ-space constructions (author candidate)

Previous SHA-256: `4cc93079f277deeb850750173d62ca991b2faca533e43398f32b3df5857d991a`. HEAD: `3b5d45384ffbd34d7debe9dcea4faf0f333edd19`. Nodes added: **N50, N51**; nodes with new construction paragraphs: **N08, N09, N14, N16**; no mathematical node retired. One representation-only ledger output is retired as inventoried in the receipt. Independent Stage-2 review and Stage-5 re-freeze pending.

Every edit outside mathematical paragraphs: this attribution and amendment header only. Mathematical edits: insert P009b immediately before P010; insert P011c immediately before P011; replace the construction parts of P011a and the local-cover sentence of P011b; append the explicit strip-chart applications to P019 and P020. All other paragraph bytes, including the N11 correction mathematics and the existing uniqueness arguments, are preserved.

Model: GPT-6 (Codex). Reasoning effort: xhigh.

## Amendment 2026-10-26 — N11 sphere/planar restriction (author candidate)

Previous SHA-256: `ef158a340305410a7f649465d569254ef9fad739b736895292918deeff6ff440`. Verified HEAD: `d92ce6791169f1345aeb262ba844cff858c5e584`. Option **A — RESTRICT**; independent Stage-2 review and Stage-5 re-freeze are pending. This header supersedes earlier readiness, counts, fingerprints and receipt claims; earlier amendment histories retain their bytes.

Changed paragraphs: **P015** (replace the unused general open-surface inventory by the exact sphere/planar scope and the finite-chart reduction) and **P054** (one source-inventory sentence). No other proof paragraph changes; no new paragraph or mathematical node. Affected ledger records: N11 and dependency-only N18–N23.

Every non-record edit: this amendment header only. P054 is a paragraph edit, fully listed above. Earlier acceptance/amendment histories are historical, including their old P015 source-audit wording.

Model: GPT-6 (Codex). Reasoning effort: xhigh.

# C3 — accepted canonical ordinary mathematical proof

Model: GPT-6 (Codex). Reasoning effort: xhigh.

2026-10-20. Accepted after independent ordinary mathematical review with verdict **ACCEPT WITH LISTED CORRECTIONS**. All nine corrections are incorporated. This acceptance freezes ordinary mathematics only; no Lean verification or completed formal interface is asserted.

Original draft: [CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK_DRAFT.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK_DRAFT.md), SHA-256:
`37b4b9c857465f8a57582facb4dcee5afc3fd92e6d699d4b9f092534b2e3daa0`.

Independent review: [CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK_REVIEW.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK_REVIEW.md), SHA-256:
`de344d3dd36e6d765bd49f604e7375eadf66556b810b36f1b09459def455e189`.

Corrections incorporated:

1. Holomorphic action, representation, affine group-law and compact-transporter hypotheses; linear versus affine conclusion; full quotient separation proof and exact lattice-kernel condition (P004a–P007a).
2. Riemann-surface branching hypotheses, completion of the pullback covering, and the meromorphic root corollary (P011–P011b, P025).
3. Named native geometric inputs G1–G4, their hypotheses and source statements (P019a, applied in P034–P035 and P049).
4. Equivariant/orbifold period-plane datum, marked rank-\(r\) cusp splitting and exact normalized period frame (P047).
5. Countable-fan gluing, finite-fan scope of Fulton, and the exact native diagonal and signs (P044a–P046, P054).
6. Separate FREE symplectic graph, meromorphic-section/divisor and compactness lemmas, followed by native substitutions (P016a–P017, P025a–P026, P030a–P031).
7. Named paper sections and exact closed-center receipt, distinguished from C3's open and annular outputs (scope note below).
8. Zero boundary class relative to the specified annular comparison, with its filled extension explicitly reserved for C5 (P059–P061a).
9. Wehler Release 2.392 and its \(H^0\) reference; corrected cusp display (P013, P022).

The source-audit clarifications concerning the real vector in a conjugation-stable subspace (P004) and the Runge exhaustion reference (P015) are also incorporated. **Rejected corrections: none.** Original labels P001–P061 are retained; added sublabels are P004a, P007a, P011a, P011b, P016a, P019a, P025a, P030a, P044a and P061a. The reviewed draft and review remain unchanged.

**Scope and project receipt — outside the mathematical proofs.** This construction supplies the native analytic period and open-quotient input for [S6-three-steps-V8.tex](~/S6-three-steps-V8.tex), “Structure and declared dependencies,” in particular “The lattice, monodromy, and conserved form,” “The unimodular cusp cap,” and “The completed center,” and contributes to its Analytic Center Realization interface. C3 proves existence of the datum in P047, the complex atlas on the literal native open center with holomorphic coarse-base projection, elliptic invariance used by C4, and the marked cusp data of P061 used by C5. **PeriodPlane is a proposed interface**, not an existing declaration in the inspected tree.

The full native program's closed-center receipt is `Center.Native.AnalyticRealization Center.Native.closedCenter`, whose fields are `[ChartedSpace (EuclideanSpace ℂ (Fin 3)) (closedCenter.Space 0)]` and `[IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (closedCenter.Space 0)]`; its structure is defined in [Center/Native/ClosedCenter.lean](~/hopf-complex-C3/Center/Native/ClosedCenter.lean:110). C3 alone does not prove that receipt. C5 must construct the filled corrected quotient and the relative filled comparison; C6 must assemble the closed atlas. Compatibility with a prescribed smooth structure on the closed center and a diffeomorphism to \(S^6\) are not fields of this endpoint. The existing legacy construction in `AnalyticRealization.lean` is not an input. Smooth compatibility on the **open** quotient is proved by P004–P007.

## Amendment 2026-10-23 (Stage-6 returns N03/N06/N07/N43)

Model: GPT-6 (Codex). Reasoning effort: xhigh.

Candidate amendment, awaiting independent Stage-2 and Stage-5 review. Previous canonical SHA-256: `dec79b6cafc76bf8cf7028dda07d2cac679c028ce14e81894f00633470bc0472`.

Changed proof paragraphs: **P009a** (new primitive-sector bridge, placed before its use in P010); **P010** (first proof sentence invokes that bridge); **P057** (finite dimension and continuity of the real inverse made explicit). All other proof paragraphs retain their exact bytes and labels. P004a already requires finite-dimensional Hausdorff second-countable complex manifolds and biholomorphic actions: local compactness follows from finite-dimensional charts, and each fixed group element acts continuously. Thus P005 requires all separation/local-compactness/action-continuity hypotheses of N03; no change to P004a/P005 is needed. P007a already requires a full lattice and the total affine action of P007 under P004a, including the base separation hypotheses; its textbook delta is nil. P003 already starts with a real space of dimension 2r. P025a already works on a Riemann surface, which P002 defines as connected, Hausdorff and second countable; the latent N20 binder repair changes no mathematics there. The elementary polynomial and quotient-map constructions in N06 remain in the finite-dimensional context already fixed by P003/P004a. No additional geometric input field is introduced.

# The native period plane of the (3,4,∞) center

Native data inspected at commit 032cf2bfbfd7bc825392007a28683ea2e5b26876.

**P001 — Conclusion and scope.** There exists a holomorphic family of complex two-planes \(P_z\subset\mathbb C^4\), for every \(z\in\mathbb H\), satisfying
\[
 P_z\cap\overline {P_z}=0,\qquad A_gP_z=P_{gz}.
\]
The family is Lagrangian for the native conserved alternating form, of Hermitian signature \((1,1)\). It is invariant under every elliptic stabilizer. At the positively oriented native cusp it satisfies the exact formula
\[
 P_z=\exp(s(z)N)\ker[C(q(z)),I_2],\quad
 s(z)=-\frac2{z-(1+\sqrt2)},\quad q=e^{2\pi i s},\quad N=\log M_0=M_0-I,
 \tag{1}
\]
where \(C\) is holomorphic on a disc including zero. This includes the integral lattice marking, the holomorphic unit corrections and a quantitative smallness estimate required for the toric construction. Relative to the specifically chosen annular comparison (38), the marked boundary map has integer defect zero and class \((0,0)\) in \(\Lambda/(I-M_0)\Lambda\cong\mathbb Z^2\), as explicitly proved in P056–P061. The actual affine deck transformations are holomorphic. Consequently the given smooth open center is a complex threefold with holomorphic projection to the coarse complex curve \(\mathbb H/\Gamma\simeq\mathbb C\). The assertion about the open center is unconditional on further analytic data. The filled extension and closed-center atlas are separate assertions, with the precise limits of C3 stated in P052–P053 and P061a.

**P002 — Conventions and provenance.** FREE means a theorem about general mathematical objects; CHARGED means substitution of the native matrices, marking or geometry. Riemann surfaces are connected Hausdorff second-countable complex curves; an open Riemann surface means a noncompact one. Products act on the rightmost argument first, vectors are columns, and complex conjugation is relative to the original real vector space. A period plane will mean the **kernel** of a complex period map; thus it is the \(-i\)-eigenspace of the resulting real complex structure. The letter \(\Pi\) denotes a period matrix, while \(P\) denotes its kernel. Paragraph numbers P001–P061, with the inserted lettered subparagraphs, are stable references for the decomposition. No theorem about the old analytic center is used. Research notes R01, R03 and R06 supplied suggestions and questions; all analytic existence arguments below are proved from the stated FREE facts and native data.[^provenance]

## Real period planes and affine descent

**P003 — FREE: the period domain.** Let \(E\) be a real vector space of dimension \(2r\). Put
\[
 \mathcal D(E)=\{P\in\operatorname {Gr}_r(E\otimes_\mathbb R\mathbb C):P\cap\bar P=0\}.
\]
This is open in the complex Grassmannian: in local frames the condition says that the determinant of the concatenated frames of \(P,\bar P\) is nonzero. For \(P\in\mathcal D(E)\), the restriction \(E\to E_\mathbb C/P\) of the quotient map is a real-linear isomorphism. Its kernel is \(E\cap P=0\), since a real vector in \(P\) belongs also to \(\bar P\); equal real dimensions give surjectivity. Pulling back multiplication by \(i\) defines \(J_P^2=-1\). Conversely the \(-i\)-eigenspace of any real \(J\) with \(J^2=-1\) belongs to \(\mathcal D(E)\), and these operations are inverse.

**P004 — FREE: holomorphic graph families.** Fix a real splitting \(E=U\oplus W\), with both summands of dimension \(r\), and bases in them. For a holomorphic matrix \(Z:S\to M_r(\mathbb C)\) on a complex manifold \(S\), set
\[
 \Pi_z=[Z(z),I_r],\qquad P_z=\{(u,-Z(z)u):u\in\mathbb C^r\}.
\]
These planes are holomorphic because the displayed spanning columns are a holomorphic graph frame. They belong to \(\mathcal D(E)\) exactly when \(\operatorname {Im}Z\) is invertible. Indeed, if \(P\cap\bar P\ne0\), this conjugation-stable subspace contains a nonzero real vector: the real and imaginary parts of any nonzero vector belong to it, and at least one is nonzero. Thus transversality is equivalent to injectivity of the real period map. A real vector \((u,w)\) is in the kernel exactly when \((\operatorname {Im}Z)u=0\) and \(w=-(\operatorname {Re}Z)u\). The inverse of the real period map is
\[
 u=(\operatorname {Im}Z)^{-1}\operatorname {Im}v,
 \qquad w=\operatorname {Re}v-(\operatorname {Re}Z)u. \tag{2}
\]
It depends smoothly on \(z,v\). Thus \((z,x)\mapsto(z,\Pi_zx)\) is a smooth diffeomorphism \(S\times E\to S\times\mathbb C^r\) over \(S\). Pullback of complex coordinates gives an integrable complex structure compatible with the original smooth structure. For each fixed real \(x\), the section \(z\mapsto(z,x)\) is holomorphic, since its image is \(z\mapsto(z,\Pi_zx)\). Thus this is the split complex structure in C2. A general holomorphic plane map is handled locally by graph frames; their quotient-frame changes are holomorphic matrices, so the local constructions agree.

**P004a — FREE conventions: holomorphic actions and proper discontinuity.** All complex manifolds here are finite dimensional, Hausdorff and second countable. All groups and index collections are sets. Discrete groups act by biholomorphisms on their complex bases, and every representation \(\rho:G\to\mathrm{GL}(E)\) is a group homomorphism. Proper discontinuity means that, for compact sets \(K,L\), the set \(\{g:gK\cap L\ne\varnothing\}\) is finite. The affine transformations in P006 form a group action: \(A_g\) is invertible, \(A_{gh}=A_gA_h\), and \(c_{gh}=A_gc_h+c_g\). Freeness, when used, is required for the action on the total space; the action on the base may have finite stabilizers.

**P005 — FREE: equivariant sections are not an existence theorem.** Under P004a, suppose a discrete group \(G\) acts freely and properly discontinuously by biholomorphisms on \(\widetilde S\), and let \(\rho:G\to\mathrm {GL}(E)\) be a group homomorphism. Write \(S=\widetilde S/G\). The bundle
\((\widetilde S\times E_\mathbb C)/G\to S\), with \((z,v)\mapsto(gz,\rho(g)v)\), is a flat holomorphic vector bundle. Pullback and descent give a bijection between its holomorphic sections and holomorphic maps \(v:\widetilde S\to E_\mathbb C\) satisfying \(v(gz)=\rho(g)v(z)\). The same assertion holds for its Grassmannian bundle. Proof: choose an evenly covered open set in \(S\); a chosen lift trivializes the bundle, and two lifts differ by the constant transition \(\rho(g)\). Holomorphicity and the asserted equations are exactly the compatibility conditions in these trivializations. With finite stabilizers the corresponding statement is about equivariant local charts, or orbifold bundles; a section must obey the stabilizer action. It is not generally an ordinary vector bundle on the coarse quotient. This correspondence supplies no section of an open period domain. In particular, triviality of a holomorphic vector bundle does not impose \(P\cap\bar P=0\).

**P006 — FREE: affine holomorphy.** Under P004a, suppose an affine group action on \(S\times E\) has the form
\[
 g(z,x)=(\alpha_gz,A_gx+c_g),
\]
where \(\alpha_g\) is biholomorphic and \(A_g,c_g\) are constant and real. Suppose \(P:S\to\mathcal D(E)\) is holomorphic and \(A_gP_z=P_{\alpha_gz}\). The linear part induces a holomorphic fibrewise complex-linear isomorphism of quotient bundles. The full transformation induces the holomorphic affine map (3). In local quotient frames the linear part is represented by a holomorphic invertible matrix \(R_g(z)\), and
\[
 \Pi_{\alpha_gz}A_g=R_g(z)\Pi_z.
\]
To verify holomorphy without a bundle theorem, choose fixed columns whose images under each period matrix form an invertible square block, shrink the open set, and solve for \(R_g\) by matrix inversion. The affine map in complex coordinates is
\[
 (z,v)\longmapsto
 (\alpha_gz,R_g(z)v+\Pi_{\alpha_gz}c_g).                 \tag{3}
\]
Every coefficient is holomorphic. The same argument for \(g^{-1}\) proves biholomorphy. In particular the C2 condition on translations is that their images in the holomorphic quotient bundle be holomorphic sections; constant real shifts satisfy it automatically. No additional Cousin equation is required for them.

**P007 — FREE: quotient and projection.** Under P004a, suppose the affine action of P006 on \(S\times E\) is free and properly discontinuous. Its quotient is a complex manifold with the given quotient smooth structure. Here are the neighborhood and separation arguments. Choose a relatively compact neighborhood of a point upstairs. Only finitely many translates can return to its closure. For each nonidentity element in this finite set, freeness gives two distinct points, and the Hausdorff property gives disjoint neighborhoods of them. Shrinking the original neighborhood and its inverse image under that element eliminates this return. Intersecting the finitely many resulting neighborhoods gives an open neighborhood disjoint from all its nonidentity translates. The quotient map is a homeomorphism on it. Transport its complex charts to the quotient. On an overlap, after shrinking around any one point, the two lifts differ by one group element, so (3) makes the transition holomorphic.

For points in distinct orbits, choose relatively compact neighborhoods of both. There are only finitely many group elements that could carry the first neighborhood into the second. For each such element the two center points remain distinct, so shrink both neighborhoods to exclude that intersection. Their quotient images are disjoint open neighborhoods. Thus the quotient is Hausdorff. The quotient map is open, so images of a countable base form a countable base downstairs. These arguments verify all manifold separation and countability requirements. The smooth charts agree with the original quotient smooth charts by P004. If a holomorphic invariant map \(h:S\to B\) is given, its pullback along each quotient chart is holomorphic, so it descends holomorphically.

**P007a — FREE: fibres require the exact translation kernel.** For the assertion about fibres, assume an exact sequence
\[
 1\longrightarrow\Lambda\longrightarrow\widetilde G
       \longrightarrow G\longrightarrow1,
\]
where \(\Lambda\subset E\) is a full lattice acting by translations and is exactly the kernel of the action on the base. Assume the total affine action is as in P007. Over the orbit of \(z\in S\), the fibre is \(E/\Lambda\), with the complex structure induced by \(P_z\), further divided by the stabilizer \(G_z\). To see this, choose the representative \(z\) of the base orbit. Every point over that orbit has a representative over \(z\). Two representatives over \(z\) are equivalent precisely by an element lying above \(G_z\); quotienting first by its kernel gives the assertion. The lattice quotient is a compact complex torus: the real period isomorphism takes a compact lattice parallelepiped to a compact set surjecting onto it. When \(G_z=1\), this is the entire fibre. When \(G_z\) is finite, its residual action is holomorphic and free. Indeed, a fixed point modulo \(\Lambda\) would let a lattice translation cancel a chosen lift and produce a fixed point of a nonidentity element upstairs, contrary to freeness. Thus that fibre is a further free finite quotient, not necessarily a torus. The mere inclusion of a full translation lattice would not justify this description.

## The analytic FREE facts, with proofs in the form needed here

**P008 — FREE: Riemann mapping.** A nonempty simply connected proper domain \(D\subset\mathbb C\), with \(z_*\in D\), has a biholomorphism \(f:D\to\mathbb D\), uniquely determined by \(f(z_*)=0\) and \(f'(z_*)>0\). Here and below a positive derivative means positive real derivative in the given planar coordinate. The classical proof uses only Cauchy's theorem, the maximum principle and compactness of bounded holomorphic families. Briefly, an omitted point \(a\) gives a holomorphic branch of \(\sqrt{z-a}\). Its image and its negative are disjoint. A disc contained in the negative image is therefore omitted by the image; inversion about its center gives a bounded injective holomorphic map. Rescaling and a disc automorphism provide an injective \(D\to\mathbb D\) taking \(z_*\) to zero. Maximize \(|f'(z_*)|\) over all such maps. Cauchy estimates give equicontinuity on compact subsets; an exhaustion and Arzelà–Ascoli give a locally uniform maximizing limit. Cauchy's integral formula gives convergence of derivatives, so the limit is nonconstant. It is injective: if a nonconstant limit identified two points, the argument principle on small disjoint discs around them, applied to the approximating maps minus the value at one point, would contradict injectivity. The maximum principle puts its image in \(\mathbb D\).

If it omitted \(b\in\mathbb D\), necessarily \(b\ne0\), first apply the disc automorphism taking \(b\) to zero, then take a holomorphic square root, then apply a disc automorphism taking the new value at \(z_*\) to zero. This is again injective and its derivative modulus is multiplied by
\((1+|b|)/(2\sqrt{|b|})>1\), a contradiction. The extremal map is onto. Schwarz's lemma applied to two normalized maps proves uniqueness. A branch of the logarithm used here is obtained by integrating \(f'/f\) on a simply connected domain; Cauchy's theorem gives path independence, and exponentiation recovers the function after one constant adjustment. Source: Ahlfors, *Complex Analysis*, third edition, Chapter 6, §1.1; Rudin, *Real and Complex Analysis*, third edition, Theorem 14.8. [Ahlfors, book text](https://www.matem.unam.mx/~hector/%5BLars_Ahlfors%5D_Complex_Analysis_%28Third_Edition%29.pdf).

**P009 — FREE: conformal extension in a straightened boundary coordinate.** Let \(f:D\to\mathbb D\) be a biholomorphism, and let \(\psi\) map an upper half-disc holomorphically into \(D\), continuously to the closed half-disc in a Hausdorff compactification of \(D\), sending its real diameter outside \(D\). Suppose \(\psi\) is a boundary coordinate on that half-disc. Then \(f\circ\psi\) extends holomorphically across the diameter, takes it to the unit circle, and has nonzero derivative there.

Here are the steps sometimes suppressed in this statement. As \(w\) tends to a diameter point, \(|f(\psi(w))|\to1\). Otherwise a sequence lies in a closed smaller disc; compactness and continuity of \(f^{-1}\) would give a limit in \(D\), contradicting the boundary value of \(\psi\). On a smaller half-disc the composed function has no zeros. Its logarithmic modulus is harmonic and extends continuously by zero on the diameter. Odd reflection gives a harmonic function on a smaller full disc: solve the disc Dirichlet problem using the Poisson integral of the odd boundary values, and apply the maximum principle on its upper half to identify it with the original function. A harmonic conjugate on the disc then extends the logarithm, up to an imaginary constant; exponentiation extends \(f\circ\psi\). Reflecting a value gives the formula \(F(w)=1/\overline{F(\bar w)}\). If the derivative vanished, a local Möbius map taking the image circle to the real line would give a leading term \(a(w-w_0)^k\), \(k\ge2\), whose imaginary part changes sign as the angle runs from \(0\) to \(\pi\). This contradicts the one-sided image. Thus \(k=1\). This proof also applies at an ideal endpoint when \(\psi\) is a logarithmic strip coordinate. The Poisson integral and reflection principle are the classical results in Ahlfors, Chapter 4, §§6.3–6.5; the boundary application is Chapter 6, §§1.2–1.4.

**P009a — FREE: primitive corners from reflection non-overlap.** Here is the geometric bridge to P010. Let \(C\) be a nonempty open chamber in the upper half-plane whose closure in its one-point compactification is a closed disc, with \(C\) corresponding exactly to the open disc. Let \(r_0,r_1,r_2\) be involutive anti-Möbius automorphisms given by real matrices of negative determinant. Suppose the boundary of \(C\) is its closure intersected with their fixed loci; the first two loci meet that closure only at \(p_1\), the last two only at \(p_2\ne p_1\), and the first and last have no common point in the closure. A faithfully acting group contains \(g_1=r_0r_1\), \(g_2=r_1r_2\) of exact orders \(m,n\ge2\). Assume that two points of the closed chamber in the same group orbit are equal, and that a closed-chamber point is orbit-equivalent to the reflection by \(r_1\) of another precisely when the two points are equal and on the boundary. Then near \(p_1\) the chamber is a sector of angle exactly \(\pi/m\), and near \(p_2\) one of angle \(\pi/n\), in holomorphic Möbius coordinates centered there. The respective incident reflection loci become the lines containing the two bounding rays. No corner-angle hypothesis is added.

Proof. An involutive anti-Möbius automorphism of the upper half-plane is reflection in a hyperbolic geodesic. This elementary assertion can be seen without a classification theorem: for the real matrix \(A=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), involutivity gives \(A^2\) scalar; since \(\det A<0\), its eigenvalues are distinct real numbers of opposite signs, and their sum is zero. Its two distinct real projective eigenlines are the boundary fixed points. A real Möbius change taking them to \(0,\infty\) conjugates the involution to \(z\mapsto-\bar z\); the fixed locus is the imaginary axis. Transforming back gives a vertical line or a semicircle perpendicular to the real axis. Each such geodesic separates the half-plane into two geodesically convex open sides.

The disc-interior hypothesis makes \(C\) connected. No point of \(C\) lies on any of the three fixed loci. For \(r_1\) this follows at once from the cross-chamber orbit condition with the same point in both slots. If \(r_0z=z\), then \(g_1r_1z=z\); if \(r_2z=z\), then \(g_2z=r_1z\). The same cross-chamber condition again puts \(z\) on the boundary, contrary to openness. Hence \(C\) lies in one component \(D\) of the complement of the three loci. Its relative boundary in \(D\) is empty by the recorded boundary equality. Thus it is both open and closed in connected \(D\), and nonempty, so \(C=D\). More explicitly each component is the intersection of one chosen side of each geodesic: that intersection is geodesically convex and hence connected. This also proves that the chamber cannot make several local sectors or select a reflex sector.

At \(p=p_1\), the third locus misses \(p\): otherwise the forbidden first/third intersection would occur. The first two loci are distinct, since equal reflection geodesics give equal reflections, their product acts trivially, and faithfulness would give \(g_1=1\), contrary to its order. Shrink a neighborhood to miss the third locus. The component description now says that the chamber there is exactly one of the four sectors cut by the two incident geodesics, and its closure is the corresponding closed sector. The map
\[
 w=u\frac{z-p}{z-\bar p},\qquad |u|=1,
\]
takes the half-plane biholomorphically onto the unit disc, sends \(p\) to zero and those geodesics to diameters. Rotate by \(u\) so that the chosen sector is \(0<\arg w<\alpha\), with \(0<\alpha<\pi\). A sufficiently small disc \(|w|<\varepsilon<1\) misses the third locus. The two reflections are then \(w\mapsto\bar w\) and \(w\mapsto e^{2i\alpha}\bar w\), in one order or the other. Their product is rotation by \(\pm2\alpha\). Exact order \(m\) implies \(m\alpha=k\pi\) for an integer \(k\ge1\); in particular \(\alpha\ge\pi/m\).

For the reverse inequality consider, inside this invariant small disc, the \(2m\) images of the open sector under \(g_1^j\) and \(g_1^jr_1\), \(0\le j<m\). These are the dihedral transformations of the two incident reflections and are distinct. Two rotational images cannot intersect: such an intersection would identify two chamber points in one group orbit, so they would be equal; a nonidentity rotation fixes only zero, which is outside the open sector. The same reasoning works for two reflected images after conjugating rotations by \(r_1\). An intersection between a rotational and a reflected image contradicts the cross-chamber orbit condition, because both preimages lie in the open chamber. Their intersections with any small centered circle are therefore \(2m\) pairwise disjoint open arcs, each of angular length \(\alpha\). Adding their lengths gives \(2m\alpha\le2\pi\). Consequently \(\alpha=\pi/m\). At \(p_2\) the identical argument uses \(r_1,r_2,g_2,n\); the excluded third locus is now that of \(r_0\), and the same reflection \(r_1\) is available for the cross-chamber test. The global covering and proper-discontinuity assumptions are needed later to identify the quotient, but not for this local angle conclusion. Finally \(w\mapsto w^m\), respectively \(w^n\), maps the primitive sector bijectively onto an upper half-disc, its two bounding rays onto the real diameter. Its inverse is the corresponding branch of the root on that half-disc. This is exactly the boundary coordinate required in P009; on the double its local order is \(m\), respectively \(n\).

**P009b — FREE: compactifying a closed half-strip.** Let \(C\) be an open subset of the upper half-plane \(H\), and write \(A=\overline C\), with closure taken in \(H\). Suppose that a topological embedding \(\Phi:A\to\mathbb C\) has image
\[
 S=\{u+iv:0\le u\le\pi,\ 0\le v\},
\]
and that \(\Phi(z)\) satisfies all three inequalities strictly if and only if \(z\in C\). Then the closure \(K\) of \(C\) in the one-point compactification \(H^*=H\cup\{\infty\}\) is homeomorphic to the closed unit disc, by a homeomorphism taking exactly \(C\) to its open interior. No reflection, group action or angle is required. No separate properness assumption is required either.

Proof. By the definition of embedding, \(\Phi\) is a homeomorphism from \(A\) onto \(S\). For every \(M\ge0\), the inverse image of the compact rectangle \([0,\pi]\times[0,M]\) is compact in \(A\). Outside that inverse image the imaginary part of \(\Phi\) exceeds \(M\). Thus this imaginary part tends to \(+\infty\) along the filter of complements of compact subsets of \(A\). This proves the sometimes separately assumed properness condition. The set \(A\) is not compact: otherwise its continuous image would be compact, while the imaginary parts on \(S\) are unbounded.

The finite part of \(K\) is precisely \(A\). Indeed, \(H\) is open in \(H^*\), so closure restricted to \(H\) is its ordinary closure. Also \(\infty\in K\). If not, the compact set \(K\), closed in the compact Hausdorff space \(H^*\), would be a compact subset of \(H\) equal to \(A\), contradicting the preceding paragraph. These compactness and separation facts hold because the upper half-plane is locally compact Hausdorff. Hence \(K=A\cup\{\infty\}\), with the subspace topology. The inclusion of \(A\) is an embedding with one-point complement.

Use the following bounded coordinate on the half-strip:
\[
 F(u+iv)=\frac{u}{\pi(1+v)}+\frac{i}{1+v}.
\]
Its image is the triangle
\[
 \Delta=\{x+iy:0\le x\le y\le1\}
\]
minus its vertex \(0\). To verify this, \(y=1/(1+v)\) lies in \((0,1]\), and \(0\le x\le y\). Conversely a nonzero point of \(\Delta\) has \(y>0\), because \(y=0\) would force \(x=0\). Its inverse coordinates are \(u=\pi x/y\) and \(v=1/y-1\), which satisfy the half-strip inequalities. Substitution in either order gives the identity. All denominators are positive on their stated domains, so both maps are continuous. In particular \(F\Phi\) embeds \(A\) onto \(\Delta\setminus\{0\}\).

For completeness, the one-point compactification principle used here is elementary. If \(j:A\to B\) embeds a space into a compact Hausdorff space with complement \(\{b\}\), extend it by \(\infty\mapsto b\). For a neighborhood of \(b\), choose an open neighborhood inside it; its closed complement is compact and contained in \(j(A)\). Its inverse image is compact in \(A\), proving continuity at infinity. Conversely a compact subset of \(A\) has compact, hence closed, image in \(B\), so its complement is a neighborhood of \(b\). Together with the embedding property on \(A\), these two observations show that the extension and its inverse are continuous. Apply this principle to \(A\hookrightarrow K\) and \(F\Phi:A\to\Delta\). The triangle is compact because it is closed and bounded in \(\mathbb R^2\). We obtain a homeomorphism \(K\to\Delta\), agreeing with \(F\Phi\) on \(A\) and taking infinity to \(0\).

The interior of \(\Delta\) is \(0<x<y<1\). Strict inequalities give an open subset. If any bounding equality holds, arbitrarily small perturbations cross the corresponding supporting line, so that point is not interior. The triangle is convex and has interior point \(a=1/4+i/2\). Here is an explicit disc homeomorphism, to avoid assuming a boundary-extension theorem. For a unit vector \(d=(d_x,d_y)\), set
\[
 q(d)=\max\{0,-4d_x,4(d_x-d_y),2d_y\},\qquad \rho(d)=q(d)^{-1}.
\]
At least one of the last three entries is positive: if all were nonpositive, then \(d_x\ge0\), \(d_x\le d_y\) and \(d_y\le0\), contradicting \(|d|=1\). Therefore \(\rho\) is positive and continuous on the unit circle. Substitution into the three affine inequalities shows that the ray \(a+td\), \(t\ge0\), belongs to \(\Delta\) exactly for \(0\le t\le\rho(d)\), and belongs to its interior exactly when \(0\le t<\rho(d)\). Send \(a\) to zero and \(a+td\), \(t>0\), to \((t/\rho(d))d\). Its inverse sends \(sd\), \(0<s\le1\), to \(a+s\rho(d)d\), and zero to \(a\). The continuous positive function \(\rho\) has positive minimum and finite maximum on the circle. These bounds prove continuity of both formulas at their centers; away from the centers continuity follows from their formulas. They give the required homeomorphism from \(\Delta\) to the closed disc, taking its interior exactly to the open disc. Equivalently one may use the radial gauge homeomorphism between bounded convex bodies with nonempty interiors; the displayed calculation proves precisely its triangle instance.

Finally, for finite points the three strict inequalities \(0<x<y<1\) are equivalent under \(F\) to \(0<u<\pi\) and \(v>0\), hence to membership in \(C\) by hypothesis. Infinity maps to the boundary vertex \(0\) of \(\Delta\). Composing the two homeomorphisms proves the assertion, including its exact interior statement.


**P010 — FREE: a marked triangle quotient.** Let a geodesic triangle have angles \(\pi/m,\pi/n,0\), with integers \(m,n\ge2\), \(1/m+1/n<1\). Suppose its reflected copies tile a half-plane, with the usual side reflections, and let \(G\) be the orientation-preserving subgroup. The compactified coarse quotient is a Riemann sphere. There is a unique biholomorphic coordinate on it taking the vertices of orders \(m,n\) and the cusp to \(0,1,\infty\). Its lift to the half-plane has local orders \(m,n\) at those vertices and a simple pole in a primitive positive cusp coordinate. In particular the uncompactified coarse quotient is \(\mathbb C\). This is a statement about the coarse curve, not an isomorphism from an orbifold with stabilizers to an orbifold without them.

Proof: when the triangle is specified by the reflection, closed-disc and orbit non-overlap data of P009a, that paragraph first supplies its primitive finite corner angles and its two boundary rays. The triangle interior is simply connected and proper, so P008 gives a disc map. A Möbius coordinate taking a finite vertex to zero turns its two geodesics into radial intervals; raising to the \(m\)-th or \(n\)-th power straightens the corner. At the cusp a Möbius coordinate turns the adjacent sides into a strip \(a<\operatorname {Re}t<a+d\); the coordinate \(\exp(\pi i(t-a)/d)\) straightens its end to a half-disc. P009 extends the disc map with nonzero derivative in each of these coordinates. At an ordinary side use an ordinary analytic boundary coordinate. These extensions agree where they overlap by the identity theorem. Distinct boundary points have distinct images: otherwise their nonzero-derivative extensions send disjoint interior neighborhoods onto intersecting one-sided neighborhoods of the same circle point, contradicting injectivity. Compactness of the closed triangle in the sphere gives a continuous bijection of its closure with the closed disc; surjectivity also follows by approaching each circle point through the disc. Normalize the three boundary values by a disc-to-half-plane Möbius map. Double across the boundary. The reflected maps give a biholomorphism of the doubled triangle with the sphere, holomorphic in the power coordinates and exponential cusp coordinate just specified. The tiling identifies this double with the coarse quotient. The nonzero derivatives give precisely the asserted orders. Uniqueness follows because a sphere automorphism fixing three points is the identity. This proves the analytic triangle statement from P008–P009; it assumes only the geometric tiling, which is already native data in the present application.

**P011c — FREE: the étalé space of locally admissible functions.** Let \(X\) be a topological space, \(W\) a set, and let \(S(U,\varphi)\) be a predicate on subsets \(U\subset X\) and functions \(\varphi:X\to W\). Suppose it is stable under restriction: \(V\subset U\) and \(S(U,\varphi)\) imply \(S(V,\varphi)\). No topology or separation assumption on \(W\) is needed. Two functions have the same germ at \(x\) if they agree on a neighborhood of \(x\). Let \(E_x\) consist of the germs represented by a function satisfying \(S(U,\varphi)\) on some open neighborhood \(U\) of \(x\), and let \(E\) be the disjoint union of the \(E_x\). Set \(\pi(x,g)=x\). Evaluation sends \((x,[\varphi]_x)\) to \(\varphi(x)\); it is well defined since a neighborhood of \(x\) contains \(x\).

For every open \(U\) and admissible \(\varphi\), put \(B(U,\varphi)=\{(x,[\varphi]_x):x\in U\}\). Give \(E\) the topology generated by these sets. They cover \(E\). If a germ belongs to two such sets, its representatives agree on a neighborhood of its base point; intersect an open such neighborhood with the two domains. Restriction stability makes the resulting basic set admissible and contained in both original sets. Thus these sets form a basis. In particular different germs are kept as different points even when their values agree; separation of the entire space is a further conclusion when the local branch condition below holds and the base is Hausdorff.

The section \(s_{U,\varphi}:U\to E\), \(x\mapsto(x,[\varphi]_x)\), is continuous. To check this on a generating set \(B(V,\psi)\), its inverse image is the intersection of \(U\) with \(V\) and the locus where the two germs agree. That equality locus is open: an equality on a neighborhood of one point holds as a germ equality at every point of a smaller open neighborhood. This proves continuity. Also \(\pi s_{U,\varphi}\) is the identity, and \(s_{U,\varphi}\pi\) is the identity on \(B(U,\varphi)\), because equality of the base points and of their germ representatives is equality in the disjoint union. The projection is injective on each such basic set.

The projection is continuous: for an open \(O\subset X\), every germ over \(O\) has a representative on an open \(U\); restriction to \(U\cap O\) gives a basic neighborhood inside \(\pi^{-1}(O)\). The projection is also open. For an open \(A\subset E\) and a germ \(e\in A\), choose a representing section through \(e\). The inverse image of \(A\) under this section is open in its open domain, hence open in \(X\); it contains \(\pi(e)\) and is contained in \(\pi(A)\). Taking the union over all \(e\in A\) proves openness. The inverse identities now make \(B(U,\varphi)\to U\) a homeomorphism. Thus \(\pi\) is a local homeomorphism. None of these conclusions asserts that evaluation is continuous for an arbitrary predicate.

Here is the precise additional condition giving evenly covered neighborhoods. Let \(x\in V\) with \(V\) open, and let \((\varphi_i)_{i\in I}\) be a family indexed by a nonempty set, each satisfying \(S(V,\varphi_i)\). Suppose that at every \(y\in V\) each admissible germ is represented by some \(\varphi_i\), and equality of the germs of \(\varphi_i\) and \(\varphi_j\) at \(y\) forces \(i=j\). Then \(\pi^{-1}(V)\) is the disjoint union of the open sets \(B(V,\varphi_i)\), each mapping homeomorphically onto \(V\). Coverage and disjointness are exactly the two assumptions. The map from \(V\times I\), with \(I\) discrete, sending \((y,i)\) to \((y,[\varphi_i]_y)\) is a homeomorphism: each slice is one of the just-proved homeomorphisms, and both spaces have the disjoint-union topology on their open slices. At \(x\) the index set is bijective to the actual fibre by the same existence and uniqueness assumptions, so one may use the fibre itself as the discrete index. There is no finiteness condition on \(I\). If every base point has such a neighborhood, the projection is a surjective covering. If the base is Hausdorff, so is \(E\): points with distinct projections are separated by inverse images of disjoint base neighborhoods, and distinct points over one base point lie in disjoint sheets of an evenly covered neighborhood.

**P011 — FREE: continuation through finite branching.** Let \(X,Y,B\) be Riemann surfaces, with \(X\) connected and simply connected. Let \(p:Y\to B\) be a holomorphic branched covering: off a closed discrete subset \(\Sigma\subset B\) it is a covering, and over sufficiently small discs about points of \(\Sigma\), each component is a disc on which the map has the coordinate form \(v\mapsto v^r\). The number of components, and the covering degree, need not be finite. Let \(f:X\to B\) be holomorphic and \(D=f^{-1}(\Sigma)\) closed and discrete. Choose \(x_*\notin D\) and \(y_*\in p^{-1}(f(x_*))\). Suppose, for each \(x\in D\), that every ramification index above \(f(x)\) divides the local multiplicity of \(f\) at \(x\). Then there is a unique holomorphic lift \(\widetilde f:X\to Y\) with \(p\widetilde f=f\) and \(\widetilde f(x_*)=y_*\).

**P011a — FREE proof: complete the pullback covering.** Use P011c with admissible functions the holomorphic local maps \(\varphi:U\to Y\) satisfying \(p\varphi=f\) on \(U\). Holomorphy and that equality restrict to every smaller domain. The fibre consists of germs of such lifts, the projection is their base point, and evaluation is their value. Local maps on a nonempty domain can be extended as set maps outside it by any value they already take; the germ construction is independent of that extension. Over \(X\setminus D\), inverse branches of the given covering identify this germ space with the ordinary pullback covering. Near \(x\in D\), write \(f\) in a target coordinate as \(w^m u(w)\), where \(u\) is nonvanishing. Shrink to a disc, take a logarithm of \(u\), and choose its \(r\) roots. For a component of ramification index \(r\mid m\), the \(r\) functions
\[
 w\longmapsto w^{m/r}u(w)^{1/r}
\]
give all its local lift branches. Keep these branches as distinct sheets, including at \(w=0\), where their values in \(Y\) may coincide. These branches satisfy the classification hypotheses of P011c on a full sufficiently small disc. To verify this, a lift germ is represented on a small connected neighborhood mapping into one sheet disc, since the sheet domains are open and disjoint. In its power coordinate its representative \(v\) satisfies \(v^r=w^m u(w)\). Away from the center the ratio to the displayed nonzero branch is an \(r\)-th root of unity, hence is constant on a sufficiently small connected neighborhood avoiding zero. At the center use a punctured disc, which is connected; continuity extends the resulting equality to its center. Thus the germ is one of the displayed branches. Branches from different sheet discs cannot have the same germ, since their values lie in disjoint sets. Within one sheet disc different roots of unity give different germs, including at the center: every neighborhood contains a nonzero point where the common factor is nonzero. If sheet radii vary, restrict first so that the target coordinate lies in the common target disc; the relation \(\rho_i^{r_i}=R\) then puts every branch in its corresponding sheet disc. No minimum of infinitely many sheet radii is taken. P011c now gives the unbranched covering, even with infinitely many sheets and infinitely many branch points. A covering of the Hausdorff base is Hausdorff by the separation argument there. Its sheet charts are copies of the base charts; their transitions are restrictions of base transitions, giving a complex atlas for which the projection and the displayed evaluation branches are holomorphic.

Ordinary path lifting and homotopy lifting make the component containing the specified initial sheet a single sheet over \(X\): lift a path from \(x_*\) to a point, and use a homotopy between two such paths to obtain the same endpoint, since \(X\) is simply connected. The resulting section, followed by evaluation in \(Y\), is holomorphic by the local formulas and gives \(\widetilde f\). Uniqueness holds off \(D\) by covering uniqueness and on \(D\) by continuity. This is the monodromy argument of Ahlfors, Chapter 8, §§1.4–1.7, applied after resolving the local branching. It does not cut discs out of a possibly nontransverse null-homotopy.

**P011b — FREE: roots with prescribed orders.** Let \(X\) be a simply connected Riemann surface and let \(f\) be a nonzero meromorphic function, with every zero and pole order divisible by a positive integer \(r\). Then \(f\) has a meromorphic \(r\)-th root, unique up to a constant \(r\)-th root of unity. Its orders are the orders of \(f\) divided by \(r\); in particular the root is holomorphic if \(f\) has no poles. Proof: off the zeros and poles, pull back the covering \(v\mapsto v^r\) of \(\mathbb C^*\). At each omitted point write \(f=w^m u(w)\), now allowing negative \(m\). Apply P011c with admissible functions the meromorphic local functions \(\varphi\) satisfying \(\varphi^r=f\). Both conditions restrict to smaller sets. The branches \(w^{m/r}u(w)^{1/r}\), multiplied by the \(r\)-th roots of unity, satisfy its existence and uniqueness conditions: on a punctured coordinate disc divide any root by the displayed nonzero meromorphic branch; the quotient takes values in the finite root-of-unity set and is constant there. Equality of meromorphic germs extends across the center, also when the order is negative. Distinct constants give distinct germs because every punctured neighborhood contains a point where the branch is finite and nonzero. Thus the same germ-space theorem extends the covering and its evaluation is meromorphic in every local sheet. At poles, evaluation is understood in the meromorphic normal-form convention; it is not asserted to be continuous as a complex-valued map. Simple connectedness supplies a global branch. The ratio of two roots takes values in the finite set of \(r\)-th roots of unity on a connected punctured surface, so it is constant; local continuation gives equality everywhere.

**P012 — FREE: finite cyclic descent and affine averaging.** Let a cyclic group of order \(m\) act on a disc by \(w\mapsto\zeta_m w\), and on a holomorphic line bundle over it. If its action on the fibre at zero is \(\zeta_m^r\), \(0\le r<m\), an equivariant local frame makes the multiplier constant. Indeed, for the action \(T\) on sections, average a frame \(e\) as \(m^{-1}\sum_{k=0}^{m-1}\zeta_m^{-rk}T^ke\). At zero this has value \(e(0)\), so it is nonvanishing after shrinking; shifting the index shows its required eigencharacter. In this frame equivariant functions are exactly
\[
 w^r F(w^m),\qquad F\text{ holomorphic}.
\]
This follows coefficient by coefficient from a convergent power series. The sheaf of equivariant sections on the coarse disc is therefore locally free of rank one, even when its upstairs generator vanishes at zero. For a holomorphic affine line bundle with a finite cyclic action, the average of the translates of any local section is an invariant holomorphic section. Affine combinations with coefficients summing to one are defined without choosing an origin, and affine transformations preserve them. Consequently such affine sections exist locally at a finite stabilizer. Differences of affine sections are sections of the associated linear bundle.

**P013 — FREE: the additive Cousin theorem actually needed.** Let \(L_k=\mathcal O_{\mathbb P^1}(k\infty)\), meaning meromorphic functions allowed a pole of order at most \(k\) at infinity when \(k\ge0\), with the usual divisor-sheaf convention for negative \(k\). Every holomorphic affine-line torsor with difference sheaf \(L_k\) has a global holomorphic section if \(k\ge-1\). Its sections form an affine space under \(H^0(L_k)\); in particular they are unique for \(k=-1\) and differ by constants for \(k=0\). Here a torsor means locally nonempty affine sections whose differences lie in the stated line sheaf. Equivalently every Čech one-cocycle in \(L_k\) is a coboundary. These are the relevant cases of
\[
 h^0(\mathcal O(k))=\max(k+1,0),\qquad
 h^1(\mathcal O(k))=\max(-k-1,0).
\]
Only \(k=-1,0\) are used below. Source for the full formula: Wehler, *Riemann Surfaces*, Release 2.392, Proposition 6.17 and Theorem 6.18, and Example 2.11 for the formula for \(H^0\). [Author's text](https://www.math.lmu.de/~wehler/20190530_RiemannSurfacesScript.pdf).

**P014 — FREE: classical Cousin proof with the normalization retained.** Here is a proof of P013 for every \(k\ge-1\), sufficient without a general coherent-sheaf vanishing theorem. Choose local affine sections and a smooth partition of unity on the sphere. Their affine average is a global smooth section \(s\). Choose a local holomorphic section \(s_\infty\) on a neighborhood of infinity; a cutoff changes \(s\) to equal \(s_\infty\) on a smaller neighborhood. In a holomorphic local trivialization, \(\bar\partial s\) is independent of the chosen affine origin, so it is a smooth \(L_k\)-valued \((0,1)\)-form. On the finite chart \(z\in\mathbb C\), use the meromorphic function \(1\) as frame of \(L_k\). The resulting coefficient is \(a(z)d\bar z\), with \(a\) smooth and compactly supported. Set
\[
 u(z)=\frac1\pi\int_{\mathbb C}\frac{a(\zeta)}{z-\zeta}\,dA(\zeta).
\]
The Cauchy–Green formula gives \(\bar\partial u=a\). To recall its justification, \(1/(\pi z)\) is locally integrable and its distributional \(\bar\partial\) is the point mass at zero: integrate on the complement of a disc of radius \(\varepsilon\), use Stokes, and let \(\varepsilon\downarrow0\); the boundary integral tends to the test function's value at zero. Convolving with the smooth compactly supported \(a\) gives the asserted smooth solution. Smoothness follows by shifting derivatives onto \(a\) locally, with a cutoff; the remaining integral has no singularity.

Outside the support, expansion of \(1/(z-\zeta)\) as a geometric series gives a normally convergent expansion \(u(z)=\sum_{j\ge0}c_jz^{-j-1}\). Thus \(u(z)=O(z^{-1})\). In the coordinate \(\xi=1/z\), a frame of \(L_k\) is \(\xi^{-k}\), so the coefficient of \(u\) in that frame is \(\xi^ku(1/\xi)\), holomorphic at zero for \(k\ge-1\). Hence \(u\) is a global smooth section of \(L_k\), holomorphic near infinity. Subtracting it from \(s\) gives the desired holomorphic affine section. A global section of \(L_k\) is an entire function growing at most like \(|z|^k\) at infinity; Cauchy's estimates make it a polynomial of degree at most \(k\) for \(k\ge0\), and Liouville makes it zero for \(k=-1\). This proves existence and the freedom claimed in P013, with no assumption hidden in a cohomology symbol.

**P015 — FREE: the sphere problem reduces to the plane with an exterior chart.** The analytic existence theorem needed here is precisely the sphere torsor theorem P013, proved in P014. Its finite-coordinate formulation uses an open cover \((U_i)\) of all of \(\mathbb C\), a distinguished index \(i_0\), and \(R>0\) such that \(\{z:|z|\ge R\}\subset U_{i_0}\). For holomorphic functions \(h_{ij}\) on overlaps satisfying \(h_{ij}+h_{j\ell}=h_{i\ell}\), the normalized construction of P014 gives holomorphic \(f_i\) with \(f_i-f_j=h_{ij}\) and \(f_{i_0}(z)=g(1/z)\) for \(|z|>R\), where \(g\) is holomorphic for \(|\xi|<R^{-1}\) and \(g(0)=0\). The vanishing follows from the expansion of the compactly supported Cauchy–Green correction, since the preliminary local potential is chosen to vanish in the distinguished chart outside the ball. Writing \(g(\xi)=\xi\widetilde g(\xi)\), with \(\widetilde g\) holomorphic by its power series, gives the alternative normalization \(f_{i_0}(z)=z^{-1}\widetilde g(1/z)\). The exterior-chart hypothesis is part of this formulation; planarity of a proper open subset alone does not provide it.

Here are the cover and gluing details for an affine torsor with difference line identified with \(L_k\), \(k\ge-1\). Keep the given index set and open cover \((V_i)\), and restrict every \(V_i\) to the finite chart to obtain a cover \((U_i)\) of \(\mathbb C\). Choose an existing index \(i_0\) with \(\infty\in V_{i_0}\). The complement of \(V_{i_0}\) is compact and avoids infinity, so its finite-coordinate image is bounded; choose \(R>0\) large enough that \(\{|z|\ge R\}\subset U_{i_0}\). No refinement or additional member is needed. Write the affine transition law as \(q_i=\ell_{ij}q_j+t_{ij}\), and let \(e_{f,i}\) be the nowhere-zero coefficient of the given line identification in the finite frame. The identity \(e_{f,i}\ell_{ij}=e_{f,j}\) converts the affine cocycle into the scalar cocycle \(h_{ij}=e_{f,i}t_{ij}\). Apply the scalar theorem to obtain holomorphic \(f_i\) with \(f_i-f_j=h_{ij}\) and \(f_{i_0}(z)=z^{-1}\widetilde g(1/z)\). Set \(q_i=f_i/e_{f,i}\); the displayed identities give exactly the original affine transition law. In the infinity coordinate, its distinguished coefficient becomes \(\xi^{k+1}\widetilde g(\xi)/e_{\infty,i_0}(\xi)\). This extends holomorphically through zero because \(k+1\ge0\) and \(e_{\infty,i_0}\) is a holomorphic unit. The affine transition laws then extend each coefficient on every original chart meeting infinity; agreement on the punctured overlaps proves gluing on the original cover, with the original index set.

For completeness, differences of two such global affine sections are sections of \(L_k\). Their finite coefficient is entire, and its infinity-frame coefficient is holomorphic at zero. For \(k\ge0\) this bounds the finite coefficient by a constant times \(1+|z|^k\); Cauchy's estimates on circles of arbitrarily large radius kill every derivative of order exceeding \(k\), so it is a polynomial of degree at most \(k\). For \(k=-1\) it tends to zero at infinity, so the cocompact-limit form of Liouville’s theorem (`Differentiable.apply_eq_of_tendsto_cocompact`) makes it identically zero. Conversely each such polynomial defines a section in both frames and can be added to an affine section. In particular the first problem has a unique section and the second has exactly constant freedom. The same argument applied to differences of normalized scalar solutions gives uniqueness of both displayed normalizations. The applications below are on the compactified coarse sphere: P024 and P026 identify the first difference line with \(L_{-1}\), and P028 identifies the second with \(L_0\). Upper and lower half-planes, cusp discs, punctured discs and annuli occur as coordinate or restriction domains; no separate Cousin problem is solved on them. No assertion about additive Cousin or prescribed principal parts on arbitrary open Riemann surfaces is included.

## Native scalar periods and their marking

**P016 — CHARGED: lattice and cusp data.** In the basis \(e_0,e_1,e_2,e_3=(\widehat\gamma,\widehat u,\widehat w,\widehat\delta)\), the native data are
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},\quad
 A_2=\begin{pmatrix}1&0&0&0\\0&0&-1&0\\-6&1&0&0\\3&0&1&1\end{pmatrix},\quad
 M_0=(A_1A_2)^{-1}=\begin{pmatrix}1&0&0&0\\0&1&0&0\\0&1&1&0\\-1&0&0&1\end{pmatrix}.
\]
They satisfy \(A_1^3=A_2^4=I\). Put \(N=M_0-I\). Then
\[
 N(x_0,x_1,x_2,x_3)=(0,0,x_1,-x_0),\quad N^2=0,\quad
 \operatorname {im}N=\ker N=\langle e_2,e_3\rangle.
\]
Relative to \(E=\langle e_0,e_1\rangle\oplus\langle e_2,e_3\rangle\), its nonzero block is
\(B_0=\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\), of determinant one. The affine shifts are
\[
 c_1=(1,2,-4,0)/3,\qquad c_2=(-1,-3,3,0)/4,
 \quad c_0=-M_0(A_1c_2+c_1)=(-1,1,-1,4)/12.       \tag{4}
\]
All identities follow either by the displayed multiplication or by applying the matrices to the four basis vectors. These are the native data, not transported data.

**P016a — FREE: symplectic graph planes and their Hermitian form.** Let \(E\) be a real symplectic vector space of dimension \(2r\), with alternating form \(Q\) and symplectic basis \(a_1,\ldots,a_r,b_1,\ldots,b_r\), normalized by \(Q(a_i,b_j)=\delta_{ij}\). For \(\Omega\in M_r(\mathbb C)\), put \(v_j=a_j-\sum_k\Omega_{kj}b_k\). The graph plane spanned by the \(v_j\) is Lagrangian exactly when \(\Omega\) is symmetric. Indeed
\[
 Q(v_i,v_j)=\Omega_{ji}-\Omega_{ij}.
\]
For symmetric \(\Omega\), direct insertion gives
\[
 Q(v_i,\bar v_j)=\Omega_{ji}-\bar\Omega_{ij}
             =2i(\operatorname{Im}\Omega)_{ij}.
\]
Consequently the Hermitian form \(iQ(v,\bar w)\) on this graph has matrix \(-2\operatorname{Im}\Omega\). Its signature is the signature of that real symmetric matrix. By P004 the graph is transverse to its conjugate exactly when \(\operatorname{Im}\Omega\) is invertible. These statements hold in arbitrary symplectic dimension; the basis and matrix substituted in P017 are native data.

**P017 — CHARGED: the conserved form and graph.** The alternating form
\[
 Q(x,y)=x_1y_2-x_2y_1+6(x_0y_3-x_3y_0)
\]
is preserved by \(A_1,A_2\), as substitution verifies. Define
\[
 \Pi(t,u,v)=\begin{pmatrix}6u&t&1&0\\v&u&0&1\end{pmatrix},
 \quad Z(t,u,v)=\begin{pmatrix}6u&t\\v&u\end{pmatrix}.       \tag{5}
\]
Its kernel has basis \((1,0,-6u,-v),(0,1,-t,-u)\). Their \(Q\)-pairing is \(-6u+6u=0\); hence the kernel is Lagrangian. With real output order \((\operatorname {Re}v_1,\operatorname {Im}v_1,\operatorname {Re}v_2,\operatorname {Im}v_2)\), the real period determinant is
\[
 \operatorname {Im}t\operatorname {Im}v-6(\operatorname {Im}u)^2.
 \tag{6}
\]
Expansion along the third and fourth columns proves (6). Equivalently, \(\det\operatorname {Im}Z\) is its negative; these are different coordinate orderings. In the symplectic basis \((e_1,e_0/6;e_2,e_3)\), the symmetric normalized period matrix is
\(\begin{psmallmatrix}t&u\\u&v/6\end{psmallmatrix}\). If \(\operatorname {Im}t<0\) and
\[
 d(t,u,v)=\operatorname {Im}v-6(\operatorname {Im}u)^2/\operatorname {Im}t>0,       \tag{7}
\]
its imaginary part has negative determinant and therefore one eigenvalue of each sign. Applying the FREE graph calculation P016a to this native symplectic basis gives Hermitian matrix \(-2\operatorname{Im}\Omega\) and signature \((1,1)\). Only the displayed native basis, constants and determinant substitution are CHARGED.

**P018 — CHARGED: the native functional equations.** Multiplication of (5) by the matrices in P016 gives
\[
 f_1(t,u,v)=\left(\frac{t-1}{t},\frac{1-u}{t},v+2-\frac{6(1-u)^2}{t}\right),
\quad
 f_2(t,u,v)=\left(-\frac1t,1+\frac ut,v-3-\frac{6u^2}{t}\right),                \tag{8}
\]
with
\[
 \Pi(f_i(p))A_i=R_i(p)\Pi(p),\qquad
 R_1=\begin{pmatrix}-1/t&0\\(1-u)/t&1\end{pmatrix},\quad
 R_2=\begin{pmatrix}1/t&0\\-u/t&1\end{pmatrix}.              \tag{9}
\]
For example, the first row after multiplication by \(A_1\) is \(-6u/t,-1,-1/t,0\), which is \(-1/t\) times the first row of \(\Pi\); the second row is the second row of \(\Pi\) plus \((1-u)/t\) times its first row. For \(A_2\) the corresponding combinations are \(1/t\) times the first row and the second row minus \(u/t\) times the first. These verify every column of (9). Normalization of the last two columns and the matrix orders imply \(f_1^3=f_2^4=1\). Direct substitution gives
\[
 f_1f_2(t,u,v)=(t+1,u,v-1).                           \tag{10}
\]
Thus cusp equivariance requires \((t,u,v)\mapsto(t-1,u,v+1)\). The denominators never vanish in either open half-plane.

**P019 — CHARGED: the positive native peripheral coordinate.** Put \(w_*=1+\sqrt2\), \(t_* =\sqrt3w_*\). In the given upper-half-plane action,
\[
 a_1z=w_*\frac{z+3w_*}{w_*-z},\qquad
 a_2z=\frac{z+1}{1-z},\qquad a_0=(a_1a_2)^{-1}.
\]
Their elliptic fixed points are \(p_1=t_*i,p_2=i\), with derivatives \(\zeta_3=e^{2\pi i/3}\) and \(i\), respectively. The coordinate \(s=-2/(z-w_*)\) maps \(\mathbb H\) to \(\mathbb H\) and satisfies \(s(a_0z)=s(z)+1\), by substitution. Hence \(q=e^{2\pi is}\) is the primitive holomorphic cusp coordinate. The native fundamental triangle is
\[
 T=\{z\in\mathbb H:\operatorname {Re}z>0, |z-1|>\sqrt2, |z+w_*|<2w_*\}.
\]
Its vertices are \(p_1,p_2,w_*\). Reflection in its common finite side is \(S(z)=-\bar z\); the other reflections are
\[
 U(z)=-w_*+\frac{4w_*^2}{\bar z+w_*},\qquad V(z)=1+\frac2{\bar z-1}.
\]
They satisfy \(a_1=US, a_2=SV\). The precise geometric tiling and cusp stabilizer inputs are G2 and G3 of P019a. Near the cusp the triangle is the strip
\(1/(2w_*)<\operatorname {Re}s<1/\sqrt2\) above a sufficiently large height. Its width is \(1/2\). This also checks the cusp exponent in P010 directly. The closed-triangle disc required in P009a follows from P009b: put \(w=-1/(z-w_*)=u+iv\), \(a=1/(4w_*)\), \(b=\sqrt2/4\), and \(\lambda=\pi/(b-a)>0\). The closed chamber is carried by this Möbius map to \(a\le u\le b,\ v\ge\sqrt{u/w_*-u^2}\). The embedding \(\Phi=\lambda(u-a)+i\lambda(v-\sqrt{u/w_*-u^2})\) has the closed half-strip as image; its inverse is \(u=a+\operatorname{Re}\Phi/\lambda\), \(v=\operatorname{Im}\Phi/\lambda+\sqrt{u/w_*-u^2}\), followed by the inverse Möbius map. The square root is continuous and positive on \([a,b]\), since \(0<a<b<1/w_*\). The boundary equalities become exactly the three strip boundary equalities, so the strict strip is precisely the open chamber. P009b supplies the compactification and its interior statement.

**P019a — CHARGED inputs: native geometry and the affine extension.** The preceding explicit matrices are accompanied by the following established native statements, with the indicated hypotheses.

1. **G1, faithful discrete base action.** For the action of \(\Gamma=C_3*C_4\) on \(\mathbb H\) given in P019, the homomorphism into the biholomorphism group is injective and the action is properly discontinuous in the compact-transporter sense of P004a.
2. **G2, marked fundamental polygon.** The closed quadrilateral obtained by adjoining to \(T\) its reflection in the common finite side is a fundamental polygon: its translates cover \(\mathbb H\), their interiors are disjoint, and its boundary identifications are exactly the specified side pairings. Its two reflection triangles therefore give the geometric tiling required by P010.
3. **G3, primitive cusp and precisely invariant horoballs.** In the coordinate \(w=-1/(z-w_*)\), the cusp translation subgroup is exactly \(\tfrac12\mathbb Z\), generated by \(a_0\). For every \(R\ge\tfrac12\), the horoball \(\operatorname{Im}w>R\) is precisely invariant: an element whose translate intersects it belongs to \(\langle a_0\rangle\). Since \(s=2w\), the primitive positive circuit is \(s\mapsto s+1\).
4. **G4, the native affine extension.** For the lattice and charges in P016, the affine deck action on \(\mathbb H\times E\) is free and properly discontinuous, and it fits into
\[
 1\longrightarrow\Lambda\longrightarrow\widetilde\Gamma
       \longrightarrow\Gamma\longrightarrow1,
\]
with kernel exactly the integral translations.

These are geometric and lattice inputs; none includes an analytic period or a complex structure on the quotient. For precision about the kernel in G4, every deck element has an affine lift over a unique \(g\in\Gamma\), by G1. That lift descends on \(E/\Lambda\) to the specified torus action of \(g\). If \(g=1\), its linear part is the identity and its shift must lie in \(\Lambda\), since it acts identically on the torus. Conversely every integral translation is a deck element. The chosen two lifts map onto the two generators, proving surjectivity. Freeness and proper discontinuity are the native lattice theorem applied to G1.

Native source record, outside the analytic proof: G1 is supplied by [BaseFaithful.lean](~/hopf-complex-C3/Center/Native/BaseFaithful.lean) and [BaseDiscrete.lean](~/hopf-complex-C3/Center/Native/BaseDiscrete.lean). G2 is the covering and boundary result in [Covering.lean](~/hopf-complex-C3/Center/Native/Covering.lean) and [TileBoundary.lean](~/hopf-complex-C3/Center/Native/TileBoundary.lean), including `exists_baseAction_mem_closedTile` and `smul_eq_reflect_of_mem_closedTile`. G3 is `translations_eq` and `horoballPreciselyInvariant` in [CuspStabilizer.lean](~/hopf-complex-C3/Center/Native/CuspStabilizer.lean). G4 uses [DeckGroupStructure.lean](~/hopf-complex-C3/Center/Native/DeckGroupStructure.lean), [DeckGroupProper.lean](~/hopf-complex-C3/Center/Native/DeckGroupProper.lean), and `LatticeData.openCenterHypotheses_of_baseDiscreteness` in [BaseFixedPoint.lean](~/hopf-complex-C3/Center/Native/BaseFixedPoint.lean).

**P020 — FREE modular geometry; CHARGED matching.** On the lower half-plane let
\[
 b_1(t)=(t-1)/t,\qquad b_2(t)=-1/t.
\]
Their projective group is the modular group. Its reflection triangle has vertices
\(r=(1-i\sqrt3)/2,-i,-i\infty\), and interior
\(0<\operatorname {Re}t<1/2, |t|>1,\operatorname {Im}t<0\).
The reflections in the common circular side and the two vertical sides are
\(S'(t)=1/\bar t, U'(t)=1-\bar t, V'(t)=-\bar t\).
They satisfy \(b_1=U'S'\), \(b_2=S'V'\). This explicitly matches P019's based generators, not merely their conjugacy classes. The modular fundamental-domain theorem is Milne, *Modular Functions and Modular Forms*, Theorem 2.12. Its elementary reduction proof chooses integers \(c,d\), coprime, minimizing \(|ct+d|\), extends them to a determinant-one matrix, and translates the real part into a half-unit interval. The resulting point has \(|t|\ge1\), since otherwise inversion would increase the imaginary part. In the strict interior, \(|ct+d|>1\) for \(c\ne0\), except for the familiar boundary equalities; applying the same inequality to an inverse rules out two equivalent interior points. The boundary equalities give just the circular and vertical side identifications. Reflection bisects this region into the stated triangles. Conjugation gives the lower-half-plane version. [Milne, Theorem 2.12](https://www.jmilne.org/math/CourseNotes/MF.pdf). For its closed-triangle disc, pass to the upper half-plane by \(z=-t=x+iy\). The closed chamber is \(-1/2\le x\le0,\ y\ge\sqrt{1-x^2}\). Apply P009b to \(\Phi(z)=-2\pi x+i(y-\sqrt{1-x^2})\). Its inverse on the closed half-strip is \(x=-\operatorname{Re}\Phi/(2\pi)\), \(y=\operatorname{Im}\Phi+\sqrt{1-x^2}\); here \(y>0\) because \(1-x^2\ge3/4\). These continuous inverse formulas prove embedding and range, and their strict inequalities identify exactly the open chamber. No second compactification argument is needed.

**P021 — CHARGED: the scalar lift.** Apply P010 to the source and modular triangles. Let \(H:\mathbb H\to\mathbb C\) be the lifted native coarse coordinate, and \(J_-:\mathbb H^-\to\mathbb C\) the modular one, each normalized at its ordered vertices by \(0,1,\infty\). There is a holomorphic map \(\tau:\mathbb H\to\mathbb H^-\) such that
\[
 J_-(\tau(z))=H(z),\quad
 \tau(a_1z)=\frac{\tau(z)-1}{\tau(z)},\quad
 \tau(a_2z)=-\frac1{\tau(z)}.                        \tag{11}
\]
To construct it, map the source triangle conformally to the modular triangle using their normalized maps to the same half-plane. Their vertex order agrees: P019's ordered reflections match those in P020, and both triangle interiors lie on the corresponding side of the common finite side. Schwarz reflection continues the map across that side and subsequently across all sides. Equivalently continue an inverse branch of \(J_-\) applied to \(H\). The only branch values are \(0,1\); their source orders are \(3,4\), divisible by the target indices \(3,2\). P011 therefore makes continuation single-valued on \(\mathbb H\). The local orders at \(p_1,p_2\) are \(1,2\), with values \(r,-i\). The reflection identities in P019–P020 give exactly (11) on adjacent triangles, hence everywhere by the identity theorem. In particular this construction respects the literal native generators. It is not the identity uniformization and its value does not lie in the upper half-plane.

**P022 — CHARGED: uniqueness and cusp expansion of the scalar lift.** A second lift with the same quotient coordinate differs, on the connected regular set, by a single modular deck transformation. If it satisfies (11), this transformation centralizes \(b_1,b_2\). It fixes their distinct fixed points \(r,-i\) and is therefore the identity: an automorphism of a half-plane fixing two interior points is the identity, by Schwarz's lemma after one point is moved to the disc origin. Thus the marked lift is unique. At the modular cusp the coordinate \(q_\tau=e^{-2\pi i\tau}\) is positive, since the peripheral action is \(\tau\mapsto\tau-1\). Both \(1/H\) and \(1/J_-\) have a simple zero in their respective cusp coordinates. The inverse function theorem, applied to \(1/J_-\), gives
\[
 q_\tau=q\,u_0(q),\qquad u_0(0)\ne0,\qquad
 \tau=-s+h(q),                                      \tag{12}
\]
where \(h\) is holomorphic on a disc about zero. A logarithm of \(u_0\) gives \(h\), and an integer constant is absorbed according to the already fixed lift. Thus no Fourier coefficient of a modular form is needed.

## The two extension problems

**P023 — CHARGED: the first affine problem.** Fix the unique \(\tau\) of P021–P022. Seek a holomorphic \(\mu:\mathbb H\to\mathbb C\) satisfying
\[
 \mu(a_1z)=\frac{1-\mu(z)}{\tau(z)},\qquad
 \mu(a_2z)=1+\frac{\mu(z)}{\tau(z)},                 \tag{13}
\]
and \(\mu=m(q)\) for a function \(m\) holomorphic at \(q=0\). Differences satisfy
\[
 \nu(a_1z)=-\nu(z)/\tau(z),\qquad
 \nu(a_2z)=\nu(z)/\tau(z),                          \tag{14}
\]
with holomorphic extension in \(q\) at the cusp. The finite-order identities in P018 ensure these formulas define an action of the free product, rather than equations with an unverified relation. Let \(\mathcal L\) be the sheaf on the compactified coarse base of the equivariant homogeneous functions (14), using this prescribed extension at the cusp.

**P024 — CHARGED: local existence and coarse frames.** This sheaf is a holomorphic line bundle, and (13) with the cusp condition is a locally nonempty affine-line torsor for it. At a regular point choose a lift of a small simply connected disc, prescribe a holomorphic function there, and extend it to the disjoint translates by (13) or (14). At \(p_1\) the multiplier of (14) is \(-1/r=\zeta_3^2\); at \(p_2\) it is \(1/(-i)=i\). By P012, local coarse frames have upstairs expressions
\[
 w_1^2e_1(w_1),\qquad w_2e_2(w_2),                 \tag{15}
\]
where the \(e_i\) are nonvanishing holomorphic frames and \(a_iw_i=\zeta_{m_i}w_i\). Such a linearizing coordinate is explicit: \(w_i=(z-p_i)/(z-\bar p_i)\), rescaled if desired. Affine averaging in P012 gives local solutions of (13) near these points. At the cusp, (10) gives \(\mu(a_0z)=\mu(z)\), so the local affine section \(\mu=0\) is allowed, and the homogeneous frame is \(1\). These descriptions prove all local assertions, including extension across both elliptic orbits.

**P025 — FREE: the derivative-ratio principle.** Let \(X\) be a Riemann surface with a group action by biholomorphisms, \(H:X\to\mathbb P^1\) invariant and nonconstant, and \(\tau:X\to\mathbb C\) holomorphic with \(\tau(gz)=b_g(\tau(z))\), where \(b_g\) is Möbius. On the locus \(dH\ne0\), the meromorphic function \(K=d\tau/dH\) obeys \(K(gz)=b_g'(\tau(z))K(z)\). This is the chain rule: in any local coordinate both differentials acquire the same source-coordinate factor. If \(H-H(p)\) has finite order \(a\) and \(\tau-\tau(p)\) has finite order \(b\), then \(K\) has order \(b-a\), because their derivatives have orders \(a-1,b-1\). The same reasoning applies in a puncture coordinate when one differential is logarithmic. These statements, and multiplication by a rational function of \(H\), determine the divisor and automorphy of a meromorphic section. If its zero and pole orders are even on a simply connected surface, P011b constructs a meromorphic square root, holomorphic when there are no poles. Its generator signs can be recovered from the local leading terms. This principle is independent of modular forms.

**P025a — FREE: a meromorphic section determines its line sheaf.** Let \(L\) be a holomorphic line bundle on a Riemann surface and \(s\) a nonzero meromorphic section. Its divisor \(D=\operatorname{div}s\) is the locally finite sum of its orders in any local nonvanishing holomorphic frame. The orders do not depend on the frame, since a frame change is a holomorphic unit. Define \(\mathcal O(D)\) to consist of meromorphic functions \(a\) satisfying \(\operatorname{ord}_p(a)+D_p\ge0\) at every point. Multiplication \(a\mapsto as\) is an isomorphism \(\mathcal O(D)\simeq\mathcal O(L)\). To check this locally, write \(s=w^m u(w)e\), with \(e\) a holomorphic frame and \(u\) a holomorphic unit. The condition on \(a\) is precisely that \(aw^m u(w)\) be holomorphic; conversely every holomorphic coefficient of \(e\) divided by \(w^m u(w)\) satisfies it. These local inverse maps agree on overlaps because they are multiplication and division by the same meromorphic section. The specific divisor \(-[\infty]\) remains the native calculation in P026.

**P026 — CHARGED: the coefficient line is \(\mathcal O(-\infty)\).** Define away from the special points
\[
 G=H^2(H-1)\frac{d\tau}{dH}.                       \tag{16}
\]
It extends holomorphically to \(\mathbb H\). At a point over \(H=0\), the orders of \(H,\tau-\tau(p)\) are \(3,1\), so the order of \(G\) is \(6+0+1-3=4\). At a point over \(H=1\), those orders are \(4,2\), so the order is \(0+4+2-4=2\). There are no other zeros or poles: away from these orbits both coarse quotient maps are local biholomorphisms, hence \(dH\) and \(d\tau\) are nonzero. P011b gives \(F\) holomorphic with \(F^2=G\), and its zero orders are two and one.

By P025 and \(b_i'(t)=1/t^2\), \(G(a_i z)=G(z)/\tau(z)^2\). The quotient of \(F(a_1z)\) by \(-F(z)/\tau(z)\) has square one on the complement of the discrete zero set. That complement is connected, so the quotient is a constant sign. Its limit at \(p_1\), using the order-two zero, is \(\zeta_3^2/(-1/r)=1\). For \(a_2\) the order-one zero gives \(i/(1/(-i))=1\). Consequently \(F\) satisfies exactly (14), everywhere by removable singularities. In particular it is periodic under \(a_0\).

At the cusp write \(H=aq^{-1}+O(1)\), \(a\ne0\), and use (12). Differentiating with respect to \(s\),
\[
 \frac{d\tau}{ds}=-1+O(q),\qquad
 \frac{dH}{ds}=-2\pi i a q^{-1}+O(q).
\]
It follows that \(G=\kappa q^{-2}(1+O(q))\), \(\kappa\ne0\). Since \(F\) is periodic, it is a function of \(q\) on the punctured cusp disc; \(qF\) has bounded square and is bounded. Removable singularities give
\[
 F=q^{-1}v(q),\qquad v(0)\ne0.                    \tag{17}
\]
The finite zeros of \(F\) are exactly the frame zeros (15), so they contribute no zeros to the divisor of its section downstairs. Thus this meromorphic section of \(\mathcal L\) has divisor exactly \(-[\infty]\). The FREE divisor-to-line-sheaf theorem P025a now applies: \(a\mapsto aF\) identifies \(\mathcal O(-\infty)\) with \(\mathcal L\). Explicitly, off infinity \(F\) is a nonvanishing coarse frame; at infinity the coefficient \(a\) must vanish once to cancel (17). This proves the asserted line-bundle identification without Eisenstein series, theta functions, or an unproved weight computation.

**P027 — CHARGED: existence and uniqueness of \(\mu\).** By P024 the first affine problem is locally nonempty, and by P026 its difference line is \(\mathcal O(-\infty)\). P013–P014 give a global holomorphic section and show it is unique. Unpacking the definition gives a holomorphic function \(\mu\) on **all** of \(\mathbb H\), satisfying (13) and \(\mu=m(q)\) with \(m\) holomorphic at zero. For clarity, this assertion is not obtained by applying Mittag-Leffler indiscriminately upstairs. The finite characters and the allowed cusp behavior determine the line downstairs; its degree is essential. Uniqueness alone shows that the sign choice \(F\mapsto-F\) has no effect: any function satisfying the first affine condition equals the unique solution, independently of the auxiliary root or its square relation.

**P028 — CHARGED: the second affine problem.** With \(\tau,\mu\) fixed, seek \(\beta\) satisfying
\[
 \begin{split}
 \beta(a_1z)-\beta(z)&=2-6(1-\mu(z))^2/\tau(z),\\
 \beta(a_2z)-\beta(z)&=-3-6\mu(z)^2/\tau(z).
 \end{split}                                                   \tag{18}
\]
Require \(b(q)=\beta+\tau\) to extend holomorphically to zero. The cyclic sums of the increments vanish by \(f_1^3=f_2^4=1\), so they define an additive cocycle on the free product. Local affine solutions at the elliptic points follow by P012; at regular points choose a lift as in P024. At the cusp (10) gives \(\beta(a_0z)=\beta(z)+1\), so the local section \(\beta=-\tau\) is allowed. Differences of any two local solutions are invariant holomorphic functions, with no singular part at the cusp. Invariant power series at an elliptic point are power series in \(w_i^{m_i}\), so the difference sheaf is exactly \(\mathcal O\) on the coarse sphere. P013–P014 therefore give a global solution; all solutions differ by a constant. There is a unique one satisfying
\[
 b(0)=0.                                                        \tag{19}
\]
We use this normalized \(\beta\) until an admissible constant is selected below.

## Nondegeneracy, stabilizers and the open center

**P029 — FREE: an imaginary-part identity.** For \(t,u\in\mathbb C\), \(\operatorname {Im}t\ne0\),
\[
 \operatorname {Im}(u^2/t)+
 \frac{[\operatorname {Im}(u/t)]^2}{\operatorname {Im}t/|t|^2}
 =\frac{(\operatorname {Im}u)^2}{\operatorname {Im}t}.             \tag{20}
\]
Proof: write \(t=a+ib,u=c+ie\). The three relevant quantities are
\((2ace-b(c^2-e^2))/(a^2+b^2)\), \((ae-bc)/(a^2+b^2)\), and \(e^2/b\). Multiplying (20) by \(b(a^2+b^2)\) leaves
\(b[2ace-b(c^2-e^2)]+(ae-bc)^2=e^2(a^2+b^2)\), which follows by expansion. This identity does not require \(b>0\).

**P030 — CHARGED: invariant discriminant.** Under both transformations (8),
\[
 \operatorname {Im}t'=\operatorname {Im}t/|t|^2,\qquad d(t',u',v')=d(t,u,v).
\]
For \(f_2\), the real additions \(1,-3\) do not affect imaginary parts, and (20), multiplied by six, gives the assertion. For \(f_1\), use \(1-u\) in place of \(u\); its imaginary part is the negative of that of \(u\), whose square is unchanged. The additions \(1,2\) to \(t',v'\) are real. This proves invariance and preservation of the sign of \(\operatorname {Im}t\), without a positive-definiteness assumption.

**P030a — FREE: a minimum from divergence at finitely many points.** Let \(K\) be compact Hausdorff, let \(D\subset K\) be nonempty and finite, and suppose \(K\setminus D\ne\varnothing\). Let \(f:K\setminus D\to\mathbb R\) be continuous. Assume that for every \(A\in\mathbb R\) there is an open neighborhood \(V\) of \(D\) such that \(f>A\) on \(V\setminus D\). Then \(f\) attains a finite global minimum. Indeed choose \(x_0\notin D\), take \(A=f(x_0)\), and remove \(x_0\) from \(V\). The new \(V\) remains open because \(K\) is Hausdorff, still contains \(D\), and retains the inequality. Its complement is a nonempty compact subset of \(K\setminus D\), so the extreme-value theorem gives a minimum there. Every point in \(V\setminus D\) has larger value than \(x_0\), so this is the global minimum. If a parameter \(c\in\mathbb C\) changes \(f\) by \(\operatorname{Im}c\), strict positivity everywhere holds exactly when \(\operatorname{Im}c>-\min f\): sufficiency is the lower bound, and necessity follows at a minimizing point.

**P031 — CHARGED: a single constant works globally.** The real function
\(d_0(z)=d(\tau(z),\mu(z),\beta(z))\) descends continuously to the coarse finite base. It is continuous at the elliptic points since all three functions are holomorphic and \(\operatorname {Im}\tau<0\). At the cusp,
\[
 \tau=-s+h(q),\quad \mu=m(q),\quad \beta=s-h(q)+b(q).
\]
The three holomorphic germs are bounded on a smaller closed disc. Uniformly as \(q\to0\), \(\operatorname {Im}\tau\to-\infty\), and
\[
 d_0=-\operatorname {Im}\tau+\operatorname {Im}b
       -6(\operatorname {Im}m)^2/\operatorname {Im}\tau\longrightarrow+\infty.
\]
Apply the FREE lemma P030a with \(K\) the compactified coarse sphere of P010 and P019a, \(D=\{\infty\}\), and \(f=d_0\). The uniform cusp divergence just proved is its required neighborhood condition. Thus \(d_0\) attains a finite global minimum \(d_{\min}\). Choose any \(c\in\mathbb C\) with
\[
 \operatorname {Im}c>-d_{\min}.                                \tag{21}
\]
Put \(\beta_c=\beta+c\). This parameter changes \(d_0\) by exactly \(\operatorname{Im}c\); hence P030a also proves that (21) is the exact condition for strict positivity. It still satisfies (18), and \(d(\tau,\mu,\beta_c)=d_0+\operatorname {Im}c>0\) everywhere. In particular a sufficiently large positive imaginary constant is enough. This is nondegeneracy in an indefinite domain, not a polarization argument.

**P032 — CHARGED: the plane and full equivariance.** Define
\[
 \Pi_z=\Pi(\tau(z),\mu(z),\beta_c(z)),\qquad P_z=\ker\Pi_z.    \tag{22}
\]
The graph description P004 makes this a holomorphic plane map. P017 and P031 give \(P_z\cap\bar P_z=0\) and signature \((1,1)\). Equations (11), (13), (18) and (9) imply \(A_iP_z=P_{a_i z}\). Equality, rather than inclusion, follows because \(A_i\) is invertible and both sides have dimension two. Applying the same equality at \(a_i^{-1}z\) gives the inverse-generator equality, and induction on a word gives
\(A_gP_z=P_{gz}\) for every \(g\in\Gamma\). Relations cause no ambiguity because both base and linear actions are already group representations. Thus the construction gives equivariance on all of \(\mathbb H\), including points at which the coarse coordinate is ramified.

**P033 — CHARGED: elliptic invariance.** If \(gz=z\), P032 immediately gives \(A_gP_z=P_z\). This includes all conjugates of powers of both elliptic generators. At the chosen fixed points the first extension equation gives
\[
 \mu(p_1)=\frac1{1+r},\qquad \mu(p_2)=\frac{1+i}{2}.
\]
The second extension imposes no contradictory fixed-value condition: substituting \(a_i p_i=p_i\) into (18) makes each increment equal to \(\beta(p_i)-\beta(p_i)=0\). On the complex quotient fibre the induced linear eigenvalues, read from (9), are \((\zeta_3^2,1)\) and \((i,1)\). This supplies the stabilizer condition for C4 without constructing separate period functions at the finite points.

**P034 — CHARGED: the affine translations.** By G4 of P019a, every element of the native deck group has the form in P006, with linear part \(A_g\) and a constant real translation. This follows for the generators from (4), for products from \(c_{gh}=A_gc_h+c_g\), and for inverses from \(c_{g^{-1}}=-A_g^{-1}c_g\). Lattice translations have \(g=1,A_g=I\). Therefore their images in (3) are holomorphic; this proves precisely C2's affine condition. The fractional charges remain the original ones: \(\widetilde a_1^3=t_{(1,2,-4,0)}\), \(\widetilde a_2^4=t_{(-1,-3,3,0)}\), and \(\gamma(c_0)=-1/12\). No splitting of the affine group extension has been assumed.

**P035 — CHARGED: the complex open-center theorem.** G1 and G4 of P019a give the compact-transporter proper discontinuity, freeness and exact lattice kernel for the native action on \(\mathbb H\times\mathbb R^4\). Apply P004, P006 and P007 to (22). This yields a complex manifold of dimension three on the actual quotient
\[
 X^\circ=(\mathbb H\times\mathbb R^4)/\widetilde\Gamma,
\]
compatible with its existing smooth quotient structure. The invariant holomorphic function \(H(z)\), independent of the fibre coordinate, descends to its holomorphic projection to \(\mathbb H/\Gamma\simeq\mathbb C\). Locally at an elliptic point the coarse base coordinate is a holomorphic function of \(w_i^{m_i}\), so holomorphy also holds there. The projection is not asserted to be a submersion at those fibres. This is C2 followed by the free proper quotient statement C1, with all the needed period and translation data now supplied.

**P036 — CHARGED: exact freedom.** Once the ordered coarse vertices and literal generators are fixed, \(H,J_-,\tau\) are unique with the normalizations above. The cusp-regular \(\mu\) is unique. The \(\beta\) satisfying (19) is unique. All solutions with this \(\tau\), these graph equations and the stated cusp regularity are obtained by replacing \(\beta\) with \(\beta+c\); the component (7) is obtained exactly for the open half-plane (21). There is no smallest admissible imaginary shift because the inequality is strict. This is a canonicity assertion within the specified normalized graph construction, not a classification of every equivariant map into \(\mathcal D(E)\). Nor does it assert that different admissible constants always give isomorphic marked families. Such identifications would require an additional argument about the affine lattice action.

## Exact cusp data for the toric construction

**P037 — CHARGED: marked logarithmic periods.** Absorb the constant \(c\) into the cusp germ \(b\). Equations (12), (13) and (18) give the exact identity on a whole sufficiently high cusp horodisc
\[
 \Pi_s=[-sB_0+C(q),I_2],\qquad
 C(q)=\begin{pmatrix}6m(q)&h(q)\\b(q)-h(q)&m(q)\end{pmatrix},
 \qquad q=e^{2\pi is}.                                  \tag{23}
\]
Here \(m,h,b\) are holomorphic on one common disc \(\Delta_{\rho_0}\), with \(\rho_0>0\). By shrinking, take \(\rho_0<1\). The first two columns are the periods of the **original** \(e_0,e_1\); the identity columns are the periods of the **original** \(e_2,e_3\). Since \(N=\begin{psmallmatrix}0&0\\B_0&0\end{psmallmatrix}\), multiplication gives
\[
 \Pi_{s+1}M_0=\Pi_s,\qquad
 \Pi_s\exp(sN)=[C(q),I_2].                             \tag{24}
\]
The logarithm is exactly \(N=M_0-I\) because \(N^2=0\), and \(\exp(sN)=I+sN\). Taking kernels proves (1) with the required **positive** exponential sign.

**P038 — FREE: what the nilpotent normal form says.** More generally, for any real splitting of equal ranks, any real matrix \(B\), \(N=\begin{psmallmatrix}0&0\\B&0\end{psmallmatrix}\), and holomorphic matrix germ \(C\), the family with periods \([-sB+C(e^{2\pi is}),I]\) has untwisted plane
\[
 e^{-sN}P_s=\ker[C(q),I].                              \tag{25}
\]
Thus it extends holomorphically across \(q=0\) in a fixed Grassmannian chart. If \(P_\infty=\ker[C(0),I]\), the difference of the graph matrices in (25) from that of \(P_\infty\) is \(O(|q|)\), uniformly in the argument of \(q\). This follows by factoring the Taylor series \(C(q)-C(0)=qC_1(q)\) and bounding \(C_1\) on a smaller closed disc. Formula (25), not the uncorrected equality \(P_s=e^{sN}P_\infty\), is the exact nilpotent-orbit-type normal form used here. The limiting plane need not itself belong to \(\mathcal D(E)\). No polarized nilpotent-orbit theorem has been invoked.

**P039 — FREE: removal of a constant affine cusp shift.** Let \(M=I+N\), \(N^2=0\), and \(\Pi_{s+1}M=\Pi_s\). If the cusp generator is \((s,x)\mapsto(s+1,Mx+d)\), put
\[
 k(s)=s d+\frac{s(s-1)}2Nd.                            \tag{26}
\]
Expansion gives \(k(s+1)=Mk(s)+d\). In complex fibre coordinates \(v=\Pi_sx\), define \(v'=v-\Pi_sk(s)\). This is a holomorphic translation on the logarithmic cover, since \(k(s)\) is a complex polynomial and \(\Pi_s\) is holomorphic. Its transform under the cusp generator is
\[
 v+\Pi_{s+1}d-\Pi_{s+1}k(s+1)=v-\Pi_sk(s)=v'.
\]
It therefore makes the peripheral action \((s,v')\mapsto(s+1,v')\). Lattice translations are unchanged. The polynomial is evaluated in \(E_\mathbb C\); it is not asserted to be a real-valued translation of the flat real coordinates. The complex coordinate translation, which is all that is needed, is everywhere invertible.

**P040 — CHARGED: the native affine gauge.** Apply P039 with \(d=c_0\) from (4). In particular
\[
 Nc_0=(0,0,1/12,1/12).
\]
The resulting gauge is determined by the native affine cusp lift and the chosen primitive coordinate \(s\). It is a local holomorphic change of fibre origin on the cusp cover, not a replacement of the global deck group by a semidirect product. A constant real translation could not do the same job: \(\gamma((M_0-I)x)=0\), whereas \(\gamma(c_0)=-1/12\), even modulo the integral lattice. The polynomial gauge is therefore substantive.

**P041 — FREE: exponential period quotient.** Suppose \(B\in\mathrm {GL}_r(\mathbb Z)\), \(C\) is holomorphic near zero, and the real periods \([-sB+C(q),I_r]\) are nondegenerate. After the affine gauge (26), the cusp quotient is described by
\[
 (s,v)\sim(s+1,v),\quad
 (s,v)\sim(s,v+n+[-sB+C(q)]m),\qquad n,m\in\mathbb Z^r.
\]
Exponentiation \(u_j=e^{2\pi iv_j}\), \(q=e^{2\pi is}\) identifies it with
\[
 ((\mathbb C^*)^r\times\Delta_\rho^*)/\mathbb Z^r,
 \quad
 (u,q)\longmapsto
 (u\,q^{B\lambda}U_\lambda(q),q),
 \quad U_\lambda(q)=\exp(-2\pi i C(q)\lambda).            \tag{27}
\]
The exponentials and powers are coordinatewise, and \(\lambda=-m\). Proof: exponentiation kills precisely the translations by \(n\) and the shift \(s\mapsto s+1\); the remaining translation by \(-\lambda\) gives exactly (27). Conversely local logarithms of \(u,q\) recover \(s,v\), with ambiguities precisely those equivalences. Both maps are holomorphic in these local logarithms, so this is a biholomorphism, not just a fibrewise bijection. Every \(U_\lambda\) is a unit holomorphic at zero, \(U_0=1\), and \(U_{\lambda+\lambda'}=U_\lambda U_{\lambda'}\), directly from the exponential addition law.

**P042 — FREE: bounded correction and a useful radius.** Use the sup norm on \(\mathbb R^r\) and its operator norm. Since \(C\) is holomorphic at zero, on a smaller closed disc its entries are bounded. Therefore for any \(\epsilon>0\), after shrinking,
\[
 \left\|\frac{2\pi\operatorname {Im}C(q)}{\log|q|}\right\|
 <\epsilon\qquad(0<|q|<\rho).                        \tag{28}
\]
Indeed the numerator has a uniform bound and \(-\log|q|\to\infty\). Take \(\epsilon=1/(2\|B^{-1}\|)\). For the real logarithmic displacement in (27),
\[
 \log|u'|-\log|u|
 =\log|q|\left(B+\frac{2\pi\operatorname {Im}C(q)}{\log|q|}\right)\lambda.
\]
The matrix in parentheses has lower bound
\(\|L(q)v\|\ge\|v\|/(2\|B^{-1}\|)\), by the reverse triangle inequality and \(\|Bv\|\ge\|v\|/\|B^{-1}\|\). It is therefore invertible. In particular these estimates imply the usual large-imaginary-part nondegeneracy of the local periods. They also supply the uniform control of unit corrections used in a toric filling theorem. Properness on the central toric strata is an additional conclusion of that filling theorem, not a consequence asserted here of this dense-torus estimate alone.

**P043 — CHARGED: the native quantitative estimate.** For \(B_0\), \(\|B_0^{-1}\|=1\). Choose \(r_1<\rho_0\) and \(K\ge0\) such that \(|\operatorname {Im}C_{ij}(q)|\le K\) on \(|q|\le r_1\). Then any
\[
 0<\rho<\min\{r_1,\exp[-8\pi(K+1)]\}
\]
satisfies
\[
 \max_{i,j}|2\pi\operatorname {Im}C_{ij}(q)|
 \le -\tfrac14\log|q|\qquad(0<|q|<\rho).              \tag{29}
\]
A two-entry row has sum at most twice the entry bound, giving the operator estimate \(\le1/2\) in (28), and the strict choice of \(\rho\) gives a strict bound if needed. This derives the smallness condition from holomorphy at zero. It is not an additional assumption about the constructed periods. Increasing the admissible constant in P031 merely requires choosing a smaller \(\rho\).

**P044 — CHARGED: exact input supplied to C5.** The period construction supplies the following simultaneous data on one punctured disc, after the shrink in P043:

1. The primitive positive coordinate \(q=e^{2\pi is}\), with \(s(a_0z)=s(z)+1\), and the actual peripheral affine lift \(M_0x+c_0\).
2. The integral splitting \((e_0,e_1;e_2,e_3)\) and integral exchange \(B_0\in\mathrm {SL}_2(\mathbb Z)\). On the lattice, both image and kernel of \(N\) equal the primitive sublattice \(\mathbb Z e_2\oplus\mathbb Z e_3\); on the real vector space they equal its real span.
3. The **exact**, marked equation (23), with \(C\) holomorphic including \(q=0\); equivalently (25), with an exponentially small untwisted correction.
4. The actual affine gauge (26) with \(d=c_0\), the punctured biholomorphism (27), and the units \(U_\lambda=\exp(-2\pi iC\lambda)\) satisfying (29).

These are the analytic hypotheses needed for the corrected unpolarized toric construction on the native periodic fan. If that theorem uses the convention \(sB+C_{\rm tor}(q)\), reindex the first lattice by \(\lambda=-m\) and put \(C_{\rm tor}=-C\). It then has exactly \(B=B_0\), not an unspecified rank-two unipotent matrix. All four clauses have been proved, and hold together for the same period plane.

**P044a — FREE: countable smooth fans.** Let \(\Sigma\) be a countable rational polyhedral fan of strongly convex cones in a finite-rank lattice, and suppose each cone is unimodular. The affine character construction assigns to a cone of dimension \(k\) an analytic chart isomorphic to \(\mathbb C^k\times(\mathbb C^*)^{n-k}\). Face inclusions give open embeddings, and the character changes agree on triple overlaps. Glue these charts by those changes. They are open charts in the resulting complex manifold. Countably many second-countable charts give a countable base. To verify Hausdorffness, take two points and choose cones whose charts contain them. Those cones and all their faces form a finite subfan. Its toric space is an open subspace of the whole glued space, contains both points, and is Hausdorff by the finite-fan separation statement. Disjoint open neighborhoods in that open subspace are also open in the whole space.

This uses Fulton's affine character construction, §1.3, pp. 15–19, and finite-fan overlap and separation construction, §1.4, pp. 20–22, chart by chart. Fulton's default fan is finite; the countable gluing just proved need not be an algebraic variety of finite type. No finiteness of the full fan is needed for the local character calculation in P045. This statement concerns the space before its periodic quotient.

**P045 — FREE: unit corrections act holomorphically on the toric charts.** Let \(L\) have rank \(r\), let a finite or countable unimodular fan in \(L\oplus\mathbb Z\) have height-one rays and be preserved by the lattice shears \((v,k)\mapsto(v+kB\lambda,k)\), and let \(\lambda\mapsto U_\lambda\) be a group homomorphism to the holomorphic maps from the height disc to \((\mathbb C^*)^r\). Use the chart gluing of P044a. The monomial action on the dense torus is \((u,q)\mapsto(uq^{B\lambda},q)\). Multiplication by \((U_\lambda(q),1)\) also acts holomorphically on the associated toric space wherever \(U_\lambda\) is a holomorphic unit. In a smooth affine chart, a character coordinate \(\chi^{(a,b)}\) is multiplied by \(U_\lambda(q)^a\); all exponents in this multiplier are integers, and a unit to any integer power is holomorphic. The height character is unchanged. These expressions agree on overlaps because characters multiply according to lattice addition. The height is fixed by the shears and by the units, so the homomorphism law for the units gives composition, and the inverse uses \(-\lambda\). Thus (27) extends to a holomorphic action on the filled toric charts before taking its quotient. This is a chartwise character calculation. Fulton, *Introduction to Toric Varieties*, §1.3 and §1.4 supplies the affine and finite-fan construction; P044a justifies its countable use here. [Fulton, Chapter 1](https://www.jstor.org/stable/j.ctt1b7x7vc.5). No theorem about polarization is needed for this calculation.

**P046 — CHARGED: the native fan and its diagonal.** In the ordered native lattice, for every \((a,b)\in\mathbb Z^2\), the triangles are exactly
\[
 \operatorname{conv}\{(a,b),(a+1,b),(a,b+1)\},
 \qquad
 \operatorname{conv}\{(a+1,b),(a,b+1),(a+1,b+1)\}.
\]
Their height-one cones and all faces form the countable native fan. Subtracting the first height-one ray from the other two gives determinant \(+1\) for the first displayed ordering and \(-1\) for the second, so both are unimodular. Translation by \(B_0\lambda\) preserves these triangles. Since \(\det B_0=1\), these translations fill the entire period lattice of the fan. For the original first-block period vector \(j\), the fan translation label is \(-B_0j=(-j_1,j_0)\), in agreement with the native collar.

P044a supplies the countable chart gluing and P045 applies to the units in P044. This proves the integral marking and chartwise holomorphy for this fan. It does not prove properness of the corrected filled quotient, nor identify a nonzero correction with the action whose units are all one. The functions \(U_\lambda\), including their constant terms, remain analytic data. The displayed triangles and shifts are the ones in the native [Fan.lean](~/hopf-complex-C3/Center/Native/ToricCap/Fan.lean) and [CollarParam.lean](~/hopf-complex-C3/Center/Native/ToricCap/CollarParam.lean).

## The interface and the precise conclusion

**P047 — FREE definition: an equivariant period-plane datum.** Fix a complex manifold \(S\) with a properly discontinuous action of a discrete group \(\Gamma\) by biholomorphisms, a real vector space \(E\) of dimension \(2r\) with full lattice \(\Lambda\), and a representation \(\rho:\Gamma\to\operatorname{Aut}(\Lambda)\). A **PeriodPlane** is a holomorphic equivariant map \(P:S\to\mathcal D(E)\), together with the following marked cusp data whenever cusp conclusions are requested. For a curve base with elliptic stabilizers, the datum is on the equivariant cover, or equivalently the orbifold quotient. It is not a local system on the ordinary coarse curve across those points.

At each specified cusp choose a primitive logarithmic coordinate \(s\), \(q=e^{2\pi is}\), the marked peripheral monodromy \(M=I+N\), and a decomposition
\[
 \Lambda=U_{\mathbb Z}\oplus W_{\mathbb Z},\qquad
 \operatorname{rank}U_{\mathbb Z}=\operatorname{rank}W_{\mathbb Z}=r,
 \quad N(W_{\mathbb Z})=0,\quad N(U_{\mathbb Z})\subset W_{\mathbb Z}.
\]
Thus \(N^2=0\). Let \(B\) be the integral matrix of \(N:U_{\mathbb Z}\to W_{\mathbb Z}\) in the chosen bases. The cusp field includes a disc, a holomorphic matrix \(C\) on the whole disc, and a holomorphic quotient frame in which the exact period matrix is
\[
 [-sB+C(q),I_r].
\]
Equivalently its kernel satisfies (25). When the unimodular toric conclusion is requested, require \(B\in\mathrm{GL}_r(\mathbb Z)\) and retain the resulting unit estimate (28). Invariance at every fixed point follows by substituting the fixed-point equation into equivariance; it can be retained as a redundant field exposing the assertion used by C4.

The native instance has \(r=2\), \(B=B_0\), and the original ordered lattice basis of P016. Its actual affine lift and the boundary comparison of P061 are additional marked outputs for the affine quotient. They do not follow merely by naming a linear period-plane datum. This is a proposed mathematical interface whose inhabitation is proved next.

**P048 — CHARGED theorem: native existence.** For the native representation on \(\mathbb R^4\) and the native action on \(\mathbb H\), a PeriodPlane as in P047 exists. More strongly, it is represented globally by (22), is Lagrangian for \(Q\) of signature \((1,1)\), and has all the marked data of P044. Proof: P021–P022 construct \(\tau\); P027 constructs \(\mu\); P028 constructs normalized \(\beta\); P031 chooses \(c\); P032 proves the plane properties; P033 gives elliptic invariance; P037–P044 supply the cusp field, its affine gauge and quantitative units. This is a finite chain of proved constructions. No period-existence hypothesis remains.

**P049 — FREE theorem and CHARGED application: the open-center interface.** Under P004a, a PeriodPlane for a constant affine free properly discontinuous action gives a complex manifold on its smooth quotient, and a holomorphic map to its coarse complex base whenever the base quotient has its holomorphic quotient charts. This is P004–P007. For the native datum of P048 those hypotheses are G1–G4 of P019a and the analytic quotient of P010; P007a applies with G4 when describing the fibres. The conclusion is exactly the holomorphic projection and complex open center of P035. Neither the homology of the closed center nor any spectral sequence is an input to this theorem.

**P050 — Why indefinite periods are consistent with the cusp.** The leading symmetric imaginary matrix in the symplectic coordinates of P017 is
\(\operatorname {diag}(-\operatorname {Im}s,\operatorname {Im}s/6)+O(1)\), so it has signature \((1,1)\) near the cusp. Equivalently \(Q(x,Nx)=x_1^2-6x_0^2\) on \(E/\ker N\) is indefinite. The proof uses precisely this component. A theorem about polarized nilpotent orbits or degenerating polarized abelian varieties has different hypotheses and cannot replace P023–P043 without verifying them. The local toric statement in P044 is formulated without that change of hypotheses.

**P051 — The corrected filling statement consumed by C5.** The exact general theorem that consumes P044 is: for the specified periodic unimodular fan, any \(B\in\mathrm {GL}_2(\mathbb Z)\) preserving its translation structure and any matrix germ \(C\) holomorphic at zero give, after shrinking the disc, a free properly discontinuous corrected action (27) on the corresponding tube; its quotient is a Hausdorff smooth complex threefold, proper over the disc, with the chartwise height equation \(q=x_0x_1x_2\), and with punctured part exactly P041's quotient. Any preservation condition for the fan is part of the statement, not inferred merely from rank. For the native application it is checked in P046. P045 proves holomorphy of the action; filled-space freeness, properness and compactness belong to the separate C5 theorem. This textbook supplies their period input and does not use their conclusion in proving P048–P049.

**P052 — The specified smooth attachment is a further issue.** The native smooth collar uses a radius \(r\) for which its toric height is \(t=re^{2\pi i\theta}\), whereas the native horoball coordinate is \(s=\theta+2iR/r\). Thus the holomorphic open-base coordinate along that collar is
\[
 q=e^{-4\pi R/r}e^{2\pi i\theta}.
\]
This is not a holomorphic function of \(t\) on any punctured disc: \(q/t=e^{-4\pi R/|t|}/|t|\) is positive real and nonconstant. A real-valued holomorphic function on a connected open set is constant by the Cauchy–Riemann equations. Consequently a claim that the unchanged native collar is already a holomorphic overlap would be false. One must construct a suitable analytic attachment and prove the relative filled comparison with the prescribed closed attachment. No such relationship is needed for the open-center conclusion, and none is asserted here. The closed-center receipt specified in the scope note asks for a complex atlas on the given topological space; it does not ask for compatibility with the previously prescribed closed smooth structure. This explains the precise limit of what a cusp period normal form can prove by itself.

**P053 — Gap accounting.** The existence and uniqueness assertions for the scalar lift and both affine problems, the global discriminant bound, the stabilizer invariance, the actual affine holomorphy and the exact marked cusp normal form have all been proved above. Merely invoking an equivariant Grassmannian section, or merely invoking Mittag-Leffler on the upper half-plane, would omit P026 and P031; those omissions are closed here. The correction in (23) is not discarded. P056–P061 additionally identify the actual boundary comparison and compute its full integral defect as zero. The relative filled comparison in P052 and P061a, and the filled quotient theorem in P051, remain separate mathematical statements of C5. They are not hypotheses used to obtain the result of C3.

**P054 — FREE source inventory and what each source supports.** The analytic foundations used in P008–P011 are the Riemann mapping theorem, Cauchy estimates, the maximum principle, Poisson's formula, Schwarz reflection, the argument principle and monodromy, with precise locations in Ahlfors given there. The native triangle uniformization P010 is proved here from those results and the native geometric tiling. The modular quotient and its branching are the modular fundamental-domain theorem, Milne Theorem 2.12, and its quotient complex charts in §2; equivalently Milne Proposition 4.3 and Remark 4.4 identify the normalized coarse coordinate. Only local branching and a simple cusp pole are used, not a Fourier expansion. The needed Cousin theorem is proved by Cauchy–Green in P014; the classical sheaf formulas are Wehler Proposition 6.17 and Theorem 6.18. P015 gives the exact sphere-to-plane reduction, including the distinguished exterior chart and the gluing back across infinity. Equivariant sections of flat bundles, finite affine averaging, the graph-period theorem and affine descent have complete direct proofs P003–P007 and P012. P044a supplies the countable-fan extension of the finite-fan gluing in Fulton §1.4, using the affine character charts of §1.3. P045 then proves the unit-action formula chartwise; no finite-type assertion is made for the native fan. No homological theorem of Hatcher or Bredon occurs in this argument, so no irrelevant theorem number is attached to it.

**P055 — Mathematical completion.** The construction uses a normalized triangle coordinate, its marked modular lift, and two affine Cousin problems. The derivative-ratio frame (16) proves the required line degree using only the ramification already present in the scalar lift. A single constant then makes all real period maps invertible. The resulting PeriodPlane and open-center complex structure have the properties stated in P001, with the explicit canonicity qualification P036, the exact C5 input P044, and the complete marked cusp receipt, including the zero integral boundary defect, in P061.

## The marked cusp receipt and its integral boundary defect

**P056 — FREE: the boundary class of a translation.** Let \(E\) be a finite-dimensional real vector space, \(\Lambda\subset E\) a full lattice, \(M:E\to E\) a real-linear automorphism with \(M\Lambda=\Lambda\), and \(d\in E\). Use the affine mapping-torus convention
\[
 A_{M,d}=(\mathbb R\times(E/\Lambda))/
       ((\theta,x)\sim(\theta+1,Mx+d)).
\]
A continuous fibre translation on this mapping torus is given by a continuous map \(\sigma:\mathbb R\to E/\Lambda\) with \(\sigma(\theta+1)=M\sigma(\theta)\). Choose a continuous lift \(\widetilde\sigma:\mathbb R\to E\). Such a lift exists: the quotient by a lattice is locally a homeomorphism on sufficiently small balls; starting at one lift, continue uniquely along compact intervals, and then exhaust the real line. Its integer defect is
\[
 n_{\sigma_\partial}=\widetilde\sigma(\theta+1)-M\widetilde\sigma(\theta)\in\Lambda,
 \qquad
 \partial\sigma=[n_\sigma]\in\Lambda/(I-M)\Lambda.       \tag{30}
\]
The defect is independent of \(\theta\), being a continuous function from a connected space to a discrete lattice. Another lift differs by a constant \(\lambda\in\Lambda\), changing \(n_\sigma\) by \((I-M)\lambda\); hence the class is well defined.

This class is zero exactly when the translation is isotopic to the identity through fibre translations. If it is zero, subtract a lattice vector from the lift so that its defect is exactly zero, and use
\[
 I_u([\theta,x])=[\theta,x+u\widetilde\sigma(\theta)],
 \qquad I_u^{-1}([\theta,x])=[\theta,x-u\widetilde\sigma(\theta)],
 \quad 0\le u\le1.                                   \tag{31}
\]
Exact covariance makes both formulas respect the affine gluing and the lattice. They are jointly continuous. Conversely an isotopy of translations has a lift on \(\mathbb R\times[0,1]\): subdivide compact rectangles into rectangles mapping into evenly covered balls, continue a chosen lift, and use uniqueness on overlaps; simple connectedness of the strip makes the continuation independent of the subdivision. Its defect is a continuous lattice-valued function and is therefore constant. At the identity its class is zero. Applied to the difference of two translations, this also proves that their classes agree exactly when they are translation-isotopic. Every class occurs: take a path on \([0,1]\) from \(0\) to \(n\in\Lambda\), and extend by \(\widetilde\sigma(\theta+1)=M\widetilde\sigma(\theta)+n\). These arguments apply with an additional radius in an interval. They prove the needed elementary covering and isotopy statements directly; no homology-to-isotopy inference is involved.

**P057 — FREE: real boundary sections of a holomorphic affine gauge.** All real period spaces and their complexifications here are finite dimensional, as in P003–P004. Thus a real-linear bijection has continuous inverse, and inversion varies smoothly on the open set of invertible matrices. Retain the hypotheses and polynomial \(k(s)\) of P039, and suppose \(\Pi_s|_E\) is a real-linear isomorphism, denoted \(\Pi_{s,\mathbb R}\). Let \(s=\theta+iy(r)\), where \(y(r)>0\) is a continuous function on an interval and the whole resulting strip lies in the period domain. Set
\[
 F_{\rm aff}(s)=\Pi_sk(s),\qquad
 h_{\rm nat}(\theta,r)=k(\theta),\qquad
 h_{\rm hol}(\theta,r)=\Pi_{s,\mathbb R}^{-1}F_{\rm aff}(s).
\]
The last vector is real; it is not the generally complex vector \(k(s)\). Both real sections satisfy the **same exact** affine law
\[
 h_{\rm nat}(\theta+1,r)=Mh_{\rm nat}(\theta,r)+d,\qquad
 h_{\rm hol}(\theta+1,r)=Mh_{\rm hol}(\theta,r)+d.        \tag{32}
\]
The first follows from the polynomial identity. For the second,
\[
 F_{\rm aff}(s+1)=F_{\rm aff}(s)+\Pi_{s+1}d,\qquad
 \Pi_{s+1,\mathbb R}^{-1}=M\Pi_{s,\mathbb R}^{-1};
\]
apply the latter inverse and use that \(d\) is real. Thus
\[
 \delta(\theta,r)=h_{\rm hol}-h_{\rm nat}
   =\Pi_{s,\mathbb R}^{-1}\bigl(\Pi_s(k(s)-k(\theta))\bigr),
 \qquad \delta(\theta+1,r)=M\delta(\theta,r).           \tag{33}
\]
Its integer defect is literally zero. Matrix inversion proves joint continuity, and smoothness when the data are smooth. P056 supplies a radius-dependent isotopy. This assertion does not require \(\delta\) to remain bounded as \(r\to0\); it is a boundary and punctured-collar assertion, not extension of the gauge through a divisor.

**P058 — CHARGED: the literal peripheral lift in period coordinates.** For the native generators of P016, composition before taking any lattice quotient gives
\[
 A_1c_2=(-1,-3,6,-1)/4,\qquad
 p=A_1c_2+c_1=(1,-1,2,-3)/12,\qquad
 -M_0p=c_0=(-1,1,-1,4)/12.
\]
Therefore the element \(\widetilde a_0=(\widetilde a_1\widetilde a_2)^{-1}\) is exactly
\((s,x)\mapsto(s+1,M_0x+c_0)\). There is no unspecified lattice translate in this equality. In the original-column quotient coordinate \(w=\Pi_sx\), its complex affine formula is
\[
 (s,w)\longmapsto(s+1,w+\alpha(s)),\qquad
 \alpha(s)=\Pi_{s+1}c_0
 =\frac1{12}
   \binom{-s-2-6m(q)+h(q)}{3-s-b(q)+h(q)+m(q)}.        \tag{34}
\]
To verify the formula, put
\[
 a=(-1,1)/12,\quad d_W=(-1,4)/12,\quad
 p_W=B_0a=(1,1)/12.
\]
Then \(c_0=(a,d_W)\) and \(\Pi_{s+1}c_0=C(q)a+d_W-(s+1)p_W\), which expands to (34). Its first real lattice coordinate remains \(-1/12\); passing to the complex quotient has not removed the charge.

In the subtraction convention of P039 the polynomial and its complex image are
\[
 k(s)=\frac1{24}(-2s,2s,s^2-3s,s^2+7s),\qquad
 F_{\rm aff}(s)=s\bigl(C(q)a+d_W\bigr)-\frac{s(s+1)}2p_W.        \tag{35}
\]
They satisfy \(k(s+1)=M_0k(s)+c_0\) and
\(F_{\rm aff}(s+1)-F_{\rm aff}(s)=\alpha(s)\). Hence \(w'=w-F_{\rm aff}(s)\) makes the actual peripheral lift act by \((s,w')\mapsto(s+1,w')\). The equalities are in vector spaces, before exponentiation. An “affine lift on the period-plane family” means precisely this affine action on \(\mathbb C^4/P_s\): the linear part sends \(P_s\) to \(P_{s+1}\), whereas a translation is not required to preserve a linear plane through the origin.

**P059 — CHARGED: the actual boundary comparison being measured.** Fix the native cusp height parameter \(R\ge1/2\). Let \(\theta\) be the increasing mapping-torus variable and \(r\) the native cap radius. The two logarithmic coordinates are
\[
 \sigma=\theta-\frac{i}{2\pi}\log r,\quad
 \varpi=e^{2\pi i\sigma}=re^{2\pi i\theta},\qquad
 s=\theta+\frac{2iR}{r},\quad
 q=e^{2\pi is}=e^{-4\pi R/r}e^{2\pi i\theta}.           \tag{36}
\]
Thus there is no angular reversal or unrecorded phase. Write
\(\Pi^0_\sigma=[-\sigma B_0,I_2]\). The given native collar, in these coordinates, is
\[
 f([\theta,x],r)
   =[(\exp(2\pi i\Pi^0_\sigma(x-k(\theta))),\varpi)].
                                                               \tag{37}
\]
Indeed the native collar adds its specified polynomial
\(-\theta c_0-\theta(\theta-1)Nc_0/2=-k(\theta)\).
Expanding \(2\pi i\Pi^0_\sigma v\) gives
\((2\pi iv_2-v_1\log\varpi,\,2\pi iv_3+v_0\log\varpi)\),
with \(\log\varpi=\log r+2\pi i\theta\), exactly its native logarithmic parametrization.

Choose a sufficiently small open interval of positive radii with compact closure so that all its \(q\)-values lie in the disc of P044. On the corresponding open annulus define the cap comparison \(\mathcal T\) by preserving the **real vector** \(v\) in the ordered native lattice frame:
\[
 [(\exp(2\pi i\Pi^0_\sigma v),\varpi)]
  \longmapsto
 [(\exp(2\pi i\Pi_s v),q)].                            \tag{38}
\]
The brackets on the right refer to the corrected action
\((u,q)\mapsto(uq^{-B_0j}\exp(2\pi iC(q)j),q)\), \(j\in\mathbb Z^2\).
Both period maps restrict to real-linear isomorphisms; their lattice identifications are those of the original \(e_0,e_1,e_2,e_3\), and both obey
\(\Pi_{\xi+1}M_0=\Pi_\xi\).
Consequently (38) is well defined, invertible, and smooth with smooth inverse on that annulus. More explicitly, replacing \(v\) by \(v+\lambda\), \(\lambda\in\Lambda\), translates periods by the displayed lattice action; replacing the logarithm by one more turn replaces \(v\) by \(M_0v\), and covariance makes the exponential unchanged. The inverse real period maps in (2), with local logarithms, give the inverse. The radial function in (36) is strictly increasing, so the base change is also invertible. This constructs the marked annular comparison itself, without assuming a filled comparison.

Let \(e\) denote the given cusp embedding into \(X^\circ\), and let \(G\) be the holomorphic exponential identification obtained from (35):
\[
 G e([\theta,x],r)
   =[(\exp(2\pi i(\Pi_sx-F_{\rm aff}(s))),q)].
\]
Equations (33), (37) and (38) now give the exact boundary identity
\[
 e^{-1}G^{-1}\mathcal T f([\theta,x],r)
       =([\theta,x+\delta(\theta,r)],r).              \tag{39}
\]
To check it before taking quotients, use
\(\Pi_s\delta=F_{\rm aff}(s)-\Pi_sk(\theta)\); substitution in the formula for \(Ge\) gives precisely \(\mathcal T f\). Thus the defect computed next belongs to the actual native collar and the actual holomorphic cusp identification, with the real-period annular comparison (38) fixed. Extending this prescribed annular comparison through the filled cap is the further C5 theorem specified in P061a. No assertion that (38) itself extends to zero is needed here.

**P060 — CHARGED: explicit native lift and zero integral defect.** Put \(y=2R/r\), retain \(a,d_W,p_W\) from P058, and abbreviate
\[
 Z_s=-sB_0+C(q),\qquad
 T(q)=C(q)a+d_W-\tfrac12p_W
 =\frac1{12}\binom{h-6m-\tfrac32}{h+m-b+\tfrac72}.
\]
Direct expansion of (35) at \(s=\theta+iy\) gives
\[
 \begin{split}
 V(\theta,r)&=\Pi_s\bigl(k(s)-k(\theta)\bigr)
            =\tfrac{y^2}{2}p_W+iyT(q),\\
 &=\frac1{24}
   \binom{y^2+iy(2h-12m-3)}
         {y^2+iy(2h+2m-2b+7)}.                       \tag{40}
 \end{split}
\]
For verification before inserting the native constants,
\(k(s)-k(\theta)=iyc_0+(iy(\theta-\tfrac12)-\tfrac12y^2)Nc_0\);
multiplication by \([-sB_0+C,I]\) cancels the terms involving \(iy\theta p_W\), leaving (40).

The real lift in (39) has the following four completely specified real coordinates, grouped according to the original splitting:
\[
 \begin{split}
 \delta_U&=(-yB_0+\operatorname{Im}C(q))^{-1}
                      y\operatorname{Re}T(q),\\
 \delta_W&=\tfrac{y^2}{2}p_W-y\operatorname{Im}T(q)
                  +(\theta B_0-\operatorname{Re}C(q))\delta_U .
 \end{split}                                                   \tag{41}
\]
The inverse exists by the real transversality already proved. Formula (2) applied to (40) proves (41). Since \(q(\theta+1,r)=q(\theta,r)\), both \(T\) and \(C\) are periodic. Therefore
\[
 \delta_U(\theta+1,r)=\delta_U(\theta,r),\qquad
 \delta_W(\theta+1,r)=\delta_W(\theta,r)+B_0\delta_U(\theta,r).
\]
This is exact \(M_0\)-covariance. Let \(\sigma_\partial=\delta\bmod\Lambda\) denote the translation in (39). In particular the integer defect and its class are
\[
 n_{\sigma_\partial}=\delta(\theta+1,r)-M_0\delta(\theta,r)
             =(0,0,0,0),\qquad
 \partial\sigma_\partial=0\in\Lambda/(I-M_0)\Lambda.            \tag{42}
\]
It is also the equality \(c_0-c_0=0\) obtained by subtracting (32); the coordinate computation shows explicitly why no integer vector is hidden in that cancellation.

For completeness the full defect group, not only its charge quotient, is
\[
 (I-M_0)\Lambda=\mathbb Ze_2\oplus\mathbb Ze_3,\qquad
 \Lambda/(I-M_0)\Lambda\xrightarrow{\;\sim\;}\mathbb Z^2,\quad
 [\lambda]\longmapsto(\lambda_0,\lambda_1).            \tag{43}
\]
Indeed \((I-M_0)(z_0,z_1,z_2,z_3)=(0,0,-z_1,z_0)\), so the displayed image is both contained in and contains the two indicated basis vectors. The first two coordinate projection has exactly that kernel and is onto. Thus (42) has value **\((0,0)\)**. The native shear
\(a_\ell(\theta)=(\ell\theta,0,0,-\ell\theta(\theta-1)/2)\)
has defect \(a_\ell(\theta+1)-M_0a_\ell(\theta)=\ell e_0\), giving \((\ell,0)\). For the specified annular comparison (38), the translation component therefore has zero native shear component. The explicit isotopy is (31) with the \(\delta\) of (41); its inverse subtracts the same vector. No lattice correction has been chosen after the calculation to force vanishing.

**P061 — CHARGED theorem: the marked cusp receipt of the native family.** For every admissible constant \(c\) in (21), the same globally constructed PeriodPlane has the following simultaneous outputs after one common shrink of the cusp disc.

| Marked datum | Explicit output |
|---|---|
| Positive primitive peripheral element | \(\widetilde a_0=(\widetilde a_1\widetilde a_2)^{-1}\), \(s=-2/(z-(1+\sqrt2))\), \(s\mapsto s+1\), \(q=e^{2\pi is}\) |
| Integral splitting and exchange | \(\Lambda=\langle e_0,e_1\rangle\oplus\langle e_2,e_3\rangle\); \(N:\Lambda/\ker N\to\ker N\) is \(+B_0\); the logarithmic period coefficient in the original marking is \(-B_0\) |
| Holomorphic remainder of the plane | \(C(q)=\left(\begin{smallmatrix}6m&h\\b-h&m\end{smallmatrix}\right)\), with \(h=\tau+s\), \(m=\mu\), \(b=\beta_c+\tau\) holomorphic at zero; \(e^{-sN}P_s=\operatorname{im}\binom{I_2}{-C(q)}\), and \(C(q)-C(0)=qC_1(q)\) with \(C_1\) holomorphic |
| Normalized vanishing periods | The periods of the actual \(e_2,e_3\) are the two standard complex basis vectors; their independence holds identically |
| Actual affine parabolic lift | Real lift \((s,x)\mapsto(s+1,M_0x+(-1,1,-1,4)/12)\); complex quotient lift (34); holomorphic subtraction gauge (35) |
| Corrected multiplicative action | \((u,q)\mapsto(uq^{-B_0j}\exp(2\pi iC(q)j),q)\), \(j\) the original first-block lattice vector; the fan translation label is \(-B_0j\). Equivalently set \(\lambda=-j\) to recover (27) |
| Boundary comparison and integral class | For the native collar and the annular comparison (38), the boundary map is (39), its real lift is (41), and its defect is \(0\in\Lambda\), hence \((0,0)\) under (43) |
| Uniform control | The same germ disc can be shrunk so that (29) holds for all its nonzero points |

Proof. P019 and P037 give the coordinate, exact remainder, original columns and signed exchange. Taylor factorization gives \(C_1\), and the identity block proves the limiting graph frame has rank two. P058 proves the actual affine lift by composing the native generators before quotienting, and proves its holomorphic gauge. P041 gives the multiplicative action; its two labellings are related by the displayed integral changes. P059 identifies the boundary map itself. P060 computes its full integral defect, and P056 gives the isotopy to the identity. P043 supplies the common quantitative shrink. These arguments use the functions constructed in P021–P031, for every allowed constant, rather than unspecified functions with assumed cusp behavior.

This theorem proves items 1–5 of R03 M024, its punctured identification in item 6, and the four marked conditions of R05 §2.12; the relative filled scope is stated separately in P061a. The germ is explicit in the canonically normalized functions and the admitted constant; no numerical Taylor coefficients are required to determine its holomorphic remainder or the class. The annular comparison is specified, so the zero result is not a claim about an arbitrary unmarked comparison. The filled quotient and extension of the prescribed annular comparison remain separate C5 conclusions. Neither is assumed to prove this annular receipt. In particular the nonholomorphic literal collar observation P052 remains valid.


**P061a — CHARGED scope: the relative filled comparison is a separate antecedent.** P061 proves items 1–5 of R03 M024 and the punctured identification in item 6. It also proves the four marked conditions isolated in R05 §2.12. For the actual native collar and peripheral lift, with the specifically chosen annular real-period comparison (38), the translation in (39) has real lift (41), integer defect zero, and class \((0,0)\) in \(\Lambda/(I-M_0)\Lambda\). Its translation component is therefore isotopic to the identity and has zero native shear component.

This conclusion is relative to (38); it is not an invariant of an arbitrary unmarked cap comparison. Extension of that prescribed annular comparison to a homeomorphism of filled neighborhoods is a further C5 theorem, whose explicit antecedent is the required filled map restricting to (38) near the selected positive-radius boundary. If C5 proves that relative extension, (39) and the isotopy (31) identify its attaching class with the native zero-framing class; the subsequent relative gluing belongs to that filled comparison. No extension of formula (38) itself to radius zero has been proved or is required here. C3's period, open-center and marked annular conclusions do not use that antecedent.

[^provenance]: R01 suggested the two affine problems and described an older modular-form frame; R03 and R06 identified the importance of the correction matrix, the affine cusp shift and the smooth collar. This canonical proof does not consult or cite any result from the old analytic construction as an input, does not transport an old period map, and does not compare with an old threefold. The graph equations are derived from the native matrices in P018. The scalar lift is independently constructed in P021. The new frame (16), the Cousin proof and the cusp calculations establish the remaining steps directly. The synthesis addendum and R03 M024/R05 §2.12 specify the extra receipt P056–P061. The separate C5 draft was read to cross-check conventions; its filling conclusions are not inputs to the boundary calculation here. Generic theorems already extracted into the independent library were inspected for the separate formal-readiness inventory; their statements have no old-center premise.
