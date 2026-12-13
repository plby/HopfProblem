Model: codex (GPT-6). Reasoning effort: xhigh.

# Amendment 2026-10-29 (PuncturedDiscWinding FREE module; N47 review notes)

**AUTHOR CANDIDATE; independent review/re-freeze required.** D3 changes only P031’s proof citation and exposition: the generating endpoint pair uses P028 directly; P029 is retained as a remark. The statement, hypotheses and mathematics are unchanged. Previous textbook SHA-256: `75149fdf8c5c2b3fcf3120969c43200a27f860641f2d36a9f712ea803a158bb0`. No paragraph describes private duplicated implementation helpers; the module hoist requires no textbook change.

---

Historical headers and provenance follow; current authority is the amendment above.

Model: GPT-6 (Codex). Reasoning effort: xhigh.

# N47 return amendment — 2026-10-28 — AUTHOR CANDIDATE

The accepted P001–P026 below remain unchanged. New P027–P032 at the end supply the local positive-generator argument, an elementary simultaneous-conjugacy theorem, existence of the compatible marking, and non-simple-connectedness of the regular locus. The local native multipliers reuse the accepted finite-fillings P008a–P008b. No native convention or paper text is changed. The new paragraphs await the independent Stage-2 review; the accompanying decomposition and typed ledger are author candidates for that review and re-freeze, not an independent GO.

Previous textbook SHA-256: `2ebe5d3f4a8ff778695535980cee8bbfd241aa74410258ffb49262c1a47a9af4`.

---

# K7 — accepted canonical ordinary mathematical proof

Model: GPT-6 (Codex). Reasoning effort: xhigh.

2026-10-21. Accepted after independent ordinary mathematical review with verdict **ACCEPT WITH LISTED CORRECTIONS**. All four required corrections are incorporated; **rejected corrections: none**. This freezes ordinary mathematics only. It does not assert Lean implementation, typed-interface certification, or independent review of the decomposition.

Original draft: [CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_TEXTBOOK_DRAFT.md](CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_TEXTBOOK_DRAFT.md), SHA-256:
`32f5938886a671e1dbdeecee2fea13ff637e2147387cfdab50c19d494b59082a`.

Independent review: [CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_TEXTBOOK_REVIEW.md](CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_TEXTBOOK_REVIEW.md), SHA-256:
`6e83b7bff5312b5d31fe20d0ae27e2d0cf3e68dfa2035d5b10bd4f963badd6a2`.

Corrections incorporated:

1. Exact TeX-interface and companion-paper attribution, with the proposed native dictionary receipt and its downstream scope (P002a, P023, P026).
2. Explicit FREE real/dual transversality, real determinant, symplectic-graph, free-product and quotient-descent statements, and their CHARGED applications (P004a–P004c, P008a–P008b, P014–P016, P025).
3. Explicit native freeness, compact-pair proper discontinuity, separation/countability and exact translation-kernel inputs; period-chart comparison, affine holomorphy, quotient descent and finite-neighborhood restriction (P002, P010a, P022).
4. Exact rebased cusp triple and holomorphic remainder, with both logarithms, small exponential parameters, peripheral circuits and exchange signs (P022a–P022b, P024).

Original labels P001–P026 and P005a are retained. Added sublabels are P002a, P004a–P004c, P008a–P008b, P010a, P021a, and P022a–P022b. P021a includes the review's direct boundary-section verification. The original draft and review remain unchanged. No frozen native convention is changed, and no old analytic construction is an input.

# The native period convention dictionary

**P001 — Conventions and scope.** The native marking remains primary: column basis
\((e_\gamma,e_u,e_w,e_\delta)\) of \(\Lambda\), dual basis
\((\gamma,u,w,\delta)\) of \(V\), rightmost map first, and
\(a_0=(a_1a_2)^{-1}\). **Additional choice, explicitly flagged:** the upper-half-plane presentation below uses the inverse generators
\(b_i=a_i^{-1}\) on the *same* complex orbifold cover \(\mathbb H\); it uses the coordinate character \(\gamma\) and coordinate form \(Q_0\) when displaying its charges and graph equation. The transported signed character and form are separately recorded as \(-\gamma\) and \(-Q_0\). Its peripheral word is \(b_0=(b_1b_2)^{-1}\), with the based conjugacy in P017, rather than the positive native peripheral generator. No new base conjugator or orientation bit is chosen. The fixed marked native period datum is \((c,\text{logarithmic lift})\), with \(\operatorname{Im}c>-d_{\min}\). The acceptance header freezes ordinary mathematics only; no Lean formalization is asserted.

**P002 — Inputs and outputs.** The CHARGED inputs are the following statements, with no old analytic center as an input.

- `CENTER_NATIVE_NOETHER_COMPLEMENT` (K4), outputs **N1**, **N3**, **N4**, **N5**, and the signed charge assertion of **N6**: respectively the invariant character and lattice action; the two normalized alternating forms; the native affine lifts; the cusp monodromy, shift and coinvariant class; and native \(p(0)=-1\). Their precise numerical portions are displayed in P009 and P018. We prove all transport assertions here.
- `LIB_HOLOMORPHIC_GRAPH_NORMALIZATION` (K6), outputs **1–6 in the order listed in synthesis §6**: unique graph normalization, annihilator conversion, block naturality, the Lagrangian locus, real-transversality/signature, and the three-cover typing. The portions needed here are restated and proved in P003–P004 and P008; no unpublished K6 paragraph numbering is presumed.
- Accepted `CENTER_NATIVE_PERIOD_PLANE` (C3), **P019–P022** and **P031**: the marked base, the lower-half-plane scalar lift, its positive cusp coordinate and expansion, and the admissible holomorphic triple. For precision, P031 uses the holomorphic \(\mu\) of C3 P027 and normalized \(\beta\) of C3 P028; these are the functions meant here, with their equations and cusp regularity, not additional existence hypotheses. P010 displays the exact input. The matrix covariance used below is rederived, rather than assumed from C3 P018.

- For the geometric conclusion in P022 we also use the CHARGED geometric native inputs **C3 P019a G1 and G4**: the marked base action is faithful and properly discontinuous, and the affine action of \(\widetilde\Gamma\) on \(\mathbb H\times\mathbb R^4\) is free and properly discontinuous, with exact translation kernel \(\Lambda\). Here proper discontinuity means that for any compact sets \(K,L\) only finitely many group elements satisfy \(gK\cap L\ne\varnothing\). The total spaces are finite-dimensional Hausdorff second-countable manifolds, and all groups are sets. The FREE period-chart, affine-holomorphy and quotient results used are **C3 P004 and P006–P007**, with these hypotheses; **C3 P007a** supplies the exact-kernel fibre interpretation. No quotient theorem requires the action on the base to be free at its elliptic points. P010a records their native instance and P008b records the general descent statement.

The outputs, numbered in the order of the K7 task, are **O1** the involution and all identities (2.28), P011; **O2** the reversible graph conversion and sign identities (2.29)–(2.30), P012–P014; **O3** the reversed peripheral word (2.32), P017; **O4** the transported character, finite charges, residues, conserved forms and cusp data, P015 and P018–P022; **O5** the paper's upper graph and \(D<0\) presentation as a theorem with its exact marking, P023. The numbered equations (2.28), (2.29), (2.30), and (2.32) are retained as requested locators and proved here. Equation (2.31) belongs to K8 and is not asserted here. No special-function identity is needed.

**P002a — Paper and project receipt (outside the mathematical proofs).** In `~/S6-three-steps-V8.tex`, this packet supplies the convention dictionary for “Structure and declared dependencies,” subsection “The analytic import,” Interface `int:analytic-center`, specifically the period and regular-family portions (i)–(ii), lines 345–352, with nondegeneracy interpreted by the indefinite sign condition proved here. The upper row matrix and negative discriminant referred to as (4.1)–(4.2) occur in the companion outer paper, “Three steps to (3,4,∞) and back,” §4.2, available at `~/s6-notes/outer/S6-3-steps-to-infinity-and-back-V1.txt`. The labels (2.28)–(2.30) and (2.32) are the A03 dictionary locators retained in this packet; A03 is not a theorem supplier. The literal positivity wording and original smooth comparison in the TeX interface are not conclusions of this proof.

The proposed future Lean receipt is `Center.Native.PeriodConvention.nativePeriodConventionDictionary` (**a proposed name, not an existing declaration at the reviewed HEAD**). Its mathematical statement is the conjunction O1–O5 for each fixed marked native period datum of P010: the specified integral involution and its identities; the involutive holomorphic graph conversion and its exact sign formula; covariance under the inverse generators and the based peripheral word; the complete character, form, affine-lift, residue and winding transport; and P023's transverse indefinite row plane. The intended downstream consumer is K9's selected native round trip. The receipt retains the native datum and the explicit marking conversion. Closed filling, scalar-modulus recognition, arbitrary-variation recognition and the full analytic-center interface are not conclusions of this packet. The retained collar comparison has the homeomorphism scope of C6 P032.

## General change-of-marking lemmas (FREE)

**P003 — Normalized graphs, annihilators and covariance.** Let \(E_{\mathbb C}=X\oplus W\), with each summand of dimension \(r\), and fix bases. Over a complex manifold \(B\), a holomorphic rank-\(r\) subbundle \(L\subset B\times E_{\mathbb C}^*\) whose restriction to \(W\) is an isomorphism has a unique frame
\[
 \Pi_Z=[Z,I_r].
\]
Its annihilator is \(P_Z=\{(x,-Zx):x\in X\}\). Conversely such a kernel plane projects isomorphically to \(X\), and taking its annihilator returns \(L\). For a constant invertible change of columns
\(S=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), normalization is possible exactly when \(Zb+d\) is invertible, and gives
\[
 [Z,I]S=[Za+c,Zb+d],\qquad
 Z^S=(Zb+d)^{-1}(Za+c).                                      \tag{1}
\]
The new kernel is \(S^{-1}P_Z\). In particular, for an involution it is \(SP_Z\).

*Proof.* A local frame \([B_1,B_2]\) has invertible \(B_2\); multiplying by \(B_2^{-1}\) normalizes it holomorphically. Two normalized frames differing by an invertible left matrix have that matrix equal to \(I\), by their final blocks. Hence they glue uniquely. Solving \(Zx+y=0\) proves the annihilator statement; finite-dimensional duality proves the inverse. Block multiplication proves (1), including its exact invertibility requirement. Finally \([Z,I]Sx=0\) means \(Sx\in P_Z\). If \(A_gP_z=P_{gz}\), annihilation gives \(L_{gz}=L_zA_g^{-1}\). On column covectors this is \(T_g=(A_g^{-1})^{\mathsf t}\). **The pullback by the torus map with matrix \(A_g\) is instead \(A_g^{\mathsf t}\).** ∎

**P004 — Forms and real structures.** Let \(E\) be real of dimension \(2r\), let \(P\subset E_{\mathbb C}\) have dimension \(r\), and let \(S\in\mathrm{GL}(E)\). Then \(P\cap\bar P=0\) if and only if \(SP\cap\overline{SP}=0\). If \(Q\) is a real nondegenerate alternating form, its transported form is
\[
 Q^S=S^{-\mathsf t}QS^{-1}.
\]
The map \(S\) identifies the \(Q\)-Lagrangian plane \(P\) with the \(Q^S\)-Lagrangian plane \(SP\). If \(S^{\mathsf t}QS=-Q\), the latter plane is also Lagrangian for the coordinate form \(Q\). For the Hermitian form \(H_Q(v,w)=iQ(v,\bar w)\),
\[
 H_Q(Sv,Sw)=-H_Q(v,w),
\]
so its two signature indices are exchanged. Signature \((r/2,r/2)\), when defined, is preserved.

*Proof.* Realness of \(S\) makes it commute with conjugation. Pulling the displayed transported form back by \(S\) gives \(Q\). The remaining statements follow by evaluating on pairs of vectors; multiplying a Hermitian form by \(-1\) exchanges positive and negative subspaces. No positivity is assumed. ∎

**P004a — Real periods, kernel transversality and dual transversality (FREE).** Let \(E\) be a real vector space of dimension \(2r\) and let \(\Pi:E_{\mathbb C}\to\mathbb C^r\) be a surjective complex-linear map, with \(P=\ker\Pi\). Then the following are equivalent: \(\Pi|_E\) is a real-linear isomorphism; \(P\cap\bar P=0\); and, for the annihilator \(L=P^0\subset E_{\mathbb C}^*\), \(L\cap\bar L=0\).

*Proof.* A real vector in \(P\) lies in \(P\cap\bar P\). Conversely, that intersection is stable under conjugation. The real and imaginary parts of any nonzero vector in it belong to \(P\cap E\), and at least one is nonzero. Thus \(P\cap\bar P=0\) is equivalent to \(\ker(\Pi|_E)=0\); equal finite real dimensions make injectivity equivalent to bijectivity. Conjugation of a covector means \(\bar\ell(v)=\overline{\ell(\bar v)}\), so \(\bar L=(\bar P)^0\). Consequently
\[
 L\cap\bar L=(P+\bar P)^0.
\]
A subspace of a finite-dimensional vector space has zero annihilator exactly when it is the entire space. Surjectivity of \(\Pi\) gives \(\dim_{\mathbb C}P=r\), so the dimension formula makes \(P+\bar P=E_{\mathbb C}\) equivalent to \(P\cap\bar P=0\). This proves all equivalences. In bases, a nonzero real determinant of \(\Pi|_E\) therefore proves both transverse-plane statements. ∎

**P004b — The real determinant of a complex matrix (FREE).** For an invertible complex \(r\times r\) matrix \(R\),
\[
 \det_{\mathbb R}R=\det_{\mathbb C}R\,
                    \det_{\mathbb C}\bar R=|\det_{\mathbb C}R|^2.
\]
*Proof.* Complexifying the underlying real-linear map splits it into its complex and conjugate summands, with matrices \(R\) and \(\bar R\). Determinants commute with scalar extension and multiply on direct sums. The determinant polynomial has integer coefficients, so \(\det\bar R=\overline{\det R}\), proving the formula. ∎

**P004c — Symplectic graphs and Hermitian signature (FREE).** In a real symplectic vector space of dimension \(2r\), choose a symplectic basis \(a_1,\ldots,a_r,b_1,\ldots,b_r\), with \(Q(a_i,b_j)=\delta_{ij}\). For a complex matrix \(\Omega\), the independent vectors \(v_j=a_j-\sum_k\Omega_{kj}b_k\) span a half-dimensional graph, and
\[
 Q(v_i,v_j)=\Omega_{ji}-\Omega_{ij}.
\]
Hence the graph is Lagrangian precisely when \(\Omega\) is symmetric. In that case the Hermitian form has matrix
\[
 iQ(v_i,\bar v_j)=-2\operatorname{Im}(\Omega)_{ij}.
\]
*Proof.* Only the two cross terms survive, since each of the spans of the \(a_i\) and \(b_i\) is isotropic. These cross terms are \(-\Omega_{ij}\) and \(\Omega_{ji}\). With conjugation in the second slot they are \(-\bar\Omega_{ij}\) and \(\Omega_{ji}\), whose sum, multiplied by \(i\), is the second display when \(\Omega\) is symmetric. For a real symmetric \(2\times2\) matrix a negative determinant gives two nonzero eigenvalues of opposite signs, by real symmetric diagonalization and their product. Thus that determinant criterion yields Hermitian signature \((1,1)\). No positive-definiteness or integral unimodularity is required. ∎

**P005 — Affine lifts under an involution and generator inversion.** Let a group act linearly on a real vector space \(E\) preserving a lattice \(\Lambda\). Suppose an affine lift \(F_i(x)=A_ix+c_i\) satisfies \(F_i^{m_i}=t_{v_i}\), where \(m_i>0\) and \(v_i\in\Lambda\), and let \(S\in\mathrm{GL}(E)\) satisfy \(S\Lambda=\Lambda\), \(S^2=I\), \(SA_iS=A_i^{-1}\). Then
\[
 SF_iS(x)=A_i^{-1}x+Sc_i,\qquad
 F_i^+:=SF_i^{-1}S(x)=A_ix-SA_i^{-1}c_i,
\]
\[
 (SF_iS)^{m_i}=t_{Sv_i},\qquad (F_i^+)^{m_i}=t_{-Sv_i}.       \tag{2}
\]
When \(A_ic_i=c_i\), the shift in \(F_i^+\) is simply \(-Sc_i\).
If the real-linear functional \(\chi:E\to\mathbb R\) is invariant under the linear action and satisfies \(\chi S=-\chi\), the charges relative to the *retained* function \(\chi\) change as
\[
 \chi(Sv_i)=-\chi(v_i),\qquad \chi(-Sv_i)=\chi(v_i).
\]
Relative to the transported function \(\chi^S=\chi S^{-1}\), the raw vectors \(Sv_i\) retain their charges, and the inverse-lift vectors \(-Sv_i\) have their negatives.

*Proof.* The inverse of \(x\mapsto Ax+c\) is \(x\mapsto A^{-1}x-A^{-1}c\). Conjugation commutes with products and inverses and sends \(t_v\) to \(t_{Sv}\). This proves (2); evaluating the functions gives the charge statements. This lemma concerns the affine extension, not just the linear representation. ∎

**P005a — Marked extension transport.** Let a group act on an abelian group \(L\), let \(\chi:L\to\mathbb Z\) be an invariant homomorphism, and let \(\chi(s)=1\). Write \(\eta_g=A_gs-s\), \(\ell_i=\chi(v_i)\), and \(k_i=v_i-\ell_i s\). Under an isomorphism \(S:L\to L'\), the action becomes \(SA_gS^{-1}\), the character becomes \(\chi S^{-1}\), the splitting becomes \(Ss\), and the cocycle and kernel vectors become \(S\eta_g,Sk_i\). The charges remain \(\ell_i\). Applying \(S\) to each displayed defining equality proves all assertions. They hold simultaneously, so no uncoupled choice of kernel representatives occurs.

**P006 — Inverting a based peripheral word and its translation class.** In any group, put \(g=(a_1a_2)^{-1}\), \(b_i=a_i^{-1}\). Then
\[
 (b_1b_2)^{-1}=a_2a_1=a_1^{-1}g^{-1}a_1.                   \tag{3}
\]
For a representation \(\rho\) on an abelian group \(L\), a cocycle \(\lambda_{xy}=\lambda_x+\rho(x)\lambda_y\) satisfies
\[
 \lambda_{g^{-1}}=-\rho(g)^{-1}\lambda_g,
\]
\[
 \lambda_{h g^{-1}h^{-1}}
 =(I-\rho(hg^{-1}h^{-1}))\lambda_h
       -\rho(h)\rho(g)^{-1}\lambda_g.                     \tag{4}
\]
Thus on the corresponding coinvariants, inversion and rebasing carry a class by \(-\rho(h)\rho(g)^{-1}\). These formulas also describe reversal and rebasing of a mapping-torus translation section with lifted boundary relation \(E(1)=ME(0)+\lambda\).

*Proof.* Expand inverses of products to obtain (3). The cocycle equation at \(gg^{-1}\) gives the first formula, and two further applications give (4). The first term of (4) lies in the image of \(I-\rho(hg^{-1}h^{-1})\), so vanishes in coinvariants. For a section, reversing the boundary relation gives \(E(0)=M^{-1}E(1)-M^{-1}\lambda\); a linear change of basepoint then gives the same formula. ∎

**P007 — An imaginary-part identity.** If \(t,z\in\mathbb C\), \(\operatorname{Im}t\ne0\), then
\[
 \operatorname{Im}(z^2/t)+
 \frac{(\operatorname{Im}(z/t))^2}{\operatorname{Im}t/|t|^2}
 =\frac{(\operatorname{Im}z)^2}{\operatorname{Im}t}.            \tag{5}
\]
*Proof.* Write \(t=a+ib\), \(z=c+ie\). Multiplication by \(b(a^2+b^2)\) reduces (5) to
\[
 b[2ace-b(c^2-e^2)]+(ae-bc)^2=e^2(a^2+b^2),
\]
whose two sides agree on expansion. The proof covers either sign of \(b\). ∎

**P008 — Pullback to a universal cover.** Let \(Y\to U\) be a holomorphic covering of connected Riemann surfaces, and let \(\widetilde U\to U\) be a simply connected universal cover. Choosing points of both covers over one basepoint gives a unique covering lift \(\widetilde U\to Y\). It is holomorphic: locally it is the composite of the universal-cover projection with an inverse sheet of \(Y\to U\). Holomorphic graph bundles, their normalized frames, and identities among them pull back along this map. If the bundle is the restriction of one on a larger surface containing \(Y\), its existing extension is retained as additional data. None of this makes \(Y\) simply connected. Existence and uniqueness of the lift follow from the covering-space lifting theorem, since the fundamental group of \(\widetilde U\) is trivial; uniqueness of a normalized pulled-back graph is P003.

**P008a — Factor inversion on a free product of cyclic groups (FREE).** For any set-indexed family of cyclic groups, inversion on each factor is an involutive homomorphism, since each factor is abelian. By the free-product universal property these homomorphisms extend to an endomorphism \(\phi\) of their free product. Its square restricts to the identity on every factor, hence is the identity by the same universal property. Therefore \(\phi\) is an automorphism and is its own inverse. This is factorwise inversion, not inversion of arbitrary words: the latter reverses product order. Equality of homomorphisms on the factors likewise suffices for equality on the free product. ∎

**P008b — Free proper quotients and equivariant biholomorphism descent (FREE).** Let set-sized discrete groups \(G,G'\) act by biholomorphisms on finite-dimensional Hausdorff second-countable complex manifolds \(X,X'\). Suppose both total-space actions are free and properly discontinuous in the compact-pair sense of P002. Then the orbit spaces are Hausdorff second-countable complex manifolds, with quotient maps locally biholomorphic. If \(j:X\to X'\) is a biholomorphism and \(\theta:G\to G'\) a group isomorphism such that \(j(gx)=\theta(g)j(x)\), then \([x]\mapsto[j(x)]\) is a biholomorphism of orbit spaces. If \(G'=jGj^{-1}\), freeness and compact-pair proper discontinuity of the second action follow from those of the first. An invariant base map is respected whenever it is respected upstairs; no freeness assumption on a separate base action is needed.

*Proof.* This is the quotient theorem of C3 P007 together with its naturality, which can be seen directly. Around a point choose a neighborhood with compact closure. Only finitely many translates return to the closure. For every nonidentity element among them, freeness separates the point from its translate; shrinking finitely many times gives a neighborhood disjoint from every nonidentity translate. The orbit projection restricts to a homeomorphism there. On overlaps two lifts differ locally by one group element, so the transported complex charts have holomorphic transition maps. To separate distinct orbits choose neighborhoods with compact closures of two representatives. There are finitely many possible intersecting translates, none taking the first representative to the second; shrink both neighborhoods to exclude all of them. Their quotient images are disjoint. The quotient map is open, and the images of a countable basis form a countable basis. This proves the stated separation and countability as well as the atlas.

Equivariance makes \([x]\mapsto[j(x)]\) well-defined. Applying \(j^{-1}\) and \(\theta^{-1}\) defines its inverse. In the local quotient charts just constructed, its expression is a restriction of \(j\), followed if necessary by a deck transformation; thus it and its inverse are holomorphic. Compact sets pull back to compact sets under \(j\), and the group isomorphism identifies their transporter sets, proving preservation of proper discontinuity. Freeness follows by conjugation. The assertion about a base map follows from its upstairs equality. ∎

## Native substitutions (CHARGED)

**P009 — Lattice, forms and finite marking.** In the bases of P001 the native data are
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},\quad
 A_2=\begin{pmatrix}1&0&0&0\\0&0&-1&0\\-6&1&0&0\\3&0&1&1\end{pmatrix},
\]
\[
 M_0=(A_1A_2)^{-1}=\begin{pmatrix}1&0&0&0\\0&1&0&0\\0&1&1&0\\-1&0&0&1\end{pmatrix},
 \quad B_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\]
\[
 \gamma(x)=x_0,\quad v_1=(1,2,-4,0),\quad v_2=(-1,-3,3,0),
 \quad c_1=v_1/3,\quad c_2=v_2/4.
\]
Here \(A_1^3=A_2^4=I\), \(A_iv_i=v_i\), and \(\gamma A_i=\gamma\). These are the native identities in `Center/Native/Lattice.lean`, also the numerical parts of K4 N1 and N4. The form portion of K4 N3 is
\[
 Q_\Lambda=\begin{pmatrix}0&0&0&6\\0&0&1&0\\0&-1&0&0\\-6&0&0&0\end{pmatrix},\quad
 Q_0=\begin{pmatrix}0&0&0&1\\0&0&6&0\\0&-6&0&0\\-1&0&0&0\end{pmatrix},
 \quad Q_\Lambda=-6Q_0^{-1}.
\]
In particular \(Q_0(\gamma,\delta)=1\) and
\(q=u\wedge w+6\gamma\wedge\delta\) represents \(Q_\Lambda\);
\(\mathrm{vol}=\gamma\wedge u\wedge w\wedge\delta\).
Matrices, vectors and the character are extended to \(E=\Lambda\otimes\mathbb R\) or its complexification when required. We use no rescaling to a unimodular form. The elementary identities used in this text can all be checked from these displayed matrices.

**P010 — The native holomorphic datum.** Write \(p(z)=(t(z),u(z),v(z))=(\tau,\mu,\beta+c)\), where the scalar letters here are graph coordinates (the basis covector \(u\) in P009 is a different typed object). The C3 inputs of P002 give holomorphic functions on all of \(\mathbb H\), with
\[
 \Pi(p)=\begin{pmatrix}6u&t&1&0\\v&u&0&1\end{pmatrix},\qquad
 d(p)=\operatorname{Im}v-6\frac{(\operatorname{Im}u)^2}{\operatorname{Im}t},
 \qquad \operatorname{Im}t<0,\quad d(p)>0.                  \tag{6}
\]
Their equations are \(p(a_i z)=f_i(p(z))\), where
\[
 f_1(t,u,v)=\left(\frac{t-1}{t},\frac{1-u}{t},v+2-\frac{6(1-u)^2}{t}\right),\quad
 f_2(t,u,v)=\left(-\frac1t,1+\frac ut,v-3-\frac{6u^2}{t}\right). \tag{7}
\]
For the positive native coordinate \(\zeta\),
\[
 \zeta(a_0z)=\zeta(z)+1,\quad q_{\rm cusp}=e^{2\pi i\zeta},\quad
 t=-\zeta+h(q_{\rm cusp}),\quad u=m(q_{\rm cusp}),\quad
 v=\zeta-h(q_{\rm cusp})+b(q_{\rm cusp})+c,                 \tag{8}
\]
where \(h,m,b\) are holomorphic at zero and \(b(0)=0\). The parameter and logarithmic lift are retained, not chosen again during conversion.

The cover in this statement is the orbifold cover \(\mathbb H\). Its regular locus \(\mathbb H^\circ\) deletes the finite fixed points and their translates, and covers the regular coarse base \(U\), which deletes their coarse values. Apply P008 with \(Y=\mathbb H^\circ\) to pull back to \(\widetilde U\). The extension on all of \(\mathbb H\) remains part of the datum; graph normalization requires no simply connectedness.

For completeness the equations imply native plane covariance directly: multiplication gives
\[
 \Pi(f_i(p))A_i=R_i(p)\Pi(p),\quad
 R_1=\begin{pmatrix}-1/t&0\\(1-u)/t&1\end{pmatrix},\quad
 R_2=\begin{pmatrix}1/t&0\\-u/t&1\end{pmatrix}.              \tag{9}
\]
The row combinations for \(i=1\) are \(-t^{-1}\) times row one and row two plus \((1-u)t^{-1}\) times row one; for \(i=2\) they are \(t^{-1}\) times row one and row two minus \(u t^{-1}\) times row one. Comparing their four entries proves (9). Consequently \(A_i\ker\Pi(p(z))=\ker\Pi(p(a_i z))\). The given matrix orders and uniqueness in P003 imply \(f_1^3=f_2^4=1\) on either half-plane graph region. Substitution also gives \(f_1f_2(t,u,v)=(t+1,u,v-1)\), hence native \(a_0\) acts by \((t-1,u,v+1)\).

**P010a — Native geometric input for the quotient comparison (CHARGED).** In addition to P010's analytic datum, retain the base action and affine extension of C3 P019a G1/G4. The literal total space \(\mathbb H\times\mathbb R^4\) is a finite-dimensional Hausdorff second-countable manifold. The group \(\widetilde\Gamma\), generated by the lattice translations and the two preferred lifts of P009, acts freely and with finite compact-pair transporters. Its projection to the faithful marked base action fits into
\[
 1\longrightarrow\Lambda\longrightarrow\widetilde\Gamma
   \longrightarrow\Gamma\longrightarrow1,
\]
with kernel exactly all integral translations. These are established native geometric inputs, not consequences of the period matrix alone. The finite base stabilizers are allowed; it is the action on the total space that is free. C3 P004 gives the period charts when the real period maps are invertible, P006 supplies affine holomorphy, and P007–P007a give the complex quotient and the exact-kernel fibre interpretation. P022 verifies the hypotheses for the particular comparison, and uses P008b to descend it.

**P011 — O1: the integral involution.** Define
\[
 J=\begin{pmatrix}-1&0&0&0\\-6&0&-1&0\\6&-1&0&0\\0&1&1&1\end{pmatrix}.
\]
Then
\[
 \boxed{J^2=I,\quad\det J=1,\quad JA_i=A_i^{-1}J\ (i=1,2),\quad
 J^{\mathsf t}Q_\Lambda J=-Q_\Lambda,\quad\gamma J=-\gamma.} \tag{2.28}
\]
In addition, \(Je_\delta=e_\delta\) and \(JQ_0J^{\mathsf t}=-Q_0\).

*Proof.* Its action is
\[
 J(x_0,x_1,x_2,x_3)=(-x_0,-6x_0-x_2,6x_0-x_1,x_1+x_2+x_3).
\]
Applying this formula twice returns \(x\). Expansion in the first row and last column gives \(\det J=(-1)\det\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)=1\). Substituting the displayed action and the two matrices of P009 gives \(A_iJA_i=J\); multiplication by \(A_i^{-1}\) gives the asserted intertwining. To check the form without any inverse-form convention, substitute into
\[
 Q_\Lambda(x,y)=x_1y_2-x_2y_1+6(x_0y_3-x_3y_0).
\]
The first pair becomes
\(6x_0y_1-6x_1y_0-6x_2y_0+6x_0y_2+x_2y_1-x_1y_2\);
the second becomes
\(-6x_0y_1-6x_0y_2-6x_0y_3+6x_1y_0+6x_2y_0+6x_3y_0\).
Their sum is \(-Q_\Lambda(x,y)\). The first coordinate gives \(\gamma J=-\gamma\), and the last column gives \(Je_\delta=e_\delta\). Inverting the form identity and using \(J^{-1}=J\), \(Q_0=-6Q_\Lambda^{-1}\), proves the dual identity. ∎

**P012 — O2: the normalized graph conversion.** For \(t\ne0\), define
\[
 \boxed{T=\frac1t,\qquad U=1+\frac{u-1}{t},\qquad
 B=-v-6+\frac{6(1-u)^2}{t}.}                            \tag{2.29}
\]
Let \(\mathcal C(t,u,v)=(T,U,B)\). Then
\[
 \Pi(\mathcal C(p))=R_J(p)\Pi(p)J,\qquad
 R_J(p)=\begin{pmatrix}-1/t&0\\(1-u)/t&1\end{pmatrix},    \tag{10}
\]
and \(\mathcal C^2=\mathrm{id}\) on \(t\ne0\).

*Proof.* The two blocks of \(\Pi(p)J\) are
\[
 \left[\begin{matrix}6-6u-6t&-1\\-v-6u&1\end{matrix}\right],\qquad
 K_J=\begin{pmatrix}-t&0\\1-u&1\end{pmatrix}.
\]
The latter has determinant \(-t\) and inverse \(R_J\). Multiplication of the first block by that inverse yields
\(\left(\begin{smallmatrix}6+6(u-1)/t&1/t\\-v-6+6(1-u)^2/t&1+(u-1)/t\end{smallmatrix}\right)\), proving (10) by P003. A second multiplication by \(J\) restores the original row plane; its final block can again be normalized since \(T=1/t\ne0\). Uniqueness of normalization proves \(\mathcal C^2=\mathrm{id}\). In particular the inverse formulas are literally (2.29) with \((t,u,v)\) and \((T,U,B)\) interchanged. ∎

**P013 — The discriminant and its exact sign.** Define the upper-coordinate discriminant by
\[
 D(T,U,B)=\operatorname{Im}B-6\frac{(\operatorname{Im}U)^2}{\operatorname{Im}T}.
\]
Whenever \(\operatorname{Im}t\ne0\),
\[
 \boxed{\operatorname{Im}T=-\frac{\operatorname{Im}t}{|t|^2},\qquad
 D(\mathcal C(p))=-d(p).}                              \tag{2.30}
\]
*Proof.* The formula for \(\operatorname{Im}(1/t)\) gives the first equality. Put \(z=1-u\). Then \(U=1-z/t\), and the definition of \(B\) gives
\[
 D=-\operatorname{Im}v+6\left(\operatorname{Im}(z^2/t)
       +\frac{(\operatorname{Im}(z/t))^2}{\operatorname{Im}t/|t|^2}\right).
\]
Apply P007 and use \((\operatorname{Im}(1-u))^2=(\operatorname{Im}u)^2\). ∎

**P014 — Biholomorphism of the two graph regions.** The map \(\mathcal C\) is a biholomorphism
\[
 \mathcal D_-:=\{\operatorname{Im}t<0,\ d(t,u,v)>0\}
 \longleftrightarrow
 \mathcal D_+:=\{\operatorname{Im}T>0,\ D(T,U,B)<0\}.
\]
It is holomorphic because its only denominator is \(t\), it carries these regions to each other by P013, and its holomorphic inverse is itself by P012. For the real period map with output order \((\Re z_1,\Im z_1,\Re z_2,\Im z_2)\), expansion along the two real identity columns gives
\[
 \det\Pi(p)_{\mathbb R}=\operatorname{Im}t\,d(p),\qquad
 \det\Pi(\mathcal C(p))_{\mathbb R}
       =\frac{\det\Pi(p)_{\mathbb R}}{|t|^2}<0.             \tag{11}
\]
This also follows from (10) and the FREE determinant identity P004b, since the complex left multiplier has real determinant \(|\det R_J|^2\), while \(\det J=1\). The identity block makes \(\Pi\) surjective; (11) makes its restriction to the real space invertible. The FREE equivalences P004a therefore prove transversality of both its kernel plane and its annihilator row plane, before and after conversion. In the symplectic basis \((e_u,e_\gamma/6;e_w,e_\delta)\), the symmetric matrix is
\(\left(\begin{smallmatrix}t&u\\u&v/6\end{smallmatrix}\right)\); its imaginary determinant is \(\operatorname{Im}t\,d/6<0\). Thus the two real eigenvalues have opposite signs. Apply the FREE symplectic-graph formula P004c: the graph Hermitian matrix is \(-2\operatorname{Im}\Omega\). Therefore the graph Hermitian form has signature \((1,1)\). Alternatively apply P004 to the native signature. The inequality \(D<0\) is not a positivity condition.

**P015 — O4, forms and plane carriers.** For the native kernel plane \(P_z=\ker\Pi(p(z))\), set
\[
 P_z^+=JP_z,\qquad L_z^+=(P_z^+)^\perp
       =\operatorname{rowspan}\Pi(\mathcal C(p(z)))\subset V_{\mathbb C}.
\]
Here \(\perp\) means annihilator under evaluation, not an orthogonal complement for \(Q_0\). By P004a and P014, \(P_z^+\cap\overline{P_z^+}=0\) implies \(L_z^+\cap\overline{L_z^+}=0\); thus the transverse row-plane assertion follows from the real determinant, not from isotropy alone. The column map on covectors is \(J^{-\mathsf t}=J^{\mathsf t}\). The transported forms on the two carriers are
\[
 Q_\Lambda^J=J^{\mathsf t}Q_\Lambda J=-Q_\Lambda,\qquad
 Q_0^J=JQ_0J^{\mathsf t}=-Q_0.                             \tag{12}
\]
The same row plane is isotropic for either sign of \(Q_0\). Indeed, for a general normalized block \(Z=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), the two kernel basis vectors have \(Q_\Lambda\)-pairing \(a-6d\); the two row vectors have \(Q_0\)-pairing \(a-6d\) as well. This proves the asserted source shape and Lagrangian statement directly. The Hermitian matrix on the row frame of \(\Pi(t,u,v)\) is explicitly
\[
 i\Pi Q_0\bar\Pi^{\mathsf t}
 =\begin{pmatrix}-12\operatorname{Im}t&-12\operatorname{Im}u\\
                  -12\operatorname{Im}u&-2\operatorname{Im}v\end{pmatrix}.
\]
Its determinant is \(24\operatorname{Im}t\,d\), negative in either graph region, which proves the row-plane signature \((1,1)\) as well. Pullback sends \(q\) to \(-q\), while sending \(\mathrm{vol}\) to \(\mathrm{vol}\), since \(\det J=1\). Consequently \(q\wedge q=12\,\mathrm{vol}\) is preserved but cannot detect the form sign. A row-frame change alone would leave \(P_z\) unchanged; (10) changes it to \(JP_z\).

**P016 — Inverse-generator covariance.** Apply the FREE factor-inversion theorem P008a to \(\Gamma=C_3*C_4\). Its automorphism \(\phi\), defined by \(\phi(a_i)=a_i^{-1}\), is involutive. The intertwining identities extend from the generators to
\[
 JA_gJ=A_{\phi(g)}.
\]
It follows that \(P^+_{a_i z}=A_i^{-1}P_z^+\) and
\(P^+_{b_i z}=A_iP_z^+\), where \(b_i=a_i^{-1}\). On graph coordinates this is
\[
 \mathcal C f_i=f_i^{-1}\mathcal C,\qquad
 (T,U,B)(b_i z)=f_i((T,U,B)(z)).                           \tag{13}
\]
*Proof.* Apply \(J\) to the covariance proved in P010 and use P011. The inverse-base equation follows by replacing \(z\) by \(a_i^{-1}z\). The graph equations follow uniquely from P003 and (9); all denominators remain nonzero in the corresponding half-plane. The row-plane equation is \(L^+_{b_i z}=L_z^+A_i^{-1}\), or column-covector transport by \(T_i=(A_i^{-1})^{\mathsf t}\). ∎

**P017 — O3: the peripheral word and its orientation.** The inverse generators have
\[
 \boxed{b_0=(a_1^{-1}a_2^{-1})^{-1}=a_2a_1
                =a_1^{-1}a_0^{-1}a_1.}                    \tag{2.32}
\]
This is P006, applied to the literal based generators. If the native cusp is at \(w_*\), the \(b_0\)-cusp is at \(a_1^{-1}w_*\). On its horoball put \(\zeta_b(z)=\zeta(a_1z)\). Then
\[
 \zeta_b(b_0z)=\zeta_b(z)-1.                               \tag{14}
\]
Thus \(e^{2\pi i\zeta_b}\) remains a holomorphic cusp parameter, but its *positive* circuit is \(b_0^{-1}\). Calling \(b_0\) positive would change the peripheral orientation. By (13), in the upper graph coordinates the word \(b_0\) acts as \((T,U,B)\mapsto(T-1,U,B+1)\). It is consistent with (14); the upper-half-plane scalar is not being required to transform by \(T\mapsto T-1\) along the original positive native circuit. In particular neither \(JA_gJ=A_g^{-1}\) for arbitrary \(g\) nor \(JM_0J=M_0^{-1}\) is asserted: directly,
\[
 JM_0J=A_2A_1=A_1^{-1}M_0^{-1}A_1.                        \tag{15}
\]
Generator inversion is an automorphism here, whereas taking the inverse of an arbitrary group element reverses product order.

**P018 — O4, finite vectors, signed characters and residues.** Let \(F_i(x)=A_ix+c_i\) be the preferred native affine lifts. P005 applies because \(A_ic_i=c_i\). Direct substitution gives
\[
 Jv_1=-v_1-2e_\delta,\qquad Jv_2=-v_2.
\]
The preferred inverse-generator lifts \(F_i^+=JF_i^{-1}J\) have linear matrices \(A_i\), shifts
\[
 c_1^+=\frac{v_1+2e_\delta}{3},\qquad c_2^+=\frac{v_2}{4},
\]
and powers \((F_1^+)^3=t_{v_1+2e_\delta}\), \((F_2^+)^4=t_{v_2}\).
The charge distinctions are exactly:

| Presentation | Finite power vectors | Character used | Finite charges |
|---|---|---|---|
| Native | \(v_1,v_2\) | \(\gamma\) | \((1,-1)\) |
| Raw \(J\) transport | \(Jv_1,Jv_2\) | transported \(\gamma^J=-\gamma\) | \((1,-1)\) |
| Raw \(J\), coordinate character | \(Jv_1,Jv_2\) | \(\gamma\) | \((-1,1)\) |
| \(J\) and inverse lifts | \(-Jv_1,-Jv_2\) | \(\gamma\) | \((1,-1)\) |
| \(J\) and inverse lifts | \(-Jv_1,-Jv_2\) | transported \(-\gamma\) | \((-1,1)\) |

In the admissible filling representatives \(v_i+r_ie_\delta\), the simultaneous \(J\)/inverse-lift operation is
\[
 (r_1\bmod3,r_2\bmod4)\longmapsto(2-r_1\bmod3,-r_2\bmod4). \tag{16}
\]
It is an involution and sends the native zero pair to \((2,0)\). This follows from \(Je_\delta=e_\delta\). No assertion of equality with the zero-residue filling, or of an extension of a residue-normalizing gauge over a fixed cap, is used.

**P019 — The affine cusp, deck character and native signed charge.** Let \(F_0=(F_1F_2)^{-1}\). The native cusp has linear part \(M_0\) and shift
\[
 c_0=-M_0(A_1c_2+c_1)=\frac{(-1,1,-1,4)}{12}.             \tag{17}
\]
Raw \(J\) transport at the same based native cusp has linear part \(JM_0J\) of (15) and shift
\(Jc_0=(1,7,-7,4)/12\). With the inverse-generator lifts, however,
\[
 F_0^+=(F_1^+F_2^+)^{-1}=JF_2F_1J,
\]
so its base word is \(b_0\), its linear part is again \(M_0\), and
\[
 c_0^+=-M_0(A_1c_2^++c_1^+)
       =c_0-\tfrac23e_\delta=\frac{(-1,1,-1,-4)}{12}.       \tag{18}
\]
*Proof.* Use the inverse affine-composition formula of P005. Since \(c_2^+=c_2\), \(c_1^+=c_1+2e_\delta/3\), and \(M_0e_\delta=e_\delta\), the second equality follows without another matrix multiplication. The product expression follows from inverting \((JF_1^{-1}J)(JF_2^{-1}J)\). ∎

For clarity the additive deck character on an affine lift \(x\mapsto Ax+c\) is \(\kappa=12\gamma(c)\). It is a homomorphism because \(\gamma A=\gamma\). On integral translations it is \(12\gamma(\lambda)\), and on native \((F_1,F_2,F_0)\) it is \((4,-3,-1)\); hence it is integral on their generated deck group. Raw conjugation by \(J\), measured with \(\gamma\), negates it; conjugation plus inversion of the finite lifts restores the values \((4,-3,-1)\) on \((F_1^+,F_2^+,F_0^+)\). The transported character is the negative of this coordinate character. In the fixed native marking, independently of any conversion,
\[
 p(\ell_0)=12\ell_0-4\gamma(v_1)-3\gamma(v_2)=12\ell_0-1,
 \qquad p(0)=-1.                                         \tag{19}
\]
This is K4 N6, already `Center.Native.p_eq` and `p_zero`. At zero framing the new preferred cusp lift also has coordinate character \(-1\), by (18). That numerical agreement is a proved transport receipt, not a replacement of the signed native convention or a claim that the entire marked fillings are identical.

**P020 — The Noether presentation transports jointly.** Apply the FREE lemma P005a to the native marked extension. In our inverse-generator presentation, retaining the coordinate character \(\gamma\), a normalized splitting is
\[
 s^+=-Js,\qquad \gamma(s^+)=1,
\]
\[
 \eta^+_{b_i}=-J\eta_{a_i^{-1}},\qquad
 k_i^+=-Jk_i,\qquad \ell_i^+=\ell_i.                       \tag{20}
\]
Indeed \(A_iJ=JA_i^{-1}\), and
\(-Jv_i=(-Jk_i)+\ell_i(-Js)\). If the original splitting is \(s=e_\gamma\), then \(s^+=e_\gamma+6e_u-6e_w\). Expressing the new presentation at \(e_\gamma\) is therefore a simultaneous splitting change, not an independent change of the marked vectors. No quotient of the cocycle that loses the coupled \(k_i\) is taken.

**P021 — Full winding class under reversal and rebasing.** The native coinvariants are
\[
 \Lambda/(I-M_0)\Lambda\cong\mathbb Z^2,\qquad
 [(x_0,x_1,x_2,x_3)]\longmapsto(x_0,x_1),                 \tag{21}
\]
since \((M_0-I)x=(0,0,x_1,-x_0)\), so its integral image is exactly
\(\mathbb Ze_w\oplus\mathbb Ze_\delta\).
Raw transport sends \([\lambda]\) to \([J\lambda]\) in the coinvariants for \(JM_0J\); it is not a map into the unchanged quotient without rebasing. After inversion and the conjugacy of (2.32), P006 gives the map represented by
\[
 -A_1JM_0^{-1}\lambda\equiv -A_1J\lambda
                       \pmod{(I-M_0)\Lambda}.              \tag{22}
\]
To verify its type, set \(C=A_1J\). Equation (15) implies \(CM_0C^{-1}=M_0^{-1}\); hence \(C\) identifies the corresponding images of \(I-M_0\). The omitted difference in (22) lies in that image. Explicitly,
\[
 C=\begin{pmatrix}-1&0&0&0\\0&-1&0&0\\6&1&1&0\\-4&1&0&1\end{pmatrix}.
\]
Thus the induced map of (21) is the identity: both winding coordinates are retained. In particular the native \((\ell_0,0)\), and especially \((0,0)\), have those same coordinates after the specified transport. This compares translation classes relative to the *transported zero comparison*. It does not assert that an independently chosen target zero collar has zero relative defect. The type of \(\sigma\) remains \(\mathbb Z^2\); it never becomes a scalar.

**P021a — Direct boundary-section comparison.** The map in (22) applies to arbitrary boundary translation sections, not only to restrictions of global group cocycles. With \(C=A_1J\) as in P021, we have \(CM_0^{-1}=M_0C\). If a real lift satisfies \(E(s+1)=M_0E(s)+\lambda\), define \(E^+(s)=CE(-s)\). Then
\[
 E^+(s+1)=M_0E^+(s)-CM_0^{-1}\lambda.
\]
Indeed the original relation gives \(E(-s-1)=M_0^{-1}E(-s)-M_0^{-1}\lambda\); multiply by \(C\). Also \(M_0^{-1}-I=-M_0^{-1}(M_0-I)\), and \(C\) preserves the image subgroup, proving the integral congruence in (22). The first two rows of \(-CM_0^{-1}\) are \((1,0,0,0)\) and \((0,1,0,0)\). Affine rebasing translations cancel on conjugating a translation section; the reference zero comparison is transported. Thus no extension of the section over the open center or a cap is a hypothesis of this comparison.

**P022 — Geometric meaning and open-quotient comparison.** On the family of real tori, the constant integral map \(x\mapsto Jx\) becomes holomorphic from the native period structure to the converted one: in complex fibre coordinates (10) reads
\[
 (z,\Pi(p(z))x)\longmapsto(z,R_J(p(z))\Pi(p(z))x).
\]
The left multiplier is holomorphic and invertible. It carries the lattice at \(z\) to the converted lattice because \(J\Lambda=\Lambda\), and conjugates the actual affine lifts as in P018.

Write \(j(z,x)=(z,Jx)\). The maps
\[
 \Phi_p(z,x)=(z,\Pi(p(z))x),\qquad
 \Phi_+(z,x)=(z,\Pi(\mathcal C(p(z)))x)
\]
give the period charts of C3 P004; their real inverses exist by P014 and P004a. Equation (10) says
\[
 \Phi_+j\Phi_p^{-1}(z,w)=(z,R_J(p(z))w),
\]
a biholomorphism with holomorphic inverse. Native deck maps are holomorphic in these charts: for a generator their expression is
\[
 (z,w)\longmapsto
 (a_i z,R_i(p(z))w+\Pi(p(a_i z))c_i),
\]
by (9), and inverse maps and products are holomorphic as well. Lattice translations have expression \((z,w)\mapsto(z,w+\Pi(p(z))\lambda)\). These are the particular affine-holomorphy statements of C3 P006.

The native geometric hypotheses are exactly P010a. The conjugated deck group is \(j\widetilde\Gamma j^{-1}\); by P008b it inherits freeness and compact-pair proper discontinuity. The quotient construction in P008b, equivalently C3 P007 with its stated hypotheses, gives Hausdorff second-countable quotient complex manifolds. Equivariance gives a bijection of orbits, and in quotient charts its expression is the displayed holomorphic map; the inverse descends in the same way. This proves a base-preserving biholomorphism of the open quotients. The exact translation kernel in P010a, transported by \(J\Lambda=\Lambda\), supplies the torus-fibre interpretation of C3 P007a. Since \(j\) is the identity on the base and the periods extend over every elliptic point, restricting the same argument proves the finite-neighborhood assertion. It does not assume that the base action is free at those points. Replacing the conjugated generators by their inverses does not change this group or these orbits. The general descent argument is FREE P008b; this application with the actual native action is CHARGED.

**P022a — The rebased cusp germ.** At the \(b_0\)-cusp put \(y=a_1z\), \(\zeta_b(z)=\zeta(y)\), and \(q_b=e^{2\pi i\zeta_b}\). By covariance and the involution identity,
\[
 (T,U,B)(z)=\mathcal C(f_1^{-1}(p(y)))
 =f_1(\mathcal C(p(y)))=(1-t(y),1-u(y),-v(y)-4).
\]
Indeed, substituting (2.29) into \(f_1\) gives these three entries; the terms \(6(1-u)^2/t\) cancel in the third entry. Hence the normalized block is
\[
 Z^+(z)=\zeta_b B_0+C_b(q_b),
\]
\[
 C_b(q)=\begin{pmatrix}
 6(1-m(q))&1-h(q)\\
 h(q)-b(q)-c-4&1-m(q)
 \end{pmatrix}.                                          \tag{23}
\]
This remainder is holomorphic at zero by P010. Its regularity follows from the displayed germs, not merely from its periodicity.

**P022b — The two logarithmic signs and the retained geometric scope.** The generator \(b_0\) sends \(\zeta_b\) to \(\zeta_b-1\), so its homology monodromy is \(M_0\), with exchange \(+B_0\). In the generator-increasing logarithm \(\eta_b=-\zeta_b\), formula (23) becomes
\[
 Z^+=-\eta_b B_0+C_b(e^{-2\pi i\eta_b}).                    \tag{24}
\]
Thus its logarithmic coefficient is \(-B_0\). Here \(\operatorname{Im}\eta_b<0\) in the cusp, and the small holomorphic parameter is \(e^{-2\pi i\eta_b}\), not \(e^{2\pi i\eta_b}\). In the positive holomorphic logarithm \(\zeta_b\), the coefficient is \(+B_0\) and the positive circuit is \(b_0^{-1}\), with monodromy \(M_0^{-1}\) and exchange \(-B_0\). These converted signs do not alter the primary native statement \(Z=-\zeta B_0+C(e^{2\pi i\zeta})\) for the positive native generator \(a_0\); its remainder is explicitly \(C(q)=\left(\begin{smallmatrix}6m(q)&h(q)\\-h(q)+b(q)+c&m(q)\end{smallmatrix}\right)\) by P010.

The three native nilpotents retain their types: \(N_\Lambda=M_0-I\), \(N_V=T_0-I\), and \(n=g_3g_4-I\) on \(U_V\); none is identified with another by using the same letter. Before reversal and rebasing the cusp toric sublattice is \(J\langle e_w,e_\delta\rangle=\langle-e_u+e_\delta,e_\delta\rangle\), and the fan and attachment must be transported as marked data if that presentation is used. No fan is inferred from monodromy. This theorem supplies a dictionary of periods and markings, not an automorphism of the fixed native toric cap. Any comparison with the analytic closed center remains the base-preserving homeomorphism of C6 P032 for the retained radial collar; no smooth comparison across that collar, holomorphic filling-gauge theorem, or new sphere-recognition theorem is concluded here.

**P023 — O5: the upper graph presentation theorem.** For every fixed marked native period datum of P010, there is a uniquely specified holomorphic triple \((T,U,B)=\mathcal C(t,u,v)\) on all of \(\mathbb H\), with
\[
 \operatorname{Im}T>0,\qquad
 D=\operatorname{Im}B-6(\operatorname{Im}U)^2/\operatorname{Im}T<0,
\]
whose row plane is
\[
 L_z^+=\operatorname{rowspan}_{\mathbb C}
 \begin{pmatrix}6U(z)&T(z)&1&0\\B(z)&U(z)&0&1\end{pmatrix}.
\]
It is the annihilator of \(JP_z\), is Lagrangian for the coordinate \(Q_0\), is real-transverse and of indefinite signature \((1,1)\), and is equivariant under \(b_i=a_i^{-1}\) with the displayed source matrices \(A_i,T_i\) and the equations (7). The word, affine lifts, charges, form sign and winding identification are exactly P017–P021. The final-coordinate projection of its row plane is an isomorphism; the kernel plane has the dual first-coordinate projection property. The same statement on a simply connected regular-base cover is its pullback as in P008.

*Proof.* The C3 input gives the global holomorphic triple in \(\mathcal D_-\). Apply P012–P014; nonvanishing of \(t\) on all of \(\mathbb H\) also proves extension at the finite points. P015 identifies the plane and forms, with dual transversality justified by P004a; P016 proves the precise covariance, and P017–P021a supply the marked algebraic receipts. The open-family interpretation uses the geometric hypotheses P010a and the descended biholomorphism P022. The rebased regular cusp germ and logarithmic conventions are P022a–P022b. Uniqueness here means uniqueness of the conversion for the fixed native datum and the specified \(J\): P003 and (10) force its normalized frame. Applying \(\mathcal C\) again recovers the original native triple and hence its retained datum. No uniqueness among arbitrary equivariant variations is asserted. ∎

**P024 — Parameter and cusp checks.** For a fixed choice of the native \(t,u,\beta\), changing the datum by \(c\mapsto c+a\) changes the converted triple by
\[
 (T,U,B)\mapsto(T,U,B-a).
\]
Thus (2.29) retains the exact constant and logarithmic lift through its inverse, and the admissibility condition is still precisely \(\operatorname{Im}c>-d_{\min}\); it is not enforced by a further imaginary translation after the datum is fixed. Equation (8) gives uniformly in the native cusp
\[
 d=\operatorname{Im}\zeta+O(1)\longrightarrow+\infty,
 \qquad D(\mathcal C(p))=-\operatorname{Im}\zeta+O(1)\longrightarrow-\infty.
\]
This also proves that no fixed additive constant can make the *unconverted native* discriminant negative throughout the cusp. At this cusp \(T=1/(-\zeta+h)\) approaches the boundary point \(0\) of the upper half-plane; it is not being mistaken for an upper scalar with native asymptotic \(-\zeta\). At the rebased cusp, P022a instead gives \(T=\zeta_b+1-h(q_b)\). The difference is the specified rebasing, not another orientation choice. These checks explain why the companion outer paper's negative-discriminant presentation is a theorem after the dictionary, rather than an identity in the original marking.

## Dependency and proof record

**P025 — Exact dependence.** P003–P008, including P004a–P004c and P005a, are FREE linear algebra, affine and cocycle algebra, a real-variable identity and cover typing. The inversion automorphism of a free product of cyclic groups is also FREE, as proved in P008a. The free proper quotient theorem and holomorphic descent of an equivariant biholomorphism are FREE P008b, with the hypotheses of C3 P007 explicitly retained. P014, P016 and P022 each consist of these FREE statements followed by CHARGED substitutions. The particular basis, coefficient 6, matrices \(J,A_i\), and all native charge, cusp and winding evaluations remain CHARGED.

P009 and P018–P021a consume only the displayed portions of K4 listed in P002. The existence and global admissibility of the triple are precisely the accepted C3 analytic inputs. The geometric conclusion P022 additionally consumes C3 P019a G1/G4 as stated in P010a, the period and affine-holomorphy theorems C3 P004/P006, and the exact-kernel fibre statement C3 P007a. K6's used elementary graph statements have their proofs in P003–P004c, P008 and the native substitution P015. The explicit regular rebased remainder is proved in P022a, so no extension at the puncture is inferred from periodicity alone. No part of K5, K8, arbitrary-variation recognition or old analytic realization is used. P002 and P010a state all predecessor assumptions; the accompanying decomposition distinguishes their mathematical acceptance from formal availability.

**P026 — Provenance.** The algebra synthesis specifies the required dictionary and equation locators. The calculation was prompted by the candidate involution in A03 §2.10; its claims are established by P003–P024 rather than cited as authority. A06 M012–M013 motivated the plane-carrier and sign checks. The companion outer paper supplies only the target row shape and sign in its (4.1)–(4.2); the precise TeX-interface scope and proposed receipt are recorded separately in P002a. Neither paper supplies a construction or proof step. No file in `Shared/Proof/LCP/` or `Hopf/Proof/` was consulted as an input. The accepted native textbook supplying the analytic existence is [C3](<~/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_PLANE_TEXTBOOK.md>); the native matrix and charge suppliers are [Lattice.lean](~/hopf-algebra-K7/Center/Native/Lattice.lean), [EulerClass.lean](~/hopf-algebra-K7/Center/Native/EulerClass.lean), [CuspLift.lean](~/hopf-algebra-K7/Center/Native/CuspLift.lean), and [DeckGroupCharacter.lean](~/hopf-algebra-K7/Center/Native/DeckGroupCharacter.lean). Neither a memo nor a verification script replaces any proof above.

## Positive regular meridians and the retained marking

**P027 — The local positive generator [FREE].** Let a group act effectively by holomorphic automorphisms on a connected Riemann surface, properly discontinuously with finite stabilizers. Let its coarse quotient have a holomorphic coordinate identifying it with the complex plane, and let its free locus project as a principal covering onto the plane with 0 and 1 deleted. Fix a point over one of these values, with stabilizer of order \(m\ge2\), and an element \(s\) of that stabilizer whose derivative in a holomorphic centered coordinate is \(\xi=\exp(2\pi i/m)\). A positive based meridian about this value has endpoint a conjugate of \(s\), with exponent exactly \(+1\). Here the endpoint of a lifted loop starting at \(z\) means the unique element \(d\) with terminal point \(d z\).

The orientation is the complex orientation: a positive finite meridian is \(t\mapsto v+r\exp(2\pi it)\), with an arbitrary path from the base point and the reverse path appended. A positive meridian at infinity is a clockwise large circle in the finite plane, equivalently a counterclockwise circle in its reciprocal coordinate. Multiplication of traversals means traverse the first path and then the second. Equivariance of lifting then gives \(\nu(\alpha\beta)=\nu(\alpha)\nu(\beta)\): the second lift starts at \(\nu(\alpha)z\) and is the translate by \(\nu(\alpha)\) of its lift from \(z\).

*Proof.* Use the precisely invariant neighborhood and averaged holomorphic coordinate of K6 P023a–P023b. In this coordinate \(w\), the point is 0 and \(s\) acts by \(w\mapsto\xi w\). The faithful derivative character identifies the stabilizer with all \(m\)-th roots of unity. Shrink to an invariant round disc. Its punctured part is free, and no element outside the stabilizer returns it to itself. Its quotient coordinate is \(w^m\).

In these coordinates the prescribed coarse function is \(v+H(w^m)\), where \(H\) is holomorphic, \(H(0)=0\), and \(H'(0)\ne0\). To justify both assertions, expand the invariant function in a power series: invariance under \(\xi\) kills every coefficient whose index is not divisible by \(m\). Thus the series is a holomorphic function of \(w^m\). It is injective in that variable because the coarse coordinate separates exactly the stabilizer orbits in the precisely invariant neighborhood. A nonconstant injective holomorphic function has nonzero derivative: a zero of multiplicity \(k>1\) admits a local coordinate in which it is a \(k\)-th power, which is not injective. The complex inverse function theorem now supplies the stated local inverse.

Choose \(\rho>0\) small. The path \(w(t)=\rho\exp(2\pi it/m)\) projects to \(v+H(\rho^m\exp(2\pi it))\). It ends at \(\xi\rho\), so its endpoint is \(s\). Its projected loop is a positive meridian. Here is an explicit orientation check. Write \(H(z)=cz(1+E(z))\), with \(c\ne0\), and shrink until \(|E|<1/2\). The homotopy \(cz(1+uE(z))\), \(0\le u\le1\), never vanishes on the circle; a constant rotation and positive rescaling deform \(cz\) to a positive round circle. Choose the disc sufficiently small that all these loops avoid the other puncture. Their moving initial points are accounted for by the paths traced by those initial points. The resulting based classes are conjugate positive round meridians. Equivalently, the punctured-disc angle lift identifies its fundamental group with the integers and the winding just computed is \(+1\).

Any two positive round circles about the same puncture of radii less than \(1/2\) are joined by the positive radial annulus homotopy; arbitrary tails alter only conjugacy. Thus every positive meridian is conjugate to the one just constructed. If the local start is not the chosen lift of the global base point, lift the tail and use transitivity of the principal-cover action on each fibre. Translating the local lift by \(u\) changes its endpoint to \(u s u^{-1}\); the reverse tail ends at that element applied to the original starting point. This proves the assertion for every base lift. This proof needs only the supplied precisely invariant holomorphic rotation chart with faithful character, the free-locus condition, and the compatible holomorphic coarse coordinate; global effectiveness and connectedness above are sufficient ways to obtain that chart, not additional uses in the argument. In particular the derivative value fixes the exponent: a rotation by \(\exp(2\pi ik/m)\) would require \(kj\equiv1\pmod m\) for the endpoint power \(s^j\); the hypothesis here has \(k=1\). ∎

**P028 — Generating conjugates of the two factors [FREE].** Let \(A,B\) be nontrivial groups and write them as the canonical subgroups of their free product \(A*B\). For \(t\in A*B\),
\[
 \langle A,tBt^{-1}\rangle=A*B
 \quad\Longleftrightarrow\quad t\in AB.                    \tag{33}
\]
Only the usual reduced-word theorem is used: every element of a free product has a unique alternating string of nonidentity letters from its factors; the empty string is the identity, and multiplication reduces adjacent letters in the same factor.

*Proof.* Remove the first letter if it is in \(A\), and the last letter if it is in \(B\), from the reduced word for \(t\). This gives \(t=a r b\), \(a\in A,b\in B\), where \(r\) is empty or begins in \(B\) and ends in \(A\). Removing these letters cannot expose further letters of the same factor because the original word is alternating. The one-letter cases give the empty word. Conjugation by \(a^{-1}\) identifies the subgroup in (33) with \(K=\langle A,rBr^{-1}\rangle\).

Suppose \(r\) is nonempty, of length \(\ell\). Its first and last factors differ, so \(\ell\ge2\). Every element of \(K\) can be expressed as a product alternating between nonidentity elements of \(A\) and of \(rBr^{-1}\), after multiplying neighboring elements of the same subgroup and deleting identities. If no second-subgroup factor remains, the element is in \(A\). Otherwise its expression has the form
\[
 a_0(r b_1r^{-1})a_1(r b_2r^{-1})\cdots
 a_{k-1}(r b_kr^{-1})a_k,\qquad k\ge1,
\]
where every \(b_j\ne1\), every interior \(a_j\ne1\), and the two end \(a\)'s may be absent. This expansion is already reduced. At each central \(r\mid b_j\mid r^{-1}\) seam the factors are \(A,B,A\). At every seam between successive blocks they are \(B,A,B\). An initial or final \(A\)-letter adjoins a \(B\)-letter. There is therefore no cancellation at any seam. The reduced length is at least \(2\ell+1\ge5\). Consequently no nonidentity element of \(B\), whose reduced length is 1, lies in \(K\): it is neither in \(A\) nor one of the expanded words. This contradicts generation. Thus \(r\) is empty and \(t=ab\).

Conversely, if \(t=ab\), then \(tBt^{-1}=aBa^{-1}\). Together with \(A\), this subgroup contains \(B\), by conjugation by \(a^{-1}\), and hence is all of \(A*B\). ∎

**P029 — Simultaneous conjugacy and inner automorphisms [FREE].** Let \(A,B\) be nontrivial abelian groups. Let \(f:A*B\to A*B\) be a surjective homomorphism and suppose there are \(g,h\in A*B\) such that \(f(a)=gag^{-1}\) for all \(a\in A\) and \(f(b)=hbh^{-1}\) for all \(b\in B\). Then \(f\) is conjugation by one element.

Indeed replace \(f\) by conjugation by \(g^{-1}\) followed by \(f\), and put \(t=g^{-1}h\). Its range is generated by \(A,tBt^{-1}\), since the original factors generate the source. Surjectivity and P028 give \(t=ab\). Abelianness of \(B\) gives \(t y t^{-1}=a y a^{-1}\) for \(y\in B\); abelianness of \(A\) makes conjugation by \(a\) fix \(A\) pointwise. Hence the new homomorphism agrees with conjugation by \(a\) on both factors and so on every word. Undoing the first conjugation gives \(f(x)=(ga)x(ga)^{-1}\) for every \(x\). ∎

In particular an automorphism of \(C_3*C_4\) preserving the conjugacy class of each specified generator \(a_1,a_2\) is inner. Preserving just the two factor subgroups up to conjugacy, or just the orders, is insufficient: inversion on the first cyclic factor and the identity on the second extends to an automorphism, and induces nonidentity on the abelianization \(C_3\times C_4\), whereas every inner automorphism acts trivially there. Exponent \(+1\) on **both** specified generator classes is essential. The stronger surjective form above avoids any Hopficity theorem or unproved injectivity assertion.

**P030 — The native positive local classes [CHARGED].** Retain exactly P001's native marking, complex orientation and positive cusp circuit. Put \(c_1=1+\sqrt2\), \(p_1=i\sqrt3c_1\), \(p_2=i\). The native generator maps are
\[
 F_1(z)=c_1\frac{z+3c_1}{c_1-z},\qquad
 F_2(z)=\frac{z+1}{1-z}.
\]
They fix \(p_1,p_2\); their derivatives there are respectively \(\exp(2\pi i/3)\) and \(i=\exp(2\pi i/4)\). Direct differentiation gives \(F_1'(z)=4c_1^2/(c_1-z)^2\), and substitution of \(p_1\) gives \((-1+i\sqrt3)/2\); the second derivative is \(2/(1-z)^2\), giving \(i\) at \(p_2\). These are the frozen native values, not a choice of inverse generators. This is already proved by the finite-fillings textbook P008a–P008b: its Cayley coordinate \(c_p(z)=(z-p)/(z-\bar p)\) conjugates each specified generator to exactly the positive rotation. We reuse that accepted local calculation; the differentiation here records its literal values. The stabilizers are exactly \(\langle a_1\rangle,\langle a_2\rangle\), of orders 3 and 4, as in the cone-points textbook P043–P043c. The normalized holomorphic coarse coordinate takes values 0 and 1 there (C3 P019–P019a and its marked triangle construction).

The local quotient geometry of K6 P023a–P023c and finite-fillings P005a–P006 is thus the geometry of P027. Consequently, for every regular lift \(z\), the endpoint of every positive meridian about 0 is a conjugate of \(a_1\), and about 1 a conjugate of \(a_2\). Holomorphic coordinates preserve the stated orientation. At infinity the native circuit remains \(\zeta\mapsto\zeta+1\) with \(q=\exp(2\pi i\zeta)\); no inversion, multiplier change or independent orientation bit is introduced.

**P031 — Existence of a compatible regular marking [CHARGED].** For every regular lift \(z\), there is an isomorphism from the free group on two generators to the traversal group of its regular base point, with positive meridian generators \(\alpha_1,\alpha_2\), positive infinity meridian \((\alpha_1\alpha_2)^{-1}\), and endpoint values exactly \(a_1,a_2,a_0\).

*Proof.* The pair-of-pants marking of K6 P027 gives an isomorphism with generators \(\beta_1,\beta_2\) having the three positive-meridian properties; transport it through the normalized coarse-coordinate homeomorphism. The endpoint map \(\nu_z\) is surjective by K6 P024b, since the regular locus is path connected. Therefore \(x=\nu_z(\beta_1)\) and \(y=\nu_z(\beta_2)\) generate \(\Gamma\). P030 gives \(x=g a_1g^{-1}\), \(y=h a_2h^{-1}\). Conjugating this generating pair by \(g^{-1}\) shows that \(a_1\) and \(t a_2t^{-1}\), with \(t=g^{-1}h\), generate \(\Gamma\). Since \(a_1,a_2\) generate their cyclic factors, P028 applies directly and gives \(t=ab\), with \(a\in C_3\), \(b\in C_4\). Put \(w=ga\). Commutativity in each cyclic factor gives \(w a_1w^{-1}=g a_1g^{-1}=x\) and \(w a_2w^{-1}=g a b a_2b^{-1}a^{-1}g^{-1}=h a_2h^{-1}=y\).

*Remark (P029).* The native group \(\Gamma=C_3*C_4\) is the coproduct by definition, so no peripheral presentation theorem is needed for the direct P028 proof; P029 remains an independently retained alternative common-conjugator theorem.

Choose a traversal \(\delta\) with \(\nu_z(\delta)=w^{-1}\), using surjectivity. Conjugate the whole free marking by \(\delta\): \(\alpha_i=\delta\beta_i\delta^{-1}\). Composition with an inner automorphism preserves its being an isomorphism. Applying \(\nu_z\) gives exactly \(a_i\); applying it to the inverse product gives \((a_1a_2)^{-1}=a_0\). All three positivity properties persist: the same loop \(\delta\) is prepended to each old tail and its reverse appended, and the inverse product is conjugated by that same \(\delta\). The base point and its chosen lift stay fixed. This is a change of based tails, equivalently the usual base-path conjugation, not an assertion that the fixed native generators themselves are changed. ∎

**P032 — The regular locus is not simply connected [CHARGED].** Suppose it were simply connected. The exact endpoint sequence of K6 P024b then has trivial kernel, since that kernel is the image of its trivial fundamental group. Its endpoint map would be an isomorphism from the regular-base traversal group onto \(\Gamma\). The pair-of-pants marking identifies the former with a free group on two generators. Every free group is torsion-free: conjugate a nontrivial reduced word to a nonempty cyclically reduced word; concatenating any positive number of copies gives a nonempty reduced word, so no positive power is 1. But \(a_1\) has exact order 3. Lift \(a_1\) through the surjective endpoint map to \(t\). Injectivity gives \(t^3=1\); torsion-freeness gives \(t=1\), contradicting \(a_1\ne1\). This uses neither P030 nor P031, so it belongs with the three-cover and pullback assertions independently of the compatible-marking existence theorem. K6 P025's punctured-domain winding proof is an alternative accepted route.
