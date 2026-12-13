Model: Codex (GPT-6). Reasoning effort: xhigh.

# C2 — accepted canonical ordinary mathematical proof

2026-10-20. Accepted after independent ordinary mathematical review, whose verdict is **ACCEPT WITH LISTED CORRECTIONS**, with all five numbered corrections incorporated. Original draft: LIB_HOLOMORPHIC_TORUS_FAMILIES_TEXTBOOK_DRAFT.md, SHA-256 `9a6a3ce99523c4283dbcc6f69cb31b91cbe0e9bc06aba3224236b5dc58aa30e6`. Independent review: LIB_HOLOMORPHIC_TORUS_FAMILIES_TEXTBOOK_REVIEW.md, SHA-256 `af0d2e557ea1c7378bae4dab8a5bd16be8dfde7827098fdaf8ffba4398ed49bd`.

Corrections incorporated:

1. **Application target and quotient identification:** P038a–P038d name Interface 2.3(ii), the exact native closed-center target, the homology fibre, the distinct Γ and Γ̃ actions, the required identification with the native open carrier, and the separate attaching-map and closed-extension requirements. No closed smooth comparison is claimed.
2. **Properness descent at full generality:** P025 applies to any continuous surjective equivariant map with compact inverse images of compact sets. Separation and local compactness are imposed only for its additional quotient-topology conclusion.
3. **Invariant shrinking and quotient coordinates:** P026–P026a construct the invariant injective coordinate domain explicitly; P027–P027a prove holomorphic pullback on saturated slices before descending coordinate transitions.
4. **Affine torsors versus group families:** P028a proves proper free-base descent and the torsor structure; P028b requires an equivariant holomorphic section to obtain a group family; P028c includes the review's example with no such section.
5. **Discrete subgroups and compactness:** P040a proves proper discontinuity by uniform separation for every discrete additive subgroup; P040b gives the counterexample showing why P025's compact-inverse-image premise is essential.

Rejected corrections: **none**. Original labels P001–P043 are unchanged; added labels are P026a, P027a, P028a–P028c, P038a–P038d, and P040a–P040b. The draft and review remain unchanged. This header supersedes the draft status and accepts ordinary mathematics only; it is not a claim of a completed native application, formal verification, or compatibility with the closed center's existing smooth atlas.

## Amendment 2026-10-22 (quotient-matrix definition, literal fibre quotient, review returns)

Model: Codex (GPT-6). Reasoning effort: xhigh. Owner decision: 2026-10-22.
Accepted pre-amendment textbook SHA-256: `394bb556bbf938c4bda2c1d60cfa9bd53481df49fec4179dbebef8653eab0005`.
**ACCEPTED, 2026-10-22**, following the independent Stage-2 verdict **ACCEPT WITH LISTED CORRECTIONS**, with all three corrections incorporated in the decomposition. Independent review: [LIB_HOLOMORPHIC_TORUS_FAMILIES_AMENDMENT_TEXTBOOK_REVIEW.md](LIB_HOLOMORPHIC_TORUS_FAMILIES_AMENDMENT_TEXTBOOK_REVIEW.md), SHA-256 `bc913ed333291a7eb2e0c2c498ea3ce6073122b64a3d1d7418f0f993bd07de90`. Reviewed amendment textbook SHA-256: `cfe0acb3cee10bcfc1e0cbbc84d7daaa60e0365f08495a735ebd316991659ba4`.

Corrections incorporated: (1) acquire the initial frame for `normalized_frame_exists` through `frameAt` and `mem_frameAt_domain`, and archive its replaced proof; (2) retain `fibre_affine_hol` and replace its transported-fibre proof by direct covering descent, recording the obsolete transports separately from the retained descended-atlas transports; (3) add `HolomorphicPeriodFamily.finrank_eq` to the retirement manifest, bringing the whole-declaration count to **27**. The active-node count remains **29: 26 FREE and 3 CHARGED**. Rejected corrections: **none**.

The review expressly requires no mathematical correction to this textbook. All 54 labeled paragraph blocks remain byte for byte identical to the reviewed amendment; only this amendment header changes on incorporation. Acceptance concerns ordinary mathematics; Stage-5 signature recertification and Stage-6 implementation remain outstanding.

Changed paragraphs: P001, P002, P005, P006, P013, P018, P019, P022, P026a, P027a, P028, P028a, P028b, P030, P031, P034, P035, P036, P041.
P001 local versus compactness hypotheses; P002 the complex-C¹ regularity implication; P005–P006 the primitive and frame conversion; P013 uniqueness without projection; P018 the literal fibre quotient and uniformisation; P019 the atlas-dependent clause (5); P022, P028, P030 the actual base-change map and anchored pullback; P026a and P027a the roots-of-unity, open-mapping, and removable-singularity routes; P028a–P028b the projection and fibre-inclusion anchors; P031 the closed-map proof of properness; P034–P035 the bilinear equivalence and its isotropy consumer; P036 the cover-data constructor; P041 the standard-input inventory. All other labeled paragraphs remain byte for byte unchanged. The final conclusions and their public names are preserved; N19/N20's torsor and section conclusions remain in full. The decomposition records signature changes, retirement, and the single Stage-5 re-certification boundary.

# Holomorphic period planes and flat families of complex tori

20 October 2026. Accepted ordinary mathematical text. Every general result below is FREE. Paragraph labels P001–P043 are retained, with sub-labels for the incorporated corrections. P038a–P038d identify CHARGED application requirements and assert no completed native application. No existence theorem for a particular period map or closed cusp extension is assumed or concluded.

**P001 — Scope and correction of uniqueness [FREE].** Let B be a Hausdorff, second countable complex manifold of dimension d, V a real vector space of dimension 2n, and Λ a full lattice in V. Here n may be zero; a full lattice means the integer span of a real basis. The construction below works in this generality. For the assertion about a possibly nonfree action on the base, B will be a Riemann surface S. The uniquely determined object is the complex structure whose tangent operator, for the given product splitting, is
\[
 \mathcal J_{(b,x)}(v,u)=(j_bv,J_bu).                 \tag{1}
\]
Projection holomorphic, prescribed fibre structures, and biholomorphic lattice translations alone do **not** characterize a unique complex structure. P019 gives a counterexample. We prove uniqueness with (1), equivalently with the prescribed holomorphic fibre inclusions and the requirement that every constant section b↦(b,x) is holomorphic. Complex structures mean maximal compatible complex atlases, compatible with the stated real smooth structure.

The local atlas, frame-transition, and holomorphy assertions below require only the given complex atlas and its topology; Hausdorffness and second countability are used for the manifold separation conclusions, and fullness of Λ only for compactness and properness. A discrete subgroup suffices for the quotient atlas and its holomorphic operations, as detailed in P040a.

**P002 — Analytic background [FREE].** Holomorphic maps between finite dimensional complex vector spaces are understood locally by convergent complex power series. We use the Cauchy–Riemann criterion: a real C¹ map on an open complex domain is holomorphic if its real derivative is complex linear at every point. Here is the reduction used below. Restriction to each coordinate line has real differential multiplication by a complex number, hence satisfies the one-variable Cauchy–Riemann equations and the one-variable Cauchy integral formula. On a closed polydisc inside the domain, successive applications of that formula give the iterated Cauchy integral formula. Expanding each denominator as a geometric series on a smaller polydisc gives a locally normally convergent power series for the map, component by component. Conversely its power series differentiates termwise and has complex-linear differential. In particular a complex C¹ map between finite dimensional complex vector spaces is real smooth: it is real C¹ with complex-linear differential, hence has the local power series just proved, which may be differentiated to every order. This is the precise regularity implication used here; it does not require a theorem starting from complex differentiability without continuity of the derivative. In particular holomorphic maps are real smooth; sums, products, and compositions are holomorphic. The inverse of an invertible holomorphic matrix is holomorphic, since it is its adjugate divided by its nonzero determinant. The same formula gives smooth inversion of a smooth real matrix with nonzero determinant. These are elementary Cauchy theory and finite dimensional linear algebra. For the power-series theorem, see Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.4, Theorem 1.2.1 ([author's text](https://www.jirka.org/scv/scv.pdf)). We use no general integrability theorem.

**P003 — Conjugation and the sign convention [FREE].** Write W=V⊗ℝℂ, identify V with the fixed space of conjugation c on W, and put
\[
 \mathcal D(V)=\{P\in\operatorname{Gr}_n(W):P\cap cP=0\}.
\]
Since W has complex dimension 2n, the intersection condition is equivalent to W=P⊕cP. Throughout, P is the **negative**, or (−i), eigenspace. Define J on W to be −i on P and +i on cP. It commutes with c: conjugating the equation Jp=−ip gives J(cp)=i(cp), and the converse calculation holds on cP. It therefore restricts to a real-linear endomorphism of V and J²=−1. Conversely, for any real J with J²=−1, the projections (1+iJ)/2 and (1−iJ)/2 on W have images its negative and positive eigenspaces. They sum to the identity, have zero intersection, and conjugation exchanges them; each has dimension n. This proves the bijection between \(\mathcal D(V)\) and real complex structures on V with the specified sign convention.

**P004 — Quotient interpretation [FREE].** Let q_P:W→W/P be the complex quotient map. Its restriction V→W/P is a real-linear isomorphism. Indeed a real vector in P also lies in cP and is therefore zero; the two real dimensions are 2n. It is complex linear from (V,J) to W/P: q_P(Jx)=i q_P(x), because J acts as i modulo P. We use the notation π_P(x)=q_P(x), and take its components in a local holomorphic quotient frame when numerical coordinates are needed. This is not the projection onto P along cP. The latter has the opposite fibre complex structure. The complementary projection x↦(x−iJx)/2 into cP represents the correct quotient class, but its expression in the fixed ambient W need not vary holomorphically. Passing to the quotient frame avoids this ambiguity.

**P005 — Definition by local quotient surjections [FREE].** A holomorphic period family consists of planes P_b∈\(\mathcal D(V)\), with dimℂP_b=n, and the following local condition: for every b₀∈B there are an open neighborhood U containing b₀ and a holomorphic map
\[
 L:U\longrightarrow\operatorname{Hom}_{\mathbb C}(W,F),\qquad
 L_b\text{ surjective},\quad\ker L_b=P_b\quad(b\in U),
\]
where F is a fixed complex vector space of dimension n, identified with ℂⁿ when coordinates are needed. Holomorphy is that of this matrix-valued function. This is the primitive meaning of a holomorphic plane family throughout this text. A quotient frame is any such U,L, without a right inverse as part of its data. No Grassmannian atlas or injective frame is required. In particular a given holomorphic surjection with complementary conjugate kernel supplies this local condition immediately; rank-nullity supplies the rank when dimℂW=2n.

**P006 — Conversion from injective frames and local right inverses [FREE].** A consumer can instead start with a holomorphic injective frame M_b:F→W whose image is P_b. At b₀ choose W=P₀⊕C with P₀=P_{b₀}, projections p,r and inclusion s:C→W. The map pM_{b₀}:F→P₀ is invertible, and remains so on an open neighborhood. On that neighborhood set
\[
 a(b)=rM_b(pM_b)^{-1},\qquad L_b=r-a(b)p,\qquad L_bs=1. \tag{2}
\]
Matrix inversion and composition make a and L holomorphic. The identity L_bM_b=0 follows by substitution. Conversely L_bw=0 gives w=pw+a(b)pw=M_b(pM_b)⁻¹pw; thus ker L_b=range M_b. The identity L_bs=1 proves surjectivity. Identifying C with F gives precisely P005, with no Grassmannian construction. As a remark, the graph parameter a is the usual Grassmannian coordinate; the computation is a conversion lemma, not a second definition or a prerequisite of the construction.

For an arbitrary quotient frame L and b₀ in its domain, choose a linear right inverse s₀ of L_{b₀}. On the open neighborhood where L_bs₀ is invertible, s_b=s₀(L_bs₀)⁻¹ is a holomorphic right inverse. If a fixed right inverse is useful, replace L_b by the equivalent matrix (L_bs₀)⁻¹L_b, which has right inverse s₀ and unchanged kernel. Neither choice is added to the definition. All these arguments work for n=0.

**P007 — Changes of quotient frame [FREE].** If L_α and L_β have the same kernel P_b on an overlap, there is a unique B_{βα}(b)∈GLₙ(ℂ) with
\[
 L_β(b)=B_{βα}(b)L_α(b).                               \tag{3}
\]
For (2) its formula is B_{βα}=L_βs_α. To verify (3), write v=(v−s_αL_αv)+s_αL_αv; the first summand belongs to ker L_α=ker L_β. For any other quotient frame, use locally the holomorphic right inverse obtained by inverting its restriction to a fixed complement. This proves holomorphy of B. Reversing α,β supplies its inverse, and uniqueness gives B_{γα}=B_{γβ}B_{βα}. These matrices also explicitly construct the holomorphic bundle Q with fibres W/P_b: glue U_α×ℂⁿ by (b,w)↦(b,B_{βα}(b)w). Its underlying bundle is the quotient of B×W by the planes P_b.

**P008 — Explicit charts and real inverse [FREE].** For a base chart ζ:U→Ω⊂ℂᵈ and a quotient matrix L on U, set
\[
 \Phi_{\zeta,L}:U\times V\longrightarrow\Omega\times\mathbb C^n,
 \qquad (b,x)\longmapsto(\zeta(b),L_bx).                \tag{4}
\]
By P004 each L_b|_V is a real-linear isomorphism. In real bases its matrix R(b) has size 2n and nonzero determinant. Hence (4) is a real smooth diffeomorphism onto the entire Ω×ℂⁿ, with inverse
\[
 (z,w)\longmapsto\bigl(\zeta^{-1}(z),
       R(\zeta^{-1}(z))^{-1}(\operatorname{Re}w,\operatorname{Im}w)\bigr).
                                                        \tag{5}
\]
The ordering of real and imaginary components is the same in R and (5). Smoothness follows from P002 and the adjugate formula. In particular these are charts for the original product topology and smooth structure, not merely set bijections.

**P009 — Normalized period coordinates [FREE].** There is a useful more explicit version of (4). At b₀ choose e₁,…,eₙ∈V whose q_{P(b₀)} images form a complex basis. Put f_a=J_{b₀}e_a. The e_a,f_a form a real basis: a real relation gives a complex relation with coefficients x_a+i y_a after applying q_{P(b₀)}. After shrinking U, normalize L_b so that L_be_a is the a-th standard vector, and write L_bf_a as the columns of a holomorphic n by n matrix Z(b)=X(b)+iY(b). For v=Σx_ae_a+Σy_af_a,
\[
 w=x+Z(b)y,\qquad
 y=Y(b)^{-1}\operatorname{Im}w,\quad
 x=\operatorname{Re}w-X(b)Y(b)^{-1}\operatorname{Im}w.   \tag{6}
\]
Indeed real invertibility of (x,y)↦x+Zy is equivalent to det Y≠0: its imaginary part is Yy, and if Yy=0 then (−Xy,y) is in its real kernel. Conversely the displayed inverse works. At b₀, Z=iI. The fixed real basis in this argument need not be a lattice basis. No global normalized form, symmetry of Z, or positivity of Y is asserted.

**P010 — Coordinate transformations [FREE].** On a common domain the transition between (4) is
\[
 (z,w)\longmapsto\left(\zeta_β\zeta_α^{-1}(z),
 B_{βα}(\zeta_α^{-1}(z))w\right).                      \tag{7}
\]
Its inverse has the same form with α,β interchanged. P007 and the holomorphic base changes prove that both maps are holomorphic. In normalized coordinates, if the old real components are expressed in new ones by
\[
 \binom{x}{y}=\begin{pmatrix}a&b\\c&d\end{pmatrix}
                       \binom{x'}{y'},
\]
then, wherever a+Zc is invertible,
\[
 Z'=(a+Zc)^{-1}(b+Zd),\qquad w'=(a+Zc)^{-1}w.          \tag{8}
\]
This follows by expanding x+Zy=(a+Zc)x'+(b+Zd)y'. The condition says exactly that the new e'-vectors are a complex basis. All blocks in (8) are constant real matrices. Their being integral is needed only when the change is a lattice marking. Formula (8) applies without any symplectic hypothesis.

**P011 — Integrability by the atlas [FREE theorem].** The charts (4) cover B×V and have holomorphic transitions (7), so they define a complex structure of dimension d+n. Explicitly take their maximal compatible atlas: a chart belongs if its transitions in both directions with all (4) are holomorphic. Any two such charts are mutually compatible, because locally their transition factors through a chart (4). Locality of holomorphy proves compatibility on the whole overlap. This proves existence of a maximal atlas without an integrability criterion. The atlas is compatible with the original smooth structure by (5).

**P012 — Identification with the split tensor [FREE].** In a base chart, differentiate (4) at (b,x):
\[
 D\Phi(v,u)=\bigl(D\zeta(v),(DL_b(v))x+L_bu\bigr).
\]
Holomorphy of L gives DL_b(jv)=iDL_b(v), and P004 gives L_bJ_bu=iL_bu. Therefore
\[
 D\Phi(jv,J_bu)=iD\Phi(v,u).                           \tag{9}
\]
This proves that the atlas induces exactly (1); in particular there are no mixed terms in the fixed product splitting. It also proves that b↦J_b is smooth, either by conjugating multiplication by i with R(b), or by (6). The projection is holomorphic and a submersion, since it is (z,w)↦z in (4). Each fibre has precisely its prescribed complex vector-space structure. Every constant section is holomorphic, because its expression is (ζ(b),L_bx).

**P013 — Correct uniqueness [FREE theorem].** Let another complex atlas compatible with the product real smooth structure induce (1). For a chart (4), equation (9) says that its real derivative is complex linear relative to this other structure. The criterion P002 makes it holomorphic. Its smooth inverse has inverse derivative, also complex linear, so it is holomorphic too. Thus the two maximal atlases coincide. Alternatively suppose the inclusions of the prescribed complex fibres and all constant sections are holomorphic. The differential of the fibre inclusion sends u to (0,u), so complex linearity forces the tangent operator to send (0,u) to (0,J_bu). The constant section through (b,x) has differential v↦(v,0), forcing its value there to be (j_bv,0). Every tangent vector is their sum, so real linearity gives (1). Projection holomorphy follows from this identity and P002; it is not an additional premise. This proves the equivalent characterization in P001.

**P014 — Constant translations [FREE].** For any a∈V, T_a(b,x)=(b,x+a) is biholomorphic. In (4) it is
\[
 (z,w)\longmapsto(z,w+L_{\zeta^{-1}(z)}a),             \tag{10}
\]
which is holomorphic, with inverse obtained by replacing a by −a. This proves more than lattice invariance. In particular the constant lattice sections are holomorphic sections of Q; their values in each fibre are a full real lattice. They are generally nonconstant holomorphic functions in a quotient frame.

**P015 — The quotient theorem used from C1 [FREE].** We record the precise general theorem, including its proof, to specify the quotient input. Let a discrete group H act by biholomorphisms on a Hausdorff, second countable complex manifold M. Assume the action is free and properly discontinuous in the compact-set sense:
\[
 \{h\in H:hK\cap L\ne\varnothing\}\text{ is finite for every compact }K,L\subset M.
                                                        \tag{11}
\]
Then M/H has a unique complex structure making q:M→M/H locally biholomorphic. It is Hausdorff and second countable and has the same dimension as M. A map f:M/H→N to another complex manifold is holomorphic exactly when fq is holomorphic. Its underlying real smooth structure is the usual quotient smooth structure.

To justify the topology, choose a compact neighborhood K of x. There are only finitely many h with hK∩K≠∅. For each nonidentity one, freeness and Hausdorffness give a neighborhood U_h of x with hU_h∩U_h empty: choose disjoint neighborhoods of x and hx and intersect the first with the inverse image of the second. Intersect these finitely many U_h with the interior of K. The resulting U has disjoint translates. The orbit map is open, since q⁻¹q(O)=⋃h hO, so q|_U is a homeomorphism onto an open set and its translates evenly cover that set. To separate distinct orbits of x,y, choose compact neighborhoods K,L, exclude the finitely many possible intersections by shrinking about x,y using hx≠y, and then take the disjoint open images in the quotient. A countable basis upstairs maps to a countable basis downstairs.

**P016 — Complex charts in the quotient theorem [FREE].** On an injective neighborhood U of P015, transport an upstairs chart χ to χ(q|_U)⁻¹. Near a point common to two such chart domains, the two lifts differ by one fixed group element h: choose h at the point and shrink to the open intersection of the two corresponding sheets. The transition is consequently χ₂hχ₁⁻¹ there, hence holomorphic, with holomorphic inverse. These charts prove the theorem, its uniqueness, and equality of the underlying real smooth structure. The descent assertion follows by writing f locally as (fq)(q|_U)⁻¹; its converse is composition. The topological covering assertion is the covering-space-action result of Hatcher, *Algebraic Topology*, Proposition 1.40(a), §1.3, p. 72 ([author's text](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)); the complex-atlas assertion is proved here and is the C1 quotient theorem used below. Neither a nonfree quotient theorem nor any statement about singular complex spaces is attributed to Hatcher.

**P017 — The torus family [FREE theorem].** The Λ-action on B×V satisfies P015. It is free. For compact K,L, a translating λ with (K+λ)∩L≠∅ belongs to the difference of their compact V-projections. This difference is bounded, and a bounded subset contains only finitely many lattice points: identify the lattice with ℤ²ⁿ in a real basis and bound each integer coordinate. Thus
\[
 \mathcal T_P=(B\times V)/\Lambda
\]
is a complex manifold of dimension d+n. Its quotient charts are (4) read through local real lifts of V→V/Λ. On an overlap the lifts differ by a locally constant λ∈Λ, because their difference is continuous into a discrete set. With the convention x_β=x_α+λ, the full transition is
\[
 (z,w)\longmapsto\left(\zeta_β\zeta_α^{-1}(z),
 B_{βα}(\zeta_α^{-1}(z))w+L_β(\zeta_α^{-1}(z))\lambda\right).
                                                        \tag{12}
\]
Local constancy is sufficient; different connected pieces can have different λ. This is the requested transformation law for w=π_{P_b}(x).

**P018 — Fibres, properness, and group operations [FREE].** The natural map \(\mathcal T_P\to B\times(V/\Lambda)\) is a homeomorphism. It is induced by the continuous open surjection (b,x)↦(b,[x]); openness follows on product-open rectangles and then on their unions. Its fibres are exactly the Λ-orbits, so the induced bijection is open and continuous. The quotient V/Λ is compact: the closed real parallelepiped with coefficients in [0,1] surjects onto it by subtracting integer parts of coordinates. Consequently p:\(\mathcal T_P\to B\) is proper. It is a holomorphic submersion by P012 and local quotient charts. Define the complex atlas on the fibre V/Λ literally as the quotient, by translations of Λ, of the prescribed complex vector-space atlas on (V,J_b). Translations are holomorphic, so P016 constructs it. The fibre inclusion [x]↦(b,[x]) is holomorphic because its composite with V→V/Λ is the holomorphic fibre inclusion of P012 followed by the total quotient covering; apply the descent criterion of P016. Addition and inverse on the fibre descend from addition and inverse on (V,J_b), using the product covering for addition. Connectedness follows from the continuous surjection V→V/Λ and compactness from the parallelepiped. Thus this fibre is the compact connected complex Lie group (V,J_b)/Λ. For any quotient frame L_b, the real isomorphism L_b|_V is complex linear for J_b and induces [x]↦[L_bx] to F/L_bΛ. This map and its inverse are holomorphic by the covering descent criterion, or equivalently by uniqueness of the quotient atlas: their lifted maps are the mutually inverse complex-linear maps. The representation equation on every [x] fixes the identification. This proves uniformisation and its independence of frame; the fibre atlas itself was defined without a preferred frame on the torus quotient. In particular it is equivalent to (W/P_b)/q_{P_b}(Λ), with q_{P_b}(Λ) a lattice by P004. Addition on \(\mathcal T_P\times_B\mathcal T_P\), inverse, and the zero section are holomorphic: locally their lifted expressions are (z,w₁,w₂)↦(z,w₁+w₂), (z,w)↦(z,−w), and z↦(z,0). Lattice identifications respect these formulas. Thus p is a holomorphic family of complex tori, where this means a proper holomorphic submersion with complex-torus fibres and these group operations. It does not mean that the tori are locally isomorphic as complex Lie groups.

**P019 — Why the unrestricted uniqueness statement is false [FREE].** Take B to be a disc, V=ℂ as a real vector space, Λ=ℤ+iℤ, and constant J=i. Besides the product complex structure, pull that structure back by the smooth diffeomorphism
\[
 F(z,w)=(z,w+\bar z).
\]
Projection is still holomorphic, each fibre still has the usual complex structure, and all constant translations, hence Λ, are biholomorphic because F commutes with them. Nevertheless the pulled-back tangent operator is
\[
 (v,u)\longmapsto(iv,iu+2i\bar v),                    \tag{13}
\]
with an explicit reference to the pulled-back atlas as follows. Denote that atlas by shearAtlas and the product atlas by product. Let A_p be the real manifold derivative at p of the identity from product to shearAtlas, and B_p the real manifold derivative of the identity in the opposite direction. In their respective tangent coordinates A_p=DF_p and B_p=DF⁻¹_{F(p)}. Clause (5) is the identity B_p(i A_p(v,u))=(iv,iu+2i conjugate(v)); the four preceding properties are holomorphic projection, holomorphic fibre inclusions, holomorphic translations, and failure of holomorphic constant sections. Thus (13) computes the tensor of the named atlas through the manifold derivatives of these identity maps. The chart of shearAtlas is F, so it is obtained by transport along F⁻¹. Computing only derivatives of F and F⁻¹ without identifying these identity-map derivatives would not assert anything about an atlas. It differs from the split operator. The same example descends to the torus and extends to n=2 or any larger n by using the first complex fibre coordinate. Constant sections fail to be holomorphic in this example. Thus P013 repairs a genuinely false uniqueness claim rather than adding a condition needed only by the proof.

**P020 — Linear covariance [FREE].** Let h:B→B' be a holomorphic map, and let A:V→V' be a constant real-linear map, where the source and target have holomorphic plane families P,P'. Suppose A_ℂP_b⊂P'_{h(b)}. Then A induces a complex-linear map W/P_b→W'/P'_{h(b)}. In quotient matrices its expression is a holomorphic matrix C(b) satisfying
\[
 L'_{h(b)}A_\mathbb C=C(b)L_b.                        \tag{14}
\]
Indeed C=L'_{h(b)}A_ℂs for the local right inverse in P006, and the difference v−sL_bv belongs to P_b. If A is invertible and A_ℂP_b=P'_{h(b)}, then C is invertible. Conversely, (14) implies plane inclusion by its kernels. For an isomorphism it is also equivalent to AJ_b=J'_{h(b)}A, as is seen either on the two conjugate eigenspaces or by applying the real isomorphism L'|_{V'}.

**P021 — The exact meaning of a holomorphic affine term [FREE].** A function t:B→V' over h is holomorphic in the required sense if the section
\[
 b\longmapsto [t(b)]\in W'/P'_{h(b)}
\]
of h*Q' is holomorphic. Explicitly, on every target quotient frame and base neighborhood,
\[
 \beta(b)=L'_{h(b)}t(b)\quad\text{is holomorphic}.     \tag{15}
\]
This definition is independent of frame by P007. It implies that t is real smooth, by applying the inverse real matrix of L'_{h(b)} to β. If t is initially smooth, it is equivalent to
\[
 dt_b(jv)=J'_{h(b)}dt_b(v).                           \tag{16}
\]
For the proof differentiate β. The derivative of the holomorphic coefficient L'∘h already intertwines j and i, even when applied to the fixed real vector t(b) at the point. The remaining Cauchy–Riemann equation is L' dt(jv)=iL' dt(v), which is (16) by P004. In particular every constant real t satisfies (15). Holomorphy as a V'-valued map with an unspecified fixed complex structure is not the intended condition.

**P022 — Holomorphic affine maps and inverses [FREE theorem].** Under P020–P021 the map
\[
 (b,x)\longmapsto(h(b),Ax+t(b))                       \tag{17}
\]
is holomorphic. Its coordinate expression, with h also expressed in base charts, is
\[
 (z,w)\longmapsto(h(z),C(z)w+\beta(z)).               \tag{18}
\]
If h is biholomorphic and A is an isomorphism carrying planes onto planes, then (18) has the holomorphic inverse
\[
 (z',w')\longmapsto\bigl(h^{-1}(z'),
 C(h^{-1}(z'))^{-1}(w'-\beta(h^{-1}(z')))\bigr).
\]
The map is therefore biholomorphic. If AΛ⊂Λ', (17) descends to a holomorphic map of the torus families, as its difference on x and x+λ is Aλ. If AΛ=Λ' in the isomorphism case, the descended map is biholomorphic. Conversely, under plane covariance, holomorphy of (17) forces (15), by restricting to the holomorphic zero section and reading its fibre coordinate. The same condition can be checked locally for torus-valued affine terms.

In particular, if P′ is a family over B and f:B′→B is holomorphic, its composed local matrices L∘f define the family over B′. Taking A to be the identity and t=0 in (17) proves the holomorphic map of the actual torus families (b′,[x])↦(f(b′),[x]). Its coordinate expression is (z′,w)↦(f(z′),w); this is the base-change map used in P030, including when f has critical points.

**P023 — Actions, cocycles, and local lifts [FREE].** Suppose a group G acts on B by biholomorphisms, A_g∈GL(Λ), and
\[
 A_{gh}=A_gA_h,\quad
 t_{gh}(b)=A_gt_h(b)+t_g(hb),\quad A_1=1,\quad t_1=0. \tag{19}
\]
These are exactly the equations making F_g(b,x)=(gb,A_gx+t_g(b)) a left action. If A_gP_b=P_{gb} and every t_g satisfies P021 over g, P022 proves that this action, and its descended action on \(\mathcal T_P\), are biholomorphic. The coordinate coefficients obey
\[
 C_{gh}(b)=C_g(hb)C_h(b),\qquad
 \beta_{gh}(b)=C_g(hb)\beta_h(b)+\beta_g(hb),           \tag{20}
\]
with frames at b,hb,ghb chosen consistently. These identities follow by composing (18), so they introduce no extra hypothesis.

If only an action on tori is intended, equations (19) may instead hold modulo Λ, and the identity translation need only lie in Λ. More generally t_g may be a section of the target real torus bundle over g. Choose continuous local real lifts, which exist by the covering V→V/Λ; require (15) for them. Two lifts differ locally by a constant lattice vector. Its quotient coordinate L'_{h(b)}λ is holomorphic by P014, so the requirement is independent of lift, and (18) gives the same descended map. This includes nonsplit extensions of groups: no choice of affine lifts is asserted to turn a group extension into a semidirect product.

**P024 — Free total quotient and descent of a projection [FREE theorem].** If the action of P023 on \(\mathcal T_P\) is free and satisfies (11), the quotient X=\(\mathcal T_P/G\) is a complex manifold by P015–P016. Let q_B:B→Y be any G-invariant holomorphic map to a complex manifold Y. Then
\[
 X\longrightarrow Y,\qquad[(b,[x])]\longmapsto q_B(b) \tag{21}
\]
is holomorphic: its composite with the local biholomorphism \(\mathcal T_P\to X\) is q_Bp, and P016 applies. In particular if G also acts freely and properly discontinuously on B, take Y=B/G with its quotient complex structure. Locally both quotient maps are biholomorphisms, so (21) is a holomorphic submersion with torus fibres. For higher dimensional B, a nonfree base quotient need not be a complex manifold; no such assertion is needed or made here.

**P025 — Properness descent [FREE].** Let p:E→B be a continuous, surjective, G-equivariant map of spaces on which the discrete group G acts by homeomorphisms. Assume inverse images of compact sets under p are compact. If the action on E satisfies (11), so does the action on B. Indeed, for compact K,L⊂B,
\[
 \{g:gK\cap L\ne\varnothing\}
 =\{g:g\,p^{-1}(K)\cap p^{-1}(L)\ne\varnothing\}.       \tag{22}
\]
Projection proves one inclusion. For the other choose b∈K with gb∈L and choose e∈p⁻¹(b), using surjectivity; then ge belongs to the required intersection. The right-hand set is finite by the compactness assumption. This implication requires no separation, dimension, freeness, holomorphy, or lattice hypothesis. For the torus family of P018 it applies for every base B of P001. Stabilizers are finite by taking K=L={b}. When B is Hausdorff, second countable, and locally compact, the finite-intersection separation argument of P015 and openness of the orbit map also give a Hausdorff, second countable B/G. In P026–P028 we additionally assume B=S is a Riemann surface.

**P026 — Finite surface stabilizers [FREE].** Fix s∈S and let H=G_s, finite by P025. There is an H-invariant neighborhood U₀ of s with gU₀∩U₀ empty for g∉H. To obtain it, start with a compact neighborhood K, exclude the finitely many elements with gK∩K≠∅ and gs≠s by the shrinking argument of P015, and intersect the resulting neighborhood over H. Let u be a holomorphic coordinate centered at s with domain D. Replace U₀ by U₀∩⋂_{h∈H}h⁻¹D. This is H-invariant, contains s, lies in D, and u(hp) is defined there for every h∈H. For h∈H let d_h be its derivative at s in the u-coordinate; the chain rule gives d_{hk}=d_hd_k. Define on this invariant neighborhood
\[
 c(p)=\frac1{|H|}\sum_{h\in H}d_h^{-1}u(hp).            \tag{23}
\]
It has c(s)=0, c′(s)=1, and c(kp)=d_kc(p), by reindexing h↦hk. Each d_h has finite order and hence modulus one.

**P026a — Invariant injective shrinking and rotation quotient [FREE].** The one-variable inverse function theorem gives a neighborhood W₀⊂U₀ on which c is a biholomorphism onto an open set. This follows also from the real inverse function theorem and P002: the derivative is invertible and complex linear, so the real smooth local inverse is holomorphic. Put W=⋂_{h∈H}hW₀. Then W is an H-invariant neighborhood of s, W⊂W₀, and c remains injective on W. Its image is an open neighborhood of 0. Choose a round disc Δᵣ⊂c(W) and set U=(c|_W)⁻¹(Δᵣ). Since c(hp)=d_hc(p) and |d_h|=1, U is H-invariant. The separation from translates by g∉H survives all these restrictions.

The image of H under d is a finite subgroup of ℂ*, hence the group of m-th roots of unity for some m≥1. For the precise finite-group argument, let m be the cardinality of this image. Lagrange’s theorem makes each element an m-th root of unity. There are exactly m distinct such roots over ℂ, so inclusion between these two finite groups of the same cardinality is equality. The trivial image has m=1. Its kernel acts identically in the injective c-coordinate. Thus the local orbit space, even for an ineffective action, has coordinate
\[
 q=c^m.                                                \tag{24}
\]
The power map has exactly these rotation orbits as fibres. It is a nonconstant holomorphic function for m≥1, and the one-variable open mapping theorem makes it open, including at zero. Consequently it induces a homeomorphism of the local quotient onto a disc.

**P027 — Holomorphic pullback on the saturated slice [FREE].** Let r:S→S/G be the orbit map. The coordinate q on r(U) from P026a has pullback c(g⁻¹p)^m on each gU. If p∈gU∩kU, then k⁻¹g∈H by the separation property. Writing p=gu gives k⁻¹p=(k⁻¹g)u, so invariance of c^m under H makes the two expressions equal. Thus q∘r is a well-defined holomorphic function on the open saturation GU=⋃_{g∈G}gU. In particular the pullback of any second quotient coordinate is holomorphic on the relevant overlap upstairs. At a branch point it is invariant under the local stabilizer.

**P027a — Complex structure on S/G [FREE theorem].** The coordinates (24) form a complex atlas. To verify transitions at a branch point, let F(c) be holomorphic on a disc and invariant under the m-th roots of unity. Since c↦c^m has precisely those fibres and is an open quotient map, F defines a continuous function H on the quotient disc, with H(c^m)=F(c). Away from zero the nonzero derivative of c^m gives local holomorphic inverse branches, so H is holomorphic there. It is bounded near zero: on a smaller closed c-disc, continuity of F gives a bound, which also bounds H on its image. Riemann’s removable singularity theorem gives a holomorphic extension across zero, and continuity forces its value there to be H(0). Hence H is holomorphic on the whole quotient disc. By P027, the pullback of any second quotient coordinate is such an invariant holomorphic F after restriction to a small invariant disc in the overlap. Its descent is therefore holomorphic. Applying the argument in reverse proves compatibility; away from branching inverse charts suffice. This proves the complex structure making S→S/G holomorphic with expressions (24), descent of invariant holomorphic functions, and uniqueness. This removable-singularity argument is the route used for the descent result; no coefficient comparison is required.

**P028 — Projection to the surface quotient and its limitation [FREE].** Apply P024 with the holomorphic quotient S→S/G just constructed. The map X→S/G is holomorphic even when the base action is not free. It need not be a submersion. For example let E=ℂ/(ℤ+iℤ), take a point a of exact order m>1, and let a cyclic group of order m act on Δ×E by
\[
 (z,[w])\longmapsto(e^{2\pi i/m}z,[w]+a).
\]
The total action is free, since no nonidentity power of the translation by a has a fixed point, and finite, hence properly discontinuous. The quotient projection is locally z↦z^m in the base and has zero differential at z=0. In general a fibre over an orbit [s] is the quotient of the torus over s by G_s, as a set and a topological space. Every representative can be moved over s, and two representatives over s differ exactly by a stabilizer element. This gives a continuous bijection from the compact stabilizer quotient onto the fibre in the Hausdorff X, hence a homeomorphism. No identification of this quotient with a complex torus is asserted. The conclusion needed here is a holomorphic projection. At a nonfree base orbit neither a submersion nor torus fibres are asserted. The additional group-family issue for affine actions is addressed in P028a–P028c.

Base change of this discussion must distinguish the map before taking the base orbit quotient from the possibly ramified coarse projection. For a holomorphic f:B′→S the family of planes P_{f(b′)} has the holomorphic torus map (b′,[x])↦(f(b′),[x]) of P022; its composite to X and then S/G is holomorphic. This assertion supplies no submersion at a nonfree orbit and does not require one.

**P028a — Free base action and the affine torus torsor [FREE].** For any base B of P001, if the base action is free and properly discontinuous, the quotient projection X→Y=B/G is a proper holomorphic submersion with fibres biholomorphic to complex tori. Write r:B→Y for the orbit map. Indeed, freeness on B implies freeness of the total action; and any group element meeting two compact sets upstairs meets their compact base projections, proving proper discontinuity upstairs. Let U⊂B be an open set with disjoint translates, so U→r(U) is biholomorphic. Every orbit over r(U) has exactly one representative over U. The open quotient map therefore identifies X|_{r(U)} with the restriction of the original family to U, biholomorphically. Its underlying projection is locally the topologically trivial compact-fibre bundle of P018. For a compact K⊂Y choose finitely many compact neighborhoods K_j, each lying in such a trivializing open, whose interiors cover K. Each preimage of K_j is compact by that trivialization; the preimage of K is closed in their finite union and hence compact. This is the finite compact-neighborhood argument also used in P031. No local holomorphic constancy of the tori is claimed.

For an affine action, X is in general a torsor under the group torus family A→Y obtained from the same linear parts with zero translations. That linear action is likewise free and properly discontinuous by its base action. It is biholomorphic by P022, and zero, addition, and inversion are equivariant under its linear maps and hence descend by P016. The fibrewise action of A on X is induced by addition upstairs: replacing a common base representative b by gb changes a+x into A_ga+(A_gx+t_g)=A_g(a+x)+t_g. Thus it is well-defined; its local expressions are holomorphic addition and are simply transitive on each fibre. Here “torsor” means precisely a holomorphic family with such a simply transitive fibrewise action, without a chosen zero section.

The complex structures just used have explicit anchors. For two descended affine families X₁,X₂ over Y, their fibre product X₁×_Y X₂ has, on a common base sheet, the quotient coordinates (z,w₁,w₂). Its two projections are (z,w₁,w₂)↦(z,w₁) and (z,w₁,w₂)↦(z,w₂), hence holomorphic. These agree on overlaps by the affine transition laws. Equivalently, use the diagonal quotient of the doubled family and its representative map to this fibre product; its coordinate formulas give those same projections. This includes A×_Y X and A×_Y A. The atlas on a fibre of X is anchored by its inclusion into X: under its identification with the torus over a representative b it is the fibre inclusion of P018 followed by the quotient map, hence holomorphic. Changing the representative is an affine fibre biholomorphism. Thus the statements concern the inherited fibre and fibre-product structures, not just unnamed transported atlases.

**P028b — The extra section for a group family [FREE].** To obtain a group family in the sense of P018 one must additionally choose an equivariant holomorphic section σ of the original torus family, satisfying
\[
 \sigma(gb)=A_g\sigma(b)+t_g(b)\pmod\Lambda.
\]
The new fibre coordinate [x]−σ(b) transforms by A_g alone. Translation by the holomorphic section and its inverse are holomorphic in local quotient coordinates, so it identifies X with A and supplies a descended zero, addition, and inversion. In the original affine coordinates these operations are σ, x+y−σ, and 2σ−x. Conversely a holomorphic section of X→Y pulls back to such a σ: over each evenly covered base neighborhood use the unique representative over its chosen sheet from P028a; these local representatives agree on B and satisfy exactly the displayed equivariance. In particular any group-family structure has a zero section and therefore supplies this missing datum. If t_g=0 modulo Λ for every g, the original zero section supplies it automatically. Freeness of the base alone does not imply the existence of σ.

For the self-fibre product X×_Y X use the same paired atlas and both holomorphic projections from P028a, with X₁=X₂=X. In these charts the addition supplied by σ has expression (z,w₁,w₂)↦(z,w₁+w₂−σ(z)). Its holomorphy is therefore a statement about this anchored self-fibre-product atlas; it retains all the torsor and section hypotheses above.

**P028c — A free-base example without a holomorphic section [FREE].** Put E=ℂ/(ℤ+iℤ) and let G=ℤ² act on ℂ×E by
\[
 (m,n)\cdot(z,[w])=(z+m+in,[w+n/2]).
\]
The base lattice action is free and properly discontinuous, so the total action has both properties by P028a. Its quotient projection to E has no holomorphic section. Suppose otherwise. Pulling the section back to ℂ gives a holomorphic f:ℂ→E with f(z+1)=f(z) and f(z+i)=f(z)+[1/2]. It lifts to an entire function F:ℂ→ℂ. One direct justification avoids any extra covering theorem: local holomorphic lifts exist by P015–P016; their differences on overlaps are locally constant lattice elements, so their derivatives glue to an entire function a. Integrating the Taylor series of a at 0 term by term gives an entire primitive F. Choose F(0) to lift f(0). Then f−[F] is locally constant and zero at 0, so it vanishes on the connected plane.

Continuity makes F(z+1)−F(z) a constant in ℤ+iℤ and F(z+i)−F(z) a constant in 1/2+ℤ+iℤ. Therefore F′ is doubly periodic. It is bounded on a compact period parallelogram, hence everywhere. Cauchy's derivative estimate on discs of arbitrarily large radius gives F″=0, so F(z)=cz+d. The difference equations give c∈ℤ+iℤ and ic∈1/2+ℤ+iℤ, impossible because multiplication by i preserves ℤ+iℤ and 1/2 does not belong to it. This proves the claimed absence of a holomorphic section.

**P029 — Holomorphic changes of base coordinate [FREE].** Replacing ζ by η=f∘ζ, where f is biholomorphic, replaces (4) by (f(z),L_{ζ^{-1}(z)}x). With the same quotient frame the transition is simply (z,w)↦(f(z),w). In the η-coordinate the coefficient is \(\widetilde L(\eta)=L(\zeta^{-1}(f^{-1}(\eta)))\); it is holomorphic by composition. The tensor (1) is intrinsic because j is, and (9) remains valid by the chain rule. When the quotient frame also changes, (7) is the complete transformation law. There is no extra derivative of f in the fibre coordinate.

**P030 — Restriction and arbitrary holomorphic base change [FREE].** For an open U⊂B, the construction from P|_U is precisely the restriction of the maximal atlas to U×V and to p⁻¹(U)⊂\(\mathcal T_P\). This follows by restricting (4),(12), or by P013 and quotient uniqueness. For any holomorphic f:B′→B, compose each local quotient matrix with f on f⁻¹(U). Surjectivity and its kernel equation are pointwise, so these data define the pulled-back period family. Its torus map
\[
 H_f:\mathcal T_{f^*P}\longrightarrow\mathcal T_P,\qquad
 (b′,[x])\longmapsto(f(b′),[x])
\]
is holomorphic by P022; equivalently descend its holomorphic vector-cover map through the lattice covering. In matched quotient coordinates it is (z′,w)↦(f(z′),w), with lattice coordinates L_{f(b′)}λ.

The fibre product B′×_B\(\mathcal T_P\) has the charts inherited from local submersion charts for p: write a torus chart as (z,w) with projection z, and replace z by f(z′), leaving (z′,w). The chart domain is the open inverse image of the original chart domain under (z′,w)↦(f(z′),w). The transitions are (12) with the base argument composed with f, hence holomorphic. Its first projection is holomorphic, and its second projection is H_f in these charts, hence holomorphic for the independently specified target atlas. The homeomorphism (b′,[x])↦(b′,(f(b′),[x])) and its inverse preserve these local coordinates, so are biholomorphic. The projections and representation equations anchor this assertion; defining a transported atlas and proving its defining transport biholomorphic alone would not establish it. No transversality assumption on f is needed because p is locally a projection. If U is G-invariant all affine actions restrict; otherwise each g still gives the biholomorphism over U and gU specified by (18).

**P031 — Flat bundles [FREE theorem].** Let \(\mathbb V\to B\) be a flat real vector bundle of rank 2n with a full lattice local system \(\boldsymbol\Lambda\). In flat local trivializations assume the negative eigenspaces P form a holomorphic plane family, equivariant under the locally constant real linear transition maps. On overlaps, P022 with constant A and t=0 identifies the constructions holomorphically; the cocycle of the original bundle gives the cocycle of these identifications. Thus \(\mathbb V\) and \(\mathbb V/\boldsymbol\Lambda\) acquire canonical complex structures, locally those of (4),(12), with proper holomorphic torus projection in the second case. Hausdorffness and second countability are the original bundle properties. For the proof of properness, the bundle projection is closed: in each trivializing open U it is the product projection U×(V/Λ)→U, which is closed because V/Λ is compact. If C is closed in the total space, its image intersects each U in a closed subset of U, so its whole image is closed. The projection is continuous and its fibres are compact. The closed-map criterion for proper maps between these Hausdorff spaces now gives properness. This is also an alternative to the finite compact-neighborhood proof retained in P028a. In a flat trivialization the tangent tensor is (1), and constant linear changes preserve it, so this is intrinsic to the flat connection.

**P032 — Affine bundles and translations [FREE].** The same gluing proof applies to affine torus bundles with transition functions x↦A_{βα}x+t_{βα}(b), where A_{βα} is locally constant and integral, the periods are covariant, and the affine terms satisfy P021 locally, with the cocycle interpreted modulo the lattice when needed. The overlaps (18) are biholomorphic and satisfy the given cocycle, so the resulting complex atlas exists on the original bundle and its projection is holomorphic. Fibres are affine complex tori, or torsors under the corresponding complex torus groups; a zero section is not implicit. For a flat affine bundle the t_{βα} are locally constant, and their holomorphy is automatic. These are the arbitrary-rank flat torus-bundle forms of the theorem.

**P033 — Differentials of changing affine coordinates [FREE].** To make the splitting issue explicit, let t:B→V be smooth and T_t(b,x)=(b,x+t(b)). Pulling back (1) gives
\[
 T_t^*\mathcal J(v,u)=
 \bigl(jv,J_bu+J_bdt(v)-dt(jv)\bigr).                 \tag{25}
\]
Indeed DT_t(v,u)=(v,u+dt(v)); apply (1) and then subtract dt(jv) in the inverse derivative. The pullback remains split exactly when (16) holds with h the identity, equivalently when L_bt(b) is holomorphic by P021. Thus an arbitrary smooth affine change of fibre coordinate is not justified by plane equivariance alone. Formula (25) also explains the counterexample P019.

**P034 — Optional alternating forms [FREE].** Nothing above uses an alternating form. For any real bilinear form ω, preservation by J is equivalent to ω_ℂ|_P=0; neither alternation nor nondegeneracy is needed for this equivalence. In one direction, for p,q∈P, invariance gives ω(p,q)=ω(Jp,Jq)=−ω(p,q), so it is zero. Conjugation gives the same on cP. Conversely, decompose two vectors into their P and cP components. Same-summand pairings vanish, and each cross pairing is multiplied under J by (−i)i=1, proving invariance. If ω is alternating and J preserves it, the form g(u,v)=ω(u,Jv) is symmetric, since ω(v,Ju)=ω(Jv,J²u)=−ω(Jv,u)=ω(u,Jv). This calculation imposes no sign, and g need not be positive. Every construction above remains valid on any such indefinite locus.

**P035 — An explicit indefinite example [FREE].** On V=ℝⁿ_x⊕ℝⁿ_y with ω=Σdx_a∧dy_a take any complex symmetric Z=X+iY with Y real invertible and symmetric. The quotient map L(x,y)=x+Zy has kernel P={(−Zy,y):y∈ℂⁿ}; the isotropy assertion has the following explicit proof. For p=(−Zy,y) and q=(−Zz,z), complex bilinearity gives ω_ℂ(p,q)=−(Zy)ᵗz+(Zz)ᵗy=yᵗ(Z−Zᵗ)z, which is zero when Zᵗ=Z. Every vector in P has this displayed form by the kernel equation. This proves isotropy without an invertibility assumption on Im Z. When Y is invertible, P004 and (6) give the negative-plane complex structure J, and P034 applied to this isotropy proves ω(Ju,Jv)=ω(u,v) for the stated standard symplectic form. Thus the compatibility equivalence has a concrete consumer. Formula (6) defines J. For u=(x,y), put a=x+Xy. Directly solving L(Ju)=iL(u) gives
\[
 J(x,y)=\bigl(-Yy-XY^{-1}(x+Xy),\ Y^{-1}(x+Xy)\bigr),
\]
and hence
\[
 \omega(u,Ju)=a^tY^{-1}a+y^tYy.                      \tag{26}
\]
The formula for J needs only invertibility of Y, not symmetry. Formula (26) additionally uses symmetry of X; symmetry of Y is unnecessary for that algebraic identity. The substitution (x,y)↦(a,y) is invertible. If Y has signature (p,q), (26) has signature (2p,2q). Taking n=2 and Z=diag(i,−i) gives signature (2,2). This example shows concretely why replacing det Y≠0 by positive definiteness would discard legitimate inputs to the theorem.

**P036 — A cover of quotient matrices as input [FREE].** A consumer may supply an open cover of B and holomorphic matrices L_α(b):W→ℂⁿ whose restrictions to V are real isomorphisms and whose kernels agree on overlaps. These are cover data for the single primitive P005. Choose an index containing b and set P_b=ker L_α(b); the overlap equation makes this independent of index. Real surjectivity implies complex surjectivity. To check the period condition, if ker L∩c(ker L) contained v≠0, its conjugation-invariant intersection would contain a nonzero real vector, one of v+cv or i(v−cv), contradicting real injectivity. Also dimℂW=dimℝV=2n, since the real restriction is an isomorphism to ℂⁿ. Rank-nullity gives dimℂker L=n; the conjugate has the same dimension, so their zero intersection gives W=ker L⊕c(ker L). Each L_α is already a local witness of P005, by the overlap equation. No kernel-to-injective-frame conversion or equivalence theorem is needed. Equations (3)–(12) supply all charts and fibre identifications. Equivariance can be checked through L_{gb}A_g=C_g(b)L_b; (14) constructs C_g holomorphically.

**P037 — Logical extent [FREE].** The theorems establish existence and corrected uniqueness for the split product, a proper holomorphic torus family in arbitrary rank, explicit coordinates and their transformations, equivariant affine descent, holomorphic projection to a surface quotient including its finite stabilizers, and restriction and base change. No global period function has been assumed to exist without being supplied as the input of this universal theorem. For a particular application, proving holomorphy, nondegeneracy, and equivariance of its period map is separate mathematics. Extending the complex structure through a toric cap also requires its actual overlap to be biholomorphic; smoothness or equality of monodromy does not establish that premise.

**P038 — Use by C3, C4, and C5 [FREE interface].** C3 may use either the plane input or the equivalent matrices in P036, in rank four, and receives the split charts (4), lattice transitions (12), and automatic holomorphy of constant real affine shifts. C4 may use (18) at finite stabilizers and P024–P028; it need not assume the base action is free. C5 may restrict to any punctured neighborhood by P030 and use (12),(18),(25) to check its overlap or change of marking. None of these conclusions chooses periods, proves cusp asymptotics, or changes a given attaching map. These are universal implications; there is no CHARGED theorem or construction in this document.

**P038a — Application target [CHARGED annotation, not a theorem input].** This universal construction supplies the regular-family ingredient in §2, “Structure and declared dependencies,” subsection “The analytic import,” Interface 2.3(ii), of *S6-three-steps-V8.tex* (source lines 309–365, particularly 343–359). The exact native target is `Center.Native.AnalyticRealization Center.Native.closedCenter`. Writing X₀=`closedCenter.Space 0` and E₃=`EuclideanSpace ℂ (Fin 3)`, its two fields are a `ChartedSpace E₃ X₀` and, for that atlas, `IsManifold 𝓘(ℂ,E₃) 1 X₀`: a complex atlas on the named carrier with complex C¹ transitions. These identifiers specify the application target only; they do not enter the ordinary proof. Holomorphy of the projection to the native compactified base is an additional conclusion of the native construction, not a field of this target. The paper's definition in lines 327–340 also asks for a stronger smooth comparison; C2 does not assume or prove that comparison and does not prove the entirety of Interface 2.3.

**P038b — Native fibre and the two acting groups [CHARGED application requirements].** For the open part, the real vector space of this text is `Center.Native.E 4`, with homology lattice Λ. It is not the cohomology lattice named V in the native lattice definitions. Once C3 supplies a holomorphic negative period plane with P∩P̄=0 and covariance for the native homology monodromy, this theorem supplies complex dimension three and the stated affine coordinate formulas. The shifts are constant, so P021 proves their holomorphy. In P024 the acting group on the torus family is Γ with its induced affine action. In a direct use of P015 on ℍ×E 4, the acting group is the native `DeckGroup`, denoted Γ̃. This deck group itself cannot be used as the free properly discontinuous group on the torus family: its lattice subgroup acts trivially there, so freeness fails, and the infinite kernel violates (11) on singletons. The application must supply the relevant action hypotheses for the chosen quotient presentation.

**P038c — Identification of the open quotient [CHARGED application requirement].** The native open carrier X° is defined as (ℍ×E 4)/Γ̃. Thus a direct application of P015 uses this literal quotient and its existing quotient topology. If instead P024 is applied after division by Λ, one must identify (ℍ×(E 4/Λ))/Γ with that carrier by the map [(z,[x])]↦[(z,x)], checking it is well-defined, is a homeomorphism, and commutes with the quotient maps and projection to ℍ/Γ. These checks must use the actual induced affine action and native lift relations; they are not supplied merely by calling both presentations torus bundles. With that quotient identification, the atlas of the chosen quotient is the atlas placed on X°. Where compatibility with the existing open real smooth structure is asserted, the period charts and their real smooth inverses (4)–(5), followed by the real quotient charts of P016, provide the required comparison. None of these statements asserts a comparison of the closed smooth structures.

**P038d — Closed extension and attaching maps [CHARGED application requirements].** The closed-center target further requires the finite neighborhoods, the cusp cap, and biholomorphy of the actual attaching maps and their inverses, with agreement on overlaps and the stated covering of X₀. Those conclusions are not proved here. Neither the old analytic construction nor the stronger smooth comparison in the paper is an input. This theorem imposes no positivity condition on periods and makes no claim of compatibility with the closed center's existing smooth atlas. These are explicit additional application requirements, not extra hypotheses concealed in the FREE period-plane theorem.

**P039 — Source of the argument [FREE].** The two accepted example documents specified in the brief were read for their ordinary-mathematical conventions. The local quotient-matrix idea in research memo R01, P06–P07, and the negative-eigenspace and affine-coordinate qualifications in R06, P010 and P019, were consulted as idea pools. The proof above supplies every step it uses independently. No old analytic construction, old period choice, or identification with an old threefold was consulted as a mathematical input. In particular no choice of a particular period was learned from that construction. The uniqueness qualification P001/P019 and the distinction P028 between a holomorphic projection and a submersion after a nonfree base action are retained. The accepted independent review additionally makes properness descent fully general, expands the local quotient arguments, distinguishes affine torsors from group families, and identifies the application target. The cited paper passage and the native target definitions were inspected only to identify that target and its scope, not to obtain an analytic construction or a period choice.

**P040 — Boundary conventions [FREE].** The assertions include n=0: W=P=0, the lattice is trivial, matrices of size zero act on the zero vector space, and the family is B itself. Disconnected bases are handled componentwise; all formulae and local arguments are unchanged. Manifolds have no boundary. Lattices are full when compact tori and proper projection are claimed.

**P040a — Arbitrary discrete additive subgroups [FREE].** Let D be any discrete additive subgroup of V, with discreteness understood in the subspace topology. Fix a norm on V and choose ε>0 with D∩B_ε(0)={0}. Distinct elements of D have distance at least ε, since their difference belongs to D. A compact subset of V is covered by finitely many balls of radius ε/3, each containing at most one element of D: two points in one such ball would have distance less than 2ε/3. For compact K,L⊂B×V, every translating element meeting K with L belongs to the compact difference of their V-projections, so only finitely many elements of D occur. Translation is free and holomorphic by P014. Therefore P015 gives a complex manifold (B×V)/D with holomorphic projection. Properness of that projection is not claimed.

**P040b — Necessity of compact inverse images in P025 [FREE].** Take B=ℂ, V=ℂ as a real vector space, constant J=i, D={0}, and G=ℤ acting by k·(b,x)=(b,x+k). The total action satisfies (11), by the same separation argument for the integer translations of V. Its action on B is trivial and fails (11), since every k fixes any singleton. The projection has noncompact fibres, so it does not satisfy P025's compact-inverse-image premise. This proves why the full-lattice compactness conclusion cannot simply be dropped from that application.

**P041 — Minimal standard inputs [FREE].** Apart from the explicitly proved lemmas, the proof uses finite dimensional linear algebra (basis extension, direct sums, determinants), elementary finite-dimensional real topology (Heine–Borel compactness, the real inverse function theorem), and one-variable Cauchy theory, including the holomorphic inverse function theorem, the open mapping theorem, and Riemann’s removable singularity theorem. P026a also uses Lagrange’s theorem and the fact that there are exactly m complex m-th roots of unity; P031 uses the closed-map criterion for a continuous map with compact fibres between Hausdorff spaces. Their hypotheses are verified where used. The conversion from an injective frame, quotient bundle, complex atlas, free quotient theorem, and finite stabilizer coordinate have all been written explicitly; a general Grassmannian atlas is not an input. Hatcher's numbered result in P016 supports only the covering assertion. No theorem of Bredon or Fulton is invoked, so no theorem numbers from them are attached to a statement outside their scope.

**P042 — Independence of choices [FREE].** Changing the complements, quotient bases, or base coordinates replaces the generating atlas only by the transitions (7). Changing lattice lifts gives (12). Hence these choices define the same maximal complex structure. The real-linear identification of a general lattice with ℤ²ⁿ is used only for the elementary discreteness and compactness arguments; (14) shows naturality under an arbitrary real lattice isomorphism. Thus the theorem is independent of any preferred basis, polarization, or normalized period matrix.

**P043 — Completion [FREE].** Equations (4)–(6) are the promised explicit charts and inverses. Equation (9) proves directly that they integrate the specified split form. Equations (12), (18), and (20) give the lattice, affine, and group transformation laws. Equation (24) and paragraphs P029–P030 give the base quotient, holomorphic coordinate change, and restriction statements. Every mathematical conclusion in this text is proved under the stated general hypotheses; no unresolved analytic assumption has been introduced into the FREE theorem.
