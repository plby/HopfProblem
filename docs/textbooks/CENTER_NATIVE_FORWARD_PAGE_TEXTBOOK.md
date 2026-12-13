Model: GPT-6 (Codex). Effort: xhigh.

# Amendment 2026-11-09T10:21:27+01:00 (parabolic data fields; piece swap; P018r)

Author candidate for independent joint review of FP and HR. Fifteen of the seventeen proposed fields are removed; sector_antitone and coordinate_constant are retained because the recorded sector_shrink and landed coefficientEquiv use them. The native pieces are swapped, and the single composite deck normalizer is c·a₁⁻¹. The one changed public theorem statement is nativeTwoOpenParabolicGeometry_piece (slitPiece s becomes slitPiece (1 - s)). No new GO is asserted. Both ledger identities and the current probe evidence are in PARABOLIC_FIELDS_AMENDMENT_RECEIPT.md. Earlier amendment headers, hashes and probe transcripts remain provenance, not certification of this candidate.

# Amendment 2026-11-09T07:56:56+01:00 (fixed-cut computation; P009b coordinate evaluation; P010/P012–P013/P018a/P037; R13 prerequisites)

# Amendment 2026-11-09T05:28:23+01:00 (parabolic vanishing criterion; N12 decomposition, N12c–N12h, N13c; HR N09aaa/N09aab/N09aac/N18b/N19)

# The three lower integral transgressions of the completed torus center

Model: GPT-6 / Codex. Reasoning effort: xhigh.
2026-10-20. Accepted canonical ordinary mathematical proof, conditional on C1–C4.

Accepted after independent mathematical review with corrections 1–6 incorporated. Original draft: CENTER_NATIVE_FORWARD_PAGE_TEXTBOOK_DRAFT.md, SHA-256
ecb80eb854106e3fc055d507da664f509f7dc3977cc0d1f37d7802da06d4e7c3.
Independent review: CENTER_NATIVE_FORWARD_PAGE_TEXTBOOK_REVIEW.md, SHA-256
6a4d91380a09472fd112bbc0db2dbb75aeeaeccb7c5aec2600c1da31cdbd23da.

Corrections incorporated:

1. The appended receipt R001 specifies the geometrically normalized literal differentials and distinguishes degree 1–3 cohomology from the stronger homology and orientation conclusions.
2. C1 and the FREE cochain arguments have explicit topological hypotheses; P034b–P034c establish path connectedness before the character applications.
3. P009 and P023a supply the correct Čech references and simultaneous refinements; P014, P024–P025 and P031 use them.
4. P031a–P031c construct the singular-sheaf/injective-resolution filtered comparison and identify the cup pairing on every inverse-image open, including singular neighborhoods.
5. P027 gives the mapping-fibre and injective-section Mayer–Vietoris calculation, with one universal sign.
6. P004a, P034–P034a, P042–P042a, P044 and P048–P051a separate general statements, numerical applications, and unperformed alternatives.

Rejected corrections: none. Original paragraph labels P001–P052 are retained; additions have lettered sub-labels. The draft and review are preserved. This acceptance freezes the corrected ordinary mathematics relative to C1–C4; it does not certify those geometric inputs or a formal implementation. R001 is outside the continuous mathematical proof and records the existing formal receipt solely to delimit the conclusion, as required by correction 1.

## Stage-5 return additions

2026-10-20. The original accepted text, SHA-256 2571911a703214b7ec52672de729af8e7625ad339f5bb3b25bd7a25a306d204f, remains byte for byte unchanged. Its acceptance remains in force for all previously present labels.

The following 26 additions are now **accepted after independent delta review, with corrections 1–6 incorporated**, conditional on the unchanged C1–C4 inputs. Review: CENTER_NATIVE_FORWARD_PAGE_TEXTBOOK_REVIEW_2.md, verdict ACCEPT WITH LISTED CORRECTIONS, SHA-256
625427349df68f5ccdc9775c178652e71626853364d18146260aa4b8ed7c6731.
The review examined textbook SHA-256 860f62476c12481bf527af3fb25bde8db6ef5a1afaed551699c27d20f14b805c and decomposition SHA-256 0a1b137cbc69305f48e43860c8d10fdd805f4161d39567b49bacd2ed5c3f14aa.

Added subparagraphs: P005a, P006a, P007a, P009b, P012a, P013a, P016a, P017a, P018a, P019a, P020a, P022a, P023b, P023c, P024a, P027a, P030a, P031d, P032a, P035a, P039a, P041a, P043a, P045a, P045b, P046a.

Corrections incorporated:

1. P023c and N08d: the connecting representatives differ by a boundary; comparison uses compatible injective resolutions with degreewise split exact rows.
2. P027a, RE and N15–N15a: nonnegative injective resolutions give a section-acyclic mapping-fibre model and the common global representative of the edge section.
3. P045a: the surviving graded term is only possibly nonzero, including unit charge.
4. P023c, RČ and N08c: the presheaf comparison passes through degreewise sheafification and has the corresponding hypercohomology target.
5. P031d, P032a, RQ and the literal-transgression input registers: the degree is b=q+1 with q nonnegative; both product degrees are positive, while general bounded-below complexes retain integer grading.
6. N15d, N22c, N23, N23b and N23c: source paragraphs now cite the assertions and proofs actually used; the physical-source table is recalculated.

Rejected corrections: none. This acceptance concerns ordinary mathematics. It does not certify elaborated interfaces or discharge the separate C2/C3 geometric and typed inputs. The unused alternatives remain outside the chosen proof.

The additions respond to CENTER_NATIVE_FORWARD_PAGE_LEDGER.md, SHA-256 afeceead269e04faf59e9bf6014c5590f84d72120996c8250d5770f4cbdb66d0. They introduce no assumed differential, product derivation, or total-cohomology vanishing. P027a fixes the common sign within the original accepted sign allowance. No previously accepted statement is replaced.

**P001 — Scope and precise dependence.** This proves Propositions 4.8 and 4.9, Corollary 4.10, and Lemma 4.11 of *S6-three-steps-V8*, from the local geometric inputs stated in P004–P007. These inputs are the construction and its preceding specialization lemmas, not hypotheses about a differential or the cohomology of the completed space. In particular, the local specialization theorem is not proved afresh here. Its exact content and its use are exposed below. The proof is self-contained relative to those stated geometric inputs and the explicitly named standard cohomological foundations in P009. It is not an unconditional replacement for a proof of the cusp specialization theorem. Paragraph labels P001, P002, … are the stable source coordinates for the accompanying decomposition.

**P002 — Classification.** FREE means a statement about arbitrary spaces, sheaves, complexes, or abelian groups, with no special constants from this example. CHARGED means a fact or calculation about this marked center. A CHARGED application may use a FREE theorem without making the theorem specific to this construction. Every external mathematical input is recorded as one of these two kinds. All coefficients are integers. Juxtaposition of fibre cohomology classes means their cup product, identified with exterior product. Cohomological spectral sequences have differential of bidegree $(r,1-r)$.

**P003 — Conclusion.** Put $p=12\ell-1$. With one compatible choice of orientation and with the primitive coordinates specified below, the literal Leray differentials satisfy
\[
 d_2(12\gamma)=p\omega,\qquad
 d_2(2q)=p\omega\bar\delta,\qquad
 d_2(2\gamma uw)=p\omega[\gamma\delta].                 \tag{1}
\]
The second and third equalities require two Leibniz identities, not merely a module action by base cohomology. The first equality is obtained by comparing two actual degree-one classes on the open center and the cusp cap. If $p=\pm1$, then $H^1(X_\ell)=H^2(X_\ell)=H^3(X_\ell)=0$. For integral $\ell$, the case $p=1$ does not occur; $p=-1$ is exactly $\ell=0$. The algebraic statement for either unit is useful independently of this last arithmetic observation.

## Fixed geometric inputs

**P004 — The regular part (CHARGED input C1).** The map $f:X_\ell\to B=S^2$ is continuous, proper, and surjective, with connected fibres. The total space is locally contractible and hereditarily paracompact Hausdorff: every open subspace is paracompact. Local contractibility and Hausdorffness also pass to open subspaces. These assumptions apply to all inverse-image opens and all their refinements, not merely the displayed cap cover. Let $U=B\setminus\{p_0,p_1,p_2\}$, with $p_0$ the cusp, and write $j:U\hookrightarrow B$. On $U$, $f$ is the marked four-torus bundle. Set
\[
 V=\mathbb Z\gamma\oplus\mathbb Zu\oplus\mathbb Zw\oplus\mathbb Z\delta,
 \quad M_b=\bigwedge^b V,
 \quad q=uw+6\gamma\delta,
 \quad v=\gamma uw\delta.
\]
Let $\Lambda=\operatorname{Hom}(V,\mathbb Z)$, with dual basis $(\widehat\gamma,\widehat u,\widehat w,\widehat\delta)$; the marked fibre torus is $(\Lambda\otimes\mathbb R)/\Lambda$. Evaluation of the cohomology element $\gamma$ is the homomorphism $\gamma:\Lambda\to\mathbb Z$. The monodromies on $V=H^1(T^4)$, acting on column vectors, are
\[
T_1=\begin{pmatrix}1&0&-6&2\\0&-1&1&1\\0&-1&0&1\\0&0&0&1\end{pmatrix},\quad
T_2=\begin{pmatrix}1&6&0&-3\\0&0&-1&1\\0&1&0&0\\0&0&0&1\end{pmatrix},\quad
T_0=\begin{pmatrix}1&0&0&1\\0&1&-1&0\\0&0&1&0\\0&0&0&1\end{pmatrix}.
\]
Here $T_0=(T_1T_2)^{-1}$, and monodromy on $M_b$ is the exterior power. Put $L_b=R^bf_*\mathbb Z|_U$ and $F_b=R^bf_*\mathbb Z$. The marked identifications $L_b\leftrightarrow M_b$ preserve cup products. By P004a, the affine translations in these marked monodromies do not alter their action on cohomology. All fibres have cohomology zero above degree four, and the local stalk-to-fibre comparisons identify these groups with the stalks of $F_b$. Consequently $F_b=0$ for $b>4$, by the stalk criterion in P004a. This last assertion is required for the zero product used in P041.

**P004a — Three elementary general facts (FREE).** Translation by $a$ in a torus $(\Lambda\otimes\mathbb R)/\Lambda$ is homotopic to the identity: choose a lift $\widetilde a$ and use $[x]\mapsto[x+t\widetilde a]$, $0\leq t\leq1$. A sheaf whose stalks vanish is zero: a section has zero germ everywhere, hence vanishes on a neighborhood of every point and then vanishes by uniqueness in the sheaf axiom. Finally a homomorphism $\psi:G\to\mathbb Z$ kills every finite-order element, since $g^m=1$ implies $m\psi(g)=0$. These facts have no dependence on the marked construction.

**P005 — Finite specialization (CHARGED input C2).** At $p_i$, $i=1,2$, a small cap retracts onto the free affine quotient $S_i=T^4/C_{m_i}$, where $m_1=3,m_2=4$. Its stalk specialization is the actual covering pullback
\[
 H^b(S_i)\longrightarrow M_b^{T_i}.
\]
It is injective in every degree $0\leq b\leq4$. In degree one its image consists of the invariant characters $\xi$ satisfying $m_i\mid\xi(v_i)$, where $\gamma(v_1)=1$, $\gamma(v_2)=-1$. The full cokernel orders in degrees $1,2,3,4$ are respectively $(3,1,1,3)$ and $(4,2,2,4)$. Intersections with the common invariant lines in degrees $1,2,3$ are
\[
\begin{array}{c|cc}
 &i=1&i=2\\\hline
\mathbb Z\gamma&3\mathbb Z\gamma&4\mathbb Z\gamma\\
\mathbb Zq&\mathbb Zq&2\mathbb Zq\\
\mathbb Z\gamma uw&\mathbb Z\gamma uw&2\mathbb Z\gamma uw.
\end{array}
\]
This is exactly the part of the paper's finite specialization lemma used here. Full cokernel orders, not just intersections with one line, are needed to prove the middle-column vanishings. The parity and intersection-form argument proving this input is prior to the present task; an assertion of invariant ranks alone cannot replace it.

**P005a — The finite-point comparison square (CHARGED; accepted after delta review).** Write $\rho_b:F_b\to j_*L_b$ for the restriction unit. Fix a nearby marked fibre and radial transport in a small punctured disc about $p_i$. Let
\[
 e_{i,b}:(F_b)_{p_i}\longrightarrow H^b(S_i;\mathbb Z),\qquad
 \nu_{i,b}:(j_*L_b)_{p_i}\longrightarrow M_b^{T_i}
\]
be, respectively, canonical fibre evaluation followed by the actual central-fibre homeomorphism, and evaluation of an invariant nearby section. Let $\tau_b:H^b(T^4;\mathbb Z)\to M_b$ be the additive period marking, and let $P_{i,b}:H^b(S_i)\to M_b^{T_i}$ be $\tau_b\pi_i^*$ with codomain restricted to invariants. Then the map assertion supplied by C2 is
\[
 \nu_{i,b}(\rho_b)_{p_i}=P_{i,b}e_{i,b}.                 \tag{F}
\]
Indeed a germ is represented on a sufficiently small cap by the pullback of its central-fibre class under the retraction. Restricting to a nearby slice and retracting is the actual covering $\pi_i$, as stipulated by C2. This proves (F) on representatives; shrinking commutes with each restriction, so it proves the equality on the stalk. Injectivity and every image, index and common-line assertion in P005 are assertions about this $P_{i,b}$, hence about this unit, not about an unnamed isomorphic lattice. Evaluation is available in all degrees; the finite quotient has cohomology zero above four.

**P006 — Cusp specialization (CHARGED input C3).** For sufficiently small cusp discs, the compatible retractions onto the central fibre $W$ identify the actual stalk specialization with
\[
 H^b(W)\xrightarrow{\sim} M_b^{T_0},\qquad 0\leq b\leq4.
\]
Thus $F_b\to j_*L_b$ is an isomorphism at $p_0$, not merely a map between groups of the same rank. Compatibility with restriction to a nearby fibre is part of this input. This is the paper's marked unimodular cusp specialization theorem, invoked in §4 through Lemma 4.4. Its collapse construction and its integral source cohomology calculation are substantial CHARGED inputs; a unimodular matrix without the geometric identification of its source does not establish this assertion.

**P006a — The cusp comparison square (CHARGED; accepted after delta review).** With the same restriction unit, define $e_{0,b}:(F_b)_{p_0}\to H^b(W)$ by canonical evaluation and the actual fibre homeomorphism, and $\nu_{0,b}:(j_*L_b)_{p_0}\to M_b^{T_0}$ by radial transport and nearby evaluation. If $c:T^4\to W$ is the marked collapse, put $P_{0,b}=\tau_bc^*$ with invariant codomain. For $0\leq b\leq4$ C3 and its nearby compatibility give
\[
 \nu_{0,b}(\rho_b)_{p_0}=P_{0,b}e_{0,b}.                 \tag{C}
\]
To verify the equality, represent $e_{0,b}^{-1}(\alpha)$ by $R_\epsilon^*\alpha$ on a cofinal tube. Its nearby restriction is $j_r^*R_\epsilon^*\alpha=c^*\alpha$, by the specified homotopy between collapse followed by inclusion and the nearby inclusion. This is independent of the smaller tube, proving (C). The three displayed maps are bijective in these degrees. For higher-degree stalk vanishing use the all-degree evaluation and the higher vanishing of $H^*(W)$, rather than extrapolating the degree-two collapse matrix.

**P007 — Open center, cap, and meridian (CHARGED input C4).** Write $A=B\setminus\{p_0\}$ and let $D\subset B$ be a small open cusp disc. Then $A\cap D=C$ is a punctured disc. The preimages are the open center $O=f^{-1}A$, the cusp neighborhood $N=f^{-1}D$, and a mapping-torus collar $M=f^{-1}C$. Write $t_\lambda$ for the translation loop associated to $\lambda\in\Lambda$, and $g_1,g_2$ for the chosen affine lifts of the two finite meridians. On fundamental groups the following marked facts hold. The open center has a character $\chi:\pi_1(O)\to\mathbb Z$, with
\[
\chi(t_\lambda)=12\gamma(\lambda),\qquad
\chi(g_1)=4,\qquad \chi(g_2)=-3,
\quad g_0=(g_1g_2)^{-1},\quad\chi(g_0)=-1.
\]
The cap group is $\bar\Lambda=\Lambda/\langle\widehat w,\widehat\delta\rangle$, and $\gamma$ descends to it. The cap-side meridian $\mu\in\pi_1(M)$ maps to zero in $\pi_1(N)$ and to
\[
 t_{\ell\widehat\gamma}g_0\in\pi_1(O).
\]
For the fundamental-group clause of P046 alone we also retain the construction's open-center presentation
\[
 \pi_1(O)=\langle\Lambda,g_1,g_2\mid
 [\Lambda,\Lambda]=1,\quad g_i t_\lambda g_i^{-1}=t_{A_i\lambda},
 \quad g_1^3=t_{v_1},\quad g_2^4=t_{v_2}\rangle,
 \qquad A_i=(T_i^{-1})^{\mathsf t}.
\]
This is the local cap/van Kampen description preceding the ledger in §4. The boundary map to the cap group is onto and kills exactly the normal subgroup generated by the collapsing fibre subgroup and its cap meridian. These extra presentation facts are not consumed by the transgression calculation. A fibre loop maps on either side to its marked lattice class. The projection $\pi_1(M)\to\pi_1(C)=\mathbb Z$ kills the fibre subgroup and sends $\mu$ to (1). These statements are precisely the degree-one boundary data; neither a full fundamental-group computation of $X_\ell$ nor an assertion about its homology is an input.

**P007a — Typed boundary markings and their squares (CHARGED; accepted after delta review).** To use C4, retain actual based homeomorphisms $h_O:O_{\rm geom}\to f^{-1}A$, $h_N:N_{\rm geom}\to f^{-1}D$, $h_M:M_{\rm geom}\to f^{-1}C$ and maps $a:M_{\rm geom}\to O_{\rm geom}$, $b:M_{\rm geom}\to N_{\rm geom}$. Their required equations are
\[
 h_Oa=\iota_Ah_M,\qquad h_Nb=\iota_Dh_M,\qquad
 f h_M=\iota_C\,\operatorname{pr}_C .
\]
If the geometric pieces are defined as the inverse images, these are identities. Otherwise they are the inclusion squares in the construction and are part of the geometric marking, not consequences of an abstract group isomorphism. On fundamental groups choose the induced identifications $\phi_O:\pi_1(O)\to G_O$, $\phi_N:\pi_1(N)\to\bar\Lambda$, $\phi_M:\pi_1(M)\to G_M$. The actual inclusion maps satisfy $\phi_O(\iota_A)_*=a_*\phi_M$, $\phi_N(\iota_D)_*=b_*\phi_M$. In $G_M$, the projection $w:G_M\to\mathbb Z$ is onto, has kernel the fibre subgroup, and $w(\mu)=1$; $a_*(\mu)=t_{\ell\widehat\gamma}g_0$, $b_*(\mu)=1$. On fibre translations both maps are the marked lattice maps. These equations follow by applying the based fundamental-group functor to the displayed topological squares and using C4. A change of basepoint conjugates the group maps and hence leaves every integer character unchanged.

**P008 — The extension is not to be replaced by a split one (CHARGED clarification).** The affine deck group of $O$ fits into an extension by $\Lambda$ of the orbifold group $\Gamma=C_3*C_4$. The chosen lifts satisfy $g_1^3=t_{v_1}$, $g_2^4=t_{v_2}$. It is not legitimate to write this as $\Lambda\rtimes\Gamma$ with these lifts. Indeed its restriction over $C_3$ cannot split: every lift of its distinguished generator has charge (4+12n), whereas an element of order three has charge zero by P004a. This integer cannot be zero. Over the pair of pants, the base group is free and the *linear regular bundle* does have group $\Lambda\rtimes F_2$. These are different statements. The calculation below uses only the actual character and meridian of P007.

## Standard constructions and the lower page

**P009 — FREE foundations and precise reference scope.** We use sheaf cohomology as the right derived functor of sections, injective resolutions, and the hypercohomology spectral sequence of the canonical truncation filtration. For $K=Rf_*\mathbb Z$, it is
\[
 E_2^{a,b}=H^a(B,F_b)\Longrightarrow H^{a+b}(X_\ell).
\]
The existence and convergence statement is [Stacks Project, Lemma 20.13.4](https://stacks.math.columbia.edu/tag/01EY), applied to the constant structure sheaf $\mathbb Z$ and the bounded below complex $\mathbb Z_X[0]$. It does not assert multiplicativity. [Stacks Project, Lemmas 20.25.1–20.25.2](https://stacks.math.columbia.edu/tag/01FP) provide the complex comparison and its acyclic-cover criterion; they do not say that every cover is acyclic. For a compact Hausdorff base, refinement-limit Čech cohomology agrees with derived-functor sheaf cohomology by [Stacks Project, Lemma 20.16.2](https://stacks.math.columbia.edu/tag/09V0). P023a explains the simultaneous refinements needed to use this comparison.

The torus ring $H^*(T^n;\mathbb Z)=\bigwedge^*H^1(T^n;\mathbb Z)$ follows by evaluation of ordered coordinate cup monomials on the coordinate subtorus basis, as expanded in P009b (Hatcher, Example 3.16). Degree-one generators evaluate to one on the corresponding period loops. Hatcher's Lemma 3.6 is the singular-cochain Leibniz formula used in P030, not a theorem about a singular Leray map. See [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf). The singular-sheaf resolution is stated precisely in P031a. No theorem of Fulton is used after C3. The obstruction and restricted multiplicative statements are proved below.

**P009a — Scope of the ordinary-cover arguments (FREE).** The arguments P023–P025 for bounded below sheaf complexes use a compact Hausdorff base $B$. The singular-cochain argument P029–P033 additionally assumes a continuous map $f:X\to B$ with $X$ locally contractible and hereditarily paracompact Hausdorff. No constructibility, properness, or connected-fibre condition is needed for that general product theorem. These are sufficient hypotheses for the proof supplied here, not a claim that the theorem fails for other bases. In the application $B=S^2$ and C1 supplies the source hypotheses. P026 is a theorem in sheaf cohomology; singular classes enter its application through the natural singular–sheaf comparisons on the inverse-image opens.

**P009b — The torus ring map and additive marking (FREE; accepted after delta review).** For a free lattice $\Lambda$ of rank $r$, put $V=\operatorname{Hom}(\Lambda,\mathbb Z)$ and $T_\Lambda=(\Lambda\otimes\mathbb R)/\Lambda$. Define $x_\lambda\in H^1(T_\Lambda)$, for $\lambda\in V$, by evaluation $\langle x_\lambda,[v]\rangle=\lambda(v)$ on period loops. In a lattice basis, $x_\lambda$ is the corresponding integer combination of pullbacks of the positively oriented generator of $H^1(S^1)$. Define
\[
 \Phi_\Lambda:\bigwedge\nolimits^*V\longrightarrow H^*(T_\Lambda),
 \qquad \lambda_1\wedge\cdots\wedge\lambda_b
       \longmapsto x_{\lambda_1}\smile\cdots\smile x_{\lambda_b}.
\]
Each basis generator has square zero by pullback from $S^1$; graded commutativity makes every degree-one integer combination have square zero. Thus the displayed assignment factors through the exterior algebra. Evaluate each ordered cup monomial of coordinate characters on each oriented coordinate subtorus, indexed in Pascal order. The period formula is the determinant of the matrix of character values on its ordered period loops. For basis characters this is the Kronecker determinant. The coordinate subtori form an integral homology basis, and the corresponding dual evaluations form an integral cohomology coordinate system. Thus the matrix of the displayed map in the exterior basis and these evaluation coordinates is a permutation matrix, and $\Phi_\Lambda$ is bijective. The determinant-period formula supplies this basis calculation.

Let $\beta_b:H^b(T_\Lambda)\to\operatorname{Hom}(\bigwedge^b\Lambda,\mathbb Z)$ be evaluation on the oriented coordinate subtori, and let $d_b:\bigwedge^bV\to\operatorname{Hom}(\bigwedge^b\Lambda,\mathbb Z)$ be the determinant pairing. Then $\beta_b\Phi_\Lambda^b=d_b$. On basis wedges both sides evaluate as the same signed Kronecker determinant, because both classes use the increasing order of the period loops; multilinearity proves the equality. In rank four the Pascal enumeration is the reversal of the lexicographic enumeration in degrees one, two and three. Thus the lexicographic coordinate on the right is evaluated at the reversed index, without an orientation sign. Hence the additive dual-homology coordinate is exactly $\tau_b=d_b^{-1}\beta_b=(\Phi_\Lambda^b)^{-1}$. For an integral lattice map $L$, the equality $L_T^*x_\lambda=x_{\lambda\circ L}$ follows on all period loops. Applying products proves $L_T^*\Phi_\Lambda=\Phi_{\Lambda'}\bigwedge L^*$.

**P010 — Cohomology of a finitely supported sheaf (FREE).** On a Hausdorff space, a sheaf supported on a finite closed set is the finite direct sum of the skyscraper sheaves of its stalks. To prove this, use the germ map to that sum: it is an isomorphism at each point, hence an isomorphism of sheaves. A skyscraper has surjective restriction maps and is flasque. Its positive cohomology is zero. Finite sums preserve this property. In particular a morphism of sheaves which is an isomorphism off a finite set induces an isomorphism on $H^2$: factor it as an epimorphism onto its image followed by a monomorphism, and use the two long exact sequences. In this argument the kernel and cokernel have zero cohomology in degrees one, two, and three.

For a local system L on the complement U of finitely many points in a compact Hausdorff surface X, the literal morphism j_!L→j_*L is an isomorphism on stalks over U. It therefore induces an isomorphism a_L:H²(X,j_!L)→H²(X,j_*L). This identifies two groups; their computation is supplied below. Neither H¹ invariance nor a replacement of j_* by derived pushforward is asserted.

**P011 — Global sections from local images (FREE).** Suppose $F\to j_*L$ is injective, with quotient $Q$ supported on the punctures. Then
\[
 H^0(B,F)=\ker\bigl(H^0(U,L)\longrightarrow H^0(B,Q)\bigr).
\]
Indeed apply left exactness of global sections to $0\to F\to j_*L\to Q\to0$. Equivalently, a regular global section extends exactly when its germ at every puncture lies in the specified stalk image. Local preimages exist on neighborhoods by the definition of a stalk; injectivity makes them unique and makes their restrictions agree, so the sheaf gluing axiom supplies the global preimage. Also, if $H^0(j_*L)\to H^0(Q)$ is onto, the same long exact sequence gives $H^1(F)\cong H^1(j_*L)$. This explains exactly where surjectivity onto the *whole* finite quotient is used.

**P012 — Top cohomology by a fixed cut (FREE).** Let X be a sphere with three distinct marked points S and U=X∖S. Choose the circle through the three points, the two complementary closed discs D₀,D₁ with coherent orientations, and the three closed boundary arcs. Let L be the local system of an abelian group M associated to a marked connected principal G-cover of U. Trivialize the cover on each Dᵢ∖S. With F=j_!L, the sum A of the two face-interior coefficient sheaves and the sum E of the three arc-interior coefficient sheaves, all extended by zero through their closed cells, fit into a functorial exact sequence 0→A→F→E→0. Its endpoint stalks are zero. Interval and disc boundary sequences give H¹(E)=M³, H²(A)=M² and H²(E)=0. Orient each arc in the boundary direction of D₁ and mark it from D₀. The closed-disc sequence diagrams show that its connecting-map column is (−m,gₑm). Choose the face paths along crossing 0, so g₀=1. The punctured doubled discs retract to the theta graph, so the other two dual loops generate the fundamental group and their labels generate the covering group. Thus H²(X,F) is the cokernel of the three columns; eliminating (−m,m) leaves M modulo all differences gm−m. Together with P010 this gives

\[H^2(X,j_*L)\cong H^2(X,j_!L)\cong M_G.\tag{2}\]

The following dated prerequisites supply the geometry, actual arrows, boundary normalization and change of paths used in this computation. The two discs are a decomposition along their common boundary, not two simplices of an ordinary simplicial complex.

**P012a — The actual comparison and disc values (FREE).** The surjection H²(A)→H²(X,j_!L) induces κ from the signed cochain cokernel to H²(X,j_!L); define ξ=κ⁻¹. Define each disc class first from the oriented boundary-circle class by the disc connecting homomorphism and extension to X. Then ξ(discᵢ(m))=[singleᵢ(m)]. The sum of the two marked coefficients descends to the coinvariant isomorphism Q̄. For arbitrary face paths, the deck corrections hᵢ change a label to h₁gₑh₀⁻¹ and the face coefficient to hᵢzᵢ; these identify the two cokernels and preserve Q̄. Set T_L=Q̄ξa_L⁻¹ using the literal extension map of P010. Naturality of the cell maps, short exact sequences and connecting homomorphisms proves coefficient naturality. The application fixes one cut and its paths for every coefficient system. No comparison between arbitrary compact cores or their refinements is needed.

**P013 — Product compatibility of (2) (FREE).** If $x\in H^0(U,L')$, an invariant coefficient $x_0\in M'$, and a sheaf pairing $L'\otimes L\to L''$ is given, multiplication by $x$ takes the coinvariant class ([m]) to $[x_0m]$. In the fixed-cut computation in P012 it applies the coefficient map to each of the two face and three arc summands before taking the quotient. It commutes with every transport because $x_0$ is invariant. The same assertion holds in the other order. A coefficient in $F_r$, extending across the punctures, acts on $F_s$; mapping to $j_*L_{r+s}$ identifies the action with this one. By P010 the map in degree two is an isomorphism. Thus *all* target pairings below use the same orientation and no independent choices of signs. Notice that top cohomology comparison does not require injectivity of specialization; its kernel and cokernel need only be supported at the finitely many singular points.

**Direct-A pairing convention.** The ordinary integral exterior pairing is used in the A-normalized coefficient marking; the two ordered pairing squares and their coefficients are specified after P013a.

**P013a — The two coefficient-pairing squares (FREE; accepted after delta review).** For $\mu:L'\otimes L\to L''$ and $x\in H^0(U,L')$ with value $x_0\in M'$, define $\mu_{x_0}:M_G\to M''_G$ by $[m]\mapsto[\mu(x_0,m)]$. It is well defined because $x_0$ is invariant. Let $\mu_x:H^2(B,j_*L)\to H^2(B,j_*L'')$ be the map induced by multiplication by the extending section. Then
\[
 T_{L''}\mu_x=\mu_{x_0}T_L.                            \tag{L}
\]
For $\nu:L\otimes L'\to L''$ define $\nu^{x_0}([m])=[\nu(m,x_0)]$. The other square is
\[
 T_{L''}\nu^x=\nu^{x_0}T_L.                            \tag{R}
\]
An equivariant coefficient homomorphism acts on the two face and three arc summands and commutes with the connecting map and transport sum. For a pairing and an extending degree-zero section, its invariant marked coefficient gives precisely this homomorphism. On a top cochain the equations say that transport and summation commute with it. They hold term by term, then descend through $Q_Ld=0$, and finally through the natural maps $\xi_L$ and $a_L$. For sheaves $F\to j_*L$, use the map induced by the actual restriction unit before $T_L$; the squares remain the same by functoriality and P010. In the mixed page products used here the base degree is two, so the totalization factor for moving a fibre class past it is $(-1)^{2b}=1$.

**Direct-A ordered pairings (P013–P013a).** The ordered coefficient pairings are the ordinary integral exterior pairings. They give the raw mixed products t₀a₂=24t₂, a₁t₁=12t₂, t₁a₃=−2t₄, and a₂t₂=2t₄; also a₁a₂=12a₃. The Čech totalization factor is separate and is +1 in these bidegrees. The first mixed product uses the degree-zero coefficient unit and coefficient naturality of the fixed-cut H² comparison.

**P014 — No columns after two (FREE).** Every sheaf on $S^2$ has cohomology zero above degree two. Here is the covering-dimension argument in the form needed. Arbitrarily fine triangulations and barycentric open-star refinements give a cofinal collection of open covers of order at most three; no point lies in four members. The normalized alternating Čech complex of any such cover is zero in degrees greater than two. The refinement limit computes sheaf cohomology by the compact Hausdorff comparison in P009. Its positive-degree terms above two are consequently zero. In particular the assertion holds for any coefficient sheaf in a Leray sequence on this base.

**P015 — Integral lattice computations (CHARGED).** With $G=\langle T_1,T_2\rangle$, one has
\[
 M_1^G=\mathbb Z\gamma,\quad M_2^G=\mathbb Zq,\quad
 M_3^G=\mathbb Z\gamma uw,\quad M_4^G=\mathbb Zv,
\]
\[
 (M_1)_G=\mathbb Z\bar\delta,\qquad
 (M_2)_G=\mathbb Z[\gamma\delta],\quad [uw]=6[\gamma\delta],\quad[q]=12[\gamma\delta],\quad (M_4)_G=\mathbb Zv.  \tag{3}
\]
Here are explicit integral checks, so no rational rank argument substitutes for saturation. In degree one the differences on $(a,b,c,d)$ are
\[
 (T_1-I)x=(-6c+2d,-2b+c+d,-b-c+d,0),
\quad (T_2-I)x=(6b-3d,-b-c+d,b-c,0).
\]
Their common kernel has $b=c=d=0$. Every $x=(a,b,c,0)$ is the sum of their values on
\[
 (0,a-b+c,0,2a),\qquad (0,0,a+b-2c,a).
\]
This proves that the relation subgroup is exactly the kernel of the last coordinate.

**P016 — Exterior-square and exterior-cube checks (CHARGED).** In the ordered basis $(\gamma u,\gamma w,\gamma\delta,uw,u\delta,w\delta)$, write $z=(z_0,\ldots,z_5)$. The two differences are
\[
\begin{split}
D_1z={}&(-2z_0+z_1+z_2-6z_3+2z_4-8z_5,
-z_0-z_1+z_2-6z_3+2z_4-6z_5,\ -6z_5,z_5,-2z_4+z_5,-z_4-z_5),\\
D_2z={}&(-z_0-z_1+z_2-6z_3+6z_4-3z_5,
 z_0-z_1+3z_4,\ 6z_4,-z_4,-z_4-z_5,z_4-z_5).
\end{split}
\]
Setting both to zero first gives $z_4=z_5=0$, then $z_0=z_1=0$, and finally $z_2=6z_3$. The functional $\phi(z)=z_2+6z_3$ kills both images. If $\phi(z)=0$, the following vectors have $D_1y_1+D_2y_2=z$:
\[
 y_1=(z_1-3z_4+z_3,-3z_3,2z_1-z_4-2z_5,0,-z_4+z_5+2z_3,z_3),
\quad y_2=(0,0,z_0,z_5,0,z_4-2z_5-3z_3).
\]
Substitution in the displayed formulas proves every coordinate. Since $\phi(\gamma\delta)=1$, the quotient is freely generated by that class. In basis $(\gamma uw,\gamma u\delta,\gamma w\delta,uw\delta)$, the differences are
\[
 (z_2+2z_3,-2z_1+z_2-6z_3,-z_1-z_2-6z_3,0),\quad
 (-z_1-3z_3,-z_1-z_2-6z_3,z_1-z_2,0).
\]
Their common kernel has $z_1=z_2=z_3=0$. Finally both original matrices have determinant one, proving the degree-four assertions. This proves (3) completely.

**P016a — Additive lattice coordinates before cup products (CHARGED; accepted after delta review).** Let $\operatorname{Inv}_b=\ker(T_1-I)\cap\ker(T_2-I)$ and $\operatorname{Coinv}_b=M_b/((T_1-I)M_b+(T_2-I)M_b)$. The specified maps to integers are coefficient of $\gamma,q,\gamma uw,v$ on $\operatorname{Inv}_b$ for $b=1,2,3,4$, and
\[
 \lambda_0([n])=n,\quad
 \lambda_1([a\gamma+bu+cw+d\delta])=d,\quad
 \lambda_2([z])=z_2+6z_3,\quad
 \lambda_4([nv])=n .
\]
They are well defined and bijective by the integral witnesses P015–P016. For degree four the action is multiplication by $\det T_i=1$, so the relation subgroup is zero and the specified inverse is $n\mapsto[nv]$. These are additive statements. Only after P009b may one assert that the cohomological cup marking equals these exterior coordinates: the equality is $\tau_b\Phi^b=\mathrm{id}$, with $\tau_b$ the actual evaluation coordinate. No cup theorem is inferred from a rank computation.

**P017 — Column zero (CHARGED application).** C2–C3 imply an exact sequence $0\to F_b\to j_*L_b\to Q_b\to0$. P011 and P015 therefore give
\[
 H^0(B,F_1)=\mathbb Z a_1,\quad H^0(B,F_2)=\mathbb Z a_2,\quad H^0(B,F_3)=\mathbb Z a_3,
\quad a_1=12\gamma,\ a_2=2q,\ a_3=2\gamma uw.            \tag{4}
\]
For degree one the two conditions are divisibility by 3 and by 4; their intersection is divisibility by 12. In degrees two and three only the order-four point imposes the additional evenness condition. There is no cusp condition beyond monodromy invariance. Restriction to $U$ is injective, so these symbols specify actual global sections uniquely.

**P017a — The normalized global restriction map (CHARGED; accepted after delta review).** Put $g_1=\gamma$, $g_2=q$, $g_3=\gamma uw$ and $k_1=12$, $k_2=k_3=2$. Let $r_b:\Gamma(B,F_b)\to\Gamma(U,L_b)$ be restriction, and let $\zeta_b:\Gamma(U,L_b)\to\mathbb Z$ be evaluation in the fixed marking, sending $g_b$ to $1$. The actual map $R_b=\zeta_br_b$ is injective and has image $k_b\mathbb Z$. Injectivity follows from the injective stalk units (F),(C) and ordinary regular restriction; P011 then applies. The image is the intersection of the two finite-point image conditions, since (C) adds no condition. P005 gives precisely the indicated multiples. Define $a_b=R_b^{-1}(k_b)$, where the inverse means the unique preimage in the proved image, and define $s_b:\Gamma(B,F_b)\to\mathbb Z$ by $R_b(x)=k_bs_b(x)$. Integer divisibility gives existence and uniqueness. Then
\[
 R_b(a_b)=k_b,\qquad s_b(a_b)=1,\qquad s_b^{-1}(n)=na_b.
\]
These equations prove additivity and bijectivity of $s_b$ and fix its sign.

**P018 — Column two and the extra top target (CHARGED application).** Since $F_0=\mathbb Z_B$, choose a generator $\omega$ of $H^2(B,\mathbb Z)$, with its sign fixed in P037. P010–P016 give
\[
 H^2(B,F_0)=\mathbb Zt_0,\quad H^2(B,F_1)=\mathbb Zt_1,\quad H^2(B,F_2)=\mathbb Zt_2,
\quad H^2(B,F_4)=\mathbb Zt_4,
\]
\[
 t_0=\omega,\quad t_1=\omega\bar\delta,\quad t_2=\omega[\gamma\delta],\quad t_4=\omega v.    \tag{5}
\]
The notation $\omega[m]$ denotes the inverse of (2) applied to the coinvariant ([m]); it does not assert that ([m]) is a global degree-zero section. This distinction is essential for $\bar\delta$. The final group in (5), outside the displayed lower rectangle, is essential in P041.

**P018a — The common target maps (CHARGED; accepted after delta review).** For $b=0,1,2,4$ put
\[
 \Theta_b=T_{L_b}\,H^2(\rho_b):H^2(B,F_b)\to\operatorname{Coinv}_b,\qquad
 t_b=\Theta_b^{-1}(\lambda_b^{-1}(1)).
\]
Use $L_0=\mathbb Z_U$, $M_0=\mathbb Z$ and the unit $\mathbb Z_B\to F_0$. Each $\Theta_b$ is bijective by P010 and P012a, including $b=4$. Fix the cut and paths once in all four degrees. The sphere boundary theorem P036 makes the literal boundary class primitive. Its value u under the raw degree-zero target coordinate is ±1. Postcompose every target comparison by multiplication by the same unit ε=u, including the fourth target. The degree-zero value is then 1. This unit is unique for this fixed cut, paths and primitive; independence among different cuts or cores is not asserted. Here $T_{\mathbb Z}$ is $T_{\mathbb Z_U}$ composed with $H^2(\mathbb Z_B\to j_*\mathbb Z_U)$. Naturality of the restriction unit and degree-zero period evaluation give the precise square
\[
 \Theta_0 H^2(\eta)=T_{\mathbb Z}:H^2(B,\mathbb Z_B)\to\mathbb Z .
\]
Indeed $\rho_0\eta$ is the usual restriction of locally constant functions, and the fibre marking sends the constant function $1$ to $1$. Applying $T_{\mathbb Z_U}$ proves the equation. Thus $t_0=H^2(\eta)(\partial^{\rm tr}\theta)$; the shorter expression $t_0=\partial^{\rm tr}\theta$ always uses this specified unit. By definition $\lambda_b\Theta_b(t_b)=1$ and $t_b$ is primitive. Equations (L),(R) are the actual compatibility squares for these four maps. Reversing the orientation negates all four $\Theta_b$ and all four $t_b$ simultaneously.

**P019 — A parabolic criterion for degree-one vanishing (FREE).** Let j:U→B be an open inclusion whose complement consists of three distinct points. Let L be an abelian local system with fiber M, supplied with the compatible two-open and puncture-sector data in P019b. Let ρ be an action of the free group on a₁,a₂, set a₀=(a₁a₂)⁻¹ and Sᵢ=ρ(aᵢ). A crossed cocycle z is parabolic when z(aᵢ)∈(Sᵢ−1)M for all three i. Write P for their group and B¹ for the principal cocycles g↦ρ(g)m−m. Then
\[
 P/B^1=0\quad\Longrightarrow\quad H^1(B,j_*L)=0,\qquad
 P/B^1\cong\frac{(S_1-1)M\cap(S_0-1)M}{(S_1-1)M^{S_2}}. \tag{6}
\]
The isomorphism displayed here is entirely algebraic. The sheaf assertion is the implication. Every coefficient group is allowed; no freeness, finite generation or torsion-free hypothesis is imposed on M.

**P019a — Splitting one extension using two opens (FREE).** Choose an arbitrary first cohomology class and represent it by an exact extension 0→j_*L→A→ℤ_B→0 (P019c). On each of the two contractible covering pieces, the specified trivialization identifies the kernel with the constant sheaf with fiber M. Positive-degree cohomology of that constant sheaf vanishes, because the piece is locally contractible and metrizable as well as contractible. The Hom/Ext exact sequence therefore gives two local lifts of 1. Their difference on the overlap lies in L and has three coordinate values c₀,c₁,c₂ (P019d).

At each puncture the original epimorphism locally lifts 1. Choose a member of the cofinal open family inside that neighborhood. Restrict its lift to the two sectors. Comparing with the two chosen lifts and using the actual restriction/gauge equations shows that the peripheral values of the crossed cocycle associated to c belong to (Sᵢ−1)M (P019e). The zero parabolic quotient makes this cocycle principal; the finite algebra of P019f makes c a two-open coboundary. Subtract the corresponding two kernel sections from the lifts. They now agree on all three overlap components, hence glue to a global lift of 1 on U. This splits the restricted extension and gives a retraction to L. Its adjoint under restriction and direct image retracts the original kernel inclusion by the triangle identity (P019g). Thus the original extension class is zero.

For the algebraic isomorphism in (6), choose m with z(a₂)=(S₂−1)m and replace z by z−δm. The new a₂-value is zero and its a₁-value lies in (S₁−1)M∩(S₀−1)M, since its a₀-value is −S₀z(a₁). A second choice of m differs by an S₂-fixed element, giving precisely (S₁−1)M^{S₂}. Conversely a numerator element v defines the unique crossed cocycle with values v,0 on a₁,a₂. Replacing v by v+(S₁−1)k with S₂k=k changes that cocycle by δk. This proves the quotient isomorphism and its coefficient naturality. Only this algebraic normalization is an equivalence; no map on sheaf cohomology classes is constructed by the extension-splitting argument.

**P019b — Compatible two-open and shrinking-sector data (FREE; amendment 2026-11-09T10:21:27+01:00).** Cover U by V₀,V₁, each contractible, locally contractible, metrizable and connected. Their overlap is covered by three nonempty connected opens O₀,O₁,O₂ contained in both pieces; disjointness is not an assumption. Specify trivializations of L with fiber M on V₀,V₁ and additive section coordinates on every connected subopen. The coordinates are normalized by constant sections and commute with restriction. In these gauges the three transition maps, from the second coordinate to the first, are 1,A,B, where A=S₁ and B=S₁S₂; consequently S₂=A⁻¹B and S₀=B⁻¹. These are literal equalities in the given fiber coordinates.

Specify three points pᵢ and open sets Dᵢ,ₙ cofinal in their neighborhoods: every open V containing pᵢ contains some Dᵢ,ₙ. For each i,n, two nonempty connected sectors cover Dᵢ,ₙ∩U, with sector s contained in V_s. Require the sectors to decrease with n. Give two nonempty connected open witnesses contained in both sectors and in the respective ordered global opens (O₂,O₀), (O₀,O₁), (O₁,O₂) for i=0,1,2. These witnesses need not cover the sector intersection, be disjoint, or decrease with n. There is no chart, disjoint-disc, point-membership, injectivity, or complement obligation in this finite-cover package. The criterion only uses cofinality, not a proof that pᵢ∈Dᵢ,ₙ. The separately retained ThreePunctureMarking still has its full chart and puncture contract. Sector monotonicity is retained for the recorded sector_shrink output, and constant normalization for the landed coefficientEquiv construction; neither is used by the vanishing proof itself.

A concrete source is the twice-punctured plane ℂ\{0,1}. The public slitPiece 0 is the complement of the downward slits and contains the upper half-plane; slitPiece 1 contains the lower half-plane. Either ordering covers the plane, with overlap strips Re z<0, 0<Re z<1, 1<Re z. The native data of HR P018q use V_s=slitPiece (1−s), transported by the actual coarse coordinate, and sector labels are reversed with the pieces; the generic slitPiece and radialSector APIs keep their existing definitions. At infinity use connected main sectors. Coefficient-coordinate transport by an additive equivalence conjugates the action and composes the coordinates, preserving their constant normalization and every restriction and transition equation.

**P019c — Integer extensions and lifts of 1 (FREE; amendment 2026-11-09T05:28:23+01:00).** A degree-one class with coefficients F is represented by an exact sequence 0→F→A→ℤ→0 whose class is its connecting extension class. Embed F into an injective sheaf I and let Q=I/F. The connecting homomorphism Hom(ℤ,Q)→Ext¹(ℤ,F) is onto. Pull back I→Q along a representative map ℤ→Q; naturality of extension classes gives the chosen class. This proves existence without classifying equal representatives or defining addition of extensions.

The Hom/Ext sequence of any given extension says that a zero extension class lifts id_ℤ to a splitting ℤ→A, equivalently a global lift of 1. A retraction of F→A splits the sequence and gives zero extension class. On an open where H¹ of the restricted kernel is zero, the same argument lifts 1 there. Epimorphisms of sheaves are locally surjective, so there is a local lift around every point regardless of a vanishing hypothesis. Restriction is exact. Normalize the restricted kernel by the restriction/direct-image counit, and normalize its integer quotient by the restriction of constant integer sections. The restricted extension class is the exact-functor image of the original class, precomposed by the inverse quotient identification and postcomposed by the kernel identification. This pins both endpoints, not just the middle sheaf.

**P019d — The two-open difference cochain (FREE; amendment 2026-11-09T05:28:23+01:00).** Choose lifts t₀,t₁ of 1 on V₀,V₁. Their difference has zero image in ℤ, so exactness and injectivity of the kernel identify it with a unique section of L on each O_k. Read this section in the first gauge to obtain c_k. If the lifts are changed by kernel sections with coordinates x,y, then c changes by the cochain (x−T_k y)_k, where (T₀,T₁,T₂)=(1,A,B). Existence of the two lifts follows from P019c and constant-sheaf vanishing on the two pieces. This uses neither a choice-independent map on cohomology nor a fixed-cover Čech comparison.

**P019e — Local splitting forces the peripheral conditions (FREE; amendment 2026-11-09T05:28:23+01:00).** Fix a puncture and a small disc on which a lift t of 1 exists. On its first sector the difference t₀−t is a kernel section with one coordinate x; on its second sector t₁−t has one coordinate y. Connectedness and restriction compatibility make these coordinates constant on both overlap pieces. Thus at the ordered endpoints k,l of its peripheral edge, c_k=x−T_k y and c_l=x−T_l y. For edge (2,0), −B⁻¹(c₂−c₀)=(1−B⁻¹)y. For edge (0,1), c₁−c₀=(1−A)y. For edge (1,2), A⁻¹(c₂−c₁)=(1−A⁻¹B)y. Each lies in (Sᵢ−1)M. Local lifting and cofinality always supply such a disc. Restriction to smaller sectors preserves these same equations and the fixed Sᵢ coordinates.

**P019f — Finite algebra from the three differences (FREE; amendment 2026-11-09T05:28:23+01:00).** For c∈M³ put v=c₁−c₀ and w=c₂−c₀. The unique crossed cocycle on the free group with generator values v and A⁻¹(w−v) has peripheral values −B⁻¹w, v, A⁻¹(w−v). These formulas follow from a₀=(a₁a₂)⁻¹ and the crossed identity. Adding (x−y,x−Ay,x−By) to c changes the cocycle by the principal cocycle with primitive −y. If this cocycle is parabolic and P/B¹=0, it is δm for some m. The generator formulas give c₁−c₀=(A−1)m and c₂−c₀=(B−1)m. Taking y=−m and x=c₀−m gives c_k=x−T_k y for all k. No topological fundamental-group identification is used by this finite calculation.

**P019g — Gluing and adjoint retraction (FREE; amendment 2026-11-09T05:28:23+01:00).** If c_k=x−T_k y, subtract the kernel section of coordinate x from t₀ and that of coordinate y from t₁. Their differences vanish on every O_k. Overlap coverage and the sheaf axiom glue them to a global lift of 1 on U. Such a lift splits the restricted extension, giving r:j* A→L satisfying j* i;r=ε_L for the kernel inclusion i:j_*L→A. Its adjoint is η_A;j_*r. Naturality and the triangle identity give i;η_A;j_*r=η_{j_*L};j_*ε_L=id. Hence the original extension splits and its class is zero. This adjunction argument holds for every open inclusion; it requires no assertion that direct image preserves epimorphisms or that ℤ_B→j_*ℤ_U is an isomorphism.

**P020 — Middle column in degree one (CHARGED).** The degree-one quotient is $Q_1=\mathbb Z/3\oplus\mathbb Z/4$; the invariant $\gamma$ maps to a generator in each factor, hence onto the sum by coprimality. P011 reduces $H^1(F_1)$ to the vanishing premise in (6). From the matrices,
\[
 (T_1-I)V=\langle2\gamma+u+w,2\gamma-u\rangle,\qquad
 (T_0-I)V=\langle\gamma,u\rangle.
\]
In the first span only the first generator has nonzero $w$-coefficient, so the intersection is $\mathbb Z(2\gamma-u)$. The invariant vector $\eta_2=u+w+2\delta$ satisfies $T_2\eta_2=\eta_2$ and $(T_1-I)\eta_2=-(2\gamma-u)$. The denominator of the algebraic quotient in (6) is therefore the whole numerator. Thus $H^1(F_1)=0$.

**P020a — The entire finite quotient maps (CHARGED; accepted after delta review).** Let $Q_b=\operatorname{coker}\rho_b$. With the stalk maps (F),(C), its nonzero stalks for $b=1,2$ are the actual quotients $M_b^{T_i}/P_{i,b}H^b(S_i)$. Normalize their degree-one coordinates by $[\gamma]\mapsto1$ in $\mathbb Z/3$ and $\mathbb Z/4$, and the sole degree-two coordinate by $[q]\mapsto1$ in $\mathbb Z/2$. These are bijections: C2's full cokernel orders and the line intersections give these exact element orders. Under finite-support reconstruction, the map $\Gamma(U,L_b)\to\Gamma(B,Q_b)$ is consequently
\[
 n\gamma\longmapsto(n\bmod3,n\bmod4),\qquad
 nq\longmapsto n\bmod2 .
\]
They are onto, the first by the Chinese remainder calculation and the second directly. P020 and P021 identify the numerator and denominator in (P), respectively, as $\mathbb Z(2\gamma-u)$ and $\mathbb Z(\gamma u)$. Their displayed invariant preimages prove equality with the denominators, not only equality of ranks. Applying the actual long exact sequence of $0\to F_b\to j_*L_b\to Q_b\to0$, then the criterion (6) and its algebraic normalization, proves the vanishing in degrees $b=1,2$.

**P021 — Middle column in degree two (CHARGED).** Here $Q_2=\mathbb Z/2$, and $q$ maps to its nonzero element by C2, so again P011 applies. Write $D_i=\bigwedge^2T_i-I$. P016 gives
\[
 \operatorname{im}D_1=\langle\gamma u,\gamma w,2u\delta+w\delta,
                         uw+u\delta-w\delta-6\gamma\delta\rangle,
\quad \operatorname{im}D_0=\langle\gamma u,\gamma w+u\delta\rangle.
\]
For an explicit check of the first equality, let $c_j=D_1e_j$. Then $e_0=-c_0-c_2$, $e_1=c_0+2c_2$, the third displayed generator is $2e_0+2e_1-c_4$, and the fourth is $c_5+8e_0+6e_1$. Conversely the formula in P016 expresses every column in that span. The formula for $D_0$ follows by $T_0w=w-u$, $T_0\delta=\delta+\gamma$. In an element of the intersection the (uw)-coefficient kills the fourth generator; the $w\delta$-coefficient then kills the third; the $u\delta$-coefficient kills the coefficient of $\gamma w+u\delta$. Thus the intersection is $\mathbb Z\gamma u$. Finally $\gamma\eta_2$ is $T_2$-invariant and $D_1(\gamma\eta_2)=\gamma u$. The algebraic quotient in (6) vanishes, so its criterion applies. Hence $H^1(F_2)=0$.

**P022 — The entire lower ledger (CHARGED conclusion).** Connected-fibre local models identify $F_0=\mathbb Z_B$, so $H^1(F_0)=0$. Equations (4)–(5), P020–P021, and P014 now give exactly the lower ledger, including $E_2^{1,0}=0$, and the additional free group $E_2^{2,4}=\mathbb Zt_4$. The equality $F_0=\mathbb Z_B$ can also be checked stalkwise: each sufficiently small inverse image in C1–C3 is connected, so the unit map is an isomorphism on every stalk. An abstract list containing only $E_2^{1,1}=E_2^{1,2}=0$ would not justify a conclusion about total degree one.

**P022a — Unit and upper-degree maps (CHARGED; accepted after delta review).** The map $\eta:\mathbb Z_B\to f_*\mathbb Z_X=F_0$ sends a locally constant integer function to its pullback. On a connected sufficiently small base disc, its inverse image is connected by P034b; hence pullback identifies both groups of locally constant functions with $\mathbb Z$, by the same value. Thus every stalk of $\eta$ is bijective, so $\eta$ is an isomorphism. In particular $H^1(\eta):H^1(B,\mathbb Z)\to H^1(B,F_0)$ is the particular bijection used to prove the bottom middle vanishing.

For $b>4$, at a regular point evaluation identifies $(F_b)_y$ with $H^b(T^4)=0$. At a finite point use $e_{i,b}$ and $H^b(S_i)=0$; at the cusp use $e_{0,b}$ and $H^b(W)=0$. All these are the actual evaluation maps. P004a therefore proves $F_b=0$. This argument consumes all-degree stalk evaluations and upper-degree fibre vanishing; the bounded-degree isomorphisms in C2–C3 alone are not its premises.

## The obstruction and the two required products

**P023 — The canonical two-extension (FREE).** Let $K^\bullet$ be a bounded below cochain complex of sheaves, $Z^bK=\ker(d:K^b\to K^{b+1})$, and $B^bK=\operatorname{im}(d:K^{b-1}\to K^b)$. There is an exact sequence
\[
0\longrightarrow\mathcal H^{b-1}K\longrightarrow K^{b-1}/B^{b-1}K
 \xrightarrow{d}Z^bK\longrightarrow\mathcal H^bK\longrightarrow0.       \tag{7}
\]
Its middle image is $B^bK$. Exactness follows directly: the kernel of the induced $d$ is $Z^{b-1}K/B^{b-1}K$, its image is $B^bK$, and the last cokernel is $Z^bK/B^bK$. Let $\kappa_b(K)\in\operatorname{Ext}^2(\mathcal H^bK,\mathcal H^{b-1}K)$ be its Yoneda class, with positive composition of the two short exact sequences.

**P023a — Simultaneous local lifts and equalities (FREE).** On a compact Hausdorff base, fix an open cover $(U_i)$ and a Čech degree $a$. Suppose each $(a+1)$-fold intersection is covered by opens on which a prescribed lift or equality holds. [Stacks Project, Lemma 5.13.5](https://stacks.math.columbia.edu/tag/09UW) gives a refinement $(V_j)$ with an index map $\alpha$, such that every corresponding intersection $V_{j_0}\cap\cdots\cap V_{j_a}$ lies in one of those opens over $U_{\alpha(j_0)}\cap\cdots\cap U_{\alpha(j_a)}$. Thus all the required components can be lifted, or made equal, on a single base refinement. Apply this successively for finitely many degrees; further restrictions preserve the earlier choices and equalities.

For a presheaf map inducing an isomorphism on sheafifications, every sheafified section locally lifts, and every section with zero germ locally vanishes. Applying the preceding procedure first to cochain lifts, then to their cocycle discrepancies, and finally to coboundary discrepancies proves surjectivity and injectivity on refinement-limit Čech cohomology. We use presheaves reduced on the empty open, as are cochains and the sheaf-derived presheaves here. The same proof works degreewise for a bounded below complex, because each total degree involves only finitely many bidegrees. The comparison with derived cohomology is P009; no acyclicity of the initial cover is assumed.

**P023b — Chosen Čech complexes and refinement maps (FREE; accepted after delta review).** For an indexed cover $\mathcal U=(U_i)$ and presheaf complex $K$, use the full Čech nerve complex
$C^{a,b}_{\mathcal U}(K)=\prod_{(i_0,\ldots,i_a)}K^b(U_{i_0}\cap\cdots\cap U_{i_a})$, with the alternating deletion differential. Its ordered alternating model is the one in P031; restriction to increasing tuples and alternating extension identify their cohomology. Here is an integral contraction proving the comparison. On free chains on ordered words of indices let $P$ sort a word with the sign of its permutation, and send a word with repeated indices to zero; let $I$ include increasing words. Deleting one index proves $P\partial=\partial P$, $\partial I=I\partial$ and $PI=1$, including the cancellation of the two deletions of a repeated index. Define $H$ recursively on a word $\sigma$ by $H=0$ on vertices and
\[
 H(\sigma)=\operatorname{cone}_{\min(\sigma)}
   \bigl(\sigma-IP\sigma-H(\partial\sigma)\bigr)
\]
in positive degree; coning means prepending that vertex, with repeated vertices allowed. Inductively the parenthesized chain is a cycle, so $\partial H(\sigma)=\sigma-IP\sigma-H(\partial\sigma)$. This proves $\partial H+H\partial=1-IP$. Every word used has vertices in $\sigma$. Dualizing therefore defines the cochain homotopy also with presheaf coefficients, by restricting every coefficient to the intersection for $\sigma$. Restriction to increasing tuples and alternating extension are consequently inverse on cohomology. The refinement prism below gives compatibility on cohomology. We use the full nerve to specify strictly composable refinement maps, without asserting that a raw colimit of arbitrarily chosen ordered complexes is canonical.

For a refinement $r:\mathcal V\to\mathcal U$ with index function $r$, define
\[
 (R_r z)_{j_0\ldots j_a}
   =z_{r(j_0)\ldots r(j_a)}|_{V_{j_0}\cap\cdots\cap V_{j_a}} .
\]
Then $R_{\mathrm{id}}=\mathrm{id}$, $R_sR_r=R_{r\circ s}$, and $R_rD=DR_r$, for $D=\delta+(-1)^a d$. Every equation is componentwise restriction functoriality. Two refinement assignments $r,s$ are cochain homotopic: the degree-minus-one prism operator has components
$\sum_{k=0}^{a-1}(-1)^k z_{rj_0,\ldots,rj_k,sj_k,\ldots,sj_{a-1}}$ restricted to the common intersection. Expanding $\delta H+H\delta$ leaves $R_s-R_r$; vertical terms cancel in the total differential. Hence refinement maps on total cohomology and from page two are independent of the assignment. Finite common refinements preserve every earlier lift equation by applying $R_r$.

**P023c — Total comparison and two boundary maps (FREE; accepted after delta review).** For bounded below $K$, set $\operatorname{Tot}^n C_{\mathcal U}(K)=\bigoplus_{a\geq0}C^{a,n-a}_{\mathcal U}(K)$. This sum is finite. Define $H^n_{\rm ref}(K)$ as the refinement colimit of its total cohomology groups; P023b makes the transition maps well defined on the refinement preorder. For a bounded-below sheaf complex $K$, choose a bounded-below injective resolution $g:K\to J$. For a reduced bounded-below presheaf complex $K$, let $\eta_K:K\to K^{\rm sh}$ be degreewise sheafification and choose $g:K^{\rm sh}\to J$. The augmentation
$\operatorname{aug}_J:\Gamma(B,J)\to\operatorname{Tot}C_{\mathcal U}(J)$ is a quasi-isomorphism, because each injective term is flasque and has acyclic augmented Čech rows. In the presheaf case define
\[
 \lambda_K=H^n(\operatorname{aug}_J)^{-1}
             H^n(C_{\mathcal U}(g\eta_K)):
 H^n_{\rm ref}(K)\longrightarrow\mathbb H^n(B,K^{\rm sh}).
\]
The sheaf case is obtained by its canonical sheafification identification. The displayed formula on a cover induces the map on the refinement colimit: these maps agree on refinement. P023a, applied to local lifts and locally zero discrepancies, proves bijectivity in that limit. A different resolution comparison gives the same map by chain-homotopy uniqueness and comparison of the injective resolutions. This is the total-complex comparison with refinement maps of [Stacks, §20.25](https://stacks.math.columbia.edu/tag/01FP), with the presheaf-to-sheaf step explicit.

For $0\to A^\bullet\xrightarrow{i}B^\bullet\xrightarrow{\pi}C^\bullet\to0$, refine until a cocycle $c$ has a cochain lift $b$. Write $Db=i(a)$. If $b'=b+i(t)$ is another lift, then $a'=a+Dt$, so the resulting connecting classes agree. Compute the comparison using compatible injective resolutions of the short exact sequence, with degreewise split exact rows; their section and Čech complexes form a commuting diagram. The image of $b$ is a lift of the image of $c$, and its differential is the image of $i(a)$. Thus the comparison commutes with this connecting map. Independence of the resolution comparison identifies this calculation with $\lambda$ already defined. For presheaf complexes use the exact degreewise sheafification before these compatible resolutions. This is the boundary-comparison construction in [Stacks, §20.16](https://stacks.math.columbia.edu/tag/09V0), applied degreewise and totalized. Applying it to each of two composable short exact sequences proves
\[
 \lambda_A\,\delta^{\rm ref}_1\delta^{\rm ref}_2
       =\delta^{\rm der}_1\delta^{\rm der}_2\,\lambda_C. \tag{D}
\]
This proves compatibility of the actual maps, not merely isomorphism of their groups.

**P024 — Transgression as two successive lifts (FREE).** For $s\in H^0(B,\mathcal H^bK)$, first lift $s$ locally to $z_i\in Z^bK$, using P023a in degree zero. On overlaps $z_j-z_i$ lies in $B^bK$. By P023a at Čech degree one, refine once and simultaneously choose $h_{ij}\in K^{b-1}/B^{b-1}K$ lifting this difference. On triple overlaps
\[
 h_{jk}-h_{ik}+h_{ij}\in\mathcal H^{b-1}K.
\]
Its Čech class is $\kappa_b(K)\circ s$. Indeed it is the connecting cocycle for the second short exact sequence followed by that for the first. Changing either lift changes the answer by a Čech coboundary; a refinement gives the same class in the refinement limit. Local lifts, rather than surjectivity on sections of a fixed cover, are sufficient. The class is natural under maps of complexes, since such a map sends the two choices of lifts to choices for the image and commutes with both coboundaries.

**P024a — The two-extension representative as a map (FREE; accepted after delta review).** Factor (7) into
$0\to\mathcal H^{b-1}K\to K^{b-1}/B^{b-1}K\to B^bK\to0$ and
$0\to B^bK\to Z^bK\to\mathcal H^bK\to0$.
Write $\delta_2:H^0(\mathcal H^bK)\to H^1(B^bK)$ and
$\delta_1:H^1(B^bK)\to H^2(\mathcal H^{b-1}K)$ for their connecting maps. Define $\operatorname{Lift}_b(s)$ by the refined cocycle $[\delta h]$ of P024. The map equality is
\[
 \operatorname{Lift}_b=\delta_1\delta_2
       =\bigl(s\mapsto\kappa_b(K)\circ s\bigr).          \tag{E}
\]
The first equality follows by carrying out the two connecting constructions on $z_i,h_{ij}$; (D) identifies their refined and derived values. The second is the definition of positive Yoneda composition. Changes of representatives add coboundaries, and applying a map of complexes carries each lift to the image lift; these give additivity and naturality. P025 identifies (E) with the literal differential.

**P025 — Identification with the literal $d_2$ (FREE).** In the hypercohomology spectral sequence of $K$, $d_2^{0,b}(s)=\kappa_b(K)\circ s$. Here is the sign convention and proof. Use P009 and P023a to compare the refined Čech–cochain construction with hypercohomology; auxiliary resolutions and their comparison maps preserve the canonical two-extension (7). In this double complex take $D=\delta+(-1)^a d$ in bidegree $(a,b)$. A representative of a class in $E_2^{0,b}$ is corrected from $z\in C^{0,b}$ by $h\in C^{1,b-1}$, where $dz=0$ and $\delta z=dh$. Then $D(z+h)=\delta h$, in bidegree $(2,b-1)$. This is both the definition of $d_2$ by a two-step representative and the cocycle of P024. The canonical truncation exact couple yields the same map: its two consecutive connecting morphisms are the two short exact sequences obtained by factoring (7). Thus the comparison identifies the differential, not just the $E_2$ groups or the abutment. For $K=f_*I^\bullet$, with $I^\bullet$ an injective resolution of $\mathbb Z_X$, this is the literal Leray $d_2$.

**P026 — The two-open clutching theorem (FREE, exact statement).** Let $B=A\cup D$, $C=A\cap D$, and let $f:X\to B$ have $f_*\mathbb Z_X=\mathbb Z_B$. All groups in this statement are sheaf cohomology groups. Suppose $s\in H^0(B,R^1f_*\mathbb Z)$ has actual lifts $\alpha\in H^1(f^{-1}A)$, $\beta\in H^1(f^{-1}D)$. Suppose on the overlap
\[
 \alpha|_{f^{-1}C}-\beta|_{f^{-1}C}=f_C^*h,
 \qquad h\in H^1(C,\mathbb Z).
\]
Then
\[
 d_2(s)=\epsilon\,\partial_{A,D}h,                       \tag{8}
\]
where $\partial_{A,D}$ is the Mayer–Vietoris connecting map with difference map $\alpha-\beta$, and $\epsilon\in\{1,-1\}$ is the one universal sign comparing that connecting-map convention with the positive two-extension convention P025. It is independent of $f,s,h$ and of any geometric parameter. One can equivalently use the signed connecting map $\partial^{\mathrm{tr}}=\epsilon\partial_{A,D}$; in that convention (8) has no sign. Keeping this universal sign explicit permits either conventional definition of the Mayer–Vietoris connecting map without silently changing a geometric meridian.

**P027 — Proof of the clutching theorem (FREE).** Put $F_1=R^1f_*\mathbb Z_X$ and use the canonical truncation triangle
\[
 \mathbb Z_B\longrightarrow\tau_{\leq1}Rf_*\mathbb Z_X
 \longrightarrow F_1[-1]\xrightarrow{\kappa_1}\mathbb Z_B[1].
\]
Here the last arrow corresponds to the two-extension (7). Resolve $\mathbb Z_B$ by an injective complex $J^\bullet$ and represent $\kappa_1(s)$ by a closed $z\in\Gamma(B,J^2)$. Pull the triangle back along the section $s$, viewed as $\mathbb Z_B\to F_1$. In a mapping-fibre model, lifting this section over an open $V$ amounts to nullhomotoping $z|_V$: a representative is $u_V\in\Gamma(V,J^1)$ with $du_V=z|_V$, modulo boundaries. The existence of a hypercohomology lift means exactly that such a representative exists. The difference between two lifts is its closed degree-one cochain.

The classes $\alpha,\beta$ provide $u_A,u_D$. Their difference on $C$ is closed and its image under the degree-one edge inclusion is $\alpha|-\beta|$. That edge inclusion $H^1(C,\mathbb Z)\to H^1(f^{-1}C,\mathbb Z)$ is injective by the truncation long exact sequence. Consequently $[u_A|-u_D|]$ is $h$, with the one possible sign arising from the fixed mapping-fibre convention.

Injective sheaves are flasque. Therefore the section complexes form a short exact Mayer–Vietoris sequence
\[
 0\longrightarrow\Gamma(B,J^\bullet)
 \longrightarrow\Gamma(A,J^\bullet)\oplus\Gamma(D,J^\bullet)
 \xrightarrow{\,r_A-r_D\,}\Gamma(C,J^\bullet)\longrightarrow0.
\]
Exactness at the first two terms is sheaf gluing; surjectivity at the last holds since a section on $C$ extends to $A$ in each flasque degree. The pair $(u_A,u_D)$ lifts the overlap cocycle. Its differential is $(z|_A,z|_D)$, which glues to $z$. The definition of the connecting homomorphism now gives $\partial_{A,D}[u_A|-u_D|]=[z]$. By P025, $[z]=d_2(s)$, with the fixed comparison of conventions. This proves (8). The sign $\epsilon$ is independent of the map, the classes, and every geometric parameter. Changing either lift adds a restriction of a closed base cochain to the overlap; its boundary is zero. No extension of an arbitrary overlap cochain has been assumed without the flasque resolution.

**P027a — Mapping-fibre coordinates and a fixed sign (FREE; accepted after delta review).** Here is one completely fixed convention refining the sign allowance in P026. Choose a nonnegative injective resolution $F_1\to Q^\bullet$ and put $A^\bullet=Q^\bullet[-1]$; retain the nonnegative injective resolution $J^\bullet$ of $\mathbb Z_B$. Represent the canonical connecting morphism by a chain map $k:A^\bullet\to J^\bullet[1]$, or equivalently a degree-one map with $d_Jk+kd_A=0$. This is possible because the target is a bounded-below complex of injectives: [Stacks, Lemma 13.18.8](https://stacks.math.columbia.edu/tag/05TG) identifies morphisms into it in the homotopy and derived categories. Use the middle complex
\[
 E^n=J^n\oplus A^n,\qquad d_E(j,a)=(d_Jj+ka,d_Aa).
\]
The inclusion $j\mapsto(j,0)$ and projection $(j,a)\mapsto a$ give the truncation triangle with connecting class $[k]$, since $d_E(0,a)=(ka,0)$ for a closed $a$. Thus this is positive composition in (E). The complex $E^\bullet$ is bounded below and each term is a finite direct sum of injective sheaves, hence injective. It represents that triangle with its specified end maps, so its sections on every open compute hypercohomology.

A section $s$ gives the closed global cochain $a_s\in\Gamma(B,A^1)$ through the augmentation $F_1\to Q^0$. Since $A^0=0$, a closed degree-one $A$-cochain representing $s|_V$ equals $a_s|_V$: its class has no degree-zero coboundary ambiguity, and the kernel of $Q^0\to Q^1$ is the augmented copy of $F_1$. Therefore every local edge lift of $s$ has a section representative $(j_V,a_s|_V)$, with $d_Jj_V=-ka_s|_V$. Put $z=ka_s$. In the coordinates of P027, $u_V=-j_V$ and $du_V=z|_V$.

The edge map on an open $V$ sends $[j]$ to $[(j,0)]$; it is injective in degree one because $H^0(V,F_1[-1])=0$. On $C$, the actual lift difference is the image of $[j_A-j_D]$. In the section sequence with difference $r_A-r_D$ its boundary is $[-z]$. Consequently, for these fixed conventions,
\[
 \partial_{A,D}[\alpha-\beta]_{\rm base}=-\kappa_1(s),
 \qquad d_2(s)=-\partial_{A,D}h,\qquad
 \partial^{\rm tr}=-\partial_{A,D}.                    \tag{S}
\]
The notation $[\alpha-\beta]_{\rm base}$ means the unique preimage under the injective edge map, not an arbitrary overlap homomorphism. More explicitly, if $\iota^{a,b}$ denotes the fixed identification of the literal page with sheaf cohomology and $\eta:\mathbb Z_B\to F_0$ is the fixed unit, the equation is
\[
 \iota^{2,0}d_2^{0,1}(\iota^{0,1})^{-1}(s)
        =H^2(\eta)(-\partial_{A,D}h).
\]
It is the previous cocycle equation transported along this unit, not a new choice of an isomorphism. This fixes the allowed $\epsilon$ to $-1$ for the displayed conventions. If an external connecting-map convention differs, its comparison must be proved once against this section sequence; $\epsilon$ is never a framing-dependent input. All equations follow from the displayed differentials, so no product structure is used.

**P028 — A concrete degree-one class from a character (FREE).** On a path connected space, $H^1(-;\mathbb Z)\cong\operatorname{Hom}(\pi_1(-),\mathbb Z)$, naturally. For completeness, evaluation of a singular one-cocycle on loops is additive under concatenation and invariant under based homotopy, because the corresponding chain differences bound. Conversely choose a path $\lambda_x$ from a fixed basepoint to each point $x$. A character $\psi$ defines a cocycle on an edge $\sigma:x\to y$ by $\psi([\lambda_x\sigma\lambda_y^{-1}])$. Its value on the boundary of a triangle is zero, by the triangle homotopy and additivity. A different system of paths changes this cocycle by a zero-cochain coboundary. A cocycle with zero evaluation on every loop is a coboundary, obtained by its integrals along the paths $\lambda_x$. This proves existence, uniqueness, and naturality, including basepoint changes because the target is abelian.

**P029 — Minimal multiplicative theorem (FREE, exact statement).** Let $f:X\to B$ be continuous, with $B$ compact Hausdorff and $X$ locally contractible and hereditarily paracompact Hausdorff. With constant integral coefficients, the Leray page has bilinear pairings
\[
 E_2^{a,b}\otimes E_2^{c,d}\longrightarrow E_2^{a+c,b+d}
\]
induced by the cup pairing $F_b\otimes F_d\to F_{b+d}$. For $x\in E_2^{0,b}$, $y\in E_2^{0,d}$, its *literal* edge differential satisfies
\[
 d_2(xy)=d_2(x)y+(-1)^b x\,d_2(y).                       \tag{9}
\]
The mixed products in this formula have bidegrees ((2,b-1),(0,d)) and ((0,b),(2,d-1)), respectively. The identity holds for positive fibre degrees $b,d$. Its instances $(b,d)=(1,2)$ and $(2,3)$ will suffice for the application. No product on later pages and no multiplicative convergence theorem is used.

**P030 — Cochain product and its sign (FREE).** Singular cochains have the Alexander–Whitney product: evaluate the first cochain on the front face and the second on the back face, with their shared vertex. Splitting the alternating boundary sum at that vertex proves $d(uv)=du\,v+(-1)^{\deg u}u\,dv$; the two terms at the shared vertex cancel. Apply the same front/back formula to Čech indices. For $u\in C^{a,b}$, $v\in C^{c,d}$, define the total product by the factor $(-1)^{bc}$ times Čech front/back restriction and the singular product. The factor moves the degree-$b$ fibre cochain past the degree-$c$ Čech cochain. Substituting $D=\delta+(-1)^a d$ and using the two separate boundary formulas gives
\[
 D(uv)=Du\,v+(-1)^{a+b}u\,Dv.
\]
Both signs can be checked by separating the terms which differentiate $u$ horizontally, $u$ vertically, $v$ horizontally, and $v$ vertically. Filtering by Čech degree is multiplicative since degrees add. No strictly commutative cochain algebra over the integers is asserted or needed.

**P030a — Actual cup cochains and restriction (FREE; accepted after delta review).** For singular cochains $u\in C^b(Y)$, $v\in C^d(Y)$ define
\[
 (u\smile v)(\sigma)=u(\sigma|[0,\ldots,b])\,
                         v(\sigma|[b,\ldots,b+d]).
\]
For every continuous $g:Y'\to Y$, $g^*(u\smile v)=g^*u\smile g^*v$ on each simplex. In particular it commutes with every open restriction. On the full Čech model define, for $u\in C^{a,b}$ and $v\in C^{c,d}$,
\[
 (u\star v)_{i_0\ldots i_{a+c}}
  =(-1)^{bc}\,u_{i_0\ldots i_a}|\,\smile\,v_{i_a\ldots i_{a+c}}|.
\]
Substitution proves $R_r(u\star v)=R_ru\star R_rv$. The four groups of terms differentiating each factor horizontally and vertically yield
$D(u\star v)=Du\star v+(-1)^{a+b}u\star Dv$, as in P030.
For $\mathcal P_b(U)=H^b(f^{-1}U)$ let $\alpha_b:\mathcal P_b\to F_b$ be the sheafification unit with the resolution identification of P031b. The sheaf map $\mu_{b,d}:F_b\otimes F_d\to F_{b+d}$ is specified by
\[
 \mu_{b,d}(\alpha_b(u)\otimes\alpha_d(v))
             =\alpha_{b+d}(u\smile v).                \tag{U}
\]
Local representatives exist by sheafification and their products agree after restriction; this proves existence, uniqueness and the equation on every open, including singular neighborhoods. It defines the map instead of assuming a bilinear operation with the desired differential rule.

**P031 — The singular Čech model (FREE).** For a base cover $\mathcal U$, use
\[
 C^{a,b}(\mathcal U)=\prod_{i_0<\cdots<i_a}
 C^b(f^{-1}(U_{i_0}\cap\cdots\cap U_{i_a});\mathbb Z).
\]
Its augmented rows resolve cochains on singular simplices small for the pulled-back cover: for each such simplex, the indices of opens containing it form a nonempty simplex, whose augmented cochain complex is contracted by inserting one of its indices. Taking the product over singular simplices preserves this contraction. Subdivision and its prism homotopy compare small singular chains with all singular chains, so the total cohomology is $H^*(X;\mathbb Z)$. Vertical cohomology gives Čech cochains in the presheaf $U\mapsto H^b(f^{-1}U;\mathbb Z)$. P023a supplies simultaneous local lifts and kills locally zero discrepancies over refinements. P009 then identifies the resulting $E_2$ groups with $H^a(B,F_b)$. Different refinement assignments are joined by the Čech prism homotopy, so induce the same maps from page two. Identification of the differential requires the actual comparison in P031b, beyond these group and abutment identifications.

**P031a — Singular sheaves and sections on every open (FREE).** Let $\mathcal S_X^\bullet$ be the sheafification of singular integral cochains. For a locally contractible, hereditarily paracompact Hausdorff $X$, it is a flasque resolution of $\mathbb Z_X$, and
\[
 C^\bullet(V;\mathbb Z)\longrightarrow\Gamma(V,\mathcal S_X^\bullet)
\]
is a quasi-isomorphism for every open $V$. A precise source is [Sella, *Comparison of sheaf cohomology and singular cohomology*, Lemma 0.1 and Proposition 0.2, pp. 2–4](https://arxiv.org/pdf/1602.06674). The hereditary hypothesis ensures surjectivity onto sheafified cochains on each open. Restriction of ordinary cochains is surjective, so this also gives flasqueness. Local contractibility proves stalkwise exactness of the augmented complex. The kernel of sheafification consists of cochains vanishing on all sufficiently small simplices for some open cover. Subdivision and its prism homotopy imply the stated quasi-isomorphism. Open subspaces satisfy the same hypotheses, so the assertions hold on every $V$, compatibly with restriction.

**P031b — Comparison with the fixed resolution (FREE).** Choose an injective resolution $I^\bullet$ of $\mathbb Z_X$. The resolution-comparison theorem constructs a chain map $\mathcal S_X^\bullet\to I^\bullet$ extending the identity on $\mathbb Z_X$: extend the augmentation using injectivity, then inductively extend across boundaries, using exactness of the source resolution. Such comparisons are unique up to chain homotopy. On any open $V$, both resolutions are acyclic for sections: flasque sheaves remain flasque under restriction, and injective sheaves are flasque. The comparison therefore induces the identity on the derived cohomology of $\mathbb Z_V$, and is a quasi-isomorphism on section complexes. We obtain restriction-compatible maps
\[
 C^\bullet(f^{-1}U;\mathbb Z)\longrightarrow
 \Gamma(f^{-1}U,\mathcal S_X^\bullet)\longrightarrow
 \Gamma(U,f_*I^\bullet)
\]
for every base open $U$.

For each base cover these maps induce maps of Čech double complexes preserving Čech degree. On each intersection they induce isomorphisms on vertical cohomology, so they identify $E_1$, all succeeding pages, and their differentials. This follows inductively because passage to a succeeding page takes homology of the preceding differential. The maps commute with restriction to every refinement. On the resolution side, P023a–P025 identify the refined two-step differential with the canonical two-extension of $f_*I^\bullet$. Thus the singular model has the literal resolution Leray $d_2$. Equivalently, sheafifying the comparison maps identifies the canonical two-extension classes; merely identifying their end sheaves would not prove this.

**P031c — Identification of the pairing at singular points (FREE).** Retain the Alexander–Whitney product on the singular model; the comparison to $I^\bullet$ is only additive and no product on $I^\bullet$ is needed. The higher-direct-image cup pairing is the sheafification of the restriction-compatible products
\[
 H^b(f^{-1}U;\mathbb Z)\otimes H^d(f^{-1}U;\mathbb Z)
 \longrightarrow H^{b+d}(f^{-1}U;\mathbb Z)
\]
over all opens $U$. P031a–P031b identify these presheaf cohomology groups with the resolution cohomology presheaves, naturally in $U$. Hence the pairing induced on $E_2$ is the sheaf-cohomology cup pairing, with the totalization sign in P030. This checks neighborhoods of singular fibres as well as regular ones. Agreement on regular fibres alone would leave a possible difference supported at the singular points.

**P031d — The comparison maps and their commutation equations (FREE; accepted after delta review).** Choose once the augmented resolution comparison $\sigma:\mathcal S_X^\bullet\to I^\bullet$ of P031b. For an open $V$ define $v_V:C^\bullet(V)\to\Gamma(V,\mathcal S_X^\bullet)$ by sheafification and $w_V=\Gamma(V,\sigma)$. For $V'\subset V$,
\[
 r^{\mathcal S}_{V,V'}v_V=v_{V'}r^C_{V,V'},\qquad
 r^I_{V,V'}w_V=w_{V'}r^{\mathcal S}_{V,V'} .
\]
The first is the unit's naturality; the second is the sheaf-morphism equation. Both maps are quasi-isomorphisms on every open by P031a–P031b. Applying them componentwise on inverse images of cover intersections defines $V_{\mathcal U}$ and $W_{\mathcal U}$ between the three double complexes of P031b. Their equations are
\[
 R_rV_{\mathcal U}=V_{\mathcal V}R_r,\qquad
 R_rW_{\mathcal U}=W_{\mathcal V}R_r,\qquad
 DV_{\mathcal U}=V_{\mathcal U}D,\quad DW_{\mathcal U}=W_{\mathcal U}D .
\]
In every literal Leray-page transgression formula below, let $b=q+1$ with $q\in\mathbb N$; its source and target are $(0,q+1)$ and $(2,q)$. In product formulas let $b,d\geq1$. Statements about an arbitrary bounded-below sheaf complex retain their integer grading. Thus they induce the specified page isomorphisms, denoted $\Psi^{a,b}$ from the refined singular $E_2$ page to the fixed resolution $E_2$ page. Let $\iota^{a,b}$ be the fixed map from the literal resolution page to $H^a(B,F_b)$, so $\operatorname{Lift}^{I}_b$ has domain $H^0(B,F_b)$ and codomain $H^2(B,F_{b-1})$. Naturality of (7) under these actual chain maps gives
\[
 \Psi^{2,b-1}\operatorname{Lift}^{\rm sing}_b
      =(\iota^{2,b-1})^{-1}\operatorname{Lift}^{I}_b
          \iota^{0,b}\Psi^{0,b}.                       \tag{K}
\]
One can verify (K) directly by sending $z_i,h_{ij}$ to their images; both sides are the image of $\delta h$. Replacing $\sigma$ by a homotopic comparison changes these representatives by a coboundary, so the page map and equation are independent of that choice.

**Normalization of singular classes (direct A, R14b).** In positive degree, identify the homology of the chosen injective resolution with Ext by the inverse of the Yoneda-dimension-shifting comparison A, naturally in the represented open. Use this same normalization in both the positive-degree geometric stalk maps and the all-degree cusp family. In degree zero retain the augmentation comparison. The singular-cochain comparison then commutes with fibre restriction by naturality of A. Hence regular stalk evaluation preserves the descended singular cup without an extra coefficient sign. The extMk comparison remains a separate valid API; no identification with it is required here. The separate literal clutching section comparison retains its `extMk` (B) convention; it is not the geometric A normalization.

**P032 — Proof of (9) (FREE).** Represent $x,y$ by corrected total cochains $X=z_x+h_x$, $Y=z_y+h_y$, with $DX,DY$ of filtration at least two as in P025. Their product represents (xy) on page two. In filtration two, the Leibniz identity from P030 reads
\[
 [D(XY)]_2=[DX]_2[z_y]_0+(-1)^b[z_x]_0[DY]_2.
\]
Every omitted term has filtration at least three. Taking the vertical and then horizontal cohomology gives (9). Replacing either corrected representative by another changes only the representative of its spectral-sequence class, since the product and differential respect the filtration. By P031c the product on $E_2$ is the sheaf cup pairing on every base open. The filtered comparison P031b and the two-extension identification P025 therefore prove (9) for the literal differential, including its signs.

**P032a — Representative and bidegree maps (FREE; accepted after delta review).** Let $q\in\mathbb N$ and $b=q+1$; for the product calculation also take $d\geq1$. For the refined singular model let $\mathcal R_b$ consist of a cover and a pair $(z,h)\in C^{0,b}\oplus C^{1,b-1}$ with $dz=0$, $\delta z=dh$, modulo common refinement and changes representing the same page-two class. The class map $c_b:\mathcal R_b\to E_{2,\rm sing}^{0,b}$ is surjective by P023a; the obstruction map is $o_b(z,h)=[\delta h]\in E_{2,\rm sing}^{2,b-1}$. The two-lift argument proves $o_b=d_2c_b$. For $X=z+h$, $Y=z'+h'$ the filtration-two equation is
\[
 [D(X\star Y)]_2=[DX]_2[z']_0+(-1)^b[z]_0[DY]_2.
\]
The omitted terms contain filtration at least three; hence the displayed equation descends to page classes. Define every literal page product by conjugating this singular product with $\Psi$ from P031d. Equation (U) identifies this definition with the sheaf cup product. To make all subsequent coordinates explicit, write $\widehat a_b=(\iota^{0,b})^{-1}(a_b)$ and $\widehat t_b=(\iota^{2,b})^{-1}(t_b)$. A displayed product using $a_b,t_b$ means the product on these literal representatives, with the same inverse $\iota$ on its right-hand side. This fixes every transport in P039a.

For $x\in E_2^{0,b}$, $y\in E_2^{0,d}$ use the two mixed maps with targets $E_2^{2,(b-1)+d}$ and $E_2^{2,b+(d-1)}$. Identify both by the identity transport on the natural-number equality to $E_2^{2,b+d-1}$; for $b,d\geq1$ these equalities follow by writing $b=b'+1,d=d'+1$. Applying (K) gives (9) in that specified common target. No unidentified equivalence or derivation hypothesis is introduced.

**P033 — What this proof does and does not assume (FREE clarification).** The proof just given uses the explicit filtered additive comparison P031b with the resolution sequence and a cochain product on a convenient model. It does not put a multiplication on a chosen injective resolution, whose terms need not carry one. Nor does it assume a singular torus fibration over the entire sphere: the Čech construction applies to the continuous map itself. Equivalently, one may build the product from a multiplicative Godement resolution and then compare the two-extension (7); that is another proof of the same restricted theorem. An additive Godement resolution without a compatible product is insufficient.

**P034 — Why a base-module structure is insufficient (FREE).** Multiplication by a class of $H^*(B)$ changes the first bidegree. A relation multiplying two classes of first bidegree zero is not supplied by a base-module law. Naturality gives the needed differential compatibility once a cup pairing on filtered cochain models has actually been constructed; P030–P032 supply that construction and its Leibniz rule. Naturality without such a map supplies no product relation.

**P034a — The inadmissible marked factors (CHARGED).** The classes $\gamma,u,w,\delta$ are not individually admissible global sections of the required higher direct images. In particular $2q$ cannot be written as $(12\gamma)\eta$ with an integral global degree-one section $\eta$: even on a regular fibre the latter exterior product has no $uw$ coefficient. The desired relations must use $a_1,a_2,a_3$ themselves. Keeping only the first product relation leaves one free integer, as P040 shows.

**P034b — Connected inverse images and path connectedness (FREE).** A closed surjection with connected fibres has connected inverse image of a connected target whenever its restricted map is closed. Indeed, a separation of that inverse image into two nonempty relatively open and closed pieces cannot separate a fibre, so both pieces are saturated. Their images are disjoint nonempty closed subsets covering the target and therefore also open, a contradiction. If the inverse image is locally path connected, connectedness implies path connectedness: path components are open, and more than one would give a separation. In particular this applies to restrictions of a continuous proper surjection between Hausdorff spaces over a locally compact Hausdorff base. Such restrictions are proper and closed; to see closedness near a target point, choose a compact neighborhood, intersect a closed set with its compact inverse image, and use that its image is compact and thus closed.

**P034c — Application to the three pieces (CHARGED).** The base opens $A,D,C$ in C4 are connected and locally compact Hausdorff. C1 gives proper surjections onto them with connected fibres. By P034b their inverse images $O,N,M$ are connected. They are open in the locally contractible source, hence locally path connected. Thus all three are path connected, as required for the character applications below. Their singular and constant-sheaf cohomology classes are identified naturally by P031a.

## Evaluation of the three differentials

**P035 — Two local lifts of $12\gamma$ (CHARGED).** Use P028 on $\chi$ from C4 to obtain $\alpha\in H^1(O)$. Use the character $12\bar\gamma:\bar\Lambda\to\mathbb Z$ to obtain $\beta\in H^1(N)$. Both restrict on a regular fibre to $12\gamma$. Their images in the higher-direct-image sheaf are therefore the restrictions of $a_1$ from (4), by the injectivity in P011. On the collar, $\alpha-\beta$ vanishes on all fibre loops and takes value
\[
 \chi(t_{\ell\widehat\gamma}g_0)-0=12\ell-1=p
\]
on $\mu$. Since the collar group modulo the fibre group is $\mathbb Z$, these values imply equality of characters with the pullback of the class $p\theta\in H^1(C)$, where $\theta(\mu)=1$. P028 implies equality of cohomology classes, not merely equality on one selected loop.

**Direct-A convention.** The positive character periods and the local edge images below use the normalization fixed after P031d; see the convention following P035a.

**P035a — The actual lift and overlap maps (CHARGED; accepted after delta review).** Pull the characters of C4 back along the fundamental-group identifications in P007a and apply the character-to-class map of P028. This defines
$\alpha=\operatorname{cl}(\chi\phi_O)$ and
$\beta=\operatorname{cl}(12\bar\gamma\phi_N)$ on the literal inverse-image opens. Apply the natural singular–sheaf comparison to both. If $\mathrm{ed}_V:H^1(f^{-1}V)\to\Gamma(V,F_1)$ is the actual edge map, then
\[
 \mathrm{ed}_A(\alpha)=a_1|_A,\qquad
 \mathrm{ed}_D(\beta)=a_1|_D .
\]
Both equations hold on regular fibres by the period evaluation and globally by the injectivity of $\rho_1$.

Let $\theta\in H^1(C;\mathbb Z)$ evaluate to $1$ on the projected marked meridian. The square of P007a and character naturality give
\[
 \iota_A^*\alpha-\iota_D^*\beta=f_C^*(p\theta).          \tag{H}
\]
Indeed the difference vanishes on the kernel of $w:G_M\to\mathbb Z$ and takes value $12\ell-1$ on $\mu$; every element of $G_M$ is a fibre element times $\mu^n$. Hence its value on every element is $pn$, proving equality of characters and then of classes. Equations (H),(S) give $d_2(a_1)=p\omega$ with the single orientation $\omega=-\partial\theta$ under P027a's conventions.

**Direct-A character convention (P035–P035a).** The two marked character classes have positive fibre period 12γ. With the stated A-normalized regular marking their local edge images are the restrictions of a₁. The character period and overlap equations keep their recorded signs.

**P036 — The sphere boundary is primitive (FREE application).** Both $A=S^2\setminus\{p_0\}$ and $D$ are contractible, and $C\simeq S^1$. The constant-coefficient Mayer–Vietoris exact sequence therefore gives an isomorphism
\[
 \partial_{A,D}:H^1(C)\xrightarrow{\sim}H^2(S^2).
\]
It is integral, so it sends the generator $\theta$ to a primitive generator, not a multiple of one. This conclusion uses only the vanishing of $H^1$ and $H^2$ on the two base pieces. The preimages $O,N$ need not be contractible.

**P037 — The first differential and the orientation (CHARGED conclusion).** Define once and for all
\[
 \omega=\partial^{\mathrm{tr}}\theta=\epsilon\partial_{A,D}\theta
\]
using the sign in P026. This fixes the primitive used for the base orientation independently of $\ell$. For the fixed cut, evaluate its image under the degree-zero unit map in the raw target coordinate and multiply every target by that one sign. The inverse degree-zero target class is then the literal boundary class. The sphere-boundary theorem supplies its primitivity; positivity is not an extra hypothesis on the application. Equations (8), P035, and P036 give
\[
 d_2(a_1)=p\omega=p t_0.                                \tag{10}
\]
This is the degree-one Euler/clutching obstruction. It is an obstruction to gluing the cohomology lifts of the admissible fibre character; it is not an assertion that the original four-torus map has a global section over the cap. The rational Seifert number is $e=\ell-1/3+1/4=\ell-1/12$, and the admissible integral character is $12\gamma$; hence the value $12e=p$. This interpretation does not require a Gysin sequence.

**P038 — Agreement with the paper's three-annulus computation (CHARGED).** On the pair of pants choose lift values $\alpha_1,\alpha_2$ on the finite meridians. At the two caps the extending $12\gamma$-characters have meridian values $4\ell_1,3\ell_2$, with $\ell_1=1$, $\ell_2=-1$. The signed discrepancy triple used in the paper is
\[
 (4\ell_1-\alpha_1, 3\ell_2-\alpha_2, -12\ell+\alpha_1+\alpha_2).
\]
Its sum is (-p). The restriction image of $H^1(P)$ in the three boundary groups is exactly the sum-zero lattice: the three oriented boundary loops satisfy $a_0+a_1+a_2=0$, and any values on two of them extend uniquely to a homomorphism $H_1(P)\to\mathbb Z$. The cokernel is $\mathbb Z$, with quotient the sum. Reversing the chosen generator for this Mayer–Vietoris boundary converts (-p) to (10). This is one global sign change, applied also to the three target generators in (5), not three independent sign adjustments. The two-open computation combines the finite values into $\chi$ and yields the same obstruction.

**P039 — Product identities with integral coordinates (CHARGED).** Restricting to the regular fibre gives
\[
 a_1a_2=24\gamma(uw+6\gamma\delta)=24\gamma uw=12a_3,
 \qquad a_2a_3=0.                                     \tag{11}
\]
The first equality is an equality of global sections because restriction in degree three is injective. The second is an equality in $H^0(B,F_5)=0$, using C1; fibrewise zero by itself would not exclude a section supported at a singular point. By P013, the required mixed products are
\[
 t_0a_2=24t_2,\quad a_1t_1=12t_2,\quad
 t_1a_3=-2t_4,\quad a_2t_2=2t_4.                       \tag{12}
\]
For the first, $[2q]=24[\gamma\delta]$. For the second, $12\gamma\delta$ represents $12[\gamma\delta]$. For the third, moving $\delta$ past $\gamma,u,w$ gives three sign changes, so $\delta(2\gamma uw)=-2v$. For the fourth, $2(uw+6\gamma\delta)\gamma\delta=2v$, since moving $\gamma$ past $u,w$ gives two sign changes and $(\gamma\delta)^2=0$. The base degree in every mixed interchange is two, so there is no additional sign from moving it past a fibre class.

**Direct-A product convention.** Interpret these generators using P031d and the ordered pairing convention following P013a; P039a uses the same coordinates.

**P039a — Six equalities of literal page products (CHARGED; accepted after delta review).** Write $m_{a,b;c,d}$ for the actual product into $E_2^{a+c,b+d}$ defined in P032a, with the usual identity transports of integer indices. The six equations are
\[
\begin{aligned}
 m_{0,1;0,2}(a_1,a_2)&=12a_3,&
 m_{0,2;0,3}(a_2,a_3)&=0\in E_2^{0,5},\\
 m_{2,0;0,2}(t_0,a_2)&=24t_2,&
 m_{0,1;2,1}(a_1,t_1)&=12t_2,\\
 m_{2,1;0,3}(t_1,a_3)&=-2t_4,&
 m_{0,2;2,2}(a_2,t_2)&=2t_4 .
\end{aligned}
\]
For the first, apply the injective map $r_3$ and use $\tau\Phi=\mathrm{id}$ from P009b; the resulting exterior identity is P039. The second follows from the zero sheaf $F_5$ in P022a. For each remaining equation apply the injective map $\lambda\Theta$ in the appropriate target and use (L) or (R). The four resulting integer identities are exactly the signed calculations in P039. This proves actual global page equalities, including the unrestricted terms $(0,5)$ and $(2,4)$.

**Direct-A literal products (P039–P039a).** The ordered coefficient pairings are the ordinary integral exterior pairings. They give t₀a₂=24t₂, a₁t₁=12t₂, t₁a₃=−2t₄, a₂t₂=2t₄, and a₁a₂=12a₃. The separate Čech totalization factor is +1 here. The first mixed product uses the degree-zero coefficient unit and coefficient naturality of the fixed-cut H² comparison.

**P040 — The first equation between coefficients (CHARGED).** Write $d_2(a_2)=p't_1$ and $d_2(a_3)=p''t_2$, uniquely by (5). Apply (9) with degrees $1,2$ to the first relation of (11). Using (10) and (12),
\[
 12p''t_2=d_2(a_1)a_2-a_1d_2(a_2)
             =(24p-12p')t_2.
\]
The generator $t_2$ has infinite order, hence $p''=2p-p'$. No assumption about bijectivity has been made. This equation alone permits every integer $p'$, and does not establish the proposition.

**Direct-A Leibniz convention.** Use the same A-normalized source and target coordinates in the recorded Leibniz equations. The six product coefficients are 12,0,24,12,−2,2. No relative middle-target rephasing is introduced.

**P041 — The zero product supplies the second equation (CHARGED).** Apply (9) with degrees $2,3$ to $a_2a_3=0$. The sign is now positive. Equations (12) give
\[
 0=d_2(a_2)a_3+a_2d_2(a_3)=(-2p'+2p'')t_4.
\]
By P018, $t_4$ has infinite order. Thus $p'=p''$. Substituting in P040 yields $2p'=2p$, and cancellation in $\mathbb Z$ yields $p'=p''=p$. Combined with (10), this proves (1). The argument does not divide a cohomology class by 2 or 12. It cancels nonzero integers only after taking coordinates in a proved torsion-free cyclic group.

**Direct-A conclusion and scope.** The coordinates and the six coefficients are those of P040. The first-transgression/meridian identification, when used for general framing, remains its own proof obligation.

**P041a — Coefficients defined by the fixed maps (CHARGED; accepted after delta review).** Define
\[
 p'=\lambda_1\Theta_1\iota^{2,1}d_2^{0,2}(\iota^{0,2})^{-1}(a_2),
 \qquad
 p''=\lambda_2\Theta_2\iota^{2,2}d_2^{0,3}(\iota^{0,3})^{-1}(a_3),
\]
using precisely the page maps of P032a. They are definitions, not assumed coefficients. Bijectivity gives $d_2a_2=p't_1$, $d_2a_3=p''t_2$. Apply the actual Leibniz map to the first equation of P039a and then $\lambda_2\Theta_2$: it gives $12p''=24p-12p'$. Apply it to the second equation and then $\lambda_4\Theta_4$: it gives $0=-2p'+2p''$. Both follow from preceding map equalities. P042 gives $p'=p''=p$. Additivity and $s_b^{-1}(n)=na_b$ now prove the normalized formula on every source element, not only on its generator.

**P042 — The cancellation lemma behind the propagation (FREE).** Let $r,s,t,p,b,c$ be integers, with $t\ne0$ and $r+s\ne0$. Suppose
\[
 rc=(r+s)p-sb,\qquad t(c-b)=0.
\]
Then $b=c=p$. Indeed the second equality and cancellation by $t$ give $c=b$. The first becomes $(r+s)(b-p)=0$; cancellation gives $b=p$. The cancellation lemma requires no topology or spectral sequence.

**P042a — Numerical specialization (CHARGED).** In P040–P041 the specialization is $r=s=12$, $t=2$, $b=p'$, $c=p''$. Both nonzero conditions of P042 hold. The existence of the two equations with precisely these coefficients and signs is the marked content of the preceding product computation.

## Consequences and alternatives

**P043 — Finite filtrations detect zero (FREE).** If $0=F^{n+1}H\subset F^nH\subset\cdots\subset F^0H=H$ is a finite filtration, then $H=0$ if and only if every quotient $F^iH/F^{i+1}H$ is zero. The forward implication is immediate. For the reverse, a zero quotient means equality of successive subgroups, so downward induction gives $H=F^{n+1}H=0$. This argument needs finite exhaustive filtration; it is not an assertion about an arbitrary separated infinite filtration.

**P043a — The map for one surviving filtration quotient (FREE; accepted after delta review).** Let a finite descending filtration on $H$ have all graded groups zero except possibly at $a$. The zero quotients below $a$ imply $H=F^aH$; those above imply $F^{a+1}H=0$. Define
\[
 \operatorname{gr}_a:H\longrightarrow F^aH/F^{a+1}H
\]
by inclusion in $F^aH$ using that equality, followed by the quotient map. It is bijective because its kernel is $F^{a+1}H=0$ and every quotient representative belongs to $H$. Its inverse sends the class of $x\in F^aH$ to $x$ in $H$; this is well defined. Composing with the specified convergence isomorphism to $E_\infty^{a,n-a}$, not with a new abstract cyclic equivalence, fixes the edge identification used below.

**P044 — Three-column calculation (FREE).** Let a first-quadrant cohomological spectral sequence converge with a finite filtration in each total degree. Suppose $E_2^{a,b}=0$ for $a>2$, $E_2^{1,b}=0$ for $b=0,1,2$, and $E_2^{0,b}$ and $E_2^{2,b-1}$ are infinite cyclic for $b=1,2,3$. Every $d_r$ with $r\geq3$ has either its source or target outside the three columns; it is therefore zero. Thus $E_3=E_\infty$. Since no differential enters column zero or leaves column two, its possibly nonzero graded pieces in total degrees one through three are exactly
\[
\begin{array}{c|l}
1&\ker d_2^{0,1}\\
2&\operatorname{coker}d_2^{0,1},\ \ker d_2^{0,2}\\
3&\operatorname{coker}d_2^{0,2},\ \ker d_2^{0,3}.
\end{array}                                             \tag{13}
\]
Every omitted middle-column piece is zero by the hypotheses, and every other bidegree lies outside the first quadrant or the three columns. P043 proves that these three total groups vanish exactly when the first two differentials are isomorphisms and the third is injective. The kernel/cokernel description and the preceding injectivity criterion require no cyclicity. To replace injectivity of the third map by nonzeroness, use the cyclic hypotheses: a homomorphism between infinite cyclic groups is injective exactly when it is nonzero: it is multiplication by an integer $k$, and $kn=0$ has only the zero solution exactly when $k\ne0$. This proves both directions of the lower-half equivalence.

**P045 — Forward vanishing and the whole nonzero-charge family (CHARGED).** P014, P017–P018 and P020–P022 supply all hypotheses of P044, including the bottom middle term. Equation (1) implies the required isomorphisms and injectivity when $p=\pm1$. Hence $H^1(X_\ell)=H^2(X_\ell)=H^3(X_\ell)=0$. More generally, $p=12\ell-1\ne0$, so all three kernels in (13) vanish and
\[
 H^1(X_\ell)=0,\qquad H^2(X_\ell)\cong\mathbb Z/p\mathbb Z,
 \qquad H^3(X_\ell)\cong\mathbb Z/p\mathbb Z.
\]
Each of the last two filtrations has only one nonzero graded piece, so there is no extension ambiguity. These are constant-sheaf cohomology conclusions, and also singular cohomology conclusions by P031a. They assert no homology or top orientation class without additional arguments. This stronger family-wide consequence uses the independently established ledger and differential calculation; it is not inferred from a surjection of the fundamental group onto a cyclic group.

**P045a — The two cyclic quotient maps (CHARGED; accepted after delta review).** Use the actual convergence filtration of the fixed Leray resolution. For $n=2,3$ the only possibly nonzero graded term is $(2,n-2)$, by P044 and the injectivity of the evaluated nonzero differentials. Let
\[
 \epsilon_n:H^n(X_\ell)\longrightarrow
 \operatorname{coker}d_2^{0,n-1}
\]
be the map $\operatorname{gr}_2$ of P043a followed by the fixed convergence, page-three stabilization, and page-three/cokernel identifications. Define
\[
 \bar t_{n-2}:\operatorname{coker}d_2^{0,n-1}
              \longrightarrow\mathbb Z/p\mathbb Z,\qquad
 [y]\longmapsto(\lambda_{n-2}\Theta_{n-2})\iota^{2,n-2}(y)\bmod p .
\]
This is well defined because the image of the actual differential has precisely the coordinate subgroup $p\mathbb Z$ by P041a. Its inverse is $[m]\mapsto[(\iota^{2,n-2})^{-1}(mt_{n-2})]$; changing $m$ by $pk$ adds the differential of $(\iota^{0,n-1})^{-1}(ka_{n-1})$. Thus $\bar t_{n-2}\epsilon_n$ is the particular cyclic quotient equivalence for $H^n$ claimed in P045. Unit charge makes both quotients zero; the degree-one kernel is zero by the same multiplication formula.

**P045b — The normalized family (CHARGED; accepted after delta review).** Let $\mathcal E_\ell^{a,b}$ denote the literal page, and $\iota_\ell^{a,b}:\mathcal E_\ell^{a,b}\to H^a(B,F_b)$ its fixed resolution Leray identification. For $i=0,1,2$ define
\[
 S_{\ell,i}=s_{i+1}\iota_\ell^{0,i+1},\qquad
 T_{\ell,i}=\lambda_i\Theta_i\iota_\ell^{2,i}.
\]
The family of these six equivalences and the two middle vanishings is the particular lower-page coordinate structure. Its values on the literal representatives of $a_{i+1}$ and $t_i$ are $1$ by P017a and P018a. By (K) and P041a,
\[
 T_{\ell,i}\,d_{2,\ell}^{0,i+1}\,S_{\ell,i}^{-1}(n)
                         =(12\ell-1)n .
\]
The additional bottom middle vanishing comes from $H^1(\eta)$ in P022a. No arbitrary packaging or previously assumed total vanishing appears in these definitions.

**P046 — Boundary–transfer equivalence (CHARGED).** For the source finite charges, the residual relation matrix is
\[
 R_\ell=\begin{pmatrix}3&-1\\4&-1-4\ell\end{pmatrix},\qquad
 \det R_\ell=1-12\ell=-p.
\]
Thus it is unimodular exactly when $p=\pm1$. The first differential in (1) is an isomorphism exactly under the same condition, and then the other two are isomorphisms as well. For the fundamental-group assertion in Corollary 4.10, the cap relations kill the normal closure of $\widehat w,\widehat\delta$. It contains $\widehat u$, since $A_1\widehat w=\widehat u-\widehat w$, and is contained in $\ker\gamma$, since all monodromies preserve $\gamma$. The remaining presentation is
\[
 \langle c,x,y\mid c\text{ central},\ x^3=c,
       y^4=c^{-1},\ xy=c^\ell\rangle.
\]
Eliminate $y=x^{-1}c^\ell$. The group becomes abelian with relations $3x-c=0$, $4x-(1+4\ell)c=0$; these are the rows of $R_\ell$. Eliminating $c=3x$ leaves the cyclic relation $(1-12\ell)x=0$. Consequently this group is $\mathbb Z/|p|\mathbb Z$, and in particular it is trivial when $p=\pm1$. This reproduces the additional geometric implication used in the corollary from the cap presentation; the transgression proof itself required only C4, not this elimination. Conversely, the isomorphism of $d_2^{0,1}$ already forces $|p|=1$, so the added simple-connectivity condition is not needed for that direction.

**P046a — Identification of the residual group (CHARGED; accepted after delta review).** Retain as C4 inputs the actual presentation isomorphism $\pi_1(O)\to G_O$ and the onto cap map $G_M\to\bar\Lambda$ with its stated kernel. Since $O,N,M$ are path connected, van Kampen identifies $\pi_1(X_\ell)$ with the pushout $G_O*_{G_M}\bar\Lambda$. As the second map is onto, this pushout is the quotient of $G_O$ by the normal closure of the image of its kernel: the universal properties agree, because a homomorphism out of either object is exactly a homomorphism out of $G_O$ killing that image. The killed elements are the collapsing fibre subgroup and $t_{\ell\widehat\gamma}g_0$. The calculation P046 reduces this to the specified presentation
\[
 G_p=\langle c,x,y\mid c\text{ central},\ x^3=c,\
 y^4=c^{-1},\ xy=c^\ell\rangle.
\]
The resulting isomorphism $\Omega_\ell:\pi_1(X_\ell)\to G_p$ sends the surviving translation to $c$ and the two finite meridians to $x,y$. This statement requires the full C4 presentation and kernel inputs; an onto integer-charge detector cannot replace them.

Define $\psi:G_p\to\mathbb Z/p\mathbb Z$ additively by
$\psi(x)=1$, $\psi(c)=3$, $\psi(y)=3\ell-1$. The defining relations map to zero, since $4(3\ell-1)+3=p$. Conversely send $[1]$ to $x$; P046 gives $x^p=1$, so this map is defined. The two maps are inverse on the generators, using $c=x^3,y=x^{3\ell-1}$. Thus $\psi\Omega_\ell$ is the actual cyclic quotient identification. Separately $\det R_\ell=-p$ proves the determinant/unit criterion; the normalized first differential proves the same criterion for transfer.

**P047 — What the paper leaves implicit.** The sentence “the Leray spectral sequence is multiplicative and $d_2$ is a derivation” in Proposition 4.9 is a standard theorem used without construction or comparison to the chosen resolution sequence. P029–P033 provide the needed construction and comparison in the restricted degrees. Proposition 4.8 similarly identifies its annular obstruction with $d_2$ without giving the two-extension comparison; P023–P027 supply it. The pairing-compatible identification of column two in the ledger must use a single orientation, as P012–P013 make explicit. The zero product also needs $F_5=0$ or another proof that it is globally zero; P004 and P039 supply this condition. With the local specialization inputs C2–C3, these are omitted textbook steps, not a remaining indeterminacy in (p') or (p''). The local specialization inputs themselves are not consequences of multiplicativity and are not discharged by this document.

**P048 — Route (i): sufficient general theorems (FREE).** For the maps and coefficient hypotheses in P029, the required product theorem is precisely the $E_2$ pairing and identity (9); no later-page product or multiplicative abutment is required. The other theorem is the sheaf-cohomological two-open clutching formula P026, with its one sign compared to (7). Together with coefficient-pairing naturality P013, these are general theorems proved in this text. Calling the first obstruction an Euler class does not replace its clutching comparison.

**P048a — Application of route (i) (CHARGED).** With the independent marked ledger, only the two degree pairs $(1,2)$ and $(2,3)$ are consumed. P035–P041 evaluate all three differentials. These are the smallest product assertions needed by this proof for the actual center.

**P049 — Route (ii): general comparison to be supplied for that alternative (FREE specification).** For $X=O\cup N$, $M=O\cap N$, the cochain Mayer–Vietoris triangle is
\[
 C^*(X)\longrightarrow C^*(O)\oplus C^*(N)
 \xrightarrow{r_O-r_N}C^*(M)\longrightarrow C^*(X)[1],
\]
interpreted through small cochains or sheaf resolutions. The precise additional filtered statement is this: for any bounded below sheaf complex $K$ and a two-open cover of its base, derived global sections are naturally identified with the homotopy fibre of the difference map on the pieces; these identifications commute with $\tau_{\leq b}K\to\tau_{\leq b+1}K$ and their connecting maps. Under that identification, the edge obstruction is the canonical two-extension (7). This describes the theorem required by the alternative route; a complete construction of that filtered cone comparison is not claimed here. P026–P027 prove only the smaller degree-one evaluation needed in the chosen proof.

**P049a — The direct cone calculation still required (CHARGED, unperformed alternative).** Taking $K=Rf_*\mathbb Z$ for the center would require integral cochain models for $O,N,M$, their actual restriction maps, and the cap specializations through degree four. One would then have to cancel specified acyclic summands in their filtered cone and obtain the three primitive lower entries $p,p,p$. Unfiltered total-cohomology vanishing proves neither those entries nor their signed geometric coordinates. No such calculation is supplied. P035 uses the two-open computation only in degree one, and P040–P041 supply the other two entries by products.

**P050 — Circle Gysin theorem (FREE specification, not used).** For an oriented circle bundle $E\to Y$ over a paracompact CW base, the integral Gysin exact sequence has the form
\[
 \cdots\longrightarrow H^{k-2}(Y)\xrightarrow{\ \smile e\ }H^k(Y)
 \longrightarrow H^k(E)\longrightarrow H^{k-1}(Y)
 \xrightarrow{\ \smile e\ }H^{k+1}(Y)\longrightarrow\cdots,
\]
where $e\in H^2(Y;\mathbb Z)$ is the Euler class with the chosen orientation. This standard theorem is an alternative specification, not an invoked step of the proof above.

**P050a — Additional geometric obligations for a Gysin route (CHARGED, unperformed alternative).** The primitive $\gamma$-quotient of this construction is a Seifert circle space with finite exceptional orbits. The actual map has four-torus fibres and a singular cusp. An application would require constructing a genuine oriented circle bundle, or proving an integral orbifold or constructible analogue with its precise local indices, then comparing its filtration and primitive classes with those of $f$. The number $e=\ell-1/12$ alone gives neither the admissible integral source lattices nor the higher transgressions. No Gysin computation of this center is asserted here.

**P051 — Route (iii): the extension-class theorem (FREE).** For a bounded below sheaf complex $K$, P023–P025 identify $d_2^{0,b}$ with evaluation of its canonical two-extension class $\kappa_b(K)$. One can compute these classes independently, or use a compatible product as in P029. A list of cohomology sheaves does not in general determine the canonical two-extension between adjacent degrees; that class is additional derived information. Naturality transports its value along a specified map of complexes, but does not compute an unspecified class.

**P051a — The class for this center (CHARGED).** Here the phrase “the local system's extension class” must mean $\kappa_b(Rf_*\mathbb Z)$ for the actual map and its extension across the caps. Regular monodromy alone does not determine it. P026 and P035–P037 evaluate the first class; P031b identifies the product model with this same derived object; P040–P041 evaluate the other two. This uses additive transgression machinery and two bilinear identities.

**P052 — Exact unresolved mathematical inputs.** The forward proof P023–P046 has no uncomputed transgression once C1–C4 and the preceding local specialization results are supplied. It does not establish C2's integral image table or C3's marked collapse/retraction theorem from their geometric definitions. A construction lacking either input has no established primitive source coordinates (4), and the conclusions must then be read conditionally. The retained geometric obligations and the general results proved here are therefore distinct: one must supply the actual finite specialization maps and their integral images, and the actual cusp specialization with its nearby-fibre compatibility; P017–P022 then assemble the ledger, and P023–P033 prove the general clutching and restricted product comparisons under P009a. None of these may be replaced by total-cohomology vanishing when the intended conclusion is the forward vanishing in P045.

## Receipt R001 — exact conclusion outside the continuous proof

This paragraph records existing formal notation solely to delimit the intended conclusion; it is not a formal proof or an additional mathematical hypothesis. Put $D=$ `Center.Native.toricCuspCap`. The intended receipt is a family $C_\ell:D.\mathrm{Packaging}\,\ell$, using the literal page and differential in Center/Native/LerayPage.lean. Its source coordinates send $a_1,a_2,a_3$ to $1$, and its target coordinates send $t_0,t_1,t_2$ to $1$, through the stated Leray identifications and the single orientation in P037. In addition one proves
\[
 C_\ell.\mathrm{target}(i)\Bigl(
 D.\mathrm{lowerD}_2(\ell,i)
 ((C_\ell.\mathrm{source}(i))^{-1}(n))\Bigr)
 =(12\ell-1)n
 \qquad(i\in\{0,1,2\},\ n\in\mathbb Z).
\]
The exact existing declaration is `lowerD₂`; `Packaging` alone does not assert this equation, and arbitrary independently signed coordinates need not satisfy it. Together with $E_2^{1,0}=0$ and the absence of columns above two, this gives zero constant-sheaf cohomology in degrees $1,2,3$ for $p=\pm1$. The existing groups are `CategoryTheory.Sheaf.H.{0} (D.Coefficients ℓ) n`. Every assertion is conditional on C1–C4 for the actual projection.

This is a forward input toward `Center.Native.ClosedCenter.HomologyReceipts`. It does not by itself supply homology in degrees two through five or the top-dimensional orientation class. Those conclusions require the separate manifold, finiteness, universal-coefficient, and duality arguments. The two existing interfaces are checked in Center/Native/LerayPage.lean:75–119 and Center/Native/ClosedCenter.lean:86–96. No implementation or compiler verification is claimed.

## Fixed-cut prerequisites — 2026-11-09T07:56:56+01:00

**P012b — The open/closed sequence and the top exact window (FREE; R13-F0/F1).** For an open inclusion k:W→X and its closed complement i:C→X, the extension counit and closed restriction unit give 0→k_!k⁻¹F→F→i_*i⁻¹F→0. On W its stalk sequence is 0→Fₓ→Fₓ→0 and on C it is 0→0→Fₓ→Fₓ→0. These actual maps, not merely isomorphic abstract stalk groups, construct the sequence and its coefficient functoriality. A closed cell inclusion is closed with finite fibres and Hausdorff source. Its pushforward is exact and preserves its sheaf cohomology, naturally in the sheaf. Extension through a closed cell agrees with extension of its interior into the ambient space. For a short exact sequence S, the connecting map in degree n sends an Ext class x to x composed with the extension class of S, with degree n+1. If H²(S₃)=0, exactness gives H²(S₁)/im(δ₁)≅H²(S₂), sending [z] to the image of z under the first arrow. A morphism of short exact sequences commutes with δ and with this quotient equivalence.

**P012c — Oriented interval, circle and disc coefficients (FREE; R13-F2a/F2b).** Use [0,1] for the interval and the closed barycentric triangle for the disc; its perimeter is a circle, oriented by the cyclic order of the three vertices. These are concrete metrizable locally contractible spaces. The interval and disc are contractible. For an arbitrary abelian group M, the boundary sequence of the interval has global restriction m↦(m,m). Positive cohomology of the constant interval sheaf and of the endpoint sheaf vanishes, so the interior extension has H¹=M²/diag(M), with coordinate (a,b)↦b−a, and vanishes in all other degrees. Remove the three vertices of the circle. The resulting exact sequence is 0→⨁ₑ(aₑ)_*(I°→I)_!M→M_C→M_V→0. The left term has H¹=M³ by the interval endpoint-difference coordinates, and the finite vertex sheaf has no positive cohomology. Its connecting map sends vertex values v to e↦v(e+1)−v(e). Summing the three edge coordinates gives H¹(C,M)=M³/{cyclic differences}≅M; the kernel gives H⁰(C,M)=M and the exact sequence gives zero in higher degrees. The disc boundary sequence then gives an equivalence from this H¹ to the interior extension's H² and vanishing in other degrees. Define the disc coefficient class by this connecting map, with the circle coordinate fixed by the directed boundary.

For an oriented open arc in the circle, the extension counit sends its endpoint-difference coordinate to the circle coordinate with sign +1 in the agreeing direction and −1 in the opposite direction. Represent the interval class by endpoint values (a,b). In the vertex-removal sequence its positive arc transfer is the corresponding edge coordinate b−a, and the circle coordinate is the sum of edge coordinates. Reversal t↦1−t exchanges the endpoints and gives −(b−a). Cyclic differences sum to zero for every abelian M. This argument is coefficient-natural for every abelian M. Finite coproducts of the cell sheaves are biproducts, and cohomology is additive, so the two face and three edge coordinates are M² and M³.

P012c amendment 2026-11-09T12:33:11+01:00: adopt the landed part-A vertex-removal proof as the textbook proof (Fable part A §5/§6.1). The oriented coordinates and all statements are unchanged; no new Lean proof is required.

**P012d — Three-point cut and compatible cap contraction (FREE; R13-F3a/F3b).** Three distinct points on a round sphere cannot be collinear. Their affine plane cuts a positive-radius circle. The complementary closed caps are discs. Parametrize their boundary circle through the three points in cyclic order; extend the boundary parametrizations radially to closed triangular discs. The first cap uses the reversed boundary direction and the second the positive direction. The three closed intervals between consecutive vertices cover the seam and have disjoint interiors. Their vertices are exactly the deleted points. Transport by the specified sphere homeomorphism gives the cut on X, including its closed embeddings, covering and intersection equations and open face interiors.

P012d parametrisation note 2026-11-09T12:33:11+01:00: the landed construction radially projects the boundary of the two triangular pyramids onto the sphere. It produces the same plane-section circle and the same two caps, and radially extends their perimeter parametrisations. This supplies the stated cut; the earlier memo’s stereographic-projection description is superseded (Fable part B §5).

Each closed cap minus its three vertices contracts radially to its centre. At positive contraction time a boundary point moves into the interior, so the contraction avoids every removed vertex. Lift the contraction in the principal cover through the lift of the centre selected by its face path. This gives a section over the whole cap minus the vertices, and compatible face and arc trivializations. The crossing of an arc goes radially from centre 0 to its midpoint, then radially to centre 1. Its loop closes with the two face paths. Define gₑ by requiring the lifted loop from the marked basepoint to end at gₑ⁻¹ times that basepoint. Uniqueness and equivariance of lifts then give the same inverse-label transition between the cap sections along the arc.

**P012e — Two-sheet van Kampen cover and changes of face paths (FREE; R13-F3b/F3c).** Amendment 2026-11-09T12:33:11+01:00. For j=0,1 let Σⱼ be U with the centre-to-vertex tripod of cap j removed; in that cap the removed points are exactly those whose smallest barycentric coordinate is not unique. The two sheets are open and cover U. On each kite in cap j, push its unique smallest coordinate λₘ to (1−t)λₘ and distribute tλₘ/2 to each other coordinate, reaching the opposite seam edge; then contract the other cap to its centre. These homotopies glue along the seam, avoid the deleted vertices, and contract Σⱼ. Every overlap component is joined within the overlap to an arc midpoint. The switch loops there, conjugated to the chosen base point, are path₀·crossing e·(crossing 0)⁻¹·path₀⁻¹. Van Kampen for two simply connected opens therefore gives cutBasedLoop_generates. This is the landed two-sheet proof (Fable part B §6.1).

Choose the path to centre 1 as the path to centre 0 followed by crossing 0. Then g₀=1. The two nontrivial switch loops of the preceding two-sheet cover generate the fundamental group. Every deck element is the endpoint of a lifted based loop, since the total space is path connected. Thus the labels generate G. For arbitrary face paths, let hᵢ carry the old lifted endpoint to the new endpoint. Crossing-lift uniqueness gives g′ₑ=h₁gₑh₀⁻¹. Multiplication of face coordinate zᵢ by hᵢ and edge coordinate aₑ by h₀ intertwines the two differentials. The resulting quotient equivalence preserves the transport sum in coinvariants. It transfers bijectivity from the tree paths to arbitrary paths, without assuming an identity-labelled edge for arbitrary paths.

P012e retirement note 2026-11-09T12:33:11+01:00: the eleven theta-retraction outputs of R13-F3b have no ledger consumer and are retired under ruling (g). They remain landed in ThreePunctureCutCover.lean, to move verbatim to Unused/ at the next hygiene seat, never deleted. The cap contractions, cutGlue, sheets and generation theorem remain active.

**P012f — Actual face and edge sheaves (FREE; R13-F4a).** Put W=X∖C, F=j_!L, A=k_!k⁻¹F and E=i_*i⁻¹F. At each puncture F has zero stalk. The extension counit from the three open arcs onto i⁻¹F is therefore an isomorphism: it is the identity on an arc and 0→0 at a puncture. The cap and arc markings identify A and E with the finite sums of the closed-cell pushforwards of their interior extensions. The quotient arrow F→E is the closed restriction unit followed by this identification. There is no invariant skyscraper term at a puncture. The stalk sequences are 0→M→M→0 on a face, 0→0→M→M→0 on an arc, and zero throughout at a puncture. All identifications commute with equivariant coefficient homomorphisms.

**P012g — Closed-disc diagrams and the signed differential (FREE; R13-F4b/F5a).** For each cap Dᵢ, restrict F to that closed cap. The cap-minus-vertices trivialization and the inclusion of its extension by zero into the constant M-sheaf define F→kᵢ*M_Dᵢ. On the face subobject this kills the other face and is its canonical map on face i; on the quotient it gives E→i_*M_C. These are a morphism from 0→A→F→E→0 to the pushed-forward disc boundary sequence 0→Aᵢ→kᵢ*M_Dᵢ→i_*M_C→0. The squares commute on face and arc stalks and at the zero vertex stalks, hence as sheaf morphisms.

Naturality of the connecting map computes each face component using the lower disc sequence. Orient an arc in the direction of the second cap's boundary and mark its coefficient m from the first cap. The oriented-arc equation gives −m in the first component. In the second marking the crossing-lift convention changes the coefficient to gₑm, and the boundary direction is positive. Thus its column is (−m,gₑm). Exactness now gives κ:M²/im(d)≅H²(X,F), κ([z])=u(eFace⁻¹z). The class extended from the oriented disc boundary is u(eFace⁻¹(singleᵢm)), so κ⁻¹ sends that geometrically defined class to [singleᵢm]. Naturality follows from the same diagrams; no supported restriction to an unspecified small rectangle is used.

**P013b — One sign on the fixed common family (FREE and its CHARGED substitution; R13-F6/N11a).** If α:H≅ℤ and e:ℤ≅H, then α(e(1)) is a unit u=±1. The unique unit ε with εu=1 is u. Multiplication by ε commutes with every additive coefficient map. A bilinear product with exactly one top-degree input acquires ε on both sides, so the four mixed coefficients 24,12,−2,2 are unchanged by a common sign change. The inverse target generators acquire the same ε because ε²=1. In the native application e is the actual sphere Mayer–Vietoris primitive transported through the degree-zero unit, the terminal/global comparison and the restriction-unit coordinate. This sphere theorem is an explicit predecessor. The raw comparison sends a raw disc class to its raw coinvariant; the signed comparison sends it to ε times that coinvariant, or sends the reoriented disc class to the raw coinvariant. Uniqueness concerns this fixed cut and its fixed paths.
