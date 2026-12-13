Model: Codex (GPT-6). Reasoning effort: xhigh.

# Amendment 2026-10-29 (N46 retired under ruling (g) — memo A07)

**AUTHOR CANDIDATE; independent Stage-2/5 review and re-freeze required.** Full retirement of N46 is the coordinator decision adopting memo A07 rank 1. The edits are the O6 scope cell, P027 after (30), the P028b handoff, and H7’s status cell only. H7’s hypotheses, N39 exactness, N45’s free marking, and every other mathematical paragraph are unchanged. No basis, sign, charge, form, cusp, marking, or native object changes. The archived statement is true; the source move belongs to the subsequent K6 Stage-6 packet. Baseline textbook SHA-256: `297b5d7500f5d3c955c8ae189288e34a875f7f14936b79d0960fea0b23436936`.

---

Historical acceptance/amendment headers follow; this amendment governs current scope.

Model: Codex (GPT-6). Reasoning effort: xhigh.

# K6 — accepted canonical ordinary mathematical proof

2026-10-21. **Accepted with all seven listed corrections incorporated.** The independent Stage 2 review's verdict is **ACCEPT WITH LISTED CORRECTIONS**.

Reviewed draft: [LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_TEXTBOOK_DRAFT.md](~/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_TEXTBOOK_DRAFT.md), SHA-256 `afe919872405bdc3779ca45045b0d746b385c74d64f2e8fd88d35a2c37cf4cbe`.

Independent review: [LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_TEXTBOOK_REVIEW.md](~/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_GRAPH_NORMALIZATION_TEXTBOOK_REVIEW.md), SHA-256 `336470b555f39d9711ede1d4d85a363817e55f3643683ee3e41779a91894d61d`.

Corrections incorporated, numbered as in that review:

1. Added the exact paper section, conditional O1–O6 receipt, downstream consumers, and existing closed-center target, explicitly outside the proof (P002a).
2. Proved the annihilator factorization and dimension formula and restored the exact direct-complement/rank hypothesis for dual transversality (P007–P007b).
3. Fixed finite rank, separation, countability, set-sized data and compact-transporter proper discontinuity; supplied finite shrinking, effective quotient coordinates, quotient separation/countability, deleted-point avoidance, the covering prerequisites, and separation/countability of the universal cover (P001, P023–P024b).
4. Restricted graph-coordinate pullback to its actual chart domains, retaining global plane/annihilator pullback and distinguishing descent from finite-point extension (P026–P026b).
5. Explicitly complexified the native carriers, fixed the admissible marked datum with the shifted function, and named the exact C3 function, covariance, extension and base suppliers (P028–P028b).
6. Corrected the principal-cover location and distinguished the quotient base from the regular open of the compactified base through the existing homeomorphism and composite-map identity (P028c).
7. Replaced the broken repository-relative assumptions link by the synchronized H1–H7/N1–N2 register included in this canonical document (P029–P029a).

**Rejected corrections: none.** Original paragraph labels P001–P030 and equation labels (1)–(32) are retained. Added paragraph labels are P002a, P007a–P007b, P023a–P023d, P024a–P024b, P026a–P026b, P028a–P028c and P029a. References to a paragraph range include its added subparagraphs.

The draft and review remain unchanged. This header supersedes the draft's pending-review status and freezes ordinary mathematics only. It does not assert Lean formalization, a complete native closed-center atlas, the stronger marked smooth comparison, or acceptance of the subsequent decomposition.

# Holomorphic graph normalization, annihilators, and real period domains

**P001 — Conventions and scope.** Vectors are columns, covectors are written as rows, and products of maps apply the rightmost map first. Annihilation uses the complex-bilinear evaluation pairing; it never inserts complex conjugation. A real period plane is the negative eigenspace of its complex structure. **Additional conventions fixed here:** Hermitian forms are linear in their first argument, with $h_Q(v,w)=iQ(v,\bar w)$; signature lists positive then negative dimensions. The dual of a real nondegenerate alternating matrix $K$, with a specified real scale $\kappa\ne0$, means $-\kappa K^{-1}$. For the covers, the loop product $\alpha\beta$ traverses $\alpha$ first and then $\beta$; the corresponding left deck action prepends a loop to a path class. These choices are explicit because changing a form sign changes the signature dictionary, and changing loop multiplication changes the deck identification. All mathematical results through P027, including added subparagraphs, are FREE. P002a is expository. P028–P028c give the native substitution and comparison with the frozen basis and form signs. All vector spaces and bundles have finite rank. Complex manifolds are finite-dimensional, Hausdorff and second countable; Riemann surfaces are also connected. All groups, spaces and indexing collections are sets. Proper discontinuity of a discrete-group action means that $\{g\in G:gK\cap L\ne\varnothing\}$ is finite for every pair of compact subsets $K,L$. This condition allows finite stabilizers. The negative eigenspace means the $-i$-eigenspace. The acceptance header freezes ordinary mathematics only; no Lean formalization is claimed.

**P002 — Inputs, outputs, and predecessor.** The inputs are a complex manifold $S$, a fixed splitting $E=U\oplus W$, a holomorphic subbundle transverse to the indicated complement, a perfect dual pairing when a second carrier is used, and any specified invertible action. Real and symplectic conclusions additionally require the real structure and alternating form explicitly stated below. The outputs, numbered for subsequent references, are:

| Output | Statement | Paragraphs |
|---|---|---|
| O1 | Unique holomorphic normalized graph and inverse | P003–P006 |
| O2 | Annihilator conversion, dual transversality, and covariance | P004, P007–P008 |
| O3 | Block naturality, its exact domain, and action coherence | P009–P012 |
| O4 | Isotropic equations and the Lagrangian locus for a supplied form | P013–P014 |
| O5 | Real transversality, complex structure, determinant and signature dictionaries | P015–P022 |
| O6 | Orbifold, regular principal, and universal covers, with restriction, pullback, descent, and the free peripheral marking; the generic presentation is an archived record | P023–P027 |

The predecessor is **LIB_HOLOMORPHIC_TORUS_FAMILIES**, C2 P003–P007 (negative eigenspaces, graph charts, quotient matrices, and frame changes). Their needed linear and holomorphic arguments are reproduced here. No other K-packet is assumed. Neither a period existence theorem nor a filling theorem is an input to O1–O6. P028–P028c identify separately the native data and comparison to which these results apply.

**P002a — Application scope and exact receipt [expository, outside the proof].** This packet supplies the graph-coordinate, duality, signature, and covering adapters for the native period datum. In `~/S6-three-steps-V8.tex` it contributes to “Structure and declared dependencies,” specifically “The two layers of the center,” Definition “Holomorphic center realization,” and “The analytic import,” Interface “Analytic Center Realization,” clauses (i)–(ii) (source lines 326–352; labels `def:holomorphic-center` and `int:analytic-center`). Its direct mathematical receipt is O1–O6 under their displayed hypotheses, together with the conditional native substitution P028–P028c. The downstream algebra consumers are **CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY (K7)**, its period-convention outputs in synthesis section 6, and **CENTER_NATIVE_SELECTED_ROUND_TRIP (K9)**, its selected graph inverse; neither is an input to this proof.

The eventual existing closed-center Lean receipt is `Center.Native.AnalyticRealization Center.Native.closedCenter`. Its fields are a `ChartedSpace (EuclideanSpace ℂ (Fin 3)) (closedCenter.Space 0)` and, for that charted space, `IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (closedCenter.Space 0)`. The structure is defined in `Center/Native/ClosedCenter.lean:110` and the native carrier in `Center/Native/ClosedCenterData.lean:25`. K6 proves only the stated adapters; C3–C6 supply the period existence, local complex constructions, fillings, and assembly needed for that receipt. No complete native `PeriodPlane` or K6 graph-normalization declaration was found in the inspected tree. The paper's stronger marked smooth comparison is subject to the binding C6 P032 correction to a homeomorphism. This packet asserts neither that stronger comparison nor an atlas from graph normalization alone. These formal names specify the destination of the mathematical result; they are not inputs to its proof.

## Normalization and duality

**P003 — The normalized objects [FREE definition].** Allow $\dim_{\mathbb C}U=m$ and $\dim_{\mathbb C}W=r$, with fixed bases; equality of the dimensions is needed only from P013 onward. For $Z\in\operatorname{Hom}_{\mathbb C}(U,W)$, put
\[
 \Pi_Z=[Z,I_W]:E\longrightarrow W,\qquad
 G_Z=\binom{I_U}{-Z}:U\longrightarrow E,
\]
\[
 P_Z=\operatorname{im}G_Z=\ker\Pi_Z,
 \qquad L_Z=\operatorname{im}(\Pi_Z^*:W^*\longrightarrow E^*).
 \tag{1}
\]
For $(u,w)\in U\oplus W$, $Zu+w=0\iff w=-Zu$; hence $P_Z=\ker\Pi_Z=\operatorname{graph}(-Z)=\operatorname{im}G_Z$. Projection to $u$ has inverse $u\mapsto(u,-Zu)$. Thus $P_Z$ has rank $m$, whereas $L_Z$ has rank $r$. In rows, $L_Z=\{(\eta Z,\eta):\eta\in W^*\}$. The relevant complements are $W\subset E$ for $P_Z$, and $U^*\subset E^*=U^*\oplus W^*$ for $L_Z$. The restriction maps $P_Z\to U$ and $L_Z\to W^*$ are isomorphisms.

**P004 — Normalized graph theorem [FREE].** The following three data are equivalent, by mutually inverse constructions:

1. A holomorphic map $Z:S\to\operatorname{Hom}_{\mathbb C}(U,W)$.
2. A holomorphic rank-$m$ subbundle $P\subset S\times E$ with $P_s\cap W=0$.
3. A holomorphic rank-$r$ subbundle $L\subset S\times E^*$ whose restriction to $W$ is an isomorphism $L_s\to W^*$.

For (2), projection $P\to S\times U$ is a fibrewise isomorphism. In a local holomorphic frame its matrix has nonzero determinant, so its inverse is holomorphic, by the adjugate formula. If this inverse is $u\mapsto(u,A_su)$, set $Z_s=-A_s$. Equivalently, a local column frame $\binom{C}{D}$ gives $Z=-DC^{-1}$. This description is independent of the frame and hence global.

For (3), a local row frame $[B_1,B_2]$ has $B_2$ invertible and normalizes to
\[
 B_2^{-1}[B_1,B_2]=[B_2^{-1}B_1,I].                 \tag{2}
\]
If $[Z,I]$ and $[Z',I]$ have the same row span, there is an invertible left factor $H$ between them. Comparing their final blocks gives $H=I$, and then $Z=Z'$. Thus the local matrices glue. Conversely (1) supplies holomorphic frames of the required ranks and complements. The equation $Zx+y=0$ identifies the two constructions. This proves existence and uniqueness globally without any simple-connectedness assumption. It also covers zero-dimensional summands.

**P005 — Normalizing a quotient map [FREE].** Suppose $\Pi_s:E\to F$ is a holomorphic family of surjections onto a fixed $r$-dimensional space. If $\Pi_s|_W$ is invertible, its normalized form is
\[
 (\Pi_s|_W)^{-1}\Pi_s=[Z_s,I_W],\qquad
 Z_s=(\Pi_s|_W)^{-1}\Pi_s|_U.                       \tag{3}
\]
The hypothesis is equivalent to $\ker\Pi_s\cap W=0$: both $W$ and $F$ have dimension $r$. Multiplying $\Pi_s$ on the left by any holomorphic invertible quotient-frame change leaves (3) unchanged. More generally, two surjections with the same kernel differ by a unique isomorphism of their targets, since each identifies $E/P_s$ with its target. In normalized coordinates that isomorphism is the identity. Thus the normalization belongs to the plane and chosen splitting, not to a quotient frame.

**P006 — Holomorphic and relative scope [FREE].** Every formula above is multiplication and inversion on a nonzero-determinant locus. It therefore commutes with holomorphic pullback of the base and restricts across all open subsets. The same argument works for a fixed holomorphic bundle splitting $\mathcal E=\mathcal U\oplus\mathcal W$: the normalized object is a holomorphic bundle map $Z:\mathcal U\to\mathcal W$; numerical matrices require frames of those summands. Transversality is open but need not hold everywhere. For example, the tautological line on $\mathbb P^1$ cannot lie in a single graph chart: it takes the value of the excluded complement. None of the conclusions supplies an unassumed global transverse complement.

**P007 — Annihilators and double annihilation [FREE].** For any subspace $P\subset E$, write
\[
 \operatorname{Ann}(P)=\{\lambda\in E^*: \lambda|_P=0\}.
\]
For a surjection $\Pi:E\to F$, a functional $\phi\circ\Pi$ vanishes on $\ker\Pi$. Conversely, if $\lambda$ vanishes there, define $\phi(\Pi x)=\lambda(x)$. This is well-defined because two preimages differ by an element of $\ker\Pi$, and it is the unique functional with $\lambda=\phi\circ\Pi$. Hence $\operatorname{Ann}(\ker\Pi)=\operatorname{im}\Pi^*$. Extending a basis of $P$ to one of $E$ shows $\dim\operatorname{Ann}(P)=\dim E-\dim P$. Evaluation embeds $P$ in its double annihilator, and this dimension formula makes the embedding an equality. For (1), this gives
\[
 \operatorname{Ann}(P_Z)=L_Z,\qquad
 \operatorname{Ann}(L_Z)=P_Z.                       \tag{4}
\]

**P007a — The exact dual transversality condition [FREE].** For arbitrary $P\subset E=U\oplus W$, restriction $\operatorname{Ann}(P)\to W^*$ is an isomorphism exactly when $E=P\oplus W$. Its kernel is $\operatorname{Ann}(P+W)$, so injectivity is equivalent to $P+W=E$. Surjectivity is equivalent to $P\cap W=0$: a functional on $W$ extends to a functional vanishing on $P$ precisely when it vanishes on $P\cap W$, as is seen by defining it first on $P+W$ and then extending a basis. If all functionals on $W$ vanish on $P\cap W$, that intersection is zero, again by extending a basis. In particular, when $\dim P=m=\dim U$, the condition $P\cap W=0$ implies $P+W=E$, since
\[
 \dim(P+W)=\dim P+\dim W-\dim(P\cap W)=m+r=\dim E.
\]
It is therefore equivalent to the asserted restriction isomorphism. This is the condition used for the rank-$m$ subbundles of P004; the intersection condition alone does not suffice for arbitrary rank.

**P007b — Holomorphic annihilators and a supplied pairing [FREE].** Locally every holomorphic subbundle admits a constant transverse complement after shrinking: choose one at a point and keep a nonzero frame minor nonzero nearby. Formula (4) in that local graph chart proves that annihilation is holomorphic, without a global chart. If a second vector space $F$ is supplied with a perfect pairing $b:F\times E\to\mathbb C$, use the specified isomorphism $F\to E^*,\ f\mapsto b(f,-)$ to transport these statements. Perfection is essential; a zero pairing would make every annihilator equal to all of $F$.

**P008 — Covariance and its direction [FREE].** If $A:E\to E$ is invertible, then
\[
 \operatorname{Ann}(AP)=\operatorname{Ann}(P)A^{-1}
                       =A^{-\mathsf t}\operatorname{Ann}(P), \tag{5}
\]
where the middle expression uses rows and the last uses covector columns. Indeed $\lambda(AP)=0$ exactly when $\lambda A\in\operatorname{Ann}(P)$. In a paired carrier $F$, this is the unique action preserving $b(Tf,Ax)=b(f,x)$. Therefore $A_gP_s=P_{gs}$ is equivalent to $T_gL_s=L_{gs}$ with $T_g=A_g^{-\mathsf t}$. Parallel transport on the dual has this inverse transpose. Pullback by the map with matrix $A_g$ is instead $A_g^{\mathsf t}$.

## Block naturality and actions

**P009 — Change of ambient columns [FREE].** Let $M:U'\oplus W'\to U\oplus W$ be invertible, with corresponding summand dimensions equal, and write
\[
 M=\begin{pmatrix}a&b\\c&d\end{pmatrix},\quad
 H_M(Z)=Zb+d.
\]
The transformed row plane is $L_ZM$ and its annihilator is $M^{-1}P_Z$. They lie in the specified primed graph charts exactly when $H_M(Z)$ is invertible. On that open locus their unique coordinate is
\[
 F_M(Z)=(Zb+d)^{-1}(Za+c),\qquad
 [Z,I]M=H_M(Z)[F_M(Z),I].                           \tag{6}
\]
Proof: multiply the blocks and apply P004–P005. In particular (6) describes a change of column coordinates, or an inverse image of a kernel plane. The coordinate of the *active image* $AP_Z$ is $F_{A^{-1}}(Z)$. These two uses of an ambient matrix must not be interchanged.

**P010 — Coherence and chart boundaries [FREE].** Whenever the intermediate and final graph coordinates exist,
\[
 F_N(F_M(Z))=F_{MN}(Z),\qquad
 H_{MN}(Z)=H_M(Z)H_N(F_M(Z)).                       \tag{7}
\]
Multiply the two equalities (6) and compare the final blocks; uniqueness gives (7). Taking $N=M^{-1}$ gives inverse chart changes. For holomorphic matrix-valued $M$, these are holomorphic on their determinant domains. An arbitrary invertible $M$ need not preserve that domain: for $r=m=1$, $Z=0$ and $M=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ give $H_M(Z)=0$. Thus invertibility of the ambient change alone does not justify division in (6).

**P011 — Equivariant normalization [FREE].** Let a group $G$ act holomorphically on $S$, and let $A:G\to\mathrm{GL}(E)$ be a representation. Suppose $P_s=P_{Z_s}$ stays in the fixed chart. Then its equivariance is equivalent to
\[
 Z_{gs}=F_{A_g^{-1}}(Z_s).                          \tag{8}
\]
In the equivariant case all the denominators in (8) are invertible: the transformed kernel is the already transverse $P_{gs}$. Define
\[
 R_g(s)=H_{A_g^{-1}}(Z_s)^{-1}.
\]
The quotient-frame covariance and its coherence are
\[
 \Pi_{Z_{gs}}A_g=R_g(s)\Pi_{Z_s},\qquad
 R_{gh}(s)=R_g(hs)R_h(s).                           \tag{9}
\]
The first identity is (6), multiplied by $A_g$; the second follows by applying the first twice and cancelling the surjection $\Pi_{Z_s}$. Conversely (9) gives the equality of kernels and hence (8). No freeness of the base action is needed: at a fixed point it says precisely that the plane is stabilized. The proof also works for holomorphic cocycles $A_g(s)$ satisfying $A_{gh}(s)=A_g(hs)A_h(s)$, with those arguments inserted in the formulas.

**P012 — Reality and forms under a change [FREE].** For a real $M$, complex conjugation commutes with $M^{-1}$; thus real transversality is preserved whenever both graph coordinates exist. If $K$ is the matrix of a form on $E$, its matrix on $E'$ is $M^{\mathsf t}KM$. With that transported form, isotropy and the Hermitian signature are preserved by $M$. With a fixed form this conclusion requires that $M$ preserve it; an anti-symplectic real $M$ interchanges positive and negative dimensions. This is immediate from inserting $Mv,Mw$ in the bilinear and Hermitian pairings. A complex ambient change alone need not preserve the real structure.

## Alternating forms and real transversality

**P013 — The locus for an arbitrary alternating form [FREE].** From now on $m=r$. Let $K$ be an alternating matrix on $E$, and $B$ an independently specified alternating matrix on $E^*$, in the indicated dual bases. Write their blocks as
\[
 K=\begin{pmatrix}K_{11}&K_{12}\\-K_{12}^{\mathsf t}&K_{22}\end{pmatrix},\qquad
 B=\begin{pmatrix}B_{11}&B_{12}\\-B_{12}^{\mathsf t}&B_{22}\end{pmatrix}.
\]
The exact isotropic loci in the two graph charts are
\[
 \begin{split}
 P_Z\text{ isotropic for }K
 &\iff K_{11}-K_{12}Z+Z^{\mathsf t}K_{12}^{\mathsf t}
                +Z^{\mathsf t}K_{22}Z=0,\\
 L_Z\text{ isotropic for }B
 &\iff ZB_{11}Z^{\mathsf t}+ZB_{12}
                -B_{12}^{\mathsf t}Z^{\mathsf t}+B_{22}=0.
 \end{split}                                                     \tag{10}
\]
These follow by evaluating the forms on the full frames $G_Z$ and $\Pi_Z^{\mathsf t}$. Hence the loci are cut out by explicit polynomial equations. If the relevant form is nondegenerate, these rank-$r$ isotropic planes are Lagrangian: their orthogonal complements have dimension $r$, so inclusion is equality. For a degenerate alternating form (10) still states isotropy; the same Lagrangian conclusion is not asserted. Nor are the two equations equivalent for unrelated forms.

**P014 — Dual alternating forms [FREE].** Suppose $K$ is nondegenerate and $B=-\kappa K^{-1}$, for a nonzero scalar $\kappa$. Define $b_K:E\to E^*$ by $b_K(x)(y)=Q_K(x,y)$; its column matrix is $-K$. Then
\[
 b_K^{\mathsf t} B b_K=\kappa K.                   \tag{11}
\]
If $P$ is Lagrangian, $b_K(P)=\operatorname{Ann}(P)$, since the inclusion holds by isotropy and both dimensions equal $r$. Equation (11) then proves that its annihilator is Lagrangian for $B$. Conversely apply this implication to $B$, whose corresponding dual matrix is $-\kappa B^{-1}=K$, and use double annihilation. Thus the two loci in (10) agree for these precisely related forms. Equation (11) follows directly from $(-K)^{\mathsf t}=K$; it also records the scale, which must not be discarded.

**P015 — Four equivalent reality tests [FREE].** Suppose $E=E_{\mathbb R}\otimes\mathbb C$, with $U,W$ complexifications of real summands. Write $Z=X+iY$, with real $X,Y$. The following are equivalent:
\[
 P_Z\cap\bar P_Z=0;\quad L_Z\cap\bar L_Z=0;\quad
 \Pi_Z|_{E_{\mathbb R}}\text{ is a real isomorphism};\quad
 \det Y\ne0.                                      \tag{12}
\]
Indeed $G_Zx\in\bar P_Z$ exactly when $(Z-\bar Z)x=0$, and $G_Z$ is injective. Also
$L_Z\cap\bar L_Z=\operatorname{Ann}(P_Z+\bar P_Z)$, giving the dual equivalence. A real vector in the kernel of $\Pi_Z$ has $Yu=0$ and $w=-Xu$; rank equality proves the real-isomorphism equivalence. More generally, for any half-dimensional $P$, its intersection with $\bar P$ is conjugation-stable and, if nonzero, contains a nonzero real vector (take a nonzero real or imaginary part). This proves the same real-kernel test without a graph chart.

The inverse in (12) is explicitly
\[
 u=Y^{-1}\operatorname{Im}v,\qquad
 w=\operatorname{Re}v-XY^{-1}\operatorname{Im}v.     \tag{13}
\]
In particular graph transversality and real transversality are distinct: $Z=0$ satisfies P004 but fails (12) when $r>0$.

**P016 — Determinant order [FREE].** Use the input order $(u_1,\ldots,u_r,w_1,\ldots,w_r)$. With grouped output $(\operatorname{Re}v_1,\ldots,\operatorname{Re}v_r,\operatorname{Im}v_1,\ldots,\operatorname{Im}v_r)$, the real matrix is
\[
 \begin{pmatrix}X&I\\Y&0\end{pmatrix},\qquad
 \det\Pi_{\mathbb R}=(-1)^r\det Y.                 \tag{14}
\]
Interchanging the two column blocks proves the determinant formula. Interleaving the output as $(\operatorname{Re}v_1,\operatorname{Im}v_1,\ldots,\operatorname{Re}v_r,\operatorname{Im}v_r)$ adds $r(r-1)/2$ transpositions, so its determinant is
\[
 (-1)^{r(r+1)/2}\det Y.                            \tag{15}
\]
In rank two it is $-\det Y$. A sign read from one ordering cannot be substituted for the other without this permutation.

**P017 — Complex structure and eigenspaces [FREE].** Under (12) define
\[
 J=(\Pi_Z|_{E_{\mathbb R}})^{-1}i(\Pi_Z|_{E_{\mathbb R}}).
\]
Then $J^2=-I$. Multiplication by $i$ sends the real and imaginary output parts $(Xu+w,Yu)$ to $(-Yu,Xu+w)$; applying (13) gives its real block matrix
\[
 J=\begin{pmatrix}
 Y^{-1}X&Y^{-1}\\
 -Y-XY^{-1}X&-XY^{-1}
 \end{pmatrix}.                                   \tag{16}
\]
Its complexification acts by $-i$ on $P_Z$ and by $+i$ on $\bar P_Z$. One may check this in (16); alternatively $\Pi_ZJ=i\Pi_Z$ and its conjugate determine $J$ on the direct sum. These conditions also prove uniqueness. The row plane $L_Z\subset E_{\mathbb C}^*$ is the $+i$-eigenspace of the dual operator $J^*(\lambda)=\lambda\circ J$, since it consists of the forms factoring through the quotient by $P_Z$. Thus kernel vectors and holomorphic covectors have opposite eigenvalue labels, while (4) needs no conjugation. Smooth dependence follows from (13); holomorphic dependence of $J$ as a real matrix is neither needed nor asserted.

**P018 — Hermitian nondegeneracy and signature [FREE].** Let $Q$ be real, alternating and nondegenerate, and let $P\subset E_{\mathbb C}$ be Lagrangian. On $P$, $h_P(v,w)=iQ(v,\bar w)$ is Hermitian because alternation and reality give $\overline{h_P(w,v)}=h_P(v,w)$. Its radical is
\[
 \operatorname{rad}h_P=P\cap(\bar P)^{\perp_Q}
                     =P\cap\bar P.                \tag{17}
\]
Thus real transversality is exactly Hermitian nondegeneracy. In the graph frame its matrix is
\[
 H_P=iG_Z^{\mathsf t}K\bar G_Z.                    \tag{18}
\]
For the dual form $B=-\kappa K^{-1}$, $\kappa\in\mathbb R\setminus\{0\}$, the row matrix is
\[
 H_L=i\Pi_Z B\bar\Pi_Z^{\mathsf t},\qquad
 h_L(b_Kv,b_Kw)=\kappa h_P(v,w).                    \tag{19}
\]
This follows from the real matrix identity (11). Consequently their signatures agree for $\kappa>0$ and are reversed for $\kappa<0$.

For completeness, inertia is well-defined without choosing an eigenbasis: if a Hermitian form is nonzero, polarization supplies $v$ with $h(v,v)\ne0$, and splitting off that line by orthogonal projection diagonalizes the form inductively, leaving only its radical. Rescaling nonzero diagonal entries makes them $+1$ or $-1$. The maximal dimensions of positive and negative definite subspaces are the counts of those signs: a positive subspace of larger dimension would intersect the nonpositive coordinate subspace. This proves invariance under every invertible change of frame. In a continuous family of nondegenerate forms these counts are locally constant: positive and negative definiteness on the two fixed subspaces persists by compactness of their unit spheres, and their dimensions already sum to $r$. Hence signature is constant on each connected base component.

**P019 — The real symmetric form [FREE].** For $J$ from P017 and a Lagrangian $P$, $Q(Jx,Jy)=Q(x,y)$. To see this, extend complex linearly: $Q$ vanishes on each of $P,\bar P$, while the product of the two eigenvalues on mixed pairs is $1$. It follows that
\[
 g(x,y)=Q(x,Jy)
\]
is symmetric and nondegenerate. The real isomorphism $x\mapsto x+iJx$ from $E_{\mathbb R}$ to the underlying real space of $P$ satisfies
\[
 h_P(x+iJx,y+iJy)=2g(x,y)+2iQ(x,y).                 \tag{20}
\]
Expansion proves (20). Thus if $h_P$ has signature $(p,q)$, $g$ has real signature $(2p,2q)$. The alternating form $Q$ itself has no such positive/negative signature. This distinction is necessary when discussing an indefinite period domain.

**P020 — A split symplectic chart [FREE].** If $U,W$ are real Lagrangian summands for $Q$, its matrix has the form
\[
 K=\begin{pmatrix}0&C\\-C^{\mathsf t}&0\end{pmatrix},\qquad C\in\mathrm{GL}_r(\mathbb R).
\]
Then (10), (18), and (19) become
\[
 P_Z\text{ Lagrangian}\iff CZ=(CZ)^{\mathsf t},\qquad
 H_P=-2CY,
\]
\[
 H_L=-2\kappa Y C^{-\mathsf t}
     =\kappa C^{-1}H_PC^{-\mathsf t}.               \tag{21}
\]
Indeed $G_Z^{\mathsf t}K\bar G_Z=-C\bar Z+Z^{\mathsf t}C^{\mathsf t}=2iCY$ on the isotropic locus; inversion of $K$ gives the row formula. The matrices in (21) are real symmetric. A symplectic basis is the special case $C=I$: a symmetric graph matrix $\Omega$ has Hermitian matrix $-2\operatorname{Im}\Omega$. No positivity hypothesis enters.

**P021 — The rank-two weighted chart [FREE].** Fix any real $k>0$. In ordered coordinates $(e_0,e_1,e_2,e_3)$, let
\[
 Q_E(e_0,e_3)=k,\quad Q_E(e_1,e_2)=1,
\]
with all other independent entries zero, and let $Q_F=-kQ_E^{-1}$ on the dual space. Its corresponding entries are $Q_F(e^0,e^3)=1$, $Q_F(e^1,e^2)=k$. For $Z=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$, evaluation of either form on its two graph-frame vectors gives $a-kd$. Thus the common Lagrangian locus is exactly
\[
 Z=\begin{pmatrix}k\mu&\tau\\\beta&\mu\end{pmatrix};              \tag{22}
\]
uniquely, $\mu=d,\tau=b,\beta=c$. This follows also from (21) with $C=\left(\begin{smallmatrix}0&k\\1&0\end{smallmatrix}\right)$.

The symplectic basis $(e_1,e_0/k;e_2,e_3)$ of $E$ gives
\[
 \Omega=\begin{pmatrix}\tau&\mu\\\mu&\beta/k\end{pmatrix},
 \qquad H_P^{\mathrm{symp}}=-2\operatorname{Im}\Omega,
 \qquad H_L=-2k\operatorname{Im}\Omega.              \tag{23}
\]
To verify the first formula, the input $u=(x_2/k,x_1)$ in the old $U$ coordinates satisfies $Zu=\Omega(x_1,x_2)^{\mathsf t}$. The last equality follows from (21) in the original normalized row frame. These real basis changes compute signatures; they do not change an integral lattice marking or rescale its form.

**P022 — The full rank-two sign dictionary [FREE].** Put
\[
 t=\operatorname{Im}\tau,\quad m=\operatorname{Im}\mu,
 \quad b=\operatorname{Im}\beta.
\]
For $t\ne0$, define $D=b-km^2/t$. Then
\[
 \det\operatorname{Im}Z=km^2-tb=-tD,
 \quad \det\Pi_{\mathbb R}=tb-km^2=tD,
 \quad \det\operatorname{Im}\Omega=tD/k,            \tag{24}
\]
where the real determinant uses the interleaved output order of P016. Completing the square gives
\[
 t x^2+2mxy+(b/k)y^2
   =t(x+(m/t)y)^2+(D/k)y^2.                        \tag{25}
\]
Thus real transversality is $D\ne0$, and the signatures of both $h_P,h_L$ are:

| $t$ | $D$ | Signature |
|---|---|---|
| $<0$ | $>0$ | $(1,1)$ |
| $>0$ | $<0$ | $(1,1)$ |
| $<0$ | $<0$ | $(2,0)$ |
| $>0$ | $>0$ | $(0,2)$ |

When $t=0$, $D$ is undefined. The correct test is $m\ne0$, in which case $\det\operatorname{Im}\Omega=-m^2<0$ and both signatures are $(1,1)$. If $t=m=0$, real transversality fails. This covers the entire chart; no assertion that the two displayed half-plane regions exhaust, or are components of, its indefinite locus is needed. Equations (24)–(25) prove every entry of the dictionary.

## Three distinct base covers

**P023 — The spaces and their types [FREE].** Let a discrete group $G$ act effectively and properly discontinuously, in P001's compact-transporter sense, by biholomorphisms on a simply connected Riemann surface $\Sigma$, explicitly assumed Hausdorff and locally compact. Suppose its nonfree locus $D_\Sigma$ is closed and discrete and its stabilizers are finite. Put
\[
 \Sigma^\circ=\Sigma\setminus D_\Sigma,\quad
 B_{\mathrm{orb}}=\Sigma/G,\quad
 B_{\mathrm{reg}}=\Sigma^\circ/G.
\]
Assume $\Sigma^\circ\ne\varnothing$. P023a–P023d prove that the quotients have the asserted separation and complex charts and that $\Sigma^\circ$ and $B_{\mathrm{reg}}$ are path connected. There are three different maps:

| Source and map | Type and group |
|---|---|
| $\Sigma\to B_{\mathrm{orb}}$ | Orbifold covering with group $G$; on coarse spaces it branches at nontrivial stabilizers |
| $p:\Sigma^\circ\to B_{\mathrm{reg}}$ | Connected ordinary principal $G$-covering |
| $q:\widetilde B_{\mathrm{reg}}\to B_{\mathrm{reg}}$ | Marked ordinary universal covering, with deck group $\pi_1(B_{\mathrm{reg}})$ |

The third map is constructed in P024–P024b, after its hypotheses have been checked.

**P023a — Finite shrinking and a precisely invariant neighbourhood [FREE].** Choose a relatively compact coordinate neighbourhood $O$ of $x$, with compact closure $K$. Only finitely many elements have $gK\cap K\ne\varnothing$. For each of them outside $G_x$, the distinct points $gx,x$ have disjoint neighbourhoods; intersect $O$ with a neighbourhood of $x$ and the inverse image under $g$ of a neighbourhood of $gx$ chosen to exclude this return. Shrinking $O$ finitely many times excludes all these returns. Elements outside the finite transporter set cannot return any subset of $O$. Intersecting its translates under the finite group $G_x$ gives a $G_x$-invariant neighbourhood $U$ with $gU\cap U=\varnothing$ for $g\notin G_x$. Thus the local quotient is $U/G_x$. At a free point the translates of $U$ are pairwise disjoint and give the ordinary covering charts for $p$.

**P023b — Effective stabilizer coordinates [FREE].** At a point with stabilizer order $a>1$, choose a coordinate $z$ centered there, restricted inside a neighbourhood of P023a. The derivative representation of $G_x$ is faithful. Indeed a finite-order holomorphic germ tangent to the identity has no first nonzero higher term, since that term in its $a$-fold iterate would be multiplied by $a$. Such a germ is therefore the identity. An element whose germ is the identity is the identity on the connected surface by analytic continuation, and effectiveness makes it the identity element. The derivative image is a finite subgroup of $\mathbb C^*$, hence cyclic.

For a generator with derivative $\xi$, the averaged coordinate
\[
 t=a^{-1}\sum_{j=0}^{a-1}\xi^{-j}z\circ g^j
\]
has derivative $1$ and satisfies $t\circ g=\xi t$. The complex inverse function theorem gives an injective coordinate near the center. Intersect its domain under the stabilizer, then take the inverse image of a sufficiently small centered round disc; it remains invariant and the coordinate is still injective. Its stabilizer quotient has coordinate $t^a$, since the fibres of this power map are exactly the finite rotation orbits. The power map is open, so the induced quotient coordinate is a homeomorphism. It is not an ordinary covering at $t=0$. For a trivial stabilizer, the ordinary coordinate gives the same construction with $a=1$.

**P023c — Separation, countability, and holomorphic quotient charts [FREE].** The coarse quotient is Hausdorff. For representatives of two distinct orbits, choose relatively compact neighbourhoods. There are finitely many possible translates of the compact closure of one meeting the other compact closure. For each of these elements the two central representatives are distinct; continuity of its action and Hausdorff separation permit finite shrinking to exclude that intersection. The resulting quotient images are disjoint open neighbourhoods. The quotient map is open, since saturation is a union of translates, so images of a countable base give a countable base downstairs.

The quotient charts of P023a–P023b have holomorphic transitions. Off cone values this follows by lifting to surface charts. Each stabilizer disc contains no other nonfree point: a nontrivial rotation fixes only its center and outside-stabilizer returns were excluded in P023a. Thus at a cone value the transition is continuous and holomorphic off that value, and extends holomorphically by the removable-singularity theorem. Continuity makes its value the prescribed transition value. The same argument applies to the inverse transition. These charts make the coarse quotient a Hausdorff second-countable complex curve. Its regular open $B_{\mathrm{reg}}$ inherits those properties.

**P023d — Deleted-point avoidance and covering prerequisites [FREE].** A connected surface is path connected, since coordinate discs are path connected and path components are open. The deletion argument uses closed discreteness: the compact image of a path in $\Sigma$ meets $D_\Sigma$ in finitely many points. Choose disjoint coordinate discs around them, avoiding the endpoints and all other deleted points. Replace the portion between the first entrance and last exit of a smaller disc by a path in its punctured enclosing disc. Repeating finitely many times gives a path in $\Sigma^\circ$. Hence $\Sigma^\circ$ is path connected and so is its quotient $B_{\mathrm{reg}}$. The coordinate discs of P023c show that $B_{\mathrm{reg}}$ is locally path connected and semilocally simply connected. These are precisely the hypotheses used for the universal covering in P024. Neither the group nor the entire deleted set is assumed finite.

**P024 — Universal pullback and the deck homomorphism [FREE].** Choose $b_*\in B_{\mathrm{reg}}$, $z_*\in p^{-1}(b_*)$, and a lift of $b_*$ to the universal cover. There is a unique holomorphic map $f$ making
\[
 \widetilde B_{\mathrm{reg}}\xrightarrow{\ f\ }\Sigma^\circ
 \xrightarrow{\ p\ } B_{\mathrm{reg}},\qquad p f=q,               \tag{26}
\]
with the chosen basepoints. One direct construction takes the universal cover to be endpoint-fixed homotopy classes of paths from $b_*$; $f$ sends a path to the endpoint of its lift starting at $z_*$. Subdivision into covering charts proves path and homotopy lifting, so this is well-defined. Over a simply connected coordinate disc the construction is a disjoint union of copies of that disc; the lifted complex charts make $q$ and $f$ holomorphic local biholomorphisms. The same construction shows that the universal cover is simply connected: a closed lifted loop projects to a nullhomotopic path class, whose contraction lifts. Surjectivity of $f$ follows by projecting paths from $z_*$ in the connected $\Sigma^\circ$.

**P024a — Separation and countability of the universal cover [FREE].** The total space constructed in P024 is Hausdorff: distinct projected points can be separated downstairs, and distinct points over one point lie in disjoint sheets over a disc. It is second countable as well. Take a countable basis of simply connected coordinate discs downstairs. Each intersection has at most countably many path components, since these components are open in a second-countable surface. After fixing connecting paths, subdivision of a loop into these discs shows that its based homotopy class is determined by a finite disc sequence and choices of intersection components: paths within each disc are homotopic relative to their endpoints, and paths connecting overlap points within a chosen overlap component give the necessary endpoint changes. Thus the fundamental group is countable, so each disc has countably many universal-cover sheets. Their lifted countable chart bases give a countable base upstairs. The path construction also makes the total space path connected. It is consequently a Riemann surface with the lifted complex charts, under precisely P001's convention.

**P024b — The deck homomorphism and exact sequence [FREE].** Label deck actions so that
\[
 f(\alpha\widetilde z)=\nu(\alpha)f(\widetilde z),\qquad
 \nu:\pi_1(B_{\mathrm{reg}},b_*)\twoheadrightarrow G.             \tag{27}
\]
Here $\nu(\alpha)z_*$ is the endpoint of the lifted loop. Concatenation and uniqueness of lifts prove (27) and multiplicativity, with the same deck-action convention throughout. A loop has trivial endpoint action exactly when its lift closes. Lifting a nullhomotopy proves injectivity of $p_*$, so
\[
 1\longrightarrow\pi_1(\Sigma^\circ,z_*)
 \xrightarrow{p_*}\pi_1(B_{\mathrm{reg}},b_*)
 \xrightarrow{\nu}G\longrightarrow1.              \tag{28}
\]
This also identifies $\Sigma^\circ=\widetilde B_{\mathrm{reg}}/\ker\nu$ as a pointed covering. These are the usual path-lifting and covering-classification results; compare Hatcher, *Algebraic Topology*, Propositions 1.30–1.34 and Theorem 1.38, [author's text, §1.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). The construction above supplies the particular maps needed here.

**P025 — Why deleting elliptic points changes the cover [FREE].** If $\Sigma$ is a simply connected plane domain and $D_\Sigma\ne\varnothing$, then $\Sigma^\circ$ is not simply connected. Choose $p_0\in D_\Sigma$ and a small circle around it contained in $\Sigma$ and missing every other deleted point. The continuous map $z\mapsto(z-p_0)/|z-p_0|$ from $\Sigma^\circ$ to the circle sends this loop to a loop of winding one. A contraction would give a homotopy to a constant loop, contradicting invariance of winding: lift the angle along a homotopy, and its endpoint difference is an integer continuous in the homotopy parameter, hence constant. Therefore $p$ in P023 is not the universal covering in this case. Conversely $\Sigma$ contains points over the removed cone values and so is not even a source for the stated map to $B_{\mathrm{reg}}$. Simple connectedness of $\Sigma$ does not change either conclusion.

**P026 — Restriction, pullback, descent, and extension [FREE].** Suppose $P$ is a holomorphic $A$-equivariant plane family on $\Sigma$. The plane and annihilator pullbacks below are global. A matrix $Z$ denotes a graph coordinate only on an open set where the family is transverse to the specified complement. On the inverse image of such an open set, $\widetilde Z=Z\circ f$. This equality is global if the family stays in the fixed chart everywhere, as the native C3 family does. In arbitrary families, the graph formulas in O1–O5 pull back on their chart domains, with transition laws P009–P010. Thus
\[
 \widetilde P_{\widetilde z}=P_{f(\widetilde z)},
 \quad \widetilde L_{\widetilde z}=L_{f(\widetilde z)},
 \quad \widetilde Z(\widetilde z)=Z(f(\widetilde z))\ \text{on each graph domain},                \tag{29}
\]
where the families on the right are first restricted to $\Sigma^\circ$. The intrinsic identities pull back globally, and the graph identities pull back on the indicated domains, by their explicit formulas. Equivariance is for the representation $A\circ\nu$, not for an unidentified deck group.

**P026a — Descent and its distinction from extension [FREE].** Conversely an $A\circ\nu$-equivariant family on $\widetilde B_{\mathrm{reg}}$ is invariant under $\ker\nu$, hence descends uniquely to $\Sigma^\circ$; covering charts prove holomorphy of the descent. It is $G$-equivariant by (27). Extension across $D_\Sigma$ is additional data or an additional theorem. Trivial finite-power monodromy does not prove it: on a punctured disc the graph $Z(t)=\exp(t^{-a})$ is invariant under $t\mapsto e^{2\pi i/a}t$, yet its graph line has distinct limits along directions where $t^{-a}$ tends to positive and negative infinity. It has no continuous Grassmannian extension. If a holomorphic equivariant extension exists, it is unique by continuity on the dense punctured set. Its value at a finite fixed point is stabilized by that point's linear action, by taking limits in the equivariance identity.

**P026b — Logarithms and their descent [FREE].** The same universal cover admits a holomorphic logarithm of every nowhere-zero holomorphic function: integrate $dF/F$, whose local logarithmic primitives have zero period on contractible loops, then normalize at a basepoint. A logarithm descends to an intermediate cover only if its additive $2\pi i\mathbb Z$ periods vanish on the corresponding subgroup. This use of simple connectedness is separate from graph normalization in P004.

**P027 — A twice-conical, once-punctured sphere [FREE].** Suppose the coarse orbifold is a sphere with one point removed and two cone points of orders $a,b\ge2$, with simply connected orbifold cover as in P023. The regular coarse base is a thrice-punctured sphere; it deformation retracts onto a wedge of two circles (remove three small discs and retract the resulting pair of pants onto its two-loop spine). Thus
\[
 \pi_1(B_{\mathrm{reg}})=\langle\alpha_1,\alpha_2\rangle,
 \quad \alpha_0=(\alpha_1\alpha_2)^{-1}.                         \tag{30}
\]
**Retired record N46 (equation (31)).** Under the preceding hypotheses the generic presentation statement remains true:
\[
 \ker\nu=\langle\!\langle\alpha_1^a,\alpha_2^b\rangle\!\rangle,
 \qquad G\cong C_a*C_b.                            \tag{31}
\]
Its proof by filling punctures, van Kampen and the endpoint exact sequence is preserved for archival placement in `Unused/Geometry/Complex/Surface/PeripheralPresentation.lean`; it is retired from the required K6 route under ruling (g), pending the owning Stage-6 move. The native group needs no reconstruction: the landed definition `Center.Native.Γ` in `Center/Native/TriangleGroup.lean` is `Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))`. This definitional fact identifies the abstract native free product; it does not by itself prove the kernel formula for a specified endpoint map. Equation (30), the exact sequence (28), and all restriction, pullback, descent and extension statements P023–P026b remain active. Identifying positive native endpoints with the labelled generators uses K7's oriented local endpoint and simultaneous-conjugacy argument, not the abstract equivalence in (31).

## Native substitution and mathematical boundaries

**P028 — The native dictionary [CHARGED substitution of supplied data].** Put $E_{\mathbb R}=\Lambda\otimes_{\mathbb Z}\mathbb R$, $E=E_{\mathbb R}\otimes_{\mathbb R}\mathbb C=\Lambda_{\mathbb C}$, and identify $E^*=V_{\mathbb C}$ by evaluation. Use $U=\langle e_\gamma,e_u\rangle_{\mathbb C}$ and $W=\langle e_w,e_\delta\rangle_{\mathbb C}$, with ordered bases $(e_\gamma,e_u,e_w,e_\delta)$ and $(\gamma,u,w,\delta)$ on the two carriers. Fix the marked native period datum $(c,\text{logarithmic lift})$ with $\operatorname{Im}c>-d_{\min}$. Write $\beta_0$ for C3's unshifted normalized function and $\beta=\beta_c=\beta_0+c$ in (32). C3 P021–P022, P027–P028 and P031 construct these holomorphic functions on all of $\mathbb H$, with $\operatorname{Im}\tau<0$ and $D>0$. C3 P032–P033, summarized in P048, supply the holomorphic kernel family, its full covariance $A_gP_z=P_{gz}$, and its extension and invariance at elliptic fixed points.

Set $k=6$ in P021. The real forms are $Q_E=Q_\Lambda$ and $Q_F=Q_0$, extended complex-bilinearly to the indicated complexifications; $Q_\Lambda=-6Q_0^{-1}$ and $Q_0(\gamma,\delta)=1$. These are the form values fixed in the brief and computed on $E_{\mathbb R}$ in C3 P017; no integral or unimodular rescaling is made. The graph equation is exactly
\[
 \Pi=\begin{pmatrix}6\mu&\tau&1&0\\\beta&\mu&0&1\end{pmatrix},
 \quad P=\ker\Pi\subset\Lambda_{\mathbb C},
 \quad L=\operatorname{Ann}(P)=\operatorname{rowspan}\Pi\subset V_{\mathbb C}.
 \tag{32}
\]
Its entry constraint follows from O4, not from graph transversality. Applying O2–O3 to this supplied equivariant family gives $L_{gz}=T_gL_z$, $T_g=(A_g^{-1})^{\mathsf t}$, and the quotient covariance and cocycle (9). Kernel covariance is the C3 input just stated. Pullback by the torus map remains $A_g^{\mathsf t}$. The columns and the volume order $\gamma\wedge u\wedge w\wedge\delta$ are retained.

**P028a — Native reality and signatures [CHARGED].** For the supplied admissible period of P028, $\operatorname{Im}\tau<0$ and $D>0$, where $D$ is P022's expression for $k=6$ and $\beta=\beta_c$. O5 therefore gives real transversality and signature $(1,1)$ on both the kernel and annihilator, and real signature $(2,2)$ for $Q_\Lambda(-,J-)$. The upper-half-plane presentation with $D<0$ is a different marked presentation. Its actual involution, generator and charge conversions belong to **CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY (K7)**, the outputs listed in synthesis section 6; no output of K7 is assumed here. Annihilation alone neither changes $\tau$ nor reverses $D$. The fixed marked native period datum is $(c,\text{logarithmic lift})$ with the admissibility in P028; this packet neither changes $c$ nor imposes an additional normalization on it.

**P028b — Native base and marked regular pullback [CHARGED].** For the base, use $\Sigma=\mathbb H$, $G=\Gamma=C_3*C_4$, $a=3$, $b=4$. The native free locus is $\mathbb H^\circ$, and $B_{\mathrm{reg}}$ is the coarse base with its two cone values and cusp removed. The geometric inputs are C3 P019a G1–G3, together with C3 P010 applied to its marked fundamental polygon: the faithful proper native action, the two elliptic stabilizer orbits of orders $3,4$, the primitive positive cusp, and the twice-conical once-punctured coarse quotient. These give P023's hypotheses and P027's regular-base geometry. The all-$\mathbb H$ family is C3 P032–P033/P048. P023–P026b give the distinct covers and the map $f$ in (26); P027/(30) gives the free peripheral marking. K7 P027/P030/P031 proves compatibility with the native labels using positive local endpoint conjugacy and a common conjugator. For based loops compatible with that retained marking, $\nu(\alpha_i)=a_i$ and $\nu(\alpha_0)=(a_1a_2)^{-1}=a_0$. The native positive peripheral generator is retained; no generator is silently inverted. The native source $\mathbb H$, its punctured free locus, and the universal regular cover have the types in P023, not a common untyped “smooth-base cover.”

**P028c — The two presentations of the native regular base [CHARGED comparison receipt, outside the proof].** The ordinary quotient covering is `Center.Native.regularMk : regularLocus → regularBase` in `Center/Native/RegularLocus.lean:135`, with principal-cover theorem at line 171. The homeomorphism `regularBaseHomeo : regularBase ≃ₜ regularOpen` identifies this base with the regular open of the compactified base. In `Center/Native/RegularStalkMap.lean:64`, `regularMkOpen` is the composite `regularBaseHomeo ∘ regularMk`; the homeomorphism, composite equality, and principal-cover theorem are at lines 71, 75 and 80. It is this latter presentation that `RegularLocalSystem.lean` consumes. Connectedness of the source is supplied by `RegularConnected.lean:189`. Thus the principal-cover map used in that local system is obtained from P023's quotient presentation by an explicitly specified homeomorphism of its base. This is a topological comparison; it does not infer compatibility with an independently chosen complex atlas on the compactified base.

**P029 — Exact assumptions and limits.** The quantified inputs and native suppliers are stated in P002–P028c and recorded as H1–H7 and N1–N2 in the synchronized [K6 assumptions register](#k6-assumptions), P029a below. This durable register replaces the draft link to a repository-relative file. There is no unresolved mathematical premise hidden in O1–O6. A prescribed subbundle, pairing, representation, or form is input data, not a period-existence claim. C2 supplies graph-chart language at ordinary mathematical level; C3 supplies native existence and finite-point extension only for the substitutions P028–P028b. No affine deck extension, finite or cusp filling, collar comparison, reconstruction of a marked center, or classification of all equivariant period maps is concluded. The frozen signed native charge, radial collar and topological endpoint are untouched. No theorem about the old analytic construction is used.

<a id="k6-assumptions"></a>

**P029a — Synchronized assumptions register [expository].** These are quantified data and identified accepted suppliers, not unresolved existence obligations. The register is part of this canonical text, so the same corrected version accompanies its seat copy. “Input” in the size/status column means that no construction of an arbitrary object with those properties is owed by the conditional theorem.

| ID | Exact statement and inhabitation | Consumed at | Size/status |
|---|---|---|---|
| H1 | Finite-dimensional complex manifolds are Hausdorff and second countable; spaces and indexing collections are sets. A finite-rank splitting $E=U\oplus W$ is fixed, $\dim U=m$, $\dim W=r$. The subbundle is rank $m$ in $E$, transverse to $W$, or rank $r$ in $E^*$ with restriction to $W$ an isomorphism. Every holomorphic $Z$ gives these objects by (1). | P003–P006; the rank-$m$ specialization in P007a | Input; normalization is proved. |
| H2 | The pairing of a second carrier with $E$ is perfect and complex bilinear, as is evaluation on $E^*\times E$. For arbitrary $P$, the restriction isomorphism requires $E=P\oplus W$; the weaker intersection condition is equivalent only under the dimension in H1. | P007–P008 | Input pairing; factorization, double annihilation and the exact complement criterion are proved. |
| H3 | Ambient changes are invertible; the prescribed group action is holomorphic and its linear representation or holomorphic cocycle has the displayed composition law. Fractional graph formulas are used only where their denominator is invertible; in P026 the graph coordinate is local unless transversality holds everywhere. Identity actions and all invariant graph families are examples. | P009–P012, P026–P026a | Input; coherence and the exact chart domains are proved. |
| H4 | Alternating forms live on their stated carriers and are nondegenerate when Lagrangian conclusions are used. Identifying dual loci requires $B=-\kappa K^{-1}$, $\kappa\ne0$. Standard symplectic forms and every weighted form of P021 inhabit these hypotheses. | P013–P014 | Input; the polynomial loci and scaled duality are proved. |
| H5 | A real structure and real splitting are fixed; Hermitian conclusions use a real nondegenerate alternating form and a Lagrangian plane. Standard symplectic graphs $Z=iI$ and $Z=i\operatorname{diag}(1,-1)$ give definite and indefinite examples. Real transversality is an equivalent conclusion of the tests, not a consequence of the identity block alone. | P015–P022 | Input; determinant, eigenspace and inertia dictionaries are proved. |
| H6 | A connected Hausdorff second-countable simply connected Riemann surface has an effective holomorphic discrete-group action with finite compact transporters, finite stabilizers, closed discrete nonfree locus and nonempty free locus. P025 additionally requires a plane domain and at least one deleted point. The native upper half-plane action is an example; a trivial action inhabits the general hypotheses but not that extra deletion premise. | P023–P026b | Input; finite shrinking, quotient separation/countability, path connectedness, and universal-cover separation/countability are proved, rather than silently assumed. |
| H7 | The coarse orbifold is a sphere minus one puncture with two cone points of orders $a,b\ge2$; based peripheral loops are marked by their lifted endpoints. The native $(3,4,\infty)$ triangle quotient is an example. | P027 | Input geometry and marking; the free-group formula remains active and the generic normal-closure/presentation formula (31) is an archived true theorem. |
| N1 | $E_{\mathbb R}=\Lambda\otimes_{\mathbb Z}\mathbb R$, $E=\Lambda_{\mathbb C}$ and $E^*=V_{\mathbb C}$ with the frozen evaluation pairing and forms. Fix $(c,\text{logarithmic lift})$ with $\operatorname{Im}c>-d_{\min}$; use $\beta=\beta_0+c$. C3 P021–P022, P027–P028, P031 supply the holomorphic functions and signs; P032–P033/P048 supply kernel covariance and finite-point extension on all of $\mathbb H$. | P028–P028a; P026 applied in P028b | Accepted C3 mathematical supplier; no new K6 period-existence premise or separate supplier estimate. |
| N2 | C3 P019a G1–G3 and C3 P010 applied to the marked polygon supply the native proper faithful action, elliptic orbits, positive cusp and coarse quotient. The quotient regular base and the regular open in the compactified base are related by the explicit homeomorphism and commuting map in P028c. | P028b–P028c | Accepted native geometry and existing topological comparison; no complex-atlas comparison is inferred from the homeomorphism alone. |

C2 P003–P007 supplies the graph-chart background, whose needed arguments are reproduced here. No other K-packet is assumed. O1–O6 have no residual unproved mathematical premise beyond the displayed input data; their future formal expression remains separate from this acceptance.

**P030 — Proof provenance and future formal statement.** A03 Proposition 2.2 and (2.5), A05 §2.4, and A06 M012–M012a supplied the questions addressed by O1–O6. They are not authorities for any step: P003–P027 give the proofs. C2 P003–P010 supplies the existing general graph and quotient context; C3 P016a–P017 is checked by P020–P022 with the same Hermitian sign. The explicit dual-form scale in (19), the domain restriction in (6), the determinant ordering in (15), and the $t=0$ case in P022 keep the general statements separate from the native half-plane application. No legacy period construction was consulted to choose a function or marking. Formalization can separate O1–O4 as finite-dimensional bundle linear algebra, O5 as real and Hermitian linear algebra, and O6 as covering theory; the synthesis estimate for this packet is 0.5–1.5 seat-weeks. This estimate is not a mathematical hypothesis or a claim that these proofs have been encoded in Lean.

## Amendment — 2026-10-26 — intrinsic kernel graph

P003 now spells out the intrinsic kernel–graph identity and its projection inverse. All other proof paragraphs are unchanged. This author amendment awaits independent review; the original acceptance above remains historical provenance.
