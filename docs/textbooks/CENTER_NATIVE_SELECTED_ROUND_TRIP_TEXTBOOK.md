Model: GPT-6 Astra (Codex). Reasoning effort: xhigh.

# K9 — accepted canonical ordinary mathematical proof

2026-11-08. Accepted after independent ordinary mathematical review, with all eight numbered corrections incorporated and the coordinator's adopted Rank 1 normal form applied. Original draft: CENTER_NATIVE_SELECTED_ROUND_TRIP_TEXTBOOK_DRAFT.md, SHA-256 `a951f068a65a55e4fc38a745ac594406367925af4f8646a583e586c4d0056ab5`. Independent review: CENTER_NATIVE_SELECTED_ROUND_TRIP_TEXTBOOK_REVIEW.md, SHA-256 `91ae7c96102c8d99470494fc4585da3ec2f8e575f3fb817967b60573af0f6979`.

Corrections incorporated:

1. Explicit rational-scalar, automorphism-action and characteristic-zero hypotheses; conditional quotient-coordinate covariance (P004–P005, P018).
2. Continuous gluing maps, compatible inverse diagrams and holomorphic piece maps (P007).
3. Holomorphic subbundle hypotheses; dimension, separation, countability, openness and holomorphic projections for fixed-carrier realization (P009, P012–P012a, P022).
4. Complete off-zero nonholomorphy proof for the radial formula (P024).
5. All four domains are sets of presentation classes with a fixed set of admitted carriers (P026–P030).
6. Comparison-choice independence only over the same retained analytic certificate, or with an explicit compatible analytic comparison (P038–P038a).
7. Nonvanishing shear coordinate and separation of the two image limits in the cap quotient (P047).
8. Continuous/smooth translation isotopies, injectivity for two arbitrary sections, the restriction quotient's equivalence relation, and the additional relative extension needed for exact attachment equality (P048–P048b).

Rejected corrections: none.

Adopted simplification: use the marked charge-one vector as the canonical splitting, identify each selected class set with the admissible parameter set, and define all six interpretation maps through those bijections. Their geometric evaluation equations and fixed-point parameter recovery remain explicit (P006a–P006b, P013a, P017a, P027–P037). The full germ, affine shifts, marked fan and retained analytic completion are preserved. The native positive discriminant, comparison over the analytic projection, annular smooth category and coupled residue/parameter transport remain explicit (P023, P038a, P043, P045–P050).

The full proof follows in its original order, with paragraph labels P001–P053 preserved and additional sublabels where needed. This acceptance fixes ordinary mathematics only; no formal implementation or elaborated declaration ledger is asserted.

## Amendment 2026-11-08 (Fable review folded in)

Model: GPT-6 Astra (Codex). Reasoning effort: xhigh. Date checked with `date -Is`: `2026-11-08T22:12:42+01:00`. Prior accepted textbook SHA-256: `e40ceb137c40814623df4ded4e6898e8df50c8f5f805833616b954ce124ef0b0`. Independent review: [algebra-K9-FABLE-REVIEW.md](~/s6-notes/review/algebra-K9-FABLE-REVIEW.md), SHA-256 `407a639055e53d804e76a2d4a43f2d2a5cb2916a8e201f93d062ba38bad4bafd`. All three corrections are incorporated with the review's exact replacement wording (line wrapping removed); none is rejected.

Changed accepted paragraphs, exhaustively: **P024, P043, P045, P047, P048, P048a, P048b, P050**. Added paragraph: **P045a**. Every other accepted paragraph remains byte-for-byte unchanged.

- P047 specifies the numerator in the phase ratio.
- P043 describes the paper as under-determined as printed and states the inverse-generator convention, including the transported zero-residue label.
- P045 adds the shear-invariant exponential, distinguishes the integer ambiguity from the zero-residue stabilizer, and explains the fixed-scalar-modulus statement without a theta convention. P050 states the resulting unframed scope without claiming analytic recognition.
- The adopted first simplification replaces P024 and P048–P048b's independent re-proofs by exact citations of landed library and K5 results at HEAD `a3544ccf49db65ce1bef3a8e7f45737d5840d259`. The decomposition moves N17 and N31–N33 to its not commissioned / cited register. P024 uses only the landed annulus obstruction; the separate local-coordinate proof is unnecessary.
- The adopted second simplification adds the one-line FREE lemma P045a beside the period covariance, with new node N36. It introduces no theta convention or new analytic supplier.

The original acceptance header above is retained as history. Its proof-description entries 4 and 8, and P053's historical statement that P024 and P048 were proved here, are superseded by the cited treatment in this amendment; P053 itself is preserved under the paragraph-preservation rule. All selected theorem statements, suppliers and the adopted `s = v₁` normal form remain unchanged. The decomposition has 32 active nodes (9 FREE, 23 CHARGED), preserves the remaining identifiers, and records the current C5/C6 hashes and locators. The typed ledger is not amended here.

# The selected native round trip

## Conventions and the statement to be proved

**P001 (CHARGED; scope and conventions).** We use the native marking, including its signed charge \(p=-1\), its radial smooth collar of radius \(R=1/2\), and its positive peripheral generator \(a_0=(a_1a_2)^{-1}\). A marked period datum consists of the admissible constant \(c\), the fixed logarithmic lift, and the normalizations specified below. It is not replaced by a scalar theta invariant. The word “selected” means the constructed family, together with the particular completion diagram used to realize it. Identified presentations of this diagram are allowed. An arbitrary complex structure on the same smooth manifold is not a selected certificate. The analytic projection supplied by the amended C6 construction will be denoted \(p_D\); the original smooth projection will be denoted \(p_0\). We do not identify them. This distinction is essential to the true form of the theorem.

**P002 (CHARGED; accepted inputs).** We use the following proved native results as external supplier theorems. Their exact frozen records, hashes, present declarations and amendments are given in the decomposition. This text proves the deductions from them; it does not reprove the accepted analytic construction.

| Supplier | Precise input used |
| --- | --- |
| K4, NOETHER_COMPLEMENT, synthesis outputs N1–N6, and the quotient marking in N7 | The native marked extension; reconstruction and extraction, including the finite vectors, affine lifts, filling comparisons and coherent simultaneous change of splitting. |
| K5, SMOOTH_FILLING_GAUGE | The smooth relative annular extension theorem, the classification of its admitted annular translation attachments by their first defect coordinate, and the exact native smooth comparison when the signed charge is \(-1\). Its coupled period and residue formulas are also used. |
| K6, HOLOMORPHIC_GRAPH_NORMALIZATION | The holomorphic graph chart, its inverse, its kernel/annihilator convention and block normalization. |
| K7, PERIOD_CONVENTION_DICTIONARY | The native versus upper-half-plane marking involution, the normalized native quotient, and the dictionary between the three base covers. |
| C3, PERIOD_PLANE | The uniquely normalized scalar lift, first affine function and second affine function; the precise admissible constants; the constructed equivariant plane; the full marked cusp receipt. |
| C4, FINITE_FILLINGS_HOLOMORPHIC | The two finite holomorphic fillings, with their actual affine lifts and compatible frames. |
| C5, CUSP_FILLING_HOLOMORPHIC | The full corrected cusp germ, a filled comparison, and zero full boundary defect for the comparison actually used. |
| C6, ANALYTIC_CENTER | The selected comparison and its two open parameterizations of the fixed closed carrier, a compatible complex atlas, its holomorphic projection \(p_D\), and its analytic realization. |

K8 is not an input. In particular no recognition of a scalar theta invariant is required. None of these inputs is an assertion about an old analytic construction.

## The marked integral data and three elementary inverse constructions

**P003 (CHARGED; integral context).** Write
\[
 \Lambda=\mathbb Z e_\gamma\oplus\mathbb Z e_u\oplus
 \mathbb Z e_w\oplus\mathbb Z e_\delta,\qquad
 V=\Lambda^\vee,\quad (\gamma,u,w,\delta)\text{ its dual basis}.
\]
Coordinates are columns, and the rightmost map acts first. The character is \(\gamma(x)=x_0\). The two finite monodromies and primitive filling vectors are
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},
 \quad
 A_2=\begin{pmatrix}1&0&0&0\\0&0&-1&0\\-6&1&0&0\\3&0&1&1\end{pmatrix},
\]
\[
 v_1=(1,2,-4,0),\qquad v_2=(-1,-3,3,0).
\]
Their orders are \(3,4\); the actual affine shifts are \(v_1/3,v_2/4\). The cusp linear map is \(M_0=(A_1A_2)^{-1}\), and its affine shift is
\[
 c_0=\tfrac1{12}(-1,1,-1,4)
     =-M_0(A_1v_2/4+v_1/3).
\]
Thus recording only the linear monodromies loses part of the input. The representation on cohomology by parallel transport is \(T_i=(A_i^{-1})^{\mathsf t}\). Pullback by the torus map with linear part \(A_i\) is instead \(A_i^{\mathsf t}\).

**P004 (CHARGED; cusp and forms).** The nilpotent on the lattice is
\[
 N_\Lambda=M_0-I,\qquad N_\Lambda x=(0,0,x_1,-x_0),\qquad N_\Lambda^2=0.
\]
Its kernel and image are the primitive last-coordinate plane. Therefore
\[
 \Lambda/(I-M_0)\Lambda\longrightarrow\mathbb Z^2,\qquad
 [x]\longmapsto(x_0,x_1)
\]
is an isomorphism: its kernel is precisely the last-coordinate plane and each pair is the image of \((a,b,0,0)\). The full defect is denoted \(\sigma\) and has two coordinates. Its first coordinate is the integer \(\ell_0\), and the signed charge is \(p(\ell_0)=12\ell_0-1\). Consequently \(p=-1\) forces \(\ell_0=0\), but by itself does not force the second coordinate of \(\sigma\) to vanish.

The alternating form on \(\Lambda\) is
\[
 Q_\Lambda(x,y)=x_1y_2-x_2y_1+6(x_0y_3-x_3y_0).
\]
The form on \(V\) has \(Q_0(\gamma,\delta)=1\), \(Q_0(u,w)=6\), and zero other independent pairings; the identity \(Q_\Lambda=-6Q_0^{-1}\) is an identity of matrices after extension of scalars to \(\mathbb Q\); both forms themselves are integral. These are the retained forms, with elementary divisors \(1,6\). No positive polarization or unimodular rescaling is imposed. The primary rank-two quotient for the algebra is
\[
 U_V=\langle\gamma,u,w\rangle/\mathbb Z\gamma,\quad(\bar u,\bar w);
\]
its dual lattice is \(U_\Lambda=\ker\gamma/\mathbb Ze_\delta\), with basis \((\bar e_w,-\bar e_u)\). Distinguish \(N_\Lambda\), \(N_V=T_0-I\), and the rank-two operator \(n\).

**P005 (FREE; extension reconstruction).** Let \(G\) be a group, \(\Lambda\) an abelian group, \(A:G\to\operatorname{Aut}_{\mathbb Z}(\Lambda)\) a homomorphism, and \(\gamma:\Lambda\to\mathbb Z\) a surjective homomorphism satisfying \(\gamma A_g=\gamma\). Let \(v_i\in\Lambda\) be specified vectors. Set \(K=\ker\gamma\), choose \(s\) with \(\gamma(s)=1\), and put
\[
 R_g=A_g|_K,\quad \eta_g=A_gs-s,\quad
 \ell_i=\gamma(v_i),\quad k_i=v_i-\ell_i s.
\]
Then
\[
 \eta_{gh}=\eta_g+R_g\eta_h,\qquad
 A_g(k,m)=(R_gk+m\eta_g,m),\qquad v_i=(k_i,\ell_i)
\]
in the decomposition \(K\oplus\mathbb Z\). Conversely, let \(R:G\to\operatorname{Aut}_{\mathbb Z}(K)\) be a homomorphism and let \(\eta:G\to K\) satisfy the displayed cocycle equation. These formulas define an action on \(K\oplus\mathbb Z\): the cocycle equation at the identity gives \(\eta_1=0\), and multiplication together with the inverse group element proves that each action map is an additive automorphism. The mutually inverse maps are
\[
 d_s(x)=(x-\gamma(x)s,\gamma(x)),\qquad r_s(k,m)=k+ms.
\]
Indeed their two composites are identities by direct substitution. Expanding \(A_gA_hs-s\) proves the cocycle equation; it also proves multiplication of the reconstructed action. The same substitutions prove equivariance and preservation of every specified vector. Thus extracting from a reconstructed presentation recovers that presentation exactly, and reconstructing an extension recovers it by the specified isomorphism \(r_s\).

**P006 (FREE; simultaneous splitting change).** If \(s'=s+t\), with \(t\in K\), then
\[
 \eta'_g=\eta_g+(R_g-I)t,\qquad k'_i=k_i-\ell_i t.
\]
The map from the new presentation to the old one is
\[
 C_t(k,m)=(k+mt,m).
\]
It intertwines the two actions, carries \((k'_i,\ell_i)\) to \((k_i,\ell_i)\), and satisfies \(C_tC_{t'}=C_{t+t'}\) and \(C_0=I\). These assertions follow by substitution; for equivariance the first coordinates on both sides are \(R_gk+mR_gt+m\eta_g\). A class of cocycles and unrelated choices of the \(k_i\) are therefore insufficient: the change is simultaneous. For the native section \(s=e_\gamma\), the cocycles on \(a_1,a_2\) are respectively \((0,6,-6,-2)\), \((0,0,-6,3)\), and the kernel parts of the finite vectors are \((0,2,-4,0)\), \((0,-3,3,0)\). K4 supplies the same coherent comparisons on the attached geometric pieces.

**P006a (FREE; canonical marked splitting).** Suppose a specified vector \(v\) has \(\gamma(v)=1\). Then \(s_*=v\) is a canonical splitting of the marked extension. For any splitting \(s\), the unique element taking \(s\) to \(s_*\) is \(t=v-s\): its character is zero, and \(s+t=v\) determines it uniquely. P006 compares the corresponding presentations by \(C_t\) from the canonical presentation to the old one, and by \(C_{-t}\) in the reverse direction. If one first changes \(s\) to \(s+u\), the remaining change is \(v-s-u\); the sum is still \(v-s\). The composition law in P006 therefore proves coherence without any further choice. The kernel part of the mark \(v\) is zero, and if \(A_gv=v\), its cocycle value is zero as well.

**P006b (CHARGED; the canonical native coordinates).** Take \(s_*=v_1\). Since \(\gamma(v_1)=1\) and \(A_1v_1=v_1\), P006a gives \(k_1=0\) and \(\eta_{a_1}=0\). Multiplication by the displayed \(A_2\) gives \(A_2v_1=(1,4,-4,-1)\), so
\[
 \eta_{a_2}=A_2v_1-v_1=(0,2,0,-1),\qquad
 k_2=v_2-(-1)v_1=(0,-1,-1,0).
\]
The transition from the displayed \(e_\gamma\) section is \(t=v_1-e_\gamma=(0,2,-4,0)\). Substitution in P006 gives exactly these values. This is a derived presentation of the same marked extension, with the same ordered lattice basis, not a change of marking. K4's reconstruction and splitting comparisons carry it to the same completed zero representative.

**P007 (FREE; maps determined on a gluing diagram).** Let \(X\) be the quotient gluing of the spaces \(X_i\) along the specified open identifications, and let \(Y\) be a topological space. Suppose each \(f_i:X_i\to Y\) is continuous and the \(f_i\) agree on the identifications. Then exactly one continuous \(f:X\to Y\) induces them. Indeed, the continuous map from the disjoint union descends through its quotient map; its value is \(f([x])=f_i(x)\). Agreement makes the value independent of the representative, and surjectivity of the union of the piece maps proves uniqueness. If \(Y\) is itself a glued space and compatible piecewise homeomorphisms in the two directions have identity composites on the pieces, their global maps are inverse by this uniqueness. The same uniqueness proves composition laws. For complex manifolds with open holomorphic gluing maps, compatible holomorphic piece maps induce a holomorphic global map, since the quotient piece maps are local biholomorphisms. Biholomorphic piece comparisons therefore give a biholomorphism of the realizations. Commutation with a fixed base follows from the commuting equations on every piece. This cannot supply a base equation omitted from the diagram.

**P008 (FREE; kernels and normalized rows).** Let \(E,F\) be finite-dimensional complex vector spaces. For \(Z:E\to F\), set
\[
 L_Z=\{(x,-Zx):x\in E\}\subset E\oplus F,\qquad \Pi_Z=[Z,I_F].
\]
Then \(L_Z=\ker\Pi_Z\). Conversely, a subspace whose projection to \(E\) is an isomorphism is uniquely \(L_Z\), with \(Z=-\operatorname{pr}_F(\operatorname{pr}_E|_L)^{-1}\). Both inverse identities follow by evaluating at each \(x\). In particular \(L_Z=L_{Z'}\) implies \(Z=Z'\).

The annihilator of \(L_Z\) in the complex linear dual consists exactly of rows \((bZ,b)\), where \(b\in F^\vee\): a row \((a,b)\) kills \((x,-Zx)\) precisely when \(a=bZ\). This is a bilinear annihilator, with no conjugation. A kernel plane in the lattice complexification and its annihilator row plane in the dual are different, canonically related objects.

**P009 (FREE; holomorphic graph inversion).** Let \(S\) be a complex manifold and let \(L\subset S\times(E\oplus F)\) be a holomorphic subbundle of rank \(\dim_{\mathbb C}E\), with projection to \(E\) an isomorphism on every fibre. Then its unique graph map \(Z\) is holomorphic. To see this, choose a local holomorphic frame for the plane and write its two blocks as \(P,Q\), where \(P\) is invertible. Then \(Z=-QP^{-1}\), and the entries of \(P^{-1}\) are holomorphic by the adjugate formula and the nonvanishing determinant. Uniqueness in P008 makes these local formulas agree. Equivalently, if a quotient map is represented by rows \([B_1,B_2]\) with \(B_2\) invertible, its normalized row is \([B_2^{-1}B_1,I]\). Multiplying on the left by another invertible row change does not alter this normalization. Neither proof needs the parameter space to be simply connected.

**P010 (FREE; change of marking).** For an invertible block matrix
\[
 M=\begin{pmatrix}a&b\\c&d\end{pmatrix}
\]
and a graph in the domain where \(Zb+d\) is invertible, the normalized matrix of \([Z,I]M\) is
\[
 (Zb+d)^{-1}(Za+c).
\]
This follows by multiplying the two blocks and applying P009. Uniqueness gives the corresponding composition rule for changes of marking and their quotient factors: successive normalizations and normalization of the product have the same kernel and the same last identity block, hence coincide. The order of multiplication here is part of the statement.

**P011 (CHARGED application; the native graph).** In the native coordinates the normalized period matrix and plane are
\[
 Z(t,u,v)=\begin{pmatrix}6u&t\\v&u\end{pmatrix},\quad
 \Pi(t,u,v)=[Z(t,u,v),I],\quad L(t,u,v)=\ker\Pi(t,u,v).
\]
For a general matrix \(Z=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), insert the two vectors \((1,0,-a,-c)\), \((0,1,-b,-d)\) into \(Q_\Lambda\). Their pairing is \(a-6d\). Isotropy is therefore exactly \(a=6d\), giving the displayed three parameters.

Put
\[
 D(t,u,v)=\operatorname{Im}v-
       6(\operatorname{Im}u)^2/\operatorname{Im}t.
\]
Then \(\det(\operatorname{Im}Z)=-\operatorname{Im}t\,D\). Thus \(\operatorname{Im}t<0\), \(D>0\) makes \(\Pi:\mathbb R^4\to\mathbb C^2\) a real isomorphism: its imaginary equation first determines the first two real coordinates, and its real equation then determines the last two. In symplectic coordinates \(q=(x_1,6x_0)\), \(p=(x_2,x_3)\), the kernel is the graph of the negative of the symmetric matrix
\[
 S=\begin{pmatrix}t&u\\u&v/6\end{pmatrix}.
\]
Its imaginary quadratic form is
\[
 \operatorname{Im}t\left(x+\frac{\operatorname{Im}u}{\operatorname{Im}t}y\right)^2
 +\frac{D}{6}y^2.
\]
It has one negative and one positive direction. The associated Hermitian form on the kernel, up to the fixed overall sign convention, has the same inertia. This is the indefinite period construction, not a Siegel positive period construction.

**P012 (FREE; realization on a fixed carrier).** Let \(O,N\) be Hausdorff second-countable complex manifolds of the same finite dimension \(n\), and let \(X\) be Hausdorff. Suppose the two open embeddings \(\alpha:O\to X\), \(\beta:N\to X\) cover \(X\) and satisfy
\[
 \alpha(o)=\beta(n')\quad\Longleftrightarrow\quad
 \exists u\in U,\ o=u,\ n'=G(u),
\]
where \(U\subset O\), \(V\subset N\) are open and \(G:U\to V\) is a biholomorphism. The images of countable bases of \(O,N\) form a countable base of \(X\): intersect an open neighborhood of a point with a covering piece, and use a basic neighborhood within that piece. Thus \(X\) is second countable. Transport the charts of \(O,N\) along \(\alpha,\beta\). Chart transitions within a piece are holomorphic; mixed transitions are restrictions of \(G\) or \(G^{-1}\) composed with charts. This gives a complex atlas of dimension \(n\). Any other atlas making these same parameterizations local biholomorphisms has the same maximal atlas: near every point one parameterization supplies charts compatible with both. Equality of maximal atlases does not assert literal equality of arbitrary records used to present atlases.

**P012a (FREE; quotient realization and holomorphic projection).** The quotient gluing of \(O,N\) along \(G\) maps bijectively to \(X\) by the covering and exact intersection condition of P012, and continuously by P007. This bijection is open, because on each open piece it is an open embedding; its inverse is therefore continuous. It is biholomorphic, since it and its inverse are holomorphic on those pieces for the transported atlas. For a complex manifold \(B\) and holomorphic maps \(q_O:O\to B\), \(q_N:N\to B\) satisfying \(q_O=q_N\circ G\) on \(U\), the descended map \(p:X\to B\) is holomorphic. Indeed P007 gives its unique continuous descent, and \(p\alpha=q_O\), \(p\beta=q_N\) prove holomorphicity on the covering pieces. The quotient comparison commutes with these actual base maps.

**P013 (FREE; selected graphs and inverse maps on classes).** If \(f:B\to E\) is fixed, projection from \(\{(b,e):e=f(b)\}\) to \(B\) is a bijection with inverse \(b\mapsto(b,f(b))\). The inverse identities are substitution of the displayed equation. More generally suppose maps \(f:X\to Y\), \(g:Y\to X\) preserve equivalence relations and satisfy \(gf(x)\sim x\), \(fg(y)\approx y\). They induce inverse maps on the sets of classes: well-definedness follows from preservation of the relations, and the two identities follow by taking classes of the given identities. Three such pairs compose to an inverse pair by associativity. These elementary facts do not prove a recognition theorem for arbitrary objects of \(E\).

**P013a (FREE; maps through one normal form).** Let sets \(X_i\) have bijections \(\nu_i:X_i\to A\), with inverses \(q_i\). Define \(f_{ij}=q_j\nu_i\). Then
\[
 \nu_j f_{ij}=\nu_i,\qquad
 f_{jk}f_{ij}=q_k(\nu_jq_j)\nu_i=q_k\nu_i=f_{ik},\qquad
 f_{ii}=q_i\nu_i=I.
\]
In particular \(f_{ji}f_{ij}=I\). The fibre over each \(a\in A\) is the singleton \(\{q_i(a)\}\). If an independently described map \(g:X_i\to X_j\) satisfies \(\nu_jg=\nu_i\), applying \(q_j\) proves \(g=f_{ij}\). This last assertion verifies interpretation formulas once the normal-form theorem has been proved; it does not replace that theorem.

## The selected period datum and its actual assembly

**P014 (CHARGED; the normalized functions supplied by C3).** Let \(H\) be the marked simply connected parameter cover, with the native action of \(\Gamma\), and let the fixed scalar modular coordinate be the native one. C3 constructs the unique holomorphic function \(t:H\to\{\operatorname{Im}z<0\}\) with that modular coordinate and its specified lift, satisfying
\[
 t(a_1z)=\frac{t(z)-1}{t(z)},\qquad t(a_2z)=-\frac1{t(z)}.
\]
It constructs the unique holomorphic first affine function, with its prescribed cusp regularity, satisfying
\[
 u(a_1z)=\frac{1-u(z)}{t(z)},\qquad
 u(a_2z)=1+\frac{u(z)}{t(z)}.
\]
It constructs a unique normalized second affine function \(v_0\), satisfying
\[
 v_0(a_1z)-v_0(z)=2-\frac{6(1-u(z))^2}{t(z)},\qquad
 v_0(a_2z)-v_0(z)=-3-\frac{6u(z)^2}{t(z)}.
\]
Here cusp regularity means extension as a holomorphic function of the cusp coordinate \(q\); for the second equation it is \(v_0+t\) that extends, with value zero at \(q=0\). Every second affine solution with the same regularity is exactly \(v_0+c\), for a unique constant \(c\). These are C3 existence and uniqueness theorems, not assumptions of an additional analytic recognition principle.

**P015 (CHARGED; admissibility).** Write
\[
 d_0(z)=D(t(z),u(z),v_0(z)).
\]
C3 proves that its global minimum \(d_{\min}\) exists and is attained. For \(v_c=v_0+c\),
\[
 D(t(z),u(z),v_c(z))=d_0(z)+\operatorname{Im}c.
\]
It follows that strict positivity for every \(z\) is equivalent to
\(\operatorname{Im}c>-d_{\min}\): sufficiency uses the lower bound and necessity evaluates at a minimum point. Let
\[
 \mathcal A=\{c\in\mathbb C:\operatorname{Im}c>-d_{\min}\}.
\]
It is nonempty; \(c_*=i(1-d_{\min})\) belongs to it. Fix \(c\in\mathcal A\). The datum includes the fixed logarithmic lift of P014. Allowing that lift to change would change the marking and the meaning of \(c\).

**P016 (CHARGED; the plane and the open family).** Define
\[
 L_c(z)=L(t(z),u(z),v_c(z)).
\]
The native normalized quotient equations are
\[
 \Pi(a_1z)A_1=
 \begin{pmatrix}-1/t&0\\(1-u)/t&1\end{pmatrix}\Pi(z),\qquad
 \Pi(a_2z)A_2=
 \begin{pmatrix}1/t&0\\-u/t&1\end{pmatrix}\Pi(z).
\]
They follow by substituting P014 in the matrices of P003; every entry is an equality of rational expressions with \(t\ne0\). They prove \(L_c(a_i z)=A_iL_c(z)\) and the corresponding dual transport. P011 gives a real isomorphism in every fibre. Consequently the complex torus family is obtained from the real lattice family by these period maps, with the actual affine shifts included in its deck action. C3–C4 prove that this is the supplied open atlas and that the finite stabilizer actions and their fillings are holomorphic. The quotient factors are generally nonconstant; dropping them would not preserve equivariance.

**P017 (CHARGED; the full cusp germ and recovery of \(c\)).** On the fixed positive cusp lift write
\[
 \zeta(a_0z)=\zeta(z)+1,\qquad q=e^{2\pi i\zeta}.
\]
C3 gives holomorphic germs \(h,m,b_c\) such that
\[
 t=-\zeta+h(q),\qquad u=m(q),\qquad
 v_c=\zeta-h(q)+b_c(q),\qquad b_c(0)=c.
\]
The complete correction matrix is
\[
 C_c(q)=\begin{pmatrix}6m(q)&h(q)\\b_c(q)-h(q)&m(q)\end{pmatrix}.
\]
With \(B_0=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) the first block of the period matrix is \(-\zeta B_0+C_c(q)\). In particular
\[
 c=C_c(0)_{21}+C_c(0)_{12}.
\]
Thus the marked normalized plane determines \(c\): P008 recovers its entire graph matrix, hence \(v_c\), and subtraction of \(v_0\) recovers the constant. The cusp formula gives the same answer. Only \(c\) is a free parameter in this selected family; the full germ is nevertheless retained as a derived object, rather than replaced in the gluing formulas by its constant value.

**P017a (CHARGED; fixed-point parameter recovery).** Fix once and for all a point \(z_*\in H\), which exists since the parameter cover is the upper half-plane. For a selected plane let \(Z\) be its normalized graph matrix. Then
\[
 c=Z_{21}(z_*)-v_0(z_*).
\]
For an intrinsic presentation satisfying all the conditions in P014, graph inversion gives holomorphic entries; C3 uniqueness first identifies \(t\), then \(u\). Its second-affine uniqueness theorem gives a unique constant \(a\) with \(Z_{21}(z)=v_0(z)+a\) for every \(z\). Evaluation at \(z_*\) gives \(a=c\), and the same identity at any other point proves independence of \(z_*\). Strict nondegeneracy makes this recovered constant admissible by P015. Thus equal selected planes in the fixed marking give equal parameters, without taking a cusp limit. The full cusp receipt remains necessary for assembly and is still retained.

**P018 (FREE with CHARGED substitution; the affine untwisting).** Let \(E\) be a vector space over a characteristic-zero field, \(L\in\operatorname{End}(E)\) with \(L^2=0\), \(M=I+L\), and \(a\in E\). For scalar \(\zeta\), define
\[
 k(\zeta)=\zeta a+\frac{\zeta(\zeta-1)}2La.
\]
Then \(k(\zeta+1)=Mk(\zeta)+a\): expanding both sides gives \((\zeta+1)a+\zeta(\zeta+1)La/2\). Therefore translating the original affine fibre coordinate by \(-k(\zeta)\) makes the action linear. For a family of linear quotient maps satisfying \(\Pi(\zeta+1)M=\Pi(\zeta)\), the subtracted translation is \(\Pi(\zeta)k(\zeta)\). Its increment is \(\Pi(\zeta+1)a\), by the two displayed identities. For the native holomorphic application take \(E=\Lambda\otimes_{\mathbb Z}\mathbb C\), \(L=N_\Lambda\otimes1\), and \(a=c_0\). The covariance hypothesis is the logarithmic period formula of P017: the lower-left block of \(N_\Lambda\) is \(B_0\), which cancels the increment \(-B_0\) of the first period block. A convention that records the additive translation instead records its negative. This explicitly relates the polynomial lattice formula to the native affine-gauge formula.

**P019 (CHARGED; corrected cusp action).** After untwisting, the original first-block lattice vector \(j\in\mathbb Z^2\) acts in multiplicative coordinates by
\[
 (w,q)\longmapsto
 \left(w\,q^{-B_0j}
       \exp\!\left(2\pi i\,C_c(q)j\right),q\right),
\]
componentwise in the first entry. This follows by exponentiating the period \((-\zeta B_0+C_c(q))j\). Thus \(+B_0\) is the lattice monodromy label and \(-B_0\) is the logarithmic/toric translation label. The supplied toric action may index the same transformation by \(-j\); its accompanying correction is then reindexed as well. C5 extends this corrected action using the retained periodic \(A_2\) fan. The fan with its edge directions is marked data, not a consequence of the matrix \(M_0\) alone. In particular neither the affine shift nor the holomorphic unit factors may be silently discarded.

**P020 (CHARGED; the finite pieces).** The finite pieces use precisely the affine lifts with translations \(v_1/3,v_2/4\), and the standard cyclic base actions of orders \(3,4\). The permitted finite vectors in the smooth gauge category are \(v_i+r_ie_\delta\), with \(r_i\) taken modulo \(3,4\). This is the definition of that category, not a classification of arbitrary cyclic fillings. C4 proves holomorphicity, freeness of the total action, and compatibility of the shrinking/frame identifications with the open family. We retain those identifications in the completion diagram. Hence application of P007 to that diagram preserves the actual finite fillings and their lifts, not merely their monodromy conjugacy classes.

**P021 (CHARGED; make the cusp choice coherent).** For each \(c\in\mathcal A\), take the particular filled comparison chosen in the C6 construction, and denote it by \(\mathcal C_c\). Use its actual annulus and its restriction in the C6 diagram. C5 proves the full boundary-defect theorem for this comparison: its lifted boundary correction \(E\) obeys
\[
 E(s+1,r)=M_0E(s,r),
\]
so the defect is literally zero in the lattice, hence \(\sigma=(0,0)\) in P004. Multiplication of \(E\) by a real number between zero and one supplies the equivariant translation isotopy.

The C3 marked cusp receipt is also retained: it identifies the same constructed plane, logarithmic lift, affine shift, correction germ and positive primitive. Its independently chosen annulus need not be literally the annulus of \(\mathcal C_c\). When an annulus is required for the assembly, it is the one in \(\mathcal C_c\); its zero-defect receipt is supplied by the theorem applying to that very comparison. No equality between unrelated choices of radii is used.

**P022 (CHARGED; the C6 diagram on the closed carrier).** Let \(X_0\) be the retained closed native smooth carrier. C6 chooses from \(\mathcal C_c\) analytic center data \(D_c\). Its open part \(O\) has the constructed family atlas, its cap \(N\) the restricted corrected cusp atlas, and its base the marked compact base atlas. There are homeomorphisms \(K,H\) from the corresponding old topological pieces to these analytic pieces. With their fixed inclusions \(j_O,j_N\) into \(X_0\), put
\[
 \alpha=j_OK^{-1},\qquad\beta=j_NH^{-1}.
\]
They are open embeddings covering \(X_0\). The application of P012 has \(n=3\). The native carrier is Hausdorff and second countable; its open pieces inherit these properties, and the homeomorphisms \(K,H\) transport them to \(O,N\). C6 supplies the marked compact-base complex atlas and holomorphicity of both \(q_O,q_N\). No compactness of the parameter cover \(H\) of P014 is assumed. C6 also supplies open subsets \(U\subset O,V\subset N\), a biholomorphism \(G:U\to V\), the exact mixed-intersection equation in P012, and \(q_O=q_NG\). P012 now gives the atlas \(\mathcal J_c\) on the fixed carrier, and
\[
 p_{D_c}\alpha=q_O,\qquad p_{D_c}\beta=q_N.
\]
These equations are the base equations of the analytic comparison. The induced map from the quotient of this same diagram to \((X_0,\mathcal J_c)\) is a biholomorphism over \(p_{D_c}\); in particular it is a homeomorphism over that base. The construction does not require rebuilding the carrier as a new quotient.

**P023 (CHARGED; the amended projection statement).** The original radial smooth projection is \(p_0\). On the cap, the old height comparison has coordinate
\[
 \eta(t)=
 \begin{cases}
 \exp(-2\pi/|t|)\,t/|t|,&t\ne0,\\
 0,&t=0.
 \end{cases}
\]
The amended C6 comparison uses a common-height map with cap projection \(t\); its exterior comparison is extended so that the analytic overlap equation of P022 holds. C6 consequently gives \(p_D\), not an equality \(p_D=p_0\). The correct statement replacing an unqualified “over the original projection” is: the realization of the selected analytic gluing diagram is homeomorphic over its base to \((X_0,p_D)\), with the specified analytic parameterizations. Any theorem requiring a homeomorphism over \(p_0\) needs that extra commuting equation. For example a Leray comparison over \(p_0\) cannot be obtained simply by inserting the C6 homeomorphism into a theorem whose hypotheses require that equation.

**P024 (FREE; cited radial obstruction).** The radial function \(\eta\) in P023 is not a holomorphic coordinate change. More generally, for \(a>0\) and \(0<r<s\), the map \(t\mapsto e^{-a/|t|}t/|t|\) is not holomorphic on the annulus \(r<|t|<s\), by `ComplexGeometry.CuspFilling.radial_exponential_not_holomorphic` ([Lib/Geometry/Complex/Cusp/RadialObstruction.lean:32](~/hopf-stage3-algebra-K9-2/Lib/Geometry/Complex/Cusp/RadialObstruction.lean:32)). Taking \(a=2\pi\) excludes holomorphicity on any full punctured neighborhood of zero and hence excludes a holomorphic coordinate near zero. We use this cited annulus statement; no separate theorem about every nonempty open subset is needed. This observation does not say that the actual common-height cap comparison \(H\) of P022 fails to be smooth. It diagnoses the different radial formula; the amended construction has already replaced that formula where necessary.

**P025 (CHARGED; the named source analytic realization).** Define the selected source certificate \(\mathscr R(c)\) to consist of the fixed native lattice and affine data, \(c\) with its fixed logarithmic lift, the functions of P014–P015, the plane of P016, the complete cusp germ and C3 receipt, the C4 finite attachments, the chosen filled comparison \(\mathcal C_c\), the chosen data \(D_c\) with their comparison specification, and \((X_0,\mathcal J_c,p_{D_c})\). The list describes projections of one construction. It is not a product of independently selectable fields: \(D_c\) must be the data of the retained \(\mathcal C_c\), and its pieces must be the pieces just described. This is L4 at the stated level. Choosing \(\mathcal C_c,D_c\) as functions of \(c\) uses the already landed selections. No continuity or holomorphic dependence of those choices on \(c\) is asserted or needed.

**P026 (FREE application; identified presentations).** An identified presentation of the retained diagram has specified isomorphisms \(\epsilon_i:X_i'\to X_i\) of its pieces to those of P025, preserving their marks and commuting with the overlaps. Between two presentations of the same retained datum, the comparison on a piece is \((\epsilon_i')^{-1}\epsilon_i\); it is the unique map making the triangle with the fixed piece commute. Call two presentations equivalent when these marked comparison maps exist. Their overlap equations follow by composing the two given overlap equations. Identity, inverse and composition of these maps prove reflexivity, symmetry and transitivity; P007 gives the corresponding inverse maps of the realized spaces. The comparisons are retained, not inferred from bare invariants. In the analytic case the piece maps are biholomorphic; in the smooth filling application use the truncated annular diagrams for which K5 supplies smooth comparisons. This definition does not demand a fixed formula on the entire punctured cap.

Fix a set of admitted presentation carriers containing the canonical ones. In the following definitions \(W_i^{\mathrm{sel}}\) always means the set of equivalence classes of the indicated representatives. Two representatives are equivalent only if they have the same \(c\) in the fixed zero-residue frame and the same retained datum, and their specified identifications with that datum induce the commuting comparisons described above. In \(W_4^{\mathrm{sel}}\) we also quotient by the simultaneous splitting changes of P006. We do not quotient by arbitrary marked isomorphisms, integer frame changes, or arbitrary filling equivalences. An identified copy on another carrier is handled by transport along its given identification; it is not necessary to form a set of all copies. The allowed structures and maps on the fixed set of carriers form a set, so each of these quotients is a set.

## Four selected certificates and all six functions

**P027 (CHARGED; the selected Noether certificate \(W_4^{\mathrm{sel}}\)).** Fix the native completed marked filling context \(F_0\) with its zero representative, including the actual affine lifts, the finite and cusp attachments, the fan and the retained identifications. A selected Noether representative is
\[
 (c,s,R,\eta,(k_i,\ell_i),F_0),
\]
where \(c\in\mathcal A\), \(\gamma(s)=1\), and all the other algebraic entries are extracted from the fixed marked extension by P005. If a reconstructed copy of the extension is used, its isomorphism to that extension is retained. Take classes under P006 and the induced identified presentations of \(F_0\). These classes form \(W_4^{\mathrm{sel}}\). The symbol is not the old arithmetic predicate \(|p|=1\); it contains the full Noether complement and the completion context.

**P028 (CHARGED; the selected filling certificate \(W_5^{\mathrm{sel}}\)).** A representative of \(W_5^{\mathrm{sel}}\) is \((c,F_0)\), allowing identified marked presentations of \(F_0\) as in P026. Take the classes specified in P026. Each representative retains the marked extension, affine action, fillings, \(c\) and logarithmic lift. It is not merely a smooth diffeomorphism class. The analytic selection \(\mathscr R(c)\) is determined by this context and the fixed supplier functions, although its full expanded record need not be stored in this interface.

**P029 (CHARGED; the selected period certificate \(W_6^{\mathrm{sel}}\)).** A representative is \((c,F_0,L_c)\); take the classes specified in P026, with the C3 receipt and its relation to the chosen assembly retained as in P021. Equivalent identified presentations carry the lattice and the plane together. One may equivalently specify a holomorphic transverse isotropic plane whose normalized entries satisfy all of P014 and the constant \(c\) normalization. By P009 its entries are holomorphic; the C3 uniqueness theorems first force \(t\), then \(u\), then \(v_c\). It is therefore the same selected plane. The word “all” matters: equivariance and a pointwise inequality alone are not substituted for these conditions.

**P030 (CHARGED; the selected analytic certificate \(W_7^{\mathrm{sel}}\)).** A representative consists of \((c,F_0,t,u,v_c,\mathscr R(c))\), allowing identified realizations of the same selected diagram; take the classes specified in P026. The analytic realization includes the embeddings of its pieces; equivalence is the biholomorphism induced by commuting piece identifications. The coordinates are the native kernel graph coordinates. A chart for the upper graph convention is supplied in P041–P043. We do not identify arbitrary independent choices of a completed cusp comparison merely because they have the same boundary monodromy. Only the fixed choice or its retained comparison is used here.

**P030a (CHARGED; one normal form for the four selected classes).** For \(i=4,5,6,7\), let \(\nu_i:W_i^{\mathrm{sel}}\to\mathcal A\) send a class to its parameter. This is well-defined by P026. Define \(q_i(c)\) to be its canonical class: for \(i=4\), use \(s=v_1\) and P006b; for \(i=5\), use \((c,F_0)\); for \(i=6\), use \((c,F_0,L_c)\); for \(i=7\), use \((c,F_0,t,u,v_c,\mathscr R(c))\). These representatives belong to the admitted carriers and satisfy the respective definitions, by P006b and P014–P025. Thus \(\nu_iq_i(c)=c\).

Conversely every representative of \(W_4^{\mathrm{sel}}\) is compared to the canonical one by the unique change \(v_1-s\) of P006a, together with its retained identification to the marked extension and the coherent K4 comparisons of the filling pieces. Every representative of \(W_5^{\mathrm{sel}}\) is compared to \((c,F_0)\) by its specified identification. For \(W_6^{\mathrm{sel}}\), the three C3 uniqueness results and P017a give the selected plane at that same parameter; its specified identifications compare the retained cusp and filling data. For \(W_7^{\mathrm{sel}}\), graph inversion recovers exactly the triple, and the representative's piece identifications to the selected completion induce a biholomorphism by P007 and P012a. Their overlap equations make it the required comparison. No independent completion diagram is identified by this argument. Hence \(q_i\nu_i(x)=x\) as a class in all four cases, proving that each \(\nu_i\) is a bijection with inverse \(q_i\).

**P031 (CHARGED; the six functions through the normal form).** For \(i=4,5,6\), define
\[
 f_{i,i+1}=\nu_{i+1}^{-1}\circ\nu_i=q_{i+1}\nu_i,
 \qquad
 f_{i+1,i}=\nu_i^{-1}\circ\nu_{i+1}=q_i\nu_{i+1}.
\]
These are the six functions \(f_{45},f_{54},f_{56},f_{65},f_{67},f_{76}\). P030a proves totality and well-definedness on the specified sets of classes. The following evaluation formulas identify them with reconstruction, selection, normalization and realization; they are part of the assertion, not merely names for bijections.

**P032 (CHARGED; reconstruction and extraction evaluation).** On a Noether representative, reconstruct the action and finite vectors on \(K\oplus\mathbb Z\) by P005, transport the actual affine and filling data by the K4 comparison, and retain \(c\). Its class is \(q_5(c)\), because the reconstruction is identified with \(F_0\) by \(r_s\) and the retained piece comparisons. Thus this operation is exactly \(f_{45}\). On a filling representative, first use its specified identification with \(F_0\), then extract using the canonical section \(v_1\); the result is \(q_4(c)\), so this operation is \(f_{54}\). Extraction at any other section is equivalent by P006a. In particular the old display at \(e_\gamma\) is related by \(v_1-e_\gamma\), without changing the class. No cocycle representative is chosen independently of its finite vectors. The K4 comparison carries the affine lifts and fillings, and its uniqueness on pieces and splitting coherence are exactly those used in P030a.

**P033 (CHARGED; period selection and forgetting evaluation).** On canonical representatives the middle functions have values
\[
 f_{56}([c,F_0])=[c,F_0,L_c],\qquad
 f_{65}([c,F_0,L_c])=[c,F_0].
\]
Indeed these right sides are \(q_6(c)\) and \(q_5(c)\). The first uses C3's constructed plane and its receipt. For an intrinsic plane presentation, the C3 uniqueness argument of P030a identifies it with that same selection. Transport through an identified presentation uses its retained marked isomorphisms and the unique graph matrix. Thus both formulas give the functions of P031 on every class.

**P034 (CHARGED; graph inversion and realization evaluation).** For a selected plane, apply P009 and read
\[
 t=Z_{12},\qquad u=Z_{22},\qquad v=Z_{21},\qquad Z_{11}=6u.
\]
The last equation is isotropy by P011. P017a recovers \(c\), and C3 uniqueness makes the triple precisely \((t,u,v_c)\). Apply the retained C3–C6 construction to these functions, with its fixed comparison selection. Its class is \(q_7(c)\), proving
\[
 f_{67}([c,F_0,L_c])=[c,F_0,t,u,v_c,\mathscr R(c)].
\]
Conversely taking the kernel of the normalized quotient gives the class \(q_6(c)\), so
\[
 f_{76}([c,F_0,t,u,v_c,\mathscr R(c)])=[c,F_0,\ker\Pi(t,u,v_c)].
\]
The common selected context is retained when the expanded assembly is forgotten. P008–P010 give graph uniqueness and independence of quotient row frame; P026 handles identified presentations. Upper coordinates require the full K7 marking dictionary described below, not an isolated change of inequality.

**P035 (CHARGED; all adjacent inverse identities).** Apply P013a to the four bijections of P030a. For \(i=4,5,6\),
\[
 f_{i+1,i}f_{i,i+1}=q_i\nu_{i+1}q_{i+1}\nu_i=q_i\nu_i=I,
 \qquad
 f_{i,i+1}f_{i+1,i}=q_{i+1}\nu_iq_i\nu_{i+1}=I.
\]
This one calculation gives all six adjacent identities. The evaluation proofs P032–P034 show what these identities mean geometrically. In particular the last pair uses the same selected analytic completion, whose identity piece maps induce the identity realization map by P007; it does not compare independently chosen fillings from their monodromy alone.

**P036 (CHARGED; selected native round-trip theorem).** The six functions give bijections
\[
 W_4^{\mathrm{sel}}\ \rightleftarrows\
 W_5^{\mathrm{sel}}\ \rightleftarrows\
 W_6^{\mathrm{sel}}\ \rightleftarrows\
 W_7^{\mathrm{sel}}.
\]
Each adjacent pair is inverse. The forward composite is \(q_7\nu_4\), and the reverse composite is \(q_4\nu_7\), by P013a. Their two composites are \(q_4\nu_4=I\) and \(q_7\nu_7=I\). On representatives, the comparisons are the simultaneous splitting maps and the retained filling identifications; on their classes the identities are literal. The comparison commuting with the fixed piece identifications is unique by P007, so a return comparison inducing the identity on those pieces is itself the identity.

Each map satisfies \(\nu_jf_{ij}=\nu_i\). Every remaining part of the retained datum is a specified function of this parameter and the fixed context, or is transported by the stated marked comparison. Thus the six maps preserve \(c\), its logarithmic lift, the signed native marking, the full cusp defect, the corrected germ, the finite vectors and the selected completion context. P006, P017, P021 and P032–P034 give the respective evaluation equations. No homology, Leray, sphere-recognition, D2 or theta-recognition assertion occurs. This proves the retained-certificate content of A03 Theorem 2.9 and A05 §2.8, with the amended projection of P023 and the native sign convention.

**P037 (CHARGED; the size of the selected assertion).** For fixed \(c\) and the fixed native context, the fibre \(\nu_i^{-1}(c)\) is the singleton \(\{q_i(c)\}\), by P030a. Allowing \(c\) to vary identifies each of the four class sets with \(\mathcal A\). The fixed-point formula P017a recovers the parameter from a plane-only presentation, with independence of the point proved by C3 uniqueness. This is a consequence of selection, not a classification of unmarked analytic centers by \(\mathcal A\). Here \(c\) is read in the fixed zero-residue frame; a different frame is recorded with its transport. Passing to the unframed gauge of P045 changes the quotient and is not part of these bijections. In particular distinct parameters have not been proved to yield nonisomorphic spaces after forgetting the marks.

**P038 (CHARGED; adding an actual smooth filling comparison).** Suppose a presentation \(F\) is equipped with a K5 smooth comparison \(h:F\to F_0\) in its admitted category, including the prescribed annular agreement. Transport the certificate to \(F_0\), apply the six maps, and transport back. The resulting return map is \(h^{-1}Ih=I\). For analytic decorations this transport means pulling back the selected atlas along \(h\). It makes \(h\) biholomorphic for that pulled-back atlas by definition; it says nothing about an independently supplied atlas on \(F\). A residue-normalizing shear transports the coordinate value of \(c\) by P045; this paragraph does not keep the old raw value fixed in a changed frame. K5 is used only in its smooth annular category.

**P038a (CHARGED; the analytic target of a comparison).** For two comparisons \(h_1,h_2\) landing in the same retained analytic certificate \(\mathscr R(c')\), their transition \(h_2^{-1}h_1\) is biholomorphic between the respective pulled-back atlases and commutes with their identifications to that certificate. Hence the identities descend to the equivalence relation of P026. Indeed each \(h_i\) is biholomorphic to that one target, and \(h_2(h_2^{-1}h_1)=h_1\) is the required triangle. If different frame transports give different \(c'\), or different selected completion diagrams, K5 alone supplies no such analytic comparison; retain an explicit compatible comparison of those analytic diagrams before making that identification. For each separately retained comparison, the conjugated round trip remains the identity. A supplied comparison between different targets can be composed with the \(h_i\), but does not enlarge P026's equivalence relation, which fixes the zero-residue parameter; any enlarged quotient must declare that additional relation.

**P039 (CHARGED; forgetting to an analytic realization).** An analytic realization of the fixed closed carrier is a complex charted-space structure on \(X_0\), together with its complex manifold property. Forgetting from the canonical certificate \(\mathscr R(c)\) gives exactly the atlas \(\mathcal J_c\) of P022 and its manifold proof. For a class of identified selected presentations, first recover \(c\), then choose this same fixed-carrier realization. This defines a function on classes because \(c\) is invariant. It avoids the incorrect assertion that arbitrary compatible atlas records must be equal. At \(c_*=i(1-d_{\min})\), the value is the canonical C6 N19 realization. The richer source certificate retains the functions, projection, cusp receipt and attachments; the forgetful target deliberately does not.

**P040 (CHARGED; relation to the endpoint).** The six functions and the forgetful map need no hypothesis concerning the homology of \(X_0\). The native topological endpoint additionally takes the remaining homology receipt \(H_k(X_0;\mathbb Z)=0\) for \(2\le k\le5\). Nothing here supplies that receipt or strengthens the endpoint to a diffeomorphism with a sphere. In particular no assertion concerning the group of homotopy six-spheres is used.

## The convention dictionary and what the larger quotient would require

**P041 (CHARGED; the sign involution).** The integral marking change is
\[
 J=\begin{pmatrix}
 -1&0&0&0\\-6&0&-1&0\\6&-1&0&0\\0&1&1&1
 \end{pmatrix}.
\]
It satisfies \(J^2=I\), \(JA_i=A_i^{-1}J\), \(\gamma J=-\gamma\), \(\det J=1\), and
\(Q_\Lambda(Jx,Jy)=-Q_\Lambda(x,y)\). These identities can be checked by multiplying the displayed matrices and evaluating the six independent coefficients of the alternating form. The final block of \(\Pi(t,u,v)J\) is
\(\left(\begin{smallmatrix}-t&0\\1-u&1\end{smallmatrix}\right)\), whose inverse is
\(\left(\begin{smallmatrix}-1/t&0\\(1-u)/t&1\end{smallmatrix}\right)\).
Normalization therefore gives
\[
 \mathcal I(t,u,v)=
 \left(\frac1t,\ 1+\frac{u-1}{t},\
       -v-6+\frac{6(1-u)^2}{t}\right).
\]
Applying it twice gives the identity by substitution. If \(a=\operatorname{Im}t\ne0\), then
\[
 \operatorname{Im}(1/t)=-a/|t|^2,\qquad D(\mathcal I(t,u,v))=-D(t,u,v).
\]
For the second identity, use
\[
 \operatorname{Im}(w^2/t)
 =\frac{(\operatorname{Im}w)^2}{a}
  -\frac{|t|^2}{a}\bigl(\operatorname{Im}(w/t)\bigr)^2
\]
with \(w=1-u\), then substitute into the definition of \(D\). The displayed auxiliary identity follows by writing \(t=x+ia,w=y+ib\) and expanding both sides. This proves the sign change without an orientation guess.

**P042 (CHARGED; the marking changes with the coordinates).** The upper convention uses the inverse finite generators. Its peripheral product is
\[
 (a_1^{-1}a_2^{-1})^{-1}=a_2a_1=a_1^{-1}a_0^{-1}a_1.
\]
Thus even the based peripheral comparison includes the displayed conjugation. For finite residues, \(Jv_1=-v_1-2e_\delta\), \(Jv_2=-v_2\), and \(Je_\delta=e_\delta\); using inverse lifts changes their labels to
\[
 (r_1,r_2)\longmapsto(2-r_1,-r_2)
 \quad\text{in }\mathbb Z/3\oplus\mathbb Z/4.
\]
These follow by applying \(J\) to the marked finite vectors and then taking the inverse generator. The character and form reverse sign as in P041. Although \(\det J=1\), this is not an identity of the original signed marked context.

**P043 (CHARGED; the corrected paper statement).** In the frozen native kernel convention the true inequalities are
\(\operatorname{Im}t<0\), \(D>0\). The paper prints the native integral data and demands `D < 0`; with the native generators `a_i` this combination is inconsistent, since the unique scalar lift has `Im t < 0`. It becomes correct when the generators are read as `a_i⁻¹` and the data are transported by P041–P042 (in particular the zero-residue label becomes `(2,0)`). The paper must state its generator convention or adopt the native one. Thus the paper is under-determined as printed. The upper-half-plane version is true after the full involution P041–P042, giving \(\operatorname{Im}(1/t)>0\) and the negative discriminant, together with the transported generators, character, form, affine lifts and cusp marks. If a row plane is used, it is the annihilator of P008 in the dual carrier. The round-trip theorem transports across this dictionary by conjugation of its six maps.

**P044 (CHARGED; the three covers).** The marked orbifold cover includes elliptic fixed points. The regular punctured cover removes them before taking the free quotient, and the universal cover of the regular punctured base is a third object. K7 supplies their comparison maps and the based meridian dictionary. C4's finite fillings return across the deleted points using the actual finite affine actions. Therefore a functional equation on the orbifold cover is not, without these comparison maps, a statement on a free universal regular cover. The selected certificate retains the first cover and uses the dictionary when a second description is requested.

**P045 (CHARGED; the coupled smooth gauge).** For \(z\in\mathbb Z\), let
\[
 S_z=I-z\,e_\delta\otimes\gamma.
\]
Then
\[
 (r_1,r_2,c)\longmapsto(r_1-z,\ r_2+z,\ c+z).
\]
The residue formulas use \(\gamma(v_1)=1,\gamma(v_2)=-1\). For the period formula multiply matrices:
\[
 \Pi(t,u,v_c+z)S_z=\Pi(t,u,v_c).
\]
Since \(z\) is real, admissibility is unchanged. To normalize both residues choose \(z\equiv r_1\pmod3\), \(z\equiv-r_2\pmod4\). The solutions are
\(z=4r_1+3r_2+12k\); direct reduction modulo \(3,4\) proves this, and divisibility by both coprime moduli proves uniqueness modulo \(12\). In the zero-residue frame the stabilizer is \(12\mathbb Z\). Thus a larger unframed quotient acts on the analytic parameter together with the residues. One cannot normalize the residues by these shears while declaring the raw constant \(c\) and the original frame unchanged. Since every gauge translation of `c` is an integer, the function `c ↦ e^{2πic}` is invariant under the coupled action, whereas `c` itself is not; the zero-residue frame determines `c` only modulo `12ℤ`, and `e^{2πic}` determines it only modulo `ℤ`. A scalar modulus built from `e^{2πic}` can therefore be fixed simultaneously with the filling-gauge quotient; the datum `(c, logarithmic lift)` cannot, which is why P026 fixes the frame.

**P045a (FREE; the integer-translation invariant).** For every \(c\in\mathbb C\) and \(z\in\mathbb Z\), \(e^{2\pi i(c+z)}=e^{2\pi ic}e^{2\pi iz}=e^{2\pi ic}\), since \(e^{2\pi iz}=1\).

**P046 (CHARGED; what smooth LR now proves).** K5 has proved the needed restriction calculation for its specified annular translation attachments. Its gauge relation is generated by the stated global and cap translations and the relative annular extensions. Two admitted attachments are gauge equivalent exactly when their first defect coordinates agree. Consequently every admitted attachment of signed charge \(-1\) has a smooth comparison to the retained zero representative. That comparison is over the literal smooth projection \(p_0\) and preserves the stated orientation and strata. The second defect coordinate is removed by a proved allowed gauge; it is not deduced to be zero from the charge equation. Thus the old memo's missing smooth restriction theorem is no longer missing for this precise category. This is not a holomorphic extension theorem.

**P047 (FREE local obstruction with CHARGED application; keep the annular qualification).** A nonzero central shear need not extend by its literal formula across the entire punctured toric cap. In a standard cone chart write \(u_0=\xi_1,u_1=\xi_2,t=\xi_0\xi_1\xi_2\). The relevant angular factor of the shear is
\[
 \exp\!\left(2\pi iz\,\frac{\log|\xi_2|}{\log|t|}\right).
\]
Put \(\phi_z(\alpha)=e^{2\pi iz(1-\alpha)}\). For \(0<\alpha<1\), the shear sends the path \((1,r^\alpha,r^{1-\alpha})\) to \((\phi_z(\alpha),r^\alpha,r^{1-\alpha}/\phi_z(\alpha))\). Thus its image tends to \((\phi_z(\alpha),0,0)\), while every original path tends to \((1,0,0)\). For \(z\ne0\), choose \(\alpha=1/2\) and \(\alpha'=1/2+1/(4|z|)\); both are in \((0,1)\) since \(z\) is a nonzero integer, and their phases differ by the factor `φ_z(α')/φ_z(α) = e^{−πi sgn(z)/2} ≠ 1`. The varying phase is therefore in the nonvanishing first coordinate.

If a translating deck element identified the two limit points, it would stabilize their toric orbit, hence the edge with vertex set \(\{(1,0),(0,1)\}\). A translation of \(\mathbb Z^2\) preserving this finite nonempty set is zero: iteration of any nonzero translation would give infinitely many distinct vertices. The zero translation acts identically, and the toric chart is injective. The limit points are therefore distinct in the cap quotient. Its Hausdorff property gives uniqueness of a continuous image limit, a contradiction. Hence the literal formula cannot be continuously extended there. A relative smooth extension on a prescribed truncated annulus may change the formula farther inside; K5 proves that extension. There is no contradiction, and no justification for strengthening its conclusion to equality on the whole punctured cap.

**P048 (FREE; cited translation components).** Let \(E\) be a finite-dimensional real vector space, \(\Lambda\subset E\) a discrete full lattice, and \(M\in\operatorname{GL}_{\mathbb R}(E)\) satisfy \(M\Lambda=\Lambda\). Continuous translation sections \(\bar b(s+1)=M\bar b(s)\), modulo jointly continuous translation isotopies, are classified by \(C=\Lambda/(I-M)\Lambda\); the class is the defect of any lift, modulo \((I-M)\Lambda\). The precise continuous results are `ComplexGeometry.translationClass_zero_iff` ([Lib/Topology/MappingTorus/TranslationDefect.lean:264](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:264)), `ComplexGeometry.translationClass_isotopy_iff` ([Lib/Topology/MappingTorus/TranslationDefect.lean:355](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:355)), `ComplexGeometry.translationClass_surjective` ([Lib/Topology/MappingTorus/TranslationDefect.lean:490](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:490)). For smooth sections and jointly smooth isotopies the corresponding landed results are `MappingTorus.LatticeModel.Data.defect_zero_smooth_iff` ([Lib/Topology/MappingTorus/TranslationDefect.lean:1046](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:1046)), `MappingTorus.LatticeModel.Data.smoothIsotopic_iff` ([Lib/Topology/MappingTorus/TranslationDefect.lean:1251](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:1251)), `MappingTorus.LatticeModel.Data.defect_surjective_smooth` ([Lib/Topology/MappingTorus/TranslationDefect.lean:1119](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:1119)). These citations include the zero-class criterion, equality of classes for any pair of sections, and surjectivity; no classification proof is repeated here.

**P048a (FREE; cited restriction quotient).** The translation-isotopy class group is \(C\), by `MappingTorus.LatticeModel.Data.isotopyClassEquiv` ([Lib/Topology/MappingTorus/TranslationDefect.lean:1287](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationDefect.lean:1287)). For boundary class images \(I_O,I_N\subset C\), the further orbit set is \(C/(I_O+I_N)\), using the additive quotient criterion `QuotientAddGroup.eq_iff_sub_mem` ([.lake/packages/mathlib/Mathlib/GroupTheory/QuotientGroup/Defs.lean:145](~/hopf-stage3-algebra-K9-2/.lake/packages/mathlib/Mathlib/GroupTheory/QuotientGroup/Defs.lean:145)); an admitted subset contributes its image in that ambient quotient. This is the relation generated by piece translations and boundary isotopy, not a claim that every intermediate move stays in the admitted subset or that the attaching maps agree exactly. In K5's admitted native annular category the classification is already `Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_orbits` ([Center/Native/Algebra/SmoothFillingGauge.lean:6126](~/hopf-stage3-algebra-K9-2/Center/Native/Algebra/SmoothFillingGauge.lean:6126)), which identifies gauge equivalence with equality of the first defect coordinate. No new restriction-quotient theorem is required here.

**P048b (FREE condition with CHARGED application; cited exact annular agreement).** Exact equality on an attaching annulus additionally requires relative extension of zero-defect translations in the stated category. The precise cited theorem is `TranslationRestriction.exact_on_subset` ([Lib/Topology/MappingTorus/TranslationRestriction.lean:35](~/hopf-stage3-algebra-K9-2/Lib/Topology/MappingTorus/TranslationRestriction.lean:35)): its hypothesis \(h_{\mathrm{kernel}}\) says that every zero-defect boundary translation agrees on the specified subset with the restriction of a piece translation; a boundary translation whose class is in the restriction image then agrees there with a piece translation. K5 supplies the native smooth annular application through `Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.smooth_normal_form` ([Center/Native/Algebra/SmoothFillingGauge.lean:6071](~/hopf-stage3-algebra-K9-2/Center/Native/Algebra/SmoothFillingGauge.lean:6071)) and `Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt` ([Center/Native/Algebra/SmoothFillingGauge.lean:6778](~/hopf-stage3-algebra-K9-2/Center/Native/Algebra/SmoothFillingGauge.lean:6778)), yielding P046. No analogous conclusion for a larger or holomorphic category follows from the abstract quotient formula alone. For example, if \(E=\mathbb R\), \(\Lambda=\mathbb Z\), \(M=1\) and only identity piece translations are allowed, distinct constant boundary rotations all have class zero but cannot be identified as attachment maps by those piece maps. They are equivalent once boundary isotopy is allowed.

**P049 (scope statement; larger smooth quotient).** For the paper's coarse quotient restricted exactly to K5's admissible finite vectors and annular translation attachments, smooth LR is already supplied by P046. To claim a theorem for a larger class of smooth fillings, one must first define that class and its equivalences, prove reduction to these annular translation attachments, or compute the additional components and their restrictions. The actual filling comparison must be retained until that theorem is proved. These are descriptions of what a different theorem would need, not new hypotheses of P036. In particular we neither import D2 nor rename an unspecified D2 as an assumption.

**P050 (scope statement; larger analytic quotient).** An equivalence for arbitrary analytic sources additionally needs a recognition theorem that brings their marked period data into P014–P015, and comparison of their completed finite and cusp fillings with the selected ones by biholomorphisms agreeing on the overlaps. The latter is holomorphic LR; smooth LR does not supply it. If comparison choices themselves are forgotten, one also needs independence of the resulting marked realization, or one must retain their actual comparisons. If residues or frames are forgotten, the coupled action P045 and the full marking changes P041–P044 must be included in the equivalence relation. The invariant \(e^{2\pi ic}\) of P045a descends through the integer-shear action; it alone does not determine the residue frame or prove these larger analytic recognition and comparison statements. Finally every assertion “over the base” must name the projection and supply its commuting equation, especially if it means \(p_0\) instead of \(p_D\). P036 asserts none of these larger recognition or independence theorems.

**P051 (scope statement; do not truncate the completion data).** The full germ and the marked fan occur in the action P019 and its extension. A constant term or a first jet does not determine a general holomorphic germ: adding \(q^2\) to an entry preserves both while changing that germ. This elementary observation does not say that such modified germs satisfy the selected global equations, nor that their completed spaces are pairwise nonisomorphic. It explains why forgetting the germ in a larger category would require a theorem. Within the selected family C3 determines it from \(c\), so no extra free germ parameter is introduced.

**P052 (CHARGED; exact logical conclusion).** The six functions are total on the retained selected domains. Their inverse identities follow through the single normal form of P030a and P013a; its proof uses extension reconstruction, C3 uniqueness, graph inversion and uniqueness of maps on the retained gluing diagram. Their analytic forgetful image is the constructed family on the fixed carrier; its distinguished member is C6 N19. Their smooth filling invariance uses the actual K5 comparisons in their proved category, with analytic comparison-choice independence only as qualified in P038a. No datum has been reconstructed from a naked monodromy matrix, an absolute charge, or an unspecified analytic isomorphism class. The remaining larger-quotient statements P049–P051 are outside the theorem, not premises concealed in it.

**P053 (sources and proof boundaries).** The elementary FREE assertions P005–P013, P018, P024 and P048 were proved here in the generality used. They need no appeal to a theorem number whose hypotheses might differ. The analytic existence, regularity and completed comparisons are the precise accepted C3–C6 and K4–K7 results listed in P002, with frozen external records in the decomposition. The research memos motivate the question and its wording; none is used as an authority for a missing proof. In particular the old analytic construction is not an input. The changes required in the paper are the signed convention of P043, the projection statement of P023, the selected domain of P036, the annular category of P046–P047, and the coupled quotient action of P045.
