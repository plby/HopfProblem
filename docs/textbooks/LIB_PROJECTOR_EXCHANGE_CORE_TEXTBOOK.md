# K2 — accepted canonical ordinary mathematical proof

Model: GPT-6 (Codex). Reasoning effort: xhigh.
Acceptance date: 2026-10-21.

Accepted after the independent mathematical review's verdict
**ACCEPT WITH LISTED CORRECTIONS**, with all six numbered corrections incorporated.

Original draft: [LIB_PROJECTOR_EXCHANGE_CORE_TEXTBOOK_DRAFT.md](LIB_PROJECTOR_EXCHANGE_CORE_TEXTBOOK_DRAFT.md),
SHA-256 0795d45f9732d8867cec225bfd22e3c3a5164cfb097763d4b5950ed99c7368a7.
Independent review: [LIB_PROJECTOR_EXCHANGE_CORE_TEXTBOOK_REVIEW.md](LIB_PROJECTOR_EXCHANGE_CORE_TEXTBOOK_REVIEW.md),
SHA-256 74fed45737e0e51489b6bd0925b06f798a3f437c0763c83c9ad8d60b00ffa7f5.

1. Named the actual paper section and K4 N7 consumer, made the native
   subquotient, pairing, and conditional application explicit, and replaced
   the detached hypothesis-register link with a self-contained hypothesis list
   (P001–P002c, P027).
2. Restricted the orientation definition and integral normal-form statement
   explicitly to rank-two lattices (P001, P010).
3. Defined the representation into the endomorphism algebra whose image is
   being taken, and stated its image as a canonical isomorphism (P008).
4. Expanded the polynomial products, inverse identities, and positive and
   negative integer-power calculations (P011–P011a).
5. Distinguished arbitrary linear intertwiners from the exactly two
   intertwining isomorphisms (P018–P019).
6. Replaced the ambiguous ring-module torsion-freeness shortcut by the
   condition on multiplication by two on the underlying additive group, and
   justified scalar-extension injectivity for lattices (P024–P024a).

Rejected corrections: **none**. All original labels P001–P027 and equation
numbers (1)–(27) are retained. Added sublabels: P002a, P002b, P002c, P011a,
P018a, P024a. The original draft and review are preserved unchanged.
This header supersedes the draft status and freezes the corrected ordinary
mathematics only; it does not certify formal signatures or Lean proofs.
The native specification records conditional applications and K4 obligations,
not additional inputs to the FREE results.

---

# Projector–exchange algebras and integral triangle pairs

**P001 — FREE; conventions.** All matrices act on columns and products apply the
rightmost map first. Throughout the module statements, $R$ is a commutative ring
with identity, $E$ is a unital $R$-module, and $I$ denotes its identity map.
These are explicit additional scope conventions: neither freeness, finite rank,
faithfulness, nor invertibility of $2$ is assumed there. A lattice means a
finitely generated free abelian group; the triangle classification is over
$\mathbb Z$, in rank two. An orientation of a rank-two lattice $E$ is a
choice of generator of the infinite cyclic group $\bigwedge^2_{\mathbb Z}E$,
declared positive. The ordered generators are retained: the peripheral
operator is always $g_\infty=(g_3g_4)^{-1}$, and the core nilpotent is always
$n=g_3g_4-I$. Orientation compatibility will be stated, not obtained by changing
the sign of a generator. All theorem statements below are FREE. The following
native consumer specification is CHARGED and is not an input to their proofs.

**P002 — FREE; inputs and outputs.** The first input is a module with endomorphisms
$P,F$ satisfying
\[
 P^2=P,\qquad F^2=I,\qquad FPF=I-P.                    \tag{1}
\]
The second, alternative input is a rank-two lattice with an ordered triangle pair
as defined in P013. There are no predecessor results from other packets.
The outputs, with stable references, are:

| Output | Statement | Paragraphs |
|---|---|---|
| O1 | Exchange decomposition, matrix units, and the universal $R$-algebra $M_2(R)$ | P003–P009 |
| O2 | Exact-order triangle and its polynomial inverse, with the sign forced by $g_3^3=I$ | P010–P017 |
| O3 | Integral conjugacy, ambiguity exactly $\pm I$, and the two orientation classes | P018–P020 |
| O4 | Rank and nilpotent obstructions, and $\bigl(F(2P-I)\bigr)^2=-I$ | P022–P026 |

P021 also identifies the abstract triangle image and a nontrivial kernel word.
The estimates for formalization are 0.5–1.5 weeks for O1–O4 together; this text
supplies ordinary mathematical proofs, not Lean declarations.

**P002a — CHARGED; native consumer specification and carrier.** The intended
downstream receipt is K4, CENTER_NATIVE_NOETHER_COMPLEMENT, output N7, the native
core flag and its ordered action. The relevant section of S6-three-steps-V8.tex
is “The lattice, monodromy, and conserved form,” equations eq:T12, eq:T0,
eq:A12 and eq:M0 (source lines 458–560). That section gives the full native
actions; the present packet supplies the general algebra used on their rank-two
subquotient. No theorem of K4 or another K-packet is assumed here.

K4 must construct $U_V=\langle\gamma,u,w\rangle/\mathbb Z\gamma$, with ordered
basis $(\bar u,\bar w)$, and identify the induced operators
$\bar T_1,\bar T_2,\bar T_0$ with the three matrices
$g_3,g_4,g_\infty$ in (16).

**P002b — CHARGED; conditional native core conclusion.** Under the identified
native inputs of P002a, the intended future native core statement asserts that
there is a unique pair $P,F\in\operatorname{End}_{\mathbb Z}(U_V)$ satisfying
(1) and recovering $\bar T_1,\bar T_2$ by (12). It is
\[
 n=\bar T_1\bar T_2-I,\qquad P=n\bar T_2,\qquad
 F=\bar T_2(2n\bar T_2-I).
\]
Its matrices are $P=\operatorname{diag}(1,0)$,
$F=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$,
$n=E_{12}$; the ordered triangle has exact orders $3,4,\infty$, and
$\bar T_0=I-n$. Thus $n=-\overline{N_V}$, where $N_V=T_0-I$.
O1 gives the represented algebra $M_2(\mathbb Z)$, O3 gives the two
intertwining isomorphisms and orientation compatibility, and P021 gives the core
image $\mathrm{SL}_2(\mathbb Z)$ and the killed word $[a_1,a_2^2]$.
The acting group remains $\Gamma=C_3*C_4$.

**P002c — CHARGED; dual export and application boundary.** The dual export is
$U_\Lambda=K/\mathbb Ze_\delta$, $K=\ker\gamma$. The basis dual to
$(\bar u,\bar w)$ is $(\bar e_u,\bar e_w)$; in the selected rotated basis
$(\bar e_w,-\bar e_u)$ the evaluation matrix is
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, not the identity.
Cohomological parallel transport is $(A_i^{-1})^{\mathsf t}$; pullback by the
torus map is $A_i^{\mathsf t}$. Native filtration, pairing, fixed-vector, and
nonfactorization claims belong to K4 N7. They are not consequences of the
abstract core alone. In particular O4 excludes a specified full native operator
only after its fixed-vector or rank hypotheses have been checked. This
specifies the mathematical statement intended for Lean; it does not assert
that its declaration already exists.

## The module and its universal algebra

**P003 — FREE; complementary idempotents.** Put $Q=I-P$. Then
\[
 Q^2=Q,\quad PQ=QP=0,\quad P+Q=I,
 \qquad FP=QF,\quad PF=FQ,\quad FQF=P.                \tag{2}
\]
The first three assertions follow by expanding $Q$ and using $P^2=P$.
Multiplication of $FPF=Q$ on the right by $F$ gives $FP=QF$;
multiplication on the left gives $PF=FQ$, and conjugating once more gives
$FQF=P$. Consequently
\[
 \operatorname{im}Q=\ker P,\qquad
 \operatorname{im}P=\ker Q.                           \tag{3}
\]
For example, $P Q=0$ proves one inclusion in the first equality, and $Pz=0$
gives $z=Qz$, proving the other.

**P004 — FREE; exchange decomposition.** Write $W=\operatorname{im}P$. Then
\[
 E=W\oplus FW,\qquad FW=\operatorname{im}Q=\ker P.    \tag{4}
\]
Indeed every $z$ is $Pz+Qz$; if $z$ lies in both images, $Pz=z$ and
$Pz=0$, so $z=0$. By (2), $F$ restricts to mutually inverse isomorphisms
between the two images. More precisely, the mutually inverse $R$-linear maps are
\[
 \Theta:W\oplus W\longrightarrow E,\quad(a,b)\longmapsto a+Fb,
 \qquad
 \Theta^{-1}(z)=(Pz,PFz).                            \tag{5}
\]
Both components of the inverse lie in $W$. Its composite with $\Theta$ is
$Pz+FPFz=Pz+Qz=z$; the other composite is the identity by $PF|_W=0$
and $P|_W=I_W$. Thus, in these coordinates,
\[
 P=\begin{pmatrix}I_W&0\\0&0\end{pmatrix},\qquad
 F=\begin{pmatrix}0&I_W\\I_W&0\end{pmatrix}.           \tag{6}
\]
Conversely these two operators on $W\oplus W$ satisfy (1) for every module $W$.

**P005 — FREE; naturality and intertwiners.** Suppose $h:E\to E'$ is linear and
$hP=P'h, hF=F'h$. It restricts to $a:W\to W'$, and (5) identifies $h$
with $(x,y)\mapsto(a x,a y)$. To see this, $h$ takes $W$ to $W'$, and
$h(Fy)=F'h(y)$. Conversely every such $a$ defines an intertwiner by (5).
These constructions preserve identities and composition and are mutually inverse.
In particular the algebra of endomorphisms commuting with $P,F$ is
$\operatorname{End}_R(W)$, acting diagonally, and its invertible elements are
$\operatorname{Aut}_R(W)$. This is the module form of the matrix-algebra
correspondence and requires no basis of $W$.

**P006 — FREE; matrix units.** In any unital associative $R$-algebra $B$, let
$p,f$ satisfy (1), with $1_B$ in place of $I$. Define
\[
 e_{11}=p,\quad e_{22}=1_B-p,\quad e_{12}=pf,\quad e_{21}=fp.
                                                               \tag{7}
\]
Then
\[
 e_{ij}e_{kl}=\delta_{jk}e_{il},\qquad
 e_{11}+e_{22}=1_B,\qquad f=e_{12}+e_{21}.             \tag{8}
\]
For a verification covering all products, put $p_1=p, p_2=1_B-p$.
They are orthogonal idempotents, $fp_i=p_{3-i}f$, and
$e_{ij}=p_i f^{\epsilon(i,j)}$, where $\epsilon(i,j)=0$ for $i=j$
and $1$ otherwise. Moving $p_k$ past the first power of $f$ makes the
product zero unless $j=k$; when $j=k$, the remaining powers combine to
$f^{\epsilon(i,l)}$ since $f^2=1_B$. This proves (8).

**P007 — FREE; the universal algebra is $M_2(R)$.** Let
\[
 \mathcal A_R=R\langle p,f\rangle/
       (p^2-p,\ f^2-1,\ fpf-(1-p)),                  \tag{9}
\]
where the quotient is by the two-sided ideal generated by the displayed
relations and scalars are central. There is a unique isomorphism
\[
 \mathcal A_R\xrightarrow{\sim}M_2(R),\qquad
 p\longmapsto\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
 f\longmapsto\begin{pmatrix}0&1\\1&0\end{pmatrix}.     \tag{10}
\]
For the proof, the displayed matrices satisfy the relations, so evaluation gives
a homomorphism from the quotient. In the other direction (8) makes
$(a_{ij})\mapsto\sum_{i,j}a_{ij}e_{ij}$ a unital algebra homomorphism.
Their composite on $M_2(R)$ fixes the four standard matrix units. Their
composite on $\mathcal A_R$ fixes $p$ and fixes $f=pf+fp$; it therefore
fixes the generators and scalars and is the identity. This proves both
injectivity and surjectivity, including over rings with zero divisors or in
characteristic two. Equivalently, for any $B,p,f$ as in P006 there is exactly
one unital $R$-algebra homomorphism $M_2(R)\to B$ taking the two matrices
in (10) to $p,f$: its values on all four matrix units are forced by (7).

**P008 — FREE; the represented algebra and faithfulness.** For a particular
module $E$ with $P,F$, P007 defines the representation
\[
 \rho_{P,F}:M_2(R)\longrightarrow\operatorname{End}_R(E),\qquad
 (a_{ij})\longmapsto\sum_{i,j}a_{ij}e_{ij}.
\]
The unital $R$-subalgebra generated by $P,F$ is $\operatorname{im}\rho_{P,F}$,
which need not be a faithful copy of $M_2(R)$. Put
$\mathfrak a=\operatorname{Ann}_R(W)=\{r:rW=0\}$. In (5), the representation is
\[
 (a_{ij})(x,y)=(a_{11}x+a_{12}y,\ a_{21}x+a_{22}y).
\]
It is zero precisely when each entry annihilates $W$, as is seen by applying
it to $(x,0)$ and $(0,y)$. Its kernel is $M_2(\mathfrak a)$, and hence its
image is canonically isomorphic to $M_2(R/\mathfrak a)$.
Here $\operatorname{Ann}_R(E)=\mathfrak a$
by (5). Thus faithfulness is exactly faithfulness of $E$, or of $W$, as
an $R$-module. For instance $E=(\mathbb Z/2)^2$, regarded as a
$\mathbb Z$-module with the matrices (10), represents $M_2(\mathbb F_2)$.
This does not alter the universal algebra $\mathcal A_{\mathbb Z}=M_2(\mathbb Z)$.

**P009 — FREE; integral direct summands.** If $E$ is a lattice, $W$ and $FW$
are free and primitive, and
\[
 \operatorname{rank}E=2\operatorname{rank}W.           \tag{11}
\]
Here a subgroup $L\subset E$ is primitive when $E/L$ has no torsion.
For $W$, the quotient is $FW$, which is torsion-free as a subgroup of a
lattice; likewise for $FW$. Their ranks agree by $F$, giving (11).
The elementary fact used here that a subgroup of $\mathbb Z^d$ is free can be
proved by induction on $d$: project to the last coordinate, whose image is
$m\mathbb Z$; if it is nonzero, lift its generator and split off one infinite
cyclic factor, and apply induction to the kernel in $\mathbb Z^{d-1}$.
If the image is zero, apply induction directly. Thus no freeness hypothesis
on the image of $P$ has been omitted.

## The triangle and its inverse

**P010 — FREE; integral normal form.** If $E$ is a rank-two lattice, (11)
gives $\operatorname{rank}_{\mathbb Z}W=1$. Choose a generator $e$ of the
infinite cyclic group $W$. Primitivity says that $e$ is primitive in $E$,
and (5) gives the integral basis $(e,Fe)$. In that
basis $P,F$ are (10). There are exactly two such bases for the given pair,
namely $(e,Fe)$ and $(-e,-Fe)$. In particular primitivity in the forward
triangle theorem is a conclusion of (1), not an extra assumption.

**P011 — FREE; polynomial triangle identities.** On any module with (1), define
\[
 n=PFQ=PF,\qquad g_4=F(2P-I),\qquad
 g_3=-P+PF-FP,\qquad g_\infty=I-n.                   \tag{12}
\]
The equality $PFQ=PF$ follows from $PF=FQ$ and $Q^2=Q$.
In the coordinates (5) these operators have block matrices
\[
 n=\begin{pmatrix}0&I_W\\0&0\end{pmatrix},\quad
 g_4=\begin{pmatrix}0&-I_W\\I_W&0\end{pmatrix},\quad
 g_3=\begin{pmatrix}-I_W&I_W\\-I_W&0\end{pmatrix}.    \tag{13}
\]
In particular
\[
 \begin{gathered}
 n^2=0,\quad g_4^2=-I,\quad g_3^2+g_3+I=0,\quad g_3^3=I,\\
 g_3g_4=I+n,\quad (I+n)^{-1}=I-n,\quad
 g_3g_4g_\infty=I,\quad n g_4=P.                    \tag{14}
 \end{gathered}
\]
For example
$g_3^2=\left(\begin{smallmatrix}0&-I_W\\I_W&-I_W\end{smallmatrix}\right)$.

**P011a — FREE; expanded products and all integer powers.** Write $1=I_W$
in the following block calculations. The matrices (13) give
\[
 n^2=0,\qquad
 g_4^2=\begin{pmatrix}-1&0\\0&-1\end{pmatrix},\qquad
 g_3g_4=\begin{pmatrix}1&1\\0&1\end{pmatrix}=I+n,\qquad
 ng_4=\begin{pmatrix}1&0\\0&0\end{pmatrix}=P.
\]
The displayed $g_3^2$ gives $g_3^2+g_3+I=0$; multiplication by $g_3-I$
gives $g_3^3-I=0$. Also
$(I+n)(I-n)=(I-n)(I+n)=I-n^2=I$.
Therefore $g_3g_4g_\infty=I$, and the inverses of
$g_3,g_4,g_\infty$ are $g_3^2,-g_4,I+n$, respectively. For $k\geq0$,
induction uses $(I-kn)(I-n)=I-(k+1)n$. For $k=-m<0$,
$g_\infty^k=(I+n)^m=I+mn=I-kn$, by the same induction. Thus
\[
 g_\infty^k=I-kn\qquad(k\in\mathbb Z).                \tag{15}
\]
This proves (14) and (15) over every coefficient ring in P001.
These are ring identities; exact orders require the hypotheses of P012.

**P012 — FREE; exact orders on a rank-two lattice.** In the basis P010,
\[
 n=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
 g_3=\begin{pmatrix}-1&1\\-1&0\end{pmatrix},\quad
 g_4=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 g_\infty=\begin{pmatrix}1&-1\\0&1\end{pmatrix}.       \tag{16}
\]
All three automorphisms have determinant one. The first finite order is
exactly three since $g_3^3=I$ and $g_3e=-e-Fe\ne e$.
The second is exactly four since $g_4^2=-I\ne I$ and $g_4^4=I$.
Finally $n(Fe)=e\ne0$; for $k>0$, (15) sends $Fe$ to $Fe-ke\ne Fe$.
Thus $g_\infty$ has infinite order. Also
\[
 \operatorname{im}n=\ker n=\mathbb Ze,
 \qquad E=\operatorname{im}n\oplus g_4\operatorname{im}n,
 \qquad n(g_4e)=e.                                  \tag{17}
\]
This fixes both the ordered peripheral word and its sign.

**P013 — FREE; triangle input.** A triangle pair on a rank-two lattice $E$
means an ordered pair $G,J\in\operatorname{End}_{\mathbb Z}(E)$ satisfying
\[
 G^3=I,\qquad J^2=-I,\qquad (GJ-I)^2=0.             \tag{18}
\]
Both maps are automatically invertible. Put $n=GJ-I$.
We first prove the inverse under the additional integral conditions
\[
 \operatorname{rank}n=1,\quad \operatorname{im}n\text{ primitive},\qquad
 E=\operatorname{im}n\oplus J\operatorname{im}n.      \tag{19}
\]
P016–P017 then prove these conditions from (18); they need not be stored as
additional data. A version of the inverse with (19) explicitly supplied remains
valid and is proved independently in P014–P015.

**P014 — FREE; the sign in the inverse.** Assume (18) and (19), and choose a
primitive generator $e$ of $\operatorname{im}n$. Then $(e,Je)$ is an
integral basis. Since $n^2=0$, write $ne=0, n(Je)=c e$. The image is
exactly $\mathbb Ze$, so $c\in\{1,-1\}$. In this basis
\[
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 n=\begin{pmatrix}0&c\\0&0\end{pmatrix},\quad
 G=(I+n)J^{-1}=\begin{pmatrix}-c&1\\-1&0\end{pmatrix}.             \tag{20}
\]
For $c=1$, the latter matrix satisfies $G^2+G+I=0$, so $G^3=I$.
For $c=-1$, it satisfies $G^2-G+I=0$; multiplying by $G+I$ gives
$G^3=-I\ne I$. Therefore (18) forces $c=1$.
Replacing $e$ by $-e$ replaces $Je$ by $-Je$ as well and leaves
$c$ unchanged. Thus this sign is forced by the cubic relation, not by a choice
of sign or orientation for $e$.

**P015 — FREE; recovery and uniqueness.** Under (18) and (19), the unique pair
satisfying (1) and giving $G,J$ by (12) is
\[
 P=nJ,\qquad F=J(2nJ-I).                            \tag{21}
\]
Indeed P014 gives $c=1$; hence $nJ=\operatorname{diag}(1,0)$, the
projection onto $\operatorname{im}n$ along $J\operatorname{im}n$.
Multiplying $J\operatorname{diag}(1,-1)$ gives the exchange matrix in (10).
These matrices satisfy (1), and (12) returns exactly (20) with $c=1$.
Conversely (14) gives $n g_4=P$ for any original pair, and
$g_4(2P-I)=F$, since $(2P-I)^2=I$. Thus the two constructions are inverse
on the given lattice, not merely up to conjugacy. Their formulas are integral
polynomials in the ordered operators and therefore preserve all intertwiners.
They also recover $g_\infty=(GJ)^{-1}=I-n$.

**P016 — FREE; rational restrictions forced by the triangle.** Under (18),
$n\ne0$, $G\ne I$, and on $E_{\mathbb Q}=E\otimes\mathbb Q$
\[
 \operatorname{tr}J=0,\quad \det J=1,\quad
 \operatorname{tr}G=-1,\quad \det G=1.               \tag{22}
\]
If $n=0$, then $G=J^{-1}=-J$ and $G^3=J$, forcing $J=I$, contrary
to $J^2=-I$ on a nonzero rational vector space. If $G=I$, then
$n^2=(J-I)^2=-2J\ne0$, also a contradiction.
For completeness, $J^2=-I$ has no rational eigenvalue, so its minimal
polynomial is $x^2+1$; in dimension two this is its characteristic polynomial.
For $G$, the characteristic polynomial has degree two and the minimal
polynomial divides
$x^3-1=(x-1)(x^2+x+1)$. The quadratic factor is irreducible over
$\mathbb Q$ since its discriminant is $-3$, and the polynomial has distinct
factors. As $G\ne I$, its minimal polynomial is $x^2+x+1$, again also its
characteristic polynomial. This proves (22). The only linear-algebra fact used
here is the two-dimensional Cayley–Hamilton identity
$A^2-(\operatorname{tr}A)A+(\det A)I=0$, obtained by multiplying a general
$2\times2$ matrix; division with remainder shows that the minimal polynomial
divides every annihilating polynomial.

**P017 — FREE; primitivity and splitting are automatic.** For a triangle pair,
$n^2=0\ne n$ in dimension two implies that its rational kernel and image
are the same line. The integral kernel $L=\ker n$ is primitive: if
$k x\in L$ with $0\ne k\in\mathbb Z$, then $k nx=0$, and the lattice
has no torsion, so $nx=0$. Choose a generator $e$ of $L$, and complete
it to an integral basis $(e,f)$. Such completion in rank two follows directly
from Bézout's identity: the coordinates of a primitive vector are coprime,
so they can be the first column of a determinant-one integer matrix.
Write, in this basis,
\[
 n=\begin{pmatrix}0&c\\0&0\end{pmatrix},\qquad
 J=\begin{pmatrix}a&b\\d&-a\end{pmatrix},\quad c\ne0.            \tag{23}
\]
The form of $J$ uses $\operatorname{tr}J=0$, and all coefficients are
integers. Now $G=-(I+n)J$, whence
\[
 -1=\operatorname{tr}G=-\operatorname{tr}(nJ)=-cd.
\]
Thus $cd=1$, forcing $c=d=1$ or $c=d=-1$. In particular
$\operatorname{im}n=\mathbb Ze=L$, and the columns of $(e,Je)$ in the
basis $(e,f)$ have determinant $d=\pm1$. This proves (19) integrally.
Moreover $n(Je)=dc\,e=e$, agreeing with the sign obtained in P014.
Together with P015, this proves a natural bijection between all pairs (1) on a
rank-two lattice and all triangle pairs (18). Exact orders follow from P012.
The step $cd=1\Rightarrow c,d\in\{\pm1\}$ is where the integral rank-two
hypothesis is used; no such assertion is being made for arbitrary modules.

## Conjugacy, orientation, and the acting group

**P018 — FREE; conjugacy and the two intertwining isomorphisms.** Any two rank-two lattice
pairs satisfying (1) are isomorphic. Given generators $e\in\operatorname{im}P$
and $e'\in\operatorname{im}P'$, the map taking $(e,Fe)$ to
$(e',F'e')$ is an integral isomorphism $h$ and intertwines the operators.

**P018a — FREE; all intertwiners and the invertible ones.** Every linear
intertwiner is $kh$ for a unique $k\in\mathbb Z$, by P005 and
$\operatorname{Hom}_{\mathbb Z}(\mathbb Z,\mathbb Z)=\mathbb Z$.
It is an integral isomorphism exactly when $k=1$ or $k=-1$.
Thus the two intertwining isomorphisms are $h$ and $-h$.
For one pair this gives the automorphism group $\{I,-I\}$.
There is therefore one $\mathrm{GL}_2(\mathbb Z)$-conjugacy class.
Both conclusions apply equally to triangle pairs, because (12) and (21)
preserve intertwiners. In particular “unique up to $\pm I$” refers to an
identification of marked pairs, not to an option to negate the marked
generators $G,J$.

**P019 — FREE; the orientation invariant.** On an oriented rank-two lattice,
define $\epsilon(P,F)\in\{1,-1\}$ to be the sign of the basis $(e,Fe)$.
It is independent of the choice of generator $e$, since replacing both
vectors by their negatives has determinant $+1$. For triangle pairs this
is the sign of $(e,Je)$, with $e$ a generator of $\operatorname{im}n$,
by P015. An orientation-preserving intertwining isomorphism must preserve this sign.
Conversely, if two signs agree, the isomorphism constructed in P018 preserves
orientation. There are therefore exactly two
$\mathrm{SL}_2(\mathbb Z)$-conjugacy classes when both signs are allowed,
and one when $\epsilon$ is prescribed. Both intertwining isomorphisms $h,-h$ have the
same determinant, so the ambiguity $\pm I$ cannot repair an orientation
mismatch.

**P020 — FREE; explicit orientation reversal.** Both classes exist. On
$\mathbb Z^2$ with its standard orientation, let $P,F$ be (10) and
$D=\operatorname{diag}(1,-1)$. Conjugation by $D$ fixes $P$, sends
$F$ to $-F$, and changes $\epsilon$ from $+1$ to $-1$. It sends
\[
 n\longmapsto-n,\qquad g_4\longmapsto-g_4,\qquad
 g_3\longmapsto\begin{pmatrix}-1&-1\\1&0\end{pmatrix},\qquad
 g_\infty\longmapsto I+n.                           \tag{24}
\]
The conjugated triple still satisfies the same ordered product relation.
This changes the pair; the simultaneous change $(e,Fe)\mapsto(-e,-Fe)$
within a fixed pair changes none of its matrices. Orientation reversal and
the sign $c$ in P014 are consequently distinct issues.

**P021 — FREE; image and nonfaithfulness of the abstract representation.** Let
$\Gamma=C_3*C_4=\langle a,b\mid a^3=b^4=1\rangle$, with peripheral element
$(ab)^{-1}$. P012 gives a representation sending $a,b$ to $g_3,g_4$,
with exact local orders $3,4,\infty$. Its image in an exchange basis is
$\mathrm{SL}_2(\mathbb Z)$. Indeed it contains
\[
 S=g_4=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 T=g_3g_4=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\]
Left multiplication by $T^k$ adds $k$ times the second row to the first;
left multiplication by $S$ exchanges the rows and changes one sign.
The Euclidean algorithm therefore reduces the primitive first column of any
matrix of determinant one to $(1,0)^{\mathsf t}$, using $S^2=-I$ for a
final sign if needed. The resulting determinant-one matrix is $T^m$, so
$S,T$ generate the entire group. The representation is not faithful:
\[
 [a,b^2]=ab^2a^{-1}b^{-2}
\]
is a nonempty reduced word in the free product, whereas its image is trivial
because $g_4^2=-I$ commutes with $g_3$. Here the elementary reduced-word
model of the free product consists of finite alternating strings of nonidentity
elements of the two factors, with adjacent letters in the same factor multiplied
and identities removed; only the empty reduced string is the identity.
No faithful identification of $\Gamma$ with its matrix image follows from
exact local orders.

## Rank and prescribed-operator obstructions

**P022 — FREE; the nilpotent and the rank.** For any module pair (1), (13)
gives
\[
 \operatorname{im}n=\ker n=W,\qquad n|_{FW}:FW\xrightarrow{\sim}W,
 \quad n(Fw)=w.                                    \tag{25}
\]
For a lattice of rank $2r$, the ranks of $P$ and $n$ are exactly $r$,
and their common image is primitive. Therefore no projector–exchange pair
exists on an odd-rank lattice; a rank-one projector in such a pair can occur
only in rank two. A prescribed rank-two nilpotent on a rank-four lattice
cannot be the core nilpotent for a rank-one projector, even up to sign or
conjugacy. It could have the rank required for a rank-two projector; the next
obstruction is independent of that distinction.

**P023 — FREE; the square identity without division by two.** On any module
satisfying (1), put $H=2P-I$. Direct expansion gives
\[
 H^2=4P^2-4P+I=I,\qquad FHF=2(I-P)-I=-H.
\]
Consequently
\[
 \boxed{\bigl(F(2P-I)\bigr)^2=(FH)^2=-I.}            \tag{26}
\]
This proof works over every commutative ring and does not use the rank,
faithfulness, or invertibility of $2$. Both (1) and (26) are preserved under
scalar extension and transport by a linear isomorphism.

**P024 — FREE; exclusion of a prescribed operator.** Let $A$ be an
endomorphism of a module. If $A$ is conjugate to $F(2P-I)$ for a pair
(1), then $A^2=-I$. In particular, if there is a vector $v$ such that
\[
 A^2v=v,\qquad 2v\ne0,                              \tag{27}
\]
no such pair and conjugacy exist: (26) would give $v=-v$.

**P024a — FREE; multiplication by two and scalar extension.** A nonzero vector
with $Av=v$ or $Av=-v$ supplies (27) whenever $2v\ne0$. In particular this
holds if multiplication by $2$ is injective on the underlying additive group
of $E$, hence for any lattice or any module whose underlying abelian group is
torsion-free. Over a field of characteristic different from two, it holds
for every nonzero vector, so an eigenvalue $1$ or $-1$ excludes such a pair.
The necessary condition remains the whole identity $A^2=-I$.
For a lattice $E$, the maps $E\to E\otimes_{\mathbb Z}k$ are injective for
$k=\mathbb Q,\mathbb R,\mathbb C$, as is seen in any integral basis; the
fixed-vector obstruction therefore persists under these scalar extensions.

**P025 — FREE; even rank is not itself an obstruction.** A rank-four lattice
does admit pairs (1): take $W=\mathbb Z^2$, $E=W\oplus W$, and (6).
Then $P$ has rank two and $g_4^2=-I_E$. Hence an assertion that rank four
alone forbids a projector–exchange pair is false. The valid alternatives are
that the projector has specified rank one (P009), or that the specified
order-four operator fails (26) (P024). Adding a nonzero trivial lattice summand
to the standard rank-two triangle gives an order-four operator fixing that
summand, and thus it cannot arise from (12) on the enlarged module.

**P026 — FREE; limits of the order statements.** Over $\mathbb F_2$, the
matrices (10) still satisfy (1), but $g_4^2=I$ and $g_\infty^2=I$.
Thus the exact orders in P012 cannot be exported to all commutative rings.
Conversely, knowing only that $G,J,(GJ)^{-1}$ have orders $3,4,\infty$
on a rank-two lattice does not imply the square-zero condition in (18).
For example, set
\[
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 G=\begin{pmatrix}1&-3\\1&-2\end{pmatrix}.
\]
Here $G^2+G+I=0$, $G\ne I$, and
\[
 GJ=\begin{pmatrix}-3&-1\\-2&-1\end{pmatrix},\qquad
 (GJ-I)^2=\begin{pmatrix}18&6\\12&6\end{pmatrix}\ne0.
\]
The eigenvalues of $GJ$ are $-2\pm\sqrt3$; one has absolute value greater
than one, so neither $GJ$ nor its inverse has finite order. This example
satisfies the three exact orders but is not in the triangle correspondence.
P017 derives the integral conditions from the full relations (18), not from
local orders alone.

**P027 — FREE; dependency closure.** O1 uses only elementary module and ring
identities. O2 uses O1, rank-two rational linear algebra, and Bézout's identity;
P016–P017 may be omitted when (19) is explicitly supplied. O3 uses the
intertwiner description P005 and the polynomial inverse P015. O4 uses the
decomposition and the elementary expansion P023. The additional group statement
P021 uses integer row reduction and the reduced-word construction of a free
product. All hypotheses are stated above: a commutative unital ring and
unital module for the module identities; a finite free abelian group where
“lattice” is used, of rank two for the triangle classification; the three
relations (18) for the triangle input; a chosen orientation only for the
oriented classification; and a vector satisfying (27) for the prescribed-operator
obstruction. Conditions (19) are sufficient additional inputs for P014–P015
and are proved from (18) in P016–P017. No output depends on a further
recognition theorem, geometric realization, or another packet.
