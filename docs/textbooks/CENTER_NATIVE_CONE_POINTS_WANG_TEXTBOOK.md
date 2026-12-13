# Finite cyclic specialization by Wang — accepted canonical ordinary mathematical proof

Model: Codex (GPT-6). Reasoning effort: xhigh.

2026-10-22. Accepted after independent ordinary mathematical review,
with all three numbered corrections incorporated.
Original draft:
[CENTER_NATIVE_CONE_POINTS_WANG_TEXTBOOK_DRAFT.md](CENTER_NATIVE_CONE_POINTS_WANG_TEXTBOOK_DRAFT.md),
SHA-256 d131a20a471ced5ec7a86bcb4aec7135eb9d1270d4422266d6e5b980ee7b5ca7.
Independent review:
[CENTER_NATIVE_CONE_POINTS_WANG_TEXTBOOK_REVIEW.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_WANG_TEXTBOOK_REVIEW.md),
SHA-256 066bac8acecd22654da0aed7fc6df2da6f4a5cef9be5cd0673a79836b375ee61.

Corrections incorporated:

1. Positive integral period is explicitly bound in the standalone
   norm-injectivity and top-unrolling lemmas, P059 and P061a.
   No exact-order hypothesis is added.
2. P075–P075a preserves the geometric/sheaf maps and hypotheses
   while substituting P066 for finiteness and injectivity and
   P071–P074 for the tables; the cellular supplier N26h is removed
   from N47d, and the reference to CP P039 in CP P046a is redirected.
3. P078–P078b contains the precise paragraph and frozen-node
   replacement manifest. P075b–P075c explicitly retains natural
   UCT evaluation, frozen N07e, for regular marking and N48a/N48f;
   the separate conclusions of N03g are distinguished.

Rejected corrections: none.
The optional alternatives in review §6 remain proposals; they are
not substituted into the reviewed full Wang proof.
All original paragraph labels P049–P078 remain stable. Added labels
are P061a, P075a–P075c, and P078a–P078b.
The historical draft status below is superseded by this header.
This accepts ordinary mathematics only; it does not certify the
decomposition, typed interfaces, or formal implementation.

# Finite cyclic specialization by the Wang sequence

Model: Codex (GPT-6). Reasoning effort: xhigh.
Assignment date: 2026-10-21. Ordinary mathematical author draft.

This is the replacement proof for the finite cyclic specialization theorem.
It retains the accepted geometric and stalk maps, hypotheses and
arguments, with the supplier changes specified in P075–P075a. References
“CP P…” mean the paragraphs with those labels in
[CENTER_NATIVE_CONE_POINTS_TEXTBOOK.md](~/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_TEXTBOOK.md).
Their labels remain unchanged. New paragraphs begin at P049.

**P049 — Scope and conventions [FREE conventions; CHARGED conclusion].**
Cohomology means singular cohomology with coefficients in the ordinary
integers. Negative degree groups are zero. Juxtaposition of classes is cup
product, in the indicated order. Matrices act on columns; cohomology
coordinates are also columns. The circle is \(\mathbb T=\mathbb R/\mathbb Z\);
its positive generator evaluates to \(1\) on \(s\mapsto[s]\).
For a subgroup \(I\) of a lattice \(W\), its index is the cardinality of
\(W/I\). We prove freeness in every degree, injectivity of the actual
covering pullback, and its full marked images, including all four line
intersections. The comparison with cone-point specialization uses exactly
the retained geometric and sheaf comparisons cited in P075. There is no
input from an analytic construction of the total space.

**P050 — Native data and characters [CHARGED].**
Use the torus \(T=\mathbb R^4/\mathbb Z^4\), with integral coordinate
characters \(\gamma,u,w,\delta\), and the accepted affine quotients of
CP P002–P003. To fix every symbol, their affine generators are
\(g_i[x]=[A_ix+v_i/m_i]\), where
\[
 A_1=\begin{pmatrix}1&0&0&0\\6&0&1&0\\-6&-1&-1&0\\-2&1&0&1\end{pmatrix},
 \quad
 A_2=\begin{pmatrix}1&0&0&0\\0&0&-1&0\\-6&1&0&0\\3&0&1&1\end{pmatrix},
\]
\[
 v_1=(1,2,-4,0),\quad v_2=(-1,-3,3,0),\quad
 (m_1,m_2)=(3,4),\quad(\sigma_1,\sigma_2)=(1,-1).
\]
Write \(S_i=T/\langle g_i\rangle\), with quotient map \(\pi_i\).
The retained splitting CP P004–P004a has coordinates
\[
 \begin{array}{c|rrrr}
 i&t_i&\alpha_i&\beta_i&z_i\\ \hline
 1&-\gamma&u-2\gamma&w+4\gamma&\delta\\
 2& \gamma&u-3\gamma&w+3\gamma&\delta .
 \end{array}                                                    \tag{W1}
\]
The same letters denote circle-valued characters and their degree-one
classes, distinguished by context. On the three-dimensional factor
\(Y=\mathbb T^3\), write \(\alpha,\beta,z\) for the coordinate classes.
Set \(a=\alpha\beta,\ \theta=\alpha\beta z\), and
\[
 \eta_1=2\alpha+\beta+3z,\qquad \eta_2=\alpha+\beta+2z.
\]
Thus, on \(T\), \(\eta_1=2u+w+3\delta\) and
\(\eta_2=u+w+2\delta\). Put
\[
 (d_1,e_1)=(3,1),\qquad(d_2,e_2)=(2,2),\qquad m_i=d_ie_i.       \tag{W2}
\]
Here \(d_i\) is the coefficient of \(z\) in \(\eta_i\).
These ordered pairs disambiguate the two lists \((d_1,d_2)=(3,2)\)
and \((e_1,e_2)=(1,2)\).

**P051 — The actual quotient convention [CHARGED input].**
Consume CP P004–P004a's homeomorphisms \(\Psi_i:T\to\mathbb T\times Y\)
and \(\Phi_i:S_i\to M_i\), including their covering square, unchanged.
In their convention
\[
 B_1=\begin{pmatrix}0&1&0\\-1&-1&0\\1&0&1\end{pmatrix},\qquad
 B_2=\begin{pmatrix}0&-1&0\\1&0&0\\0&1&1\end{pmatrix},             \tag{W3}
\]
\[
 M_i=(\mathbb R\times Y)/((s+1,y)\sim(s,B_i y)),\qquad
 p_i([t],y)=[m_i t,y],\qquad \Phi_i\pi_i=p_i\Psi_i.              \tag{W4}
\]
Equivalently the integer action is
\(n(s,y)=(s+n,B_i^{-n}y)\).
The affine generator in the split torus is
\(([t],y)\mapsto([t-1/m_i],B_i y)\).
In particular \([s-1,B_i y]=[s,y]\); this checks that (W4) is constant
on the specified affine orbits. The lattice splitting has first
coordinate \(+\sigma_i\gamma\); the circle splitting (W1) has its negative.
Confusing these two splittings reverses the time class.
No inverse is inserted in \(B_i\) in (W3).
The paper's cohomological monodromy \((A_i^{-1})^t\) has the same fixed
groups as \(A_i^t\), since an invertible operator and its inverse fix
exactly the same elements.

**P052 — Standard background [FREE].**
We use the natural long exact sequence of a pair in singular cohomology,
homotopy invariance for pairs, and excision when the closure of the
deleted set lies in the interior of the subspace. These are the
cohomological statements in Hatcher, *Algebraic Topology*, §3.1,
“Exact Sequences,” “Induced Homomorphisms,” “Homotopy Invariance,” and
“Excision,” pp. 199–202. Cup products are natural (Proposition 3.10),
they are graded commutative (Theorem 3.11), and their cochain differential
satisfies the Leibniz identity (Lemma 3.6).
[Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).
These standard facts concern actual maps and pairs. The relative cylinder,
its sign, and the covering norm comparison are proved below; they are
not attributed to a homology example about mapping tori.
Finite disjoint unions give products of cochain complexes because every
singular simplex has connected domain.

**P053 — The oriented relative cylinder [FREE lemma and proof].**
For any space \(X\), put \(D=[0,1]\times X\) and
\(E=\{0,1\}\times X\). Restriction in the pair sequence is the diagonal
\(H^r(X)\to H^r(X)\oplus H^r(X)\): each endpoint inclusion is a homotopy
inverse to projection. This diagonal is injective in every degree.
Consequently the connecting homomorphism induces an isomorphism
\[
 S_X:H^r(X)\ \xrightarrow{\ \cong\ }\ H^{r+1}(D,E),\qquad
 S_X(v)=\partial(0,v),                                        \tag{W5}
\]
and \(\partial(a,b)=S_X(b-a)\).
Also \(H^0(D,E)=0\).
These statements follow directly from exactness on both sides of the
relative group. They hold with torsion and without finite generation.

Let \(\varepsilon=\partial(0,1)\in H^1([0,1],\{0,1\})\).
The boundary of the positively oriented interval is \(1-0\), so
\(\varepsilon\) has value \(+1\) on it.
The relative cup product gives
\(S_X(v)=\operatorname{pr}_1^*\varepsilon\,\operatorname{pr}_2^*v\).
Indeed choose a cocycle for \(v\) and extend the endpoint zero-cochain
\((0,1)\) to a zero-cochain on the interval. The differential of its
product with the pulled-back cocycle is the product of its differential
with that cocycle, by Leibniz. This is precisely the definition of the
connecting class (W5). Restricting a relative cochain to a subspace,
and taking its product with an absolute cochain, commute with pullback.
Thus (W5) is natural in \(X\), in maps on the second factor, and in
orientation-preserving changes of interval parameter. No exchange of
the time factor with \(v\) is made; no degree-dependent sign occurs.

**P054 — Cutting a mapping torus along its fibre [FREE lemma and proof].**
For any self-homeomorphism \(f:X\to X\) define
\[
 M_f=(\mathbb R\times X)/((s+1,x)\sim(s,f x)),\qquad
 \iota(x)=[0,x],\qquad F=\iota(X).
\]
The map \(c:([0,1]\times X,\{0,1\}\times X)\to(M_f,F)\),
\(c(s,x)=[s,x]\), induces an isomorphism on relative cohomology.

Here is an excision proof, including the issue at the cut.
Choose \(0<\epsilon<1/4\). The inverse image \(N\) of
\((-\epsilon,\epsilon)\bmod\mathbb Z\) under \(M_f\to\mathbb T\)
is a collar of \(F\), homeomorphic to
\((-\epsilon,\epsilon)\times X\), and retracts onto \(F\).
The inverse image \(E'\) of \(N\) in the cylinder is the union of its
two endpoint collars and retracts onto \(E=\{0,1\}\times X\).
The pair sequences therefore identify \(H^*(M_f,N)\) with
\(H^*(M_f,F)\), and \(H^*(D,E')\) with \(H^*(D,E)\);
one applies exactness to the map of pair sequences whose absolute map
is the identity and whose subspace map is a homotopy equivalence.
Excision removes \(F\subset N\) and \(E\subset E'\), respectively.
They are closed and lie in the indicated open subspaces.
The remaining pairs are homeomorphic by
\((0,1)\times X\to M_f\setminus F\).
Every map used is the restriction of \(c\), so the resulting isomorphism
is literally \(c^*\), not an unspecified abstract isomorphism.
The collar charts and their inverses follow by reducing time to the
indicated interval, whose length is less than one. This proof requires
no CW structure on \(X\).

**P055 — The cohomological Wang sequence, with sign [FREE theorem and proof].**
Set
\[
 C^r=f^*:H^r(X)\to H^r(X),\quad
 K^r=\ker(C^r-1),\quad Q^r=H^r(X)/(C^r-1)H^r(X).
\]
These \(C^r\) are operators on cohomology, not cochain complexes.
Define
\[
 J^r:H^{r-1}(X)\to H^r(M_f),\qquad
 J^r=\mathrm{forget}\,(c^*)^{-1}S_X .
\]
The endpoint map of \(c\) is \((x\mapsto x,\ x\mapsto f x)\) into \(F\).
Naturality of the pair connecting map and (W5) give
\(c^*\partial v=S_X(f^*v-v)\).
The pair long exact sequence, transported through P054 and (W5), is
therefore
\[
 \cdots\longrightarrow H^{r-1}(X)
 \xrightarrow{\,f^*-1\,}H^{r-1}(X)
 \xrightarrow{J^r}H^r(M_f)
 \xrightarrow{\iota^*}H^r(X)
 \xrightarrow{\,f^*-1\,}H^r(X)\longrightarrow\cdots .           \tag{W6}
\]
Its beginning is \(0\to H^0(M_f)\to H^0(X)\xrightarrow{f^*-1}H^0(X)\).
It gives, including degree zero with \(Q^{-1}=0\),
\[
 0\longrightarrow Q^{r-1}\xrightarrow{j^r}H^r(M_f)
 \xrightarrow{\mathrm{res}}K^r\longrightarrow0.               \tag{W7}
\]
Here \(j^r[v]=J^r(v)\); exactness proves it well defined and injective.
If \(h:X'\to X\) satisfies \(hf'=fh\), then
\([s,x']\mapsto[s,h(x')]\) is a map of mapping tori.
Naturality of all the pair maps proves naturality of (W6) and (W7).
The theorem in particular applies when the cohomology groups of \(X\)
are finitely generated; that hypothesis is not needed for exactness.

**P056 — The product splitting [FREE lemma and proof].**
For \(f=1\), the mapping torus is \(\mathbb T\times X\).
Let \(t\) be the positive circle class pulled back from the first factor.
The class \(\varepsilon\) in P053 maps, after identifying the endpoints,
to the positive circle generator: both evaluate to \(1\) on the interval
with its endpoints joined. Thus \(J^r(v)=t\,\operatorname{pr}_X^*v\).
Projection to \(X\) supplies a right inverse to restriction to
\(\{0\}\times X\). Formula (W7) consequently gives the natural
decomposition
\[
 H^r(\mathbb T\times X)
   =\operatorname{pr}_X^*H^r(X)\ \oplus\
      t\,\operatorname{pr}_X^*H^{r-1}(X).                     \tag{W8}
\]
In particular multiplication by \(t\) in this formula is injective.
This derivation does not require a general Künneth theorem or freeness.
Iterating it computes the additive cohomology of every finite product
of circles. The coordinate squares vanish because each is pulled back
from a circle, whose degree-two group is zero. Together with the
usual cup anticommutation this yields its exterior ring. The accepted
marked torus-ring identification CP P004a–P005 fixes these very
generators and their coordinate periods.

**P057 — The actual unrolling square [FREE theorem and proof].**
Suppose \(m>0\) and \(f^m=1\) as maps. The map
\[
 p:\mathbb T\times X\to M_f,\qquad p([t],x)=[mt,x]
\]
is well defined: changing \(t\) by \(1\) applies \(f^m\) to \(x\).
Put \(N^r=1+C^r+\cdots+(C^r)^{m-1}\).
Then
\[
 p^*j^r[v]=t\,N^{r-1}v,\qquad
 (\{0\}\times X)^*p^*=\iota^*.                               \tag{W9}
\]

To prove the first identity, let
\(E_m=\{[j/m]:0\leq j<m\}\times X=p^{-1}F\).
Cut the source at all these fibres. The proof of P054, using disjoint
small collars of the finitely many cuts, identifies
\[
 H^r(\mathbb T\times X,E_m)
 \ \cong\ \bigoplus_{j=0}^{m-1}H^{r-1}(X)
\]
by (W5) on the positively oriented strips.
The \(j\)-th strip is parameterized by
\((s,x)\mapsto([(j+s)/m],x)\), \(0\leq s\leq1\).
On this strip the composite with \(p\) is
\[
 [j+s,x]=[s,f^j x].
\]
Therefore the relative pullback of \((c^*)^{-1}S_X(v)\) has coordinates
\((v,f^*v,\ldots,(f^*)^{m-1}v)\), by P053's naturality.

For completeness the map forgetting these relative conditions sends
\((v_0,\ldots,v_{m-1})\) to \(t\sum_jv_j\).
On the circle pair let \(\varepsilon_j\in H^1(\mathbb T,
\{[k/m]\}_k)\) have relative interval coordinate \(1\) on strip \(j\)
and \(0\) on the others. Their existence and uniqueness follow from
the same excision argument with \(X\) a point. The positive circle
cycle is the sum of its positively parameterized arcs, so the absolute
image of every \(\varepsilon_j\) evaluates to \(1\), hence is \(t\).
For general \(X\), the relative class with coordinates \((v_j)_j\) is
\(\sum_j\operatorname{pr}_1^*\varepsilon_j\,
\operatorname{pr}_X^*v_j\); restriction to each strip and (W5)
verify this equality through the relative isomorphism.
Forgetting relative conditions now proves the claimed sum.
This establishes (W9) for the actual map \(p\).

Since \(N(C-1)=C^m-1=0\), \(N\) induces
\(\bar N:Q^r\to H^r(X)\). The full commutative diagram is
\[
\begin{array}{ccccccccc}
0&\to&Q^{r-1}&\xrightarrow{j^r}&H^r(M_f)&\xrightarrow{\mathrm{res}}&K^r&\to&0\\
 &&\downarrow\bar N&&\downarrow p^*&&\downarrow\mathrm{inclusion}\\
0&\to&H^{r-1}(X)&\xrightarrow{\,t\,(-)\,}&H^r(\mathbb T\times X)
 &\xrightarrow{\mathrm{res}}&H^r(X)&\to&0 .
\end{array}                                                  \tag{W10}
\]
There is no assertion that singular cochains admit an equivariant
replacement by their cohomology with zero differential.

**P058 — Restriction to invariant subspaces [FREE lemma and proof].**
Let \(h:Z\to X\) be continuous, let \(g:Z\to Z\) be a homeomorphism,
and assume \(hg=fh,\ g^m=1,\ f^m=1\).
Write \(M_h([s,z])=[s,hz]\). Then
\[
 p_X(\operatorname{id}_{\mathbb T}\times h)=M_h p_Z.           \tag{W11}
\]
It is equality on representatives, so the cohomology pullback square
commutes. The relative constructions in P054–P057 commute with these
same maps. In particular restriction of any class in \(\operatorname{im}
p_X^*\) belongs to \(\operatorname{im}p_Z^*\).
This assertion does not require \(h\) to be injective; invariant
subtori will be its application.

**P059 — Norm and extension algebra [FREE lemmas and proofs].**
Let \(m\) be a positive integer, let \(A\) be an abelian group,
and let \(C\) be an automorphism with \(C^m=1\). Put
\(N=\sum_{j=0}^{m-1}C^j\), \(K=\ker(C-1)\), and \(Q=A/(C-1)A\).
The identities \((C-1)N=N(C-1)=0\) give \(\bar N:Q\to K\).
In \(Q\) one has \([Nv]=m[v]\), because \([C^jv]=[v]\).
Because \(m>0\), torsion-freeness of \(Q\) makes multiplication
by \(m\) injective. Hence \(\bar N\) is injective whenever \(Q\)
is torsion-free. Exact order \(m\) is not required.
Also \(mK\subseteq \bar N(Q)\), since \(Nx=mx\) for \(x\in K\).
These statements do not require a basis or a rationalization.
If \(0\to Q\to H\to K\to0\) is exact and \(K\) is free,
choose preimages of a basis of \(K\) and extend linearly.
This gives a section and an isomorphism \(H\cong Q\oplus K\).
It is an additive splitting; no natural splitting is asserted.

**P060 — Image and index from Wang [FREE lemma and proof].**
In P057 let \(I^r=\operatorname{im}p^*\).
The source transformation
\(D([t],x)=([t-1/m],f x)\) satisfies \(pD=p\).
Translation of the circle is homotopic to the identity; thus its action
on (W8) is \(C^r\oplus tC^{r-1}\).
It follows that
\[
 I^r\subset W^r:=K^r\oplus tK^{r-1},\quad
 \operatorname{pr}_{K^r}(I^r)=K^r,\quad
 I^r\cap tH^{r-1}(X)=t\bar N(Q^{r-1}).                        \tag{W12}
\]
For the last assertion, a class whose pullback restricts to zero on the
fibre already restricts to zero in (W7); it is \(j^r[v]\), and (W9)
applies. The converse is (W9) itself.
If \(\bar N\) is injective, \(p^*\) is injective: a class in its kernel
is first in \(\operatorname{im}j^r\), then has zero norm, then is zero.
Finally the inclusion of the vertical summand induces
\[
 W^r/I^r\ \cong\ K^{r-1}/\bar N(Q^{r-1}).                    \tag{W13}
\]
Surjectivity follows by subtracting from any element an image class
with its prescribed horizontal coordinate; its kernel is (W12).
This determines the index but leaves the possible horizontal offsets
undetermined.

**P061 — Primitive kernel tori and their top norm [FREE lemmas and proofs].**
Let \(L\) be a lattice, \(\chi:L\to\mathbb Z\) surjective, and
\(B\in\operatorname{Aut}(L)\) satisfy \(\chi B=\chi\).
Choose \(v\in L\) with \(\chi(v)=1\).
Then \(L=\ker\chi\oplus\mathbb Zv\), by
\(x=(x-\chi(x)v)+\chi(x)v\).
The kernel of the induced character \(L_{\mathbb R}/L\to\mathbb T\)
is exactly \((\ker\chi)_{\mathbb R}/\ker\chi\):
if \(\chi(x)\) is integral, subtract that integer multiple of \(v\).
This proves both surjectivity onto the torus kernel and injectivity
of its parametrization. The splitting also makes it a homeomorphism.
In particular the kernel is a connected torus and is \(B\)-invariant.
In this splitting the matrix of \(B\) is block upper triangular with
last diagonal entry \(1\), so its determinant on \(\ker\chi\)
equals \(\det B\).

**P061a — Top unrolling with a positive period [FREE lemma and proof].**
Let \(m\) be a positive integer, let \(Z\) be a \(k\)-torus with
\(k\geq1\), and let \(g\) be an integral torus automorphism with
\(g^m=1\) and \(\det g=1\). Exact order \(m\) is not required.
For a chosen ordered lattice orientation write \(\omega\) for the top
integral class. Since \(H^{k+1}(Z)=0\) and \(g^*\omega=\omega\),
(W7) identifies \(H^{k+1}(M_g)\) with \(H^k(Z)=\mathbb Z\omega\).
Formula (W9) proves that its unrolling image is exactly
\[
                 m\mathbb Z\,t\omega.                       \tag{W14}
\]
No statement about the degree of a manifold covering is needed.

**P062 — Removing an offset by restriction [FREE lemma and proof].**
Let \(W=\mathbb Zx\oplus\mathbb Zv\), and let \(I\subset W\)
project onto \(\mathbb Zx\), with
\(I\cap\mathbb Zv=e\mathbb Zv\), where \(e>0\).
Suppose \(d>0\) and a homomorphism \(\rho:W\to\mathbb Z\) obey
\(\rho(x)=0,\ \rho(v)=d,\ \rho(I)\subset de\mathbb Z\).
Then
\[
                       I=\mathbb Zx\oplus e\mathbb Zv.       \tag{W15}
\]
Indeed choose \(x+kv\in I\). Divisibility \(de\mid dk\) implies
\(e\mid k\), by cancellation of the nonzero integer \(d\).
Subtracting a multiple of \(ev\) gives \(x\in I\).
Every element of \(I\), after subtracting its \(x\)-component, belongs
to \(e\mathbb Zv\). The reverse inclusion follows from these two
known generators.

**P063 — Exterior actions and orders [CHARGED calculation].**
Direct application of (W3) to coordinate characters gives
\[
\begin{array}{c|ccc}
 &B_i^*\alpha&B_i^*\beta&B_i^*z\\ \hline
1&\beta&-\alpha-\beta&\alpha+z\\
2&-\beta&\alpha&\beta+z .
\end{array}
\]
Taking products in the ordered bases
\((\alpha,\beta,z)\), \((\alpha\beta,\alpha z,\beta z)\) gives
\[
 C_1^1=\begin{pmatrix}0&-1&1\\1&-1&0\\0&0&1\end{pmatrix},\
 C_2^1=\begin{pmatrix}0&1&0\\-1&0&1\\0&0&1\end{pmatrix},
\]
\[
 C_1^2=\begin{pmatrix}1&-1&1\\0&0&-1\\0&1&-1\end{pmatrix},\
 C_2^2=\begin{pmatrix}1&0&1\\0&0&1\\0&-1&0\end{pmatrix}.       \tag{W16}
\]
For example \(B_1^*(\alpha z)=\beta(\alpha+z)=-a+\beta z\);
\(B_2^*(\beta z)=\alpha(\beta+z)=a+\alpha z\).
The other columns follow from the displayed character images.
In degrees zero and three the actions are \(1\), since both
determinants in (W3) equal \(1\).
Multiplication gives
\[
 B_1^2=\begin{pmatrix}-1&-1&0\\1&0&0\\1&1&1\end{pmatrix},
 \quad B_1^3=1,\quad
 B_2^2=\begin{pmatrix}-1&0&0\\0&-1&0\\1&1&1\end{pmatrix},
 \quad B_2^4=1 .
\]
Here \(B_1\ne1\) and \(B_2^2\ne1\), so the orders are exactly \(3,4\).

**P064 — Integral invariants and coinvariants [CHARGED proof].**
The kernels of \(C_i^r-1\), for \(r=0,1,2,3\), have bases
\[
                 1,\quad\eta_i,\quad a,\quad\theta.          \tag{W17}
\]
In degree one, for \(i=1\) the equations are
\(-x-y+z=0,\ x-2y=0\), so \((x,y,z)=y(2,1,3)\).
For \(i=2\) they are \(-x+y=0,\ -x-y+z=0\), giving
\((x,y,z)=x(1,1,2)\).
In degree two, the equations in the last two coordinates are
\(-y-z=0,\ y-2z=0\) for \(i=1\), and
\(-y+z=0,\ -y-z=0\) for \(i=2\).
They force \(y=z=0\); the first coordinate is arbitrary.

The degree-one ranges are exactly \(\{(x,y,0)\}\).
Witnesses for \((C_i^1-1)w=(x,y,0)\) are
\(w=(y,0,x+y)\) for \(i=1\), and \(w=(0,x,x+y)\) for \(i=2\).
Thus \(Q_i^1\cong\mathbb Z\) by the third coordinate, with generator
\([z]\). In degree two put
\[
 \lambda_1(x,y,z)=3x-y+2z,\qquad
 \lambda_2(x,y,z)=2x-y+z .
\]
Both vanish on the displayed ranges.
If \(\lambda_1(x,y,z)=0\), the vector
\((0,-2x-z,-x-z)\) maps to \((x,y,z)\) under \(C_1^2-1\).
If \(\lambda_2(x,y,z)=0\), the vector
\((0,x-y,x)\) maps to \((x,y,z)\) under \(C_2^2-1\).
Since \(\lambda_i(0,-1,0)=1\), both functionals are surjective,
and the first isomorphism theorem gives
\(Q_i^2\cong\mathbb Z\), with generator \([-\alpha z]\).
This proves integral saturation; no rational-rank inference is used.
Finally \(Q_i^0=\mathbb Z[1]\), \(Q_i^3=\mathbb Z[\theta]\).
All groups \(K_i^r,Q_i^r\) vanish outside \(0\leq r\leq3\).

**P065 — Norms with their marked signs [CHARGED proof].**
Summing powers of (W16) yields
\[
\begin{array}{c|cc}
 &N_i^1&N_i^2\\ \hline
1&
 \begin{pmatrix}0&0&2\\0&0&1\\0&0&3\end{pmatrix}&
 \begin{pmatrix}3&-1&2\\0&0&0\\0&0&0\end{pmatrix}\\[2mm]
2&
 \begin{pmatrix}0&0&2\\0&0&2\\0&0&4\end{pmatrix}&
 \begin{pmatrix}4&-2&2\\0&0&0\\0&0&0\end{pmatrix}.
\end{array}                                                  \tag{W18}
\]
These sums can be checked without a matrix normal-form algorithm.
For \(i=1\), the orbit of \(z\) is \(z,\alpha+z,\alpha+\beta+z\);
the orbits of \(\alpha,\beta\) sum to zero.
The orbit of \(\alpha z\) is
\(\alpha z,-a+\beta z,-\alpha z-\beta z\);
that of \(\beta z\) is
\(\beta z,a-\alpha z-\beta z,a+\alpha z\).
For \(i=2\), the orbit of \(z\) is
\(z,\beta+z,\alpha+\beta+z,\alpha+z\).
The orbit of \(\alpha z\) is
\(\alpha z,-\beta z,-a-\alpha z,-a+\beta z\);
the orbit of \(\beta z\) is
\(\beta z,a+\alpha z,a-\beta z,-\alpha z\).
Also \(a\) is fixed in both cases. These lists give every column of
(W18); the degree-one rotating orbits sum to zero.
Therefore, from the bases for \(Q_i^r\) in P064 to the bases for
\(K_i^r\) in (W17), the norm multipliers are
\[
                    (m_i,e_i,e_i,m_i).                      \tag{W19}
\]
In particular \(N[-\alpha z]=+e_i a\). The minus sign in the
coinvariant representative is necessary for this positive multiplier.

**P066 — Cohomology and injectivity [CHARGED theorem and proof].**
Apply (W7) to \(B_i:Y\to Y\). Every term \(K_i^r,Q_i^r\) just
computed is free, so P059 gives free cohomology with ranks
\[
\begin{array}{c|rrrrrr}
 r&0&1&2&3&4&r>4\\ \hline
 H^r(M_i;\mathbb Z)&1&2&2&2&1&0 .
\end{array}                                                  \tag{W20}
\]
For degree zero use the initial part of (W6); for degree four only
\(Q_i^3\) remains; above four both terms are zero.
In particular this proves torsion-freeness in every degree.
The norms are injective by (W19), or by the torsion-free coinvariants
and P059. Hence P060 proves that \(p_i^*\) is injective in every degree,
including zero and the vanishing degrees.
Transport through (W4) proves the same assertions for \(H^r(S_i)\)
and \(\pi_i^*\). No duality, characteristic class, Euler characteristic,
fundamental-group computation, or transfer is required.

**P067 — The two invariant subtori and their periods [CHARGED proof].**
First let \(Z_0=\{(0,0,z):z\in\mathbb T\}\subset Y\).
Both matrices fix it pointwise. The restrictions of \(a\) and \(\eta_i\)
are respectively \(0\) and \(d_i z\).
By (W14), the unrolling on its mapping torus has degree-two image
\(m_i\mathbb Z\,tz\).

Second let \(Z_i=\ker(\eta_i:Y\to\mathbb T)\).
The coefficient of \(\beta\) in \(\eta_i\) is \(1\), so its lattice
character is primitive. Put \(k_1=2,\ k_2=1\).
An ordered basis of its kernel lattice is
\[
 b_i=(1,-k_i,0),\qquad c_i=(0,d_i,-1).                        \tag{W21}
\]
Indeed \(k_ix+y+d_iz=0\) gives
\((x,y,z)=xb_i-zc_i\). Moreover adjoining \((0,1,0)\) to (W21)
gives determinant \(+1\); thus there is no hidden finite-index sublattice.
P061 identifies this lattice torus with the actual connected kernel.
The equality \(\eta_iB_i=\eta_i\), verified by the character formulas
in P063, makes it invariant.
In these bases its induced matrices are
\[
 D_1=\begin{pmatrix}-2&3\\-1&1\end{pmatrix},\qquad
 D_2=\begin{pmatrix}1&-2\\1&-1\end{pmatrix},                   \tag{W22}
\]
as direct multiplication \(B_i[b_i\ c_i]=[b_i\ c_i]D_i\) shows.
Both determinants are \(1\), also as predicted by P061.
For the dual coordinates \(r,s\) on \(Z_i\),
\[
 \alpha|_{Z_i}=r,\qquad\beta|_{Z_i}=-k_ir+d_is,\qquad
 z|_{Z_i}=-s,\qquad a|_{Z_i}=d_i rs,\qquad\theta|_{Z_i}=0.    \tag{W23}
\]
Thus the sign of the period of \(a\) is \(+d_i\).
By (W14) its mapping-torus unrolling has degree-three image
\(m_i\mathbb Z\,trs\). These are statements about actual inclusions
and actual unrollings, so (W11) applies to both subtori.

**P068 — Degrees zero, one, and four [CHARGED proof].**
For \(I_i^r=\operatorname{im}p_i^*\), the vertical images (W9),(W19)
are \(m_i\mathbb Zt\), \(e_i\mathbb Zt\eta_i\),
\(e_i\mathbb Zta\), and \(m_i\mathbb Zt\theta\).
The invariant circle character \(\eta_i:Y\to\mathbb T\) satisfies
\(\eta_iB_i=\eta_i\) as a map, so it descends to
\([s,y]\mapsto\eta_i(y)\) on \(M_i\).
Its pulled-back degree-one class is exactly \(\eta_i\), with no time
component. The projection \(M_i\to\mathbb T\), \([s,y]\mapsto[s]\),
pulls back to \(m_it\).
Formula (W12) therefore gives
\[
 I_i^0=\mathbb Z,\qquad I_i^1=\langle m_it,\eta_i\rangle,\qquad
 I_i^4=m_i\mathbb Z\,t\theta.                                \tag{W24}
\]
In degree zero the generator is the constant class \(1\).

**P069 — Degree two [CHARGED proof].**
Here \(W_i^2=\mathbb Za\oplus\mathbb Zt\eta_i\).
By (W12) it contains \(I_i^2\), whose projection onto \(\mathbb Za\)
is onto and whose vertical intersection is \(e_i\mathbb Zt\eta_i\).
Restrict to \(\mathbb T\times Z_0\) and take the coefficient of \(tz\).
By P067 this homomorphism sends \(a\) to \(0\) and \(t\eta_i\) to
\(d_i\). By (W11) its value on \(I_i^2\) is divisible by
\(m_i=d_ie_i\). Apply P062 to conclude
\[
                  I_i^2=\langle a,e_it\eta_i\rangle.         \tag{W25}
\]
Explicitly a lift of \(a\) has the form \(a+kt\eta_i\);
\(m_i\mid d_i k\) forces \(e_i\mid k\), and subtracting the known
vertical image gives \(a\) itself. This proves the integral descent
needed to determine the offset.

**P070 — Degree three [CHARGED proof].**
Now \(W_i^3=\mathbb Z\theta\oplus\mathbb Zta\).
The projection of \(I_i^3\) onto \(\mathbb Z\theta\) is onto,
and its vertical intersection is \(e_i\mathbb Zta\).
Restriction to \(\mathbb T\times Z_i\), followed by the coefficient of
\(trs\), sends \(\theta\) to \(0\) and \(ta\) to \(d_i\), by (W23).
Its value on \(I_i^3\) is divisible by \(m_i\), by (W11),(W14).
P062 gives
\[
                     I_i^3=\langle\theta,e_i ta\rangle.      \tag{W26}
\]
Thus the three-dimensional class itself descends.
This is a second restriction calculation, with a different subtorus;
it is not deduced from the degree-two index.

**P071 — Full native marked image table [CHARGED theorem and proof].**
Define, as in the retained marking CP P005,
\[
 q=uw+6\gamma\delta,\quad h=\gamma uw,\quad
 \mathrm{vol}=\gamma uw\delta,
\]
\[
 \zeta_1=-uw\delta+2\gamma w\delta+4\gamma u\delta,\quad
 \zeta_2=-uw\delta+3\gamma w\delta+3\gamma u\delta .
\]
Expansion of (W1), always placing \(\gamma\) first, gives
\[
 a_1=q-2\gamma\eta_1,\quad a_2=q-3\gamma\eta_2,\quad
 \theta_i=-\zeta_i,\quad \gamma a_i=h,\quad
 \gamma\theta_i=\mathrm{vol},\quad t_i=-\sigma_i\gamma.        \tag{W27}
\]
For instance
\((u-2\gamma)(w+4\gamma)=uw-4\gamma u-2\gamma w
=q-2\gamma(2u+w+3\delta)\).
The order-four expansion is \(uw-3\gamma u-3\gamma w\).
Multiplying these by \(\delta\), or by \(\gamma\), proves the other
identities, using the zero square of \(\gamma\).

The square (W4) means that \(\pi_i^*=\Psi_i^*p_i^*(\Phi_i^{-1})^*\).
Thus (W24)–(W27) prove the following images of the actual pullbacks.

| Degree | Order three | Order four |
|---|---|---|
| 0 | \(\mathbb Z\,1\) | \(\mathbb Z\,1\) |
| 1 | \(\langle3\gamma,\eta_1\rangle\) | \(\langle4\gamma,\eta_2\rangle\) |
| 2 | \(\langle\gamma\eta_1,q\rangle\) | \(\langle2\gamma\eta_2,q-3\gamma\eta_2\rangle\) |
| 3 | \(\langle h,\zeta_1\rangle\) | \(\langle2h,\zeta_2\rangle\) |
| 4 | \(3\mathbb Z\,\mathrm{vol}\) | \(4\mathbb Z\,\mathrm{vol}\) |

Before changing signs of generators, the transported product generators
are \((-\sigma_i m_i\gamma,\eta_i)\),
\((-\sigma_i e_i\gamma\eta_i,q-\ell_i\gamma\eta_i)\),
\((-\sigma_i e_i h,-\zeta_i)\), and
\(-\sigma_i m_i\mathrm{vol}\), with \(\ell_1=2,\ell_2=3\).
This records every sign; sign changes then leave the subgroups unchanged.
For \(i=1\), adding \(2\gamma\eta_1\) replaces \(a_1\) by \(q\).

**P072 — Integral invariant bases and indices [CHARGED proof].**
The splitting (W1) and (W17) show that the invariant lattices have bases
\[
 (1),\quad(\gamma,\eta_i),\quad(\gamma\eta_i,q),\quad
 (h,\zeta_i),\quad(\mathrm{vol}).                            \tag{W28}
\]
These are integral bases: the splitting is unimodular, and (W27)
changes \((\gamma\eta_i,a_i)\) to \((\gamma\eta_i,q)\) by an
integral triangular matrix with diagonal entries \(1\).
The degree-three change only changes a generator's sign.
Relative to (W28), the image inclusions have matrices
\[
\begin{array}{c|cc}
r&i=1&i=2\\ \hline
1&\operatorname{diag}(3,1)&\operatorname{diag}(4,1)\\
2&I_2&\begin{pmatrix}2&-3\\0&1\end{pmatrix}\\
3&I_2&\operatorname{diag}(2,1)\\
4&(3)&(4).
\end{array}                                                  \tag{W29}
\]
Consequently the indices in degrees \(1,2,3,4\) are
\((3,1,1,3)\) and \((4,2,2,4)\).
One can read the quotients directly: in degree two for order four
the relation \((-3,1)\) eliminates the second coordinate and the
relation \((2,0)\) leaves \(\mathbb Z/2\). The other displayed
quotients are immediate diagonal quotients.
Equivalently (W13) and (W19) give the same indices, independently
of the offset computation. Degree zero has index \(1\).

**P073 — The common invariant lines [CHARGED proof].**
For completeness the common fixed subgroups under the two native
monodromies in degrees \(1,2,3,4\) are respectively
\(\mathbb Z\gamma,\mathbb Zq,\mathbb Zh,\mathbb Z\mathrm{vol}\).
This can be checked directly from (W28), without changing to inverse
monodromy matrices. In degree one equality
\(a\gamma+b\eta_1=c\gamma+d\eta_2\) gives \(b=d\) from the \(w\)
coefficient and \(2b=d\) from the \(u\) coefficient; hence \(b=d=0\).
In degree two the \(uw\) coefficients of
\(a\gamma\eta_1+bq=c\gamma\eta_2+dq\) give \(b=d\);
the \(\gamma w,\gamma u\) coefficients then give \(a=c\) and
\(2a=c\), so \(a=c=0\).
In degree three the \(uw\delta\) coefficient first makes the
\(\zeta_1,\zeta_2\) coefficients equal; the \(\gamma w\delta\)
coefficients then give twice that coefficient equal to three times
it, forcing zero. The remaining class is a multiple of \(h\).
Degree four is fixed because both determinants are \(1\).
These generators are primitive, as witnessed by their coefficient
\(1\) on \(\gamma,uw,\gamma uw,\gamma uw\delta\), respectively.

**P074 — The four marked intersections [CHARGED proof].**
The degree-one and degree-three independent coordinates in (W28)
immediately give the corresponding intersections in the following table.
Degree four is P071. For order three the degree-two image is the
whole cyclic invariant lattice. For order four an image element is
\(2r\gamma\eta_2+s(q-3\gamma\eta_2)\).
It lies on \(\mathbb Zq\) exactly when \(2r=3s\).
This forces \(s\) even; every even \(s\) occurs by choosing \(r=3s/2\).
Therefore:

| Degree and common line | Order three intersection | Order four intersection |
|---|---|---|
| \(1,\ \mathbb Z\gamma\) | \(3\mathbb Z\gamma\) | \(4\mathbb Z\gamma\) |
| \(2,\ \mathbb Zq\) | \(\mathbb Zq\) | \(2\mathbb Zq\) |
| \(3,\ \mathbb Z(\gamma uw)\) | \(\mathbb Z(\gamma uw)\) | \(2\mathbb Z(\gamma uw)\) |
| \(4,\ \mathbb Z\mathrm{vol}\) | \(3\mathbb Z\mathrm{vol}\) | \(4\mathbb Z\mathrm{vol}\) |

In particular \(2q\) generates the order-four intersection with the
common line; it is not a second generator completing \(\gamma\eta_2\)
to a basis of the full image. Indeed \(\gamma\eta_2\) does not descend.

**P075 — Retained cone-point interpretation [CHARGED application of accepted inputs].**
Retain CP P043–P045e and the geometric and sheaf-naturality
arguments of CP P046–P046a, with the same maps and hypotheses.
In CP P045c, finite generation is now supplied by P066.
The cofinal criterion CP P045b and its cone-point application are
cited accepted inputs; no stalk theorem is reproved here.
The same identifications apply for every framing.

**P075a — Actual specialization and replacement of its suppliers [CHARGED application].**
In CP P046–P046a, the image table is supplied by P071–P074 and
injectivity by P066; in particular the final reference to CP P039
in P046a is replaced by P066. CP P041–P042 keep their statements
with these new proofs. The actual specialization equality follows
from the retained identity \(R\circ i_z=\pi\) and the natural
singular/sheaf comparison. It does not require the cellular
comparison of CP P024c.
Thus the accepted actual-map identification, followed by P066
and P071–P074, gives injectivity and the full marked specialization
tables. No geometry of the cusp is used or asserted.

In the frozen ledger, the cellular supplier N26h is removed from
N47d's predecessor list. N47d retains its actual specialization
equality, proved from the retained geometric retraction square
and singular-cohomology naturality. N47g uses P066 and N47h uses
P071. This changes the supplier; it does not prove N26h by Wang.

**P075b — Retained natural UCT evaluation [FREE input, cited unchanged].**
Retain the natural universal-coefficient evaluation component of
CP P009a, including its degree-zero and positive-degree
normalization. This is frozen N07e, retained for frozen N48a and
N48f. Its role here is the identification of the cohomology
coordinates used by the regular-section consumers. It is not
replaced by P066's computation of the exceptional-fibre groups.
This narrow use does not reintroduce Poincaré duality,
characteristic classes, Euler characteristic, or a cellular/singular
comparison into the Wang proof.

**P075c — Retained comparison of regular coordinates [CHARGED application].**
Consume CP P004a's period identity, CP P045e's natural coefficient
normalization, and CP P048a's actual regular evaluation and
restriction comparison, with the UCT evaluation input of P075b.
These identify the marked cup classes with the existing regular
homology-dual coordinates, including the specified isomorphic
copy of the integer coefficients. The identification concerns the
actual evaluation maps. It is not an arbitrary isomorphism
between rank-one groups. The accepted proof and its literal
regular-to-local restriction equality remain unchanged; only
the finite-point cohomology suppliers are replaced as in P075a.

**P076 — Retained regular-section consequence [CHARGED application].**
CP P048a's regular evaluation and restriction comparison, with the
retained evaluation input specified in P075b–P075c, remains unchanged.
In its fixed coordinates, simultaneous satisfaction of the
two finite-point conditions is exactly
\(12\mathbb Z\gamma,\ 2\mathbb Zq,\ 2\mathbb Zh\) in degrees \(1,2,3\):
these are the intersections of the two entries in P074.
This supplies the finite-point inputs of that paragraph. It proves
no cusp extension or global gluing theorem.

## Simpler mathematics

**P077 — Relative cuts replace an unproved norm comparison [FREE improvement].**
The mapping-torus norm sketch is replaced by the relative-cylinder
argument P053–P057. The theorem replaced is the assertion that the
actual unrolling carries the Wang cokernel injection to cup product
with the norm. Its proof is the excision isomorphism at a cut, the
explicit strip identity \([j+s,x]=[s,f^jx]\), and the relative
forgetful sum, all proved above. Thus neither an equivariant
zero-differential replacement of singular cochains nor a chosen
cochain splitting is needed. A full cohomological Künneth theorem is
also unnecessary: P056 derives exactly the circle product splitting.
Both subtorus tests use the single top-degree lemma P061a and the
single divisibility lemma P062. This keeps the new reusable mathematics
independent of dimension three and of the integers \(3,4\).
The expected formal size is recorded separately in the decomposition;
the reduction is in prerequisites, not a claim to have deleted code.

**P078 — Exact replacement boundary for accepted paragraphs [scope metadata].**
P066 and P068–P074 replace the proofs of the finite cyclic
specialization lemma and CP's two routes to its tables.
The numerical statements of CP P041–P042 are preserved.

Retain CP P001a, P002–P008, P043–P045e, the actual-map arguments of
P046–P046a with the supplier substitutions specified in P075–P075a,
and P048a. Preserve the numerical statements of CP P017–P018,
P041–P042 and P048; P066 and P068–P074 supply their cohomology,
image, index and intersection conclusions.
The manifold/duality/parity and cellular/cochain arguments in
CP P009–P040b cease to be prerequisites for these numerical
conclusions, including every lettered subparagraph in that interval.
This does not retire the natural UCT evaluation component of
CP P009a from the retained marking comparison, or invalidate any
independent general theorem in that interval. Supersede P001's
two-route description, P019's proposed cellular remedy, and P047's
comparison of those routes; retain P019's warning about equivariant
cochain formality.

**P078a — Retained frozen conclusions and their new suppliers [scope metadata].**
For the frozen ledger, retain the needed quotient, covering,
splitting, marking and arithmetic outputs of N01–N06.
N03g's finite-CW-type conclusion ceases to be a prerequisite of
the cohomology calculation; its independent orientation-normalization
conclusion is not asserted by Wang or deleted.
Retain N07e for N48a and N48f, and retain N36–N46 and the actual
maps/statements of N47–N48, with P075–P075a's supplier changes.
Supply N11a–g and N32b–h by P066; supply N14a and N35a by its
injectivity result, while preserving the existing N14b–d.
Supply the numerical outputs N18a–h and N35b–n by P068–P074.

**P078b — Retired prerequisites and independent theorems [scope metadata].**
Retire the duality/presentation/Euler suppliers of N07–N10 from
this numerical calculation, except for N07e's separate retained
evaluation role; retire N15a–p and N16a–k, explicitly including
N16a–d, as table prerequisites. Retire N19a–i, N20–N26,
the cellular/model portions of N28–N34, and N35o as table
prerequisites. All lettered nodes are included; N32b–h are the
singular conclusions retained above. The specific cellular
representatives in N28i/l/o/r/u and N33p–t are not claimed as
outputs of Wang. The transfer/character results N12–N13,
determinant algebra N17, and generic cone algebra N27 remain
independent results, not new Wang obligations.
The entire 23-node LIB_CELLULAR_CHAIN_COMPLEX packet, including
its conditional native application, ceases to be a prerequisite
here and remains independent mathematics. Existing native
geometric results remain available. No deletion of their existing
formal declarations is implied.

This accepted text uses only the retained native geometry,
marked torus ring and evaluation comparisons, and the FREE
lemmas proved above. There is no additional unproved mathematical
hypothesis. The companion decomposition records this boundary;
it does not supply or enlarge the boundary of the accepted text.
