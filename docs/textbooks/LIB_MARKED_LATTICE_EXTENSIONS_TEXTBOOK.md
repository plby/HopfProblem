Model: Codex (GPT-6). Reasoning effort: xhigh.

## Amendment 2026-10-26 (simplification 2)

Author candidate; independent Stage-2 review and Stage-5 re-freeze pending.
Previous SHA-256: `bea125f8d842d786a2604ceebde5f32c0803a735841926149ce14a379f14db0f`.
Exact original bytes: `~/seats/amend-algebra-K1-simplify-2/LIB_MARKED_LATTICE_EXTENSIONS_TEXTBOOK.md.before`.
Changed paragraphs: P001, P031, P035, P036. Remove the four struck phrases (the full
scan also finds P036 beyond the review's approximate three-line list); name the
central quotient with its group law in P031; explain in P035 that its two finite
bases already imply the lattice property. No conclusion or native convention changes.
Exhaustive non-paragraph edits: this header only. Earlier headers describe historical
versions. The general-rank paragraph of P040 remains: all eight corresponding outputs
are retained under the owner's quotation exception, as documented in the new receipt.

Model: Codex (GPT-6). Reasoning effort: xhigh.

## Author amendment — 2026-10-26

Status: author candidate; independent Stage-2 review and Stage-5 re-freeze pending.
Previous SHA-256: `e94025d7185072d6cfd6256ec77fb67d89bf30fc92fc41749b27614025735a87`. Original byte copy: seat directory,
`LIB_MARKED_LATTICE_EXTENSIONS_TEXTBOOK.md.before`.
Changed paragraphs: P001, P006, P010, P014, P016, P019, P022, P023, P031, P032, P033, P035, P035a, P036, P037, P038, P040. Only the accepted rank-four dual-form
route and hypothesis scope are amended. The complete proof of (57a) is in P040.
Exhaustive non-paragraph edits: this authorship/amendment header only. Historical
acceptance statements below refer to the previous bytes. No paper or repository is edited.

# K1 — accepted canonical ordinary mathematical proof

Model: Codex (GPT-6). Reasoning effort: xhigh.
2026-10-21. Accepted after independent Stage-2 mathematical review,
with all three numbered corrections incorporated and none rejected.
Original draft: LIB_MARKED_LATTICE_EXTENSIONS_TEXTBOOK_DRAFT.md, SHA-256
dd9c595bdcb8c6ae5bc5370168ea769e784336cf76e6748370313572664eda0c.
Independent review: LIB_MARKED_LATTICE_EXTENSIONS_TEXTBOOK_REVIEW.md, SHA-256
cd221ff0aaeb7784b1c11672cd4e5c81b30c7a90c02d1f94ffd063accdcb37eb.

Corrections incorporated:

1. The universe and choice convention for the reconstruction groupoids
   is explicit in P001a and invoked in P010.
2. P035a restores the primitive-character hypothesis for the exact
   quotient onto the integers, including the equivariance hypotheses.
3. P041a–P041e identify the paper passages and exact future native
   reconstruction, affine-group, orbit-quotient, exterior-form and
   square-zero comparisons. P043 links durable companion inventories;
   P043a includes surjectivity in the optional cohomology comparison.

Rejected corrections: none. All original paragraph labels P001–P043
and numbered equations (1)–(57) are retained; additions use sub-labels.
Except for these corrections, the original draft follows unchanged.
Its historical draft status is superseded by this acceptance header.
Acceptance freezes the ordinary general mathematics only. The native
targets in P041b–P041e are CHARGED consumer specifications, not proved
native assertions; the historical phrase “All assertions are FREE”
refers to the general theorems. Neither Lean implementation nor later
formal readiness is certified here.

# LIB_MARKED_LATTICE_EXTENSIONS

Model: Codex (GPT-6). Reasoning effort: xhigh.
2026-10-21. Ordinary mathematical author draft; independent acceptance and Lean
formalization are separate. All assertions are FREE. Stable paragraph labels P001–P043.

## Statement and conventions

**P001 — Conventions and scope.** Groups act on the left; products apply the
rightmost map first. Abelian groups are additive. A lattice is a finitely generated
free abelian group. The quotient in a marked module extension is the *specified
trivial* \(G\)-module \(\mathbb Z\), with its positive generator \(1\). Markings
have a fixed index set. **Additional choice, explicitly flagged:** a gauge
comparison below goes from old coordinates to new coordinates; for a change
\(s'=s+t\) it is \((k,n)\mapsto(k-nt,n)\). Its inverse has the plus sign.
The finite orders are arbitrary integers \(m_i\geq2\); their generators are
ordered and \(a_0=(a_1a_2)^{-1}\). The same results hold for \(m_i=1\) after
deleting that trivial factor.

The generic notation does not alter any native basis, sign or peripheral word.
When a lattice action \(A\) is used on its dual, parallel transport is
\((A^{-1})^{\mathsf t}\); pullback by the individual affine torus map is
\(A^{\mathsf t}\). The square-zero operator on a lattice is denoted
\(D_\Lambda\), never an untyped peripheral nilpotent. No positivity is assumed.
The module results allow arbitrary abelian kernels; real tori and the affine
realization use lattices. The exterior construction is proved over an arbitrary
commutative ring with an arbitrary module and a specified
basis of its degree-d exterior power; perfect duality additionally requires finite freeness of rank d.

**P001a — Size convention for the reconstruction groupoids.** All individual
groups, modules and index sets are sets. For the groupoid assertion in P010,
fix a universe containing \(G,I,\mathbb Z\), restrict both groupoids to carriers
in that universe, and regard their collections of objects in a larger ambient
universe. The hom-sets are small in the original universe; the collections of
all objects need not be. The equivalence is asserted for these two groupoids
with the same size convention. Ordinary choice supplies a splitting for each
object when a quasi-inverse is desired. With \(K,R,I\) fixed, the isomorphism
classes form the set of joint gauge orbits in the set of presentations.

**P002 — Outputs and dependencies.** The seven outputs, with their complete
proofs below, are:

| Output | Assertion | Paragraphs |
|---|---|---|
| (i) | Marked reconstruction, simultaneous gauge, all isomorphisms and coherence | P003–P012 |
| (ii) | Necessary and sufficient finite presentation equations for \(C_{m_1}*C_{m_2}\) | P015–P017 |
| (iii) | Affine deck group, presentation, exact sequence, norm change and naturality | P018–P027 |
| (iv) | Restricted kernel action, exact quotients and the circle quotient | P004, P028–P031 |
| (v) | Square-zero quotient factorization and the integral exchange criterion | P032–P035 |
| (vi) | Exterior-dual alternating form, naturality, invariance and normalization | P036–P040 |
| (vii) | Splitting normalized by a marked vector of charge \(+1\) or \(-1\) | P013–P014 |

There are no predecessor packets and no CHARGED hypotheses. Elementary group,
module, quotient and exterior algebra are used at their natural generality.
The free-product normal form is recalled with its reduced-word proof in P017.
The finite-rank facts used in P028 and P034 are that subgroups of finite free
abelian groups are free and that finite generated torsion-free abelian groups
are free. Equivalently these follow from integer row reduction. No result about
the old analytic construction is used or consulted.

## Marked module extensions

**P003 — Definition of the retained object.** Fix a group \(G\), an abelian
group \(K\), a representation \(R:G\to\operatorname{Aut}(K)\), and an index set
\(I\). A marked extension is an exact sequence of abelian groups
\[
 0\longrightarrow K\xrightarrow{\iota}\Lambda
   \xrightarrow{\gamma}\mathbb Z\longrightarrow0
 \tag{1}
\]
with a \(G\)-action \(A\) on \(\Lambda\), such that
\(A_g\iota=\iota R_g\) and \(\gamma A_g=\gamma\), and vectors
\(v_i)_{i\in I}\) in \(\Lambda\). Exactness means that \(\iota\) is injective,
\(\gamma\) is onto and \(\operatorname{im}\iota=\ker\gamma\).
An isomorphism with fixed ends is a \(G\)-equivariant additive isomorphism
commuting with \(\iota,\gamma\) and preserving every labelled \(v_i\).
A splitting vector is \(s\in\Lambda\) with \(\gamma(s)=1\).
It specifies an additive section \(n\mapsto ns\), without asserting equivariance.

**P004 — Kernel and split exact sequence.** Alternatively start with any
abelian \(G\)-group \(\Lambda\) and a surjective invariant homomorphism
\(\gamma:\Lambda\to\mathbb Z\). Then \(K=\ker\gamma\) carries the restricted
action, and its inclusion gives (1). Indeed invariance sends the kernel into
itself, and the inverse action sends it back, so the restrictions are
automorphisms and obey the action laws.

Surjectivity supplies \(s\), and
\[
 \Phi_s:K\oplus\mathbb Z\longrightarrow\Lambda,\qquad
 (k,n)\longmapsto\iota(k)+ns
 \tag{2}
\]
is an additive isomorphism. For \(x\in\Lambda\), put \(n=\gamma(x)\);
then \(x-ns\in\operatorname{im}\iota\), with a unique inverse image \(k\).
This gives the inverse to (2). In particular (1) splits as abelian groups
without any finite-rank hypothesis. If \(\Lambda\) is a lattice of rank \(d\),
\(K\) is a direct summand lattice of rank \(d-1\). A surjective character of a
lattice is called primitive. In a basis this is equivalent to its coefficients
having greatest common divisor one: the image is the ideal they generate.

**P005 — Extraction and the cocycle identity.** For a splitting \(s\), define
\[
 \ell_i=\gamma(v_i),\qquad
 \iota(k_i)=v_i-\ell_i s,\qquad
 \iota(\eta_g)=A_gs-s.
 \tag{3}
\]
These are well defined by exactness and invariance. Subtract \(s\) from
\(A_gA_hs\), and use \(A_g\iota=\iota R_g\), to obtain
\[
 \eta_{gh}=\eta_g+R_g\eta_h.                       \tag{4}
\]
In particular \(\eta_1=0\) and
\(\eta_{g^{-1}}=-R_{g^{-1}}\eta_g\), by cancellation in (4).
Thus extraction gives a crossed homomorphism, or one-cocycle, together
with the *same* splitting coordinates of all the marked vectors.

**P006 — Reconstruction.** Conversely, given \(K,R\), a function \(\eta\)
satisfying (4), and arbitrary \((k_i,\ell_i)\in K\oplus\mathbb Z\), put
\[
 \Lambda_\eta=K\oplus\mathbb Z,\quad
 A^\eta_g(k,n)=(R_gk+n\eta_g,n),\quad
 \iota(k)=(k,0),\quad\gamma(k,n)=n,\quad
 v_i=(k_i,\ell_i).                                      \tag{5}
\]
These formulas define a marked extension. The action is additive, and
\[
 A^\eta_g A^\eta_h(k,n)
   =(R_{gh}k+n(R_g\eta_h+\eta_g),n)=A^\eta_{gh}(k,n).
\]
P005's identity and inverse formulas show that \(A^\eta_1\) is the identity
and \(A^\eta_{g^{-1}}\) its inverse. The inclusion and projection in (5)
give exactness immediately. The action fixes the projection. If \(K\)
is a lattice, so is \(\Lambda_\eta\).

The lattice assertion uses only that the underlying group is the product
of a lattice with the integers; no presentation is needed for this assertion.

**P007 — The two comparisons.** Extracting from (5) at \(s=(0,1)\) gives
exactly the original \(R,\eta,k_i,\ell_i\). Starting with (1) and extracting
at \(s\), the map \(\Phi_s\) of (2) is a marked equivariant isomorphism
from the reconstruction back to (1). Indeed
\[
 A_g(\iota(k)+ns)=\iota(R_gk+n\eta_g)+ns,
 \qquad \Phi_s(k_i,\ell_i)=v_i.
\]
Thus the comparison is an actual specified map once \(s\) is specified.

**P008 — Simultaneous gauge and its direction.** All splitting vectors are
uniquely \(s+\iota(t)\), \(t\in K\). Substitution in (3) gives
\[
 \eta^t_g=\eta_g+(R_g-1)t,\qquad
 k_i^t=k_i-\ell_i t,\qquad \ell_i^t=\ell_i.          \tag{6}
\]
The comparison from the old reconstruction to the new one is
\[
 C_t:\Lambda_\eta\longrightarrow\Lambda_{\eta^t},
 \qquad C_t(k,n)=(k-nt,n).                          \tag{7}
\]
Its inverse is \((k,n)\mapsto(k+nt,n)\).
The first component of \(C_t A^\eta_g(k,n)\) is
\(R_gk+n\eta_g-nt\); that of \(A^{\eta^t}_g C_t(k,n)\) is the same,
by cancellation of \(-nR_gt+n(R_gt-t)\). Also \(C_t v_i=v_i^t\).
On the original carrier the exact comparison identity is
\[
 \Phi_{s+\iota(t)}C_t=\Phi_s.                       \tag{8}
\]

**P009 — Coherence.** Write \(P=(K,R,\eta,(k_i,\ell_i))\) for a
presentation, and \(P^t\) for (6). Direct addition gives
\[
 (P^t)^u=P^{t+u},\qquad
 C_u^{P^t}\,C_t^P=C_{t+u}^P,\qquad C_0^P=1.
 \tag{9}
\]
Consequently all iterated splitting comparisons commute, including their
marked vectors; this is stronger than independence of an isomorphism class.
The inverse is \(C_{-t}^{P^t}\).

More generally, if \(f:K\to K'\) is an additive isomorphism with
\(fR_g=R'_gf\), the complete comparison data are
\[
 \eta'_g=f\eta_g+(R'_g-1)t,\quad
 \ell'_i=\ell_i,\quad k'_i=fk_i-\ell_i t,\qquad t\in K'.
 \tag{10}
\]
They give
\(C_{f,t}(k,n)=(fk-nt,n)\).
For two such comparisons the composite has data
\[
 (f',t')\circ(f,t)=(f'f,\ f't+t'),                 \tag{11}
\]
as evaluation at \((k,n)\) proves. The inverse data are
\((f^{-1},-f^{-1}t)\). These equations prove coherence also under
change of kernel identification.

**P010 — All isomorphisms and the reconstruction equivalence.** Every
additive map between two reconstructions inducing \(f\) on the kernel and
the identity on \(\mathbb Z\) has the form \(C_{f,t}\) for a unique \(t\):
write its value at \((0,1)\) as \((-t,1)\) and use additivity.
Equivariance on \((0,1)\) is exactly the first equation of (10);
on \(K\oplus0\) it is the intertwining equation for \(f\).
Preservation of all marked vectors is exactly the other two equations.
Thus (10) lists every marked isomorphism.

With the size convention of P001a, allowing kernel identifications
\(f\), the category whose objects are
presentations and whose arrows are (10) is a groupoid by (11).
Use the same kernel identifications in the category of marked extensions.
Reconstruction is fully faithful by the preceding
calculation and essentially surjective by P004–P007. It is therefore an
equivalence with the groupoid of marked extensions. With \(K,R\) fixed and
only identity maps on the ends, its isomorphism classes are exactly the
joint orbits of (6). Surjectivity chooses a splitting only to prove
essential surjectivity; it does not supply a preferred splitting.

All formulas commute with restriction along a group homomorphism
\(G'\to G\), and with reindexing the marked vectors along \(I'\to I\):
the former substitutes group elements in each formula and the latter
substitutes indices. This proves the corresponding naturality.

For the fixed-end criterion one need not assume equality of the two kernel
actions beforehand: equivariance of an isomorphism inducing the identity on
the kernel forces that equality. Conversely a joint gauge change already
preserves the action, so the same criterion holds without that premise.

**P011 — Cohomology, automorphisms and a counterexample.** Let
\[
 Z^1(G,K_R)=\{\eta:\text{(4) holds}\},\qquad
 B^1(G,K_R)=\{g\mapsto(R_g-1)t:t\in K\}.
 \tag{12}
\]
Pointwise addition makes these abelian groups, with \(B^1\subset Z^1\)
by expansion. For no marked vectors, P010 identifies extension classes
with \(H^1=Z^1/B^1\). The automorphisms fixing both ends and all markings
are parametrized by
\[
 \{t\in K:\ R_gt=t\text{ for every }g,\quad
                 \ell_i t=0\text{ for every }i\}.       \tag{13}
\]
This follows by setting the primed presentation equal to the unprimed one
in (10), with \(f=1\); composition is addition.
An equivariant splitting exists exactly when \([\eta]=0\): by (6)
it is precisely a splitting whose cocycle vanishes.

The class \([\eta]\) cannot be combined with independently chosen raw
\(k_i\). For a concrete example take \(G=C_2\), \(K=\mathbb Z\), its
generator acting by \(-1\), \(\eta=0\), and the marked vector \((0,1)\).
It is invariant. Gauge with \(t=1\) has \(\eta^t_a=-2\).
Keeping the raw marked vector \((0,1)\) makes it noninvariant, whereas
the correct transformed vector \((-1,1)\) is invariant.
The two cocycles have the same class, but these incorrectly marked
extensions cannot be isomorphic. The usual crossed-homomorphism
description of \(H^1\) also appears in
[Milne, *Class Field Theory*, II, Example 1.18(a)](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=74);
the marked reconstruction and automorphism assertions have been proved here.

**P012 — Invariant marked vectors.** For a distinguished element \(g_i\),
\[
 A^\eta_{g_i}v_i=v_i
 \quad\Longleftrightarrow\quad
 (R_{g_i}-1)k_i+\ell_i\eta_{g_i}=0.               \tag{14}
\]
This is equality of the first components in (5). Under (6) the left side
of the equation on the right changes by
\(-\ell_i(R_{g_i}-1)t+\ell_i(R_{g_i}-1)t=0\).
It is consequently a condition on the marked extension.
More generally, for every positive integer \(m\),
\[
 \eta_{g^m}=\sum_{j=0}^{m-1}R_g^j\eta_g,          \tag{15}
\]
by induction using (4). If \(g^m=1\), this sum is zero.

## The sign-normalized splitting

**P013 — Normalization by a unit charge.** Suppose a specified index \(j\)
has \(\ell_j=\varepsilon\in\{1,-1\}\). Then
\[
 s_*=\varepsilon v_j,\qquad \gamma(s_*)=1          \tag{16}
\]
is a splitting specified by the marked extension. Relative to any initial
splitting \(s\), it is \(s+\iota(t_*)\), where \(t_*=\varepsilon k_j\).
Its extracted coordinates are therefore
\[
 \eta^*_g=\eta_g+\varepsilon(R_g-1)k_j,\qquad
 k_i^*=k_i-\ell_i\varepsilon k_j,\qquad k_j^*=0.
 \tag{17}
\]
Here \(\varepsilon^2=1\) proves every formula, including \(k_j^*=0\).
If one starts instead at \(s+\iota(u)\), then
\(\varepsilon k_j^{\,u}=\varepsilon k_j-u\). The total change from \(s\)
is again \(t_*\), so (9) proves that the normalized presentation is
independent of the initial splitting, with the same comparison.
Any marked isomorphism sends \(\varepsilon v_j\) to
\(\varepsilon v'_j\), proving naturality.

If \(v_j\) is fixed by a subgroup \(H\leq G\), then \(s_*\) is fixed by
\(H\), so \(\eta^*_h=0\) for \(h\in H\). The conclusion is a local
equivariant splitting on \(H\); no invariance under the rest of \(G\)
is inferred. The automorphisms (13) are trivial when such a unit-charge
mark is present, since \(\varepsilon t=0\) implies \(t=0\).

**P014 — Signed character and limits of normalization.** If the invariant
character group \(\operatorname{Hom}_G(\Lambda,\mathbb Z)\) is infinite
cyclic generated by a primitive \(\chi\), its primitive elements are
exactly \(\chi,-\chi\). Indeed its elements are \(n\chi\), whose images
are \(n\mathbb Z\). If a marked vector \(v\) satisfies
\(|\chi(v)|=1\), there is exactly one invariant primitive character
\(\gamma\) satisfying \(\gamma(v)=1\), namely \(\chi(v)\chi\).
This chooses the sign of the quotient character before P013 is applied.

The rank-one hypothesis on the invariant character group is needed:
for the trivial action on \(\mathbb Z^2\), the characters
\((x,y)\mapsto x+by\) all take value one on \((1,0)\).
A prescribed signed \(\gamma\), as in (1), requires no such hypothesis.
Likewise charge \(2\) does not by itself prescribe a lift of \(1\):
in \(\mathbb Z^2\to\mathbb Z\), \((x,y)\mapsto y\), the marked vector
\((1,2)\) cannot equal \(2s\). Formula (16) uses an integral unit and
introduces no independent orientation bit.

For the signed-character conclusion, the separate assumption that χ is
primitive is redundant once |χ(v)| = 1: either v or −v maps to 1. For the
primitive-elements equivalence, it suffices that χ is surjective and every
invariant character is an integer multiple of χ; χ itself need not be
assumed invariant. Indeed an invariant ψ = nχ is surjective exactly when
nℤ = ℤ, hence n = ±1, and either equality ψ = ±χ implies surjectivity.

## Finite presentation of the module action

**P015 — The cyclic block calculation.** Let \(R_i\in\operatorname{Aut}(K)\)
and \(\eta_i\in K\), and set
\[
 B_i(k,n)=(R_i k+n\eta_i,n),\qquad
 \mathcal N_{R_i,m}=\sum_{j=0}^{m-1}R_i^j.
 \tag{18}
\]
The inverse is \((k,n)\mapsto(R_i^{-1}(k-n\eta_i),n)\).
Induction gives
\[
 B_i^m(k,n)=(R_i^m k+n\mathcal N_{R_i,m}\eta_i,n).
 \tag{19}
\]
Consequently \(B_i^{m_i}=1\) if and only if
\[
 R_i^{m_i}=1,\qquad \mathcal N_{R_i,m_i}\eta_i=0.
 \tag{20}
\]
Necessity follows by evaluating at \((k,0)\) and \((0,1)\);
sufficiency follows from (19).

**P016 — Necessary and sufficient equations.** Let
\[
 \Gamma=C_{m_1}*C_{m_2}
 =\langle a_1,a_2\mid a_1^{m_1}=a_2^{m_2}=1\rangle .
 \tag{21}
\]
Data \(R_i,\eta_i\) determine a unique action (5) of \(\Gamma\) with
these generator values if and only if (20) holds for \(i=1,2\).
In fact (20) gives homomorphisms from the two cyclic groups into
\(\operatorname{Aut}(K\oplus\mathbb Z)\), hence their unique free-product
homomorphism. All its elements preserve the projection and the kernel.
Its kernel action extends the \(R_i\); evaluating the action at \((0,1)\)
extracts the unique cocycle extending the \(\eta_i\), by P005.
Conversely every such action must obey the relations, so P015 applies.
Generator-fixed marked vectors are obtained by imposing exactly
\((R_i-1)k_i+\ell_i\eta_i=0\), by P012.

These are finite equations when the number of marks is finite; a finite
basis of \(K\) turns the operator equations into finitely many integer
equations. They assert that the orders *divide* \(m_i\). If \(R_i\)
has exact order \(m_i\), then \(B_i\) has exact order \(m_i\), since its
restriction has that order and \(B_i^{m_i}=1\). Exact order is an
additional condition, not part of the converse in (20).
Gauge preserves (20), because
\(\mathcal N_{R_i,m_i}(R_i-1)=R_i^{m_i}-1=0\).

For this action criterion alone, the standing restriction m_i ≥ 2 is
dropped: allow every natural m_i, interpreting C_0 as the infinite cyclic
group ℤ. Its generator determines a homomorphism by all integer powers,
with no relation when m_i = 0; C_1 is trivial. The proof above is unchanged
with this interpretation. The later finite affine data retain m_i ≥ 2.

**P017 — Reduced words and explicit cocycle evaluation.** The normal
form in (21) is an alternating sequence
\(a_{i_1}^{j_1}\cdots a_{i_r}^{j_r}\), where
\(1\leq j_\nu<m_{i_\nu}\) and adjacent indices differ; the empty word
is the identity. Here is the reduced-word argument for uniqueness.
On the set of alternating words, an element of either cyclic factor
acts by prepending its syllable, multiplying with the first syllable
when they belong to the same factor, and deleting an identity syllable.
For two elements of that factor the resulting permutations multiply
according to its group law, by considering the first syllable.
The identity acts trivially and the inverse syllable gives the inverse
permutation. The universal property therefore gives an action of the
free product on these words. An alternating product applied to the
empty word gives exactly that word. Thus two reduced words representing
the same group element are equal. Every word reduces to such a word
by multiplying adjacent syllables in the same factor; each reduction
shortens the word. This also proves existence.
This is the usual normal form theorem
([Miller, *Combinatorial Group Theory*, §2.2, Theorem 2.1](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/miller.pdf#page=22)).

For \(b_\nu=a_{i_\nu}^{j_\nu}\), the cocycle constructed in P016 is
\[
 \eta_{b_1\cdots b_r}
 =\sum_{\nu=1}^r R_{b_1\cdots b_{\nu-1}}
       \left(\sum_{h=0}^{j_\nu-1}R_{i_\nu}^{h}\eta_{i_\nu}\right).
 \tag{22}
\]
This follows from (4) and (15), and gives a finite evaluation formula.
Its independence from unreduced expressions already follows from
P016, so no additional word-compatibility hypothesis is required.

## Affine deck extensions

**P018 — The affine torus action.** Let \(\Lambda\) now be a lattice,
\(E=\Lambda\otimes_{\mathbb Z}\mathbb R\), \(T_\Lambda=E/\Lambda\).
Suppose
\[
 A_i\in\operatorname{Aut}(\Lambda),\quad A_i^{m_i}=1,
 \qquad v_i\in\Lambda,\quad A_iv_i=v_i.             \tag{23}
\]
The \(A_i\) extend uniquely to a representation \(A\) of (21), and to
real linear maps on \(E\). Define
\[
 f_i([x])=[A_i x+c_i],\qquad c_i=v_i/m_i.          \tag{24}
\]
These maps are well defined and invertible because \(A_i\Lambda=\Lambda\).
Their \(j\)-th iterates are \([A_i^jx+jv_i/m_i]\); hence \(f_i^{m_i}=1\).
The free-product property gives a unique action \(f\) on \(T_\Lambda\).
Writing \(b_g=f_g(0)\), its affine expression and composition law give
\[
 f_g([x])=[A_gx]+b_g,\qquad b_{gh}=b_g+A_gb_h .
 \tag{25}
\]

**P019 — A canonical extension as a pullback.** Define
\[
 \widetilde\Gamma
   =\{(g,c)\in\Gamma\times E:\ [c]=b_g\},\qquad
 (g,c)(h,d)=(gh,c+A_gd).                           \tag{26}
\]
The law (25) proves closure. Associativity follows from \(A_gA_h=A_{gh}\);
the identity is \((1,0)\), and the inverse is
\((g^{-1},-A_{g^{-1}}c)\), which lies in the set by (25).
Thus this is the pullback of \(E\to T_\Lambda\) along the affine
cocycle, inside the semidirect product \(E\rtimes\Gamma\), with the
coordinates written in the order \((g,c)\).

The maps \(t_\lambda=(1,\lambda)\) and \(\pi(g,c)=g\) give an exact sequence
\[
 1\longrightarrow\Lambda\xrightarrow{\lambda\mapsto t_\lambda}
 \widetilde\Gamma\xrightarrow{\pi}\Gamma\longrightarrow1 .
 \tag{27}
\]
The first map is injective because a lattice embeds in \(E\).
The last map is onto because every \(b_g\) has a representative in \(E\).
Its kernel consists exactly of \((1,\lambda)\), since \(b_1=0\).
Conjugation on that kernel is \(A_g\). The specified lifts are
\(r_i=(a_i,c_i)\).

For injectivity of the map from the free abelian group into its real
scalar extension, finite generation is unnecessary. Every coordinate
homomorphism in a basis extends real-linearly; equality after scalar
extension gives equality of all integer coordinates because the map
from the integers to the reals is injective. The basis then gives equality
of the original elements. The later torus assertions retain finite rank.

**P020 — The presentation theorem.** The extension (26) has presentation
\[
 \left\langle t_\lambda\ (\lambda\in\Lambda),r_1,r_2\ \middle|\
 \begin{aligned}
 t_\lambda t_\mu&=t_{\lambda+\mu},\\
 r_i t_\lambda r_i^{-1}&=t_{A_i\lambda},\\
 r_i^{m_i}&=t_{v_i}
 \end{aligned}
 \right\rangle .                                  \tag{28}
\]
First the laws hold in (26), by (23)–(26), so there is a homomorphism
from the presented group to (26).
Any word in the presented group can be written
\[
 t_\lambda r_{i_1}^{j_1}\cdots r_{i_r}^{j_r}        \tag{29}
\]
with the reduced conditions in P017. To see this, move translations
to the left using the conjugation relation, replace negative powers
using \(r_i^{-1}=t_{-v_i}r_i^{m_i-1}\), and reduce each block modulo
\(m_i\), moving the resulting translations to the left again.
Combining adjacent blocks of the same index and deleting zero
blocks decreases the syllable count, so the procedure terminates.

The homomorphism is onto: lift the reduced word for \(g\) using the \(r_i\);
its shift \(c'\) has class \(b_g\), so every \((g,c)\) differs from it
on the left by \(t_{c-c'}\) with \(c-c'\in\Lambda\).
If the image of (29) is the identity, projection to \(\Gamma\) and
P017 force the reduced word to be empty. The image is then
\((1,\lambda)\), which is the identity only for \(\lambda=0\).
Since the relations imply \(t_0=1\), the homomorphism is injective.
The normal form (29) is unique as well: projection fixes the reduced
word, and cancellation in (26) fixes \(\lambda\).

If \(e_1,\ldots,e_d\) is a basis of \(\Lambda\), (28) is a finite
presentation using \(t_{e_j},r_1,r_2\): use the pairwise commutator
relations for the translations, the \(2d\) conjugation relations on
the basis, and the two power relations. All other displayed relations
follow by additivity, so the presentations agree.

**P021 — Faithful affine realization and its limits.** Let \(\Gamma\)
act faithfully on a nonempty set \(H\). Then
\[
 (g,c)(h,x)=(gh,A_gx+c),\qquad (h,x)\in H\times E,
 \tag{30}
\]
is a faithful action of (26), with image exactly the group generated
by lattice translations and the two specified lifts.
If (30) is the identity, faithfulness on \(H\) gives \(g=1\), and
then any point of \(H\) gives \(c=0\). Generation follows from P020.
If the action on \(H\) is by homeomorphisms, these are homeomorphisms
on \(H\times E\). Freeness or proper discontinuity of the whole
action requires the corresponding additional geometric hypotheses.

The base action cannot simply be discarded when claiming the
presentation for a group of transformations. Take \(\Lambda=\mathbb Z\),
\(A_i=1\), \(v_i=0\), and \(H\) a point. The fibre transformations
generated by (24)'s real lifts and translations are just \(\mathbb Z\),
whereas (28) is \(\mathbb Z\times\Gamma\).
Construction (26), which retains \(g\), needs no choice of \(H\) at all.

**P022 — Changing lifts: the norm law.** In any extension with the
relations (28), induction on \(j\) gives
\[
 (t_\lambda r_i)^j
 =t_{\sum_{h=0}^{j-1}A_i^h\lambda}\,r_i^j.
 \tag{31}
\]
The induction step uses \(r_i^jt_\lambda r_i^{-j}=t_{A_i^j\lambda}\).
Consequently
\[
 (t_\lambda r_i)^{m_i}
 =t_{v_i+\mathcal N_i\lambda},\qquad
 \mathcal N_i=\sum_{h=0}^{m_i-1}A_i^h.             \tag{32}
\]
The new vector is invariant because
\((A_i-1)\mathcal N_i=A_i^{m_i}-1=0\).
All lifts of \(a_i\) differ uniquely in this way, by (27).
Successive changes by \(\lambda,\mu\) add to \(\lambda+\mu\);
this also proves the coherence of the norm-change law.

The power calculation (31) uses only an abelian group of translations and
the stated conjugation equation; finite generation and freeness are not
assumptions of that calculation.

**P023 — What the norm class classifies.** For a fixed lattice
\(\Lambda\), the specified quotient (21), and the specified action
\(A\) on the kernel, every group extension with those ends has
presentation (28) for some \(v_i\in\Lambda^{A_i}\).
Choose lifts \(r_i\). Their \(m_i\)-th powers lie in the kernel;
conjugating this power by \(r_i\) fixes it, proving \(A_iv_i=v_i\).
The resulting map from (28) to the given extension is surjective:
lift a word for its quotient, leaving a kernel element.
It is injective because P020–P019 give an exact sequence for the
source and the map is the identity on both kernel and quotient.

Two such presentations with vectors \(v_i,v'_i\) define isomorphic
extensions with fixed ends if and only if
\[
 v_i-v'_i\in\mathcal N_i\Lambda\quad(i=1,2).       \tag{33}
\]
Indeed any isomorphism sends \(r_i\) to \(t_{\lambda_i}r'_i\);
the power relation gives \(v_i=v'_i+\mathcal N_i\lambda_i\).
Conversely these formulas define an isomorphism by the presentations,
with inverse using \(-\lambda_i\).
Thus the classes with lifts forgotten are parametrized by
\(\prod_{i=1}^2\Lambda^{A_i}/\mathcal N_i\Lambda\).
This is a classification of group extensions with fixed action and ends.

It does not identify the chosen affine maps (24).
In particular the new lift \(t_\lambda r_i\) has shift \(v_i/m_i+\lambda\),
whereas the normalized shift associated to its new power vector is
\((v_i+\mathcal N_i\lambda)/m_i\). These need not agree, even modulo
\(\Lambda\). For the coordinate swap on \(\mathbb Z^2\), \(m_i=2\),
\(v_i=0\), \(\lambda=(1,0)\), their shifts are \((1,0)\) and
\((1/2,1/2)\). Distinct choices of this kind must be transported
explicitly when actual affine actions are retained.

No additional power hypothesis is supplied for the action A: applying its
homomorphism to a_i^{m_i} = 1 gives A_i^{m_i} = 1. This is the proof used
when forming the norm subgroup in each invariant subgroup.

**P024 — Naturality and compatibility with Noether gauge.** Suppose
\(F:\Lambda\to\Lambda'\) is a lattice isomorphism satisfying
\(FA_i=A'_iF\) and \(Fv_i=v'_i\), with the same ordered \(m_i,a_i\).
Its real extension sends \(c_i\) to \(c'_i\), hence intertwines the
torus actions. It induces
\[
 \widetilde F(g,c)=(g,F_{\mathbb R}c),\quad
 \widetilde F(t_\lambda)=t_{F\lambda},\quad
 \widetilde F(r_i)=r'_i.                           \tag{34}
\]
The product law (26) proves this is an isomorphism. Such maps compose
exactly as the \(F\)'s do and commute with (27).
If a base \(H\) is retained, \(\operatorname{id}_H\times F_{\mathbb R}\)
intertwines (30).

Apply this to \(F=C_t\) or \(C_{f,t}\) from P008–P010. It transports
both the monodromy and the actual normalized affine shifts at once;
the coherence (9), (11) is preserved by (34).
For topological quotients these equivariant homeomorphisms induce
homeomorphisms: the quotient universal property gives continuity,
and the equivariant inverse gives the inverse. No comparison with a
different geometric construction is involved.

**P025 — Peripheral word and charge character.** Set
\[
 M_0=(A_1A_2)^{-1},\qquad r_0=(r_1r_2)^{-1}.
\]
The product and inverse in (26) give its affine shift
\[
 c_0=-M_0(c_1+A_1c_2).                            \tag{35}
\]
This identity fixes the sign using the specified inverse word.
Let \(\gamma:\Lambda\to\mathbb Z\) be invariant, and put
\(\ell_i=\gamma(v_i)\). On (26) the function
\[
 q_\gamma(g,c)=\gamma_{\mathbb R}(c)              \tag{36}
\]
is an additive character, by invariance of \(\gamma\).
Its values lie in \(\mathbb Q\): P020 expresses every element as a
word in translations and lifts, whose values are respectively
\(\gamma(\lambda)\) and \(\ell_i/m_i\).
In particular
\[
 q_\gamma(r_0)=-\ell_1/m_1-\ell_2/m_2.
 \tag{37}
\]
These generator values characterize the character by generation.
For \(L=\operatorname{lcm}(m_1,m_2)\), \(Lq_\gamma\) is integral.
Changing a lift as in P022 changes its charge by \(\gamma(\lambda)\)
and its power charge by \(m_i\gamma(\lambda)\), consistently with (32).
The character (36), a function on the deck extension, is distinct
from the cocycle (4), a function on the base group with values in \(K\).

**P026 — Free finite actions and infinite-order lifts.** Suppose the
invariant character in P025 satisfies
\(\gcd(\ell_i,m_i)=1\).
If \(f_i^j([x])=[x]\), then
\((A_i^j-1)x+jv_i/m_i\in\Lambda\). Applying \(\gamma_{\mathbb R}\)
gives \(j\ell_i/m_i\in\mathbb Z\), hence \(m_i\mid j\).
Thus the \(C_{m_i}\)-action on the torus is free and has exact order
\(m_i\), regardless of whether the linear part has that exact order.
Its diagonal action on a disc using the positive rotation
\(z\mapsto e^{2\pi i/m_i}z\) is also free, including at the disc centre.
Since \(v_i\ne0\) by its nonzero charge and \(\Lambda\) is torsion-free,
\(r_i^{m_i}=t_{v_i}\) implies that the real lift \(r_i\) has infinite
order. A finite torus action and its affine lift have different orders.

**P027 — Torsion-freeness of the deck extension under the charge test.**
Under the coprimality hypotheses of P026, \(\widetilde\Gamma\) is
torsion-free. Every finite-order element of a free product is conjugate
into a factor: conjugating a reduced word to cyclically reduced form
removes matching end factors, decreasing the length; a cyclically
reduced word of length at least two has powers of strictly increasing
reduced length, by P017.

If a finite-order \(y\in\widetilde\Gamma\) projects to the identity,
then \(y=t_\lambda\) and the torsion-free kernel forces \(y=1\).
Otherwise conjugate its projection to \(a_i^j\), with
\(0<j<m_i\), and lift the conjugating element using (27).
The conjugated \(y\) is \(t_\lambda r_i^j\). Its value under (36)
is \(\gamma(\lambda)+j\ell_i/m_i\), a noninteger and hence nonzero.
A character into \(\mathbb Q\) vanishes on finite-order elements,
a contradiction.

## Kernels, quotients and the circle

**P028 — Exact sequence of tori.** For a primitive character of a
lattice, the sequence in P004 induces an exact sequence of compact
topological abelian groups
\[
 0\longrightarrow T_K
   \xrightarrow{\bar\iota}T_\Lambda
   \xrightarrow{\bar\gamma}\mathbb R/\mathbb Z
   \longrightarrow0,\qquad
 \bar\gamma([x])=[\gamma_{\mathbb R}(x)],
 \quad T_K=K_{\mathbb R}/K .                       \tag{38}
\]
Tensoring the explicit isomorphism (2) with \(\mathbb R\) identifies
\(\Lambda_{\mathbb R}\) with \(K_{\mathbb R}\oplus\mathbb R\), and its
lattice with \(K\oplus\mathbb Z\). In particular
\(K_{\mathbb R}\cap\Lambda=K\), proving that \(\bar\iota\) is injective.
The map \(r\mapsto rs\) shows that \(\bar\gamma\) is onto. If
\(\gamma_{\mathbb R}(x)=n\in\mathbb Z\), then \(x-ns\in K_{\mathbb R}\)
represents the same point of \(T_\Lambda\). This proves the asserted
kernel equality.

The quotient topology makes all maps continuous. In lattice bases
these tori are products of \(\mathbb R/\mathbb Z\), hence compact and
Hausdorff. Thus \(\bar\iota\) identifies \(T_K\) homeomorphically with
the kernel, which is closed. The induced continuous bijection
\[
 T_\Lambda/\bar\iota(T_K)\ \xrightarrow{\;\sim\;}\ \mathbb R/\mathbb Z
 \tag{39}
\]
is a homeomorphism by compactness and Hausdorffness. Its formula,
and the kernel inclusion, are independent of \(s\).
Only the auxiliary product isomorphism
\[
 T_K\times(\mathbb R/\mathbb Z)\longrightarrow T_\Lambda,\qquad
 ([y],[r])\longmapsto[\iota_{\mathbb R}(y)+rs]       \tag{40}
\]
depends on \(s\). It is well defined, because changing \(r\) by an
integer changes the result by a lattice vector. Changing \(s\) by
\(\iota(t)\) changes its inverse coordinates by
\(([y],[r])\mapsto([y-rt],[r])\), the descended version of P008.

**P029 — Primitivity and equivariance.** The linear \(G\)-actions in
(1) make (38) equivariant with trivial action on \(\mathbb R/\mathbb Z\).
In the affine situation P018, the map \(\bar\gamma\) intertwines
\(f_i\) with the circle translation
\[
 [r]\longmapsto[r+\ell_i/m_i],                    \tag{41}
\]
by applying \(\gamma_{\mathbb R}\) to (24).
Affine maps send cosets of \(T_K\) to cosets, which is all that is
needed for (39) to carry this circle action; they need not preserve
the particular zero coset. For an arbitrary \(g\), the displacement
is \(\bar\gamma(b_g)\), and (25) and invariance show that these
displacements define a homomorphism
\(\Gamma\to\mathbb R/\mathbb Z\).

Primitivity is essential for the asserted *whole* kernel in (38).
For a nonzero character with image \(d\mathbb Z\), \(d>0\), write
\(\chi=d\gamma\) with \(\gamma\) primitive. In (40) its circle map
is multiplication by \(d\), whose kernel is
\((\tfrac1d\mathbb Z)/\mathbb Z\). Thus its kernel is a union of
\(d\) copies of \(T_{\ker\gamma}\); it is connected exactly for \(d=1\).
For the zero character the circle map is not onto.

**P030 — Exact quotients inside the kernel.** For any subgroup
\(L\leq K\) in (1), quotienting gives
\[
 0\longrightarrow K/L\longrightarrow\Lambda/\iota(L)
   \xrightarrow{\gamma_L}\mathbb Z\longrightarrow0,
 \qquad \gamma_L([x])=\gamma(x).                   \tag{42}
\]
The map is well defined because \(\gamma\iota(L)=0\), is onto by
\([s]\mapsto1\), and has kernel precisely the image of \(K/L\);
injectivity at the left follows from injectivity of \(\iota\).
The splitting (2) descends to
\((K/L)\oplus\mathbb Z\simeq\Lambda/\iota(L)\).
For \(x\) of charge \(\ell\), its kernel coordinate is
\([x-\ell s]\in K/L\). Under \(s'=s+\iota(t)\) this becomes
\([x-\ell s]-\ell[t]\). Thus charge alone loses the entire \(K/L\)
coordinate unless that group is zero. If \(L\) is \(G\)-stable,
all maps are equivariant with the induced actions. No saturation
hypothesis is needed for this exact sequence of abelian groups.

**P031 — The group extension after killing the character kernel.**
For (27), the translations by K = ker γ form a subgroup for every
character γ, without an invariance assumption: the identity,
product and inverse correspond to 0, addition and negation in ker γ.
For primitive invariant \(\gamma\), \(t_K\) is normal in
\(\widetilde\Gamma\): the conjugation action on translations is \(A\)
and \(A\) preserves \(K\). Write \(\overline\Gamma_\gamma=\widetilde\Gamma/t_K\),
with its quotient group law supplied by this normality. This notation retains
the invariant character as part of the data. Quotienting gives another exact sequence
\[
 1\longrightarrow\mathbb Z
 \longrightarrow\widetilde\Gamma/t_K
 \longrightarrow\Gamma\longrightarrow1.          \tag{43}
\]
Indeed the kernel of the last map is exactly
\(\Lambda/K\), which \(\gamma\) identifies with \(\mathbb Z\).
The image \(t\) of a charge-one translation is independent of its
choice and generates this kernel. It is central because the induced
action on \(\Lambda/K\) is trivial.
Presentation (28) descends to
\[
 \langle t,r_1,r_2\mid [t,r_1]=[t,r_2]=1,\quad
               r_i^{m_i}=t^{\ell_i}\ (i=1,2)\rangle .
 \tag{44}
\]
To justify that these are all the relations, quotient (28) by the
additional relations \(t_k=1\), \(k\in K\), and identify the remaining
translation group by \(\gamma:\Lambda/K\simeq\mathbb Z\).
Conversely the resulting presentation maps back by a charge-one lift;
the two maps fix every generator.
This is a group quotient of the *open* deck extension. It makes no
assertion about a completed space's fundamental group or a global
kernel-torus action on a filling.

## Square-zero quotient factorization

**P032 — The exact factorization over any module.** Let \(R\) be a
commutative ring, \(\Lambda\) an \(R\)-module, and
\(D_\Lambda\in\operatorname{End}_R(\Lambda)\) satisfy \(D_\Lambda^2=0\).
Set \(L=\operatorname{im}D_\Lambda\).
Then \(L\subset\ker D_\Lambda\), and
\[
 \bar D_\Lambda:\Lambda/L\longrightarrow L,\qquad
 [x]\longmapsto D_\Lambda x                         \tag{45}
\]
is well defined and onto. Well-definedness uses
\(D_\Lambda(D_\Lambda y)=0\); surjectivity is the definition of \(L\).
Its kernel is the image of \((\ker D_\Lambda)/L\) in \(\Lambda/L\).
This gives an exact sequence
\[
 0\longrightarrow(\ker D_\Lambda)/L
 \longrightarrow\Lambda/L
 \xrightarrow{\bar D_\Lambda}L\longrightarrow0.   \tag{46}
\]
The first map is injective by the equality of the equivalence relations
on the subgroup \(\ker D_\Lambda\).
In particular (45) is an isomorphism if and only if
\(\ker D_\Lambda=\operatorname{im}D_\Lambda\).
No vector-space or torsion-free hypothesis has been used.

The inclusion of ker D_Λ divided by its intersection with im D_Λ into
Λ/im D_Λ exists and is injective for any endomorphism D_Λ: two kernel
elements give the same ambient coset exactly when their difference is in
that intersection. The square-zero assumption is required for (45) and
(46), not for this inclusion.

**P033 — Naturality and the monodromy sign.** If
\(F:\Lambda\to\Lambda'\) is linear and
\(FD_\Lambda=D_{\Lambda'}F\), it carries the image and the kernel
into their primed counterparts. Hence it induces maps on every
term of (46); these commute with (45) because both composites on
\([x]\) give \(F D_\Lambda x\).
These induced maps preserve identity and composition. If \(F\) is
an isomorphism, so are the induced maps. The maps on images, kernels,
ambient quotients and kernel/intersection quotients require only the
intertwining equation, without square-zero assumptions: each is induced by
F itself, and composition and inverse follow by evaluation on representatives.
Only the comparison involving (45) needs the two square-zero equations.

The operator \(M=1+D_\Lambda\) is invertible with inverse
\(1-D_\Lambda\), by multiplying and using the square-zero equation.
It fixes \(L\) and acts identically on \(\Lambda/L\). With
\(j:L\hookrightarrow\Lambda\) and \(\pi:\Lambda\to\Lambda/L\), its
factorization is exactly
\[
 M-1=j\bar D_\Lambda\pi,\qquad
 1-M=-j\bar D_\Lambda\pi.                          \tag{47}
\]
Their images coincide, but their induced maps have opposite signs.
For the dual \(V=\operatorname{Hom}_R(\Lambda,R)\), the
contragredient operator is
\[
 T=(M^{-1})^\vee=1-D_\Lambda^\vee,\qquad
 D_V:=T-1=-D_\Lambda^\vee.                         \tag{48}
\]
Here \(D_\Lambda^\vee(\varphi)=\varphi\circ D_\Lambda\).
Thus \(D_V^2=0\); (48) explicitly records which carrier has which sign.

**P034 — Integral exchange criterion.** Suppose \(\Lambda\) is a
lattice. Its subgroup \(\ker D_\Lambda\) is saturated: if
\(nx\in\ker D_\Lambda\) with \(n\ne0\), then
\(nD_\Lambda x=0\), so \(D_\Lambda x=0\) by torsion-freeness.
If \(\ker D_\Lambda=L\), it follows that \(L\) is saturated,
\(\Lambda/L\) is a lattice, and (45) is an integral isomorphism.
Both \(L\) and \(\Lambda/L\) have the same rank \(r\), so
\(\operatorname{rank}\Lambda=2r\).

Conversely, if \(\operatorname{rank}\Lambda=2r\),
\(\operatorname{rank}D_\Lambda=r\), and \(L\) is saturated, then
\(\ker D_\Lambda\) has rank \(r\). The inclusion
\(L\subset\ker D_\Lambda\) has finite-index image, so
\((\ker D_\Lambda)/L\) is finite. It embeds in the torsion-free
group \(\Lambda/L\), hence is zero. P032 applies.
Here “saturated” and “primitive sublattice” mean that the quotient
is torsion-free. The rank statements follow by tensoring the
first-isomorphism exact sequence with \(\mathbb Q\), or by integer
row reduction.

**P035 — Coordinates and the indispensable integral hypothesis.**
For the decomposition alone, neither the square-zero
equation nor ker D_Λ = L is needed. Given bases of Λ/L and L and lifts of
the quotient basis, the map (x,y) ↦ Σ x_i lifts_i + Σ y_i b_i is an isomorphism:
projection to Λ/L recovers x uniquely, and subtraction then recovers y
uniquely in L. Thus \(\Lambda\simeq(\Lambda/L)\oplus L\).
The two finite bases therefore already make \(\Lambda\) a finite free abelian
group; no independent lattice hypothesis is needed for this construction or
the block assertions below.
For the following block and unimodularity assertions, impose P034's equality
and the square-zero equation.
Relative to that decomposition and arbitrary ordered bases of
the two rank-\(r\) lattices, the maps have blocks
\[
 D_\Lambda=\begin{pmatrix}0&0\\B&0\end{pmatrix},
 \qquad M=\begin{pmatrix}I&0\\B&I\end{pmatrix},
 \qquad B\in\mathrm{GL}_r(\mathbb Z).               \tag{49}
\]
This follows because \(D_\Lambda\) kills \(L\) and its value on a
lift is (45). The quotient-to-image isomorphism is canonical;
the lifts and the two bases are additional choices.

The primitive-image condition cannot be replaced by rational
half-rank. On \(\Lambda=\mathbb Z^2\), let
\(D_\Lambda(x,y)=(0,2x)\). It is square-zero of rational rank one,
but its image is \(0\oplus2\mathbb Z\) and its kernel is
\(0\oplus\mathbb Z\). The kernel in (46) is \(\mathbb Z/2\mathbb Z\).
Consequently (45) is not an isomorphism and \(\Lambda/L\) is not
a lattice.

**P035a — The primitive character on the square-zero quotient.** For any abelian Λ and endomorphism D_Λ, without the standing
square-zero assumption, if \(\gamma:\Lambda\to\mathbb Z\) is a primitive character satisfying
\(\gamma D_\Lambda=0\), then \(L\subset K:=\ker\gamma\), and P030 gives
the exact sequence
\[
 0\longrightarrow K/L\longrightarrow\Lambda/L
   \xrightarrow{[x]\mapsto\gamma(x)}\mathbb Z\longrightarrow0.
\]
Indeed the containment follows from \(\gamma(D_\Lambda x)=0\), and
primitivity supplies an \(s\) with \(\gamma(s)=1\), so the last map is onto.
If a group action is also retained, this sequence is equivariant provided
that \(\gamma\) is invariant and \(L\) is stable. The sequence (46) does
not erase the additional quotient \(K/L\).

The inclusion of K/(L ∩ K) into Λ/L exists even without γD_Λ = 0;
that equation is needed for the descended character and for replacing
the intersection by L. Its value on a coset is its ambient coset, so
its injectivity is the equality of the two equivalence relations.

## Exterior duality and alternating forms

**P036 — The general exterior-dual construction.** Let \(R\) be a
commutative ring, \(V\)
an arbitrary \(R\)-module and \(d\geq2\) a specified degree,
and \(\omega\) a specified basis of the rank-one module
\(\bigwedge^dV\). For \(q\in\bigwedge^{d-2}V\), define \(Q_{q,\omega}\)
by
\[
 Q_{q,\omega}(x,y)\,\omega=x\wedge y\wedge q.      \tag{50}
\]
The coefficient on the left exists uniquely since \(\omega\) is a
basis. Linearity of exterior multiplication proves bilinearity.
Since \(x\wedge x=0\), \(Q_{q,\omega}(x,x)=0\), proving alternation
in every characteristic. In particular
\(Q_{q,\omega}(y,x)=-Q_{q,\omega}(x,y)\), by expanding the value
at \((x+y,x+y)\). This proof does not divide by two.
Dependence on \(q\) is \(R\)-linear.

**P037 — Perfect exterior duality.** Assume here that V is finite free
of rank d. The map
\[
 \bigwedge^{d-2}V\longrightarrow\operatorname{Alt}^2_R(V,R),
 \qquad q\longmapsto Q_{q,\omega}                 \tag{51}
\]
is an isomorphism. Choose a basis \(e_1,\ldots,e_d\) of \(V\);
then \(e_1\wedge\cdots\wedge e_d=u\omega\) for a unit \(u\).
The increasing \((d-2)\)-fold basis wedges and the increasing
two-fold wedges have complementary index sets. Wedge multiplication
of a pair is zero unless these sets are complementary, and in
that case its coefficient relative to \(\omega\) is \(u\) or \(-u\).
The resulting matrix is a permutation matrix with unit entries.
It is invertible, proving a perfect pairing between
\(\bigwedge^{d-2}V\) and \(\bigwedge^2V\).
An alternating bilinear form is the same as a linear functional
on \(\bigwedge^2V\), by its defining universal property.
These facts prove (51), including \(d=2\).

**P038 — Naturality, determinant and invariance.** Let \(F:V\to V'\)
be an isomorphism carrying \(\omega\) to \(\omega'\) by its top
exterior power, and set \(q'=(\bigwedge^{d-2}F)q\). Applying
\(\bigwedge^dF\) to (50) gives
\[
 Q_{q',\omega'}(Fx,Fy)=Q_{q,\omega}(x,y).          \tag{52}
\]
It follows directly that these comparisons preserve composition. This
naturality statement uses the specified exterior volumes, without finite
freeness. For the determinant and invariance equivalence below, assume V
is finite free of rank d. For an automorphism \(T\) of \(V\), put \(a=\det T\); with the
same fixed volume on both sides the corresponding equation is
\[
 Q_{(\wedge^{d-2}T)q,\omega}(Tx,Ty)
      =a\,Q_{q,\omega}(x,y).                      \tag{53}
\]
Thus preservation of both \(q\) and \(\omega\) implies invariance
of \(Q_{q,\omega}\). Conversely, when \(\det T=1\), invariance of
the form implies preservation of \(q\), using (53), surjectivity
of \(T\), and injectivity of (51). If \(Tq=q\) but \(\det T=-1\),
(53) gives the minus sign instead. Preserving \(q\) alone is
therefore insufficient for the asserted invariance.

**P039 — Rank four, signs and non-unimodular forms.** For an ordered
basis with \(\omega=e_1\wedge e_2\wedge e_3\wedge e_4\), write
\(q=\sum_{i<j}q_{ij}e_i\wedge e_j\). Reordering each complementary
pair of wedges in (50) gives
\[
 (Q_{12},Q_{13},Q_{14},Q_{23},Q_{24},Q_{34})
 =(q_{34},-q_{24},q_{23},q_{14},-q_{13},q_{12}).   \tag{54}
\]
All diagonal entries vanish, and the other entries are determined
by skew symmetry. Define
\(p_q=q_{12}q_{34}-q_{13}q_{24}+q_{14}q_{23}\).
Expanding the exterior square leaves just the three complementary
pairs, each occurring twice with the displayed sign; hence
\[
 q\wedge q=2p_q\,\omega,\qquad \det Q_{q,\omega}=p_q^2.
 \tag{55}
\]
The second identity follows by the determinant expansion of the
alternating matrix (54): for upper entries
\((a,b,c,d,e,f)\), the determinant is \((af-be+cd)^2\).
It is an integer polynomial identity, valid over every commutative
ring. In a ring where two is not invertible, (55)'s first equality
does not define \(p_q\) by division; the displayed polynomial does.

For example, with \(q=a\,e_2\wedge e_3+b\,e_1\wedge e_4\),
one has \(Q(e_1,e_4)=a\), \(Q(e_2,e_3)=b\).
Over \(\mathbb Z\) it is nondegenerate over \(\mathbb Q\) exactly
when \(ab\ne0\), and unimodular exactly when \(|ab|=1\).
There is no permissible automatic rescaling to a unimodular form.
The exterior construction asserts no positivity.

**P040 — Sign normalization and the dual lattice.** Linearity and
(50) give
\[
 Q_{-q,\omega}=-Q_{q,\omega},\qquad
 Q_{q,-\omega}=-Q_{q,\omega},\qquad
 Q_{-q,-\omega}=Q_{q,\omega}.                     \tag{56}
\]
In rank four, \(q\) and \(-q\) have the same exterior square, so
fixing \(\omega\) and \(q\wedge q\) cannot distinguish them.
If a rank-one invariant subgroup of \(\bigwedge^2V\) has primitive
generators \(\pm q_0\) and a specified pair \(x_*,y_*\) satisfies
\(Q_{q_0,\omega}(x_*,y_*)=\pm1\), exactly one generator has that
value \(+1\). This is the precise extra normalization of the sign.

The sign identities require only the specified exterior volume. Over ℤ,
if the value at a pair is ±1, then q and −q are distinct, since equality
would give 1 = −1. Exactly one has value +1, and bilinearity of exterior
multiplication gives (−q) ∧ (−q) = q ∧ q. No finite-free witness is needed
for these assertions.

In rank four, use the ordered basis of P039 and write
(a,b,c,d,e,f) = (q₁₂,q₁₃,q₁₄,q₂₃,q₂₄,q₃₄). Read the bivector as the
alternating matrix on the dual basis
\[
 S(q)=\begin{pmatrix}0&a&b&c\\-a&0&d&e\\-b&-d&0&f\\-c&-e&-f&0\end{pmatrix},
 \qquad p_q=af-be+cd.
\]
Write C(q) for (54). Over every commutative ring,
\[
 C(q)S(q)=S(q)C(q)=-p_q I.                         \tag{57a}
\]
For completeness, direct row-by-column multiplication gives
\[
 C(q)S(q)=\begin{pmatrix}
 -af+be-cd&ed-de&fd-df&fe-ef\\
 -bc+bc&-fa-cd+be&-fb+bf&-fc+cf\\
 ca-ac&ea-ae&eb-cd-af&ec-ce\\
 -ab+ab&-da+ad&-db+bd&-dc+be-af
 \end{pmatrix}=-p_q I.
\]
Taking transposes, using C(q)ᵗ = −C(q) and S(q)ᵗ = −S(q), proves the
other order. The diagonal of S(q) is zero and paired off-diagonal terms
cancel in xᵗS(q)x, so this is an alternating form without division by two.

For an integral rank-four lattice V with p_q ≠ 0, set Λ = V^∨ and define
\[
 Q_\Lambda:=S(q),\qquad c:=p_q;\qquad
 Q_\Lambda=-p_q C(q)^{-1}\quad\hbox{over }\mathbb Q. \tag{57}
\]
The inverse equality follows from (57a): (−1/p_q)S(q) is a two-sided
inverse over ℚ. More generally, for any retained integer c,
−c C(q)⁻¹ = (c/p_q) S(q). Its entries are integral exactly when p_q
divides each of ca, cb, cc, cd, ce, cf. In particular p_q ∣ c suffices;
it is also necessary if the six entries of q have greatest common
 divisor one, by an integral linear combination. Without that extra
primitivity it need not be necessary: q = (2,0,0,0,0,2) has p_q = 4,
yet c = 2 gives an integral matrix. No rescaling is performed.

Invariance can be proved entirely over ℤ. Suppose T ∈ GL₄(ℤ) satisfies
Tᵗ C T = C and put U = T⁻¹. Then C U = Tᵗ C. Therefore
C(U S Uᵗ) = Tᵗ C S Uᵗ = −p_q I = C S.
Multiplication on the left by S gives −p_q(U S Uᵗ) = −p_q S.
Since p_q ≠ 0 and the entries are integers, cancellation proves
U S Uᵗ = S. With A = Uᵗ this is Aᵗ Q_Λ A = Q_Λ.
C need not be invertible over ℤ; cancellation, not an integral inverse
of C, is the justification.

For the frozen native coordinates q = (0,0,6,1,0,0), p_q = 6, and
\[
 S(q)=\begin{pmatrix}0&0&0&6\\0&0&1&0\\0&-1&0&0\\-6&0&0&0\end{pmatrix}.
\]
This is exactly the retained homology form, and (57) is the unchanged
identity Q_Λ = −6 Q₀⁻¹. The basis order, Q₀(γ,δ) = 1 and all signs
remain those of P001.

For general rank, the existing auxiliary statement is retained: for an
integral skew matrix Q and an integer c for which −cQ⁻¹ has integral
entries over ℚ, those entries give an alternating form on V^∨,
preserved by every contragredient of a Q-preserving automorphism.
Here the total matrix inverse is zero when Q is singular. Thus the
separate diagonal-zero and nonsingularity assumptions are unnecessary
for this auxiliary statement. If Q is nonsingular, transpose commutes
with inverse and (−Q)⁻¹ = −Q⁻¹, so the inverse is skew; its diagonal
vanishes over ℚ. If Q is singular the inverse is zero, with the same
conclusion. For T invertible, inversion of TᵗQT = Q gives
T⁻¹Q⁻¹T⁻ᵗ = Q⁻¹ in the nonsingular case, and both sides vanish in the
singular case. Integral entry equality follows from injectivity of
ℤ → ℚ. Evaluation in the dual basis gives the claimed alternating form.
This auxiliary general-rank result supplies consumers whose input is an
arbitrary Q; the rank-four construction above uses only S(q). Parallel
transport and pullback remain distinct as in P001.

## Interfaces and proof status

**P041 — Mathematical interface for consumers.** Output (i) consumes
an exact marked module extension, or the explicitly equivalent
presentation of P006. It returns the comparison (2), the joint gauge
(6), and the commuting identities (8)–(11), rather than a selected
representative of a cohomology class. Output (ii) consumes just
\(R_i,\eta_i,m_i\) and the equations (20); P012 supplies the marked
fixed-vector test. Output (iii) consumes a lattice action and actual
invariant vectors (23); its specified affine representative is (24),
its extension is (26), and its allowable lift change is (32).
Output (iv) consumes a primitive invariant character; any further
quotient \(L\) must be specified as a subgroup of its kernel.
Output (v) consumes the square-zero equation; an integral isomorphism
additionally requires either kernel-image equality or P034's
primitive half-rank hypotheses. Output (vi) consumes the exterior
element and the specified volume; a conserved form requires both
to be invariant. Output (vii) consumes a specified mark and its
signed unit charge.

These outputs are available to CENTER_NATIVE_NOETHER_COMPLEMENT
(K4), outputs N1–N4 and N5's lattice factorization, and to
CENTER_NATIVE_REALIZATION_FUNCTOR (K10), its affine torus realization
and finite-neighbourhood inputs. No output of K4 or K10 is assumed
here. LIB_MAPPING_TORUS_TRANSLATIONS (K3), output on translation
defects and isotopies, is a separate consumer of the quotient groups;
this text does not assert its geometric classification. No period
plane, cusp fan, cap extension, analytic comparison or endpoint
recognition is an input to K1.

**P041a — Paper scope.** This packet supplies the general algebra used in
~/S6-three-steps-V8.tex, “The lattice, monodromy, and conserved
form” (lines 458–560), “The regular bundle and the two finite caps”
(lines 562–621), the quotient-to-image calculation in “The unimodular cusp
cap” (lines 623–648), and the finite affine relations in “Forward step 1 /
backward step 3: the center and the boundary unit” (lines 891–905).
It does not supply the completed-cap receipt or the completed
fundamental-group calculation.

**P041b — Native marked reconstruction target.** The immediate project
receipt is the future CENTER_NATIVE_NOETHER_COMPLEMENT (K4), outputs N1–N4
and the lattice-factorization part of N5. Its mathematical targets on the
existing native data are as follows. Write \(\Lambda_{\mathrm n}\),
\(A_{\mathrm n}\), \(\gamma_{\mathrm n}\), and \(v_{i,\mathrm n}\) for
Center.Native.Λ, homologyRep, γ, and the retained marked vectors, and put
\(K_{\mathrm n}=\ker\gamma_{\mathrm n}\). For each \(s\) with
\(\gamma_{\mathrm n}(s)=1\), extraction must give \(R,\eta,k_i,\ell_i\)
and an additive isomorphism
\[
 \Phi_s:K_{\mathrm n}\oplus\mathbb Z\longrightarrow\Lambda_{\mathrm n},
 \qquad \Phi_s(k,n)=k+ns,
\]
with
\[
 \Phi_s A^\eta_g=A_{\mathrm n,g}\Phi_s,\quad
 \gamma_{\mathrm n}\Phi_s=\operatorname{pr}_2,\quad
 \Phi_s(k,0)=k,\quad
 \Phi_s(k_i,\ell_i)=v_{i,\mathrm n},\quad
 \Phi_{s+t}C_t=\Phi_s.
\]
The \(s=v_{1,\mathrm n}\) view is the unit-charge normalization of P013.

**P041c — Native affine group and orbit-quotient targets.** For N4 the
required comparison is a group isomorphism from (26), evaluated on the
native lattice, to Center.Native.DeckGroup, given by
\[
 (g,c)\longmapsto\bigl((h,x)\mapsto
       (\mathrm{baseAction}(g)h,A_{\mathrm n,g}x+c)\bigr).
\]
It must send \(t_\lambda\) to dTrans \(\lambda\), \(r_i\) to dLiftᵢ,
retain the actual shifts \(v_i/m_i\), and induce the corresponding
homeomorphism of the orbit quotient with OpenCenter. This uses P021
with the native base-action faithfulness, and P024 with the lattice
comparison; it is not an isomorphism obtained solely from the norm
classes in P023.

**P041d — Native exterior and square-zero targets.** N3 applies (50)
on the native cohomology lattice with the retained \(q\) and volume,
and records \(Q_\Lambda=-6Q_0^{-1}\). The specified part of N5 is
\[
 \bar N_\Lambda:\Lambda_{\mathrm n}/\operatorname{im}N_\Lambda
       \xrightarrow{\sim}\operatorname{im}N_\Lambda,\qquad
 [x]\mapsto N_\Lambda x,\qquad N_\Lambda=M_0-I,
\]
after the native equality of kernel and image has been verified.

**P041e — Status of the native targets.** These are exact mathematical
targets for later Lean receipts, not existing declaration names or completed
formal proofs. In particular, no NoetherComplement declaration exists at the
inspected HEAD. K4 must perform the CHARGED substitutions and comparisons;
K1 proves their general suppliers. K10 consumes the affine realization
and finite-action outputs, and K3's geometric translation classification
remains separate. No theorem from another K packet is assumed here.

**P042 — Source reconciliation.** The motivating claims were the
reconstruction and decoration in A01 P003–P006, A02 Theorem 8 and
A04 Theorem 1; A02 equation (29) and Theorem 10 with equation (32);
A01 P026; A01 P015 and A02 Lemma 6; and A01 P013.
Those memo locations specify the questions, not premises of these
proofs. Their reconstruction assertions are established in
P003–P017. The opposite signs in their displayed coordinate
comparisons are resolved by specifying their directions in P008.
P019 establishes exactness before the presentation proof, and
P021 states the faithfulness needed for realization as transformations.
P023 explicitly separates a norm class from a normalized affine shift.
P034–P035 state the integral condition missing from a merely rational
rank argument. P036–P040 separate the volume, the form sign, and
nondegeneracy. No mathematical claim is discharged by citation to a memo.

**P043 — Formal boundary and durable companion inventories.** This file
proves ordinary mathematics. It introduces no Lean declarations and asserts
no completed Lean formalization. The source inventory inspected the
mathematical library at revision dca4198116fa3233c0e6b3a5abd057fdbc97bcbf;
its durable companion copy is
[LIB_MARKED_LATTICE_EXTENSIONS_INTERFACES.md](LIB_MARKED_LATTICE_EXTENSIONS_INTERFACES.md).
The hypothesis register is
[LIB_MARKED_LATTICE_EXTENSIONS_PLACEHOLDERS.md](LIB_MARKED_LATTICE_EXTENSIONS_PLACEHOLDERS.md).
These are inventories, not proof premises or a completed typed ledger.
The original inventories were written in the author's worktree under
Lib/Algebra/MarkedLatticeExtensions; the durable copies include the
primitivity and cohomology-surjectivity clarifications of this acceptance.
Every registered assumption is an explicit theorem input, not an unproved
mathematical supplier.

**P043a — Optional cohomology dictionary and surjectivity.** For comparison
with group cohomology, view \(K\) as a \(\mathbb Z\)-module. The cocycle
equation in the pinned Mathlib low-degree API is
\(\eta(gh)=R_g\eta(h)+\eta(g)\), equal to (4) by commutativity.
Its degree-zero coboundary is \(t\mapsto(g\mapsto R_gt-t)\),
with the same sign as (6). Its quotient map identifies two cocycles
precisely when their difference is a coboundary. That quotient map is
also surjective: every degree-one cohomology class is represented by
a cocycle. These two facts identify its degree-one quotient with the
\(H^1\) in P011; equality of classes alone would not establish this
identification. This comparison concerns only the undecorated quotient:
the coupled coordinates \(k_i\) and their action (6) must still be retained.

The optional source-level comparison uses the pinned Mathlib
LowDegree.lean, specifically mem_cocycles₁_iff, IsCoboundary₁,
H1π_eq_iff, and the surjectivity of H1π (equivalently H1_induction_on
or H1Iso). The source matches are recorded in the durable
[interface inventory](LIB_MARKED_LATTICE_EXTENSIONS_INTERFACES.md);
no compiled comparison theorem is claimed.
