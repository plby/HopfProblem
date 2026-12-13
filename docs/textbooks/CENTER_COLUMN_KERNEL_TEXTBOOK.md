# Kernel projection for an invertible column

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_COLUMN_KERNEL_REVIEW.md against draft SHA256
`c37e422c5144d0aaac44b187d175cda9177c83a8e32721e0bc90233a152a410c`.
Canonicalization changes status text only; the reviewed mathematics is unchanged.

## Statement and conventions

Let A, B and D be abelian groups, equipped with their integer-module structures.
For an integer n and an element x, nx denotes the usual integer multiple: repeated
addition for n positive, zero for n=0, and the negative of the corresponding
positive multiple for n negative. The product A×B has componentwise addition and
integer multiplication. Let F:A×B→D and f:A→D be integer-linear maps, and let
e:B→D be an integer-linear isomorphism. Write e⁻¹:D→B for its inverse. Assume
the following equality for the given maps and every a∈A and b∈B:

    F(a,b)=f(a)+e(b).                                      (1)

Let K=ker F={ (a,b)∈A×B : F(a,b)=0 }, with its induced abelian group and
integer-module structure. Then first-coordinate projection defines an
integer-linear isomorphism P:K→A whose inverse Q:A→K is given by

    P(a,b)=a,                  Q(a)=(a,−e⁻¹(f(a))).         (2)

The value in the second formula is regarded as an element of K. In particular,
every (a,b)∈K satisfies b=−e⁻¹(f(a)). The isomorphism is normalized by the actual
first coordinate, and its inverse is fixed by the maps f and e in (1).
No finite generation, freeness, torsion-freeness, or injectivity or surjectivity
of f is assumed. The groups are allowed to be zero.

## Proof

We first recall the elementary identities for additive maps that will be used.
If h is an additive map between abelian groups, then
h(0)=h(0)+h(0), so cancellation gives h(0)=0. Also
h(x)+h(−x)=h(x+(−x))=h(0)=0, which gives h(−x)=−h(x).
For a nonnegative integer n, induction on n gives h(nx)=nh(x): the zero case
uses h(0)=0, and the induction step uses
h((n+1)x)=h(nx+x)=h(nx)+h(x). For a negative integer n=−m, with m positive,
the same conclusion follows from
h(nx)=h(−(mx))=−h(mx)=−(mh(x))=nh(x).
Thus additivity implies compatibility with every integer multiple. Conversely,
the integer-linearity assumed here includes additivity.

The inverse e⁻¹ is additive. Indeed, if d,d'∈D, additivity of e gives

    e(e⁻¹(d)+e⁻¹(d'))=d+d'=e(e⁻¹(d+d')).

Injectivity of e therefore gives
e⁻¹(d+d')=e⁻¹(d)+e⁻¹(d'). By the preceding argument, e⁻¹ preserves zero,
negatives and integer multiples as well. These conclusions also follow from
the assumption that e is an integer-linear isomorphism; the argument explains
the precise inverse identities needed below.

The set K is closed under the required operations. Since F is additive,
F(0,0)=0. If x,y∈K, then F(x+y)=F(x)+F(y)=0, and F(−x)=−F(x)=0.
For every integer n and x∈K, integer-linearity gives F(nx)=nF(x)=0.
Consequently the operations on K are the restrictions of the componentwise
operations on A×B. Define P:K→A by P(a,b)=a. If x=(a,b) and y=(a',b')
belong to K, then P(x+y)=a+a'=P(x)+P(y). Also P(nx)=na=nP(x) for
every integer n. Hence P is integer-linear.

For a∈A, put q(a)=(a,−e⁻¹(f(a))) in the product A×B. Formula (1), preservation
of negatives by e, and the inverse identity e(e⁻¹(d))=d give

    F(q(a))=f(a)+e(−e⁻¹(f(a)))
           =f(a)−e(e⁻¹(f(a)))
           =f(a)−f(a)
           =0.

Thus q(a) lies in K, so it defines a map Q:A→K with the second formula in (2).
Its additivity can be checked in the ambient product. For a,a'∈A,

    −e⁻¹(f(a+a'))
      =−e⁻¹(f(a)+f(a'))
      =−(e⁻¹(f(a))+e⁻¹(f(a')))
      =−e⁻¹(f(a))−e⁻¹(f(a')).

Here the last equality uses commutativity of B. Together with the first
coordinate a+a', this proves Q(a+a')=Q(a)+Q(a') in K: the two elements have
equal coordinates in A×B. The earlier fact about additive maps now gives
Q(na)=nQ(a) for all integers n. Thus Q is integer-linear too, with no choice
of generators or presentations of any of the groups.

The first inverse identity follows directly from the coordinates:

    P(Q(a))=P(a,−e⁻¹(f(a)))=a.

For the other identity, take x=(a,b)∈K. Its kernel equation and (1) give
f(a)+e(b)=0. Adding −f(a) to both sides yields e(b)=−f(a). Applying e⁻¹,
using e⁻¹(e(b))=b and preservation of negatives, yields

    b=e⁻¹(−f(a))=−e⁻¹(f(a)).                              (3)

Consequently Q(P(x))=Q(a)=(a,−e⁻¹(f(a)))=(a,b)=x, first as an equality of
ordered pairs and hence as an equality of elements of K. This proves both
inverse laws, so P and Q are mutually inverse integer-linear maps.

Equation (3) also shows uniqueness of the second coordinate above any given
first coordinate. There is therefore no arbitrary choice of an isomorphism
in (2): P is the specified projection, and Q is its uniquely determined
inverse. The proof applies without alteration when any of the groups is
zero; it never chooses a nonzero element, a basis, or a finite generating set.
This establishes the stated equivalence with both coordinate formulas. ∎

## Provenance and scope appendix

This draft answers CENTER_COLUMN_KERNEL_TEXTBOOK_PLAN.md, using the bounded
source observation CENTER_COLUMN_KERNEL_SUPPLIER_OBSERVATION.md. The existing
source is Hopf/Proof/LCP/IntegralHomology.lean:22465–22491, containing the private
additive helper kernelProjectionAddEquiv_mo1973_30150 and the public
ThreefoldHomologyTopDegreeAlgebra.kernelEquivOfColumnIso. This appendix identifies
provenance only; it does not select a future API, file placement, or treatment
of the legacy helper. The neighboring surjectivity statement is not a second
target of this proof.

All mathematics above is general integral algebra and is FREE. A later use with
cusp and elliptic coordinates must separately supply the actual invertible
column and equation (1). This proof neither establishes geometric invertibility
nor identifies ambient homology with K. It does not select or complete a native
H6-to-Z route. No old ambient homology or sphere-recognition result is used.

The ordinary proof is now canonical following independent review. Its additive
decomposition and placement are recorded separately in CENTER_COLUMN_KERNEL_DECOMPOSITION.md.
No typed ledger, Lean probe, production edit, build, commit or child agent was
involved in this canonicalization.
