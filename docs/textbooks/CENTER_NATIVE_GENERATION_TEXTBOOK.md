# Native marked determination and ambient commutativity

2026-09-19. CANONICAL after accepted independent ordinary GO; no corrections.
This is a continuous ordinary proof, not a decomposition or formal interface.
It proves determination of homomorphisms out of the actual native fundamental
group and, using the accepted lattice and cusp-product conclusions, that this
group is abelian. It does not prove that this group is trivial.

## Actual based objects and retained inputs

### NG0 — Actual based inputs and marked identities

Let M be the independently assembled zero-framing native Center and R its
retained regular piece. Let i:R→M be the actual quotient inclusion. Fix the
already chosen normalized regular parameter b*, and let r* be the regular
zero-section point at b*. Put m*=i(r*). Throughout, use the based groups

    E=π₁(R,r*),                 G=π₁(M,m*),

with their fixed multiplication convention. The actual inclusion induces
the group homomorphism q:E→G. We use the established native regular-inclusion
surjectivity: every a∈G is q(e) for some e∈E. This is a statement about this
native inclusion at this marked point, not an identification with another
assembled space or another fundamental group.

Write L=ℤ⁴ additively in the same ordered coordinates as the accepted lattice
argument. The actual marked fibre loops give an additive-to-multiplicative
homomorphism λ:L→E: λ(0)=1 and λ(v+w)=λ(v)λ(w). Let μ₀,μ₁∈E be the classes
of the actual compatibly normalized regular meridian loops. Each is obtained
from the specified regular-base meridian at the normalized marked point by
the actual regular zero-section. These are the same two marked loops, in the
same label order and with the same normalization convention, used in the
accepted conjugation and cusp-product arguments. No new meridian or conjugate
representative is selected here.

The retained regular-bundle generator theorem is an input about E alone.
We use its following homomorphism-determination formulation: for any monoid T
and any identity- and multiplication-preserving maps a,b:E→T, if

    a(λ(v))=b(λ(v)) for every v∈L,
    a(μ₀)=b(μ₀),                 a(μ₁)=b(μ₁),

then a=b on all of E. This is the marked regular-bundle generator result
underlying the regular fibre-lattice/free-base description. In particular,
it is not a generator theorem about G assumed without proof. It requires no
commutativity of T. We take this retained regular result, not any old global
homomorphism-determination or centrality conclusion, as the source input.

Define the actual native images by composition:

    φ(v)=q(λ(v)),                x=q(μ₀),       y=q(μ₁).

These identities identify the whole maps and both meridian images at m*.
The source point for λ and both μ's is r*, so q is the very same based map
in all three expressions; no basepoint-change isomorphism is inserted.

Let ε=(1,2,−4,0), let γ(v)=v₀ be the first coordinate, and put c=φ(ε).
The accepted lattice-collapse argument, with the actual marked kernel and
conjugation premises, supplies

    φ(v)=c^{γ(v)} for every v∈L,              cx=xc.       (1)

It also supplies commutation with y, but this proof does not need that
additional conclusion. Powers in (1) have integer exponents, including
negative exponents. The accepted native cusp-product argument supplies

    xy=1.                                                (2)

These are mathematical inputs at the SAME marked point with the SAME φ,x,y.
We do not reprove them here. Their accepted ordinary proofs are available;
the separate formal native substitution of the lattice conclusion remains
future work and is not asserted already completed by this draft. In the
paper's first-basis notation c is also the image of (1,0,0,0), by the accepted
generator identification. The definition c=φ(ε) fixes the exact element used
here; there is no independent sign choice or replacement by its inverse.

## Transporting marked determination through the actual surjection

### NG1 — FREE surjective transport of determination

The following elementary argument is FREE group/monoid mathematics. Given
a surjective group homomorphism q:E→G and a family in E which determines
homomorphisms into every monoid, the image family determines homomorphisms
out of G into every monoid. To prove this, let T be any monoid and let
f,g:G→T preserve identity and multiplication. Suppose they agree on every
image of the given family. The composites f∘q and g∘q also preserve identity
and multiplication, and agree on the original family. Source determination
therefore gives f(q(e))=g(q(e)) for every e∈E. For any a∈G, surjectivity
provides e with q(e)=a. Substitution gives f(a)=g(a). Since a was arbitrary,
f=g. No inverse or cancellation in the target monoid is used in this step.

### NG2 — Native marked determination

Apply this argument to the actual marked objects above. More explicitly,
suppose f,g:G→T satisfy

    f(φ(v))=g(φ(v)) for every v∈L,
    f(x)=g(x),                   f(y)=g(y).               (3)

For each v, the first equality in (3) is exactly agreement of f∘q and g∘q
at λ(v), because φ(v)=q(λ(v)). The last two equalities give agreement at
μ₀ and μ₁ because x=q(μ₀), y=q(μ₁). The retained REGULAR determination
theorem applies to these composites and the preceding preimage argument
proves f=g on G. This is native homomorphism determination, with arbitrary
target monoid and no use of (1) or (2). Its specialization to actual maps
is CHARGED; the surjective transport argument itself is FREE.

### NG3 — Constant-one consequence

A useful immediate consequence is the following. If a homomorphism f:G→T
sends every φ(v), x and y to the identity of T, then f is the constant-one
homomorphism. Indeed the map e:G→T with e(a)=1 for every a preserves identity
and multiplication, since 1·1=1. The stated hypotheses say exactly that f
and e agree on the determining family. Native determination gives f=e.
This is a conditional statement about a homomorphism; it does not assert
that these native generators themselves are one.

## Elementary algebra needed for the commutativity argument

### NG4 — Inverse and integer-power commutation

We give the FREE algebra in full, before applying it to the actual native
group. First, in any group, ab=ba implies ab⁻¹=b⁻¹a. Multiply ab=ba on
the left by b⁻¹ and on the right by b⁻¹ to get b⁻¹a=ab⁻¹, then reverse
the equality. Also abⁿ=bⁿa for every nonnegative integer n: the case n=0
is a1=1a, and, if abⁿ=bⁿa, associativity and ab=ba give

    ab^{n+1}=(abⁿ)b=(bⁿa)b=bⁿ(ab)=bⁿ(ba)=b^{n+1}a.

For n<0 write n=−k with k>0. The already proved inverse commutation
ab⁻¹=b⁻¹a and the nonnegative argument applied to b⁻¹ give
abⁿ=a(b⁻¹)^k=(b⁻¹)^k a=bⁿa. Thus commuting with an element means
commuting with all its integer powers. Commutation is symmetric because
ab=ba can be read in either direction. Every element commutes with itself.

### NG5 — Conjugation and fixed-element equivalence

Next, for a fixed a in any group, define conjugation C_a(t)=ata⁻¹.
It preserves identity, since a1a⁻¹=1. It preserves multiplication because

    C_a(s)C_a(t)=(asa⁻¹)(ata⁻¹)
               =as(a⁻¹a)ta⁻¹=asta⁻¹=C_a(st).

Here only associativity and the inverse laws are used. Consequently C_a
and the identity map are group homomorphisms, also viewed as homomorphisms
of monoids. If a commutes with t, then C_a(t)=taa⁻¹=t. Conversely, if
C_a(t)=t, multiply ata⁻¹=t on the right by a; associativity and a⁻¹a=1
give at=ta. Thus an element commutes with a specified t precisely when
its conjugation fixes t.

### NG6 — Determination implies centrality

Combining this observation with a homomorphism-determining family gives
the FREE centrality criterion used below: if a commutes with every member
of that family, then a commutes with every group element. For conjugation
C_a and the identity agree on the family, hence agree everywhere by
determination; the preceding right multiplication then proves at=ta for
every t. This is the full argument, not an assumption of ambient centrality.

## Applying the criterion to the native images

### NG7 — Ordered meridian elimination

First eliminate the second meridian without changing order. Equation (2)
is xy=1. Multiplying on the LEFT by x⁻¹ gives

    (x⁻¹x)y=x⁻¹1,              hence y=x⁻¹.              (4)

We do not replace xy by yx during this deduction. In particular, any
commutation with y used below follows from (4), not from an unproved claim
that all ambient elements commute.

### NG8 — Centrality of c

We first show that c is central in G. For every v, (1) identifies φ(v)
with an integer power of c. Since c commutes with itself, the elementary
integer-power argument proves cφ(v)=φ(v)c. Also cx=xc by (1). The inverse
commutation argument and (4) then give cy=yc. Thus conjugation C_c agrees
with the identity on every φ(v), x and y. Applying the native determination
result (3), with target monoid the underlying monoid of G, gives C_c equal
to the identity on all of G. The centrality criterion therefore yields

    ca=ac for every a∈G.                                 (5)

### NG9 — Centrality of x

Now show that x is central. Symmetry of cx=xc gives xc=cx. The power
argument and (1) give xφ(v)=φ(v)x for every v. The element x commutes with
itself; it commutes with x⁻¹ by the same inverse argument, and hence with
y by (4). Conjugation C_x thus agrees with the identity on the complete
native determining family. Again (3) and the centrality criterion give

    xa=ax for every a∈G.                                 (6)

### NG10 — Ambient commutativity

Finally let a∈G be arbitrary. Equation (5), read symmetrically, says that
a commutes with c, hence with all integer powers c^{γ(v)}=φ(v). Equation
(6), read symmetrically, says that a commutes with x, and its inverse
commutation consequence says that a commutes with y=x⁻¹. Thus C_a fixes
every element of the native determining family. Applying (3) to C_a and
the identity and then multiplying on the right as above proves at=ta
for every t∈G. Since a was arbitrary, any two elements of G commute.
This is precisely the assertion that G is abelian.

This proof implements the elementary commuting-generators step by its
equivalent homomorphism-determination/inner-conjugation argument. All lattice
images reduce to powers of the fixed c, the second marked meridian reduces
to x⁻¹, and the determining family is thereby controlled by the commuting
c and x. We have not presumed an unproved presentation of the native group,
permuted factors before their commutation was proved, or assumed that c or
x has infinite order. Either may have finite order or be the identity.

## Scope and separate provenance

Surjective transport of determination, the conditional constant-homomorphism
consequence, integer-power commutation and the inner-conjugation criterion
are FREE algebra. Applying them to the actual regular/native based groups,
maps and marked classes is CHARGED. The retained marked regular generator
theorem is an explicit input about the REGULAR piece, not old global
generation in disguise. Only the established native surjection, accepted
lattice formula/first commutation and accepted native product are additionally
used. No finite-cap power, elliptic whiskering, ambient-group triviality,
homology conclusion or endpoint replacement is a premise or conclusion.

Source paper: ~/S6-three-steps-V8.tex, SHA256
d5b6fe78d24cbf3994ca77fa0171503c6661e35bc99e4c8280e04fb5eb117a91,
lines 893–951: regular semidirect-product description, hidden-kernel step
and the residual commuting-generators paragraph. The zero-framing case
uses xy=1; the displayed finite powers are deliberately not used here.
Accepted ordinary inputs: CENTER_NATIVE_LATTICE_COLLAPSE_TEXTBOOK.md,
SHA256a360042eeda77c96f27d1786e1b342f59b0f6e5369b88f720cb027a2667060b6,
and CENTER_NATIVE_CUSP_PRODUCT_TEXTBOOK.md,
SHA256d3daea608ba4a69480974d240319a7b13103fce852a06402a2b20277464e0851.
Their hashes and the paper hash were matched.

Committed source provenance was inspected at342fa317829b014cd436b863b32d90fc6127516f.
The actual native objects and surjection are regularPieceInclusion,
regularPieceInclusion_fundamentalGroup_surjective, regularLatticeImage,
markedPoint and markedMeridian in W4W1/CenterNativeFundamentalGroup.lean.
The regular input is PeriodFamily.markedRegularFundamentalGroupHom_ext
in Hopf/Proof/LCP/BoundaryTopology.lean:12876, with its underlying marked
regular generator theorem immediately above. The retained marked section
identification gives exactly the μ₀,μ₁ source classes used here.
W4W1/UnitVanKampenConsumer.lean:sourceHom_ext was inspected only for the
REGULAR supplier and map convention; its old global target/result is not
an input. BoundaryTopology:20724–20818 was inspected only to distinguish
old global packaging from the generic argument. No old global hom_ext,
c_mem_center, meridian_first_commute or all_commute is used as a premise.
CENTER_NATIVE_PI1_RELATORS_FRONTIER.md explains why ambient commutativity
is needed before the later retained elliptic marked-whisker route; that
later route is not executed or proved in this draft.

Only this ordinary DRAFT was written. No formal signatures, placement,
additive decomposition, canonicalization, compiler/probe/build, production
edit, child or outward action. Stop for a different-agent ordinary review.

<!-- BEGIN CANONICAL ACCEPTANCE METADATA -->
## Canonical acceptance metadata

Root accepted independent ordinary GO with no corrections on 2026-09-19.
The immutable complete reviewed original is
CENTER_NATIVE_GENERATION_TEXTBOOK_DRAFT.md, SHA256
39943b2c4dd83dba32d5b735c1459f6189e23d93d83781992cac031e2e9e45e2.
Independent ordinary review CENTER_NATIVE_GENERATION_TEXTBOOK_REVIEW.md,
SHA25623777872aa94d17f8ec6bd5b15d198864986b1c2ea29b14c074177168ae04716.
Only the opening status, eleven NG0–NG10 headings and this final metadata
differ from the original. Every original sentence, equation and provenance
line remains in order, including historical DRAFT/no-decomposition wording;
this acceptance supersedes that historical status. Ordered ordinary inputs,
outputs and ownership classification are added separately in
CENTER_NATIVE_GENERATION_DECOMPOSITION.md. No placement or formal alignment
is selected here; those remain later stages.
<!-- END CANONICAL ACCEPTANCE METADATA -->
