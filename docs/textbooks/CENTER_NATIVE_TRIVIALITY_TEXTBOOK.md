# Closing the native zero-framing fundamental-group argument

2026-09-19. Ordinary Stage1 DRAFT for one different-agent mathematical review.
This is a continuous proof, not a decomposition, placement or formal interface.
The preceding finite-power conclusions are accepted ordinary mathematics;
their native formal implementation remains pending. No formal triviality
result is asserted to have been implemented by this text.

## Statement and precise preceding inputs

### NT0 — Actual marked inputs and target

Let M be the actual zero-framing native Center, with its already fixed marked
point m_*, and set G=π₁(M,m_*). All group products below use its fixed
fundamental-group convention. Let L=ℤ⁴ in the already fixed coordinate order.
Let φ:L→G be the actual marked lattice homomorphism, so φ(v+w)=φ(v)φ(w).
Let x and y be the same first and second native marked meridians, respectively.
Put ε=(1,2,−4,0) and c=φ(ε). No generator, marking or basepoint is changed.

The preceding accepted lattice, cusp-product and generation arguments give

    φ(v)=c^{v₀} for every v∈L,       xy=1,

and commutativity of the whole group G. Here v₀ is an integer and the power
includes negative exponents. They also give the following precise native
determination property: for every monoid T and homomorphisms f,g:G→T,
agreement on every φ(v), on x, and on y implies f=g. Homomorphisms here
preserve multiplication and identity. This property was obtained from the
actual regular inclusion and its surjectivity, not from an assumed native
presentation. Its target may in particular be G itself.

Let r be the existing common normalization-reversal flag, the SAME flag for
both meridians. Define c₀=c if r is true, and c₀=c⁻¹ if r is false. The
preceding accepted finite-cap proof gives the two oriented equations

    x³=c₀,                         y⁴=c₀⁻¹.

The exponents 3 and 4 are natural powers. These equations are inputs from
that proof with its actual local insertion, fibre marking and whisker
transport; we do not rederive their geometry or assume old global equations.
In particular the second right-hand side is the inverse of the SAME c₀.
We shall prove c₀=c=x=y=1, then φ(v)=1 for every v, and finally a=1 for
every a∈G. This last assertion is triviality of the based group G.

## The elementary residual-relation calculation

### NT1 — FREE residual cancellation and unit interpretation

First work in any group H, with elements d,u,v satisfying

    uv=1,                    u³=d,                    v⁴=d⁻¹.

This is reusable group algebra, independent of the native construction.
No assertion that d,u,v generate H, or present H, is made. Their commutation
is not needed for this zero-framing calculation: after eliminating v, all
remaining powers are powers of the single element u. Thus the calculation
also applies to a commutative group, as in the native application, without
changing the preceding geometric need for ambient commutativity.

Multiply uv=1 on the LEFT by u⁻¹. Associativity and the inverse laws give

    u⁻¹(uv)=(u⁻¹u)v=1v=v,             u⁻¹1=u⁻¹,

so v=u⁻¹. No interchange of u and v is used. The inverse of a product ab
is b⁻¹a⁻¹: multiplying these two expressions in either order, associativity
brings a factor bb⁻¹ or a⁻¹a together and the product is 1. Repeating this
identity for four equal factors yields (u⁴)⁻¹=(u⁻¹)⁴; for three equal factors
it yields (u³)⁻¹=(u⁻¹)³. Equivalently, these identities follow by induction
on the number of equal factors. Hence substitution in v⁴=d⁻¹ gives

    (u⁴)⁻¹=(u⁻¹)⁴=v⁴=d⁻¹.

Taking inverses of both sides gives u⁴=d. In detail, the inverse of an
inverse is the original element: a is the inverse of a⁻¹ because both
a⁻¹a and aa⁻¹ equal 1, and inverses are unique. Consequently the last
display has inverse equality u⁴=d. Combining it with u³=d gives u⁴=u³.
By the definition of natural powers and associativity, u⁴=u³u. Therefore

    u³u=u³=u³1.

Multiply this equality on the LEFT by (u³)⁻¹. The left side becomes
((u³)⁻¹u³)u=u; the right side becomes ((u³)⁻¹u³)1=1. Thus u=1.
It follows that d=u³=1·1·1=1, and v=u⁻¹=1⁻¹=1. The last inverse equality
holds because 1·1=1, so 1 is its own inverse. We have proved all three
elements are identities, not yet that every element of an arbitrary H is.

This is exactly the zero-framing residual unit calculation. In the paper's
additive notation for commuting residual elements u,d, the two relations
are 3u−d=0 and 4u−d=0. Subtracting the first from the second gives u=0,
and substitution gives d=0. The relation rows (3,−1) and (4,−1) have
determinant 3(−1)−4(−1)=1, an integer unit. The displayed multiplicative
cancellation expands that same subtraction without assuming an abstract
presentation or identifying any group with a cokernel. It is specifically
the zero-framing case: uv=1 introduces no extra central power into v=u⁻¹.
In the oriented native notation d is c₀. Replacing c by c⁻¹ when the common
flag is false does not change either of these two relations in u,d.

## Substitution into the actual marked native group

### NT2 — Native substitution and common-flag recovery

Apply the preceding group calculation with H=G, d=c₀, u=x and v=y.
Every hypothesis is precisely one of the stated native equations at m_*:
xy=1, x³=c₀, and y⁴=c₀⁻¹. We obtain c₀=1, x=1 and y=1. This step uses no
new relation or identification with another global group. The previously
proved ambient commutativity is compatible with the calculation and was
essential to the accepted finite-cap whisker argument supplying its inputs;
we have not removed that hypothesis from the earlier geometric argument.

Now recover the fixed positive lattice element c rather than leave its
orientation implicit. If r is true, c₀=c, so c₀=1 immediately gives c=1.
If r is false, c₀=c⁻¹, so c⁻¹=1. Taking inverses gives
c=(c⁻¹)⁻¹=1⁻¹=1. These two cases exhaust the flag. There is no independent
choice of sign at either meridian and no new choice of lattice generator.
Thus c₀=c=x=y=1 in both cases.

### NT3 — Every integer lattice image is the identity

For every v∈L the accepted lattice formula now gives φ(v)=1^{v₀}=1.
To include every integer exponent explicitly, for n≥0 the natural power
1ⁿ is 1 by induction: 1⁰=1 and 1^{n+1}=1ⁿ·1=1. For n<0 write n=−k
with k>0. By the definition of negative integer powers,
1ⁿ=(1^k)⁻¹=1⁻¹=1. Hence no lattice vector, including one with negative
first coordinate, is excluded from this conclusion.

## From identities on the marked family to every element

### NT4 — FREE identity-versus-one determination principle

We finish using the precise determination property, not a presentation.
For clarity, the following principle is again reusable algebra. Suppose a
family in a group H determines homomorphisms H→H and every member of that
family equals 1. Consider two homomorphisms with the SAME source and target:
the identity endomorphism I, given by I(a)=a, and the constant-one map E,
given by E(a)=1 for every a. They are different definitions; equality of
these maps is the conclusion to prove, not an assumption.

The identity map preserves the identity and multiplication because
I(1)=1 and I(ab)=ab=I(a)I(b). The constant-one map also preserves them:
E(1)=1 and E(ab)=1=1·1=E(a)E(b). Thus both are homomorphisms into the
underlying monoid of H. If s is one of the specified family members, its
assumed identity s=1 gives I(s)=s=1=E(s). Determination therefore implies
I=E as maps. Evaluating this equality at any a∈H gives a=I(a)=E(a)=1.
This is the identity-endomorphism instance of the conditional constant-one
principle; it does not confuse the identity map with a constant map before
applying determination.

### NT5 — Native triviality by evaluation

For the actual native G, the family is exactly all φ(v), together with x
and y. We have proved each of these elements equals 1. Thus I(φ(v)) and
E(φ(v)) are equal for every v, and the same holds at x and y. Apply the
already proved native determination property with target monoid G to
obtain I=E. For an arbitrary a∈G, evaluation now gives a=1. Since every
group has its identity element, G has exactly one element. This proves
triviality of π₁(M,m_*) with the specified native space and marked point.

The residual element calculation and the determination principle are FREE
ordinary group/monoid mathematics. Substitution of the actual native maps,
marked relations and common flag is CHARGED. No formal owner or new group
structure is selected here. The proof assumes neither a presentation of G
nor an old global triviality theorem; it does not prove a further statement
about homology, a circuit, sphere recognition or analytic realization.

## Separate provenance and status appendix

This appendix is not an additional mathematical premise or a formal plan.
Paper ~/S6-three-steps-V8.tex, SHA256
d5b6fe78d24cbf3994ca77fa0171503c6661e35bc99e4c8280e04fb5eb117a91,
lines885–990: zero-framing residual relations, elimination and unit matrix.
The general presentation/cokernel claim is not imported as a statement about
native G. The elementary relation subtraction is expanded above, and native
determination supplies the actual final passage to all group elements.

Complete accepted ordinary inputs read, with matched SHA256:
CENTER_NATIVE_GENERATION_TEXTBOOK.md,
90257dad2f01bedc802dec69a97d3f0bc6e6c1cb528042716fda61cfed14d756;
CENTER_NATIVE_ELLIPTIC_POWERS_TEXTBOOK.md,
380a476d6e45ffaa5807e3c58441e8d14b009d28a2209d6a3c9fcc1eb6de630b.
Their accepted lattice and cusp-product inputs and precise same-marking
conventions are retained, not re-proved or changed. Historical “ambient
commutativity pending” wording in the preserved elliptic text is superseded
by the current committed ground, but its finite-power formal implementation
is still pending. Accepted ordinary mathematics and completed formal outputs
are distinct statuses throughout this draft.

A bounded committed-source comparison used only git show at
329721625f60b52c08c911e392dcaabc58b4dfea in ~/hopf:
Hopf/Proof/LCP/BoundaryTopology.lean around20874–20918. The historical
TwistGroup.main_realization_generators_eq_one is generic group algebra
packaged through a presentation realization. Its neighboring old PiOne
triviality proof uses identity versus constant-one determination. Neither
the old global conclusion nor its presentation is a premise here. No
different geometric route or missing mathematical step was found; the
direct residual cancellation is the paper's zero-framing unit argument.
Later independent placement may decide reusable formal ownership; this
ordinary draft makes no API or implementation selection.

Only this durable ordinary DRAFT was written. No factoring, canonicalization,
placement, typed interface, compiler, probe, production edit, commit, child,
/tmp or outward action. Stop for one different-agent mathematical review.

<!-- BEGIN CANONICAL ACCEPTANCE METADATA -->
## Canonical acceptance

2026-09-19. CANONICAL ordinary proof after root acceptance of the one
independent ordinary GO, without corrections. Immutable complete original:
CENTER_NATIVE_TRIVIALITY_TEXTBOOK_DRAFT.md, SHA256
bb5a501dc74ca51576cf48bea5b968e71c8be31b1a20350ff43bcef5c0be5bfa.
Independent CENTER_NATIVE_TRIVIALITY_TEXTBOOK_REVIEW.md, SHA256
09d28f93b9af56d364d6e671ecf589cfaf3f280d2b2a1b7d9b7a688b39b59eba.

Only six NT0–NT5 coordinate headings and this final metadata were added.
Every original byte remains in order, including historical DRAFT/status and
provenance statements, superseded by this acceptance note. The companion
CENTER_NATIVE_TRIVIALITY_DECOMPOSITION.md adds ordinary inputs/outputs and
ownership classifications only. No placement or formal interface is chosen.
Finite powers remain accepted ordinary inputs with native formal work
pending; this canonicalization is not a formal triviality result.
<!-- END CANONICAL ACCEPTANCE METADATA -->
