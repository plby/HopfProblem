# Canonical fixed Ford action and doubled chamber

Frozen 2026-09-29 after DIFFERENT mathematical GO without corrections for the
COMBINED argument. Review CENTER_LCP_FREE_FORD_ACTION_TEXTBOOK_REVIEW.md,
SHA256 9b16440a40d96d321fa9ee536d683cfe49debb825dada71e05a8e54405b8d49d.

The two complete reviewed artifacts follow byte-for-byte, source supplement
first and original instance draft second. Supplement SHA256
63225b07e83e830f393203435431c18dcc56f1923febd3090e3878b2c16b53a5;
draft SHA256 18e76b861d2eff7fa57fea1f091e3289078a7fde9afa7446408dd1144ba4b4a2.
Historical NOT GO, pending-review and unverified-source wording in those
preserved artifacts is superseded ONLY by their combination and this review.
Vinberg supplies the invoked general reflection theorem; the supplement's
local-sector deductions supply the additional chamber/stabilizer/local-finiteness
and developing conclusions. Its order is noncircular; the draft's derivation
of local finiteness from developing is an alternative explanation, not an
input to the supplement's proof of developing.

This is ordinary mathematical acceptance, NOT a formal supplier or production
receipt. The invoked FREE reflection theorem and supplementary general facts
must retain explicit homes and formal proof coverage in subsequent axes.
No assumption replacing them, cheap-formalization claim, quotient/analytic
realization or whole-Center conclusion is authorized by this freeze.

## Reviewed source and general deductions — verbatim

# Ideal-triangle reflection source check

2026-09-29. SOURCE_CHECK_READY. Separate bounded source report, not an
independent mathematical review, canonical freeze, or formal supplier.
The action draft is preserved at SHA256
18e76b861d2eff7fa57fea1f091e3289078a7fde9afa7446408dd1144ba4b4a2
and remains NOT GO pending root disposition and DIFFERENT mathematical review.

## Result

The original Russian Vinberg article supplies an applicable general reflection
statement with unbounded-polyhedron conventions. Its statement gives the
faithful Coxeter presentation and chamber tiling. Ordinary local-sector
arguments below derive the additional closed-chamber orbit, stabilizer,
group-indexed local-finiteness and developing-homeomorphism conclusions.
Those arguments are new explanatory deductions for review, not quotations
or assertions that Vinberg stated all those conclusions in this form.
Thus the previous source-access gap has a candidate resolution; this report
does not independently approve the draft or certify native formal coverage.

## Exact sources and access evidence

E. B. Vinberg, “Hyperbolic reflection groups,” original Russian article,
Uspekhi Matematicheskikh Nauk 40:1(241) (1985), pp.29–66.
[Official Math-Net record](https://m.mathnet.ru/eng/rm2140).
[Official Russian full text](https://m.mathnet.ru/php/getFT.phtml?jrnid=rm&option_lang=eng&paperid=2140&what=fullt).
The English translation is Russian Mathematical Surveys 40:1 (1985),
pp.31–75, DOI 10.1070/RM1985v040n01ABEH003527; that DOI fetch failed.
Page numbers below refer ONLY to the Russian original actually read.

Applicable locations: Introduction item 1, p.29, unnumbered reflection
theorem and presentation (1); Introduction item 2, p.30, plane polygons;
Chapter I, §1 item 1, pp.35–36, polyhedron definition; §1 item 3, p.37,
boundary-at-infinity convention. The browser retrieved the full 38-page
Russian PDF as extracted text. Relevant passages were read at PDF pages
0–1 and 6–8. OCR drops some word endings but the defining conditions and
conclusions are intelligible. Screenshot attempts for pages0,1,6 failed
with cache-miss errors; no visual verification is claimed.

Source claims, paraphrased: a convex polyhedron is an intersection of closed
half-spaces with nonempty interior and locally finite bounding hyperplanes;
the article thereafter uses finitely many faces. It explicitly includes
unbounded finite-volume polyhedra. A Coxeter polyhedron has bounding
hyperplanes either disjoint or meeting at the angle π/m on its side,
for an integer m≥2. Reflections in these hyperplanes generate a discrete
group whose translates cover the space with pairwise disjoint interiors.
The involution and angle relations give its presentation; a disjoint pair
has no angle relation. The plane discussion permits m=infinity, and points
at infinity are points of the boundary of the hyperbolic-space completion.
The reflection theorem is stated here as background, not proved in this
article passage. Introduction item 4, p.33, connects it to the Poincaré
method. These are established-source inputs invoked, not reproved here.

Ratcliffe lead: John G. Ratcliffe, *Foundations of Hyperbolic Manifolds*,
third edition, Springer, 2019, GTM149, ISBN978-3-030-31597-9.
[Publisher book record](https://link.springer.com/book/10.1007/978-3-030-31597-9)
and [Chapter7, “Classical Discrete Groups,” pp.260–333](https://link.springer.com/chapter/10.1007/978-3-030-31597-9_7)
were accessed. The chapter is subscription content; its preview PDF failed
to fetch. The suggested Theorems7.1.3–7.1.4 and their definitions were NOT
read there, so Ratcliffe supplies no verified theorem in this report.
No mirror copy of the book was used. The earlier Davis limitation stands.

## Instance hypothesis check

Use P={z in U:−1/2≤Re z≤√2/2, |z|≥1}, exactly the draft triangle.
Its three supporting geodesics are two vertical lines and the unit circle.
They cut out three genuine, nonredundant closed half-planes with nonempty
interior. The finite family automatically satisfies Vinberg's local-finiteness
condition on bounding hyperplanes; that condition concerns the ORIGINAL
three hyperplanes, not the as-yet-unproved tessellation. The vertical lines
are disjoint in U although asymptotic at infinity. The other two pairs meet
at the angles π/3 and π/4 on the side containing P, as computed in the
preserved draft. Thus every hyperplane-pair condition holds literally.
The ideal point is outside U and does not introduce a finite-order relation.
No boundedness hypothesis is present in the checked source definition.

The source statement therefore gives the actual transformation group Γ
with presentation t_i²=1, (t2t0)^3=1, (t2t1)^4=1 and no relation for
(t0,t1), acting with P as a tiling chamber. Identifying the abstract group
with Γ uses precisely the assertion that these relations are defining,
not merely relations satisfied by the displayed transformations. The draft's
explicit semidirect-product algebra then identifies its even subgroup with
the original C3*C4 and its literal two matrices. None of this changes the
generators or action conventions.

## Ordinary deductions from the source tiling statement

Here we use “pairwise disjoint interiors” for distinct transformation-group
labels, the fundamental-polyhedron meaning of the cited statement. In
particular two different labels cannot have the same chamber. All deductions
below hold for a finite-sided hyperbolic polygon with ordinary angles π/m
and any ideal vertices. They are FREE mathematics.

Fix p in P. Let J(p) be the original sides containing p, and let H_p be
the group generated by their reflections. Because ideal vertices are not
points of U, there are exactly three possibilities: p is interior; p is
on one open side; or p is an ordinary vertex with angle π/m. Accordingly
H_p is trivial, generated by one reflection, or dihedral of order2m.
In the last case geodesic polar coordinates centered at p show that the
product of the two reflections rotates by 2π/m. Its m rotations and m
reflections are distinct, exhaust the subgroup, and arrange the angle-π/m
sectors around a full circle. Each element of H_p fixes p.

Choose an open hyperbolic ball B centered at p sufficiently small that it
misses all supporting geodesics of original sides not through p. This is
possible because that is a finite collection of closed sets avoiding p.
Within B the chamber P is therefore exactly a full ball, a closed half-ball,
or the closed angle-π/m sector, respectively. Since H_p fixes the center,
it preserves B. The finite family hP, h in H_p, covers B; its sector
interiors cover B apart from finitely many geodesic radial pieces. Those
radial pieces have empty interior in U.

No other chamber wP can meet B. Indeed suppose x lies in wP∩B. A
full-dimensional closed convex polygon is the closure of its interior:
given an interior point c, points strictly between x and c on their
geodesic lie in the interior and approach x. This follows, for example,
in the Klein model by the convex combination of x with a small open ball
around c. Thus int(wP)∩B contains a nonempty open set. Choose y in
that open set away from the finitely many sector-boundary geodesics.
Then y lies in int(hP) for some h in H_p. The source interior-disjointness
forces w=h. We have proved that the chamber labels meeting B are exactly
H_p. Translating this argument and using chamber coverage proves
group-indexed local finiteness at every point of U. No neighborhood of an
ideal point is needed or claimed.

If wp=q with p,q in P, then wP contains q. Apply the preceding neighborhood
argument at q to obtain w in H_q. Every element of H_q fixes q, so
p=w^(−1)q=q. This proves strict closed-chamber orbit uniqueness. Putting
p=q also proves that its stabilizer is exactly H_p, since the reverse
inclusion holds by construction. More generally, for v,w in Γ and p,q in P,

vp=wq iff p=q and v^(−1)w belongs to H_p.

For the forward direction, apply v^(−1) and the preceding result; for the
reverse direction, H_p fixes p. This is exactly the draft's required
chamber-intersection relation, with no freeness claim at elliptic points.

For completeness this relation also gives the developing-homeomorphism
formulation. Take Γ discrete, form Γ×P, and identify (v,p) with (w,p)
exactly when v^(−1)w lies in H_p. The map (w,p)↦wp is continuous and
surjective; the proved equivalence makes its induced quotient map a
continuous bijection onto U. The inverse restricted to each chamber wP
is x↦[w,w^(−1)x], a continuous map. These restrictions agree on chamber
intersections by the proved relation. The chambers are closed (isometric
images of closed P) and locally finite, so closed-cover pasting makes the
inverse continuous. To see the pasting claim directly, the preimage of
any closed target set is a union of sets closed in the corresponding closed
chambers; a locally finite union of closed sets is closed, since near each
point only finitely many members need be considered. This proves the
homeomorphism without importing the compact-polytope version of Davis.

## Required-output comparison and remaining status

| Required output | Coverage of this check |
| --- | --- |
| Ideal/unbounded case permitted | Vinberg pp.35–37 definitions, with the three-side check above |
| Faithful abstract Coxeter representation | Vinberg p.29 defining presentation, not merely valid relations |
| Chamber coverage and disjoint interiors | Vinberg p.29 fundamental-polyhedron statement |
| Exact closed-chamber coincidences | Local-sector deduction above |
| Interior, side and elliptic stabilizers | Local-sector deduction above |
| Group-indexed local finiteness in U | Finite-sector neighborhood deduction above |
| Developing homeomorphism | Intersection relation and locally finite closed-cover deduction above |
| Proper discontinuity and compact-return height | Preserved draft's subsequent deductions; not re-reviewed here |
| Native formal supplier or complete formal proof | Not inspected or claimed |

The necessary established general reflection theorem now has an accessible
primary statement with the correct unbounded convention. The additional
deductions are explicit candidate mathematics awaiting DIFFERENT review.
The unresolved obligation is acceptance/review and eventual proof coverage
of that FREE theorem, not a missing project-specific cusp assumption.
No assertion is made that its formalization is small or already available.

Original draft bytes unchanged. Only this separate note was written with
apply_patch; no production/probe/compiler/Lean/API census, children, /tmp,
or external messages. STOP for root.

## Reviewed fixed-action instance — verbatim

# The fixed triangle action and its doubled Ford chamber

2026-09-29. Axis 1 ordinary mathematics DRAFT WITH EXPLICIT SOURCE/PROOF GAP,
awaiting a DIFFERENT review. The conditional instance argument below is
complete; the required ideal-vertex reflection theorem is not certified here.
This is not a canonical freeze, decomposition, placement or Lean interface.

## Scope and provenance

The assigned handoff is CENTER_LCP_FREE_FORD_ACTION_TEXTBOOK_HANDOFF.md.
The bounded source census is CENTER_POST_FOLD_ORBIT_FRONTIER.md, whose
recorded SHA256 is 16fc95a915d076137d56dba8c138d70167a3f953a31d52aa16c5d5e20ff01ebe.
I read the current Live queue, both governing protocols, production AGENTS.md,
the accepted CENTER_LCP_FREE_FORD_FOLD_TEXTBOOK.md, and the bounded old-source
passages defining the matrices, restricted orbit target, compact truncation
and matrix-height route. Those passages specify the target; their theorems
are not inputs to this proof. No E, F, period or analytic realization is used.

The proof route chosen here is the hyperbolic Coxeter polygon theorem, stated
precisely below, applied to a triangle and its double. This differs from the
old reduction/matrix-height proof. In particular local finiteness comes from
the reflection tessellation theorem, not from an unproved matrix-entry bound.
The resulting compact-return bound is obtained from that local finiteness.
This route choice must be accepted as mathematics before any formalization.
No claim is made here that the general reflection theorem already has a
native formal supplier. There was no expanded dependency census. Root then
explicitly requested a primary/textbook source check; its result is recorded
below. The named general theorem is an explicit required textbook
prerequisite, not a new assumption restating the particular Ford receipt.

The bounded source check read Michael W. Davis, *The Geometry and Topology
of Coxeter Groups*, author-hosted 2007 manuscript,
https://people.math.osu.edu/davis.12/davisbook.pdf . Theorem 6.4.3 on printed
p.83 supplies a basic-construction homeomorphism, but the hyperbolic-polytope
definition on p.76 requires the defining cone away from zero to lie in the
interior of the positive light cone. That excludes the ideal vertex used
here. The discussion on pp.121–122 mentions finite-volume ideal examples;
it is not the needed precise extension. Hence Theorem 6.4.3 is NOT certified
as a supplier for this draft. Section 5.1, pp.64–65, does clarify the
basic-construction orbit/stabilizer interpretation. A second bounded search
found references to Ratcliffe's reflection theorem and Vinberg's survey,
but their exact ideal-vertex theorem hypotheses were not read/verified;
neither is claimed as a supplier. PDF screenshot access failed; the cited
text passages were available in the browser's PDF text extraction.

## Exact statement and conventions

Let U={z in C: Im z>0}, with its usual topology and hyperbolic metric
ds²=(dx²+dy²)/y². Write r=√2/2, s=√3/2, δ=−1/2,
α=−1−r and l=1+√2=1+2r. Define

R={x+iy in U: α≤x≤r, |z+1|≥1, |z|≥1},
R0={x+iy in U: α<x<r, |z+1|>1, |z|>1},
ρ(z)=−1−conj(z).

Let G=C3*C4, with specified generators a and b of its two cyclic factors.
A real matrix M=[p,q;c,d] of determinant one acts by
M(z)=(pz+q)/(cz+d). Composition is left action: MN(z)=M(N(z)).
Use the matrices

A=[0,−1;1,1],                 B=[1,l+1;−1,−l].

The prescribed action sends a to A and b to B as transformations of U.
The conclusions are:

* This defines a faithful action of G by homeomorphisms of U.
* Every G-orbit meets R, equivalently U is the union of gR for g in G.
* For z,w in R, there exists g in G with gz=w if and only if
  z=w or [w=ρ(z) and z is not in R0].
* The family (gR) indexed by G consists of closed sets and is locally finite:
  every point of U has a neighborhood meeting gR for only finitely many g.
  In particular every compact subset of U meets only finitely many gR.

We also prove finite compact transporters, compact truncated regions, and
a uniform compact-return height bound. These clarify the noncompact cusp;
no compactness of R itself is asserted.

## Required general textbook prerequisite: the hyperbolic reflection theorem

The remainder invokes the following finite-sided hyperbolic Coxeter polygon
theorem in dimension two. Its ideal-vertex form is the precise outstanding
source/proof seam after the bounded verification above. This is general,
reusable FREE mathematics; this draft does not prove it or treat an
unverified citation as establishing it.

Let P be a convex hyperbolic polygon with nonempty interior and finitely
many geodesic sides, finite hyperbolic area, and vertices either in the
hyperbolic plane or at its ideal boundary. Suppose each ordinary interior
angle is π/m with an integer m≥2; an ideal vertex has angle zero. The polygon
P includes its sides and ordinary vertices, but ideal vertices are not points
of the hyperbolic plane. Reflect in its supporting geodesics, denoting the
reflections by t_i. Then:

(i) The reflection action is faithful for the abstract Coxeter presentation
with t_i²=1 and (t_i t_j)^m=1 when their sides meet at angle π/m. There is
no finite-order relation for the pair meeting at an ideal vertex. More
generally disjoint supporting geodesics give no such relation. In the
triangle case these are all the defining relations.

(ii) The closed chambers wP cover the hyperbolic plane and their interiors
are pairwise disjoint. The chamber family is locally finite in the
hyperbolic plane, including near any ordinary vertex. This statement is
indexed by the abstract Coxeter group, so a chamber is not repeated under
a nonidentity chamber stabilizer.

(iii) Each group orbit meets P in exactly one point. For p in P its
stabilizer is generated by exactly those side reflections whose sides
contain p. Thus it is trivial in the interior, of order two on an open
side, and the finite dihedral group of order 2m at an ordinary angle π/m.
There is no ideal-vertex stabilizer assertion for a point of P, since an
ideal vertex is not in the underlying plane.

For complete clarity the chamber-intersection assertion required is this:
if p,q belong to P and v,w belong to W, then vp=wq if and only if
p=q and v^(−1)w belongs to the subgroup generated by the side reflections
whose sides contain p. Equivalently the developing map from the space of
pairs (w,p), with (v,p) identified with (w,p) by exactly this relation, to
the hyperbolic plane is a homeomorphism. This version entails the orbit
and stabilizer clauses above and gives the relevant local topology.

These are the needed chamber and face-stabilizer assertions of the classical
reflection-polygon theorem. Local finiteness is in the open
hyperbolic plane, not its ideal compactification. It is essential to retain
the version allowing ideal vertices. All its instance hypotheses are checked
below; no conclusion about this particular action is assumed separately.

To expose exactly how local finiteness follows from the developing-map
version, fix p in P and remove from P every side not containing p; call
the resulting relatively open neighborhood V. For q in V every side
containing q also contains p. Put H equal to the subgroup generated by
the sides through p. In the pair quotient, the saturation of H×V is
H×V itself: any allowed change of group label multiplies it by an element
of the subgroup for q, which is contained in H. Thus its image is open
and can meet only the chambers with labels in H. The group H is finite
(trivial, order two, or finite dihedral at an ordinary vertex). Its image
under the developing homeomorphism is the required finite-chamber
neighborhood. Translating supplies a neighborhood at every point. This
derivation is elementary once that homeomorphism with the stated
identification relation has been supplied; it does not infer chamber
local finiteness from properness and noncompactness of P alone.

We also use the defining universal properties of group presentations and
free products, the elementary semidirect product construction, compactness
of closed bounded subsets of Euclidean space, and the finite-subcover
definition of compactness. The algebraic identification needed here is
proved explicitly below rather than inferred from a picture.

## The triangle, its angles, and its double

Put P={z in U: δ≤Re z≤r, |z|≥1}. This is the intersection of three
closed hyperbolic half-planes, bounded by the vertical geodesics x=δ,
x=r and the geodesic |z|=1. Hence it is convex. Its ordinary vertices
are v=δ+is and u=r+ir; the two vertical sides meet at the ideal vertex
infinity. The lower circular arc runs from v to u. Its interior is nonempty,
for example at x=0 and y=2.

The upper half-plane metric is conformal, so its ordinary angles equal
Euclidean angles. At v, the upward vertical ray and the circle tangent
directed towards u, with direction vector (s,1/2), form angle π/3:
both vectors can be normalized to unit vectors with scalar product 1/2.
At u the upward vertical ray and the circle tangent directed towards v,
with direction (−r,r), form angle π/4, with scalar product r=√2/2.
At infinity the angle is zero. The area is finite without needing an area
formula for triangles: |x|≤r on [δ,r], so throughout P one has y≥r,
and its area is at most (r−δ) times the integral from r to infinity of
y^(−2) dy, which is finite. This verifies every geometric hypothesis
of the reflection theorem for angles (π/3,π/4,0).

The reflections in the three sides are

t0(z)=−1−conj(z)=ρ(z),   t1(z)=2r−conj(z),   t2(z)=1/conj(z).

They preserve U, are involutions, and are hyperbolic reflections: the first
two are the vertical-line reflections and the third is inversion in the
unit geodesic circle. They reverse orientation. The reflection theorem gives
the faithful group

W=<t0,t1,t2 | t0²=t1²=t2²=1, (t2 t0)^3=1, (t2 t1)^4=1>.

There is no relation between t0 and t1 beyond the involution relations.
Orientation gives the homomorphism ε:W→{+1,−1} taking all t_i to −1.
Let W+ be its kernel.

For z=x+iy, |z+1|²−|z|²=2x+1. On x≥δ, the inequality |z|≥1
therefore implies |z+1|≥1. Consequently P=R∩{x≥δ}.
Reflection ρ exchanges the two norm inequalities and the endpoints α,r,
so ρP=R∩{x≤δ} and

R=P union t0P,     P intersection t0P={δ+iy:y≥s}.

The reflection preserves R and R0. Away from the seam x=δ, a point
of R0 in P is in the interior of P, and a point of R0 in t0P is in
the interior of t0P. The seam above v is inside R0, while v is not.
The four outer sides of R are x=α, x=r, |z+1|=1, |z|=1, with
the other defining inequalities retained. Failure of one strict inequality
for a point of R is exactly membership in at least one of these four sides.

## The specified free product is exactly the even reflection group

Within W put a'=t2 t0 and b'=t0 t2 t1 t0. Their geometric actions are

a'(z)=−1/(z+1),
b'(z)=−1−1/(z+l)=−(z+l+1)/(z+l).

These are precisely A and B. Direct matrix calculation gives det A=det B=1,
A³=−I, and AB=[1,l;0,1]. Since tr B=1−l=−√2, its characteristic
equation gives B²+√2 B+I=0 and hence B⁴=−I. Thus the required cyclic
relations hold as projective transformations. We do not assert A³=I or
B⁴=I as matrices. Moreover a' has exact order three and b' exact order
four, by the reflection theorem (b' is conjugate to t2 t1).

Here is also an explicit proof that there are no further relations between
a' and b'. In the abstract free product G define an automorphism θ by
θ(a)=a^(−1) and θ(b)=a b^(−1) a^(−1). These images respect the two
cyclic relations, so the free-product universal property gives an
endomorphism. Applying it twice fixes a and b: for b the result is
a^(−1)(a b a^(−1))a=b. Hence θ²=id.
Form H=G semidirect C2 for θ, with involution t satisfying tgt=θ(g).
Set T0=t, T2=at and T1=abt. Each T_i is an involution; for example
(abt)²=ab θ(ab)=ab b^(−1)a^(−1)=1. Also
T2T0=a and T2T1=a b^(−1)a^(−1), so their cubes and fourth powers,
respectively, are one. The W presentation gives a homomorphism W→H
taking t_i to T_i.

Conversely send a to a', b to b' and t to t0. The conjugation identities
t0 a' t0=(a')^(−1) and t0 b' t0=a'(b')^(−1)(a')^(−1) follow by
cancelling adjacent squares t_i². These give a homomorphism H→W.
The composites fix the displayed generators: in particular a'b't0=t1,
and T0T2T1T0=b. They are inverse isomorphisms. Under this isomorphism
the C2 sign on H is ε, so G identifies with W+ and its specified
representation is faithful. This distinguishes the abstract free product
from both its faithful transformation image and its nonfaithful choice of
individual determinant-one matrix representatives modulo sign.

For completeness every determinant-one real matrix acts homeomorphically
on U: cz+d cannot vanish there (if c≠0 its only possible zero is real,
and if c=0 then d≠0), and direct computation gives
Im M(z)=Im z/|cz+d|²>0. Its rational formula is continuous and the
inverse is the equally continuous transformation of M^(−1).
Products representing any g therefore act by homeomorphisms. This also
agrees with the already faithful even reflection action.

## Orbit representatives and all coincidences in R

Take z in U. By chamber coverage z=w p with p in P and w in W.
If w is even then z belongs to wR. If w is odd, write w=g t0
with g=w t0 even; then z belongs to g(t0P), hence to gR.
Under G=W+ this is the asserted representative theorem and translate cover.

Now suppose z,w are in R and gz=w for g in G. Choose e,f in {0,1}
and p,q in P with z=t0^e p and w=t0^f q. Then q and p are in
the same W-orbit. The chamber orbit uniqueness theorem gives p=q.
Thus w=z if e=f, and w=t0z otherwise. This conclusion is valid also
on the seam where either choice of exponent may represent the same point.

Suppose the latter possibility has w≠z. Then z is off the seam, since
t0 fixes the seam pointwise. If z were in R0, its representative p
would be in the interior of P. The identity gz=w implies
h=t0^f g t0^e fixes p. Since e≠f and g is even, h is odd and thus
not the identity. This contradicts the trivial interior stabilizer furnished
by the reflection theorem. Therefore z is outside R0. This proves every
case of the forward implication without assuming freeness on the outer
boundary or at an elliptic vertex.

For the converse it is useful to exhibit actual even elements rather than
appeal only to the tessellation. The product ab acts by translation z↦z+l.
On the right vertical side x=r its inverse sends z to
z−l=−1−r+iy=ρ(z). On the left side x=α, ab sends z to ρ(z).
If |z+1|=1, then A(z)=−1/(z+1)=−conj(z+1)=ρ(z).
If |z|=1, then A^(−1)(z)=−1−1/z=−1−conj(z)=ρ(z).
Each formula is valid at side endpoints as well. Every z in R outside R0
lies on at least one of these four sides, so one of these prescribed G
elements maps z to ρ(z). Equality is supplied by the identity element.
This completes exactly the required restricted orbit equivalence.

The elliptic and seam cases can also be spelled out. The point v is fixed
by ρ; its W-stabilizer is dihedral of order six, generated by t0,t2,
so its G-stabilizer is cyclic of order three. Its restricted R-orbit is
the singleton {v}. At u the W-stabilizer is dihedral of order eight,
generated by t1,t2, and its even subgroup has order four. The reflected
vertex ρu=α+ir has the conjugate stabilizer; its cyclic stabilizer is
generated by b, since b=t0(t2t1)t0. The restricted R-orbit of either
is exactly {u,ρu}. On the seam above v the W-stabilizer is {1,t0},
so the G-stabilizer is trivial. On an open outer side the chamber
stabilizer is generated by one odd reflection, and again the G-stabilizer
is trivial. Thus the two-point identifications on outer sides do not
represent additional fixed points, and no third representative occurs.

## Local finiteness, proper discontinuity, and the noncompact cusp

All three defining conditions of P are closed relative to U; all four
conditions of R are closed there. Since g is a homeomorphism, gR is closed.
Fix x in U. The reflection theorem supplies a neighborhood N of x meeting
wP for only finitely many w in W. If N meets gR, it meets either gP or
g t0P, by the exact double formula. The two label maps g↦g and g↦g t0
are injective, with disjoint even and odd images. Thus only finitely many
gR meet N. This proves local finiteness for the GROUP-INDEXED family,
not just finiteness of a set of distinct subset images.

If K is compact, finitely many such N cover it, so K meets only finitely
many chambers wP and only finitely many translates gR. Ideal infinity is
not a point of U; the theorem does not assert local finiteness there. The
strip going up to infinity in R therefore causes no omitted finite-point
case and supplies no illicit compactness assumption.

One can now prove proper discontinuity with the exact compact-transporter
meaning needed later. For compact K,L in U, let I_K and I_L be the finite
sets of chamber labels whose chambers meet K and L. If hK meets L for
h in W, choose k in K with hk in L and choose a chamber uP containing k.
Then u belongs to I_K and hu belongs to I_L. Therefore
h belongs to {v u^(−1):u in I_K, v in I_L}, a finite set. This proves
finite compact transporters for W, hence for its faithfully identified
subgroup G. No matrix-lift injectivity is assumed in this argument.

The geometry also gives genuine compact truncations. For p in P one has
δ≤Re p≤r, and since −r<δ and |p|≥1 this implies Im p≥r.
Reflection preserves height, so every p in R satisfies Im p≥r.
For every finite H the set

R_≤H={p in R: Im p≤H}

is closed in the Euclidean compact rectangle [α,r]×[r,H], if H≥r,
and is empty if H<r. It is therefore compact in U. The whole R is
unbounded in height and is not being treated as compact.

Here is a uniform compact-return height bound, independent of any matrix
estimate. Let K be compact in U. If K is empty, choose H_K=r. Otherwise
let J_K={g in G:gR meets K}, already proved finite. It is nonempty by
coverage. For each g in J_K the set g^(−1)K is compact, so its continuous
height function has a finite maximum. Choose H_K≥r exceeding or equal to
the finitely many such maxima. If p in R and gp in K, then g belongs to
J_K and p belongs to g^(−1)K, hence Im p≤H_K. In particular

{g:gR meets K}={g:gR_≤H_K meets K}.

The inclusion from right to left is automatic; the reverse uses the height
bound just proved. This explicitly accounts for points arbitrarily high
in the cusp: they cannot return to a fixed compact K from this chamber
once their height exceeds H_K. The argument does not use proper
discontinuity plus compactness of R, which would be invalid. Its dependency
order is reflection local finiteness, compact chamber/translate incidence,
then compact transporters and the return bound. One may alternatively
deduce finite translate incidence from the bound, compact truncation and
finite transporters, but that is not the derivation used here.

This proves all three Ford fundamental-region claims and the action
conventions for the original G and original R. It stops before descending
any folded map, defining a quotient homeomorphism, or analytic continuation.
No claim about a complex structure on the six-sphere is made.

## Handoff status

PRECISE MATHEMATICAL/SOURCE GAP, not unconditional TEXTBOOK_DRAFT_READY:
establish the general developing-homeomorphism reflection theorem for a
finite-area hyperbolic triangle with angles π/m, π/n,0 and
1/m+1/n<1, retaining the explicit chamber-intersection equivalence above.
The gap is Axis 1 FREE mathematics, before all orbit and tessellation claims;
it is not an Axis-5 API question. The instance proof, generator algebra,
boundary case analysis and downstream compact-return argument are preserved
as a candidate route, but the native prerequisite is NOT discharged.
The standard theorem may be supplied by an accurately verified established
source or expanded as a separate general proof and independently reviewed.
No source presently checked here certifies the exact ideal-vertex extension.

STOP for a DIFFERENT mathematical review; no self-review or downstream
decomposition/interface/implementation authority is exercised.
