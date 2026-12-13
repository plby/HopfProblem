# Canonical ideal/unbounded hyperbolic reflection proof

Frozen 2026-09-29 after DIFFERENT mathematical GO without corrections.
Draft SHA256 e06a340e899b98242ead7f1f4c291f5eef658bd636218a94482ad99f6d33a735.
Review CENTER_LCP_FREE_IDEAL_REFLECTION_TEXTBOOK_REVIEW.md SHA256
747a567195038996a2a37eaafdc341ba248b87271b4eb1dc0e6f7ebf92980a55.
The complete reviewed draft follows byte-for-byte; its author-candidate and
pending-review wording is historical and superseded by this freeze.
This supplies ordinary proof expansion for action F01/B01, not a Lean supplier,
interface freeze or implementation-size claim. No action hypotheses change.

# Finite-sided hyperbolic reflection polygons, including ideal ends

2026-09-29. TEXTBOOK_DRAFT_READY, author candidate only. STOP for DIFFERENT
mathematical review. This is a proposed FREE expansion of F01 and the needed
B01 bridges, not a modification of the accepted fixed-action application
(canonical SHA256 f117e3c72460125013bcaabb077383178674c1ae07276f8fd90275419c6701cf).
No formal supplier, downstream-axis completion, or implementation cost is claimed.

## Route, source, and prerequisites

Route: glue abstractly labelled copies of the polygon along their mirrors;
prove finite local charts using only one- and two-reflection calculations;
prove completeness by folding Cauchy sequences back into the closed polygon;
prove that the developing local isometry is a covering and hence a
homeomorphism. In particular neither tiling nor discreteness is a premise.

Source inspected: Michael W. Davis, *The Geometry and Topology of Coxeter
Groups*, author PDF, Chapter 6, printed pp.82–84, especially Theorem 6.4.3
and its proof; the hyperbolic polytope convention is on p.76.
[Author-hosted textbook](https://people.math.osu.edu/davis.12/davisbook.pdf).
The source uses the basic construction and local conical charts, then uses
compactness of the quotient to obtain completeness. That compactness step
does not cover this task. The folded-coordinate completeness proof below
is the proposed replacement, not a claim that Davis already proved this
ideal-end version. In dimension two we also supply the local subgroup
injections directly, without invoking a general Coxeter parabolic theorem.
The PDF's extracted text at pages97–99 and91 was inspected on this turn.

Invoked elementary background, not reproved here: real multivariable
calculus and length integration; finite-dimensional inner-product linear
algebra; compactness of closed bounded Euclidean subsets; universal
properties of a group presentation and a quotient topology. We use the
elementary fact that a Riemannian length distance gives the manifold
topology, with its local proof recalled below. We recall the covering-space
argument used at the end rather than invoke a polygon theorem, an orbifold
uniformization theorem, or a general reflection theorem. All specifically
hyperbolic bridges used here are developed below. Ordinary finite algebra,
topology, and calculus remain background; their formal coverage is not assessed.

## 1. Exact theorem and conventions

Let H be the open hyperbolic plane. Let P be the intersection of finitely
many distinct closed geodesic half-planes H_i, with nonempty interior.
Each bounding geodesic L_i is a genuine side: its intersection with P
contains a relatively open interval in L_i, and its inequality is
nonredundant. Thus there are no duplicate, extraneous, or merely point-touching
supporting inequalities. No compactness, finite area, or boundedness is
assumed. Vertices at the ideal boundary are not points of H or P.

Preserve the reviewed Coxeter hypothesis: each pair of supporting geodesics
is disjoint in H, or its two half-planes have angle pi/m_ij on their common
side, for an integer m_ij >= 2. Set m_ij=infinity in the disjoint case.
In particular every ordinary vertex of P has angle pi/m_ij. The proof
below only uses the finite-angle relation for each intersecting pair and
the stated angle at each ordinary vertex. Disjoint includes asymptotic
geodesics: ideal meetings add no finite relation.

Let r_i be reflection in L_i. Let W be the abstract group with generators
s_i and relations s_i^2=1 and (s_i s_j)^m_ij=1 for finite m_ij. There is no
relation for m_ij=infinity. The theorem is that the homomorphism
phi:W -> Isom(H), s_i -> r_i, is injective; its image is discrete;
the closed sets phi(w)P, indexed by w in W, cover H; and interiors for
distinct labels are disjoint. In addition we prove the exact closed-chamber
identifications, finite stabilizers, and group-indexed local finiteness.

This includes the reviewed ideal triangle without changing any generator,
matrix, doubled region, or orbit convention. It is not limited to triangles.

## 2. Hyperbolic bridges: metric, completeness, geodesics, and angles

On U={(x,y): y>0} use the length element (dx^2+dy^2)/y^2. Work also on the
upper sheet Q of the hyperboloid X^2+Y^2-T^2=-1, T>0, with Lorentz form
L(u,v)=u_X v_X+u_Y v_Y-u_T v_T. The explicit change of coordinates is

    X=x/y,  Y=(x^2+y^2-1)/(2y),  T=(x^2+y^2+1)/(2y).

Its inverse is y=1/(T-Y), x=X/(T-Y). The inverse is defined since T>|Y|.
These formulas prove smooth bijectivity. Put A=T-Y=1/y and
B=T+Y=(x^2+y^2)/y. Then dX^2+dY^2-dT^2=dX^2-dA dB.
Here dX=dx/y-x dy/y^2, dA=-dy/y^2, and
dB=2x dx/y+(1-x^2/y^2)dy. Substitution gives exactly
(dx^2+dy^2)/y^2. Thus the two length metrics and angles agree.

The tangent plane at p in Q is p-perpendicular for L; L is positive
definite there. For example extend p to a Lorentz orthonormal basis by
ordinary orthogonalization on its perpendicular plane; equivalently the
inequality T^2=1+X^2+Y^2 and Cauchy–Schwarz show positivity on that plane.
The resulting linear coordinate change preserves L and the upper sheet
and takes p to (0,0,1). Such changes preserve curve lengths.

At (0,0,1), polar coordinates are
(sinh t cos theta, sinh t sin theta, cosh t), t>=0.
Differentiation gives the metric dt^2+sinh(t)^2 dtheta^2. Every curve from
the center to radius t has length at least t, since its length is at least
the total radial variation; the radial curve realizes t. Equality forces
constant angular direction away from the center. Transporting by the
linear isometries above proves uniqueness of the minimizing segment
between distinct points, its expression

    gamma(t)=cosh(t)p+sinh(t)v,  L(v,v)=1, L(v,p)=0,

and the distance formula cosh d(p,q)=-L(p,q). These descriptions agree with
the length metric. Complete geodesics are intersections with timelike
two-dimensional linear planes; any two points span such a plane, as is
also seen from the displayed radial expression.

The distance topology equals the ordinary topology: near a point the
positive smooth metric is bounded above and below by positive multiples
of the Euclidean metric. At (0,0,1) a closed metric ball of radius R is
given by T<=cosh R on Q; then X^2+Y^2<=sinh(R)^2. It is Euclidean closed
and bounded and hence compact. Moving its center proves properness at
every point. A Cauchy sequence lies eventually in such a compact ball;
a convergent subsequence and the Cauchy property imply convergence of
the whole sequence. Thus H is complete. In particular no finite-length
Cauchy tail can converge to an ideal boundary point outside H.

In upper-half-plane coordinates a plane aX+bY+cT=0 becomes
(b+c)(x^2+y^2)+2ax+(c-b)=0. Its nonempty geodesic is therefore a vertical
line or a Euclidean circle centered on y=0, restricted to y>0. Conversely
these lines and circles arise from timelike planes. The metric is a
positive scalar multiple of the Euclidean metric at each point, so
Euclidean tangent angles give hyperbolic angles. Its area density, if
needed for the retained B01 bundle, is y^-2 dx dy by the determinant of
the metric tensor; no area or Gauss–Bonnet argument is used below.

## 3. Reflections, sectors, and convexity bridges

A geodesic has an equation L(u,n)=0 with L(n,n)=1. The linear map
r_n(u)=u-2L(u,n)n preserves L, fixes the geodesic pointwise, interchanges
its sides, and is an involution. It preserves the upper sheet: that sheet
is connected, the map cannot send a timelike point across T=0, and it
fixes a point on the geodesic in the upper sheet. It is thus an isometry.
In polar coordinates at a point of its axis it acts by ordinary angular
reflection in the corresponding tangent line.

Consequently two axes meeting at angle pi/m generate exactly the 2m
distinct angular transformations consisting of m rotations and m
reflections. Their product is rotation through 2pi/m up to orientation
sign, and has exact order m. The m rotations are distinguished by their
angles, and no reflection equals a rotation because their tangent
determinants differ. Their closed sectors of angle pi/m fill a disk;
sector interiors are disjoint. On a boundary ray exactly the two adjacent
sectors meet, and at the center all sectors meet. A single reflection
similarly glues two half-disks.

For the explicit-coordinate consumers: reflection in x=a is
z -> 2a-conjugate(z), and reflection in |z-c|=R, c real, is
z -> c+R^2/(conjugate(z)-c). Each fixes its indicated geodesic,
interchanges its sides, and preserves the metric: in the second formula
the new height is R^2 y/|z-c|^2 and the differential norm is multiplied
by R^2/|z-c|^2, so their quotient is unchanged. The first formula preserves
height and Euclidean differential norm. They agree with the preceding
geodesic reflections, as can be checked in polar coordinates from their
fixed axis and reversed normal direction. This supplies, in particular,
the usual vertical-line and unit-circle reflection formulas.

The Klein coordinate k=(X/T,Y/T) sends Q homeomorphically to the open
unit disk; its inverse is (k_1,k_2,1)/sqrt(1-|k|^2). Geodesic planes
become straight lines, and their chosen half-spaces become Euclidean
half-planes intersected with the disk. Geodesic segments become straight
segments as sets: normalization of a positive linear combination of two
points of Q stays in their timelike plane, and projectivization parametrizes
the chord monotonically. Hence P becomes an ordinary convex subset of
the disk given by finitely many affine inequalities.

For c in int(P) and x in P, every point (1-t)x+tc, 0<t<=1, in Klein
coordinates is interior: a small ball around c is in P and the disk,
and its affine combination with x contains a ball of radius t times
the original radius around that point. Letting t tend to zero proves
P=closure(int(P)) in H. Every geodesic has empty interior, since its
Klein image is part of a line. Finite unions of geodesics also have empty
interior, by a Euclidean ball argument.

At a finite boundary point p of P there are either one or two incident
genuine sides. Indeed the active inequalities in Klein coordinates give
a full-dimensional planar convex tangent cone. If there are at least
three distinct active inequalities, only its two extreme supporting
inequalities are needed: every intermediate inward linear functional is
a nonnegative combination of these two. Since all their affine functions
vanish at p, the same combination holds on the entire plane, making the
intermediate inequality redundant globally. Opposite constraints would
force empty interior. This contradicts the hypotheses. With two sides
the cone is the vertex sector, with one it is a half-plane, and with none
it is the plane. There are finitely many nonincident original geodesics;
a sufficiently small ball about p avoids all of them. On that ball P is
exactly its incident sector, half-ball, or full ball. This uses only the
original finite side family, not any translates.

## 4. Abstract labels and the elementary local subgroup injections

The reflection calculations show that all defining relations of W hold
among the r_i. The universal property therefore gives phi. Faithfulness
is NOT inferred at this step.

For p in P let J(p)={i:p in L_i} and W_p=<s_i:i in J(p)> inside W.
If J is empty this subgroup is trivial. If J={i}, its order is at most
two by s_i^2=1, and at least two because phi(s_i)=r_i is not identity.
If J={i,j}, every word in its two involutions can be reduced to
(s_i s_j)^k or (s_i s_j)^k s_i with 0<=k<m_ij: cancel equal adjacent
letters, alternate, and reduce rotation powers modulo m_ij. Thus W_p
has at most 2m_ij elements. Its image contains the 2m_ij distinct angular
transformations of section 3, so it has exactly that many elements and
phi restricted to W_p is injective. No claim about a larger parabolic
subgroup or the global kernel has been used. Every element of W_p fixes p.

Form X=(W x P)/~, where (w,p)~(v,q) means p=q and w^-1 v is in W_p.
This is an equivalence relation because W_p is a subgroup. Give W the
discrete topology and X the quotient topology. There are continuous maps

    f:X -> P, f([w,p])=p;       D:X -> H, D([w,p])=phi(w)p.

The second is well defined since phi(W_p) fixes p. Left multiplication
acts on X. The map D is equivariant. These are constructions, not an
assumed tessellation in H.

## 5. Exact local charts and the length metric on X

Fix p and choose r>0 so B(p,r) misses every nonincident original geodesic.
Write H_p=W_p and C=P intersect B(p,r). For a left coset wH_p, define

    V(w,p,r)={ [w h,q] : h in H_p, q in C }.

For q in C, J(q) is a subset of J(p), so W_q is contained in H_p.
It follows directly from the equivalence relation that the inverse image
of V(w,p,r) in W x P is precisely the union of the copies of C labelled
by wH_p. It is open, since C is relatively open in P. Distinct cosets give
disjoint open sets; together they are f^-1(C).

The map D on V(w,p,r) is a homeomorphism onto phi(w)B(p,r). To verify
bijectivity, cancel phi(w) and use the full-ball, half-ball, or 2m-sector
description from section 3 and the injectivity on H_p from section 4.
Inside sector interiors there is one label. On a ray the two labels
differ by the reflection fixing that ray, precisely the subgroup W_q
in the equivalence relation. At the center all of H_p is identified.
These are all cases, so no extra identifications or omissions occur.
For continuity of the inverse, split the ball into the finitely many
closed sectors (closed relative to the ball); each inverse branch is an
isometry followed by the quotient map. The branches agree on overlaps by
the identifications just checked. The finite closed-set pasting argument
proves continuity. Continuity of D already follows from the quotient.

For completeness about separation: if two points of X have different
f-values, separate them using P. If their common f-value is p, their
distinct labels represent different cosets of W_p, and the disjoint
open sets V above separate them. Thus X is Hausdorff. It is second
countable: W is countable (finite words in finitely many generators),
P has a countable base, and these charts give a countable atlas by taking
a countable subcover on each labelled copy of P. More explicitly, the
inverse images of the charts cover P on each copy, so its second
countability gives a countable subcover there; take their countable union.

The charts give X a Riemannian metric, by pulling back the metric of H
through D. Their transition maps are the identity on the corresponding
open subsets of H, hence preserve that metric. In particular D is a local
isometry. X is connected and path connected: each labelled copy of P is
path connected by convexity, and the copies wP and ws_i P meet along the
nonempty side i; a finite word connects any label to the identity copy.

Let d_X be the infimum of lengths of piecewise smooth paths. Such paths
join any two points by the preceding connectivity and charts. This is
a genuine distance with the chart topology. For the local verification,
take nested concentric balls inside one chart. A path starting in the
inner ball and leaving the larger one must, before its first exit, have
length at least the difference of radii, because D preserves its length
there. Paths sufficiently short therefore remain in the chart, where
ordinary metric lower bounds separate points. Conversely a short
geodesic in a chart supplies the upper bound. This proves both separation
and equality of the distance and manifold topologies without assuming
global injectivity of D.

## 6. The folded coordinate is length-nonincreasing

In a chart V(w,p,r), f is the folding of the ball to the incident sector
at p: cancel phi(w), then on the sector labelled h apply phi(h)^-1.
This folding is 1-Lipschitz for the hyperbolic distances on that ball.
Indeed the minimizing geodesic between two points stays in the ball:
from cosh d(p,gamma(t))=-L(p,gamma(t)), or the radial formula, a ball
is geodesically convex. The segment crosses each of the finitely many
radial geodesics at most once unless it lies along one. Split at those
finitely many crossings (and at the center if needed). On each piece the
folding is an isometry; on boundaries adjacent formulas agree. Its folded
path therefore has length equal to the original segment and joins the
folded endpoints. Their distance is no greater than that length.

For clarity, convexity of balls used here also follows directly from
the normalized segment formula
gamma(t)=(sinh(a-t)/sinh a)u+(sinh t/sinh a)v, 0<=t<=a=d(u,v).
The sum of these two positive coefficients is <=1. Thus if
-L(p,u),-L(p,v)<cosh r, then -L(p,gamma(t))<cosh r as well.

A compact path parameter interval has a finite subdivision into these
charts. The local estimate bounds the length of its folded image by
the path's length. Taking the infimum over piecewise smooth paths gives

    d_H(f(x),f(y)) <= d_X(x,y).

Only this inequality is needed; smoothness of the fold across a mirror
is neither asserted nor required.

## 7. Completeness, with the ideal-end issue explicitly resolved

Let x_n be a d_X-Cauchy sequence. Section 6 makes q_n=f(x_n) Cauchy in H.
By section 2 and closedness of P in H, q_n converges to some p in P.
The limit is a finite point of H, even when P is unbounded or has ideal
vertices. Choose r and the coset-star charts V(w,p,r) of section 5.

Choose N so that d_H(q_n,p)<r/4 and d_X(x_n,x_m)<r/4 for n,m>=N.
For each n>=N take a path from x_N to x_n of length less than r/2.
Every point z along it satisfies
d_H(f(z),p)<=d_H(q_N,p)+length(initial path)<3r/4.
The path is therefore in f^-1(C), C=P intersect B(p,r). This set is a
disjoint union of the open stars V(w,p,r). A connected path stays in a
single star (the other stars form its open complement). Consequently
all x_n, n>=N, lie in the same star, say V(w,p,r).

Write x_n=[w h_n,q_n] with h_n in H_p. Each phi(h_n) fixes p, and hence

    d_H(D(x_n),phi(w)p)=d_H(q_n,p) -> 0.

The chart inverse proves convergence to [w,p] in X and thus in d_X.
So X is complete. This argument is the needed replacement for compactness
of the quotient. It uses finitely many ORIGINAL sides and a finite
incident subgroup at a finite limiting point, not local finiteness of
translated chambers, a cusp truncation, or target chamber coverage.

## 8. A complete developing local isometry is globally a homeomorphism

We supply the applicable elementary argument. A local isometry from a
connected complete length manifold X to H lifts any finite geodesic
segment starting at the image of a specified x in X. Initially use a
local inverse. Continue uniquely through overlapping inverse charts.
If continuation stops at time t before or at the finite endpoint, its
lift has distance between two tail points at most the intervening
segment length. It is Cauchy, so has a limit by completeness. Continuity
of D sends the limit to the correct base point, and a local inverse there
continues the lift. Thus it never stops early and includes the endpoint.
Uniqueness holds because the set of agreement times of two lifts is
closed and locally open, starting nonempty; use Hausdorffness at limits.
In particular D is surjective by lifting a segment from any one image
point to any desired point of H.

For a ball B about y in H and each x with D(x)=y, lift all radial segments
from y to z in B starting at x; let sigma_x(z) be their endpoints. These
endpoint maps are continuous. Here is the usual finite-chart argument:
for a fixed radial segment its compact lifted parameter interval can be
subdivided into finitely many inverse charts with overlap neighborhoods
at the subdivision points. Radial segments to nearby endpoints depend
continuously on those endpoints, by the polar formulas of section 2.
Inductively the same finite sequence of inverse charts lifts all these
nearby segments, and their endpoints depend continuously as claimed.
The same argument at z=y uses one initial inverse chart.

D sigma_x is the identity. Near each endpoint, sigma_x agrees with an
ordinary local inverse of D: continuity puts nearby endpoints in that
inverse chart and uniqueness there identifies the formulas. Its image
is therefore open, and sigma_x is a homeomorphism onto that image.
Two such images are disjoint: a point in both would lift the reversed
radial segment uniquely, forcing their starting points x to agree.
Every point over B belongs to one image by lifting its radial segment
back to y and reversing. These images are exactly an evenly covered
decomposition of D^-1(B). Thus D is a covering map.

Finally H is simply connected: its Klein disk is convex, and straight
contraction to a point contracts every based loop while fixing that
point. A connected covering of such a space has one sheet. Recall the
proof needed here. If two points in one fiber were joined by a path in
X, its projection would be a loop. Contract that loop in the disk and
lift the contraction starting along the path. Homotopy lifting for a
covering is obtained by subdividing the compact parameter square into
small rectangles whose images lie in evenly covered sets, extending
the lift rectangle by rectangle with the unique matching sheet.
The two vertical boundary lifts remain in a discrete fiber and hence
are constant. The top constant loop lifts to a constant path, so the
two endpoint values at the bottom were equal. X is path connected,
so this proves injectivity. A bijective local homeomorphism is a
homeomorphism. Applied to the D constructed here, this proves the
global conclusion without assuming a reflection-group theorem.

## 9. Presentation, exact chambers, local finiteness, and discreteness

Choose p in int(P). Then W_p is trivial. If phi(w) is the identity,
D([w,p])=D([1,p]); injectivity of D gives [w,p]=[1,p], so w=1.
Thus phi is injective and identifies W with the actual generated group.
Its defining presentation is exactly the one stated in section 1:
no new finite relation was supplied at an ideal or disjoint pair.

Surjectivity of D gives closed-chamber coverage. If phi(w)p=phi(v)q
for p,q in P, injectivity gives the exact equivalence

    phi(w)p=phi(v)q  iff  p=q and w^-1 v is in W_p.

When p,q are interior, W_p is trivial, so interiors of different
labelled chambers are disjoint. Taking one label to be 1 proves strict
closed-chamber orbit uniqueness; taking p=q proves that the stabilizer
at p is exactly phi(W_p), with orders 1,2,2m in the three local cases.
Conjugation gives the corresponding stabilizers everywhere in H.

The chart V(w,p,r) has preimage among chamber labels exactly wW_p.
Because D is now globally injective, the open ball phi(w)B(p,r)
therefore meets exactly the closed chambers with those labels. To check
this directly, any representation of a point of that ball must equal
its representation in the star; its coordinate is then in C and its
label differs by a subgroup W_q contained in W_p. Conversely every
label w h, h in W_p, has its chamber containing phi(w)p. This proves
group-indexed local finiteness, including along edges and at vertices.
No neighborhood of an ideal point outside H is claimed.

At p in int(P) choose a ball contained in int(P). The preceding chart
contains only the identity chamber. If phi(w)p lies in that ball, then
its chamber meets the ball, hence w=1. Evaluation at p is continuous
on Isom(H) with its compact-open topology; the condition g(p) in that
ball is an open neighborhood of the identity containing no other
element of phi(W). Translating this neighborhood in the topological
group isolates every element. Thus phi(W) is discrete.

For clarity, the locally finite translates are closed because P is
closed and each phi(w) is a homeomorphism. All exact label assertions
use W, not an unlabelled family in which repetitions could be hidden.

## 10. Scope and review boundary

The proposed proof supplies F01's faithfulness, defining presentation,
coverage, interior disjointness and discreteness, together with the
retained chamber/stabilizer/local-finiteness conclusions. Sections2–3
supply the required B01 metric/model/reflection/sector/convexity bridges;
the displayed area density is supplementary, not a global area theorem.
The new argument is entirely FREE. It neither uses nor alters the fixed
C3*C4 semidirect calculation, literal matrices, doubling, orbit cases,
height truncations, or return bounds in the reviewed application.

The decisive newly proposed step is section7, not a relabelled invocation
of Poincare's polygon theorem. Every global conclusion depends on that
completeness argument and the local-chart verifications. This document
is offered as a complete author draft for a DIFFERENT mathematical
review, not self-certified GO. No Lean/API census, formal placement,
typed signatures, implementation, production edits, or child agents
were used in this expansion. STOP here.
