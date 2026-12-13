# Native regular-piece fundamental-group surjectivity

2026-09-19. CANONICAL — independent ordinary GO, no corrections.
Only the regular-inclusion surjection is asserted, not simple connectivity.

## Statement and retained geometric data

### PS0 — retained native and local inputs; exact endpoint

Let M be the actual zero-framed glued Center. Write U for its regular open
region and V_c,V_3,V_4 for its three filling open regions. The retained native
cover receipts say that these four regions cover M, the fillings are pairwise
disjoint, U and each V_i are nonempty and path connected, and each intersection
W_i=U∩V_i is nonempty and path connected. No contractibility of a filling is
assumed. All subsets carry their subspace topologies.

Let R be the actual regular piece and P_i the actual local filling piece.
The native quotient charts give homeomorphisms e_R:R→U and e_i:P_i→V_i.
There is an open overlap source O_i⊆P_i and a homeomorphism d_i:O_i→W_i.
Write j_i:O_i→P_i for its inclusion and t_i:O_i→R for the actual transition
map into the regular piece. The chart/attachment identities are

    e_i∘j_i = (W_i↪V_i)∘d_i,
    e_R∘t_i = (W_i↪U)∘d_i.

These are equalities of continuous maps, not merely abstract group
isomorphisms. Their composites into M agree because the native quotient
identifies the two representatives on the transition source.

Retain the following LOCAL filling inputs, at the zero-framed local models.
For each elliptic filling, inclusion of its punctured piece O_i into P_i
induces a surjection on fundamental groups. For the cusp filling, there is
a nonempty small nonzero fibre F inside O_c whose inclusion into P_c induces
a surjection at a chosen point. Thus the cusp input concerns a fibre inside
one local filling; it is not an assertion about the fundamental group of M.
These established geometric inputs are explained in the separate provenance
appendix. No old global regular-inclusion theorem is an input.

We prove: for every x∈R, the actual inclusion of R into M, namely the
composition R→U↪M using e_R, induces a surjection
from the fundamental group at x onto that of M at e_R(x).

## Basepoint transport and actual maps

### PS1 — basepoint naturality and transport of surjectivity

We use paths parametrized by [0,1], with concatenation written in traversal
order. If p runs from a to b in X, changing basepoint from b to a sends a
loop class [γ] to [p*γ*p⁻¹]. This is a homomorphism: in the product of two
such loops the middle p⁻¹*p contracts relative endpoints. Reversing p gives
its inverse, by the same cancellation. Hence it is an isomorphism, regardless
of which path p is chosen.

For a continuous map f:X→Y, applying f to that concatenation gives the loop
f(p)*f(γ)*f(p)⁻¹. Consequently the basepoint-change square commutes:
first change basepoint in X and then apply f, or first apply f at b and then
change basepoint along f(p) in Y. In particular, if the induced homomorphism
of f is onto at a, it is onto at b: conjugate that homomorphism by these two
isomorphisms. Explicitly, to lift a target loop at f(b), move its class along
f(p) to f(a), lift there, and move the lifted class back along p.

Thus when X is path connected, surjectivity at one point implies surjectivity
at every point of X. No choice-independent identification of fundamental
groups is asserted or needed; each chosen path provides a commuting square.
Likewise a homeomorphism gives an isomorphism of fundamental groups at the
corresponding points, with inverse induced by its inverse map.

## Local filling surjectivity in native coordinates

### PS2 — local filling maps are onto at every overlap point

For an elliptic filling, the stated local input supplies surjectivity of j_i
at a point of O_i, and indeed at every such point. For the cusp, choose its
specified fibre point z∈F⊆O_c. The inclusion F→P_c factors as
F→O_c→P_c, with literal inclusion maps. Given any loop class in P_c based
at z, the retained fibre surjectivity lifts it to a loop class in F. Its
image in O_c is a preimage under j_c. Hence j_c is onto on fundamental groups
at z. Since O_c is homeomorphic to the nonempty path-connected W_c,
the preceding basepoint argument makes j_c onto at every o∈O_c.

### PS3 — actual chart transport to native overlap inclusions

Fix any i and w∈W_i, and put o=d_i⁻¹(w). In the first chart identity,
e_i(j_i(o)) equals w as a point of V_i. Therefore its induced based-group
identity says that the homomorphism W_i→V_i, composed with the isomorphism
induced by d_i at o, equals the isomorphism induced by e_i at j_i(o),
composed with the homomorphism induced by j_i at o.

Both homeomorphism maps are isomorphisms and j_i is onto. More explicitly,
given a class in the fundamental group of V_i at w, pull it back by e_i,
lift through j_i, and push the lift forward by d_i. The chart identity says
that the resulting class in W_i maps to the prescribed class in V_i.
We have proved surjectivity of the ACTUAL native overlap inclusion W_i→V_i
at every point of W_i. If the local receipt was initially expressed using
another marked point, the path-transport argument above supplies exactly the
change needed; no unmentioned equality of markings is used.

The second chart identity identifies the other overlap map with the actual
transition t_i into R. It ensures that the two sides used below are the
native attachment maps. We require no particular formula for t_i on marked
generators in this surjectivity argument. Such formulas belong to a later
relator calculation, not an extra hypothesis concealed here.

## One open attachment: the reusable van Kampen step

### PS4 — one attachment, with arbitrary previous-side basepoint

Suppose X=A∪B with A,B open and path connected, and W=A∩B nonempty and
path connected. Suppose W→B is onto on fundamental groups at a point w∈W.
We show A→X is onto on fundamental groups at w.

The based Seifert–van Kampen theorem for this two-open cover says that the
fundamental group of X at w is the pushout of the two groups of A and B over
the group of W, for their actual inclusion maps. In particular every element
is represented by a finite product of images of classes from A and B; and
the two images in X of each class of W agree. These are precisely the
generation and identification consequences of the free-product presentation
of the pushout. The hypotheses needed here are the stated openness, cover,
path connectedness and common basepoint; no simple connectivity is required.

For any factor coming from B, choose a class of W mapping to that factor,
using the assumed surjectivity. Its image in X equals the image of its
class in A, by the overlap identification. Replace each B factor in the
finite product in this way. Every factor now comes from A, and a product of
such factors is the image of their product in the group of A. This proves
the desired surjection.

Now let a be any point of A, whether or not it lies in B. Choose a path in A
from a to w. The commuting basepoint-change square for A↪X transports the
surjection just proved to basepoint a. This is why one may keep a regular
basepoint throughout several attachments even when it belongs to none of
their overlaps.

## Finite iteration and the actual regular inclusion

### PS5 — finite partial-union hypotheses

Choose any order c,3,4 of the three fillings and put

    A_0=U,  A_1=U∪V_c,  A_2=U∪V_c∪V_3,  A_3=M.

Fix a∈U. Each A_j is open in M. It is nonempty and path connected by
induction: A_0 has these properties; when the next V_i is added, it meets
A_j in W_i, so paths from either side can be joined through a point of W_i.
This also proves directly that A_{j+1} is path connected. Pairwise disjointness
of the fillings gives A_j∩V_i=U∩V_i=W_i for the next index i, because none
of the previously attached fillings meets V_i.

### PS6 — attachment surjections and finite composition

Inside A_{j+1}, the subsets A_j and V_i form an open cover, and their
intersection is the same W_i with the same subspace topology. The inclusion
W_i→V_i is exactly the native map already shown onto on fundamental groups.
The one-attachment theorem therefore makes A_j→A_{j+1} onto on fundamental
groups at a. To be explicit about its auxiliary basepoint, choose w_i∈W_i;
the one-step proof applies there, then choose a path from a to w_i in A_j
and use its image in A_{j+1} for the target change of basepoint. The result
is the induced homomorphism of the inclusion at a, not a differently marked
abstract homomorphism.

At stage zero the map U→A_0 is the identity, hence onto. Compose the three
surjections just obtained. Functoriality of fundamental groups identifies
this composition with the homomorphism of the composite inclusions U→A_3.
One can check the identification on a loop: every intermediate inclusion
leaves its underlying path in M unchanged, so the composite sends it to
exactly the same loop viewed in the final union.

### PS7 — full-union map and native regular-piece conclusion

The cover equality identifies A_3 with M by the actual inclusion of the full
subspace, whose inverse regards every point of M as a point of that full
union. This homeomorphism again leaves every underlying loop unchanged.
Thus the resulting surjection is precisely the homomorphism of U↪M.

Finally take x∈R and a=e_R(x). The map induced by e_R from the fundamental
group of R at x to that of U at a is an isomorphism. Composing it with the
surjection U→M proves the statement for the actual regular-piece map
R→U↪M. Its underlying continuous map is the native regular-piece inclusion
by the chart definition. Since x was arbitrary, the conclusion holds at
every regular-piece basepoint. This completes the bounded proof.

## Reusable content and limits

Basepoint-change naturality, chart transport of surjectivity, the one-open-
attachment corollary of van Kampen, and finite iteration are FREE topology.
The native cover, its actual chart identities and the selected local filling
receipts are construction-specific inputs. The finite-cover argument works
for any finite number of pairwise-disjoint fillings satisfying these hypotheses.

Surjectivity does not say that the regular group or the global group is
trivial. We have not killed its marked generators, proved native simple
connectivity, calculated H1, or replaced an endpoint. The remaining relator
step must establish the images of the lattice/meridians in THIS native group
using the same local orientation and basepoint conventions. No old global
simple-connectivity, regular-surjectivity, comparison, H2/H3 or recognition
theorem was used to obtain the present conclusion.

## Separate bounded provenance appendix

This appendix records established local receipts, not additional mathematical
premises or a formal declaration design. Source ground901d5e8b; concurrent
Pass42 changes only H0 and leaves these inputs unchanged.

W4W1/CenterChargedAssembly.lean: partialPatch_isPathConnected/partialPatch_univ
(162/135), attachmentCover (264), fullStageHomeomorph (294), the actual
inclusions and group squares (327–386), localOverlapToLiftedHomeomorph and
filling/regular chart squares (423–471) provide exactly the native topological
data above. Zero-source equality in zeroLocalOverlapHomeomorph (561) and
zeroLocalOverlap_filling_square (572) identifies overlap coordinates through
the SAME local filling piece, not through a global carrier comparison.

Hopf/Proof/LCP/BoundaryTopology.lean:11210–11255 supplies the elliptic local
punctured-piece surjectivity. Its displayed proof uses a covering of the
local filling with simply connected total space and path-connected punctured
preimage, then the covering-restriction surjectivity theorem. This is not
contractibility of the filling. The specialized theorem is
SpecialPeriods.Threefold.ellipticPuncturedPieceInclusion_fundamentalGroup_surjective.

The cusp local input is CuspUniformization.fibreInclusionFundamentalGroupMap_surjective,
applied at BoundaryTopology:11976 to a sufficiently small nonzero exponential
fibre. The construction there supplies a fibre point and the local smallness,
holomorphicity and drift hypotheses; existence of a sufficiently small
exponential follows from the positive radius (11986 onward). The coordinate
predicate at11908–11934 identifies that fibre as lying in the punctured overlap.
The subsequent old-chart packaging is not a premise of this proof: the fibre
inclusion and its factorization through the same local punctured subset are
the retained geometric facts. No broad reproof of these local chapters is made.

The current old global PiOne relators and sourceSimplyConnectedSpace are NOT
inputs. The known import-cycle/placement question is deferred to later mapping,
not resolved here. No Lean signature, proof code, probe, compiler, closure,
production edit, placement refactor, child or /tmp. Stop at this DRAFT for
one different-agent ordinary mathematical review.

Canonical metadata: the final DRAFT sentence above is conserved historical
provenance, superseded by the independent GO in CENTER_NATIVE_PI1_SURJECTIVITY_REVIEW.md.
Reviewed text archived unchanged as CENTER_NATIVE_PI1_SURJECTIVITY_TEXTBOOK_REVIEWED_DRAFT.md.
Only status, additive PS0–PS7 headings and this metadata were added/changed.
Axes2–3 are recorded in CENTER_NATIVE_PI1_SURJECTIVITY_DECOMPOSITION.md;
file/namespace placement and typed alignment remain separate unreleased stages.
