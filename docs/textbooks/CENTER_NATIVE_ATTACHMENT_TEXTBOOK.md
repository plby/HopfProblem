# Signed attachment maps in native gluing coordinates

Canonical ordinary mathematical proof, 2026-09-19. Independently reviewed GO
without corrections in CENTER_NATIVE_ATTACHMENT_REVIEW.md against draft hash
`d4ded052e57451bb0e7d33712590c45b7cc67dee4b8a5aab30d87bb8745452f4`.
Canonicalization changes only this status header; the reviewed mathematics is unchanged.
Scope: a general homology comparison and its application to the native
topological assembly. No top-degree homology computation is asserted.

## Statement and background

Throughout, Hₙ denotes ordinary singular homology with integer coefficients,
for an arbitrary integer n≥0, and f₍*₎ denotes the map induced by a continuous
map f. These groups are ℤ-modules. We use functoriality, additivity of induced
maps, and the finite disjoint-union decomposition of singular homology.
For an open cover X=U∪V, fix the Mayer–Vietoris sign convention in which its
left map is

L:Hₙ(U∩V)→Hₙ(U)×Hₙ(V),   c↦(jU₍*₎c,−jV₍*₎c),

where jU and jV are the two inclusions. The sign is part of the statement.

Let X be a topological space, I a finite set, U an open subset, and (Vᵢ)ᵢ∈I
a pairwise-disjoint family of open subsets such that U∪⋃ᵢVᵢ=X. Set V=⋃ᵢVᵢ
and Wᵢ=U∩Vᵢ, with all subsets carrying their subspace topologies. Suppose
given topological spaces R, Pᵢ and Aᵢ, homeomorphisms

r:R→U,   pᵢ:Pᵢ→Vᵢ,   aᵢ:Aᵢ→Wᵢ,

and continuous maps αᵢ:Aᵢ→R and βᵢ:Aᵢ→Pᵢ satisfying the two squares

r∘αᵢ=uᵢ∘aᵢ,   pᵢ∘βᵢ=vᵢ∘aᵢ,

where uᵢ:Wᵢ→U and vᵢ:Wᵢ→Vᵢ are inclusions.

Define the coordinate isomorphism E:Hₙ(U∩V)→∏ᵢHₙ(Aᵢ) by decomposing
the disjoint union U∩V=⋃ᵢWᵢ and then applying (aᵢ⁻¹)₍*₎ on each component.
Define Q:Hₙ(U)×Hₙ(V)→Hₙ(R)×∏ᵢHₙ(Pᵢ) by applying (r⁻¹)₍*₎ to the
first factor and disjoint-union decomposition followed by (pᵢ⁻¹)₍*₎ to the
second. Then

Q∘L∘E⁻¹((cᵢ)ᵢ) = (Σᵢ αᵢ₍*₎cᵢ, (−βᵢ₍*₎cᵢ)ᵢ).                 (1)

Equivalently, Q∘L=T∘E, where T is the right-hand signed attachment map.
No connectivity, separation, smoothness, orientation or homology-vanishing
assumption is required. The empty index set is allowed, with empty product
the zero module and empty sum zero.

## Proof of the general comparison

Because the Vᵢ are disjoint and open, the map from their topological disjoint
union to V, given by the inclusions, is a homeomorphism: it is a continuous
bijection, and an open set in each summand has open image in V. The same holds
for the Wᵢ in U∩V. Singular chains of a disjoint union split as a direct sum
of the chains of the summands. Indeed, each singular simplex has connected
domain and hence its image lies in one summand, and its faces remain in that
summand. Passing to homology gives the direct-sum decomposition; finiteness
identifies that sum with the product used above. This also shows that the
inverse homology decomposition is the sum of the maps induced by component
inclusions. This argument includes degree zero and empty summands.

Write kᵢ:Wᵢ→U∩V and tᵢ:Vᵢ→V for the inclusions. Consequently

E⁻¹((cᵢ)ᵢ)=Σᵢ(kᵢ∘aᵢ)₍*₎cᵢ.

Apply the first component of Q∘L. By linearity and functoriality its value is

Σᵢ(r⁻¹∘jU∘kᵢ∘aᵢ)₍*₎cᵢ
 = Σᵢ(r⁻¹∘uᵢ∘aᵢ)₍*₎cᵢ
 = Σᵢ αᵢ₍*₎cᵢ.

The first equality uses equality of the actual inclusion maps; the second
uses the first commuting square and r⁻¹∘r=id.

Before taking filling coordinates, the second component of L is

−Σᵢ(jV∘kᵢ∘aᵢ)₍*₎cᵢ
 = −Σᵢ(tᵢ∘vᵢ∘aᵢ)₍*₎cᵢ
 = −Σᵢ(tᵢ∘pᵢ∘βᵢ)₍*₎cᵢ.

In the disjoint-union coordinates of V, the map induced by tᵢ places a class
in component i and puts zero in every other component. Applying pᵢ⁻¹ in that
component therefore gives −βᵢ₍*₎cᵢ. All coordinate maps are additive, so the
negative sign passes through them unchanged. This proves (1) componentwise.
Composing (1) on the right with E gives the equivalent square identity.

## The native topological assembly and its inclusion squares

Fix any integer framing ℓ for which the given native construction is formed;
the established construction supplies the following data for every ℓ∈ℤ.
There is a regular piece R and a finite family of filling pieces Pᵢ. The
attachment from Pᵢ to R is an open partial homeomorphism τᵢ with open source
Sᵢ⊆Pᵢ and open target in R. It is the actual transition of this framing,
including the framed cusp transition; it is not an original-global chart.
The native gluing quotient Mℓ has open embeddings qR:R→Mℓ and qᵢ:Pᵢ→Mℓ.
Their images U and Vᵢ cover Mℓ, and the Vᵢ are pairwise disjoint. The gluing
relation, with these directions, says precisely

qᵢ(z)=qR(y)  if and only if  z∈Sᵢ and τᵢ(z)=y.                 (2)

These are the native star assembly's existing topological properties. In
particular, (2) identifies qᵢ⁻¹(U) with Sᵢ. Equip Aᵢ=Sᵢ with its subspace
topology and define

βᵢ:Aᵢ→Pᵢ, z↦z;             αᵢ:Aᵢ→R, z↦τᵢ(z).

The first map is continuous as a subtype inclusion. The second is continuous
because the partial homeomorphism is continuous on its source; restriction
to that source is a continuous map into its target and hence into R.

Let r:R→U and pᵢ:Pᵢ→Vᵢ be the image homeomorphisms of the open embeddings.
Define aᵢ:Aᵢ→U∩Vᵢ by aᵢ(z)=qᵢ(z), retaining both membership conditions.
This is well defined by (2). It is a homeomorphism: restrict pᵢ to the inverse
image of U inside Vᵢ, which is exactly Sᵢ, and identify this restricted
subspace with U∩Vᵢ. Equivalently its inverse sends a point in U∩Vᵢ to its
unique Pᵢ-coordinate; (2) places that coordinate in Sᵢ. The restriction of
pᵢ and of its inverse proves continuity in both directions.

For z∈Aᵢ, equation (2) with y=τᵢ(z) gives qR(αᵢ(z))=qᵢ(z).
Both sides belong to U; hence, as points of U,

r(αᵢ(z))=uᵢ(aᵢ(z)).

Likewise both pᵢ(βᵢ(z)) and vᵢ(aᵢ(z)) are the point qᵢ(z), now regarded
as a point of Vᵢ. Thus

pᵢ(βᵢ(z))=vᵢ(aᵢ(z)).

These prove the two required squares as equalities of continuous maps. Only
values on the transition source are used; no equality of arbitrary off-source
extensions is asserted. The filling square is the defining inclusion equality;
the regular square is the defining quotient identification.

## Native signed comparison and limits

Apply the general comparison with X=Mℓ and the homeomorphisms and continuous
maps just constructed. For every n≥0 the native Mayer–Vietoris left map in
these genuine transition-source coordinates is

(cᵢ)ᵢ ↦ (Σᵢ(τᵢ|Sᵢ)₍*₎cᵢ, (−(Sᵢ↪Pᵢ)₍*₎cᵢ)ᵢ).

In particular this identifies the actual degree-five attachment map, not
merely the ranks of its source and target. This conclusion is topological for
every framing supplied above. It asserts no nonzero-framing smoothness and no
complex structure on a sphere.

This proof stops at the signed map comparison. It does not compute a kernel,
prove any vanishing or invertibility, select a generator, or replace the
authoritative transported top-degree homology. In particular, an overlap
defined as an intersection in the old global space is a different space from
Sᵢ. Later use of its homology coordinates requires an explicit local
homeomorphism and commuting-map comparison, with signs and normalizations
preserved. None is assumed here. This assembly groundwork does not decide
between a subsequent Mayer–Vietoris calculation and a duality-based route.

## Provenance appendix — not part of the mathematical argument

Ground: clean `de46cf8675d23297d76e31bc59a17e949eea1f8f`.
General singular-homology decomposition and map support already lives in
`Lib/AlgebraicTopology/SingularHomology/LocalContributions.lean` and
`MayerVietoris.lean`. The general signed comparison is FREE mathematics and
must receive a Lib home after review; no typed placement is made here.

Native sources: `W4W1/CenterFamily.lean` defines `localOverlap ell` and
`twistedStar ell`; `Lib/Topology/Gluing/OverBase.lean` supplies
`ThreefoldGluing.Data.inclusion_eq_iff` and open embeddings.
`W4W1/CenterChargedAssembly.lean` supplies native `liftedPatch`,
`liftedFilling_disjoint`, `partialPatch_univ`,
`localOverlapToLiftedHomeomorph` and `localOverlap_filling_chart_square`.
The native application and its concrete inclusion squares are CHARGED.

Correction to the earlier seam census: `SpecialPeriods.Threefold.RegularOverlap`
at `Hopf/Proof/LCP/BoundaryTopology.lean:570` is an intersection in OLD
`SpecialPeriods.Threefold.Space`, not a shared local subtype. Its coordinate
maps use `originalRegularPatchHomeomorph` (666 onward), and
`overlapPieceHomeomorph` (715 onward) relates it to a punctured filling subtype.
The future bridge to those old H5/elliptic-column calculations is not present
in this proof. Neither global `zeroComparison` homology transport nor finished
native recognition is used to prove the new comparison.
