# The zero-framing overlap bridge in filling coordinates

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_NATIVE_OVERLAP_BRIDGE_REVIEW.md against draft SHA256
`9cce24e6b2fe3acdd7a94a9110928d60f4db1e9d97e29a1249d5f79455b1dbfc`.
Canonicalization changes status text only; the reviewed mathematics is unchanged.
Ground de46cf8675d23297d76e31bc59a17e949eea1f8f. This is a local
topological comparison and its functorial homology consequence, not a
calculation of native global homology.

## Statement and fixed construction data

Let B be the common base, B_R its regular open patch, and B_i its filling
patches. Write R for the shared regular piece and P_i for the shared filling
piece over B_i, with continuous base maps b_R and b_i. The index i ranges
over the cusp and elliptic fillings. Both constructions use these SAME
topological pieces and base maps.

Let O be the original gluing, with projection p:O→B and open embeddings

    j_R:R→O,                    j_i:P_i→O.

Their images are U=p⁻¹(B_R) and V_i=p⁻¹(B_i), respectively, and their base
equations are p∘j_R=b_R and p∘j_i=b_i. The corresponding image
homeomorphisms are r:R→U and v_i:P_i→V_i. In particular, each j_R and j_i
is injective. Set

    W_i = U∩V_i ⊆ O,          Q_i = {z∈P_i : b_i(z)∈B_R}.

These spaces have their subspace topologies. The old overlap W_i is an
intersection in O; it is NOT defined as Q_i. Its actual continuous coordinate
maps are

    a_i:W_i→R,    a_i(w)=r⁻¹(w regarded in U),
    c_i:W_i→P_i,  c_i(w)=v_i⁻¹(w regarded in V_i).

Thus j_R(a_i(w))=w and j_i(c_i(w))=w. These are equalities in O, and the
restrictions to U and V_i in these formulas are part of the definitions.

Let t_i be the original partial gluing homeomorphism from P_i to R, and
let τ_i be the native zero-framing partial gluing homeomorphism in the same
direction. Their open sources are T_i and S_i, respectively. The established
source formulas and zero-framing agreement are

    T_i = {z∈P_i : b_i(z)∈B_R} = S_i,
    τ_i(z)=t_i(z) for z∈S_i.                                    (1)

The original gluing relation gives, on the source,

    j_i(z)=j_R(t_i(z))            for z∈T_i.                     (2)

The native quotient M has its own open embeddings q_R and q_i and satisfies

    q_i(z)=q_R(τ_i(z))            for z∈S_i.                     (3)

Let A_i be S_i equipped with its subspace topology. The actual native local
attachment maps from the reviewed attachment argument are

    α_i:A_i→R,     α_i(z)=τ_i(z),
    β_i:A_i→P_i,   β_i(z)=z.

Here α_i is continuous by restricting the partial homeomorphism to its open
source; β_i is the continuous subtype inclusion. Equation (3) identifies
them as the coordinates of the native overlap inclusions. Their ordinary
definitions are fixed even though the new regular-map formal declaration is
not yet green.

We will construct a homeomorphism e_i:A_i→W_i through Q_i and prove the two
equalities of continuous maps

    a_i∘e_i=α_i,                 c_i∘e_i=β_i.                   (4)

Consequently, in integral singular homology in every degree n≥0, the induced
isomorphism E_i=(e_i)_*:H_n(A_i)→H_n(W_i) satisfies

    (a_i)_*∘E_i=(α_i)_*,         (c_i)_*∘E_i=(β_i)_*.           (5)

No equality of partial-map extensions outside their sources is asserted.
No global comparison between M and O is needed.

## Construction of the homeomorphism

First identify the two source subtypes through the identity of their underlying
filling coordinates. By the first equality in (1), a point z∈P_i lies in S_i
if and only if b_i(z) lies in B_R. Hence

    k_i:A_i→Q_i,  z↦z

is well defined, with inverse sending the same filling coordinate in Q_i
back to A_i. Both compositions are identities because their underlying
coordinates are unchanged. Both maps are continuous: their compositions with
the inclusions into P_i are the respective continuous subtype inclusions,
and a map into a subspace is continuous when its composite with the subspace
inclusion is continuous. Thus k_i is a homeomorphism. This identifies two
subtypes of P_i; it does not identify the ambient overlap W_i with either
subtype by definition.

For completeness, the old filling-coordinate homeomorphism

    d_i:W_i→Q_i

is explicitly d_i(w)=c_i(w), with the required source condition. Indeed,
p(j_i(c_i(w)))=p(w) lies in B_R since w∈U, so b_i(c_i(w))∈B_R by the base
equation. Its inverse sends z∈Q_i to j_i(z), regarded in W_i. This lies in
V_i because j_i has image V_i, and lies in U because
p(j_i(z))=b_i(z)∈B_R. Thus both membership conditions are verified.

For w∈W_i, applying the inverse to d_i(w) returns j_i(c_i(w))=w. For z∈Q_i,
the filling coordinate c_i(j_i(z)) is z: this is the inverse identity for
v_i, since j_i(z), regarded in V_i, is precisely v_i(z). The two maps are
therefore inverses. The forward map is continuous because c_i is continuous
and takes values in Q_i. The inverse is continuous because it is the
restriction of continuous j_i, with its values restricted to the subspace
W_i. These arguments also cover empty overlaps.

Define

    e_i=d_i⁻¹∘k_i:A_i→W_i.

Its explicit forward and inverse formulas are

    e_i(z)=j_i(z),
    e_i⁻¹(w)=c_i(w), regarded as an element of S_i.              (6)

The inverse's source restriction follows from the Q_i condition just proved
and the equality Q_i=S_i as subsets of P_i. Its two inverse identities and
continuity follow from those of k_i and d_i; equivalently, they are the
identities and restrictions checked in the preceding paragraphs. Thus e_i
is the required homeomorphism through common filling coordinates.

## The two actual map squares

Fix z∈A_i. For the filling square, (6) and the inverse identity for v_i give

    c_i(e_i(z))=c_i(j_i(z))=z=β_i(z).

All occurrences of c_i have inputs in W_i, established above. This is an
equality in the shared filling piece P_i, not merely equality of their images
in a quotient.

For the regular square, the definition of a_i and (6) give

    j_R(a_i(e_i(z)))=e_i(z)=j_i(z).

Since z∈S_i=T_i, equation (2) applies to this very z. By the on-source
function equality in (1),

    j_i(z)=j_R(t_i(z))=j_R(τ_i(z))=j_R(α_i(z)).

Injectivity of j_R therefore gives a_i(e_i(z))=α_i(z). This proof uses
zero-framing transition equality only at a point already known to be in its
source. It does not compare any off-source values or pull back an old global
atlas. Together these pointwise equations prove (4) as equalities of
continuous maps. Equation (3) ensures that the right-hand maps in (4) are
the same native attachment maps used in the native gluing squares, rather
than maps selected after constructing e_i.

## Integral singular-homology comparison

Fix n≥0. A homeomorphism induces a linear isomorphism on integer singular
homology: the maps induced by e_i and e_i⁻¹ are inverse, because functoriality
sends both compositions to the induced identity map. This proves that E_i
is an isomorphism without any homology computation or connectivity hypothesis.

Applying homology functoriality to each equality in (4) gives

    (a_i)_*∘(e_i)_*=(a_i∘e_i)_*=(α_i)_*,
    (c_i)_*∘(e_i)_*=(c_i∘e_i)_*=(β_i)_*.

These are precisely (5), in every degree including zero. Equivalently,
(a_i)_*=(α_i)_*∘E_i⁻¹ and (c_i)_*=(β_i)_*∘E_i⁻¹. Thus both attachment
maps are compared through the same actual overlap isomorphism, with the same
direction. Since all these maps are linear, any existing negative sign on a
filling component remains negative under this comparison; no sign or generator
normalization is chosen here. ∎

The proof establishes a local overlap identification and its map compatibility
at framing zero. It does not compute H5 or H6, eliminate a kernel, prove an
elliptic column invertible, select a top generator, or remove the old overlap
from subsequent local homology inputs. It uses neither global zero-comparison
homology transport nor sphere recognition. It makes no nonzero-framing or
analytic sphere-realization claim.

## Source provenance appendix

This appendix records support for the ordinary construction, not a typed
declaration plan. The reviewed native attachment source is
`CENTER_NATIVE_ATTACHMENT_TEXTBOOK.md`, canonical SHA256
`9d9384f3d77ab22eddf5878991f96dd76c0a548a4f22d56e2043de8196819d42`.

- Native A_i: `W4W1.CenterChargedAssembly.LocalOverlap` in
  `W4W1/CenterChargedAssembly.lean:386`. Its β_i is
  `localOverlapToFillingPiece`; its native overlap homeomorphism and filling
  square are `localOverlapToLiftedHomeomorph` and
  `localOverlap_filling_chart_square`. The ordinary α_i remains the actual
  source-restricted transition from the reviewed proof, not a claimed green
  new Lean declaration.
- Equality of source predicates: `CenterFamily.localOverlap_source` and
  `localOverlap_source_native` in `W4W1/CenterFamily.lean:346–370`;
  `SpecialPeriods.Threefold.localBaseMap` is the continuous-map packaging of
  `localProjectionToBase` in `Hopf/Proof/LCP/GlobalAssembly.lean:582–602`.
  The regular patch is `specialBaseCover.patch Option.none`. The native
  `localBaseMap_eq` records preservation of this shared map.
- The on-source equality (1) is
  `CenterFamily.localOverlap_zero_eqOnSource` at `CenterFamily.lean:331`;
  the all-pair version is `zeroTransition_eqOnSource` at 429. The old source
  formula is `SpecialPeriods.Threefold.localOverlap_source` in GlobalAssembly.
- Old W_i is `SpecialPeriods.Threefold.RegularOverlap` in
  `Hopf/Proof/LCP/BoundaryTopology.lean:570`. The old patch homeomorphisms are
  `ThreefoldHomology.originalPatchHomeomorph` and
  `originalRegularPatchHomeomorph`; a_i and c_i are respectively
  `overlapToRegularFamily` and `overlapToFilling` at 666 and 677.
  Their inclusion equations are `inclusion_overlapToRegularFamily` and
  `inclusion_overlapToFilling`.
- Q_i and d_i are `ThreefoldOverlapMappingTorus.PuncturedPiece` and
  `overlapPieceHomeomorph` in BoundaryTopology at 697 and 716.
  `inclusion_mem_regular_iff` verifies its defining source condition using
  `SpecialPeriods.Threefold.projection_inclusion`.
- The quotient relations are supplied by
  `ThreefoldGluing.Data.inclusion_eq_iff` in
  `Lib/Topology/Gluing/OverBase.lean:109`, specialized to the filling-to-regular
  transition. The original regular inclusion is an open embedding by
  `SpecialPeriods.Threefold.inclusion_openEmbedding`.
- Functorial homology and homeomorphism-induced homology equivalences are in
  `Lib/AlgebraicTopology/SingularHomology/HomotopyInvariance.lean`.

No probes, compilation, production changes, formal decomposition or new typed
signatures were made for this proof. Independent ordinary review is complete.
