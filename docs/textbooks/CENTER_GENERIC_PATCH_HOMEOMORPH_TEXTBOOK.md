# Projection and patch coordinates for gluing over a base

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_GENERIC_PATCH_HOMEOMORPH_REVIEW.md against draft SHA256
`7c4820a0205da99c8a0c8d55df5dcd96ba1e65c171901f5de9acfd4b4c6dca18`.
Canonicalization changes review-status text only; the mathematics is unchanged.
Ground baa58d27dc829652867a0e63bd53151ffd06724d.
Scope: the general projection and patch-homeomorphism interface, including
continuity of the projection. No separation or manifold conclusion is asserted.

## Data, established gluing facts, and statement

Let B be a topological space, let I be an index set, and let (U_i) indexed by
I be an open cover of B. For every i let P_i be a topological space with a
continuous map b_i:P_i→B whose values lie in U_i.

For each ordered pair i,j, suppose given an open partial homeomorphism t_ij
from P_i to P_j. Write S_ij for its source. Assume

    S_ij = b_i⁻¹(U_j),
    b_j(t_ij(z)) = b_i(z)       for z∈S_ij.

The transitions satisfy the usual gluing conditions: t_ii is the identity
on all of P_i; t_ji is the inverse partial homeomorphism of t_ij; and, whenever
z∈S_ij and t_ij(z)∈S_jk, one has

    t_jk(t_ij(z))=t_ik(z).

In this last situation the expression on the right is on its proper source:
base preservation and t_ij(z)∈b_j⁻¹(U_k) imply z∈b_i⁻¹(U_k)=S_ik.
Only values of transitions on their sources are involved.

We use the established topological gluing theorem for these data. It gives
a glued space X and continuous open embeddings q_i:P_i→X with the following
properties:

1. The inclusions are jointly surjective: every x∈X is q_i(z) for some
   i∈I and z∈P_i.
2. Their equality relation is exactly the transition relation:

       q_i(z)=q_j(w)  ⇔  z∈S_ij and t_ij(z)=w.                 (1)

3. A subset V⊆X is open if and only if q_i⁻¹(V) is open in P_i for every i.

These are standard gluing inputs, not additional conclusions to be reconstructed
here. In particular no Hausdorffness of X or B is presupposed. All subsets
below carry their subspace topologies.

Choose a representative (i_x,z_x) for each x∈X, so q_(i_x)(z_x)=x, and define

    p:X→B,                  p(x)=b_(i_x)(z_x).                (2)

We prove that this map is independent of the chosen representatives, is
continuous, and satisfies

    p∘q_i=b_i,              q_i(P_i)=p⁻¹(U_i).               (3)

Let b̄_i:P_i→U_i denote b_i with its codomain restricted to U_i. Then the
actual inclusion q_i induces a homeomorphism

    h_i:P_i→p⁻¹(U_i),       h_i(z)=q_i(z),                    (4)

and this homeomorphism has the projection compatibility

    p̄_i∘h_i=b̄_i,                                          (5)

where p̄_i:p⁻¹(U_i)→U_i sends x to p(x), retaining the membership in U_i.
Thus the map in (4) is fixed by the given inclusion, rather than an arbitrary
homeomorphism between the two spaces.

## Proof

First fix i and z∈P_i, and consider x=q_i(z). Its selected representative
(i_x,z_x) satisfies q_(i_x)(z_x)=q_i(z). By (1), z_x∈S_(i_x)i and
t_(i_x)i(z_x)=z. Base preservation therefore gives

    p(q_i(z)) = b_(i_x)(z_x)
              = b_i(t_(i_x)i(z_x))
              = b_i(z).

This proves the inclusion compatibility in (3). More generally, if any pair
(j,w) represents x, then x=q_j(w), and the compatibility just proved shows
p(x)=b_j(w). Consequently every representative of x gives the same value.
If a different choice of representatives is made in (2), its value at x is
one of these same base values, so the resulting function p is unchanged.
The definition by selected representatives has therefore not introduced any
dependence on their choice. If X is empty, the representative selection has
empty domain and this argument is vacuous; no point in any P_i is required.

We next prove continuity of p. Let V be an open subset of B. For each i,
the inclusion compatibility gives an equality of subsets of P_i,

    q_i⁻¹(p⁻¹(V)) = b_i⁻¹(V).

The right-hand side is open because b_i is continuous. The glued open-set
criterion now says that p⁻¹(V) is open in X. This holds for every open V,
which is precisely continuity of p.

Fix i again. If x∈q_i(P_i), write x=q_i(z). Then p(x)=b_i(z)∈U_i, since
the base map of the i-th piece takes values in its own patch. Thus
q_i(P_i)⊆p⁻¹(U_i).

For the reverse containment, suppose x∈p⁻¹(U_i). By joint surjectivity choose
j and z∈P_j with q_j(z)=x. Inclusion compatibility gives
b_j(z)=p(q_j(z))=p(x)∈U_i. The exact source formula therefore places z in
S_ji. The transition value w=t_ji(z) is a point of P_i. Applying (1) to
this source point and its transition value gives q_j(z)=q_i(w). Hence
x=q_i(w) lies in q_i(P_i). This proves the image equality in (3).
The construction does not require either piece to be nonempty in advance;
the needed representative is obtained only after a point x has been given.

The map b̄_i:P_i→U_i is well defined because b_i(z)∈U_i for every z. It is
continuous by the subspace-topology criterion: its composite with the
inclusion U_i↪B is exactly the continuous map b_i. Similarly, the restriction
of continuous p to p⁻¹(U_i), with its codomain restricted to U_i, defines the
continuous map p̄_i used in (5).

An open embedding is an embedding and hence gives a homeomorphism onto its
image equipped with the subspace topology. Apply this established fact to
q_i. Its homeomorphism P_i→q_i(P_i) has forward map z↦q_i(z) and inverse
which assigns to a point in the image its unique preimage under q_i.
Uniqueness follows from injectivity of the embedding, and the image topology
makes that inverse continuous. The image equality in (3) identifies
q_i(P_i) with p⁻¹(U_i) by the identity on their underlying points of X;
this identification is a homeomorphism because the subsets and their subspace
topologies are equal. Compose these two homeomorphisms to obtain h_i.
Its forward map is exactly (4). Its inverse sends x∈p⁻¹(U_i) to the unique
z∈P_i such that q_i(z)=x. Existence is the reverse containment proved above;
the inverse identities follow from this uniqueness. This construction also
applies when P_i and consequently p⁻¹(U_i) are empty.

Finally, for each z∈P_i, the underlying B-valued point of p̄_i(h_i(z)) is
p(q_i(z)), and the underlying B-valued point of b̄_i(z) is b_i(z).
These are equal by inclusion compatibility. Both are already points of U_i,
so equality of their underlying B-points gives equality in that subspace.
This proves (5) pointwise and hence as an equality of continuous maps. ∎

The argument uses no finiteness of I, separation, connectedness, nonemptiness
of individual pieces, compactness, properness or smoothness. It stops at the
projection and its patch coordinates. It is reusable topology independent
of any motivating construction.

## Source provenance appendix

The seven conserved source declarations lie in
`Hopf/Proof/LCP/GlobalAssembly.lean:169–228`, all with prefix
`ThreefoldGluing.Data`: `projection`, `projection_inclusion`,
`projection_continuous`, `inclusion_range`, `localProjection`,
`patchHomeomorph`, and `patchHomeomorph_projection`. The continuity theorem
is an intentional companion in this scope. The next declaration, `spaceT2`,
is outside it. This draft neither changes their statements nor constructs
replacement Lean proofs.

The general data and prior gluing facts already live in
`Lib/Topology/Gluing/OverBase.lean`: `Data`, `inclusion_openEmbedding`,
`inclusion_jointly_surjective`, `inclusion_eq_iff`, `representative` and
`inclusion_representative`. The source formula and base-preservation rule are
fields of Data. The glued open-set criterion is `TopCat.GlueData.isOpen_iff`
in pinned Mathlib `Topology/Gluing.lean`. The homeomorphism onto the inclusion
range is `Topology.IsEmbedding.toHomeomorph` in
`Mathlib/Topology/Homeomorph/Lemmas.lean`, followed by `Homeomorph.setCongr`
for the proved range equality. Restricted maps use standard subspace topology.

The intended later ownership is the existing general Lib gluing file, as
recorded in CENTER_GENERIC_PATCH_HOMEOMORPH_EXTRACTION_CENSUS.md. Ownership
migration alone is not a reduction of reachable mathematical constants.
Independent ordinary review is complete. No typed ledger, probes, builds,
production edits or wider gluing extraction were performed for this proof.
