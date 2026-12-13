# The actual connecting map identifies native top homology with an attachment kernel

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_NATIVE_CONNECTING_KERNEL_REVIEW.md against draft SHA256
`dc31c244a3c671e418a317300cbfa0bc41ef6b86bac1f620166fea8aaf12746b`.
Canonicalization changes review-status text only; the mathematics is unchanged.
Ground e9fc66267343592e48a843ff9612ee8850d764e8.
The general argument is reusable mathematics; the final substitution concerns
the native zero-framing construction. No integer generator is selected.

## General data and statement

All homology groups below are ordinary singular homology with integer
coefficients, regarded as Z-modules. Fix a nonnegative integer n. Let X be a
topological space, U an open subset, and (V_i) a finite pairwise-disjoint
family of open subsets, indexed by I, such that X=U∪⋃_i V_i. Write V=⋃_i V_i
and W=U∩V. Suppose given spaces R, P_i, A_i, homeomorphisms

    r:R→U,           p_i:P_i→V_i,           a_i:A_i→U∩V_i,

and continuous maps α_i:A_i→R and β_i:A_i→P_i. The actual inclusion squares
commute: r∘α_i is a_i followed by inclusion into U, and p_i∘β_i is a_i
followed by inclusion into V_i.

Fix the Mayer–Vietoris sequence of the cover U,V, with degree-n left map

    L:H_n(W)→H_n(U)×H_n(V),
    L(c)=((j_U)_*c,−(j_V)_*c),

where j_U,j_V are the inclusions. Let

    ∂:H_(n+1)(X)→H_n(W)

be the chosen connecting homomorphism for that sequence. This is a fixed
map, not a connecting map subsequently changed by a sign.

Use the same local-coordinate equivalences as the signed attachment theorem:
E:H_n(W)→∏_i H_n(A_i) decomposes W into its disjoint open intersections
U∩V_i and then applies (a_i⁻¹)_* on each component. The equivalence
Q:H_n(U)×H_n(V)→H_n(R)×∏_i H_n(P_i) applies (r⁻¹)_* in the first factor
and decomposes V followed by (p_i⁻¹)_* in the second. Both are linear
isomorphisms. These constructions use the finite disjoint-union homology
decomposition; they include degree zero and empty components.

Define the actual regular attachment homomorphism

    F:∏_i H_n(A_i)→H_n(R),       F(c)=Σ_i (α_i)_*(c_i).

This is linear because each summand is linear and I is finite. Assume

    H_(n+1)(R)=0,
    H_(n+1)(P_i)=0 and H_n(P_i)=0 for every i.                (1)

Here a group being zero means every element is its zero element, not a
specified choice of presentation as a zero object. Then there is a linear
isomorphism

    K:H_(n+1)(X)→ker F

with prescribed formula

    K(x) = E(∂x), regarded as an element of ker F.             (2)

Its inverse sends c∈ker F to the unique x with E(∂x)=c. Thus the isomorphism
is normalized by the actual connecting map and the fixed local coordinates.

## Proof

First transfer the degree-(n+1) vanishings to the two cover members. The
homeomorphism r induces an isomorphism from H_(n+1)(R) to H_(n+1)(U), so
the first group in (1) being zero implies H_(n+1)(U)=0. For each i the same
argument with p_i gives H_(n+1)(V_i)=0. Finite disjoint-union decomposition
identifies H_(n+1)(V) with ∏_i H_(n+1)(V_i); every coordinate is zero, so
that product and hence H_(n+1)(V) are zero. In the empty-family case the
product is the zero module and V is empty, with the same conclusion.

The relevant exact segment of the chosen Mayer–Vietoris sequence is

    H_(n+1)(U)×H_(n+1)(V) --J--> H_(n+1)(X)
                 --∂--> H_n(W) --L--> H_n(U)×H_n(V).

The source of J is zero by the preceding paragraph. Since J is linear,
its image is exactly {0}. Exactness at H_(n+1)(X) therefore gives
ker ∂=im J={0}. In particular ∂ is injective: if ∂x=∂y, linearity gives
∂(x−y)=0, whence x−y=0 and x=y. Exactness at H_n(W), a second and distinct
use of exactness, gives

    im ∂ = ker L.                                             (3)

We next express this kernel in the given coordinates. The reviewed signed
attachment identity states, for every c∈H_n(W),

    Q(L(c)) = ( F(E(c)), (−(β_i)_*(E(c)_i))_i ).              (4)

By (1), each target H_n(P_i) of (β_i)_* is zero. Thus the second component
of (4) is the zero tuple. Its negative sign remains exactly the fixed
Mayer–Vietoris sign; it disappears here only because the element is zero.
Since Q is a linear isomorphism, Q(L(c))=0 if and only if L(c)=0. Equality
to zero in its product codomain is componentwise. Consequently

    L(c)=0  ⇔  F(E(c))=0.                                    (5)

No assertion about dimensions or ranks is used in this equivalence.

For x∈H_(n+1)(X), (3) implies L(∂x)=0; (5) then gives F(E(∂x))=0.
This verifies that (2) takes its values in ker F. Its underlying map is
the composite of the linear maps ∂ and E. Addition and multiplication by
each integer are preserved by that composite; the kernel has the operations
inherited from ∏_i H_n(A_i). Hence K is linear as a map into the kernel.

If K(x)=K(y), equality of underlying product elements gives E(∂x)=E(∂y).
Injectivity of E and then of ∂ gives x=y. Thus K is injective. Conversely,
let c∈ker F and let w=E⁻¹(c), where c now denotes its underlying product
element. Then F(E(w))=F(c)=0. By (5), L(w)=0, and by (3) there exists
x∈H_(n+1)(X) with ∂x=w. Formula (2) gives K(x)=c, including the kernel
membership because both sides have the same underlying element. Thus K is
surjective.

For each c∈ker F the preceding argument supplies an x, and injectivity gives
its uniqueness. Define K⁻¹(c) to be this unique x. Then K⁻¹(K(x))=x and
K(K⁻¹(c))=c. Its linearity follows from uniqueness: K sends the sum of the
preimages of c,d to c+d, so that sum is the unique preimage of c+d;
similarly it sends an integer multiple of a preimage of c to the same
integer multiple of c. Thus K and K⁻¹ form the claimed linear isomorphism.
By construction its underlying value is exactly E(∂x); no freedom to change
the sign or select a different abstract equivalence has been introduced. ∎

The argument uses the ordinary, unreduced Mayer–Vietoris segment also when
n=0. In that case the degree-zero filling vanishing assumption is quite
restrictive but is an explicit hypothesis, not an inferred connectedness
claim. Empty families and empty pieces satisfy the same decomposition and
exactness statements. No separation, nonemptiness, finite generation of
homology, orientation, compactness or smoothness is needed.

## Application to the native zero-framing center

Let M be the actual native zero-framing center. Take U to be its regular
lifted patch and V_i its filling lifted patches. The established native
construction makes these sets open, the filling patches pairwise disjoint,
and their union with U all of M. The shared regular piece is R, and the
shared filling pieces are P_i. Their native patch homeomorphisms give r,p_i.
Let A_i be the source of the actual zero-framing transition from P_i to R.
The native overlap homeomorphism a_i identifies this source with U∩V_i.
The maps α_i and β_i are respectively that transition restricted to its
source and the inclusion of the source into P_i. The established native
regular and filling squares are precisely the squares assumed above.

Use the prior local geometric homology facts

    H_6(R)=0,             H_6(P_i)=H_5(P_i)=0 for every i.

These are statements about the shared pieces, not homology of an old global
carrier. The general theorem applies with n=5. Let ∂_M be the connecting
homomorphism of the actual native cover U,⋃_i V_i, and let E_M be its
native-overlap-to-source-product equivalence in degree five. It gives

    H_6(M) ≃ ker F_M,
    F_M:∏_i H_5(A_i)→H_5(R),    F_M(c)=Σ_i (α_i)_*(c_i),

with the exact formula x↦E_M(∂_M x), regarded in ker F_M. The preceding
proof verifies the required native patch vanishings using their local
homeomorphisms and the finite disjoint decomposition, rather than transporting
any old global homology group.

The target coordinates here are the native transition sources A_i. They have
not been replaced by old ambient overlaps. An independently established local
bridge may later compare those coordinates, but is not needed for this
statement. No elliptic-column elimination, isomorphism with Z, top-class
selection, old global H6 equivalence, global comparison transport or sphere
recognition occurs. The existing transported H6 receipt remains unchanged.

## Source provenance appendix

The general local-coordinate data and signed identity are those of reviewed
`CENTER_NATIVE_ATTACHMENT_TEXTBOOK.md`. Implemented FREE support includes
`CoverLocalContributions.leftHomologyMap_in_coordinates`,
`CoverOverlapHomology.homologyEquiv` and `DisjointOpenHomology.homologyEquiv`
in `Lib/AlgebraicTopology/SingularHomology/LocalContributions.lean`.
`SingularMayerVietoris.connectingHomomorphism`, `exact_at_ambient`, and
`exact_at_intersection` in `Lib/AlgebraicTopology/SingularHomology/MayerVietoris.lean`
provide exactly the two uses of exactness above. Homeomorphism-induced linear
equivalences are in `HomotopyInvariance.lean`.

For the native specialization, `W4W1/CenterChargedAssembly.lean` supplies
`liftedPatch`, `liftedFilling_disjoint`, `partialPatch_univ`,
`localOverlapToLiftedHomeomorph`, `localOverlapToRegularPiece`,
`localOverlapToFillingPiece`, both chart squares, and
`native_leftHomologyMap_in_coordinates`. The patch homeomorphisms are those
of the native gluing data. These are the green Pass23 outputs. Pass24's
zero-overlap bridge is not an input to the native-coordinate conclusion here.

Exact shared-piece vanishing types, inspected in
`Hopf/Proof/LCP/BoundaryTopology.lean`:

- `ThreefoldHomology.Finiteness.regularHomology_subsingleton` at18169 has
  input `{n : ℕ} (hn : 5 < n)` and output
  `Subsingleton (SingularMayerVietoris.SingularHomology
  SpecialPeriods.Threefold.SpecialRegularFamily n)`. This regular family is
  the shared `SpecialPeriods.Threefold.localPiece Option.none`; use n=6.
- `ThreefoldHomology.Finiteness.fillingHomology_subsingleton` at18415 has
  inputs `(i : SpecialPeriods.Threefold.Puncture) {n : ℕ} (hn : 4 < n)`
  and output `Subsingleton (SingularMayerVietoris.SingularHomology
  (SpecialPeriods.Threefold.localPiece (Option.some i)) n)`. Use n=5 and6.
- `ThreefoldHomology.StarFillingHomology n` at18239 is the product over i
  of those SAME local-piece homology groups, not an old ambient group.
  `ThreefoldHomology.Finiteness.starFillingHomology_subsingleton` at18481
  derives its subsingleton property for 4<n from the preceding per-piece
  theorem. Either packaging retains precisely the shared-piece inputs.

No local geometric homology proof is reconstructed here. No decomposition,
typed ledger, probes, code, builds or wider homology work were performed.
Independent ordinary review is complete.
