# Attachment kernels under the actual local coordinate equivalences

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_NATIVE_KERNEL_COORDINATES_REVIEW.md against draft SHA256
f889cb301f4419950ee365fc06a27429b956d969f92ad14e44548e8848fbcdf7.
Canonicalization changes header/footer review status only; the mathematics is unchanged.
The general algebra below is FREE. Its final substitution retains the old local
overlap geometry explicitly and preserves the native connecting normalization.

## General statement and proof

Let A, B and R be integer modules. Let C:A→B be an integer-linear isomorphism,
and let F:A→R and G:B→R be integer-linear maps. Assume the equality of actual
maps

    G(C(a))=F(a)                 for every a∈A.                (1)

Write K_F={a∈A:F(a)=0} and K_G={b∈B:G(b)=0}. Each kernel has the operations
induced by its ambient module. There is an integer-linear isomorphism
Θ:K_F→K_G with the following prescribed underlying values:

    Θ(x)=C(x),                  Θ⁻¹(y)=C⁻¹(y).               (2)

Here an element of a kernel on the right side is viewed in its ambient module;
on the left, the result is regarded as an element of the stated target kernel.
No injectivity or surjectivity of F or G is required, nor any basis, finite
generation, rank or vanishing assumption.

To prove this, first note that the kernel of a linear map is a submodule: the
map sends zero to zero, sends the sum of two kernel elements to 0+0=0, and
sends an integer multiple of a kernel element to that multiple of zero. Thus
all the induced operations just specified are well defined.

For x∈K_F, equation (1) gives G(C(x))=F(x)=0. Therefore C(x) lies in K_G,
and restriction of C defines Θ with the first formula in (2). This restriction
is linear. Indeed, for x,x'∈K_F and any integer m, the underlying values satisfy

    C(x+x')=C(x)+C(x'),          C(mx)=mC(x).

Both sides of each equality already lie in K_G, so these are also equalities
in that kernel with its inherited operations.

For y∈K_G, apply (1) at C⁻¹(y). Since C(C⁻¹(y))=y, it gives

    F(C⁻¹(y))=G(C(C⁻¹(y)))=G(y)=0.

Consequently C⁻¹(y) belongs to K_F. Restricting the inverse linear map C⁻¹
therefore gives a linear map Ψ:K_G→K_F. More explicitly, its underlying
values satisfy C⁻¹(y+y')=C⁻¹(y)+C⁻¹(y') and C⁻¹(my)=mC⁻¹(y);
membership in K_F has just been verified, so both equalities hold in K_F.

For x∈K_F the underlying value of Ψ(Θ(x)) is C⁻¹(C(x))=x. For y∈K_G
the underlying value of Θ(Ψ(y)) is C(C⁻¹(y))=y. Elements of a submodule
are equal whenever their underlying elements of the ambient module are equal.
These two identities therefore hold in the kernels themselves. They show
that Ψ is the inverse of Θ, proving (2) and the claimed linear isomorphism.
This construction uses exactly C and its inverse, with no choice of a different
isomorphism between the kernels. Zero modules cause no exception. ∎

## Finite-family sum-map corollary

Let I be a finite set. For each i∈I let A_i and B_i be integer modules and
let E_i:A_i→B_i be an integer-linear isomorphism. Let R be an integer module,
and suppose given integer-linear maps α_i:A_i→R and a_i:B_i→R satisfying

    a_i(E_i(x))=α_i(x)            for every i and x∈A_i.       (3)

On the products A=∏_i A_i and B=∏_i B_i define

    C(x)_i=E_i(x_i),
    F(x)=Σ_i α_i(x_i),            G(y)=Σ_i a_i(y_i).           (4)

Product operations here are coordinatewise. Define D:B→A by D(y)_i=E_i⁻¹(y_i).
For every i, the identities E_i⁻¹(E_i(x_i))=x_i and
E_i(E_i⁻¹(y_i))=y_i show that D(C(x))=x and C(D(y))=y: equality holds in
each coordinate and hence in the product. Coordinatewise linearity of each
E_i gives C(x+x')_i=C(x)_i+C(x')_i and C(mx)_i=mC(x)_i; the same argument
with E_i⁻¹ proves linearity of D. Thus C is a linear isomorphism with inverse D.

The finite sums in (4) define linear maps. For example,

    F(x+x')=Σ_i (α_i(x_i)+α_i(x'_i))=F(x)+F(x'),
    F(mx)=Σ_i mα_i(x_i)=mF(x).

The first rearrangement is finite distributivity of addition in the abelian
group R, and the second is distributivity of integer multiplication over a
finite sum. Applying the same two identities to the a_i proves linearity of G.
Equation (3) now gives the exact intertwining equation term by term:

    G(C(x))=Σ_i a_i(E_i(x_i))=Σ_i α_i(x_i)=F(x).              (5)

Apply the general theorem with these particular C,F,G. It gives an isomorphism
Θ:ker F→ker G with coordinate formulas

    (Θ(x))_i=E_i(x_i),           (Θ⁻¹(y))_i=E_i⁻¹(y_i).      (6)

The membership assertions are worth making explicit in this setting. If F(x)=0,
equation (5) gives G((E_i(x_i))_i)=0. If G(y)=0, use x=(E_i⁻¹(y_i))_i
in (5); the coordinate inverse identities then give
F((E_i⁻¹(y_i))_i)=G(y)=0. Thus both tuples in (6) belong to their stated
kernels. Their inverse identities and linearity are those already proved,
with precisely these coordinate functions.

If I is empty, each product has the unique empty tuple, which is its zero
element. Each displayed sum is the empty sum 0 in R. Thus both kernels are
the one-element modules, C and Θ are their unique maps in the stated directions,
and every coordinate assertion is vacuous. This verifies that no nonempty-family
assumption is hidden. Zero individual factors also cause no change in the proof. ∎

## Application to the native zero-framing attachment kernel

Let M be the native zero-framing glued space, and O the original glued space.
Write R₀ for the shared regular piece and P_i for the shared filling pieces,
where i runs through the fixed finite filling index set. Let T_i be the source
of the native zero-framing transition from P_i to R₀. Its actual regular
attachment α_i:T_i→R₀ is that transition restricted to its source.

In O let U_O be the regular lifted patch and V_{O,i} the i-th filling lifted
patch. Put W_i=U_O∩V_{O,i}, with its subspace topology, and let a_i:W_i→R₀
be its old local regular-coordinate map. In particular W_i is an intersection
in O. It is not the same defined space as T_i, nor merely a shared source
subtype under another name.

Use the established local zero-framing bridge e_i:T_i→W_i. This is the
specific homeomorphism obtained by identifying source predicates in the shared
filling piece and then applying the inverse old filling-coordinate chart. Its
forward map sends a source point to the old inclusion of that same filling
coordinate. The established regular square says

    a_i∘e_i=α_i.                                             (7)

This equality is in R₀ and uses transition agreement only on the actual source.
The same bridge also respects the filling attachment maps; the present regular
kernel comparison needs only (7). No global comparison between M and O is part
of these inputs.

All homology in this application is ordinary singular homology with integer
coefficients. Set A_i=H₅(T_i), B_i=H₅(W_i), and R=H₅(R₀). Let
E_i=(e_i)_*:A_i→B_i be the isomorphism induced by that particular bridge.
Its inverse is (e_i⁻¹)_*, since homology respects composition and identity maps.
Functoriality applied to (7), equivalently the established regular homology
square, gives

    (a_i)_* E_i=(a_i∘e_i)_*=(α_i)_*.                         (8)

Define the native regular attachment and old local regular attachment sums by

    F_M:∏_i H₅(T_i)→H₅(R₀),  F_M(x)=Σ_i (α_i)_*(x_i),
    G_O:∏_i H₅(W_i)→H₅(R₀),  G_O(y)=Σ_i (a_i)_*(y_i).       (9)

These are the actual attachment maps, not maps chosen from their ranks. The
finite-family corollary applies with the induced maps in (8). Its product
isomorphism is exactly C_M(x)_i=(e_i)_*(x_i). Hence it yields

    Θ_M:ker F_M→ker G_O,
    (Θ_M(x))_i=(e_i)_*(x_i),
    (Θ_M⁻¹(y))_i=(e_i⁻¹)_*(y_i).                            (10)

Membership follows from G_O C_M=F_M, which is (8) summed over i, and the inverse
membership follows by applying the same identity to C_M⁻¹(y). Thus every map
and direction in (10) is fixed by the local bridge. Old local overlap geometry
remains an input through W_i, a_i and e_i; this argument does not remove it.

## Compatibility with the native connecting normalization

Let U_M and V_{M,i} be the native regular and filling lifted patches, and
V_M=⋃_i V_{M,i}. They are an open cover by U_M together with a finite pairwise
disjoint filling family. Fix the chosen native Mayer–Vietoris connecting map

    ∂_M:H₆(M)→H₅(U_M∩V_M).

Let E_M:H₅(U_M∩V_M)→∏_i H₅(T_i) be the fixed native overlap-coordinate
isomorphism: decompose the intersection into its disjoint local intersections
and apply the inverse native overlap homeomorphisms in homology. Use the already
reviewed connecting/kernel theorem with the shared-piece vanishings
H₆(R₀)=0 and H₆(P_i)=H₅(P_i)=0. It provides the normalized isomorphism

    K_M:H₆(M)→ker F_M,          K_M(z)=E_M(∂_M z),            (11)

where the right side is regarded in the kernel. The theorem obtains (11) from
native cover exactness and local patch coordinates; no old ambient homology
calculation is required.

Compose the specific isomorphisms in (10) and (11) to form
J_M=Θ_M∘K_M:H₆(M)→ker G_O. For each z∈H₆(M) and i∈I, their established
underlying-value formulas give

    (J_M(z))_i=E_i((E_M(∂_M z))_i).                         (12)

The tuple in (12) belongs to ker G_O because E_M(∂_M z) belongs to ker F_M
and G_O C_M=F_M. Its sign and coordinates are inherited from the chosen ∂_M
and the actual local bridges, without renormalizing either one. The inverse
of J_M sends y∈ker G_O first to the tuple (E_i⁻¹(y_i))_i in ker F_M and
then to K_M⁻¹ of that element. Indeed, composing in either order cancels first
one of the inverse pairs Θ_M,Θ_M⁻¹ and then K_M,K_M⁻¹. This also describes
J_M⁻¹(y) as the unique z for which E_M(∂_M z)=(E_i⁻¹(y_i))_i.

Only the previously reviewed native connecting/kernel statement and the local
bridge are used in this normalization corollary. No old global degree-six
equivalence, old ambient exact sequence or sphere recognition is an input.
The conclusion stops at ker G_O, with all filling indices still in their
original order. No cusp/elliptic grouping, column elimination, isomorphism
with the integers or generator selection is asserted. ∎

## Source provenance and status appendix

The scope is CENTER_NATIVE_KERNEL_COORDINATES_TEXTBOOK_PLAN.md. The full reviewed
bridge proof CENTER_NATIVE_OVERLAP_BRIDGE_TEXTBOOK.md has canonical SHA256
d07d0bbccaf4667a9f940bfefe32374b163525d965d4f7d4bad18e66a8b21772.
CENTER_REDUCTION_PASS24.md records its green implementation. The four outputs in
W4W1/CenterChargedAssembly.lean are zeroLocalOverlapHomeomorph,
zeroLocalOverlap_filling_square, zeroLocalOverlap_regular_square and
zeroLocalOverlap_homology_squares. The latter's first component is exactly (8),
with the homology equivalence induced by the same bridge. Native T_i is
W4W1.CenterChargedAssembly.LocalOverlap 0 i; its regular map is
localOverlapToRegularPiece 0 i. Old W_i is
SpecialPeriods.Threefold.RegularOverlap i, an old ambient intersection.

Bounded read-only source inspection identifies the exact G_O in (9) as
ThreefoldHomology.starOverlapToRegularHomologyMap 5 in
Hopf/Proof/LCP/BoundaryTopology.lean:18247 onward. Its domain
ThreefoldHomology.StarOverlapHomology 5 is the product of H₅ of the old
RegularOverlap spaces over SpecialPeriods.Threefold.Puncture. Its forward
value is literally the sum of singularHomologyMap (overlapToRegularFamily i) 5
applied to the i-th coordinate; its codomain is H₅ of SpecialRegularFamily,
the shared regular piece. This is the regular-sum kernel appearing in the
later old source, but none of that source's old ambient connecting or H6
equivalences is used here.

CENTER_NATIVE_CONNECTING_KERNEL_TEXTBOOK.md, canonical SHA256
eef7807270c997459c0cd980208938263458cc90971cf8d79511d797560e7281, supplies
the already reviewed mathematics of (11). Its general theorem is green in
Pass26 as CoverLocalContributions.connectingRegularKernelEquiv and its apply
formula. The thin native specialization is still in its independent K-C
alignment workflow at this draft's writing. Accordingly (12) is an ordinary
normalization corollary; no green composed native declaration is claimed.
CENTER_NATIVE_H6_SEAM_MAP.md was read as historical provenance, with the
completed bridge/general connecting work distinguished from its earlier gaps.

This draft does not change the K-C interface or its dependencies. Only ordinary
proof prose and bounded source-provenance inspection were performed. No
decomposition, placement, typed ledger, probes, builds, production change,
commit or child agent. Independent ordinary review is complete without corrections.
