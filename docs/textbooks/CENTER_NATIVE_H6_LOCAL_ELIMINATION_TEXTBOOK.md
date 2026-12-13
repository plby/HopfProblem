# Eliminating the local attachment kernel in fixed coordinates

Canonical ordinary mathematical proof, 2026-09-19. Independent GO without
corrections in CENTER_NATIVE_H6_LOCAL_ELIMINATION_REVIEW.md against draft SHA256
ffbc75683a5abc7609616bc263b5b2ade6cf8a6f6e1203d8db6bebb4f4381c9d.
Canonicalization changes header/footer status only; the mathematics is unchanged.
This proof composes established local geometric receipts with reviewed general
algebra. It does not replace an existing endpoint receipt or compare generators.

## Fixed spaces, maps and local geometric inputs

All homology groups below are singular homology with integer coefficients;
all maps between these groups are integer-linear. Let R₀ be the shared regular
piece. There are three filling indices, denoted c, 3 and 4: the cusp and the
two elliptic fillings. Let W_c,W_3,W_4 be their old local overlaps, and let
a_i:W_i→R₀ be the actual local regular-coordinate maps. Each W_i is the
intersection of regular and filling patches in the original glued space.
It is not defined to be a native transition-source subtype. This retained
local geometry is part of the input, not a conclusion of the present argument.

Put

    A=H₅(W_c),   B₃=H₅(W_3),   B₄=H₅(W_4),   D=H₅(R₀),
    B=B₃×B₄,     X=∏_{i∈{c,3,4}} H₅(W_i).

Write f=(a_c)_*:A→D and g_j=(a_j)_*:B_j→D for j=3,4.
The actual regular attachment sum is

    G:X→D,       G(x)=f(x_c)+g₃(x_3)+g₄(x_4).               (1)

Finite sums in the abelian group D do not depend on the enumeration, but the
labels c,3,4 and their eventual coordinate order will remain fixed.

We use the following established LOCAL geometric homology receipts, including
their specified maps, not merely isomorphism types:

    κ_c:A≃ℤ,          κ₃:B₃≃ℤ,          κ₄:B₄≃ℤ,
    ρ:D≃ℤ×ℤ,                                                (2)

and, for every u∈B₃ and v∈B₄,

    ρ(g₃(u))=(κ₃(u),0),       ρ(g₄(v))=(0,κ₄(v)).            (3)

The κ_i are the fixed overlap coordinates obtained by passing from the local
overlap to its boundary mapping-torus model, applying that model's degree-five
Wang boundary, and then the fixed top degree-four torus coordinate.
The regular coordinate ρ is the established ordered pair of degree-four
torus coordinates furnished by the regular-family homology calculation.
Equations (3) are statements about the actual overlap-to-regular maps in
these same coordinates. They include their signs and ordering.

These local receipts are used as established facts. Their torus, mapping-torus
and regular-family geometric proofs are not reopened here. In particular we
do not infer (3) from the ranks of the groups in (2). No formula for ρ(f(a))
is assumed or needed: the cusp column will remain the actual map f.

We will prove a specified isomorphism

    L:ker G≃ℤ,                 L(x)=κ_c(x_c),                (4)

and give its full inverse. We will then compose it with the reviewed native
connecting/kernel-coordinate isomorphism and obtain its exact normalization.

## Coordinate grouping and its restriction to the kernel

Define the grouping map S:X→A×B by

    S(x)=(x_c,(x_3,x_4)).

Its inverse T:A×B→X assigns cusp coordinate a, third coordinate b₃ and fourth
coordinate b₄ to T(a,(b₃,b₄)). Thus S(T(a,b))=(a,b) by both coordinate
identities, and T(S(x))=x because all three labeled coordinates agree.
S and T preserve sums and integer multiples coordinate by coordinate.
They are therefore mutually inverse integer-linear maps.

Define the actual elliptic column e:B→D and the grouped attachment H:A×B→D by

    e(b₃,b₄)=g₃(b₃)+g₄(b₄),        H=G∘T.

Both are linear: each summand is linear, finite addition in D preserves
addition and integer scaling, and T is linear. Substituting the three values
of T into (1) and associating the sum gives the actual map identity

    H(a,b)=f(a)+e(b).                                        (5)

This is equality of the displayed functions, not a replacement of H by a
different map with the same rank. In particular H(S(x))=G(x) for every x.

For x∈ker G, the last equality implies S(x)∈ker H. For (a,b)∈ker H,
the definition H=G∘T implies T(a,b)∈ker G. Restrict S and T accordingly.
Their linearity survives restriction because kernels have the operations
inherited from their ambient modules. Their two inverse identities remain
true in the kernels, since elements of a kernel are equal when their
underlying ambient elements are equal. We obtain an isomorphism

    S_K:ker G≃ker H

whose underlying forward value is S(x) and inverse value is T(a,b).
No homology of either ambient glued space has entered this grouping.

## The actual elliptic column is invertible

Define the fixed coordinate isomorphism λ:B→ℤ×ℤ by

    λ(b₃,b₄)=(κ₃(b₃),κ₄(b₄)).

Its inverse sends (r,s) to (κ₃⁻¹(r),κ₄⁻¹(s)). The two inverse identities
follow separately in each coordinate from (2). Linearity follows from that
of κ₃,κ₄ and their inverses. Thus λ is indeed a linear isomorphism.

By linearity of ρ and the two ACTUAL map equations (3), for b=(b₃,b₄) we have

    ρ(e(b))
      =ρ(g₃(b₃))+ρ(g₄(b₄))
      =(κ₃(b₃),0)+(0,κ₄(b₄))
      =(κ₃(b₃),κ₄(b₄))
      =λ(b).                                                (6)

Applying ρ⁻¹ proves e=ρ⁻¹∘λ as functions. Since both factors on the right
are isomorphisms, the actual map e is a linear isomorphism. Its inverse is

    e⁻¹(d)=λ⁻¹(ρ(d))
          =(κ₃⁻¹((ρ(d))₁), κ₄⁻¹((ρ(d))₂)).                 (7)

For clarity, (6) verifies both inverse laws directly. First,
e(λ⁻¹(ρ(d)))=ρ⁻¹(λ(λ⁻¹(ρ(d))))=d. Second,
λ⁻¹(ρ(e(b)))=λ⁻¹(λ(b))=b. Thus no abstract choice of an isomorphism B≃D
is being substituted for the attachment column. The inverse in (7) is fixed
by the same local geometric coordinates as (3).

## Kernel projection and the fixed integer coordinate

Apply the reviewed general invertible-column theorem to (5), with the actual
isomorphism e just proved. It states that first projection gives

    P:ker H≃A,               P(a,b)=a,
    P⁻¹(a)=(a,-e⁻¹(f(a))).                                  (8)

Here the inverse pair is regarded in ker H. Its membership follows explicitly
from linearity of e:

    H(a,-e⁻¹(f(a)))=f(a)+e(-e⁻¹(f(a)))
                   =f(a)-f(a)=0.

Conversely, if (a,b)∈ker H, equation (5) gives e(b)=-f(a).
Applying e⁻¹ and using preservation of negatives forces

    b=-e⁻¹(f(a)).                                            (9)

Consequently (8) has both inverse laws: projection of the displayed inverse is
a, and applying that inverse to the first coordinate of a kernel element
recovers its second coordinate by (9). These maps are linear. Projection
is linear for inherited product operations, and the inverse is linear because
f,e⁻¹ and negation are additive and commute with integer multiples.
Thus all hypotheses and the concrete normalization of the reviewed theorem
are verified, including the minus sign.

Now define

    L=κ_c∘P∘S_K:ker G→ℤ.

It is a composition of linear isomorphisms, so is a linear isomorphism.
Grouping then first projection extracts exactly x_c; hence its forward
formula is precisely (4). To specify the inverse at m∈ℤ, put

    a_m=κ_c⁻¹(m),       b_m=-e⁻¹(f(a_m)),
    t_m=T(a_m,b_m).                                         (10)

The already checked membership of (a_m,b_m) in ker H implies t_m∈ker G.
Thus

    L⁻¹(m)=t_m, regarded in ker G.                           (11)

Its individual coordinates, using (7) and componentwise negation, are

    (t_m)_c=a_m,
    (t_m)_3=-κ₃⁻¹((ρ(f(a_m)))₁),
    (t_m)_4=-κ₄⁻¹((ρ(f(a_m)))₂).                            (12)

For m, evaluating L on t_m gives κ_c(a_m)=m. For x∈ker G, set
a=x_c. Grouping puts (a,(x_3,x_4)) in ker H, so (9) determines the elliptic
pair as -e⁻¹(f(a)). Also κ_c⁻¹(L(x))=a. Equations (10)–(12) therefore
recover every coordinate of x, proving L⁻¹(L(x))=x without any sign ambiguity.
This proves the full local kernel-to-integer conclusion.

The argument only uses the supplied maps, inverses and their equations.
The grouping and invertible-column algebra are general reusable mathematics;
the particular spaces, coordinates and geometric equations (2)–(3) constitute
the construction-specific substitution.

## Composition with the native connecting normalization

Let M be the native zero-framing glued space. For each i∈{c,3,4}, let T_i
be its actual transition source in the shared filling piece, and let
q_i:T_i→W_i be the established local zero-framing bridge. Its induced homology
isomorphism will be denoted E_i:H₅(T_i)≃H₅(W_i). This notation distinguishes
the bridge q_i from the elliptic column e. Each W_i remains an old ambient
intersection, not a definitionally identical copy of T_i.

Let U_M be the native regular lifted patch and V_M the union of its filling
lifted patches. Fix the actual native-cover Mayer–Vietoris connecting map

    ∂_M:H₆(M)→H₅(U_M∩V_M)

and the reviewed native overlap-coordinate isomorphism

    E_M:H₅(U_M∩V_M)≃∏_i H₅(T_i).

The reviewed native connecting/kernel argument, followed by the reviewed local
kernel-coordinate comparison, gives the specific linear isomorphism

    J_M:H₆(M)≃ker G,
    (J_M(z))_i=E_i((E_M(∂_M z))_i).                         (13)

Its construction uses native exactness, shared-piece vanishings and the local
bridge map equations; it does not transport an old ambient degree-six group.
We use this already proved ordinary mathematical statement with its exact
forward and inverse normalization.

Define the composite

    N=L∘J_M:H₆(M)→ℤ.

It is an isomorphism as a composite of the two specified isomorphisms.
Combining (4) and (13) yields the promised forward formula

    N(z)=κ_c(E_c((E_M(∂_M z))_c)).                           (14)

Thus the integer coordinate is the fixed cusp overlap coordinate of the
cusp component of the actual bridged native connecting class. There is no
extra negation or rescaling in (14). The negative sign in the elliptic inverse
is exactly the cancellation sign forced by (5), not a new choice of sign for
the native connecting map or the cusp coordinate.

For m∈ℤ take the tuple t_m from (10)–(12), with its established kernel
membership, and define

    N⁻¹(m)=J_M⁻¹(t_m).                                      (15)

Then N(N⁻¹(m))=L(t_m)=m. Conversely, for z∈H₆(M), the element J_M(z)
lies in ker G and is recovered by L⁻¹(L(J_M(z))). Applying J_M⁻¹ gives
N⁻¹(N(z))=z. This verifies the inverse on both sides.

There is also a precise native-source description of (15). The reviewed inverse
normalization for J_M says that z_m=N⁻¹(m) is the unique class such that

    (E_M(∂_M z_m))_c=E_c⁻¹(a_m),
    (E_M(∂_M z_m))_3=E_3⁻¹((t_m)_3),
    (E_M(∂_M z_m))_4=E_4⁻¹((t_m)_4).                       (16)

Indeed J_M(z_m)=t_m and (13) imply these identities by applying E_i⁻¹.
Conversely (16) gives all coordinates in (13), hence J_M(z)=t_m and
z=J_M⁻¹(t_m). The tuple on the right of (16) lies in the native attachment
kernel by the reviewed bridge-induced kernel equivalence, so existence is
not being inferred merely from arbitrary values of a connecting map.

Equations (14)–(16) complete the ordinary composition theorem. They do not
claim agreement with any separately transported ambient generator or an
existing endpoint's chosen degree-six equivalence. Such a comparison would
require a separate normalization argument. No old global degree-six
equivalence, global space comparison or recognition theorem was an input. ∎

## Source provenance, retained inputs and formalization status

Ground ~/hopf, center-solution,
137e3816643fcb466921f25375bf0ab8b9892466 (Pass27 FINAL GO).
This appendix identifies inputs; it is not a decomposition or typed ledger.

The actual G is ThreefoldHomology.starOverlapToRegularHomologyMap 5 in
Hopf/Proof/LCP/BoundaryTopology.lean:18247. Its domain is StarOverlapHomology 5
and its forward function is the sum of the actual overlapToRegularFamily
homology maps. The labels c,3,4 correspond to Option.none,
Option.some Elliptic.Kind.three, Option.some Elliptic.Kind.four.

Bounded suppliers read in Hopf/Proof/LCP/IntegralHomology.lean:
- groupedOverlapFifthEquiv at22115 groups cusp and EllipticOverlapFifth using
  piOptionEquivProd; the latter family has precisely the .three/.four factors.
  groupedAttachmentFifth at22153 is the actual G composed with inverse grouping.
  groupedAttachmentFifth_apply at22164 proves (5). groupedAttachmentKernelEquiv
  at22179 restricts exactly this grouping; its kernel/inverse bodies do not
  consume any homologySix conclusion.
- boundaryFifthEquiv at22275 is H5ToH4WangEquiv followed by
  PeriodTorusHigherHomology.realTorusH4Equiv. Its local monodromy hypothesis is
  boundaryMonodromy_four_identity, inspected immediately upstream.
  overlapFifthEquiv at22289 composes overlapHomologyEquiv i 5 with that boundary
  coordinate. At i=Option.none it supplies the fixed κ_c used above.
- regularFifthEquiv at22302 is PeriodFamily.Homology.familyH5ProductEquiv for
  the shared regular family, with its ordered source-kernel/top-torus
  coordinate formula at22310. ellipticFifthCoordinates at22327 gives λ and
  its explicit inverse in the stated .three/.four order.
- overlapThree_fifth_column and overlapFour_fifth_column at22386/22403
  provide exactly (3). Their bodies apply the local
  ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap_retraction to the
  corresponding boundaryThree/four_fifth_column receipt. Those boundary
  receipts use the established local period-family sourceKernelProjection
  equations and the same fixed top-torus coordinate. No ambient H6 is used.
- ellipticAttachmentFifth_coordinates at22419 proves (6);
  ellipticAttachmentFifthEquiv and its toLinearMap equation at22437–22448
  identify the ACTUAL column, not just a group isomorphism.
  groupedAttachmentFifth_columnIso at22493 is the same (5) with that actual
  equivalence. No old homologySix* result was taken as an input.

Canonical reviewed ordinary sources:
- CENTER_NATIVE_KERNEL_COORDINATES_TEXTBOOK.md SHA256
  c07dd006bb97d9da304018d3f8add5d8cd4966841dfefe18128458ef9ae5ca54,
  independent GO in its REVIEW, provides J_M and (13). Its KC-L/KC-N mapping
  is not a claim of green implementations; they are not green at this writing.
- CENTER_COLUMN_KERNEL_TEXTBOOK.md SHA256
  fde21ccd3d0e91338c6bc9ffc0a28dd2b355c620a6048772e681e59eb78f0d5a,
  independent GO in its REVIEW, provides the general theorem (8).
  Its proposed Lib extraction is only queued DRAFT alignment, not green.
  The older general supplier remains in IntegralHomology, but this proof cites
  its reviewed mathematics, not a nonexistent completed library extraction.
- Pass27 provides green nativeZeroConnectingRegularKernelEquiv and _apply,
  hence the native source-kernel stage of J_M. Pass24 provides the actual
  local bridges and their regular homology squares. Neither result alone
  asserts the full composed equivalence N.
- CENTER_NATIVE_H6_SEAM_MAP.md was used only as historical provenance. Its
  older missing-interface statuses are superseded by the identified passes.

The required normalized local coordinate/column inputs were found in the
bounded source inspection; no missing mathematical input was replaced by a
new desired hypothesis. Full local torus/Wang/period-family proofs remain
established inputs, not reconstructed here. Old local overlap and regular
geometry is intentionally retained. There is no endpoint rewrite, generator
agreement, dependency-cut or complex-structure assertion.

Only this ordinary proof and bounded source inspection were performed.
No decomposition, exact signatures, interface probes, builds, production
edits, commits or children. Separate ordinary review is complete without corrections.
Additive placement is recorded separately; later formal work requires its own gates.
