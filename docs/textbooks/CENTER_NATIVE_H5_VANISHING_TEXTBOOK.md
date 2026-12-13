# Vanishing of the fixed native fifth-homology Wang coordinate

Canonical ordinary mathematical proof, 2026-09-19.
Independent ordinary GO without corrections: CENTER_NATIVE_H5_VANISHING_REVIEW.md,
against reviewed draft c3bb976946227140e6bb163f90b3077d2624940f779ce42c9419d7a73e758ac8.
Status-only canonicalization conserves the complete mathematical body.
All homology has integer coefficients. This continues the reviewed native
detection proof with exactly its tuple, local bridges and scalar coordinate.
It proves that scalar zero for every native class, then applies detection
to prove native H5 vanishing. It is not a claim of a landed formal theorem
or an implemented endpoint replacement.

## Conserved native data and the boundary-model equations

Let M be the native zero-framing center, with its fixed cover by a regular
patch U and disjoint filling patches V_c,V_3,V_4. Write V for their union.
As in the reviewed detection proof, R is the shared regular piece, P_i the
shared filling piece, T_i the native transition-source overlap, and W_i the
old LOCAL overlap. The index c denotes the cusp; 3 and 4 denote the two
elliptic pieces. None of the W_i is identified with the native global M.

Retain the actual signed-cover connecting map and overlap coordinates

    δ:H_5(M)→H_4(U∩V),       E:H_4(U∩V)→∏_i H_4(T_i).

For each i retain the same specific local bridge and overlap-to-boundary
identification on homology

    J_i:H_4(T_i)→H_4(W_i),       L_i:H_4(W_i)→H_4(B_i),

where B_i is the fixed mapping-torus boundary model with fiber the fixed
real four-torus T⁴. Both are isomorphisms. Their directions are important:
native transition source to old LOCAL overlap, then overlap to boundary
model. The bridge J_i is the SAME one intertwining both regular and filling
attachments in the detection proof.

For a∈H_5(M), keep the definitions

    z_i(a)=(E(δa))_i,       t_i(a)=J_i(z_i(a)),
    y_i(a)=L_i(t_i(a)).                                    (1)

The symbol y is only a name for the boundary-model image of the existing
native tuple, not a newly normalized tuple. Let

    w_i:H_4(B_i)→H_3(T⁴),       C:H_3(T⁴)→ℤ^{\{0,1,2,3\}}

be the same actual Wang maps and fixed ordered coordinate isomorphism as
before. Write e_3(m) for the vector whose fourth coordinate, indexed 3,
is m and whose other coordinates are zero. This coordinate index is not
the elliptic-patch label. The scalar is exactly

    k(a)=C(w_c(y_c(a)))_3.                                 (2)

For the rest of the proof fix an arbitrary a and abbreviate k=k(a) and
y_i=y_i(a). No assumption that k is zero is made.

Let G_i:H_4(B_i)→H_4(R) and D_i:H_4(B_i)→H_4(P_i) be the actual
boundary-to-regular and boundary-to-filling maps. With g_i:W_i→R and
b_i:W_i→P_i the fixed old-local coordinate attachments, their compatibility
with the chosen L_i is

    G_i L_i=(g_i)_*,             D_i L_i=(b_i)_*.           (3)

The preceding native detection argument, BEFORE imposing k(a)=0, proves
zero regular sum and zero filling attachment for t, and the common Wang
coordinate formula. Consequently the present tuple satisfies

    Σ_i G_i(y_i)=0,             D_i(y_i)=0 for every i,
    C(w_i(y_i))=e_3(k) for every i.                         (4)

For completeness, the first equation follows by replacing each G_i L_i
using (3) in the already-proved regular sum of t; the second follows by
the filling equality in (3). The third is the local common-Wang theorem
applied to that same zero-regular-sum tuple t, with its scalar identified
by (2). The earlier filling zeros came from the NEGATIVE filling component
of the native signed Mayer–Vietoris map: its value was zero, so its additive
inverse was zero. No filling H4 group is assumed trivial here.

We also retain the reviewed detection theorem

    k(a)=0 implies a=0.                                    (5)

Its proof uses the independently reviewed native connecting injectivity.
Neither (5) nor injectivity was proved from the scalar vanishing to be
established below. Equations (4) do not require (5).

## Fixed local reference classes and their signs

We list explicitly the established LOCAL geometric inputs needed beyond
(4). These concern the fixed torus, mapping-torus boundaries, fillings and
regular piece, not any old ambient H5 class.

In the cusp boundary B_c let q_c be the specified gamma-zero boundary
class: the image of the fixed fundamental degree-four class of its local
gamma-zero boundary under its fixed map into B_c. In each elliptic boundary
B_j, j=3,4, let σ_j be the fixed unit cap-section class: the cap-section
map applied to the inverse image of 1 under the chosen degree-four integer
coordinate of the central elliptic surface. Thus these are the already
specified local classes, not arbitrary classes with the same ranks.

Their fixed Wang normalizations and regular relation are

    C(w_c(q_c))=e_3(1),
    C(w_j(σ_j))=−e_3(1)      (j=3,4),
    G_c(q_c)=G_3(σ_3)+G_4(σ_4).                           (6)

The final equation is a local relation in the SHARED regular H4 group.
It does not come from asserting that an old ambient class vanishes.
The geometric proofs of these given local receipts are retained background.

Define the actual reference tuple

    ρ_c=q_c,                ρ_3=−σ_3,      ρ_4=−σ_4.       (7)

The negative signs in (7) are part of the fixed definition. By linearity,
the first two equalities of (6) give

    C(w_i(ρ_i))=e_3(1) for every i.                        (8)

Indeed, for an elliptic index the two negatives cancel:
C(w_j(−σ_j))=−C(w_j(σ_j))=−(−e_3(1))=e_3(1).
Similarly the regular relation in (6) gives

    Σ_i G_i(ρ_i)
      =G_c(q_c)−G_3(σ_3)−G_4(σ_4)=0.                    (9)

These are actual equalities for the reference tuple we will subtract.

## Fiber maps and the local cap-coordinate receipts

Put F=H_4(T⁴), and retain its fixed top-degree integer coordinate isomorphism

    τ:F→ℤ.

This is the established ordered torus coordinate, not a new choice of
generator. Let j_i:F→H_4(B_i) denote the actual fiber homomorphism for the
specified local monodromy. Wang exactness at the mapping torus states

    image(j_i)=kernel(w_i).                                (10)

In particular the degree-four fiber map precedes the Wang boundary to
degree three. Equation (10) does not assert j_i injective or its image
all of H_4(B_i).

For the cusp let S_c:F→H_4(P_c) be its actual fiber-to-filling map. The
established cusp calculation gives a specified isomorphism S_c and

    D_c j_c=S_c.                                          (11)

Thus the inverse S_c⁻¹ is available. Define once, independently of a,
the fixed integer

    d=τ(S_c⁻¹(D_c(q_c))).                                 (12)

We will not need to compute d. No assertion that the cusp reference has
zero cap is required by the following proof.

For each elliptic index j, let χ_j:H_4(P_j)→ℤ be the fixed composite of
the filling-to-central-surface homology equivalence and that surface's
degree-four integer coordinate. Set c_j=χ_j D_j. The local cap-section
and fiber calculations give, for EVERY b∈F,

    c_j(σ_j)=1,
    c_j(j_j(b))=m_j γ(ν_j) τ(b).                          (13)

Here m_j is the specified elliptic order, ν_j the specified lattice twist,
and γ takes its first lattice coordinate. Their actual values are

    m_3=3,       ν_3=(1,2,−4,0),       γ(ν_3)=1,
    m_4=4,       ν_4=−(1,3,−3,0),      γ(ν_4)=−1.          (14)

In particular the second coefficient is −4, not +4. These signs are
properties of the fixed twist and coordinate conventions. They are not
chosen to obtain the later integer contradiction. From (7) and (13),

    c_j(ρ_j)=−1.                                         (15)

Finally there is a SINGLE actual normalized regular fiber map

    I:F→H_4(R)

which is injective, and all three boundary-to-regular fiber maps agree
with it in the chosen normalization:

    G_i j_i=I for every i.                                (16)

This is equality of the actual maps, with no independent sign or transport
left to insert at different indices. Injectivity is an established local
regular-family receipt: its degree-four fiber kernel is the range of the
degree-four source-difference map, which is zero. We retain that result,
not a rank comparison or an assertion about ambient H5.

## Subtract the reference and obtain actual fiber corrections

For each index define the difference class

    x_i=y_i−kρ_i ∈ H_4(B_i),                              (17)

where juxtaposition of an integer and a homology class means integer
scalar multiplication. Applying the fixed Wang coordinates, using (4),
(8), and integer-linearity, gives

    C(w_i(x_i))
      =C(w_i(y_i))−k C(w_i(ρ_i))
      =e_3(k)−k e_3(1)=0.                                (18)

The last equality is coordinatewise: at coordinate 3 its value is k−k·1=0;
at each other coordinate it is 0−k·0=0. Since C is an isomorphism and
C(0)=0, equation (18) implies w_i(x_i)=0. By (10), there exists b_i∈F
such that

    j_i(b_i)=x_i=y_i−kρ_i.                                (19)

Choose such an element for each of the three indices. This is a finite
collection of ordinary existential choices; no canonical splitting of Wang
exactness or uniqueness of b_i is asserted. Every subsequent equation
holds for ANY choices satisfying (19), so the conclusion is independent
of the choices.

Write their fixed integer coordinates as

    u=τ(b_3),           v=τ(b_4),           q=τ(b_c).      (20)

We now derive three equations for these particular integers, rather than
applying arithmetic to unrelated coordinates.

## Cusp cap equation

Apply D_c to (19) for the cusp. By (4), (7) and (11),

    S_c(b_c)=D_c(j_c(b_c))
      =D_c(y_c)−kD_c(ρ_c)
      =0−kD_c(q_c)=−kD_c(q_c).                            (21)

Apply the inverse isomorphism S_c⁻¹ to this equality. It is integer-linear,
so it takes the right side to −k S_c⁻¹(D_c(q_c)); on the left its inverse
identity gives b_c. Applying τ and using (12) then yields

    q=τ(b_c)=−k τ(S_c⁻¹(D_c(q_c)))=−kd.                  (22)

This uses the actual cusp fiber-to-filling isomorphism. It does not assert
that all cusp filling classes vanish, nor does it require d=0.

## Elliptic cap equations and their coefficient conversion

Apply c_j to (19) at an elliptic index. Because D_j(y_j)=0 by (4) and
χ_j preserves zero, c_j(y_j)=0. Equations (13) and (15) therefore give

    m_j γ(ν_j) τ(b_j)
      =c_j(j_j(b_j))
      =c_j(y_j)−k c_j(ρ_j)
      =0−k(−1)=k.                                        (23)

At index 3, (14) identifies the left side as 3·1·u. At index 4 it identifies
it as 4·(−1)·v. Thus the two equations are precisely

    3u=k,                    −4v=k.                      (24)

Notice the two logically distinct sources of signs: reference subtraction
uses ρ_j=−σ_j, giving c_j(ρ_j)=−1 and hence a positive k on the right;
the fixed twist at index 4 gives the negative coefficient on the left.
No sign is inferred from a rank or discarded because a cap value is zero.

## The regular sum forces the fiber corrections to sum to zero

By (16), additivity of I and the three decomposition equations (19),

    I(b_c+b_3+b_4)
      =Σ_i I(b_i)
      =Σ_i G_i(j_i(b_i))
      =Σ_i G_i(y_i−kρ_i)
      =Σ_i G_i(y_i)−k Σ_i G_i(ρ_i)
      =0−k·0=0.                                         (25)

The penultimate equality uses linearity of each G_i and distribution of
the finite sum over subtraction and the common integer scalar k. The last
uses (4) and (9). All terms lie in the same actual H4(R), because (16)
identifies each fiber map with the same normalized I.

Since I is injective and I(0)=0, (25) implies

    b_c+b_3+b_4=0 in F.                                  (26)

This is exactly where the actual shared fiber-map injectivity is needed.
It cannot be replaced by a numerical rank equality. Apply the additive
coordinate τ to (26) and use (20):

    q+u+v=0.

Substituting q=−kd from (22) gives −kd+u+v=0. Add kd to both sides and
use commutativity of integer multiplication to obtain

    u+v=kd=dk.                                          (27)

Thus (24) and (27) are equations of the same k and the coordinates of the
same corrections of the actual native tuple.

## The reusable integer argument

For arbitrary integers k,u,v,d, suppose 3u=k, −4v=k and u+v=dk. Multiplying
the first equation by 4 gives 12u=4k. Multiplying the second by −3 gives
12v=−3k. Adding them yields

    12(u+v)=4k−3k=k.

On the other hand u+v=dk implies 12(u+v)=12dk. Comparing gives 12dk=k,
so after subtracting k and factoring,

    (12d−1)k=0.                                         (28)

The integer 12d−1 is not zero. Indeed, if d≤0 then 12d−1≤−1. If d>0,
integrality gives d≥1 and hence 12d−1≥11. These cases cover every integer
d, and in neither case can 12d−1 be zero. The integers have no zero
divisors, so (28) forces k=0. This proof works for every integer d and
requires no division, coprimality choice or computation of d.

Apply this argument to the actual integers (12) and (20), whose hypotheses
were proved in (24) and (27). We obtain k(a)=0 for the arbitrary native
class a fixed at the start. Therefore

    k(a)=0 for every a∈H_5(M).                            (29)

## Native fifth-homology vanishing

The reviewed detection theorem (5), applied to (29), now gives a=0 for
every a∈H_5(M). Hence H_5(M) is the zero group: any two classes equal its
zero element and therefore equal one another. This is the desired native
degree-five vanishing. ∎

There is no circularity. Native connecting injectivity was proved from the
degree-five local regular surjectivity and filling-H5 vanishing. The earlier
detection proof used that injectivity and local cap/Wang detectors, without
assuming k vanishes. The present scalar argument uses only (4) and the
explicit local reference/fiber receipts, not detection, until the final
application (5). No old ambient fifth-homology vanishing is used at any stage.

## Reusable mathematics, bounded provenance and status

The exactness argument producing corrections of a zero-Wang class, finite
linear-sum manipulations and integer argument (28) are FREE mathematics.
In particular the integer implication for arbitrary k,u,v,d is generic
despite its existing project-owned provenance. Later formal work must treat
that as reusable mathematics, not copy additional generic arithmetic into
project code. This draft grants no extraction or interface authority.
The actual reference classes, cap coefficients, cusp isomorphism, common
regular fiber map and native substitution are CHARGED geometric inputs.

Read-only source ground is hopf center-solution
988ae7b7546b591236bf7ead8ca650e8d4d0415e. Concurrent Pass32 affects only
two general cover lemmas and audit pairs, not these local inputs. Its jobs
and production work were left alone. Canonical preceding detection source:
CENTER_NATIVE_H5_DETECTION_TEXTBOOK.md, SHA256
42064eb0e964af411c10bad5b07f339759697e4133950c55ed41e1a341e3f4ab;
independent ordinary GO and accepted additive mapping are existing inputs.
Neither native connecting injectivity nor detection is asserted to have
landed formally merely because its ordinary proof is reviewed.

Bounded directly needed source types/bodies were read:

- IntegralHomology.FifthDegree.fifthReferenceBoundary and its Wang and
  regular-sum normalizations, around 22770–22797 and 22934–22953, are LOCAL
  tuples/identities with no old ambient input. Its cusp entry is the actual
  CuspBoundaryGammaZero.nativeClass; elliptic entries are negative
  EllipticCapProduct.unitCapSectionClass values.
- CuspBoundaryGammaZero.nativeClass/nativeClass_wang_coordinates around
  20960–20978, and EllipticCapProduct.unitCapSectionClass, its filling and
  Wang results around 7643–7670, supply the precise class and sign data.
- FourthRelation.nativeClass_regular_eq_capSections at 21837 states the
  actual shared regular relation. Its direct body uses already-established
  local range/injectivity and coordinate facts; no ambient H5 input.
- CuspFibreFourEquiv and cuspCap_four_fibre at 22593–22607 supply S_c
  and (11), already checked in the detection review. The fixed local
  FifthDegree.cuspResidualCoefficient definition is exactly (12); its value
  is not computed or needed here.
- EllipticTopFibre.boundaryFilling_fibre_h4_coordinates at 19070 supplies
  (13) for an arbitrary torus H4 class, using the actual cap/retraction/
  surface coordinate. FiniteCore:299–306 defines ε, ε′ and γ; LocalModels:
  5217–5228 gives orders 3,4 and twists ε,−ε′. These yield (14), not guesses.
- normalizedFamilyFibreHomologyFour_injective at 14832 and its adjacent
  kernel proof supply the injection of the actual normalized regular fiber
  map. boundaryRegularHomologyMap_common_fibre_apply at 15506 supplies its
  equality with all three local composites, in every degree.
- BoundaryTopology.boundaryRegularHomologyMap_retraction at 1116 and
  boundaryFillingHomologyMap_retraction at 1128 supply exactly (3).
- Lib/Topology/MappingTorus/HomologyCover.lean:663,
  MappingTorusHomology.wang_exact_at_mappingTorus, has range of the fiber
  map in degree n+1 equal to kernel of Wang in degree n; n=3 gives (10).
- FifthDegree.signed_residual_coordinate_zero at 22041 is generic FREE
  integer arithmetic. Its argument is fully expanded above rather than
  used to bypass the derivation of its three hypotheses.

The old ambient nativeFifthBoundary, exists_fifth_boundary_fibres,
cusp/ellipticFibre_coordinate_of_decomposition, fifth_boundary_fibres_sum_zero,
fifthWangCoordinate_vanishes and homologyFive_eq_zero were inspected ONLY
as provenance for the sequence of local operations. Their ambient domains
are not changed or applied to a native class. Every replacement equation
above is instead derived directly for y_i=L_i(J_i((E(δa))_i)).

No old ambient H5/H6, global zeroComparison, native H6, sphere map or finished
recognition is an input. Shared local torus/Wang/filling/regular geometry is
honestly retained. No missing local mathematical premise was found in this
bounded seam, and no total old-proof removal or endpoint cut is claimed.
Independent ordinary review is complete without mathematical corrections.
The unchanged reviewed draft is archived; additive placement is recorded in
CENTER_NATIVE_H5_VANISHING_DECOMPOSITION.md. No prior canonical proof,
production source or live writer artifact was changed. No target signature,
constructor/probe, compiler/build/closure, child, commit, /tmp, installation/
cache change or external send was performed in canonicalization.
