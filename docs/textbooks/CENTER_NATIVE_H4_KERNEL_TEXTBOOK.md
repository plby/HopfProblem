# Native fourth homology and the actual signed local boundary kernel

2026-09-19. CANONICAL — independent ordinary review GO; no corrections.
All homology groups have integer coefficients. The endpoint is the specified
isomorphism from native fourth homology to the kernel of the signed LOCAL
degree-three attachment map. The intermediate kernel of the actual native
left map is also identified. No vanishing conclusion is asserted.

## Actual cover, coordinates and signs

Let M be the zero-framing native center, covered by its regular open patch U
and three pairwise-disjoint open filling patches V_i, indexed by i=c,3,4.
Write V for their union. Thus U∪V=M. Let R and P_i be the shared regular and
filling pieces, and T_i the native transition-source overlaps. Fix the actual
charts r:R→U, p_i:P_i→V_i and a_i:T_i→U∩V_i, all homeomorphisms. The native
attachment maps α_i:T_i→R and β_i:T_i→P_i satisfy the two chart squares with
the inclusions of U∩V_i into U and V_i.

For n=3,4 put

    A_n=H_n(R),  B_n=∏_i H_n(P_i),  Z_n=∏_i H_n(T_i).

Define f_n:Z_n→A_n and g_n:Z_n→B_n by

    f_n(z)=Σ_i(α_i)_*z_i,       g_n(z)=((β_i)_*z_i)_i.

These are homomorphisms. Their signed pair is

    S_n(z)=(f_n(z),−g_n(z)).                              (1)

The negative sign means componentwise negation in B_n. Fix the usual signed
Mayer–Vietoris maps for this ordered native cover. Its left map is

    ℓ_n:H_n(U∩V)→H_n(U)×H_n(V),
    ℓ_n(x)=((U∩V↪U)_*x,−(U∩V↪V)_*x).

Let E_n:H_n(U∩V)→Z_n first decompose the disjoint overlaps U∩V_i and then
apply each inverse chart a_i. Let Q_n:H_n(U)×H_n(V)→A_n×B_n apply the inverse
regular chart and, after disjoint decomposition of V, the inverse filling
charts. These are the fixed integer-linear coordinate isomorphisms, not
arbitrary isomorphisms chosen from ranks. Naturality and the chart squares
give the established signed identity

    Q_n ℓ_n = S_n E_n.                                   (2)

Let W_i be the old LOCAL overlap, not the old ambient glued carrier. Write
u_i:W_i→R and v_i:W_i→P_i for its coordinate attachments. The established
specific local bridge h_i:T_i→W_i is a homeomorphism satisfying BOTH

    u_i h_i=α_i,               v_i h_i=β_i.

Put X_n=∏_i H_n(W_i), and let J_n:Z_n→X_n be the product of (h_i)_*.
It is an isomorphism in degrees three and four, with componentwise inverse.
Define the local maps

    F_n(t)=Σ_i(u_i)_*t_i,   G_n(t)=((v_i)_*t_i)_i,
    S'_n(t)=(F_n(t),−G_n(t)).

The same bridges in both squares give

    F_n J_n=f_n,   G_n J_n=g_n,   S'_n J_n=S_n.           (3)

Consequently, with K_n=J_n E_n, equations (2)–(3) say

    S'_n K_n=Q_n ℓ_n.                                   (4)

No homeomorphism between the native and old ambient carriers is used.

## Retained local degree-four inputs

We state precisely the established local geometry used below. For each i,
let D_i be the fixed mapping-torus boundary model, with the actual homology
isomorphism L_i:H_4(W_i)→H_4(D_i). Write

    d_i:H_4(D_i)→H_4(P_i),    e_i:H_4(D_i)→H_4(R)

for its filling and regular attachment maps. The established compatibilities
are d_i L_i=(v_i)_* and e_i L_i=(u_i)_*. Define

    C=∏_i ker(d_i),     T:C→H_4(R),    T(c)=Σ_i e_i(c_i).

The following are retained actual local receipts, not hypotheses about any
ambient fourth-homology group:

1. Each d_i is onto. For the cusp and elliptic pieces these are their existing
   boundary-to-filling surjectivity results.
2. T is onto. This is the degree-four cap-kernel-to-regular surjectivity result.

For clarity, the second receipt is supplied by the following local calculation,
whose geometric inputs we retain rather than reprove. Let I:H_4(T⁴)→H_4(R)
be the actual regular-fiber inclusion map. The regular family's source
projection is a homomorphism p:H_4(R)→D, where D is its degree-three source
kernel. The established regular-family exactness says ker(p)=image(I).
The actual cap source map s:C→D satisfies s=pT and is onto by the local
degree-three source calculation. Finally the established local fiber-preimage
calculation gives image(I)⊆image(T).

These statements imply the asserted surjectivity of T without any ambient
homology input. Given r∈H_4(R), choose c∈C with s(c)=p(r). Then
p(r−T(c))=p(r)−s(c)=0, so r−T(c)=I(b) for some b∈H_4(T⁴).
Choose c'∈C with T(c')=I(b). Additivity yields T(c'+c)=I(b)+T(c)=r.
The geometric input image(I)⊆image(T) is obtained from the fixed positive
fiber class and its actual cap-kernel preimage, then extended by its integer
coordinate; it is not inferred from an ambient H4 vanishing statement.

We now express these same receipts on X_4. Given a target in B_4, choose a
d_i-preimage for each component and apply L_i inverse. The compatibility
d_i L_i=(v_i)_* shows that G_4 is onto.

Moreover L=(L_i)_i restricts to an isomorphism ker(G_4)→C: a tuple belongs
to ker(G_4) exactly when each d_i(L_i(t_i)) is zero. Its inverse sends
c∈C to (L_i inverse(c_i))_i. Both inverse laws hold componentwise by those
of L_i. The regular compatibilities give F_4(t)=T(L(t)) on this kernel.
Surjectivity of T therefore gives surjectivity of F_4 restricted to ker(G_4).

Transport these conclusions through the SAME J_4. The equality G_4 J_4=g_4
implies that g_4 is onto, and J_4 restricts to an isomorphism
ker(g_4)→ker(G_4). Together with F_4 J_4=f_4, this proves that f_4 restricted
to ker(g_4) is onto. No filling or regular degree-four group was set to zero.

## Surjectivity of the native degree-four left map

Apply the reviewed signed-pair criterion to f_4 and g_4. Explicitly, given
(a,b)∈A_4×B_4, choose y∈Z_4 with g_4(y)=−b. Choose c∈ker(g_4) with
f_4(c)=a−f_4(y). Then

    f_4(c+y)=a,     −g_4(c+y)=−(0+(−b))=b.

Thus S_4 is onto, with its original negative filling convention.
For an arbitrary target q∈H_4(U)×H_4(V), choose z with S_4(z)=Q_4(q).
Set x=E_4 inverse(z). Equation (2) gives Q_4(ℓ_4(x))=Q_4(q).
Injectivity of Q_4 implies ℓ_4(x)=q. Hence the ACTUAL native ℓ_4 is onto.

## Native connecting map and its exact kernel image

The native Mayer–Vietoris segment is

    H_4(U∩V) --ℓ_4--> H_4(U)×H_4(V) --j_4--> H_4(M)
                --δ_3--> H_3(U∩V) --ℓ_3--> H_3(U)×H_3(V).

Here δ_3 is the actual connecting map for the same ordered signed cover;
the subscript denotes its degree-three target. No sign change or scalar
rescaling of δ_3 is made. Exactness holds at each displayed intermediate
group, and consecutive maps compose to zero.

Since ℓ_4 is onto and j_4 ℓ_4=0, the map j_4 is zero: every argument of j_4
is ℓ_4(x) for some x. If δ_3(a)=0, exactness at H_4(M) gives a=j_4(q)
for some q, hence a=0. If δ_3(a)=δ_3(b), additivity gives δ_3(a−b)=0;
the preceding implication yields a−b=0 and a=b. Thus δ_3 is injective.

Exactness at H_3(U∩V) states image(δ_3)=ker(ℓ_3). In particular

    Φ:H_4(M)→ker(ℓ_3),       Φ(a)=δ_3(a),                (5)

is well defined and additive. It is injective by injectivity of δ_3.
For x∈ker(ℓ_3), exactness supplies a with δ_3(a)=x, so Φ is onto.
This a is unique, again by injectivity. Define Φ inverse(x) to be this
unique preimage. Then Φ inverse(Φ(a))=a by uniqueness, and
Φ(Φ inverse(x))=x by the defining preimage equation. For x,y in the kernel,
the sum of their preimages maps to x+y; uniqueness shows that Φ inverse
preserves addition. Its value at zero is zero for the same reason. Therefore
Φ is an isomorphism of abelian groups and hence of integer modules.

## Endpoint: the actual signed local degree-three kernel

Equation (4) at n=3 and invertibility of Q_3 show that

    ℓ_3(x)=0  if and only if  S'_3(K_3(x))=0.

Indeed one implication follows by applying Q_3 to zero, and the other by
injectivity of Q_3. Therefore K_3 restricts to an isomorphism

    Ψ:ker(ℓ_3)→ker(S'_3).

Its inverse is the restriction of K_3 inverse: if S'_3(t)=0 then (4) gives
Q_3(ℓ_3(K_3 inverse(t)))=0, hence ℓ_3(K_3 inverse(t))=0. Its two inverse
laws are the restrictions of the two inverse laws of K_3. Additivity is
inherited from these coordinate isomorphisms.

Our final isomorphism is the prescribed composite Θ=ΨΦ:

    Θ:H_4(M)→ker(S'_3),
    Θ(a)=J_3(E_3(δ_3(a))).                              (6)

For t∈ker(S'_3), its inverse is the unique native class a satisfying
δ_3(a)=E_3 inverse(J_3 inverse(t)). Existence follows from (4) and native
exactness; uniqueness follows from the injection just proved. Substitution
shows Θ(Θ inverse(t))=t, and uniqueness gives Θ inverse(Θ(a))=a.
Thus both directions preserve the actual maps, not just an abstract type of
abelian group. The kernel condition means F_3(t)=0 and −G_3(t)=0, equivalently
F_3(t)=0 and G_3(t)=0; the negative sign in S'_3 has been retained throughout.

This is the endpoint. We do not identify this kernel with a residual integer
kernel, normalize any residual coefficient, or conclude H_4(M)=0. No statement
about native H3, H2 or H1 is proved.

## Bounded provenance, reusable content and status

This section is separate from the ordinary mathematics. Source ground:
hopf center-solution3d7748d07efb09a4a4e205f3e9d6b4bbec8f84e7.
Existing CENTER_NATIVE_H3_H4_NEXT_FRONT.md was read first. No broad census,
transitive-closure claim, compiler/probe/build, production edit or job poll.

- Cover/signed coordinates: CenterChargedAssembly.native_leftHomologyMap_in_coordinates;
  same local bridges: zeroLocalOverlapHomeomorph and zeroLocalOverlap_homology_squares.
- Local filling inputs: CapElimination.boundaryFillingHomologyMap_surjective,
  overlapToFilling_homology_surjective and starOverlapToFillingsHomologyMap_surjective
  (IntegralHomology:341–371). Their inspected bodies call local cusp/elliptic
  boundary surjectivity and componentwise inverse overlap equivalences.
- Model-to-overlap kernel identification: CapElimination.nativeCapKernelEquiv,
  nativeCapKernelRegularMap_equiv and nativeCapKernelRegularMap_range (486–559).
  Inspected bodies use only the two local retraction squares and inverse laws.
- Local degree-four surjectivity: FourthDegree.nativeCapKernelRegularMap_four_surjective
  uses FourthSource.nativeCapKernelSourceMap_three_surjective and FourthFibre.fibre_range_le.
  The former has source in the actual boundary cap kernels and target the
  regular source-difference kernel. The latter comes from nativeFibrePreimageOf_map,
  nativeFibrePreimage_map and the positive torus H4 coordinate, not ambient H4.
- CapElimination.exists_fibre_capKernel_decomposition and
  nativeCapKernelRegularMap_surjective_of_fibre_range (11859–11917) supply the
  short source-projection/fiber correction argument expanded above. Their
  inspected immediate bodies contain no old ambient vanishing premise.
- Ordinary signed-pair theorem is canonical SHA256
  d84878826eb27751405c099764b5a4e67f8d086b2f1b166e5695e8ddd1c8dcca,
  independently reviewed GO. It is mathematically available, but its planned
  FREE declaration is not yet certified or landed; no formal availability assumed.

Signed-pair correction, exact-sequence kernel identification and restriction
of intertwining isomorphisms are FREE mathematics. The actual native cover,
charts, local bridges and retained boundary/source/fiber geometry are CHARGED
data. No file architecture, helper family or Lean signature is selected here.
The old ambient homologyFourKernelEquiv and global zeroComparison are NOT
inputs. No H5 vanishing or recognition input is used. The local geometry is
retained honestly; this is not a transitive dependency-independence claim.
No missing ordinary step was found at this bounded seam. Independent ordinary
review CENTER_NATIVE_H4_KERNEL_REVIEW.md is GO with no corrections. The reviewed
draft is archived unchanged as CENTER_NATIVE_H4_KERNEL_TEXTBOOK_REVIEWED_DRAFT.md.
Canonicalization changes status/provenance only; additive placement is separate
in CENTER_NATIVE_H4_KERNEL_DECOMPOSITION.md. Typed alignment is not yet certified.
