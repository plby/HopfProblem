# Detection of native fifth homology by the fixed scalar Wang coordinate

Canonical ordinary mathematical proof, 2026-09-19.
Independent ordinary GO without corrections is recorded in
CENTER_NATIVE_H5_DETECTION_REVIEW.md against reviewed draft SHA256
d0d60deaf1c85be4063bb314f4e4bef17ebe555850ac7c94aaea1a1d69fe4a26.
Status-only canonicalization preserves the complete mathematical body.
This proves detection only: k(a)=0 implies a=0. It does not prove that k
vanishes on every class, nor that native fifth homology is zero. The native
connecting injectivity proved in the separately reviewed ordinary text is
used as a background theorem, not asserted to be an already-landed native
formal theorem. All homology has integer coefficients.

## Fixed native boundary coordinates

Let M be the zero-framing native center. Use its fixed open cover by the
regular lifted patch U and the three pairwise-disjoint filling patches V_i,
where i ranges over c,3,4 and c denotes the cusp. Put V=V_c∪V_3∪V_4.
Thus U∪V=M. Let R be the shared regular piece, P_i the shared filling
pieces, and T_i the native transition-source overlap spaces. The fixed
charts are homeomorphisms

    r:R→U,   p_i:P_i→V_i,   a_i:T_i→U∩V_i.

Write α_i:T_i→R and β_i:T_i→P_i for the actual native attachments.
Their chart squares commute with the respective overlap inclusions:

    r α_i = (U∩V_i↪U) a_i,
    p_i β_i = (U∩V_i↪V_i) a_i.                         (1)

Denote the ACTUAL connecting map of this cover by

    δ:H_5(M)→H_4(U∩V).

Use the convention that the degree-four Mayer–Vietoris left map is

    ℓ:H_4(U∩V)→H_4(U)×H_4(V),
    ℓ(x)=((U∩V↪U)_*x,−(U∩V↪V)_*x).                     (2)

The connecting map is the one for this signed sequence; no sign change
or rescaling of δ is made below. The background native injectivity theorem
states that this δ is injective. Its proof uses degree-five regular-sum
surjectivity and filling H_5 vanishing; we do not repeat that proof here.

Fix the degree-four coordinate isomorphisms

    E:H_4(U∩V)→∏_i H_4(T_i),
    Q:H_4(U)×H_4(V)→H_4(R)×∏_i H_4(P_i).                (3)

E first decomposes the disjoint overlaps U∩V_i and then applies the
homology map of a_i inverse on each component. Q applies r_* inverse on
the regular factor, and decomposes V before applying each p_i inverse on
its filling factor. Inverses recombine components by their actual inclusions.
These are the same chart normalizations as in the injectivity theorem,
now used in degree FOUR. The established signed coordinate identity is

    Q(ℓ(x)) = (Σ_i(α_i)_*((Ex)_i),
                (−(β_i)_*((Ex)_i))_i).                  (4)

For a∈H_5(M) define its native boundary tuple

    z_i(a)=(E(δa))_i ∈ H_4(T_i).                        (5)

Every arrow in (3)–(5) is additive and integer-linear.

## The same local bridges and fixed Wang normalization

Let W_i be the OLD LOCAL overlap of the old regular patch and old filling
patch i. Although each W_i is a subspace of the old glued carrier, it is
not the old ambient carrier and is not definitionally T_i. The established
specific local homeomorphism h_i:T_i→W_i keeps the shared filling coordinate.
Write g_i:W_i→R and b_i:W_i→P_i for the old-local coordinate attachments.
The zero-framing bridge satisfies both actual squares

    g_i h_i=α_i,                 b_i h_i=β_i.             (6)

Let J_i=(h_i)_*:H_4(T_i)→H_4(W_i). This is an isomorphism, with inverse
induced by h_i inverse. Define the bridged tuple

    t_i(a)=J_i(z_i(a)).                                  (7)

Functoriality gives (g_i)_*J_i=(α_i)_* and (b_i)_*J_i=(β_i)_*.
In particular the SAME J_i is used for the regular and filling equations.
No global homeomorphism between M and the old carrier enters (6) or (7).

For each i, let B_i be the fixed local mapping-torus boundary model with
fiber the fixed real four-torus T⁴ and its specified local monodromy.
The established local overlap identification on homology is

    L_i:H_4(W_i)→H_4(B_i),

an isomorphism in the direction from overlap to boundary model. Let

    w_i:H_4(B_i)→H_3(T⁴)

be its fixed Wang boundary homomorphism. Thus the overlap Wang map is
w_i L_i, not an independently normalized copy. Let

    C:H_3(T⁴)→ℤ^{\{0,1,2,3\}}

be the established ordered torus coordinate isomorphism. Label 3 here is
the FOURTH coordinate in the fixed zero-based ordering; it is not the
elliptic-patch label 3. Write ε_3(m) for the vector whose coordinate 3
is m and whose other three coordinates are zero.

Define the native scalar Wang coordinate by the actual composite

    k(a)=C(w_c(L_c(t_c(a))))_3
        =C(w_c(L_c(J_c((E(δa))_c))))_3 ∈ ℤ.              (8)

This fixes every direction and normalization: native connecting map,
native chart coordinates, cusp component, the specific local bridge,
the specific overlap-to-boundary homology identification, Wang map and
coordinate 3 of C. The maps and coordinate projection are integer-linear,
so k is integer-linear. There is no newly chosen generator or orientation.

## Established local geometric receipts used in detection

We state the needed local facts explicitly. They hold for the shared local
pieces and arbitrary classes of those pieces, not only boundaries of an
old ambient homology class.

First, for any tuple t_i∈H_4(W_i) such that

    Σ_i(g_i)_*(t_i)=0,

the local regular/Wang calculation gives

    C(w_i(L_i(t_i)))=ε_3(C(w_c(L_c(t_c)))_3)
    for each i=c,3,4.                                   (9)

Its local content is as follows. Regular cancellation forces the two
elliptic Wang classes to equal the cusp Wang class, and forces that common
class to be invariant under both fixed degree-three torus monodromy
generators. In the specified coordinate isomorphism C the common invariant
subgroup consists exactly of the vectors ε_3(m). These two established
local statements imply (9). We retain their actual maps and ordered
coordinates; neither an abstract rank count nor an ambient H_5 conclusion
is being used to establish (9).

Second, let d_i:H_4(B_i)→H_4(P_i) be the boundary-to-filling map in the
mapping-torus model. It agrees with the actual overlap filling attachment:

    d_i L_i=(b_i)_*.                                    (10)

The local cap-plus-Wang detection receipts say that, for y∈H_4(B_i),

    d_i(y)=0 and w_i(y)=0 imply y=0.                     (11)

Here is the precise local content supporting (11), including the different
cusp and elliptic hypotheses. Let j_i:H_4(T⁴)→H_4(B_i) be the fiber map
and s_i:H_4(T⁴)→H_4(P_i) the actual fiber-to-filling map. The local Wang
sequence is exact at H_4(B_i): ker w_i=image j_i, and

    d_i j_i=s_i.                                        (12)

For the cusp, s_c is the established degree-four isomorphism onto the
cusp filling homology. Consequently, if both hypotheses of (11) hold,
Wang exactness writes y=j_c(v). Then s_c(v)=d_c(y)=0;
injectivity of s_c gives v=0 and hence y=0.

For either elliptic label i=3,4, the established local fiber/cap calculation
gives ker s_i=ker j_i. Given the two hypotheses of (11), Wang exactness
again writes y=j_i(v). Equation (12) gives s_i(v)=0; kernel equality
therefore gives j_i(v)=0 and y=0. Injectivity of s_i is NOT required in
this case. These local inputs come from the fixed torus, Wang and filling
geometry; their geometric proofs are retained background. In particular,
no assertion H_4(P_i)=0 is present or needed in either case.

## Native boundary equations in degree four

Let a∈H_5(M) be arbitrary. Consecutive maps in the native Mayer–Vietoris
sequence compose to zero, so

    ℓ(δa)=0.                                           (13)

This is the degree-four left map after the connecting map whose domain
is degree five. It is not the degree-five surjectivity argument from the
background injectivity theorem. Apply Q to (13). Since Q is linear,
Q(0)=0. Equation (4) with x=δa therefore gives

    (Σ_i(α_i)_*(z_i(a)),(−(β_i)_*(z_i(a)))_i)=(0,(0)_i).

Equality of first coordinates yields

    Σ_i(α_i)_*(z_i(a))=0.                               (14)

Equality of second coordinates, evaluated at each i, yields
−(β_i)_*(z_i(a))=0. Taking additive inverses gives

    (β_i)_*(z_i(a))=0 for every i.                       (15)

This explicitly accounts for the signed filling component: the map was
not replaced by an unsigned one. Its negative value is zero, hence so is
its value. No filling homology group has been declared zero.

Transport (14) and (15) through the two equations (6). Using (7) and
functoriality componentwise gives

    Σ_i(g_i)_*(t_i(a))
       =Σ_i(α_i)_*(z_i(a))=0,
    (b_i)_*(t_i(a))=(β_i)_*(z_i(a))=0 for every i.        (16)

Thus the bridged tuple is an arbitrary old-LOCAL tuple satisfying exactly
the hypotheses needed for (9) and the filling part of (11). We have not
represented it as the connecting image of an old ambient class.

## Detection theorem

For every a∈H_5(M), if k(a)=0 then a=0.

To prove this, assume k(a)=0. Apply the local statement (9) to the first
equation of (16). The definition (8) identifies its scalar with k(a), so

    C(w_i(L_i(t_i(a))))=ε_3(k(a))=ε_3(0)=0
    for every i.                                       (17)

The last equality holds coordinatewise: all four entries of ε_3(0) are
zero. As C is an isomorphism and C(0)=0, injectivity of C gives

    w_i(L_i(t_i(a)))=0 for every i.                      (18)

The second part of (16) and the actual compatibility (10) give

    d_i(L_i(t_i(a)))=0 for every i.                      (19)

For the cusp, apply (11) with its cusp hypotheses to y=L_c(t_c(a)),
using (18) and (19); this gives L_c(t_c(a))=0. For either elliptic label,
apply (11) with its elliptic hypotheses to the corresponding L_i(t_i(a));
again (18) and (19) give zero. Each L_i is injective and preserves zero,
so t_i(a)=0 for all three indices.

Now J_i(z_i(a))=t_i(a)=0=J_i(0). Injectivity of the SAME bridge J_i
gives z_i(a)=0 for every i. Hence E(δa) is the zero tuple. Injectivity
and zero preservation of E give δa=0. Finally δ is the injective native
connecting map from the separately reviewed theorem, and δ(0)=0;
therefore a=0. This proves the detection assertion. ∎

Only the conditional statement k(a)=0⇒a=0 is established. No step proves
k(a)=0 for arbitrary a. Reference-boundary corrections, cap/fiber residual
arithmetic and the later vanishing argument are not part of this proof.
Nor does detection by an integer coordinate alone imply H_5(M)=0.

## Reusability, bounded provenance and status

The general algebra in this argument is FREE: composition-zero plus a signed
coordinate identity gives component equations; intertwining isomorphisms
transport them; injective coordinates detect zero; Wang exactness combined
with a cap/fiber kernel condition gives joint cap/Wang detection; injectivity
then propagates backward through the composite. The actual native cover,
bridges, common-invariant computation and supplied cusp/elliptic geometry
are CHARGED inputs. This draft selects no formal names, files or interfaces.

Source ground is hopf center-solution 1f690d3bb55ffdd8c871ec9ee907b8f683614400.
Concurrent Pass31 moves only a generic column-surjectivity theorem and one
caller; it does not change these local detection inputs. Current line offsets
below reflect its eight-line removal in IntegralHomology; declaration names
identify the bounded receipts unambiguously.

- Background: canonical CENTER_NATIVE_H5_INJECTIVITY_TEXTBOOK.md, SHA256
  dccceeb49f4f944c3a9531fecc4933779e90b835a1680f5d706b9b31cb5fec80,
  with independent ordinary GO. Its native conclusion is ordinary established
  mathematics, not a claimed landed native theorem at this stage.
- CenterChargedAssembly.native_leftHomologyMap_in_coordinates supplies (4)
  in every degree. zeroLocalOverlapHomeomorph and
  zeroLocalOverlap_homology_squares supply the SAME J_i and both equations (6).
  These were already checked in the injectivity review; no new bridge assumed.
- MayerVietoris.connectingHomomorphism_comp_left, line 2846, has actual type
  leftHomologyMap at n composed with connectingHomomorphism indexed n equals
  zero. Here n=4. Its docstring's prose order is not the type; equation (13)
  follows the actual type, not a reversed composition.
- IntegralHomology.FourthWang.overlapWangHomologyMap, line 6343, is Wang
  composed with overlapHomologyEquiv. overlap_wang_coordinates, line 22634,
  accepts ANY local tuple with zero regular sum. Its proof uses local
  wang_cancellation, line 6421, and commonThirdInvariant_iff, line 614.
  Their actual types/bodies were inspected; they yield exactly (9).
- Cusp cuspCap_wang_four_eq_zero, line 22609, uses Wang exactness and
  cuspFibreFourEquiv/cuspCap_four_fibre. Elliptic
  overlapFilling_wang_eq_zero, line 18729, uses
  boundaryFilling_wang_eq_zero and the local fiber-to-filling versus fiber
  kernel equality, lines 18648–18700. Both detector proofs and their
  directly needed local types were inspected. No torus/cap chapter reopened.
- The cusp transition from old-local overlap to boundary model uses
  boundaryFillingHomologyMap_retraction, exactly (10). The corresponding
  elliptic overlap detector already packages this transition. There is no
  hidden identification of overlap and boundary-model homology.
- Old ambient connecting_four_regular_zero, connecting_four_cap_zero,
  fifthWangCoordinate_coordinates and fifthWangCoordinate_eq_zero were read
  only to verify provenance of the local argument. None supplies a native
  conclusion or premise here. The old name nativeFifthBoundary has OLD
  ambient H_5 domain and is not the native tuple (5).

Old LOCAL overlaps and their actual torus/Wang/filling geometry remain.
No global zeroComparison, old ambient H5/H6, native H6, sphere map or finished
recognition is a proof input. No total old-geometry removal or endpoint cut
is asserted. No missing local mathematical premise was found in the bounded
source check. Independent ordinary review is complete without corrections.
The original reviewed draft is archived unchanged; additive placement is in
CENTER_NATIVE_H5_DETECTION_DECOMPOSITION.md. Canonicalization changes status
only. No production source or live writer artifact was edited; no target
signatures, probes, compiler/build/closure, child or commit were made.
