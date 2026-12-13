# Injectivity of the native degree-five connecting map

Canonical ordinary mathematical proof, 2026-09-19.
Independent GO without mathematical corrections in
CENTER_NATIVE_H5_INJECTIVITY_REVIEW.md against reviewed draft SHA256
686f6bcfa962f669985070864b7fd9869ebd5e884b434d5b634f5e68c8086066.
Canonicalization changes header/footer status only; the mathematics is unchanged.
The general argument is FREE; the final substitution of the fixed local
geometric receipts is CHARGED. Additive placement is recorded separately.

## A general criterion for the actual connecting map

Throughout, H_n(Y) means ordinary singular homology of the space Y with
integer coefficients. These are abelian groups, regarded as integer modules.
For a continuous map h, write h_* for its induced map in the degree currently
specified. All maps on homology below are integer-linear.

Let X be a topological space, let I be a finite index set, and let U and
V_i, for i∈I, be open subsets of X. Assume that the V_i are pairwise disjoint
and that

    X=U∪V,                 V=⋃_{i∈I} V_i.

Every subset here carries its subspace topology. In particular V is open.
Fix an integer q≥1.

Suppose the following local coordinate data are given. There are spaces R,
P_i and A_i, homeomorphisms

    r:R→U,      p_i:P_i→V_i,      a_i:A_i→U∩V_i,

and continuous attachment maps

    α_i:A_i→R,                   β_i:A_i→P_i.

They satisfy the actual commuting equations

    r∘α_i = (U∩V_i ↪ U)∘a_i,
    p_i∘β_i = (U∩V_i ↪ V_i)∘a_i.                         (1)

The arrows marked ↪ are the inclusion maps. These equations specify the
maps in the chosen local coordinates, not merely their homology ranks.

Use the established disjoint-open-union homology identifications, with the
specified homeomorphisms, to fix isomorphisms

    E_q:H_q(U∩V) → ∏_{i∈I} H_q(A_i),
    Q_q:H_q(U)×H_q(V) → H_q(R)×∏_{i∈I} H_q(P_i).          (2)

Their directions and normalizations are as follows. For E_q, first decompose
U∩V into the disjoint open pieces U∩V_i, then apply (a_i)_*⁻¹ in each
component. For Q_q, apply r_*⁻¹ to the U coordinate; decompose the V
coordinate into its V_i components and apply (p_i)_*⁻¹ in each component.
The finite index hypothesis identifies the finite direct sum furnished by
disjoint-union homology with the displayed product. Inverse maps recombine
the components by the actual inclusions. We use these established
identifications as background; they involve no choice of a basis.

Let j_U:U∩V→U and j_V:U∩V→V be the inclusions. Fix the usual signed
Mayer–Vietoris maps

    ℓ_q:H_q(U∩V)→H_q(U)×H_q(V),
        ℓ_q(c)=((j_U)_*c,−(j_V)_*c),

    r_q:H_q(U)×H_q(V)→H_q(X),
        r_q(u,v)=(U↪X)_*u+(V↪X)_*v,

and the connecting map for this same sequence

    δ_q:H_q(X)→H_{q−1}(U∩V).

The letter r without a subscript continues to denote the chart above;
r_q denotes this homology map. The connecting map is the actual one
associated to this cover and these signed maps.

We use the established signed local-coordinate identity, with exactly
the data (1)–(2), as an explicit input:

    Q_q(ℓ_q(c)) =
      ( Σ_{i∈I} (α_i)_*((E_q c)_i),
        (−(β_i)_*((E_q c)_i))_{i∈I} ).                    (3)

It is the usual map identity obtained from the inclusion-induced
disjoint-union coordinates and equations (1). In particular the minus
sign in every filling component is part of the specified input. Neither
ℓ_q nor δ_q will be replaced by a different map after noting vanishing.

The second background input is the Mayer–Vietoris exact sequence for the
open cover X=U∪V, at the following two terms:

    H_q(U∩V) --ℓ_q--> H_q(U)×H_q(V) --r_q--> H_q(X)
                                          --δ_q--> H_{q−1}(U∩V).

Precisely, its exactness says

    image ℓ_q = kernel r_q,       image r_q = kernel δ_q. (4)

The hypotheses for this form of Mayer–Vietoris are satisfied because U and
V are open and cover X. Pairwise disjointness of the V_i is used for the
coordinates (2), not as an extra premise for exactness. We take disjoint-union
homology, the signed coordinate identity (3) and Mayer–Vietoris exactness
as established background, without reopening their chain-level proofs.

Define the actual regular attachment sum in degree q by

    F_q:∏_{i∈I}H_q(A_i)→H_q(R),
    F_q(z)=Σ_{i∈I}(α_i)_*(z_i).                           (5)

It is linear: the component maps are linear, and a finite sum of their
values preserves addition and integer multiplication.

**Criterion.** If F_q is surjective and H_q(P_i)=0 for every i∈I, then
ℓ_q is surjective, r_q is the zero map, and δ_q is injective.

Here H_q(P_i)=0 means every element of that group is its zero element.
No vanishing of H_q(R), H_{q−1}(P_i) or H_q(X) is assumed.

To prove the criterion, take an arbitrary y∈H_q(U)×H_q(V), and write

    Q_q(y)=(d,(p_i)_{i∈I}).

The filling vanishing hypothesis gives p_i=0 for every i. Surjectivity of
F_q supplies a tuple z∈∏_i H_q(A_i) with F_q(z)=d. Since E_q is an
isomorphism, set c=E_q⁻¹(z). Then E_q(c)=z. For each i, the element
(β_i)_*(z_i) belongs to the zero group H_q(P_i); consequently both it and
its negative are zero. Substitution into the actual signed identity (3)
gives

    Q_q(ℓ_q(c))
      =(F_q(z),(−(β_i)_*(z_i))_i)
      =(d,(0)_i)
      =Q_q(y).

Injectivity of Q_q now gives ℓ_q(c)=y. As y was arbitrary, ℓ_q is
surjective. This argument keeps the negative filling components in the
actual formula; their values vanish because their groups vanish.

For any y∈H_q(U)×H_q(V), choose c with ℓ_q(c)=y. By the first equality
in (4), every value ℓ_q(c) belongs to kernel r_q. Thus r_q(y)=0.
This proves that the actual right map is zero on its entire domain.

Finally suppose x,x'∈H_q(X) satisfy δ_q(x)=δ_q(x'). Additivity gives

    δ_q(x−x')=δ_q(x)−δ_q(x')=0.

The second equality in (4) therefore supplies y∈H_q(U)×H_q(V) with
r_q(y)=x−x'. The right map has just been proved zero, so x−x'=0 and
hence x=x'. This is injectivity of δ_q.

There is no hidden nonemptiness assumption on I. If I is empty, the
product in (5) is the one-element group and its sum is zero. Surjectivity
then forces H_q(R)=0, and the same proof applies. No connectedness,
orientation, smoothness, finiteness of homology or nonzero-generator
assumption entered the criterion. This completes the general proof. ∎

## Two elementary reusable facts supplying regular surjectivity

First, let A,B,D be integer modules, let f:A→D be linear, and let e:B→D
be a specified linear isomorphism. Suppose a linear map H:A×B→D has
the actual formula

    H(a,b)=f(a)+e(b)                                       (6)

for all a,b. For any d∈D, the pair (0,e⁻¹(d)) satisfies

    H(0,e⁻¹(d))=f(0)+e(e⁻¹(d))=0+d=d.

Here f(0)=0 follows from additivity, and the second equality uses the
inverse identity for e. Thus H is surjective. More generally, if
S:T→A×B is a specified linear isomorphism and H=G∘S⁻¹ for a given
linear map G:T→D, then

    G(S⁻¹(0,e⁻¹(d)))=d                                   (7)

for every d, so G is surjective. This fact uses invertibility of the
actual column e in (6), not a dimension count and not an arbitrary
isomorphism between its domain and codomain.

Second, let E_i:C_i→B_i be linear isomorphisms for a finite index set,
and let α_i:C_i→D and g_i:B_i→D be linear maps such that

    g_i∘E_i=α_i                                           (8)

for every i. Define F(z)=Σ_i α_i(z_i) and G(t)=Σ_i g_i(t_i).
If G is surjective, then F is surjective: given d, choose t with
G(t)=d and put z_i=E_i⁻¹(t_i). Applying (8) and the inverse identities
coordinatewise gives

    F(z)=Σ_i g_i(E_i(E_i⁻¹(t_i)))
        =Σ_i g_i(t_i)=G(t)=d.                             (9)

These two facts and their proofs are general reusable algebra, hence FREE.
They require no geometric hypotheses or ambient homology computation.

## Substitution of the native zero-framing local data

Let M be the native zero-framing center. Its fixed native gluing cover has
a regular lifted patch U_M and three filling lifted patches V_{M,i},
indexed by i=c,3,4. Put V_M=V_{M,c}∪V_{M,3}∪V_{M,4}.
These patches are open, the three filling patches are pairwise disjoint,
and U_M∪V_M=M.

Write R for the shared regular piece and P_i for the shared filling
pieces. Their fixed native patch charts give homeomorphisms

    r_M:R→U_M,                 p_{M,i}:P_i→V_{M,i}.

Let T_i be the actual transition-source subspace in P_i. The fixed native
overlap chart gives a homeomorphism

    a_{M,i}:T_i→U_M∩V_{M,i}.

The actual regular and filling attachments are continuous maps

    α_{M,i}:T_i→R,             β_{M,i}:T_i→P_i.

The regular map is the native transition restricted to its source; the
filling map retains the same filling coordinate. The established chart
squares assert exactly

    r_M∘α_{M,i}=(U_M∩V_{M,i}↪U_M)∘a_{M,i},
    p_{M,i}∘β_{M,i}=(U_M∩V_{M,i}↪V_{M,i})∘a_{M,i}.         (10)

Thus the coordinate isomorphisms E_5 and Q_5 of (2), now formed from
these native charts, satisfy the actual signed identity (3) for q=5
and these native attachments. These cover, chart and signed-coordinate
facts are established local geometric receipts.

We next verify surjectivity of the actual native degree-five regular sum

    F_{M,5}:∏_{i=c,3,4}H_5(T_i)→H_5(R),
    F_{M,5}(z)=Σ_i(α_{M,i})_*(z_i).                        (11)

For this purpose let W_i be the corresponding OLD LOCAL overlap, namely
the intersection of the old regular patch and the old i-th filling patch.
It is a subspace of the original glued carrier. It is not defined to be
T_i, and the following argument does not identify the two global carriers.
The old local regular and filling coordinate maps are denoted

    g_i:W_i→R,                    b_i:W_i→P_i.

There is an established specific local homeomorphism h_i:T_i→W_i which
keeps the shared filling coordinate. At zero framing its two attachment
squares are

    g_i∘h_i=α_{M,i},              b_i∘h_i=β_{M,i}.          (12)

Let E_i=(h_i)_*:H_5(T_i)→H_5(W_i). Each E_i is an isomorphism; its inverse
is induced by h_i⁻¹. This follows from functoriality of singular homology
applied to the two compositions of a homeomorphism with its inverse.
The same functoriality applied to (12) gives

    (g_i)_*∘E_i=(α_{M,i})_*,
    (b_i)_*∘E_i=(β_{M,i})_*.                              (13)

The first equations are the precise intertwining needed for (9).
The second record that the SAME bridges preserve the filling attachments;
no independently chosen filling coordinates or signs are being inserted.

Set

    A=H_5(W_c),        B=H_5(W_3)×H_5(W_4),       D=H_5(R),
    T=∏_{i=c,3,4}H_5(W_i),

and define the actual old-local regular sum by

    G(t)=Σ_i(g_i)_*(t_i).

Its specified grouping isomorphism is

    S:T→A×B,             S(t)=(t_c,(t_3,t_4)),

with inverse assigning the displayed entries to their same labeled
coordinates. Grouping and ungrouping are inverse and linear
coordinatewise. Set f=(g_c)_*:A→D. The actual elliptic column is

    e:B→D,               e(u,v)=(g_3)_*(u)+(g_4)_*(v).

The established local degree-five geometric calculation identifies THIS
map e as a linear isomorphism. More precisely, its fixed overlap
coordinates κ_3,κ_4 and ordered regular coordinate ρ satisfy

    ρ(e(u,v))=(κ_3(u),κ_4(v)).

The coordinate maps are specified isomorphisms, so this receipt identifies
the actual e and its inverse, rather than merely asserting equal ranks.
Their torus, mapping-torus and regular-piece proofs are retained established
local inputs and are not reopened here.

For a∈A and b=(b_3,b_4)∈B, the definition of the sum gives the actual
grouped equation

    G(S⁻¹(a,b))
      =(g_c)_*(a)+(g_3)_*(b_3)+(g_4)_*(b_4)
      =f(a)+e(b).                                        (14)

Apply (7) to (14). For d∈D, let

    t=S⁻¹(0,e⁻¹(d)).

Then G(t)=d. This proves old-local regular-sum surjectivity using only the
actual local column and grouping. It is not a calculation of the homology
of the old ambient carrier.

Now set z_i=E_i⁻¹(t_i). Formula (13) gives, in the shared regular group,

    F_{M,5}(z)
      =Σ_i(α_{M,i})_*(E_i⁻¹(t_i))
      =Σ_i(g_i)_*(E_i(E_i⁻¹(t_i)))
      =Σ_i(g_i)_*(t_i)
      =d.                                                (15)

Since d was arbitrary, F_{M,5} is surjective. In particular the chosen
native preimage uses the inverse of each actual local bridge, in the
direction from old-local overlap homology back to native source homology.

For every shared filling piece P_i, the established local filling
calculation gives H_n(P_i)=0 whenever n>4. Taking n=5 proves H_5(P_i)=0
for all three indices. These are groups of the shared pieces themselves;
the native patch charts in (10) are exactly the identifications required
by Q_5. No ambient homology vanishing is used.

All hypotheses of the general criterion are now supplied for X=M and
q=5: the actual native open cover and disjointness, the fixed chart
coordinates and signed equation, surjectivity (15), and filling H_5
vanishing. It follows that the actual native map

    ℓ_{M,5}:H_5(U_M∩V_M)→H_5(U_M)×H_5(V_M)

is surjective, its subsequent Mayer–Vietoris right map is zero, and the
chosen native connecting map

    δ_{M,5}:H_5(M)→H_4(U_M∩V_M)                           (16)

is injective. The exactness invoked here belongs to the native cover of
M throughout.

The degree-five coordinates were used to prove surjectivity of the map
preceding H_5(M). The target of (16) is degree FOUR; no vanishing of that
target or of the degree-four filling groups was assumed or proved.
The argument establishes only injectivity (16). It does not force its
image to be zero, define a subsequent detection coordinate, or establish
H_5(M)=0. No native degree-six result, old ambient degree-five or degree-six
result, global carrier comparison, or sphere recognition enters the proof. ∎

## Bounded provenance appendix and status

This appendix identifies established inputs, not formal destinations or a
typed ledger. Ground: ~/hopf, center-solution,
1f690d3bb55ffdd8c871ec9ee907b8f683614400, independently FINAL GO after Pass30.
Read-only verification found that exact HEAD and clean working tree.

Native data in W4W1/CenterChargedAssembly.lean:
- liftedFilling_disjoint:66 and partialPatch_univ:134 provide disjointness
  and covering. The cover proof is also displayed in the signed-coordinate
  theorem and existing native connecting construction.
- native_leftHomologyMap_in_coordinates:475–553 supplies (3) in every degree,
  with the exact native patch/overlap homeomorphisms, positive regular sum
  and negative filling components. Its body applies the FREE coordinate
  theorem with the actual chart squares; no ambient homology calculation.
- zeroLocalOverlapHomeomorph:560 and the filling/regular squares following
  it identify native transition sources with OLD ambient local intersections.
  zeroLocalOverlap_homology_squares:613 gives both equations (13), in every
  degree, using that same bridge.
- Existing Pass27 code:655–680 independently shows the same cover, charts
  and shared filling-H5 receipt already used together. Its native H6 output
  is not an input here.

FREE background source:
Lib/AlgebraicTopology/SingularHomology/LocalContributions.lean:212 provides
the signed coordinate identity with the exact disjoint-cover/charts.
Lib/AlgebraicTopology/SingularHomology/MayerVietoris.lean:2819 and:2826
give exactness at pair and ambient homology. The actual latter type relates
the right map at n+1 to the connecting map indexed by n; the present
degree-five conclusion uses n=4. The ordinary statements above use domain
degree q to avoid confusing these two indexing conventions.

LOCAL geometric suppliers in Hopf/Proof/LCP/IntegralHomology.lean:
groupedOverlapFifthEquiv:22116, groupedAttachmentFifth:22152 and its
apply formula:22161; ellipticAttachmentFifthEquiv:22439 and its
toLinearMap identity:22444; groupedAttachmentFifth_columnIso:22460.
Their actual types and bodies were read. They supply precisely the grouping,
actual elliptic isomorphism and (14), with no ambient H5/H6 input.
FifthDegree.regularAttachment_five_surjective:22527 is itself LOCAL:
its target is surjectivity of the actual local sum, and its body performs
the column/grouping argument above.

The short general column-surjectivity argument is already visible in the
project-owned ThreefoldHomologyTopDegreeAlgebra.surjective_of_columnIso:22451.
Its mathematics is FREE, as is the full general criterion proved here;
this note does not select an extraction or formal owner. It does not try
to use the distinct column-KERNEL equivalence as a surjectivity theorem.

The filling receipt is ThreefoldHomology.Finiteness.fillingHomology_subsingleton,
Hopf/Proof/LCP/BoundaryTopology.lean:18415: each shared local filling has
trivial homology for n>4. Its body dispatches to established cusp/elliptic
piece receipts. No torus or finite-cap proof was reopened.

The old-global starLeft_five_surjective:22540, starRight_five_eq_zero:22549
and connecting_four_injective:22557 were read only as provenance for the
ordinary exactness argument. Their old ambient conclusions are NEVER inputs
to (16). No old ambient H5/H6, global zeroComparison or recognition theorem
was applied or proposed as a substitute.

Scope follows CENTER_NATIVE_H5_INJECTIVITY_TEXTBOOK_PLAN.md and the bounded
CENTER_NATIVE_H5_REPLACEMENT_CENSUS.md. One initial attempted abbreviated
census filename was absent; the actual plan-named report was then read in full.
No missing mathematical input was discovered in the specified bounded seam.

Independent ordinary review is complete without mathematical corrections.
Status-only canonicalization and additive placement are recorded separately in
CENTER_NATIVE_H5_INJECTIVITY_DECOMPOSITION.md. No exact ledger, interface probe,
compiler, production edit, build, closure, child, commit, push or send.
H5 detection/coordinate vanishing, H5=0 and endpoint replacement remain later.
