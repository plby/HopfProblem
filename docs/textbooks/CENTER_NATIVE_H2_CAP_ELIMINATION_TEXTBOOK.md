<!-- HC-ADDITION-BEGIN -->
# Canonical acceptance and additive coordinates

2026-09-19. The complete ordinary draft below was accepted by the coordinating
agent following the single different-agent mathematical GO, without corrections.
Draft: CENTER_NATIVE_H2_CAP_ELIMINATION_TEXTBOOK_DRAFT.md
SHA256: 7a134fefa03641147ffbd0a2a778e9efcf600b3eb1f0ababa9ec36b34f546a09.
Review: CENTER_NATIVE_H2_CAP_ELIMINATION_TEXTBOOK_REVIEW.md
SHA256: ee30977c9a81cf7efef76fe8f350fd00ec6b4a490331ad1b1824dd0b3d90e14d.
Reviewer: native_cusp_product_alignment; author: native_h2_textbook.

Only acceptance metadata and ordinary coordinates HC0–HC10 have been added.
The original text, appendix, and historical stage-status statements are retained
verbatim and in order; this metadata supersedes their old awaiting-review status.
These are axes 2–3 coordinates, not proposed declarations or file destinations.
Exact inputs, outputs, dependencies and FREE/CHARGED classifications are recorded
in CENTER_NATIVE_H2_CAP_ELIMINATION_DECOMPOSITION.md.

Native H1-zero remains FORMALLY PENDING and explicit in the surjectivity
conclusion. Kernel identification has the weaker hypotheses recorded at HC6.
No placement, alignment, formal construction, or H2-vanishing result is certified.

Deterministic whole-original reconstruction: delete each inclusive block between
the exact lines “<!-- HC-ADDITION-BEGIN -->” and “<!-- HC-ADDITION-END -->”.
Every remaining byte, including the historical appendix, must equal the draft.

<!-- HC-ADDITION-END -->
# Regular second homology and local filling kernels

Stage 1 ordinary mathematical draft, 2026-09-19. Awaiting one independent
mathematical review. All homology groups in this text are singular homology
with integer coefficients.

<!-- HC-ADDITION-BEGIN -->
### HC0 — General data and target

<!-- HC-ADDITION-END -->
## Statement and retained hypotheses

Let X be a topological space with an open cover

    X = U ∪ V,      V = ⋃_{i∈I} V_i,

where I is finite and the open sets V_i are pairwise disjoint. Let R and F_i
be spaces equipped with homeomorphisms r: R → U and f_i: F_i → V_i.
Let O_i be local overlap spaces with homeomorphisms
o_i: O_i → U ∩ V_i. Suppose there are continuous attachment maps

    a_i: O_i → R,       b_i: O_i → F_i

such that r a_i and f_i b_i are, respectively, o_i followed by the inclusions
into U and V_i. These are two equalities of maps into the indicated open
sets, so they also identify the two resulting maps into X. Write
j: R → X and k_i: F_i → X for the chart homeomorphisms followed by actual
open-set inclusions. In particular,

    j a_i = k_i b_i.

For n = 1, 2, put

    A_n = ⊕_{i∈I} H_n(O_i),
    B_n = H_n(R),
    C_n = ⊕_{i∈I} H_n(F_i),
    P_n = B_n ⊕ C_n.

Because I is finite, these direct sums can equally be viewed as groups of
tuples. Define homomorphisms

    α_n(t) = Σ_i (a_i)_*(t_i),
    β_n(t) = ((b_i)_*(t_i))_i,
    L_n(t) = (α_n(t), −β_n(t)),
    Q_n(u,v) = j_*(u) + Σ_i (k_i)_*(v_i).

The minus sign in the filling component of L_n is part of the convention
throughout this proof. The maps on the right are in degree n.

Assume the following additional inputs.

1. H_1(X) = 0, for this same space X.
2. A_1 and P_1 are free abelian groups with finite bases of the same size.
3. Each map (b_i)_*: H_2(O_i) → H_2(F_i) is surjective.
4. For each i there is a retained local boundary homology group D_i,
   an isomorphism e_i: H_2(O_i) → D_i, and homomorphisms
   ρ_i: D_i → H_2(R), φ_i: D_i → H_2(F_i) satisfying

       ρ_i e_i = (a_i)_*,       φ_i e_i = (b_i)_*.

   In the application D_i is the second homology of the local boundary
   model. These identities express its regular and filling attachments.

Set K_i = ker φ_i and define the local filling-kernel regular sum

    κ: ⊕_{i∈I} K_i → H_2(R),       κ((d_i)_i) = Σ_i ρ_i(d_i).

Then the actual inclusion j induces a surjection

    j_*: H_2(R) → H_2(X),

and its kernel is exactly im κ. Equivalently, for each u ∈ H_2(R),

    j_*(u) = 0  ⇔  there are d_i ∈ D_i with φ_i(d_i) = 0 for every i
                    and u = Σ_i ρ_i(d_i).

The native zero-framing Center will be an instance of this statement with
three fillings and with both degree-one ranks equal to 9. H_1 of that native
space vanishing is an explicit conditional input of the instance. It has
not been established merely by stating this theorem.

## The open-cover exact sequence in these coordinates

<!-- HC-ADDITION-BEGIN -->
### HC1 — Actual open-cover exactness and signed coordinates

<!-- HC-ADDITION-END -->
We use the Mayer–Vietoris theorem for an open cover by two sets, with integer
singular homology. Its hypotheses hold because U and V are open in X and
their union is X: V is open as a union of open sets. The relevant part is

    H_2(U∩V) → H_2(U)⊕H_2(V) → H_2(X)
       → H_1(U∩V) → H_1(U)⊕H_1(V) → H_1(X).

The first and fourth arrows are the pair consisting of the inclusion into
U and the negative of the inclusion into V. The other maps from a pair of
open-set groups are sums of the two maps into X. Exactness means that at
each displayed interior group, the kernel of the outgoing map is the image
of the incoming map. No compactness, manifold structure, or connectedness
of the open sets is required for this form of the theorem.

We explain the disjoint-union coordinates used here. The V_i form a finite
disjoint open cover of V. A singular simplex has connected domain, hence
its image in V lies in one V_i: otherwise its image would meet one V_i and
the union of the other V_i, giving a separation by two disjoint relatively
open nonempty sets. Each face remains in the same V_i. Thus the singular
chain complex of V is the direct sum of those of the V_i. A tuple of chains
is a cycle exactly when every component is a cycle, and is a boundary
exactly when every component is a boundary. This gives the direct-sum
isomorphism on homology. The identical argument applies to
U∩V = ⨿_i (U∩V_i), whose components are open in U∩V. This argument concerns
these disjoint open pieces, without claiming they are connected components.

Apply these isomorphisms, together with the homology isomorphisms induced
by r, f_i, and o_i, to the exact sequence. Functoriality of singular homology
and the two attachment squares show that its left arrows become L_2 and
L_1 as defined above. For example, the U component sends a tuple t to the
sum of its component inclusions, which becomes Σ_i (a_i)_*(t_i) in R;
the V component becomes the negative tuple (−(b_i)_*(t_i))_i.
The pair-to-X arrows become Q_2 and Q_1, since a component represented in
R maps into X by j and a component represented in F_i maps into X by k_i.
In particular,

    Q_n(u,0) = j_*(u).

Transport the connecting homomorphism into these coordinates and call it
δ: H_2(X) → A_1. Transporting an exact sequence through isomorphisms
preserves exactness: an element maps to zero precisely when its inverse
coordinate does, and an element has a preimage precisely when its inverse
coordinate has one. Consequently we have the exact sequence

    A_2 --L_2--> P_2 --Q_2--> H_2(X) --δ--> A_1 --L_1--> P_1 --Q_1--> H_1(X).

All arrows involving X in this sequence are those of this actual cover.

## Equal-rank algebra and elimination of the filling component

<!-- HC-ADDITION-BEGIN -->
### HC2 — Degree-one surjectivity from vanishing

<!-- HC-ADDITION-END -->
We now use only the displayed exact sequence and the stated algebraic
hypotheses. Since H_1(X) = 0, Q_1 sends every element of P_1 to zero.
Therefore ker Q_1 = P_1. Exactness at P_1 gives im L_1 = P_1, so L_1 is
surjective.

<!-- HC-ADDITION-BEGIN -->
### HC3 — Equal finite free ranks give injectivity

<!-- HC-ADDITION-END -->
A surjective homomorphism between free abelian groups with finite bases of
the same size is injective. Here is a proof including the integral step.
Choose bases and represent the homomorphism by a square integer matrix M.
For each target basis vector choose a preimage, which exists by
surjectivity, and place its coordinates in the corresponding column of an
integer matrix N. Then MN is the identity matrix. Over the rational numbers
this says that the linear map represented by M is surjective. The
finite-dimensional rank-nullity theorem, applied to source and target of
the same dimension, gives a zero kernel over the rationals. If an integral
vector lies in the kernel, regard it as a rational vector; it must be the
zero rational vector, so each of its integer entries is zero. This proves
injectivity over the integers, including the case of rank zero.
The freeness and finite equal rank assumptions in our statement supply
exactly the bases and equal dimensions required for this argument.
Applying it to L_1 shows that ker L_1 = 0.

<!-- HC-ADDITION-BEGIN -->
### HC4 — Vanishing connecting map and pair surjectivity

<!-- HC-ADDITION-END -->
Exactness at A_1 gives im δ = ker L_1 = 0, so δ(x) = 0 for every
x ∈ H_2(X). Exactness at H_2(X) now gives im Q_2 = ker δ = H_2(X).
Thus every x has a preimage (u,v) ∈ B_2 ⊕ C_2.

<!-- HC-ADDITION-BEGIN -->
### HC5 — Signed filling elimination

<!-- HC-ADDITION-END -->
The surjectivity of each (b_i)_* implies that β_2 is surjective: for a
tuple v choose one preimage of each component v_i, and assemble the
finitely many choices into a tuple in A_2. Fix x and (u,v) with
Q_2(u,v) = x. Choose t ∈ A_2 with β_2(t) = −v. The prescribed sign of
L_2 then gives

    (u,v) − L_2(t)
      = (u,v) − (α_2(t), −β_2(t))
      = (u−α_2(t), v+β_2(t))
      = (u−α_2(t), 0).

Exactness at P_2 implies Q_2 L_2 = 0, because every element of im L_2
belongs to ker Q_2. Applying Q_2 to this equality yields

    j_*(u−α_2(t)) = Q_2(u,v) − Q_2(L_2(t)) = x.

This proves the surjectivity of the actual regular inclusion on H_2.
The proof uses no vanishing of H_2(X).

## Identification of the kernel, including local boundary coordinates

<!-- HC-ADDITION-BEGIN -->
### HC6 — Kernel image in both directions and coordinate equivalence

<!-- HC-ADDITION-END -->
First take u ∈ H_2(R) with j_*(u) = 0. The identity Q_2(u,0) = j_*(u)
shows that (u,0) lies in ker Q_2. By exactness at P_2 there is t ∈ A_2
such that

    L_2(t) = (u,0).

Equality of its two components gives α_2(t) = u and −β_2(t) = 0.
Negating the second equality gives β_2(t) = 0. Put d_i = e_i(t_i).
The filling-coordinate identity gives

    φ_i(d_i) = φ_i(e_i(t_i)) = (b_i)_*(t_i) = 0,

so d_i ∈ K_i. The regular-coordinate identity gives

    κ((d_i)_i) = Σ_i ρ_i(e_i(t_i))
               = Σ_i (a_i)_*(t_i) = α_2(t) = u.

Thus ker j_* is contained in im κ.

Conversely, suppose u = κ((d_i)_i), where d_i ∈ K_i for every i.
Define t_i = e_i^{-1}(d_i). Then φ_i(d_i) = 0 and the filling-coordinate
identity imply (b_i)_*(t_i) = 0 for every i. Hence β_2(t) = 0. The
regular-coordinate identity gives α_2(t) = Σ_i ρ_i(d_i) = u. It follows
that L_2(t) = (u,0). Applying Q_2 and using Q_2 L_2 = 0 gives

    j_*(u) = Q_2(u,0) = Q_2(L_2(t)) = 0.

Therefore im κ is contained in ker j_*, proving equality and the stated
elementwise equivalence. More explicitly, the coordinate map

    ker β_2 → ⊕_i K_i,       t ↦ (e_i(t_i))_i

is an isomorphism: its inverse is (d_i)_i ↦ (e_i^{-1}(d_i))_i, membership
in each kernel follows from φ_i e_i = (b_i)_*, and the two compositions
are identity maps component by component. Under this isomorphism, the
restriction of α_2 is precisely κ. This also explains why the kernel
description uses the retained local boundary kernels without changing the
regular map. The kernel argument itself needs neither H_1(X) = 0 nor the
degree-one rank assumption nor filling surjectivity; those inputs were
used to prove the preceding surjectivity conclusion.

## Substitution of the native zero-framing Center

<!-- HC-ADDITION-BEGIN -->
### HC7 — Actual native cover and attachments

<!-- HC-ADDITION-END -->
Take X to be the native zero-framing Center, constructed as the quotient
of its regular piece and its local fillings by the specified attachment
relations. Take U to be its lifted regular patch and V_i its lifted
filling patches, indexed by its three punctures. The retained native cover
data say that these patches are open, that the V_i are pairwise disjoint,
and that U together with all V_i covers X. The patch homeomorphisms give
r and f_i. The native local transition sources give O_i; their retained
homeomorphisms to U∩V_i give o_i. The regular transition and the filling
source inclusion give a_i and b_i. The retained two chart squares say
exactly that these maps satisfy the attachment identities in the theorem.
In particular j is the regular chart followed by inclusion in this native
quotient, rather than a map into any other ambient space.

<!-- HC-ADDITION-BEGIN -->
### HC8 — Native degree-one rank coordinates

<!-- HC-ADDITION-END -->
At zero framing, the retained local overlap identifications intertwine
both attachment maps with their previously computed local coordinates.
Their degree-one homology isomorphisms identify A_1 with the retained
overlap group, a finite free abelian group of rank 9. The shared regular
and filling charts identify P_1 with the retained pair group, also finite
free of rank 9. These identifications transfer freeness and the sizes of
bases to the groups in the native cover. They are local identifications;
no identification of ambient homology is required.

<!-- HC-ADDITION-BEGIN -->
### HC9 — Native boundary coordinates and filling surjectivity

<!-- HC-ADDITION-END -->
For each puncture, compose the retained local overlap identification in
degree two with the retained boundary-coordinate isomorphism. This gives
e_i: H_2(O_i) → D_i. The retained regular and filling retraction identities,
together with the two local attachment identities, give
ρ_i e_i = (a_i)_* and φ_i e_i = (b_i)_*. The retained local calculations
state that each φ_i is surjective in degree two. To check the filling
surjectivity hypothesis explicitly, given y ∈ H_2(F_i), choose d ∈ D_i
with φ_i(d) = y and set t = e_i^{-1}(d). Then
(b_i)_*(t) = φ_i(e_i(t)) = y.

<!-- HC-ADDITION-BEGIN -->
### HC10 — Conditional native conclusion

<!-- HC-ADDITION-END -->
Finally assume, explicitly, H_1(X;ℤ) = 0 for this native zero-framing
Center. Subject to that pending input, all the hypotheses above hold.
The actual regular inclusion therefore induces a surjection onto its
integral H_2, and a regular class maps to zero if and only if it is a sum
of the retained local regular boundary classes whose corresponding
filling classes vanish. This is precisely the image of κ constructed
from those local kernels.

This conditional conclusion ends the argument. It asserts neither cyclic
generation nor annihilation of a generator nor vanishing of H_2. Native
simple connectivity is an intended future source of the H_1 input; it
is not used as an unproved conclusion here and would not alone imply
H_2 vanishing. No statement about H_3 or analytic realization is involved.

## Appendix: fixed-source provenance and remaining boundary

This appendix records formal provenance separately from the ordinary
proof. All inspected production sources were read with `git show` at
commit `beab62967adb7c8418ff0ad8ad34888237800343` in `~/hopf`.
The planning note was `CENTER_NATIVE_H2_FRONTIER.md`, supplied hash
`5f96ba706a97fcad57668eb6623d0310665b7e93a20d7b50dc20690f250133c7`.
It is planning evidence, not the independent mathematical review.

Immediate native coordinate supplier:
`W4W1/CenterChargedAssembly.lean`, inspected lines 350–675, particularly
`localOverlapToLiftedHomeomorph`, `localOverlap_filling_chart_square`,
`localOverlap_regular_chart_square`, `native_leftHomologyMap_in_coordinates`,
`zeroLocalOverlapHomeomorph`, and `zeroLocalOverlap_homology_squares`.
The cover is explicitly assembled there using `partialPatch_univ` and
`liftedFilling_disjoint`. The native regular/right-map identity in the
ordinary proof follows from the definition of the actual inclusion and
the Mayer–Vietoris right map; no old ambient theorem supplies it.

Immediate retained algebra and local-coordinate supplier:
`Hopf/Proof/LCP/IntegralHomology.lean`, inspected lines 1–610, particularly
the `SecondDegree` degree-one freeness and rank results and
`CapElimination.boundaryFillingHomologyMap_surjective`,
`nativeCapKernelEquiv`, and `nativeCapKernelRegularMap_equiv`.
The local boundary equivalences and attachment identities used in the
latter definitions supply precisely the local kernel coordinates recorded
as hypotheses above. Their local geometry is retained, not re-audited.

The old ambient chain in the same source was read only to conserve the
selected argument and signs. Its old H_1 result, `starLeft_one_bijective`,
`regularInclusion_two_surjective`, and `regularInclusion_native_kernel`
are not premises for the native instance. Neither the old ambient H_2
conclusion nor the later `nativeCapKernelRegularMap_two_surjective` is a
premise. No global ambient comparison, sphere recognition, or finished
global theorem is used.

There is no unresolved mathematical implication within the conditional
theorem as stated. The native H_1-zero hypothesis remains pending and
explicit; the retained local data remain inputs. Formal alignment of
the actual native regular inclusion with the right map and of the native
rank coordinates has not been performed in this Stage 1 draft. That is
a later correspondence task, not additional mathematical evidence here.

Only this draft was written. No production files, compiler probes, commits,
decomposition, file placement, or typed ledger were produced. Stop here
for one different-agent ordinary mathematical review.
