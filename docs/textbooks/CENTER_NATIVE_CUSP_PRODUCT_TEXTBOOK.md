# Native cusp meridian product — ordinary proof

2026-09-19. CANONICAL — independent ordinary GO, no mathematical corrections.
Ground: 55b5136dd018fa05ea258aae9ce295afe79581ee.
This proves only the product relation for the actual two normalized marked
regular meridians in the zero-native Center. It proves neither generation nor
simple connectivity and does not assume ambient commutativity.

## Statement and actual maps

### CP0 — retained local data and actual native gluing equality

Let M be the zero-native Center, R its retained regular piece, and C its
retained cusp filling. Write i_R:R→M and i_C:C→M for their actual quotient
inclusions. Let B be the regular part of the compactified base, and let
σ:B→R be the actual regular zero-section. The cusp base chart identifies its
open patch with Dρ={z∈ℂ:|z|<ρ}, where ρ>0 is the chosen cusp-cover radius.
Write j:Dρ→(compactified base) for the inverse chart. Then j(z) belongs to B
exactly when z≠0. Write c:Dρ→C for the local cusp zero-section.

The retained LOCAL attachment T, on its open source in C, has the following
specific property: for z∈Dρ with z≠0, c(z) is on the source and

    T(c(z))=σ(j(z)).                                      (1)

Here j(z) on the right is regarded as a point of B. At zero shear the actual
native attachment agrees with this same local attachment on its source.
Consequently the defining native quotient identification gives

    i_C(c(z))=i_R(σ(j(z)))  for 0<|z|<ρ.                 (2)

Equation (2) is obtained directly from (1) and the native quotient relation;
it is not transported from an old ambient space.

### CP1 — plane coordinates and actual marked target

Put P=ℂ\{0,1}, with marked point p=1/2. Let Q be the retained regular base
quotient, h:Q→P its specified plane homeomorphism, and β:Q→B its specified
identification with the regular base patch. Thus b=β∘h⁻¹:P→B. The regular
zero-section in Q coordinates is σ_Q=σ∘β. The normalized marked regular
basepoint q_* satisfies h(q_*)=p. In particular, the marked point of R is
r_*=σ_Q(q_*)=σ(b(p)); our ambient basepoint is m_*=i_R(r_*).

Let γ₀ and γ₁ be the retained compatible normalized regular-base meridian
loops at q_*. Their actual marked regular loops are σ_Q∘γ₀ and σ_Q∘γ₁,
not arbitrary generators selected by a group isomorphism. Define x and y
to be their images under i_R, as based homotopy classes at m_*.
The assertion is x y=1 in π₁(M,m_*), with first index 0 followed by index 1
in the retained multiplication convention.

## Retained base geometry and orientation

### CP2 — specified meridians and common normalization flag

The plane meridians μ₀,μ₁ are the specified positive loops at p. More
explicitly, μ₀ traverses the upper half-circle from 1/2 to −1/2 around 0,
then returns along the reverse lower half-circle. The loop μ₁ traverses
the lower half-circle from 1/2 to 3/2 around 1, then returns along the
reverse upper half-circle. These are the actual positively oriented marked
loops, not freely chosen conjugate meridians.

The common normalization-reversal flag ε has the retained meaning
ε=true precisely when the normalization orientation is positive. Its
coordinate receipt states, at the same marked point p,

    [h∘γⱼ]=[μⱼ]       if ε=false,
    [h∘γⱼ]=[μⱼ]⁻¹    if ε=true,     j=0,1.              (3)

Both indices use the SAME flag. It reverses the individual loops, not their
labels, and it does not silently reverse the order of a product. We will
handle both cases; no evaluation of the flag is required.

### CP3 — specified tail and ordered outer-circle relation

For any R₀≥2 put

    o=1/2−iR₀,
    a(t)=1/2−iR₀t,
    ℓ(t)=1/2+R₀ exp(i(−π/2+2πt)),   0≤t≤1.

Thus a is the specified tail from p to o, and ℓ is the positive outer
circle based at o. The tail has real part 1/2 and avoids both punctures;
the circle has radius at least 2 about 1/2 and also avoids them. If ⋆
denotes traversal in the displayed temporal order, the retained BASE
outer-circle relation is exactly

    [a⋆ℓ⋆a⁻¹]=[μ₀][μ₁] in π₁(P,p).                   (4)

We use (4) with its stated order and based tail, not an unbased or
orientation-free boundary relation. This relation belongs entirely to
the twice-punctured base and is an input, not an ambient product theorem.

### CP4 — exterior radius and cusp domain

The cusp chart contains the point at infinity of the compactified base.
Under the specified compactification coordinate h, its inverse image
therefore contains {|z|≥A} for some A>0. This is the retained base exterior
neighborhood receipt. Choose R₀=max(2,A+1). Since
|ℓ(t)|≥R₀−1/2>A, b(ℓ(t)) lies in the cusp patch for every t. It is still
regular, since ℓ(t)∈P. No assertion that the whole tail a lies in the cusp
patch is needed or made.

## Local disc contraction inserted into the native Center

### CP5 — based contraction in the full local disc

Let z(t) be the cusp-chart coordinate of b(ℓ(t)). It is a continuous loop
in Dρ\{0}, based at z₀, because b(ℓ(t)) is simultaneously regular and in
the cusp patch. The inverse chart gives j(z(t))=b(ℓ(t)) pointwise,
including at t=0 and t=1. Define

    H(u,t)=(1−u)z(t)+u z₀,     0≤u,t≤1.

The open disc is convex, so H takes values in Dρ. For example its norm is
at most (1−u)|z(t)|+u|z₀|<ρ; the endpoint values u=0,1 also satisfy the
strict inequality. It is continuous, H(0,t)=z(t), H(1,t)=z₀, and
H(u,0)=H(u,1)=z₀. It may pass through zero; that is permitted in the
LOCAL cusp filling, and is precisely why the full disc is used.

### CP6 — native insertion and exact endpoint identification

Compose H with c and then i_C. This gives a homotopy in M with fixed
endpoints i_C(c(z₀)). By (2), its initial loop is pointwise
i_R(σ(b(ℓ(t)))); its terminal loop is constant at
i_R(σ(b(o))). The same equality at t=0,1 identifies the basepoint, so
this is a based nullhomotopy of the actual regular zero-section outer
loop, with no extra basepoint path or conjugation inserted.

### CP7 — whisker by the same mapped tail

Set S=i_R∘σ∘b:P→M and A₀=S∘a, a path from m_* to S(o).
The preceding paragraph contracts S∘ℓ at S(o). Keep A₀ and its reversed
path fixed on the two sides of this homotopy. It contracts

    A₀⋆(S∘ℓ)⋆A₀⁻¹

to A₀⋆constant⋆A₀⁻¹, which is based homotopic to A₀⋆A₀⁻¹ and hence to
the constant loop at m_*. The last cancellation is the usual path
followed by its reverse contraction. The tail is EXACTLY the image of
the specified base tail under the regular zero-section and i_R; it is
not a newly selected path in M. Continuity of these actual maps ensures
all mapped paths and homotopies exist.

### CP8 — functorial ordered product

Thus S_*([a⋆ℓ⋆a⁻¹])=1. Apply the induced group homomorphism S_* to (4).
With U=S_*([μ₀]) and V=S_*([μ₁]) the result is

    U V=1.                                                (5)

## Identification with the marked meridians and reversal

### CP9 — actual marked coordinate identification

For every q∈Q there is the literal coordinate equality

    S(h(q))=i_R(σ(β(h⁻¹(h(q)))))=i_R(σ_Q(q)).

At q=q_* this identifies S(p) with the actual m_*; along each γⱼ it
identifies the entire mapped loop, including its endpoints. Applying
based homotopy functoriality to (3) therefore gives x=U,y=V if ε=false,
and x=U⁻¹,y=V⁻¹ if ε=true. This uses actual coordinate maps and their
inverse identities, not an arbitrary abstract fundamental-group equivalence.

### CP10 — both reversal cases and final group cancellation

If ε=false, (5) is already x y=1. If ε=true, multiply (5) on the left
by U⁻¹ to obtain V=U⁻¹. Then

    x y=U⁻¹V⁻¹=U⁻¹(U⁻¹)⁻¹=U⁻¹U=1.

In particular we have not replaced U⁻¹V⁻¹ by (UV)⁻¹; that substitution
would have the wrong order without justification. No factors have been
swapped and no ambient commutativity has been assumed. This proves the
claimed product of the two actual normalized marked native meridians.

## Scope and mathematical ownership

Convex-disc based contraction, mapping and whiskering homotopies,
functoriality of π₁, and the final cancellation are FREE mathematics.
The chosen local zero-sections and attachment identity, native quotient
inclusions, specific base charts, exterior neighborhood and based outer
relation, and normalized coordinate receipt are the CHARGED substitutions.
Neither regular-surjectivity nor cusp lattice-kernel collapse is a premise.
No old global product theorem, global section, comparison, elliptic power
relation, ambient commutativity, homology vanishing or recognition is used.

## Separate bounded provenance appendix

All following locations are in the ground tree; they identify the retained
inputs, not a proposed formal interface or placement design.

- BoundaryTopology.lean 11396: CuspQuotient.discLoopContraction; 11433–11481:
  cuspZeroSection, continuity and overlap membership; 11497–11533:
  overlapCoordinate and inverse-chart/nonzero receipts; 11718–11743:
  overlap_cuspZeroSection, a LOCAL equality with regularZeroSection.
- CenterFamily.lean 331: localOverlap_zero_eqOnSource; CenterChargedAssembly.lean
  457–470: native localOverlap_regular_chart_square and its quotient relation.
  These supply the native equality (2), not the old inclusion at 11748.
- BoundaryTopology.lean 6518–6592: plane point and based positive meridians;
  7990–8007 and 12458–12486: normalization flag and the compatible coordinate
  class receipt; 12692–12729: actual marked point, section and meridian loops.
- BoundaryTopology.lean 19981–20031 and 20209–20220: actual outer circle/tail;
  20323–20333: positiveOuterMeridian_class_eq; 20345–20461: planeToRegularBase,
  exterior bound and circle-in-cusp base receipts. These statements concern
  only the base, not an old ambient fundamental group.
- Old planeSection/extendedSection and PiOne product statements were inspected
  only to distinguish their targets and are NOT inputs. The native S and
  i_C∘c above are defined directly from the actual native inclusions.

No code, signatures, probes, builds, closure measurement or source edits.

## Canonical acceptance and additive review clarifications

Independent ordinary GO/no mathematical corrections:
CENTER_NATIVE_CUSP_PRODUCT_REVIEW.md,
SHA256136ab97abe785f725772a6d8528c483a339deea503a1231785e6bcb5c181d86b.
Original reviewed draft preserved byte-for-byte as
CENTER_NATIVE_CUSP_PRODUCT_TEXTBOOK_REVIEWED_DRAFT.md,
SHA256cb0920cf58a99e7ab4c67ffc70be609e5211912693dbd9db57cf7370b8c5767e.
Only status, CP0–CP10 headings and this final additive block differ.

Temporal traversal ⋆ is distinct from the retained algebraic multiplication:
the latter composes loop classes in reverse temporal order. False then true
in (4) is the algebraic label order, not a temporal-concatenation assertion.
The common reversal preserves labels. Its final inference uses V=U inverse,
not an unjustified swap of factors or ambient commutativity.

The generic twice-punctured-plane based outer-circle relation is FREE,
regardless of its retained source's historical namespace. The original
ownership paragraph's CHARGED substitutions mean applying that relation to
the chosen native/base maps, not classifying the generic theorem as CHARGED.
Convex contraction, homotopy functoriality/whiskering and group reasoning
remain FREE; specific native/local coordinate and geometry inputs are CHARGED.
No new mathematical correction, placement or formal interface is added.
