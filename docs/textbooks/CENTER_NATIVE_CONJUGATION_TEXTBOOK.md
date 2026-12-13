# Native marked meridian action on the regular lattice

2026-09-19. CANONICAL — independent ordinary GO, no corrections.
This proves exactly two conjugation identities, not lattice collapse,
centrality, generation or triviality of an ambient fundamental group.

## Actual marked objects and retained local equations

### MC0 — actual marked data and exact retained actions

Let M be the zero-framed native glued Center and R its actual regular piece.
Let i:R→M be the actual regular quotient inclusion. The regular family has
its retained lattice L=ℤ⁴, with coordinates numbered 0,1,2,3, and its actual
normalized prequotient regular parameter b_*. Its marked point r_* is the
zero-section point at b_*. Set m_*=i(r_*).

Write ℓ:L→π₁(R,r_*) for the retained marked lattice homomorphism, viewing
the additive lattice multiplicatively in its target. Thus ℓ(v+w)=ℓ(v)ℓ(w).
Concretely ℓ(v) is the class of the regular fibre-period loop

    t ↦ Q(b_*,[t v]),        0≤t≤1,

where Q is the actual regular family quotient and the brackets are the
standard real torus quotient. Both endpoints are r_* because v is integral.
No basis change or new abstract lattice marking is selected here.

Let γ₀,γ₁ be the retained compatible normalized regular-base meridians at
the projection of b_*. Map them through the actual regular zero-section;
write a₀,a₁ for the resulting loop classes in π₁(R,r_*). These are the same
marked regular meridians used in the cusp-product statement. The first
label is 0 (the false label), and the second is 1 (the true label).

The retained REGULAR-piece action equations are, for every v∈L,

    a₀ ℓ(v) a₀⁻¹ = ℓ(A₁v),                            (1)
    a₁ ℓ(v) a₁⁻¹ = ℓ(A₂v).                            (2)

Here vectors are columns and the matrices are exactly

    A₁ = [ 1  0  0  0 ]       A₂ = [ 1  0  0  0 ]
         [ 6  0  1  0 ]            [ 0  0 −1  0 ]
         [−6 −1 −1  0 ]            [−6  1  0  0 ]
         [−2  1  0  1 ],           [ 3  0  1  1 ].

In particular A₁v=(v₀,6v₀+v₂,−6v₀−v₁−v₂,−2v₀+v₁+v₃) and
A₂v=(v₀,−v₂,−6v₀+v₁,3v₀+v₂+v₃). They are not their inverses or
transposes. Equations (1)–(2) are established local regular-family marking
receipts, not statements about an old global filling or global carrier.

All products in these equations use the retained fundamental-group convention.
In that convention a product of loop classes composes in reverse temporal
traversal order. The displayed expression is algebraically aⱼ ℓ(v) aⱼ⁻¹;
we do not reinterpret it as the opposite conjugation using a different
temporal convention.

The meridians in (1)–(2) are already COMPATIBLY NORMALIZED. Their plane
coordinates use the same normalization-reversal flag as the cusp-product
proof, but that adjustment is already incorporated into the chosen loops
and the retained action equations. Thus we neither replace aⱼ by its inverse
again nor invert Aⱼ when mapping (1)–(2) into M. The two labels remain fixed.
No additional choice of orientation, path or free-group generator is made.

## The actual native images and the two assertions

### MC1 — literal native images at the same point

The continuous inclusion i induces the based homomorphism

    f:π₁(R,r_*) → π₁(M,m_*),       f([p])=[i∘p].

This map is based literally: the source endpoint r_* maps to m_*=i(r_*).
There is no separate target marking, path joining two points or basepoint
conjugation hidden in its definition. Define the native lattice image and
native marked meridians by

    Φ(v)=f(ℓ(v)),       x=f(a₀),       y=f(a₁).

These are the same actual inclusion, marked point and lattice image as in
the native cusp-kernel formulation at b_*, and the same marked meridian
images as in the cusp-product formulation. They are not fresh generators
obtained from an abstract isomorphism. We claim, for every v∈L,

    x Φ(v) x⁻¹ = Φ(A₁v),                               (3)
    y Φ(v) y⁻¹ = Φ(A₂v).                               (4)

## Proof by the based inclusion homomorphism

### MC2 — FREE preservation of conjugation

For any group homomorphism f, multiplication is preserved. The inverse is
also preserved: f(g)f(g⁻¹)=f(gg⁻¹)=f(1)=1, so uniqueness of inverse gives
f(g⁻¹)=f(g)⁻¹. Hence mapping a conjugation identity preserves its displayed
factor order. This reasoning needs no commutativity or surjectivity.

### MC3 — first native matrix action

Apply f to the two sides of (1). Using associativity, multiplication and
inverse preservation, together with the definitions of x and Φ, gives

    x Φ(v) x⁻¹
      = f(a₀) f(ℓ(v)) f(a₀)⁻¹
      = f(a₀ ℓ(v) a₀⁻¹)
      = f(ℓ(A₁v))
      = Φ(A₁v).

Every term lies in π₁(M,m_*), because (1) was an equation at r_* and f
has that exact based source. This proves (3).

### MC4 — second native matrix action

Apply the SAME f to (2), without changing its point or normalization:

    y Φ(v) y⁻¹
      = f(a₁) f(ℓ(v)) f(a₁)⁻¹
      = f(a₁ ℓ(v) a₁⁻¹)
      = f(ℓ(A₂v))
      = Φ(A₂v).

This proves (4) at the same m_*. Since v was arbitrary, both identities hold
for the entire retained lattice. Nothing about injectivity of Φ or triviality
of any of its values follows from this proof alone.

## Ownership, limits and bounded provenance

Preservation of conjugation by a group homomorphism is FREE algebra. Choosing
the actual regular marking, the two retained action equations and the native
inclusion is CHARGED substitution. No new generic helper family or formal
placement is chosen by this ordinary proof.

Neither regular-inclusion surjectivity nor cusp kernel/product relations,
ambient commutativity, elliptic powers, old global pi1 or zeroComparison,
H1–H3 or recognition is an input. Lattice cyclicity/centrality and eventual
generator elimination are later consumers, not conclusions asserted here.
Substantial retained regular-family geometry remains as the explicit input
(1)–(2); it is not reconstructed or audited transitively here.

Immediate source provenance, separate from the ordinary argument:

- BoundaryTopology12686–12726 defines the actual normalized marked point,
  lattice homomorphism and zero-section images of compatible meridian paths.
- BoundaryTopology12767–12789 gives the TWO REGULAR-piece equations (1)–(2).
  The author handoff's approximate12933–12940 locations are their OLD global
  counterparts, not suppliers to this proof. Those global statements are
  neither invoked nor transported to the native carrier.
- BoundaryTopology12518–12543 identifies the compatible source lattice action
  on the first/second generator with left multiplication by A₁/A₂ respectively.
  The compatible generator definition9273 fixes the labels; normalization is
  already part of the compatible regular marking, not a new sign choice here.
- FiniteCore290–294 supplies the exact matrix entries displayed above.
- The native regular inclusion and variable lattice image are the actual
  objects already used by the native group work; the theorem uses only the
  inclusion itself, not its newly proved surjectivity or kernel result.

No Lean signatures, API design, probes/compiler/build/closure, production
edit, other relation proof, child or /tmp. Stop at this DRAFT for one
different-agent ordinary mathematical review.

## Canonical acceptance metadata

Independent ordinary GO/no corrections in CENTER_NATIVE_CONJUGATION_REVIEW.md,
SHA2569d9c492878c964a57a119e85910fd2fd25ff5c0d3b626d3c7d0a0d011bbef0f4,
accepted by root. Original draft preserved byte-for-byte as
CENTER_NATIVE_CONJUGATION_TEXTBOOK_REVIEWED_DRAFT.md,
SHA256687d4f5e059eb9285563d63333786015b8ca0f40be40b4c17bc552df68619b50.
Only opening status, MC0–MC4 headings and this acceptance block differ.
The historical final DRAFT sentence is retained, superseded by this acceptance.
Full proof, matrices, conventions, both calculations and provenance are unchanged.
Additive axes2–3 are in CENTER_NATIVE_CONJUGATION_DECOMPOSITION.md;
placement and typed alignment remain separate later stages.
