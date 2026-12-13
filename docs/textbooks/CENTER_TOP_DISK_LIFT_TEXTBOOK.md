# Disk lifting with prescribed boundary homotopy

Reviewed canonical proof, 2026-09-18. Independent mathematical GO without corrections:
CENTER_TOP_DISK_LIFT_REVIEW.md, reviewed draft SHA-256
96773c255359d886352139ec71c65a7df4fb6171190e47d94211218c71dd7e83.
Only status metadata changed after review; mathematical text is preserved verbatim. Notes only.
This is one existing argument with parameters, not an all-dimensional lifting
or recognition theorem.

## Statement and background

Let n>0, let X,Y be topological spaces, x₀∈X, and F:X→Y continuous. Suppose
F_*:π_n(X,x₀)→π_n(Y,F(x₀)) is surjective. Let V be a finite-dimensional real
normed space supplied with a continuous linear isomorphism V≃Rⁿ. Write D for
its closed unit ball and S for its unit sphere, regarded as the boundary of D.
Let a:S→X and u:D→Y be continuous. Supply a homotopy from a to the constant
map c(s)=x₀, and a continuous H:I×S→Y, where I=[0,1], satisfying
H(0,s)=F(a(s)) and H(1,s)=u(s).

Then there are continuous v:D→X and G:I×D→Y such that

\[
v(s)=a(s),\quad G(0,z)=F(v(z)),\quad G(1,z)=u(z),\quad G(t,s)=H(t,s)
\]

for z∈D, s∈S and t∈I. The last equality prescribes the side pointwise, not
merely up to homotopy.

Use compact-open mapping spaces C(D,Z) and C(S,Z). Their paths correspond to
continuous homotopies because D and S are compact Hausdorff. Restriction to S
and postcomposition with a continuous map are continuous. A path P lies over
a boundary path A when P(t)|S=A(t) for every t. Write P⁻¹ for reversal and
P·Q for concatenation traversing P first and Q second, with the usual half-
interval parametrization. Parentheses matter for these parametrized paths.

The based-disk lifting theorem already reviewed supplies this input: if
u₀:D→Y equals F(x₀) on S, then there is p:D→X equal to x₀ on S and a homotopy
from F∘p to u₀ fixed at F(x₀) on S. Its hypotheses are exactly the dimension,
coordinate identification and surjectivity hypotheses above.

## Proof

Reverse the supplied nullhomotopy of a to obtain a path A from c to a in
C(S,X). Postcomposing gives a path FA from F∘c to F∘a in C(S,Y). Regard the
prescribed homotopy H as a path h from F∘a to u|S in that same mapping space.
Define k=h⁻¹·(FA)⁻¹, a path from u|S to F∘c.

We use boundary transport in its precise ordinary form: for a continuous
disk map f:D→Z and a path B in C(S,Z) starting at f|S, there are a continuous
disk map g and a path P from f to g in C(D,Z) with P(t)|S=B(t) at every t,
and hence g|S=B(1). This is the homotopy extension property of the disk and
its boundary, and applies to every topological target Z.
Apply it to u and k. Obtain u₀:D→Y and a path E from u to u₀ over k.
Its final restriction is u₀|S=F∘c, so u₀ equals F(x₀) on the whole boundary.

Apply based-disk lifting to u₀. Obtain p:D→X with p|S=c, and a homotopy from
F∘p to u₀ which is fixed on S at F(x₀). Regard that homotopy as a path B
from F∘p to u₀ in C(D,Y). Its restriction path is the constant path at F∘c.

Apply boundary transport again, now to p and A. It gives v:D→X and a path P
from p to v with P(t)|S=A(t). In particular v|S=a. Postcomposition gives a
path FP from F∘p to F∘v, and its restriction at time t is FA(t): both are
the function s↦F(P(t)(s)).

Consequently the concatenated path

\[
R=(FP)^{-1}\cdot(B\cdot E^{-1})
\]

runs from F∘v to u in C(D,Y). Restriction commutes pointwise with reversal
and concatenation, so R lies over the parametrized boundary path

\[
Q=(FA)^{-1}\cdot\bigl(\operatorname{const}_{F\circ c}\cdot k^{-1}\bigr).
\]

In particular this restriction is Q, not yet h. We use the following path
normalization fact: for paths α:b₀→b₁ and β:b₁→b₂ in any topological space,
the path

\[
\alpha^{-1}\cdot\bigl(\operatorname{const}_{b_0}\cdot
 (\beta^{-1}\cdot\alpha^{-1})^{-1}\bigr)
\]

is homotopic to β through paths with the same two endpoints. Reversal changes
the inner path into α·β; removal of the constant segment, reassociation and
cancellation of α⁻¹·α are endpoint-fixed path homotopies, not equalities of
parametrized paths. Applying this fact with α=FA and β=h gives an endpoint-
fixed path homotopy from Q to h.

Finally use side rectification in this exact form: given a path R:f→g in
C(D,Z), its pointwise restriction path Q in C(S,Z), another path h with the
same endpoints, and an endpoint-fixed path homotopy Q≃h, there is a continuous
homotopy G:I×D→Z from f to g whose restriction to I×S is exactly h. This is
the relative homotopy extension property for the cylinder: extend the change
of side over a second homotopy parameter while keeping {0,1}×D fixed, then
take its final slice. The disk-cylinder boundary pair has this property for
arbitrary topological Z. Thus endpoints remain f and g while the final side
is h, rather than merely a homotopic representative of h.

Apply side rectification to R,Q,h and their endpoint-fixed path homotopy.
The resulting G has endpoints F∘v and u and satisfies G(t,s)=h(t)(s)=H(t,s)
for every t,s. Together with v|S=a this proves all four claimed equations. ∎

## Source appendix (outside the mathematical proof)

Source argument: `Hopf/Proof/Recognition.lean:544–613`,
`TopCellLifting.exists_top_disk_lift`, inspected at baseline
`e163dd50ddb6a864a3caeccee6913b4bf7681632` before concurrent pass11 shortening.
Source file SHA-256:
`a5f9637e9dd7b39a0e144f663c10f6c83e71ee0a9b935fc4468a2195c4c634a1`.
Line numbers can shift when the preceding based-disk proof is extracted.

Existing general suppliers are in `Lib/Topology/Homotopy/CylinderHEP.lean`:
`BoundaryPathTransport.exists_transport` (373),
`MappingPaths.normalization_cancellation` (360),
`SideRectification.exists_rectification` (535), with its mapping-space path
and restriction helpers. Based-disk input is the reviewed
CENTER_BASED_DISK_LIFT_TEXTBOOK.md (canonical hash
`f2512d20a0fc32f3916c3e2767cedb991d35bb9c508c077abdcb94fd96dc1085`),
whose implementation is pass11 in progress when this draft is authored.

The only construction-specific initial input replaced beyond F,X,Y,x₀,n is
the old sphere boundary-nullhomotopy supplier: here the nullhomotopy is explicitly
given. No assertion that all boundary maps into X are nullhomotopic is made.
No connectivity condition on Y, sphere-map construction, lower-dimensional
lifting, relative-cell theorem or recognition consequence is added. This is
an author draft for independent mathematical review, not a typed ledger or
an interface certificate. No Lean code, probes, builds or source edits performed.
