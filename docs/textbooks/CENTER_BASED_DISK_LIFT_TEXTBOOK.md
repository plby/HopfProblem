# Based disk lifting from surjectivity on a homotopy group

Reviewed canonical ordinary proof, 2026-09-18. One existing lemma, prepared in notes only.
Independent mathematical GO without corrections: CENTER_BASED_DISK_LIFT_REVIEW.md,
reviewing draft SHA-256 809fd025b3ba27ba482e2f68dcef09b9377547542bb55dad51960692474f52bb.
Only this status metadata changed after review; statement, background and proof are unchanged.
No implementation is authorized by this document, and no downstream recognition assertion is part of it.

## Statement and background

Let n be a positive integer, let X and Y be topological spaces, let x be a point
of X, and let F : X → Y be continuous. Assume that the induced homomorphism

\[
F_*:\pi_n(X,x)\longrightarrow\pi_n(Y,F(x))
\]

is surjective. Let V be a finite-dimensional real normed vector space supplied
with a continuous linear isomorphism V ≅ Rⁿ. Write

\[
D=\{z\in V:\|z\|\leq1\},\qquad
S=\{z\in D:\|z\|=1\}.
\]

If u : D → Y is continuous and u(z)=F(x) for every z∈S, then there is a
continuous v : D → X such that v(z)=x for every z∈S and F∘v is homotopic to u
relative to S. Explicitly, there is a continuous K : [0,1]×D → Y satisfying

\[
K(0,z)=F(v(z)),\quad K(1,z)=u(z),\quad
K(t,z)=F(x)\ \text{for all }t\in[0,1],\ z\in S.
\]

We use the cube definition of the homotopy group: with I=[0,1] and
∂Iⁿ the set of cube points having at least one coordinate equal to 0 or 1,
π_n(X,x) consists of continuous maps p : Iⁿ → X that equal x on ∂Iⁿ,
modulo homotopies keeping ∂Iⁿ at x. In this model the induced map F_* sends
[p] to [F∘p]. Only surjectivity of this map of classes is used.

The standard disk–cube homeomorphism for finite-dimensional real normed spaces
supplies a homeomorphism e : D → Iⁿ with e(S)=∂Iⁿ. This fact applies here
because the supplied linear isomorphism identifies V with an n-dimensional
real coordinate space. It is the usual radial identification of norm balls,
followed by the affine identification of the centered cube with Iⁿ. In
particular, z∈S if and only if e(z)∈∂Iⁿ, and w∈∂Iⁿ implies e⁻¹(w)∈S.

## Proof

Define q : Iⁿ → Y by q(w)=u(e⁻¹(w)). This map is continuous, being the
composition of two continuous maps. If w∈∂Iⁿ, then e⁻¹(w)∈S, so the hypothesis
on u gives q(w)=F(x). Thus q represents a class in π_n(Y,F(x)).

Surjectivity of F_* gives a class a∈π_n(X,x) with F_*(a)=[q]. Choose a
continuous representative p : Iⁿ → X of a; by the definition of this homotopy
group, p equals x on ∂Iⁿ. Since F_* is induced by composition, the equality of
classes says [F∘p]=[q]. By the definition of equality in these homotopy classes,
there is a continuous H : I×Iⁿ → Y such that

\[
H(0,w)=F(p(w)),\qquad H(1,w)=q(w),\qquad
H(t,w)=F(x)\quad(w\in\partial I^n).
\]

Set v(z)=p(e(z)). This is continuous. If z∈S, then e(z)∈∂Iⁿ and hence
v(z)=p(e(z))=x, as required.

Finally set K(t,z)=H(t,e(z)). The map (t,z)↦(t,e(z)) is continuous because
both its coordinate maps are continuous, so K is continuous. Its endpoints
satisfy

\[
K(0,z)=F(p(e(z)))=F(v(z)),
\qquad
K(1,z)=q(e(z))=u(e^{-1}(e(z)))=u(z).
\]

For z∈S, the point e(z) belongs to ∂Iⁿ, and therefore K(t,z)=F(x) for every t.
Thus K is the promised homotopy relative to S. ∎

## Source and census appendix (outside the mathematical proof)

Repository: `~/hopf`, branch `center-solution`.
Inspected commit: `da0beb07564ec0d23f55f3a2fb0b6310cc476e84`.
Source: `Hopf/Proof/Recognition.lean`, lines 440–484,
`BasedDiskLifting.exists_based_disk_lift`.
SHA-256 of that source file at inspection:
`a5f9637e9dd7b39a0e144f663c10f6c83e71ee0a9b935fc4468a2195c4c634a1`.

This proof preserves the source's sequence: disk-to-cube map, preimage homotopy
class, chosen representative and relative cube homotopy, pullback to the disk,
then boundary and endpoint checks. The original spaces, basepoint and map are
replaced by parameters; the original bijectivity theorem contributes only its
surjectivity half. The dimension generalizes from six to positive n because
the used disk–cube and induced-homotopy-map interfaces already support it.

The disk–cube background is supplied by
`Lib/Topology/Homeomorph/DiskCube.lean`; cube homotopy classes and induced maps
are supplied by the existing Mathlib/Lib interfaces recorded in
`CENTER_BASED_DISK_EXTRACTION_CANDIDATE.md`. Candidate note SHA-256:
`3fac8e8a560147d41b46dbfffefcb628a520720886b7e0faabfaaea17a3cc2a6`.
This draft adds no CW, manifold, homology, sphere, or recognition hypothesis.
No production file, Lean probe, or build was created for this preparation.
