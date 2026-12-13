# Relative disk lifting through a positive dimension

Reviewed canonical proof, 2026-09-18. Independent GO without corrections:
CENTER_ALL_DISK_LIFT_REVIEW.md, reviewed draft SHA-256
4620d63dc0b61d99f11c4896c30beda211e0487f15571d78ff1dd324fbf53176.
Only status metadata changed; mathematical text is preserved verbatim. Notes only.

## Statement

Let n>0 be an integer, let X,Y be path-connected topological spaces, choose
x₀∈X, and let F:X→Y be continuous. Assume

\[
\pi_k(X,x)=0\quad(x\in X,\ 0<k<n),\qquad
\pi_k(Y,y)=0\quad(y\in Y,\ 0<k<n),
\]

and assume that F_*:π_n(X,x₀)→π_n(Y,F(x₀)) is surjective.

For every finite-dimensional real normed vector space V with dimension m≤n,
let D be its closed unit ball and S its unit sphere. Given continuous
a:S→X, u:D→Y and H:I×S→Y, I=[0,1], with

\[
H(0,s)=F(a(s)),\qquad H(1,s)=u(s),
\]

there exist continuous v:D→X and G:I×D→Y such that

\[
v(s)=a(s),\quad G(0,z)=F(v(z)),\quad G(1,z)=u(z),\quad G(t,s)=H(t,s)
\]

for every s∈S, z∈D and t∈I. In particular the prescribed side is retained
pointwise. Surjectivity is assumed only at x₀, not at every source basepoint.

## Proof

Fix V,a,u,H. Since m≤n, either m<n or m=n.

Suppose first that m<n. Set d=n−1. Positivity of n gives d≥0 and d+1=n;
integrality of m<n gives m≤d. We use the reviewed low-dimensional lifting
result in its precise form: for path-connected spaces, a chosen source point,
a continuous map, source homotopy groups vanishing at all basepoints in
degrees 0<k<d and target homotopy groups vanishing at all basepoints in
degrees 0<k<d+1, every disk of dimension at most d admits a lift up to disk
homotopy with any compatible prescribed side, retaining that side exactly.

Its source condition follows here because 0<k<d implies 0<k<n. Its target
condition is exactly the given target condition, since d+1=n. Both path-
connectivity assumptions and the chosen point x₀ are already among our inputs.
Apply that result to F,V,a,u,H. It gives v and G with all four required
equations. The top homotopy-group surjectivity assumption is not used in this
case.

Now suppose m=n. Finite-dimensional real normed spaces of equal dimension
are continuously linearly isomorphic: choose a linear isomorphism, and finite-
dimensionality makes it and its inverse continuous. Since Rⁿ has dimension n,
this supplies a continuous linear isomorphism from V to Rⁿ.

We also use the following boundary-nullhomotopy fact: if a space is path-
connected and its homotopy groups vanish at every basepoint in degrees
0<k<r, then any map from the unit sphere of a finite-dimensional real normed
space of dimension at most r to that space is homotopic to the constant map
at any chosen point. Apply it with r=n, target X, map a and chosen point x₀.
The dimension condition is m=n≤n, and its connectivity and vanishing inputs
are precisely our source assumptions. We therefore obtain a nullhomotopy of
a to the constant map at x₀.

Finally use prescribed-side top-dimensional disk lifting in its exact form:
for a positive integer n, a continuous map F with chosen source point and
surjective induced π_n map there, an identified n-dimensional normed disk,
a source boundary map supplied with a nullhomotopy to that point, and compatible
target disk map and boundary homotopy H, there are v,G extending the boundary
and joining F∘v to the target disk map with side exactly H. This result is valid
for arbitrary topological source and target spaces; it needs no extra
connectivity or separation assumptions.

All these inputs have now been supplied: the coordinate isomorphism, the
nullhomotopy, our given surjectivity, and a,u,H with their endpoint equations.
Its conclusion is exactly the four equations required here. The theorem's
exact-side conclusion is used as stated; no equality of merely homotopic
parametrized sides is inferred.

These two cases exhaust m≤n. When n=1, the first case has m=0 and d=0:
the boundary sphere is empty, the disk is a point, and the low-dimensional
result uses a constant lift at x₀ and target path connectivity. All positive-
degree vanishing ranges are empty. In the second case m=1, source path
connectivity supplies the boundary nullhomotopy, and surjectivity on π₁ gives
the top-dimensional result. Thus n=1 requires no omitted vanishing condition.
The theorem is stated only for n>0: the top-dimensional supplier and the
identity (n−1)+1=n used above have that restriction. No n=0 assertion follows
from this argument. ∎

## Source appendix (outside the mathematical proof)

Existing dimension split: `TopCellLifting.sphereMap_relativeDiskLifting_six`,
`Hopf/Proof/Recognition.lean:537–549` at baseline
`068ab07ce4cbcdbb84108d28671856f4d56430d1`; source file SHA-256
`4ae6417308e204286eafb46ff0e5da29c5683669cbd1c637590553c0c537c2dd`.
This draft parameterizes that split and supplies its same boundary and
coordinate inputs explicitly; it does not introduce a new proof architecture.

The low-dimensional input is the independently reviewed mathematics in
CENTER_LOW_DISK_LIFT_TEXTBOOK.md, canonical SHA-256
`7947acb357903f25c64c060a34ce0eff8cc7268471166f1277f6b53980bf97db`.
Its separate production package is in progress when this draft is written;
ordinary mathematical availability is not a claim of a green Lean declaration.

Existing boundary supplier: `Sphere.boundary_homotopic_const_of_pi`,
`Lib/Topology/Homotopy/CellFilling.lean:98`. Coordinate supplier:
`FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq`, Mathlib
`Topology/Algebra/Module/FiniteDimension.lean:412`.
Committed top supplier: `TopCellLifting.exists_disk_lift_of_boundary_nullhomotopic`
in `Lib/Topology/Homotopy/BasedDiskLifting.lean` (pass12). Its reviewed ordinary
source is CENTER_TOP_DISK_LIFT_TEXTBOOK.md, canonical hash
`2760e0debf386e226bceb8752620cff37f0fd961a069cc73b540d367b4f8b444`.

The conclusion is the ordinary content of `FiniteCells.RelativeDiskLifting F n`.
Existing interfaces have universe-zero X,Y,V; typed alignment is later work.
No native sphere map, its surjectivity receipt, finite-cell construction or final
recognition result is supplied here. This author draft needs independent math
review. No typed ledger, Lean code/probes/builds or production edits performed.
