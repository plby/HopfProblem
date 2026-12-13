# Relative disk lifting from homotopy-group vanishing

Reviewed canonical proof, 2026-09-18. Independent GO without corrections:
CENTER_LOW_DISK_LIFT_REVIEW.md, reviewing draft SHA-256
81f4ad8c1a46b8165f4bea4d627538b3d8f5dcbc65896910457c19e38f8d2140.
Only reviewed-status metadata changed; mathematical text is preserved verbatim. One short
assembly of existing extension and filling results; notes only.

## Statement and background

Let d be a nonnegative integer. Let X,Y be path-connected topological spaces,
choose x₀∈X, and let F:X→Y be continuous. Suppose that

\[
\pi_k(X,x)=0\quad(x\in X,\ 0<k<d),\qquad
\pi_k(Y,y)=0\quad(y\in Y,\ 0<k<d+1).
\]

For every finite-dimensional real normed vector space V with dimension m≤d,
write D for its closed unit ball and S for its unit sphere, included in D.
Given continuous maps a:S→X, u:D→Y, and H:I×S→Y, where I=[0,1], with

\[
H(0,s)=F(a(s)),\qquad H(1,s)=u(s),
\]

there are continuous v:D→X and G:I×D→Y satisfying

\[
v(s)=a(s),\quad G(0,z)=F(v(z)),\quad G(1,z)=u(z),\quad G(t,s)=H(t,s).
\]

These statements hold for every z∈D, s∈S and t∈I. In particular the prescribed
side is recovered exactly, not just up to homotopy. No assumption about an
induced homomorphism of homotopy groups is made.

We use two established extension facts for finite-dimensional normed disks.
First, if Z is path-connected and its based homotopy groups vanish in degrees
0<k<r at every basepoint, then every map from the boundary of a disk of
dimension at most r into Z extends continuously across the disk, with any
chosen point z₀∈Z as the value at the disk center. This includes r=0: the
zero-dimensional disk is a point and its sphere is empty.

Second, under the same hypotheses on Z, suppose a disk has dimension m with
m+1≤r. Given continuous disk maps f,g into Z and a continuous boundary
homotopy J with J(0,s)=f(s), J(1,s)=g(s), there is a continuous homotopy of
the entire disk from f to g with side exactly J. A point z₀∈Z may be chosen
as input to this filling construction. This is the cylinder-filling form of
boundary extension: glue f,g,J on the boundary of I×D, identify that cylinder
with a disk of dimension m+1 together with its boundary, and extend the glued
boundary map. Compatibility of the maps at the two corners makes the gluing
continuous; the extension retains both end faces and the whole side pointwise.

## Proof

Fix V,a,u,H as in the statement. Apply the first extension fact with Z=X,
r=d and chosen point x₀. Its dimension bound is m≤d, and its homotopy-group
conditions are exactly the assumptions on X. Obtain a continuous v:D→X with
v|S=a and v(0)=x₀. Only the boundary equality will be needed below.

Set f=F∘v and g=u; both are continuous. For every s∈S,

\[
H(0,s)=F(a(s))=F(v(s))=f(s),\qquad H(1,s)=u(s)=g(s).
\]

Thus H has exactly the compatibility required for filling the cylinder.
Apply the second fact with Z=Y, r=d+1, disk maps f,g, prescribed side H and
chosen point F(x₀). The target is path-connected, its homotopy groups vanish
for 0<k<d+1 by assumption, and m+1≤d+1 follows from m≤d. The resulting
continuous G has G(0,z)=f(z)=F(v(z)), G(1,z)=u(z), and G(t,s)=H(t,s).
Together with v|S=a these are precisely the claimed equations.

For clarity, the case d=0 introduces no hidden positive-dimensional condition.
Then m=0, D is a single point and S is empty. Both lists of homotopy-group
conditions are empty. One can take v to have value x₀ and choose a path in Y
from F(x₀) to the value of u, using path connectivity of Y; this path gives G.
Every side and boundary equation is vacuous. This is also the zero-dimensional
case of the two extension facts used above. Path connectivity of X is a stated
uniform hypothesis, not asserted to be necessary for this isolated case. ∎

## Source appendix (outside the mathematical proof)

Source assembly: `LowCellLifting.relativeDiskLifting_five` in
`Hopf/Proof/Recognition.lean:484–500` at
`6206e6acc3827c5f36939c71af298568e329b2c8`; source file SHA-256
`bb5a4a5dc66e438ddfc5d94712a8b6e359f83c696fc991ba4ceb4f05a3eca954`.
The selected source range below d is the minimal uniform range required by
the existing extension supplier; the old sphere supplies a stronger range.
The target range below d+1 reflects the extra cylinder dimension.

Existing FREE suppliers in `Lib/Topology/Homotopy/CellFilling.lean`:
`Sphere.exists_boundary_extension_of_pi` (145) and
`CylinderFilling.exists_filling` (169). File SHA-256:
`b18ce3fa02a7b7e716410626aa1bcd495a3a3dac7a92351c2f1ab959e7a6f0e1`.
The ordinary conclusion is the existing `FiniteCells.RelativeDiskLifting F d`
definition in `Lib/Geometry/Manifold/Morse/CellStructure.lean:607–622`.
Existing interfaces use universe-zero spaces; exact alignment is later work.

This draft neither proves a new boundary-extension/cylinder-filling theorem
nor supplies a native sphere map or recognition proof. It only applies the two
existing results in the original order with parameters and explicit uniform
ranges. Independent ordinary review and later certified alignment remain
required. No Lean code, probes, builds or production edits performed.
