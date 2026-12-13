# Native homotopy equivalence from the given sphere map

Status: reviewed canonical ordinary proof; independent GO without corrections
in CENTER_NATIVE_HOMOTOPY_EQUIV_REVIEW.md against draft SHA256
`8930b8e50b5568965cdbba2afc81559eaf20dba2c2c7e570ac62ec2f58514414`.
Only reviewed-status metadata changed; mathematical text is preserved verbatim.
Source ground: `ea3aa7d4fd79f8e38a9712c036f613365ebf3e53`, 2026-09-18.

## Statement and established background

Let M be the native zero-framing Center, O the original gluing space, and
e:M→O the canonical gluing homeomorphism. Assume the established finite-cell-type
receipt for O in dimensions at most six. Here finite-cell type means membership
in the class generated from empty spaces by finitely many disk attachments of
dimension at most six and by passage along homotopy equivalences. Let S⁶ be
the fixed standard six-sphere. Suppose ONE given continuous map f:S⁶→M has
relative disk lifting through dimension six and its actual induced map
f_*:H₆(S⁶;ℤ)→H₆(M;ℤ) is injective. Then there is a homotopy equivalence
S⁶→M whose forward map is exactly f.

The relative disk lifting assumption has the following exact meaning. For
each finite-dimensional real normed space V of dimension at most six, let D
be its closed unit disk and ∂D its unit sphere. Given continuous a:∂D→S⁶,
u:D→M, and H:[0,1]×∂D→M with H(0,s)=f(a(s)) and H(1,s)=u(s), there are
continuous v:D→S⁶ and G:[0,1]×D→M such that v|∂D=a, G(0,z)=f(v(z)),
G(1,z)=u(z), and G(t,s)=H(t,s) on the boundary. This includes dimension zero,
where the boundary is empty; the prescribed side is an equality, not merely
a homotopy class.

We use two established general results, without reproving them here.

First, for topological spaces X,Y,Z, a continuous map F:X→Y with relative
disk lifting through dimension d lifts every map from a finite-cell-type
space Z of dimensions at most d up to homotopy: for every continuous u:Z→Y
there is a continuous v:Z→X and a homotopy F∘v≃u. There are no smoothness,
separation, or connectivity assumptions in this lifting result. Finite-cell
type is preserved along a homotopy equivalence from a space with that receipt
to another space.

Second, for any topological space Y, continuous F:S⁶→Y and g:Y→S⁶, if the
actual integral map F_* in degree six is injective and F∘g≃id_Y, then
g∘F≃id_S⁶. This result requires no basepoint condition on g and no smoothness
or connectivity hypothesis on Y. It concerns the actual map F_*, not an
abstract isomorphism between homology groups of equal rank.

## Proof

The inverse homeomorphism e⁻¹:O→M is a homotopy equivalence with precisely
that direction. Transport the finite-cell-type receipt of O along e⁻¹.
Consequently M has finite-cell type in dimensions at most six. This step uses
the original space's existing geometric receipt and does not assert a smooth
structure on M.

Apply the first established result with X=S⁶, Y=M, Z=M, F=f, d=6 and
u=id_M. Its hypotheses are exactly the assumed relative disk lifting for f
and the transported finite-cell-type receipt for M. It supplies a continuous
g:M→S⁶ and a homotopy f∘g≃id_M. Thus g is a right homotopy inverse of the
given f.

The assumed injectivity of f_* and this right-inverse homotopy satisfy the
second established result with Y=M and F=f. It supplies g∘f≃id_S⁶. We now
have both required homotopies for the same pair (f,g): the composite on the
source is homotopic to its identity, and the composite on the target is
homotopic to its identity. Therefore f, with inverse g and these two
homotopies, is a homotopy equivalence S⁶→M. Its forward map has never been
replaced or chosen anew: it remains exactly the supplied f. ∎

This conclusion is only a homotopy equivalence. It makes no claim of a native
smooth structure, a final homeomorphism, or equality with any previously
chosen sphere map or homotopy equivalence.

## Source provenance (outside the mathematical proof)

The bounded source census is CENTER_NATIVE_HOMOTOPY_EQUIV_CANDIDATE.md,
including full source hashes at the ground commit.

- Canonical comparison: W4W1/CenterFamily.lean:468, `zeroComparison`.
- Independent old receipt: Hopf/Proof/Recognition.lean:517,
  `Threefold.finite_homotopy_cells`, supplied by compact smooth geometry of O.
- Transport and map lifting: Lib/Geometry/Manifold/Morse/CellStructure.lean:528
  `FiniteCells.Built.equiv`, :624 `FiniteCells.MapsLift`, :708
  `FiniteCells.mapsLift_of_built`; exact relative-side predicate at :606.
- Left inverse: Lib/AlgebraicTopology/Hurewicz/HopfDegree.lean:288,
  `Hurewicz.right_inverse_is_left_inverse`, specialized with m=4.
- Packaging: Mathlib/Topology/Homotopy/Equiv.lean:43,
  `ContinuousMap.HomotopyEquiv`.

No formal interface, probe, production code, or additional reusable theorem
is proposed by this draft.
