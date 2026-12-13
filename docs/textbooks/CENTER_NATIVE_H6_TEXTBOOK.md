# Native degree-six homology and its transported generator

Reviewed canonical proof, 2026-09-18. Independent GO without corrections:
CENTER_NATIVE_H6_REVIEW.md, reviewed draft SHA-256
d37aa1c50943ce8aac7a39d94d2abb579fedf41e5ab84d987aab07ffd2406922.
Only reviewed-status metadata changed; mathematical text is preserved verbatim. This is one
construction-specific transport, not a new homology computation.

Let M be the native zero-framing Center and N the original gluing space. Let
e:M→N be the actual homeomorphism obtained by comparing their gluing diagrams.
Its induced map on integral degree-six homology is the linear equivalence

\[
E=e_*:H_6(M;\mathbb Z)\longrightarrow H_6(N;\mathbb Z).
\]

Use the existing direct homology equivalence q:H₆(N;ℤ)→ℤ and its chosen class
t=q⁻¹(1). The existing receipts state q(t)=1 and, for every b∈H₆(N;ℤ),
b=q(b)·t. Define the native equivalence and class by

\[
Q=q\circ E,\qquad g=Q^{-1}(1).
\]

The composition Q is a linear equivalence because q and E are linear
equivalences. Its inverse law gives Q(g)=Q(Q⁻¹(1))=1. In particular
q(E(g))=1=q(t). Injectivity of q therefore gives E(g)=t. Since E is the
map induced by the actual gluing comparison, this is the actual-map equation
e_*(g)=t, not merely an identification through an unspecified group isomorphism.
Equivalently g=E⁻¹(t), by applying E⁻¹ to this equality. Thus the choice of
sign is exactly the old choice transported through e; no independent orientation
choice has been made.

For any a∈H₆(M;ℤ), apply the old direct generation receipt to E(a). It yields

\[
E(a)=q(E(a))\cdot t=q(E(a))\cdot E(g).
\]

Linearity of E gives E(q(E(a))·g)=q(E(a))·E(g). Combining the last two
equalities gives E(a)=E(q(E(a))·g). Injectivity of E now gives

\[
a=q(E(a))\cdot g=Q(a)\cdot g.
\]

These prove the native integral H6 equivalence, normalization of its chosen
generator, compatibility with the actual comparison map, and the generation
equation. No sphere homeomorphism, smooth structure on M or new homology
calculation is used. ∎

## Source provenance (outside the argument)

Repository checkpoint: `abcb24db671eaaedfd183ec41ddbdf5fd2f4cc1a`.
M is `CenterFamily.CenterSpace 0`; e is `CenterFamily.zeroComparison`.
E is supplied by `SingularHomology.homeomorphHomologyEquiv e 6`, whose apply
receipt identifies it with `SingularMayerVietoris.singularHomologyMap` of e.
Old q,t and generation are `ThreefoldHomology.TopDegree.homologySixEquiv`,
`topClass`, `homologySixEquiv_topClass`, and `eq_smul_topClass` in
`Hopf/Proof/LCP/IntegralHomology.lean`. The existing native H0/H1–H5 pattern
is in `W4W1/CenterSphereCohomology.lean`; see CENTER_NATIVE_H6_PLAN.md.
No formal decomposition, typed design, probe, build or production edit is
part of this author draft. Stop for the independent mathematical review.
