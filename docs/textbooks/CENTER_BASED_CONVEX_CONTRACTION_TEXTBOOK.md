# Explicit based contraction of a loop in a convex set

2026-09-19. CANONICAL after accepted independent ordinary mathematical GO.
This is a FREE interpolation lemma, with the same formula as the accepted
native cusp-product proof's CP5. No formal interface or placement is selected.

## Statement

### BC0 — Setup and target

Let E be a real normed vector space, with its norm topology, and let S⊆E
be convex. Give S its subspace topology. Here convexity means that whenever
a,b∈S and α,β≥0 with α+β=1, the vector αa+βb belongs to S.
Let I=[0,1] have its usual subspace topology in ℝ, and give I×I the product
topology. Suppose z∈S and p:I→S is continuous with p(0)=p(1)=z.

Then the formula

    H(u,t)=(1−u)p(t)+u z,       (u,t)∈I×I,              (1)

defines a continuous map H:I×I→S satisfying

    H(0,t)=p(t),       H(1,t)=z           for every t∈I,
    H(u,0)=z,         H(u,1)=z           for every u∈I.

Thus H is a homotopy from the loop p to the constant loop at z, relative
to BOTH endpoints of the path parameter t. The first parameter u is the
homotopy parameter. Formula (1) is an equality of the underlying vectors
in E, viewed as points of S after verifying membership.

Neither openness nor closedness, boundedness, completeness, finite
dimensionality or an interior point assumption on S is required. No separate
nonemptiness hypothesis is needed: the supplied point z already witnesses it.
If S is empty there are no such data z,p, so the statement has no exceptional
empty-set case requiring an artificial assumption.

## Proof of range and continuity

### BC1 — Convex range

For u∈I we have 0≤u≤1, so 1−u≥0, u≥0, and (1−u)+u=1.
For every t∈I both p(t) and z belong to S. Convexity, with these two
coefficients and these two points, therefore puts (1−u)p(t)+u z in S.
This also covers u=0 and u=1: zero coefficients are allowed by convexity,
and the respective resulting points are p(t) and z. Consequently (1)
defines a map into S on the entire closed parameter square.

### BC2 — Continuous ambient formula and subspace lift

To prove continuity, first regard p as an E-valued map by composing with
the continuous inclusion S→E. The projection (u,t)↦t is continuous, so
(u,t)↦p(t) is continuous into E. The real functions (u,t)↦u and
(u,t)↦1−u are continuous by continuity of projection and subtraction.
The map (u,t)↦z is constant and hence continuous. Scalar multiplication
ℝ×E→E and addition E×E→E are continuous in a real normed vector space.
It follows, by taking products of these continuous maps and composing,
that (u,t)↦(1−u)p(t), (u,t)↦u z and their sum are continuous into E.

The sum has already been shown to land in S. A map into a subspace is
continuous when its composite with the inclusion is continuous: indeed,
the preimage of an open subset S∩O, with O open in E, is the preimage of O
under the same E-valued map. This proves continuity of H:I×I→S, including
on the boundary of the square, without any extension beyond I×I.

## Boundary identities and fixed endpoints

### BC3 — Initial and final loops, and both fixed endpoints

At u=0 formula (1) is 1p(t)+0z=p(t). At u=1 it is 0p(t)+1z=z.
These give precisely the required initial loop and final constant loop,
with their given parametrizations rather than merely homotopic substitutes.

For every u∈I, using the given identity p(0)=z gives

    H(u,0)=(1−u)z+u z=((1−u)+u)z=z.

Using p(1)=z gives the identical calculation

    H(u,1)=(1−u)z+u z=z.

### BC4 — Constructed based homotopy

Thus both endpoints are fixed for every homotopy time, also u=0 and u=1.
All four corner conditions agree. For fixed u the map t↦H(u,t) is
continuous by restriction of H along t↦(u,t), and the two identities show
that it is a loop at the SAME z. This completes the based contraction.

## Motivating specialization: the complex open disc

### BC5 — Complex full open-disc specialization

Regard ℂ as a real normed vector space with norm |·|. For a real radius ρ
let Dρ={w∈ℂ:|w|<ρ}, with its subspace topology. Suppose z∈Dρ and
p:I→Dρ is a continuous loop at z. The existence of z implies
ρ>|z|≥0, hence ρ>0; positivity need not be imposed as additional data.

The disc is convex. Explicitly, for a,b∈Dρ and u∈I the triangle
inequality and homogeneity of the norm give

    |(1−u)a+u b| ≤ (1−u)|a|+u|b| < ρ.

For the strict inequality, when 0<u<1 both coefficients are positive,
so multiplying |a|<ρ and |b|<ρ and adding gives the claimed inequality.
At u=0 the expression on the right is |a|<ρ; at u=1 it is |b|<ρ.
This treats the boundary coefficients explicitly. Equivalently these
are all convex combinations, since coefficients summing to one have
the form 1−u,u for u∈I.

Applying the theorem gives exactly H(u,t)=(1−u)p(t)+u z in Dρ,
with the same continuity and four boundary identities proved above.
If the original loop happens to avoid zero, the interpolation is still
allowed to pass through zero: this assertion is a contraction in the FULL
disc, not in the punctured disc. No contraction of a punctured disc is
claimed. No local cusp geometry is needed for this specialization.

## Separate provenance and scope

The accepted CENTER_NATIVE_CUSP_PRODUCT_TEXTBOOK.md, canonical SHA256
d3daea608ba4a69480974d240319a7b13103fce852a06402a2b20277464e0851,
CP5 uses precisely this formula on the full local complex disc. Its ordinary
review is136ab97abe785f725772a6d8528c483a339deea503a1231785e6bcb5c181d86b.
The separate product placement proposal is
f07ba7d4e1883291b312d4ea3b3f468938940042b8a23df2135d4168b969c56a.
The historical CuspQuotient.discLoopContraction in BoundaryTopology.lean
11396–11410 has this same explicit interpolation and fixed endpoints.

This standalone FREE source generalizes that identical argument to convex
subsets of real normed spaces. It does not change CP0–CP10 or introduce a
different contraction route. There is no gluing, base outer-circle relation,
fundamental-group calculation, cusp geometry or native-map assertion here.
No canonicalization, decomposition, placement choice, signatures, probes,
compiler, production edit, child or /tmp. Stop at DRAFT for ordinary review.

<!-- BEGIN CANONICAL ACCEPTANCE METADATA -->
## Canonical acceptance metadata

Root accepted the independent ordinary GO on 2026-09-19, with no corrections.
Reviewed draft SHA256:
`cd0416ee45237107b9ecf61b554092f7917935c9a34ff3a9e7011a88e93b1540`.
Review SHA256:
`4c3cbbbc7f48bd12ecee82961d2f316a08cf2d3fa118a43b2cceb7f1c337d2fc`.
The complete original is preserved as
CENTER_BASED_CONVEX_CONTRACTION_TEXTBOOK_REVIEWED_DRAFT.md.
All original proof and provenance text remains; its closing DRAFT instruction
is historical. The current status is canonical, with additive coordinates
BC0–BC5. Their ordinary inputs, outputs and dependencies are recorded in
CENTER_BASED_CONVEX_CONTRACTION_DECOMPOSITION.md. Every section is FREE.
No placement, formal interface, or implementation has been selected.
<!-- END CANONICAL ACCEPTANCE METADATA -->
