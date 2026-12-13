# Paired-limit extension between compact Hausdorff spaces

Canonical ordinary textbook proof, frozen 2026-09-29 after DIFFERENT review
GO without corrections. Draft SHA256
 d5a41fcea00bc007b40fe6b2f0d7fea760ed1f8a02c738f208f2ab06ab233d8c;
review SHA256 b7ea6a136135c5ee1d4d9f6fed9728295df07e224551931c286fa68efed65a6b.
The mathematical body is unchanged; only this provenance header differs.
This expands, without changing its scope, F1 at lines57–70 of
CENTER_LCP_FREE_CLOSED_DISC_TEXTBOOK.md, SHA256
a9686225fda4ccc4b2376676d48ac6d40829eb4630dc8348f7844fc52a68f5cc.
The placement report ec7432e5b2a4ee3837ea0580e2f82f4e86bcab23e7d88e43431cb6cf4b692c68
identified this general supplier's coverage gap. Existing canonical sources
are untouched. This is wholly FREE topology, not a disc specialization.

## Theorem and conventions

Let A and B be compact Hausdorff spaces, U⊂A and V⊂B open dense subsets,
and g:U→V a homeomorphism for their subspace topologies. Suppose that for
every x∈A\U there exists ONE y∈B\V for which both of the following hold:

g(u)→y in B as u→x within U in A;
g⁻¹(v)→x in A as v→y within V in B.

Then there exists a homeomorphism G:A→B with G(u)=g(u) for all u∈U,
where values of g are included into B. No boundary-value function is
assumed in advance. Both halves of each given pair concern the same y.

For a map h:S→Y with S⊂Z, a limit h→b at a∈Z within S means:
for each open neighborhood W of b there is an open neighborhood N of a
in Z such that h(S∩N)⊂W. This never evaluates h outside S. Open
neighborhoods suffice because every neighborhood contains an open one.

We use the following elementary topological facts in their usual full
generality: a finite product of compact spaces is compact; a closed subset
of a compact space is compact; a continuous image of a compact space is
compact; a compact subset of a Hausdorff space is closed; coordinate
projections are continuous; and product open rectangles form a neighborhood
basis. These do not require metrizability or sequences. We will explain
explicitly every compact-to-Hausdorff inverse-continuity application.

## Continuous proof

First address empty spaces. If A is empty then U is empty, bijectivity of
g forces V empty, and density of V in B forces B empty. The unique map
between the empty spaces is a homeomorphism extending g. Conversely, if
B is empty then V and U are empty and density of U forces A empty.
Thus all remaining cases may be considered with A and B nonempty; density
then also makes U and V nonempty. The subsequent neighborhood arguments
do not rely on a choice of any fixed basepoint in these sets.

Density has an important nonvacuity consequence. If S is dense in a space Z,
each neighborhood of each z∈Z meets S, because otherwise an open
neighborhood would be disjoint from S and z would not be in its closure.
In particular, limits along S into a Hausdorff space are unique. Indeed,
if h:S→Y had distinct limits b,c at z, take disjoint open neighborhoods
W_b,W_c in Y. The limit assertions give open neighborhoods N_b,N_c of z
with images of S∩N_b and S∩N_c in W_b,W_c respectively. Density supplies
s∈S∩N_b∩N_c, so h(s) belongs to the empty intersection W_b∩W_c,
a contradiction. We will use this argument with S=U and S=V.

There is a forward limit at every x∈A, not just the boundary. If x∈U,
continuity of g followed by the inclusion V→B gives the limit g(x)
along U at x. Explicitly, for an open neighborhood W of g(x) in B,
continuity gives a relatively open neighborhood Q of x in U mapped into
W. Write Q=U∩N with N open in A and containing x; then N is the
required source neighborhood. If x∉U, the hypothesized pair supplies
a forward limit y∈B\V. By the preceding uniqueness argument this y
is unique even among all possible forward limits in B. Define G(x)=g(x)
on U, and on A\U define G(x) to be this unique forward-limit value.
This defines one map G:A→B, extending g, and establishes

g→G(x) at x within U for every x∈A,
and G(x)∈B\V for x∈A\U.

Moreover the paired inverse limit holds with G(x) for every x∉U:
take the y supplied in the original pair; uniqueness gives y=G(x), so
its inverse assertion becomes g⁻¹→x at G(x) within V. No new inverse
witness or assumed boundary continuity is introduced.

We prove continuity of G using the closure of the interior graph. Let
Γ₀={(u,g(u)):u∈U}⊂A×B and Γ=closure_(A×B)(Γ₀).
For any x∈A, the point (x,G(x)) belongs to Γ. To see this, take any
open rectangle N×W containing it. The forward limit gives an open
neighborhood N′ of x with g(U∩N′)⊂W. Density supplies
u∈U∩N∩N′. Then (u,g(u))∈Γ₀∩(N×W). Every neighborhood contains
such a rectangle, so the closure criterion applies.

Conversely, if (x,b)∈Γ then b=G(x). If they were different, Hausdorff
separation in B would give disjoint open neighborhoods W_b of b and W_G
of G(x). The forward limit supplies an open neighborhood N of x with
g(U∩N)⊂W_G. Then N×W_b is an open neighborhood of (x,b) disjoint
from Γ₀: any graph point in it would have its second coordinate in both
W_b and W_G. This contradicts (x,b)∈Γ. Thus Γ is exactly the graph
{(x,G(x)):x∈A}; in particular each first-coordinate fiber has exactly
one point. Notice that this proves a closed graph from the restricted
limits; it does not assume G continuous in order to claim its graph closed.

Since A×B is compact and Γ is closed in it, Γ is compact. The restricted
first projection p:Γ→A is continuous and bijective by the just-proved
description of Γ. Its inverse is continuous for the following reason.
For every closed C⊂Γ, compactness of Γ makes C compact. The continuous
image p(C) is compact and hence closed in the Hausdorff space A. Thus p
is a closed bijection. If q=p⁻¹:A→Γ, then q⁻¹(C)=p(C) is closed for
each closed C⊂Γ; the closed-set criterion proves q continuous. The second
projection Γ→B is also continuous, and its composition with q equals G
pointwise. This proves continuity of G on all A, including at boundary
points approached by other boundary points, not just along U.

We next prove injectivity. Suppose G(x)=G(x′). If both points are in U,
extension and injectivity of g give x=x′. If exactly one is in U, its
image belongs to V while the other's image belongs to B\V, impossible.
If both points lie outside U, put y=G(x)=G(x′). The paired inverse limits
already established say that the SAME map g⁻¹:V→A tends to x and to x′
at y within V. Density of V makes these restricted limits nonvacuous,
and Hausdorff separation in A gives uniqueness by the earlier argument.
Hence x=x′ also in this case. All possible membership cases are exhausted.

For surjectivity, continuity and compactness of A imply G(A) is compact.
Since B is Hausdorff, G(A) is closed in B. The extension property and
surjectivity of g onto V imply V⊂G(A): each v∈V equals g(u)=G(u)
for some u∈U. Because V is dense in B, a closed subset containing V
contains closure_B(V)=B. Therefore G(A)=B. This step obtains all target
boundary points without assuming an inverse boundary receipt at every
target point in advance.

Finally G is a continuous bijection, and its inverse is continuous. For
any closed C⊂A, compactness of A implies C compact, its continuous image
G(C) is compact, and the Hausdorff property of B makes G(C) closed. For
the inverse map G⁻¹:B→A, the preimage of C equals G(C), hence is closed.
The closed-set criterion proves inverse continuity. Thus G is the promised
homeomorphism extending the original g.

The proof used both halves of each boundary pair: forward limits defined
G and identified the graph closure, while inverse limits separated two
boundary points with a common image. Density of U and V supplied the
respective nonvacuity arguments; compactness and Hausdorff separation
supplied continuity, surjectivity, and inverse continuity as explicitly
shown. The open-subset hypotheses are retained exactly as stated (the
argument in fact does not need their full strength). No additional
connectedness, metrizability, sequential compactness, analytic structure,
smoothness, or boundary regularity has been assumed. The unchanged full
general theorem holds; no mathematical gap was found. Stop for independent
ordinary mathematical review before any decomposition or formal work.
