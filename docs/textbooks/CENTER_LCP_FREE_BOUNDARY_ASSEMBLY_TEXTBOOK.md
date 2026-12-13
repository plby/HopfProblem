# Native boundary-limit transport and six-case assembly

Canonical ordinary textbook proof, frozen 2026-09-29 after DIFFERENT
mathematical review GO without corrections. Draft SHA256
8472e15308371757050f23aa45ac7daf5eefa81d961acd56ed05c346efb71186;
review SHA256 3d29d8622d2839f5d1c199edea9321340202f375354be4b76839844c81321f22.
The mathematical body below is unchanged. Accepted local proofs are mathematical
inputs, without any assertion about completion of their formal translations.

## Statement and accepted mathematical inputs

Put r=√2/2, s=√3/2, a=−1−r, d=−1/2, and

T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1},   Δ={y∈ℂ:|y|<1}.

Let X=ℂ∪{∞} be the one-point compactification of the plane, and let
i:ℂ→X be its finite embedding. Set K=closure_X(i(T)), with its
subspace topology, and D=i(T)⊂K, again with the subspace topology.
Points of K and D will be identified with their underlying points of X.
The accepted compactified-domain proof establishes that K is compact
Hausdorff, D is open and dense in K, and j:T→D, j(z)=i(z), is a
homeomorphism. It also establishes the exact, disjoint classification

K\D = {∞}
  ∪ {i(p):Re p=a, Im p>0, |p+1|>1}
  ∪ {i(p):Re p=d, Im p>0, |p+1|>1}
  ∪ {i(p):a<Re p<d, Im p>0, |p+1|=1}
  ∪ {i(a+ir)} ∪ {i(d+is)}.

In particular every displayed point is in K\D, and every point of K\D
has one of these forms. These membership and exhaustiveness assertions
are supplied by that proof's closure and approximation arguments.

Fix any homeomorphism e:T→Δ and any holomorphic representative f on T
agreeing with e there. In equalities with complex numbers, e and its
inverse are understood through the inclusions of Δ and T into ℂ.
No values of f off T are prescribed or used. Define

E=e∘j⁻¹:D→Δ.

We prove that for every x∈K\D there exists ζ∈ℂ with |ζ|=1 such that

E(u)→ζ as u→x within D in K,
E⁻¹(y)→x in K as y→ζ within Δ in ℂ.

Here the second map has values in D⊂K, and E in the first limit is
regarded as complex-valued. Both limits use one ζ for this x and the
original supplied e,f. The quantifiers are: for every admissible pair e,f,
for every x∈K\D, there exists such a ζ. No common ζ for different x
is required, and no choice or existence of e is part of the conclusion.

The six accepted sources in this directory are
CENTER_LCP_FREE_COMPACTIFIED_DOMAIN_TEXTBOOK.md,
CENTER_LCP_FREE_STRAIGHT_SIDE_LIMITS_TEXTBOOK.md,
CENTER_LCP_FREE_CIRCLE_SIDE_LIMITS_TEXTBOOK.md,
CENTER_LCP_FREE_CORNER3_LIMITS_TEXTBOOK.md,
CENTER_LCP_FREE_CORNER4_LIMITS_TEXTBOOK.md, and
CENTER_LCP_FREE_IDEAL_CUSP_LIMITS_TEXTBOOK.md.
The five local-limit sources supply the following mathematical inputs for
every such e,f. At each finite point in its stated scope, the corresponding
source supplies one unit ζ and the paired limits

f(z)→ζ as z→p within T,   e⁻¹(y)→p as y→ζ within Δ.

The straight-side source has separate left and right scopes exactly as
displayed above. The circle source has the strict interior strip scope
displayed above. The corner sources use respectively
−1/2+i√3/2 and −1−√2/2+i√2/2. Each paired receipt uses the same
local germ's value at zero for its two limits, with the supplied e,f.
The ideal source instead supplies one unit ζ and

f(z)→ζ as i(z)→∞ with z∈T,
i(e⁻¹(y))→∞ in X as y→ζ within Δ.

Its first limit says that for each τ>0 there is a compact C⊂ℂ such
that z∈T\C implies |f(z)−ζ|<τ. Its second says that for each compact
C⊂ℂ there is ν>0 such that y∈Δ and |y−ζ|<ν imply e⁻¹(y)∉C.
These exact paired receipts, including their arbitrary-map hypotheses,
are accepted here; none of their analytic proofs is repeated.

## Continuous proof: general neighborhood transports (FREE)

We first give the general topology used in the application. If S⊂Y and
g:S→Z, the assertion g(t)→z₀ as t→y₀ within S means the following:
for every neighborhood V of z₀ in Z there is a neighborhood U of y₀
in Y such that g(S∩U)⊂V. This definition requires no value g(y₀)
when y₀∉S. Neighborhoods may be replaced by open neighborhoods,
since every neighborhood contains one. In a metric space they may be
replaced by open balls. In particular a limit with source restricted to
Δ tests only y∈Δ in balls about ζ; it never evaluates a map at ζ
or outside Δ when |ζ|=1.

For subspaces A⊂B⊂Y, the topology on A obtained through B equals
its topology as a subspace of Y: an open set of A has the form
A∩(B∩O)=A∩O, where O is open in Y, and the converse holds by
the same equality. At any b∈B, every neighborhood in B contains
B∩O for some open O⊂Y containing b. Indeed it contains a relatively
open set containing b, and that set is B∩O for such an O. Conversely
B∩O is a neighborhood of b in B whenever O is an open neighborhood
of b in Y.

Two limit consequences follow directly, in both directions. First, for
S⊂B and g:S→Z, convergence at b along S computed in B is equivalent
to convergence at b along S computed in Y. If an ambient neighborhood
O works, B∩O works in B because S∩(B∩O)=S∩O. Conversely, if a
neighborhood U in B works, choose an open ambient O with b∈O and
B∩O⊂U; then S∩O⊂S∩U, so O works in Y.

Second, suppose h:S→B and b∈B, with S a subset of a source space
and a fixed source limit point. Convergence of h to b in B is equivalent
to convergence of its underlying Y-valued map to b in Y. For the forward
implication, given an ambient open neighborhood O of b, use B∩O in
the subspace conclusion. For the reverse implication, given a neighborhood
V of b in B, choose open O in Y with b∈O and B∩O⊂V. Ambient
convergence puts h eventually in O; its values already lie in B, hence
eventually in B∩O⊂V. The source restriction remains S throughout.
No closedness, compactness, or openness of B is required for either fact.

Next let k:A→Y be a topological embedding, let S⊂A, let p∈A,
and suppose B⊂Y contains k(S) and k(p). The embedding property means
that k is injective and is a homeomorphism onto k(A) with its subspace
topology. For every open neighborhood U of p in A there is an open
O⊂Y such that k(U)=k(A)∩O. Since k(p)∈k(U), this O contains
k(p), and injectivity gives k⁻¹(O)=U. In the other direction, for
every open O⊂Y containing k(p), continuity of k says that k⁻¹(O)
is an open neighborhood of p.

If g:S→Z and ĝ:k(S)→Z satisfy ĝ(k(t))=g(t) for t∈S, it follows
that g(t)→z₀ at p within S if and only if ĝ(v)→z₀ at k(p) within
k(S), with the latter source topology computed in B. For the first
implication, given a target neighborhood, obtain a source open U at p
from the first limit, choose O as above, and use B∩O at k(p).
Every v∈k(S)∩O is k(t) for t∈S∩U, so ĝ(v)=g(t) is in the
target neighborhood. For the converse, choose a neighborhood in B from
the second limit, shrink it to B∩O with O open in Y, and use k⁻¹(O)
at p. Every t∈S∩k⁻¹(O) then has k(t) in the chosen neighborhood.
This proves the full transport without assigning g a value at p.

There is also an inverse-value transport. Suppose q is a map on a
restricted source S₀ with values in A, all of whose k-images lie in B.
If q tends to p in A, then k∘q tends to k(p) in Y: given an open
O at k(p), continuity makes k⁻¹(O) a neighborhood of p, and the
original limit eventually puts q there. The codomain-subspace argument
above then gives convergence in B. Conversely convergence in B implies
convergence in Y, and for any open U at p choose O with k⁻¹(O)=U;
eventual membership of k∘q in O gives eventual membership of q in U.
Again the restricted source S₀ is unchanged. All of these transport facts
are general reusable topology, independent of the triangle or analytic maps.

## Continuous proof: application and six cases (CHARGED)

For our fixed e,f, the map E is a homeomorphism as the composition of
two homeomorphisms. Its inverse is exactly j∘e⁻¹: for y∈Δ,
E(j(e⁻¹(y)))=e(e⁻¹(y))=y; and for u∈D,
j(e⁻¹(E(u)))=j(e⁻¹(e(j⁻¹(u))))=j(j⁻¹(u))=u.
Thus, with values viewed in X or K,

E(j(z))=e(z)=f(z) for z∈T,
E⁻¹(y)=j(e⁻¹(y))=i(e⁻¹(y)) for y∈Δ.

Fix a finite p with i(p)∈K and suppose a local paired receipt supplies
unit ζ, f→ζ at p within T, and e⁻¹→p at ζ within Δ. Apply the
embedding source transport with A=ℂ, Y=X, k=i, S=T and B=K.
The equality E(j(z))=f(z) is exactly the equality required there, so
E→ζ at i(p) within D in K. More concretely, given τ>0 choose an
open U at p such that z∈T∩U implies |f(z)−ζ|<τ. Because i is
an open embedding, i(U) is an open neighborhood of i(p) in X.
Every u∈D∩(K∩i(U)) has the form j(z) with z∈T∩U, and the
same estimate holds for E(u).

For the inverse, continuity of i first transports the complex-valued
limit e⁻¹→p into X, giving i∘e⁻¹→i(p). Since all these values
are in D⊂K and i(p)∈K, codomain-subspace transport gives the limit
in K. Explicitly, given a neighborhood V of i(p) in K, choose an open
O⊂X containing i(p) such that K∩O⊂V. The set i⁻¹(O) is an
open neighborhood of p in ℂ. The complex-valued inverse limit supplies
ν>0 such that y∈Δ and |y−ζ|<ν imply e⁻¹(y)∈i⁻¹(O).
For just these y, E⁻¹(y)=i(e⁻¹(y))∈K∩O⊂V. This uses the
same ζ and precisely the same inverse, with no evaluation outside Δ.

At infinity use the accepted ideal receipt for the fixed e,f. For τ>0
choose its compact C with z∈T\C implying |f(z)−ζ|<τ. The set
N_C={∞}∪i(ℂ\C) is a neighborhood of infinity in X. Its intersection
with K is a neighborhood of infinity in K because ∞∈K. For
u∈D∩N_C, write u=j(z); injectivity of i and its finite image give
z∈T\C. Hence |E(u)−ζ|=|f(z)−ζ|<τ. This proves the forward
limit in K. The nested subspace has not altered the source convergence,
as also follows from the general source-subspace equivalence.

For the ideal inverse, the accepted compact-escape receipt says that for
each compact C the values i(e⁻¹(y)) eventually lie in N_C as y→ζ
within Δ. The N_C form a neighborhood basis at infinity in X, so this
is convergence in X. To see the passage to K explicitly, let V be any
neighborhood of infinity in K. Choose open O⊂X containing infinity
with K∩O⊂V, and then a compact C with N_C⊂O. The receipt supplies
ν>0 for which y∈Δ and |y−ζ|<ν imply e⁻¹(y)∉C. Consequently
E⁻¹(y)=i(e⁻¹(y))∈K∩N_C⊂V. This proves convergence in K.
Conversely a K-valued limit would give the X-valued limit by inclusion,
so the subspace changes neither claim. Only the accepted one-point
limits and compact-complement neighborhoods were used at infinity.

Now let x∈K\D be arbitrary. Use the accepted exhaustive classification.

If x=∞, choose the unit ζ and paired limits supplied by the ideal-cusp
receipt for our original e,f. Its triangle constants agree with ours:
with v=1+√2, −(v+1)/2=−1−√2/2=a, and its d is −1/2.
The preceding ideal transport gives both required limits at x with this ζ.

If x=i(p) with Re p=a, Im p>0 and |p+1|>1, use the left straight-side
receipt for this p and these e,f. Its constant −(v+1)/2 equals a.
The positive height and strict circle exterior are exactly its hypotheses;
the circle endpoint is excluded by |p+1|>1. Choose its paired unit ζ
once, and apply both finite transports. They give the two required limits
at this same x and ζ.

If x=i(p) with Re p=d, Im p>0 and |p+1|>1, use the right straight-side
receipt for this p and the same e,f. Here d=−1/2 is its right line.
Again its positive-height and strict circle-exterior hypotheses are present,
and its corner endpoint is excluded. Choose the unit ζ from that right
paired receipt and apply the two finite transports with no change of map.

If x=i(p) with a<Re p<d, Im p>0 and |p+1|=1, use the open circular-side
receipt. Its a=−(2+√2)/2 is our a. Both strip inequalities are strict,
so neither corner is being included; its height and circle equality are
exactly satisfied. Choose the one unit ζ supplied for p,e,f and apply
both finite transports to that paired receipt.

If x=i(a+ir), put p=a+ir. The corner-of-angle-π/4 source writes
s₄=√2, b₄=s₄/2 and a₄=−1−b₄, with c₄=a₄+ib₄.
Thus b₄=r, a₄=a and c₄=a+ir=p, and its right bound is d=−1/2.
Its triangle is exactly T. Use its paired receipt for the same e,f,
choose its unit ζ, and apply the two finite transports at p. In particular
this is the quartic corner, not the corner with imaginary part √3/2.

Finally, if x=i(d+is), put p=d+is. The corner-of-angle-π/3 source
writes s₃=√3, b₃=s₃/2, a₃=−(2+√2)/2 and c₃=−1/2+ib₃.
Thus b₃=s, a₃=a and c₃=d+is=p, with the same triangle T.
Use its paired receipt for these original e,f, choose its one unit ζ,
and apply the two finite transports at p.

In each case the required membership of x in K and the applicable point
description come from the compactified-domain theorem. Each selected receipt
supplies both directions before transport, so no second independently chosen
boundary value has been substituted for the first. The finite transports
and ideal transports preserve that pairing and the original inverse exactly.
Since the cases exhaust K\D, the assertion holds for every x there.

This establishes precisely the global bidirectional boundary-limit condition
for every supplied e,f. The general neighborhood and embedding arguments
above are FREE mathematics; the explicit six-case substitution is CHARGED.
No boundary extension, injectivity of boundary values, closed-disc
homeomorphism, normalization, global analytic realization, or whole-Center
conclusion is asserted. No mathematical gap in this transport and assembly
was found; the draft stops here for independent mathematical review.
