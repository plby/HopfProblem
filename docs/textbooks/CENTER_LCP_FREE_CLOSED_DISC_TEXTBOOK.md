# Supplied-map closed-disc compactification and three marked values

Canonical ordinary textbook proof, frozen 2026-09-29 after DIFFERENT
mathematical review GO without corrections. Original draft SHA256
b2829734b468985b9eb68c08e51e28d9de1cca20e1c8250298482514a7a31832;
review SHA2568a0e9f3ca83ce5529c1808781c80aef29a95a3bb4b18446ef38fe301a856cbdf.
The mathematical body below is byte-identical to draft lines15–184.
Accepted compactified-domain and boundary-assembly mathematics remain inputs;
assembly formalization is still in Axis5, not claimed complete. No transient
formal source is an input. Only provenance/workflow packaging was changed.

## Statement and fixed inputs

Put r=√2/2, s=√3/2, a=−1−r, d=−1/2, and define

T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1},
Δ={w∈ℂ:|w|<1}, and B={w∈ℂ:|w|≤1}.

Let X=ℂ∪{∞} be the one-point compactification, with finite embedding i.
Let K=closure_X(i(T)), D=i(T)⊂K, and j:T→D, j(z)=i(z).
All these subsets carry their subspace topologies. We identify their points
with underlying ambient points when writing equalities or membership.
The accepted geometry gives compact Hausdorff K, open dense D, and the
homeomorphism j, together with its finite-coordinate inverse. It gives
the cubic corner p₀=i(d+is), the quartic corner p₁=i(a+ir), and
p∞=∞ as points of K outside D. These identifications retain precisely
the accepted constants and corner ordering.

Fix ANY supplied homeomorphism e:T→Δ and holomorphic representative f on T
whose values there agree with e. Define E=e∘j⁻¹:D→Δ. It is a
homeomorphism, its inverse is j∘e⁻¹, and E(j(z))=f(z) for z∈T.
The accepted assembly, for these SAME e and f, says that for every x∈K\D
there is one ζ∈ℂ with |ζ|=1 such that

E(u)→ζ as u→x within D in K, and
E⁻¹(w)→x in K as w→ζ within Δ in ℂ.

The inverse here has values in D included in K. The first map has complex
values. Neither expression evaluates a map at a point outside its domain.
The six local proofs and their transports are accepted inputs and are not
repeated. In particular this is not an assumption that e or f exists for
an unspecified realization: the conclusion is conditional on the supplied pair.

We prove that there is a single homeomorphism H:K→B extending E, with
H(j(z))=f(z) on T. Its underlying complex-valued map is the unique
continuous extension of E. For every x∈K,

|H(x)|<1 ⇔ x∈D, and |H(x)|=1 ⇔ x∉D.

For any paired unit boundary value ζ at x supplied as above, H(x)=ζ.
Finally H(p₀), H(p₁), H(p∞), in that order, are three pairwise distinct
unit complex numbers. The labels 0, 1, and infinity specify the intended
later normalization order, not numerical values of H at this stage.

## General compactification supplier and uniqueness facts (FREE)

We invoke the established bidirectional-limit compactification theorem in
the following precise form. Let A and B₀ be compact Hausdorff spaces, let
U⊂A and V⊂B₀ be open dense subsets, and let g:U→V be a homeomorphism.
Suppose that for each x∈A\U there is y∈B₀\V such that g tends to y
at x within U (values in B₀), and g⁻¹ tends to x at y within V (values
in A). Then there exists a homeomorphism G:A→B₀ whose restriction to U
is g, understood through V⊂B₀. This is a general topological supplier;
we use its established theorem, not an analytic extension theorem requiring
an additional smoothness, Jordan-boundary, or local-connectivity assumption.
All limits in its hypothesis are restricted-source limits: for each target
neighborhood there is a source neighborhood whose intersection with the
specified source subset is mapped into that target neighborhood. The two
limits for a given x use the same y. There is no prior choice of a
continuous boundary-value function in the hypotheses.

We record the elementary uniqueness consequences explicitly. If U is dense
in A, every neighborhood of x∈A meets U. Indeed, a neighborhood contains
an open neighborhood, and an open neighborhood disjoint from U would exclude
x from closure(U). Consequently a map h:U→Y to a Hausdorff space has at
most one limit at x within U. If two different limits y₁,y₂ existed, choose
disjoint open neighborhoods V₁,V₂ of them. The two limit assertions give
neighborhoods N₁,N₂ of x whose U-intersections map into V₁,V₂ respectively.
The intersection N₁∩N₂ is a neighborhood of x and meets U. The image of
a point in this intersection would lie in V₁∩V₂, a contradiction. This
also explains why density, or at least x∈closure(U), cannot be omitted:
the restricted-source limit must not be vacuous.

If continuous maps G₁,G₂:A→Y agree on dense U and Y is Hausdorff, then
they agree everywhere. At any x∈A, continuity makes their restrictions to
U tend respectively to G₁(x) and G₂(x): a target neighborhood pulls back
to a neighborhood of x. Those restrictions are the same map. The preceding
limit-uniqueness argument therefore gives G₁(x)=G₂(x). This proves uniqueness
without assuming the second map is bijective, onto, or valued in a particular
closed subset of Y.

There is also a useful range observation. If G:A→B₀ is a bijection extending
a surjection g:U→V, then G⁻¹(V)=U. One inclusion follows from extension.
For the other, if G(x)∈V, choose u∈U with g(u)=G(x); extension says
G(u)=G(x), and injectivity yields x=u. Thus G maps A\U exactly onto
B₀\V. These are reusable facts, independent of the present triangle.

## Apply the supplier to the same maps (CHARGED)

Take A=K, U=D, B₀=B, V=Δ, and g=E. K is compact Hausdorff and D is
open dense by the accepted geometry. B is compact by Heine–Borel: it is
closed, since the norm is continuous and (−∞,1] is closed in ℝ, and is
bounded by 1. It is Hausdorff as a subspace of the Hausdorff plane. Δ is
open in B because it is open in ℂ and contained in B. It is dense in B:
if |w|≤1, then wₙ=(1−1/(n+2))w has norm strictly less than 1 for every
integer n≥0, and wₙ→w. This proves every w∈B lies in closure_B(Δ).
Moreover B\Δ is precisely the unit circle: a real number at most 1 that
is not less than 1 equals 1. E is the supplied composite homeomorphism.

For x∈K\D choose the paired ζ from the accepted assembly. Unit norm puts
ζ in B\Δ. Its forward complex-valued limit is also the limit in B:
given a neighborhood of ζ in B, choose an ambient open neighborhood O in
ℂ whose intersection with B is contained in it. Eventually E(u)∈O by
the assembled limit, and E(u) already lies in Δ⊂B. The inverse limit
at ζ computed with source Δ in ℂ equals the one computed in B. A
neighborhood of ζ in B contains B∩O for an ambient open O containing ζ;
and Δ∩(B∩O)=Δ∩O. Conversely ambient neighborhoods restrict to B.
Thus the required source tests are the same. Its values already lie in K,
and its inverse is exactly E⁻¹, not an independently selected inverse.
This verifies every paired-limit hypothesis of the supplier.

Apply that theorem once, obtaining H:K→B extending E. Fix this one H for
the rest of the proof. For z∈T, j(z)∈D, so extension and the original
agreement give H(j(z))=E(j(z))=e(z)=f(z) as complex numbers. No value
of f at a corner or infinity is used. Inclusion B→ℂ is continuous, so
H is continuous as a complex-valued map. If Q:K→ℂ is any continuous map
agreeing with E on D, dense-set uniqueness with Hausdorff target ℂ gives
Q=H. In particular another continuous map agreeing with f at every j(z)
agrees on all D, since j is onto, and hence equals H. The single H is
therefore independent of any choices of paired witnesses in the existence
argument. This is uniqueness of extension of the fixed map, not a selection
or normalization of e.

The general range observation gives H⁻¹(Δ)=D. Explicitly, x∈D gives
H(x)=E(x)∈Δ. Conversely, if |H(x)|<1, surjectivity of E:D→Δ supplies
u∈D with E(u)=H(x); extension and injectivity of H give x=u∈D. This
proves both directions of the first norm equivalence. If x∉D, that
equivalence rules out |H(x)|<1, while H(x)∈B gives |H(x)|≤1; hence
|H(x)|=1. Conversely |H(x)|=1 excludes x∈D, since points of D have
strictly smaller norm. This proves both directions of the second equivalence,
including the closed-range step which boundary containment alone would miss.

Fix now x∈K\D and ANY ζ of unit norm satisfying the paired limits for
this x and these maps. Continuity of H at x and agreement on D show
E(u)→H(x) as u→x within D, as a complex-valued limit. The supplied
forward limit says that this same restricted map tends to ζ. Since D is
dense in K, every neighborhood of x meets D, and the explicit Hausdorff
limit-uniqueness argument above yields H(x)=ζ. The inverse part of the
paired receipt was required for the compactification supplier; no further
inverse hypothesis is needed for this identification. In particular every
fixed local germ's paired value is identified with H at its boundary point
after the accepted transport, without another choice or evaluation of E⁻¹
on the unit circle.

## The ordered marks for the later consumer (CHARGED)

Keep p₀=i(d+is), p₁=i(a+ir), p∞=∞ as elements of K. The accepted
geometry puts both finite corners in K\D: their weak strip inequalities
and unit norm |z+1|=1 put them in the closure and outside the strict
domain. It also puts infinity in K and outside the finite set D. The
finite corners are different because their real coordinates d and a are
different (a<d); injectivity of i preserves that difference. Neither
finite image equals infinity in the one-point compactification. Thus these
three elements of K are pairwise distinct.

Set q₀=H(p₀), q₁=H(p₁), q∞=H(p∞). Each mark is outside D, so the
proved norm equivalence gives |q₀|=|q₁|=|q∞|=1. If any two images were
equal, injectivity of the SAME H would force equality of their preimages,
contrary to the preceding distinctions. Thus the images are pairwise
distinct. The ordered receipt is cubic corner → q₀, quartic corner → q₁,
infinity → q∞, for the later desired normalization to 0, 1, and the pole,
respectively. No such normalization is performed or asserted here.

All conclusions concern this single H extending the arbitrary supplied e
through j and agreeing with its representative f on T. The general
compactification supplier, uniqueness, and range facts are FREE; substituting
the accepted triangle geometry, assembled limits, and named marks is CHARGED.
The stated inputs suffice; no additional mathematical hypothesis or gap was
found. This proves only supplied-map compactification and its marked-value
receipt. It proves no independent global analytic realization, doubled sphere,
period seed, gluing, recognition, H2, or complex structure on the six-sphere.
