# Paired limits at an open circular-side point

Canonical ordinary textbook proof, frozen 2026-09-25 after independent review GO.
Draft SHA256 eb654cc2d120b83ab91f2e967b5f8bfb585bb926790e2246df1d62a557d82091.
Review SHA256 78063847510a65d4df373707858bd90f6e8fe1ab3c9a2dce86c14cdb1e45391c.
No corrections; mathematical body preserved verbatim. Root fully read draft/review.

## Statement and established inputs

Let a=−(2+√2)/2, d=−1/2 and
T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}; let Δ={y∈ℂ:|y|<1}.
Fix a point p with a<Re p<d, Im p>0 and |p+1|=1.
Fix ANY homeomorphism e:T→Δ and ANY holomorphic representative f on T
agreeing with e there. Its values outside T, if f is defined there, are
unrestricted. The inverse below is the inverse of this SAME e, with values
in T regarded as complex numbers, and is evaluated only at points of Δ.

There exists ζ∈ℂ with |ζ|=1 such that

lim_{z→p, z∈T} f(z)=ζ,  lim_{y→ζ, y∈Δ} e⁻¹(y)=p.

More precisely, every admissible local circle germ H described below gives
both limits with ζ=H(0). No normalization selects e, f or H, and no
extension to either boundary is assumed.

Here are the already established circle chart and germ inputs. Put
F(z)=iz/(z+2) on U=ℂ\{−2}, and G(v)=2v/(i−v) on ℂ\{i}.
The point p lies in U, t=F(p) is real, and
χ(z)=F(z)−t on U, ψ(w)=G(t+w) on V=ℂ\{i−t}.
These maps are analytic and continuous on their respective open domains.
They satisfy χ(p)=0, ψ(0)=p, ψ(χ(z))=z for z∈U and
χ(ψ(w))=w for w∈V; each composition's intermediate point belongs
to the domain required for the second map.

Write m=min(Re p−a,d−Re p,Im p), D=|i−t|,
r=m/2 and δ=min(D/2,mD²/8). All four numbers are positive.
The whole source ball B(p,r) lies in U and satisfies a<Re z<d,
Im z>0. On that ball z∈T iff Im χ(z)>0. The whole target ball
B(0,δ) lies in V; ψ maps it into B(p,r), and on it
ψ(w)∈T iff Im w>0. In particular these are two distinct kinds
of radii: r is a source-plane radius and δ is a coordinate-plane radius.
There is no asserted norm-preservation identity for χ.

For the supplied e,f the established reflected-germ theorem gives ε>0,
ε≤δ and H holomorphic on B(0,ε), with upper agreement
H(w)=f(ψ(w)) for |w|<ε and Im w>0; unit modulus for real w
in this ball; a strict complex derivative λ=H'(0)≠0; and the source
implication, throughout this SAME ball,

|H(w)|<1 implies Im w>0, ψ(w)∈T and H(w)=f(ψ(w)).

The theorem supplies further reflected and nonvanishing fields, but no
new assertion about them is needed here. We may fix ANY ε,H satisfying
the displayed properties and the chart restriction, not only one specially
chosen witness. The existing theorem guarantees such a choice exists.

The named general background for the inverse direction is the boundary-chart
inverse-limit theorem. Let S⊂X for a topological space X, let e:S→Δ be a
homeomorphism represented by f on S, and let ψ be defined and continuous
near zero. Suppose H has a strict complex derivative λ≠0 at zero and
on a neighborhood of zero, |H(w)|<1 implies ψ(w)∈S and
f(ψ(w))=H(w). Then e⁻¹(y)→ψ(0) as y→H(0) within Δ.
The values of the inverse are regarded in X. Only germs of ψ and H at
zero matter: if the theorem is formulated for everywhere-defined maps,
one may assign arbitrary values outside their open neighborhoods of zero.
Such assignments change neither continuity at zero nor the hypotheses
there. This existing general theorem is an input, not reproved here.
The other background is elementary continuity, composition and restriction
of limits, and equality on a relative neighborhood.

## Continuous proof

Fix p,e,f and any admissible ε,H, and put ζ=H(0). Since ε>0,
zero belongs to the real diameter of B(0,ε). Its unit-modulus property
therefore gives |ζ|=1.

We first record explicitly the domain and sign facts used in the forward
argument. Positive Im p excludes p=−2. For z∈U the established rational
identity is

Im F(z)=(|z+1|²−1)/|z+2|².

At p the numerator is zero, so Im t=0, while Im(i−t)=1 excludes
the target pole at zero. If z∈T∩B(p,r), the source ball excludes
z=−2 and its positive denominator licenses the displayed identity.
The strict inequality |z+1|>1 makes its numerator positive, and hence
Im χ(z)=Im F(z)>0. Moreover
i−F(z)=2i/(z+2)≠0, so χ(z)≠i−t. Thus χ(z) belongs to V,
and ψ(χ(z))=z is a valid inverse identity, not a cancellation at a pole.

Continuity of χ at p is continuity on the open set U containing p;
it makes no claim of continuity at −2. Since χ(p)=0 and ε>0,
there is s>0 such that z∈U and |z−p|<s imply |χ(z)|<ε.
Set q=min(r,s)/2>0. If |z−p|<q, then z∈B(p,r)⊂U and
|χ(z)|<ε. If in addition z∈T, the preceding sign computation gives
Im χ(z)>0. Upper agreement and the inverse identity now give

H(χ(z))=f(ψ(χ(z)))=f(z).

Both arguments of f in this equation lie in T: the inverse identity
identifies ψ(χ(z)) with the given z∈T. Thus equality holds on the
whole relative neighborhood T∩B(p,q). The source restriction is q≤r,
whereas the coordinate restriction is |χ(z)|<ε; neither has been
replaced by the unjustified assertion |z−p|<ε implies |χ(z)|<ε.

H is continuous at zero because it is holomorphic on the open ball
B(0,ε) containing zero. Composing this local continuity with continuity
of χ at p and χ(p)=0 shows H∘χ tends to H(0) as z→p in a
sufficiently small source neighborhood. The equality just established
then transfers the limit to f as z→p within T.

For completeness the relative estimate has the following precise radii.
Given τ>0, continuity of H gives η>0 such that |w|<η and
w∈B(0,ε) imply |H(w)−H(0)|<τ. Put b=min(η,ε)/2>0.
Continuity of χ at p gives sτ>0 such that z∈U and
|z−p|<sτ imply |χ(z)|<b. Let qτ=min(q,sτ)/2>0.
For z∈T with |z−p|<qτ, the earlier relative equality applies,
χ(z) has norm less than both η and ε, and therefore

|f(z)−ζ|=|H(χ(z))−H(0)|<τ.

This proves the asserted forward relative limit with no value f(p),
ambient continuity of f, or isometry of the rational chart as a premise.

For the inverse limit use the general boundary-chart inverse-limit theorem
with X=ℂ, S=T, the SAME e and f, this SAME H, and ψ(w)=G(t+w).
The target pole is i−t, whose modulus D is positive. Since ε≤δ≤D/2,
the whole ball B(0,ε) avoids that pole. Rational continuity on V thus
supplies continuity of ψ at zero, and the established center identity
gives ψ(0)=p. The germ supplies the strict derivative λ≠0 at zero.
Its source implication holds on B(0,ε), an open neighborhood of zero,
and gives precisely ψ(w)∈T and f(ψ(w))=H(w) when |H(w)|<1,
after reading the displayed agreement in the reverse direction. Every
such evaluation of f is inside T. The representation f=e on T was
fixed at the start. All hypotheses of the general theorem are verified.

It follows that e⁻¹(y)→ψ(0)=p as y→H(0)=ζ within Δ. This uses
the very same boundary value already obtained in the forward direction,
not a second germ or another homeomorphism. Any harmless continuation of
ψ outside V would be used only to formulate a total map; no value at
its pole is part of this argument, and no value of e⁻¹ outside Δ is used.

The reasoning held for every admissible ε,H and every originally supplied
e,f. Existence of an admissible germ therefore yields the claimed existential
paired receipt. The strict strip and height hypotheses restrict it to genuine
open circular-side points, not their endpoints. Nothing here asserts a
uniform radius, boundary coverage, a closed-disc extension or global analytic
realization. The proof is complete.
