# Open straight-side charts and reflected germs

CANONICAL ORDINARY PROOF, 2026-09-25. Different mathematical review GO, no corrections.
Root accepted the exact reviewed draft; this is not later-axis release.
Draft: CENTER_LCP_FREE_STRAIGHT_SIDES_TEXTBOOK_DRAFT.md
SHA256 0b41d692f01f3cd119dacd6f3b978957d0f878fd91714b922e0cc8aa831fc8c7.
Review: CENTER_LCP_FREE_STRAIGHT_SIDES_TEXTBOOK_REVIEW.md
SHA256 d65133e015debd9726441ef025f1b0f2420ae9c072dce2a02beb326358ffa9a4.
Mathematical body below preserves draft lines6–179 byte-for-byte.

## Statement and background

Put s=√2, v=1+s, a=−(v+1)/2, d=−1/2 and g=d−a=v/2>0.
Let T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}, the same triangle
as in the accepted corner proofs. Write Bρ={w∈ℂ:|w|<ρ}.
For a left-side point p assume Re p=a, Im p>0 and |p+1|>1;
for a right-side point p assume Re p=d, Im p>0 and |p+1|>1.
Define, respectively,
ψL(w)=p−iw, χL(z)=i(z−p),
ψR(w)=p+iw, χR(z)=−i(z−p).
The centered coordinates χ are inverses of the corresponding parameters ψ.
These are entire affine maps. In either case set
ρ=½ min(g, Im p, |p+1|−1)>0.
The radius depends on p; there is no uniform radius along a whole side.

For each indicated p and its corresponding ψ,χ, the identities ψ(0)=p,
χ(p)=0, χ(ψ(w))=w and ψ(χ(z))=z hold on the whole plane, as do
|ψ(w)−p|=|w| and |χ(z)|=|z−p|. On the whole Bρ we have
Im ψ(w)>0 and |ψ(w)+1|>1. For the left chart Re ψL(w)<d also
holds throughout Bρ, and for the right chart a<Re ψR(w) holds there.
In both cases, for every w∈Bρ,

ψ(w)∈T ⇔ Im w>0.

Thus upper points map into T, while the real diameter and lower half-ball
map outside T. The chart is analytic on the entire plane, continuous on
the whole ball (and hence relatively continuous on its closed-upper part).
Equivalently, for |z−p|<ρ, z∈T iff Im χ(z)>0.

For ANY homeomorphism e:T→{ζ∈ℂ:|ζ|<1} and ANY holomorphic
representative f on T with f(z)=e(z) there, there are ε>0 and H
holomorphic on Bε such that ε≤ρ and all these chart properties hold
on Bε, together with the following simultaneous conclusions:

- H(w)=f(ψ(w)) on Bε∩{Im w>0}.
- H(w)=1/conj(f(ψ(conj w))) on Bε∩{Im w<0}.
- |H(t)|=1 for every real t with |t|<ε.
- H has a strict complex derivative at zero and H'(0)≠0.
- H(w)≠0 for every w∈Bε.
- For w∈Bε with Im w<0, both f(ψ(conj w)) and its conjugate
  are nonzero; these are exactly the raw and conjugate reflected denominators.
- For every w∈Bε, |H(w)|<1 iff Im w>0.
- For w∈Bε with |H(w)|<1, the full source conclusion is
  Im w>0, ψ(w)∈T and H(w)=f(ψ(w)).

Each side and point has its own ε,H; these are not asserted to be equal
for different points or sides. The accepted same-domain disc-existence
theorem guarantees admissible examples of e,f. It is not used to restrict
these universal quantifiers or choose a normalized map. Values of any
whole-plane representative f outside T are unrestricted and never used.

The general analytic input is the following half-chart boundary form of
Schwarz reflection. Given a homeomorphism e:D→open unit disc and a
holomorphic representative f on D, an open set U containing a real x₀,
and a map ψ holomorphic on U∩{Im z>0}, relatively continuous on
U∩{Im z≥0}, mapping upper points into D and real points outside D,
there exists a holomorphic H on a ball about x₀ with upper agreement
f∘ψ, lower agreement 1/conj(f(ψ(conj z))), unit modulus on its real
diameter, a strict nonzero derivative at x₀, and the local equivalence
|H(z)|<1 iff Im z>0. This is the named existing general boundary theorem,
not a theorem about this triangle. Elementary complex algebra, reverse
triangle inequality, continuity and restriction of holomorphic functions
are the other background facts used below.

## Continuous proof

Since √2>0, v>0 and g=v/2>0. At either allowed p all three numbers
g, Im p and |p+1|−1 are positive. Their minimum is positive, so ρ>0;
also ρ≤g/2, ρ≤Im p/2 and ρ≤(|p+1|−1)/2.

Write w=x+iy. Since −iw=y−ix, the left chart satisfies
Re ψL(w)=a+y and Im ψL(w)=Im p−x.
For z=X+iY its inverse coordinate satisfies
Re χL(z)=−(Y−Im p), Im χL(z)=X−a.
The identities i(−iw)=w and −i(i(z−p))=z−p yield
χL(ψL(w))=w and ψL(χL(z))=z. At zero and p the centered identities
follow by direct substitution. As |i|=|−i|=1, multiplicativity of norm
gives |ψL(w)−p|=|w| and |χL(z)|=|z−p|.

For the right chart iw=−y+ix gives
Re ψR(w)=d−y and Im ψR(w)=Im p+x.
The inverse has Re χR(z)=Y−Im p and Im χR(z)=d−X.
Here (−i)(iw)=w and i(−i(z−p))=z−p prove both inverse identities.
Substitution gives ψR(0)=p, χR(p)=0, and multiplication by unit i or
−i proves the same two norm identities. Thus both coordinate pairs are
actual mutually inverse affine charts, with every orientation sign fixed.
Affine complex maps are polynomials of degree at most one, hence entire
and continuous. Their derivatives are −i,i for ψL,χL and i,−i for
ψR,χR, respectively, all nonzero.

Fix first a left-side p and |w|<ρ. The inequalities |x|≤|w| and
|y|≤|w| give
Im ψL(w)=Im p−x≥Im p−|w|>Im p−ρ≥Im p/2>0.
Moreover Re ψL(w)=a+y≤a+|w|<a+ρ≤a+g/2<d.
By the reverse triangle inequality and the chart norm identity,
|ψL(w)+1|≥|p+1|−|ψL(w)−p|=|p+1|−|w|
>|p+1|−ρ≥(|p+1|+1)/2>1.
These three strict inequalities hold for every w in Bρ, regardless of
its imaginary part. The sole remaining defining condition for T is
a<Re ψL(w)=a+y, equivalent to y>0. This proves the left membership
equivalence on the whole ball. If t is real then y=0 and Re ψL(t)=a,
so the strict left inequality fails. If y<0 then Re ψL(w)<a, which
also excludes T. Positive y satisfies all four defining inequalities.

Now fix a right-side p and |w|<ρ. The imaginary component satisfies
Im ψR(w)=Im p+x≥Im p−|w|>Im p−ρ≥Im p/2>0.
The opposite strip bound is
Re ψR(w)=d−y≥d−|w|>d−ρ≥d−g/2>a.
The reverse triangle inequality again gives
|ψR(w)+1|≥|p+1|−|w|>|p+1|−ρ
≥(|p+1|+1)/2>1.
Thus these three strict conditions hold throughout Bρ. The remaining
condition Re ψR(w)<d is d−y<d, equivalent to y>0. For real t,
Re ψR(t)=d, and the strict right inequality fails. If y<0 then
Re ψR(w)>d, again excluding T; if y>0 all four conditions hold.
This proves the right equivalence and each real-boundary exclusion.
For either side and |z−p|<ρ, set w=χ(z). The norm identity gives
|w|<ρ and the inverse identity ψ(w)=z converts the proved equivalence
into z∈T iff Im χ(z)>0. This is a local coordinate identity, not a
forward or inverse limit assertion at the boundary of the disc map.

Fix arbitrary e,f as in the statement. For the left chart take D=T,
U=Bρ, x₀=0 and ψ=ψL in the named reflection theorem. The ball is open
and contains zero since ρ>0. Entire regularity supplies holomorphicity
on its upper half and relative continuity on its closed-upper part.
The left membership equivalence supplies upper mapping, and its real
case supplies exclusion. These verify every chart hypothesis; the remaining
homeomorphism and representative hypotheses are exactly the given e,f.
For the right chart take the same D and x₀, U=Bρ with its right-side
radius, and ψ=ψR. Its entire regularity supplies the same regularity
hypotheses, while the right membership equivalence and Re ψR(t)=d
supply upper mapping and real exclusion. Thus the theorem applies to
each side, with no corner theorem, chosen disc map or extra boundary
value as a premise.

For either application it yields η>0 and H holomorphic on Bη, upper
and reflected lower agreement, unit real modulus, strict differentiability
at zero and H'(0)≠0. Its local side conclusion holds in a neighborhood
of zero; since open balls form a neighborhood basis there is q>0 such
that |H(w)|<1 iff Im w>0 for every w∈Bq within that conclusion's
neighborhood. We may decrease q to at most η without losing it.

Because zero belongs to the real diameter, |H(0)|=1. Continuity at zero
gives k₀>0 such that |H(w)−H(0)|<1/2 whenever |w|<k₀ within Bη.
Set k=min(k₀,η)/2>0. Then for |w|<k the reverse triangle inequality
gives |H(w)|≥|H(0)|−|H(w)−H(0)|>1/2. Choose the final shared radius

ε=½ min(ρ,η,q,k)>0.

Each of ρ,η,q,k is positive, and ε is at most each of them; hence Bε
is contained in every ball on which a preceding conclusion was asserted.
Restriction preserves chart analyticity/continuity and all whole-ball
component bounds and membership equivalences. It preserves holomorphicity
of H, both half-ball agreements, unit real modulus and side equivalence.
Strict derivative and its nonzero value at zero are unchanged. The bound
|H|>1/2 gives H≠0 throughout Bε, not just on one side.

If w∈Bε and Im w<0, then |conj w|=|w|<ε and
Im(conj w)=−Im w>0. Upper membership gives ψ(conj w)∈T and upper
agreement gives f(ψ(conj w))=H(conj w)≠0. Its conjugate is also
nonzero: if it were zero, conjugating again would give the original
number zero. The lower reflected reciprocal therefore has a nonzero
denominator on precisely its asserted lower half-ball. We do not evaluate
f on a real or lower chart point outside T. Finally, if |H(w)|<1 for
w∈Bε, side equivalence first gives Im w>0, chart membership then gives
ψ(w)∈T, and upper agreement gives H(w)=f(ψ(w)). These are all three
source conclusions at the same radius. This completes both local proofs.

The already established conformal disc existence for exactly T supplies
examples of e,f if desired. Nothing in the argument fixes such an example
or its normalization. No circle-side chart, ideal-cusp control, boundary
limit, closed-disc extension, marked normalization or global realization
has been used or concluded.

