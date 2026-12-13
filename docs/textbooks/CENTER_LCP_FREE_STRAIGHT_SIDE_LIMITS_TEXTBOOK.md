# Paired limits at open straight-side points

CANONICAL ORDINARY PROOF, 2026-09-25. Independent mathematical review GO,
no corrections; root read the complete draft and review before promotion.
Draft CENTER_LCP_FREE_STRAIGHT_SIDE_LIMITS_TEXTBOOK_DRAFT.md SHA256
c0143a6aeccb7b4ebfb5bdae62915c9e4184f6fe7f61308023b77e6c84792346.
Review CENTER_LCP_FREE_STRAIGHT_SIDE_LIMITS_TEXTBOOK_REVIEW.md SHA256
6041d5b65396df58358d735c5f4edc3cbc3c52eed57114cab78eb7dce0a10518.
Mathematical body below is copied byte-for-byte from the reviewed draft.

## Statement and conserved inputs

Let v=1+√2, a=−(v+1)/2, d=−1/2 and
T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}.
Write Δ={y∈ℂ:|y|<1}. Fix ANY homeomorphism e:T→Δ and ANY
holomorphic representative f on T, so f(z)=e(z) for z∈T. In particular
e⁻¹:Δ→T is the inverse of this same e; we regard its values as complex
numbers. If a representative f is defined outside T, those values are
unrestricted and never used.

For each left-side p satisfying Re p=a, Im p>0, |p+1|>1, and each
right-side p satisfying Re p=d, Im p>0, |p+1|>1, there is ζ∈ℂ with
|ζ|=1 such that

lim_{z→p, z∈T} f(z)=ζ,  lim_{y→ζ, y∈Δ} e⁻¹(y)=p.

Both limits use the SAME ζ, namely H(0) for any of the already established
local reflected germs H for that point and that e,f. Neither ζ nor the
germ is chosen by a normalization. A separate local germ may be used at
each point; no common boundary value for different points is asserted.

Here are the precise already established local inputs. At a left p put
ψ(w)=p−iw and χ(z)=i(z−p); at a right p put ψ(w)=p+iw and
χ(z)=−i(z−p). Let ρ=½min(d−a,Im p,|p+1|−1)>0.
The local straight-side theorem, for the supplied e,f, gives ε>0 with
ε≤ρ and H holomorphic on Bε={|w|<ε}. It supplies:
ψ(0)=p,χ(p)=0,ψ(χ(z))=z and |χ(z)|=|z−p| on the whole plane;
continuity of ψ,χ; exact local membership z∈T iff Im χ(z)>0 for
|z−p|<ε; upper agreement H(w)=f(ψ(w)) for upper w∈Bε;
|H(0)|=1; a strict complex derivative H'(0)≠0; and on Bε the
source implication |H(w)|<1→ψ(w)∈T and f(ψ(w))=H(w).
These are retained parts of the existing full chart/germ receipt. No new
reflection proof or off-domain hypothesis is required here.

The named general input for the inverse direction is the boundary-chart
inverse-limit theorem. Suppose D is a subset of a topological space X,
e:D→Δ is a homeomorphism represented by f on D, ψ:ℂ→X is continuous
at zero, H has a strict complex derivative λ≠0 at zero, and in some
neighborhood of zero
|H(w)|<1 implies ψ(w)∈D and f(ψ(w))=H(w).
Then e⁻¹(y) tends to ψ(0) as y tends to H(0) within Δ, with inverse
values regarded in X. No extension of e to the boundary is a premise.
We use this existing general theorem and do not reprove it. Elementary
continuity, restriction of limits and equality on a sufficiently small
neighborhood supply the forward direction.

## Continuous proof

First fix a left-side p and the SAME arbitrary e,f. Choose ε,H from its
established local germ and set ζ=H(0). Since ε>0, zero belongs to the
real diameter of Bε, so the germ's unit-modulus assertion gives |ζ|=1.
For z=X+iY, the left coordinate χ(z)=i(z−p) has
Im χ(z)=X−a. Thus if z∈T then Im χ(z)>0. It is centered and
norm-preserving: χ(p)=0 and |χ(z)|=|z−p|. Consequently, whenever
z∈T and |z−p|<ε, w=χ(z) lies in the upper part of Bε. Upper
agreement gives H(χ(z))=f(ψ(χ(z)))=f(z), using the full affine
inverse identity. Every evaluation of f in this equation is at a point
of T, since ψ(χ(z))=z∈T. Hence f and H∘χ agree on T∩B(p,ε),
a whole relative neighborhood of p for the asserted forward limit.

The map χ is continuous at p and sends p to zero. H is continuous at
zero because it is holomorphic on the open ball Bε containing zero.
Thus H∘χ tends to H(0)=ζ as z→p, with χ(z) eventually inside Bε.
For explicit restriction, given τ>0 choose δ₀>0 with δ₀≤ε such
that |w|<δ₀ implies |H(w)−H(0)|<τ; such a δ₀ follows from
continuity within the open domain. If z∈T and |z−p|<δ₀ then
|χ(z)|<δ₀ and the established equality gives |f(z)−ζ|<τ.
This is exactly convergence of f(z) to ζ as z→p within T.

For the inverse direction apply the named inverse-limit theorem with
X=ℂ,D=T, the supplied e and its representative f, the left affine ψ,
and this SAME H. The map ψ is continuous at zero and ψ(0)=p.
The germ supplies its strict derivative with nonzero value at zero.
Its source implication holds throughout Bε, which is a neighborhood
of zero since ε>0, and has precisely the required membership and equality
(equality may of course be read in either direction). The representation
condition f=e on T was fixed initially. All hypotheses are therefore
verified. The conclusion is e⁻¹(y)→ψ(0)=p as y→H(0)=ζ within Δ.
This uses exactly the boundary value already used for the forward limit.

Now fix a right-side p and the SAME arbitrary supplied e,f. Choose its
local ε,H and again put ζ=H(0), whose modulus is one by real unit
modulus at zero. This time χ(z)=−i(z−p) has Im χ(z)=d−Re z.
For z∈T this is positive because Re z<d. The norm identity is still
|χ(z)|=|z−p|, χ(p)=0 and ψ(χ(z))=z with ψ(w)=p+iw.
Thus for z∈T and |z−p|<ε, upper agreement gives
H(χ(z))=f(ψ(χ(z)))=f(z). Continuity of χ at p and H at zero
gives H∘χ→H(0). More explicitly, for τ>0 choose δ₀>0,δ₀≤ε,
with |w|<δ₀→|H(w)−H(0)|<τ; then |z−p|<δ₀,z∈T implies
|f(z)−ζ|=|H(χ(z))−H(0)|<τ. This proves the right forward limit.

For the right inverse limit use X=ℂ,D=T, this e,f,H and ψ(w)=p+iw.
The affine ψ is continuous at zero, ψ(0)=p, H has the same germ's
strict nonzero derivative, and its source implication holds on Bε. Thus
all hypotheses of the general theorem hold exactly as stated, now with
the right parameter; it yields e⁻¹(y)→p as y→H(0)=ζ within Δ.
Both limits again share the boundary value of this same germ.

All side hypotheses are strict except the specified vertical boundary
equality, so these applications concern the open sides and do not include
their corner endpoints. Nothing here selects the initial e,f; therefore
the paired receipts hold for every admissible e,f and every allowed point.
No closed-disc extension was needed to give meaning to either limit: f is
evaluated only in T and e⁻¹ only in Δ. This finishes the local statement.
