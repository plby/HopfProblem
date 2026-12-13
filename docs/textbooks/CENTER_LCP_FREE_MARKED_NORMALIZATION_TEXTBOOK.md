# Supplied-map three-marked punctured normalization

Canonical ordinary textbook proof, frozen 2026-09-29 after DIFFERENT review
GO without corrections. Draft SHA256
 dad86eaeb9c75bfb23ba61f54a1cd61581da81b3d40812cff141a01bac063bd5;
review SHA256 5ee5f80caff346dfc0b812804f84edc655a493438c2d8e0b777badb33127a05e.
The mathematical body is unchanged; only this provenance header differs.
The retained closing review-pending sentence is historical draft provenance.
The accepted closed-disc proof is CENTER_LCP_FREE_CLOSED_DISC_TEXTBOOK.md,
SHA256 a9686225fda4ccc4b2376676d48ac6d40829eb4630dc8348f7844fc52a68f5cc;
its review is CENTER_LCP_FREE_CLOSED_DISC_TEXTBOOK_REVIEW.md,
SHA256 8a0e9f3ca83ce5529c1808781c80aef29a95a3bb4b18446ef38fe301a856cbdf.
Its supplied maps and single extending homeomorphism are fixed inputs.

## Statement and fixed notation

Write r=√2/2, s=√3/2, α=−1−r, and δ=−1/2. Let
T={z∈ℂ:α<Re z<δ, Im z>0, |z+1|>1} and Δ={z∈ℂ:|z|<1}.
In the one-point compactification X=ℂ∪{∞}, let i:ℂ→X be the finite
embedding, K=closure_X(i(T)), and D=i(T) as a subset of K. The map
j:T→D sends z to i(z). All subsets carry their subspace topologies.
The accepted marks are p₀=i(δ+is), p₁=i(α+ir), and p∞=∞.
They belong to K\D and are pairwise distinct, in this stated order.

Fix the arbitrary supplied homeomorphism e:T→Δ and representative f,
holomorphic on T and agreeing there with e. Fix the SAME homeomorphism
H:K→B, where B={z∈ℂ:|z|≤1}, supplied by the accepted closed-disc result.
Thus H(j(z))=f(z) for z∈T, and, for every x∈K,
|H(x)|<1 iff x∈D, while |H(x)|=1 iff x∉D.
We use these conclusions without redoing compactification or boundary limits.

Set a=H(p₀), b=H(p₁), c=H(p∞). These are pairwise distinct unit
complex numbers. The letters a and d below denote new normalization
constants, not the triangle bounds α and δ. Put

d=(b−c)/(b−a),   k=−Im(d),
M(z)=((z−a)(b−c))/((z−c)(b−a)) for z∈ℂ\{c}.

We prove k≠0 and construct a homeomorphism
N:K\{p∞}→Pₖ, where Pₖ={w∈ℂ:0≤k Im(w)}, by N(x)=M(H(x)).
It satisfies N(p₀)=0, N(p₁)=1, and for every x∈K\{p∞},

0<k Im(N(x)) iff x∈D;
Im(N(x))=0 iff x∉D.

In particular N maps D exactly onto the strict half-plane and maps
(K\D)\{p∞} exactly onto the real line. For z∈T it obeys the exact
identity N(j(z))=M(f(z)). Every occurrence of M has an argument different
from c; no value at its pole is defined or used. No sign of k is assumed.

## General three-unit-point calculation (FREE)

For this argument let a,b,c be any three pairwise distinct complex numbers
of norm one. Then a,b,c are nonzero, b−a≠0, b−c≠0, and c−a≠0.
Consequently d=(b−c)/(b−a) is defined and nonzero. On ℂ\{c} the stated
formula is equivalently M(z)=d(z−a)/(z−c); both denominators are nonzero.
For a unit complex number u, u conjugate(u)=1, so conjugate(u)=1/u.
Conjugating the quotient defining d therefore gives

conjugate(d)=(1/b−1/c)/(1/b−1/a)
             =a(b−c)/(c(b−a))=(a/c)d.

All divisions here are permitted by the exclusions just established.
Multiplication by c gives da=conjugate(d)c; multiplication by conjugate(c)
then gives da conjugate(c)=conjugate(d).

If k=−Im(d) were zero, d would be real and conjugate(d)=d. The equation
da=conjugate(d)c would become da=dc. Since d≠0 it would imply a=c,
contrary to distinctness. Thus k≠0, and hence k²>0. This establishes
nonvanishing only; changing the ordered triple may change its sign.

For z≠c multiply the quotient for M(z) by conjugate(z−c). Since
|z−c|² is a positive real number, this yields

M(z)=[d|z|²−d conjugate(c)z−da conjugate(z)+da conjugate(c)]/|z−c|².

The two middle terms have a real sum: the conjugate of
d conjugate(c)z is conjugate(d)c conjugate(z)=da conjugate(z).
The final term is conjugate(d). Taking imaginary parts gives the exact identity

Im(M(z))=Im(d)(|z|²−1)/|z−c|²
        =k(1−|z|²)/|z−c|².                                      (1)

Multiplying (1) by k gives

k Im(M(z))=k²(1−|z|²)/|z−c|².                                  (2)

The coefficient k²/|z−c|² is strictly positive. For every z≠c, therefore,
k Im(M(z))≥0 iff |z|≤1, and k Im(M(z))>0 iff |z|<1.
Here |z|≥0, so comparison of |z|² with 1 is equivalent to comparison of
|z| with 1. Likewise k Im(M(z))=0 iff |z|=1. Since k≠0, this last
condition is also equivalent to Im(M(z))=0. These are equivalences on
the whole punctured plane, not merely implications for points of the disc.

Define R(w)=(wc−da)/(w−d) on ℂ\{d}. Solving w(z−c)=d(z−a)
for z suggests this formula, but we verify all exclusions and inverse laws.
For z≠c,

M(z)−d=d(c−a)/(z−c)≠0.

Thus R(M(z)) is defined, and

M(z)c−da=d[c(z−a)−a(z−c)]/(z−c)
          =dz(c−a)/(z−c).

Dividing this expression by M(z)−d gives R(M(z))=z. Conversely, for
w≠d the formula for R gives

R(w)−c=d(c−a)/(w−d)≠0,
R(w)−a=w(c−a)/(w−d).

Consequently M(R(w))=d[R(w)−a]/[R(w)−c]=w. These computations prove
that M and R are mutually inverse bijections between ℂ\{c} and ℂ\{d}.
They also show directly that the inverse never takes the value c.

Restrict now to B\{c} and Pₖ. Equation (2) places M(z) in Pₖ whenever
z∈B\{c}. If w∈Pₖ, then w≠d, because
k Im(d)=−k²<0, whereas membership in Pₖ requires k Im(w)≥0.
Therefore R(w) is defined and is different from c. Applying (2) to R(w)
and using M(R(w))=w shows that |R(w)|≤1. Thus R(w)∈B\{c}.
The already verified inverse laws prove bijectivity of these restricted maps.
The strict and equality versions of (2) also show that R takes the strict
half-plane exactly into Δ and takes the real line exactly into the unit
circle with c removed. This proves the claimed exact ranges in both directions.

Complex addition and multiplication are continuous, and inversion is
continuous on the nonzero complex numbers. Hence the quotient defining M
is continuous on ℂ\{c}, and the quotient defining R is continuous on
ℂ\{d}: their denominator functions are continuous and never zero on
these respective domains. Restricting a continuous map to a subspace is
continuous. If its range lies in a subspace of its codomain, viewing the
map as valued in that subspace remains continuous, since every relatively
open set is the intersection with an ambient open set and has the same
preimage. Applying these facts to the two restricted maps proves that
M:B\{c}→Pₖ and R:Pₖ→B\{c} are continuous. Their inverse laws therefore
make M a homeomorphism with inverse R. Compactness of the punctured disc
is neither asserted nor needed for continuity of the inverse.

At a the numerator z−a vanishes and a−c≠0, so M(a)=0. At b both
b−a and b−c are nonzero, and cancellation gives M(b)=1. Both images
are in Pₖ because their imaginary parts vanish. The real line is precisely
the boundary of Pₖ in the plane, and {w:k Im(w)>0} is its interior:
continuity of the real-valued function w↦k Im(w) makes the strict positive
and negative sets open; at a zero value w, the points w+itk and w−itk,
for t>0, have values tk² and −tk² and approach w as t→0. Thus every
neighborhood of a real w meets both Pₖ and its complement. A point with
strict positive value has a neighborhood contained in Pₖ, and a point
with strict negative value has a neighborhood disjoint from Pₖ.
This also verifies the literal geometric meaning of the boundary and
strict-half-plane descriptions without choosing whether k is positive.

## Substitution of the supplied map and ordered marks (CHARGED)

Return to the fixed K,D,j,e,f,H and marks in the statement. The accepted
closed-disc receipt gives |a|=|b|=|c|=1 and their pairwise distinctness,
so every hypothesis of the general calculation is satisfied. Use exactly
its d,k,M,R; in particular k≠0, with no additional sign conclusion.

Restrict H to K\{p∞}. Its values lie in B\{c}: if H(x)=c=H(p∞),
injectivity of H forces x=p∞. Conversely, if z∈B\{c}, its preimage
H⁻¹(z) is not p∞, because otherwise z=H(p∞)=c. Restriction of H and
H⁻¹ therefore gives mutually inverse maps between these two punctured
spaces. They are continuous by the same subspace facts used above, since
the original H and H⁻¹ are continuous. This is a homeomorphism on the
punctured spaces, retaining the original H rather than selecting another.

Compose this restriction with the general homeomorphism M:B\{c}→Pₖ.
The result N is a homeomorphism, has the exact formula N(x)=M(H(x)),
and has inverse

N⁻¹(w)=H⁻¹((wc−da)/(w−d)),   w∈Pₖ.

All arguments in this inverse lie in B\{c}, as proved above, and its
values lie in K\{p∞}. Continuity of both composites and their inverse
identities follow by composition from the corresponding facts for the
two constituent homeomorphisms. In the forward formula H(x)−c≠0 and
b−a≠0. Thus its unsimplified cross-ratio denominator is also nonzero.

The finite marks p₀,p₁ differ from p∞, so both are in N's domain.
Their images are N(p₀)=M(a)=0 and N(p₁)=M(b)=1. Their order is
unchanged: the cubic corner maps to 0, the quartic corner maps to 1,
and the infinity mark is precisely the removed pole. N has no assigned
value at p∞, and none of these conclusions evaluates M at c.

For x∈K\{p∞}, equation (2) and the accepted norm equivalences give

0<k Im(N(x)) iff |H(x)|<1 iff x∈D,
Im(N(x))=0 iff |H(x)|=1 iff x∉D.

Since p∞∉D, every point of D lies in N's domain. Surjectivity of N
then upgrades the displayed pointwise equivalences to exact image statements:
N(D)={w:k Im(w)>0} and N((K\D)\{p∞})=ℝ, where ℝ is included in ℂ.
For example a strict-half-plane point has a preimage under N, and the first
equivalence forces that preimage into D; the second equivalence gives the
same converse argument for a real point and the punctured boundary.

Finally z∈T implies j(z)∈D and H(j(z))=f(z). Such a value f(z) has
norm strictly less than 1, whereas c has norm 1, so f(z)≠c. The formula
for N therefore gives, with every denominator permitted,

N(j(z))=M(f(z))=((f(z)−a)(b−c))/((f(z)−c)(b−a)).

The same f agrees with the same supplied e throughout T; neither has been
replaced or renormalized before applying this formula. No value of f at a
corner or infinity is used. Holomorphicity is part of the supplied-map
context but is not an extra ingredient in this topological normalization.

The three-unit-point algebra, oriented half-plane homeomorphism, inverse,
and subspace restriction/composition arguments are general FREE mathematics.
Only substituting the accepted H and its actual ordered triangle marks is
CHARGED. The stated inputs suffice; no mathematical gap was found. This
draft ends at the finite punctured normalization. It makes no positivity,
further reparameterization, doubled-sphere, period, gluing, homology, or
independent analytic-realization assertion, and establishes no complex
structure on the six-sphere. Independent mathematical review remains pending.
