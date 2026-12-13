# Open circular-side chart and reflected germ

CANONICAL ORDINARY PROOF, 2026-09-25. Different mathematical review GO, no corrections.
Root accepted the exact reviewed draft; this is not later-axis release.
Draft: CENTER_LCP_FREE_CIRCLE_SIDE_TEXTBOOK_DRAFT.md
SHA256 d358606f41728d5e4832c464a0e8d2f7badda9d19063126f7bfaac56c11379e3.
Review: CENTER_LCP_FREE_CIRCLE_SIDE_TEXTBOOK_REVIEW.md
SHA256 d22355082812958596b7c09f7a5bd4f247b53bdda9b11f84bb546e8cd623b87e.
Mathematical body below preserves draft lines5–168 byte-for-byte.

## Statement and background

Put a=−(2+√2)/2, d=−1/2 and
T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}.
Fix ANY p with a<Re p<d, Im p>0 and |p+1|=1.
Define the rational coordinate and its inverse by
F(z)=iz/(z+2) for z≠−2, and G(v)=2v/(i−v) for v≠i.
Put t=F(p), χ(z)=F(z)−t and ψ(w)=G(t+w).
We will prove t is real. The centered maps χ,ψ are mutually inverse on
their natural domains ℂ\{−2} and ℂ\{i−t}.

For explicit point-dependent radii set
m=min(Re p−a,d−Re p,Im p), D=|i−t|,
r=m/2, δ=min(D/2,mD²/8).
Both r and δ are positive. For |z−p|<r, all three inequalities
a<Re z<d, Im z>0 hold, z+2≠0 and
z∈T iff Im χ(z)>0.
For EVERY w∈Bδ={|w|<δ}, i−t−w≠0, ψ(w)+2≠0,
|ψ(w)−p|<r, a<Re ψ(w)<d and Im ψ(w)>0. Moreover

ψ(w)∈T iff Im w>0.

For real w in this ball, |ψ(w)+1|=1 and ψ(w)∉T; for lower
w, |ψ(w)+1|<1 and ψ(w)∉T. Both maps are holomorphic and analytic
on their natural open domains, continuous there, and have nonzero derivatives.
The centered identities ψ(0)=p, χ(p)=0 hold, and both inverse identities
hold wherever their initial arguments lie in the respective natural domains.
In particular ψ is analytic and continuous on the WHOLE Bδ, not merely
on its upper part.

For any homeomorphism e:T→open unit disc and any holomorphic representative
f on T agreeing with e, there exist one ε>0 with ε≤δ and H holomorphic
on Bε such that all these chart conclusions restrict to Bε, and:

- H(w)=f(ψ(w)) for upper w∈Bε;
- H(w)=1/conj(f(ψ(conj w))) for lower w∈Bε;
- |H(w)|=1 for real w∈Bε;
- H has a strict complex derivative at zero, H'(0)≠0;
- H(w)≠0 throughout Bε;
- for LOWER w∈Bε, both f(ψ(conj w)) and its conjugate are nonzero;
- throughout Bε, |H(w)|<1 iff Im w>0;
- if w∈Bε and |H(w)|<1, then Im w>0, ψ(w)∈T and
  H(w)=f(ψ(w)).

Radii and H may depend on p and e,f. No uniform radius along the side,
normalization, corner value or off-domain condition on f is assumed.
Same-domain conformal disc existence, already established, supplies examples
only; the germ remains universal in e,f.

The named general analytic input is half-chart boundary Schwarz reflection:
if e:D→open unit disc is a homeomorphism with holomorphic representative f,
U is open containing a real x₀, and ψ is holomorphic on U's upper part,
relatively continuous on its closed-upper part, maps upper points into D
and real points outside D, there is a holomorphic H near x₀ with the two
agreement formulas above, unit real modulus, strict nonzero derivative at x₀
and local equivalence |H(z)|<1 iff Im z>0. This existing general theorem
is background, alongside rational complex algebra, its holomorphic quotient
rule, norm inequalities, continuity and positive minimum/restriction facts.

## Continuous proof

Since Im p>0, p+2 cannot be zero: its imaginary part is Im p. Thus F(p)
is defined. Direct multiplication gives, for z=X+iY with z+2≠0,

Im F(z)=[X(X+2)+Y²]/|z+2|²
        =(|z+1|²−1)/|z+2|².

Indeed iz=−Y+iX, and multiplying this numerator by X+2−iY yields
imaginary part X(X+2)+Y². The denominator is positive. Since norms are
nonnegative, |z+1|²−1 is positive, zero or negative exactly when |z+1|
is greater than, equal to or less than one. At p it is zero, so t=F(p)
has imaginary part zero. Hence i−t has imaginary part one, is nonzero,
and D>0.

For z≠−2, direct subtraction yields
i−F(z)=2i/(z+2)≠0.
For v≠i, direct addition yields
G(v)+2=2i/(i−v)≠0.
The numerators are nonzero, so each formula both excludes the next pole
and licenses substitution into the other rational map. Computing gives
G(F(z))=2[iz/(z+2)]/[2i/(z+2)]=z, and
F(G(v))=i[2v/(i−v)]/[2i/(i−v)]=v.
Consequently G(t)=p, ψ(0)=p and χ(p)=0. If w≠i−t then
χ(ψ(w))=F(G(t+w))−t=w. If z≠−2 then
ψ(χ(z))=G(t+F(z)−t)=z; the preceding exclusion proves that χ(z)
is indeed in ψ's domain. Conversely ψ's image avoids −2. These are
identities on the natural domains, without a hidden division at a pole.

Both pole complements are open. Rational functions with nonzero denominator
are holomorphic there and therefore analytic and continuous. The quotient
rule gives F'(z)=2i/(z+2)² and G'(v)=2i/(i−v)². Thus
χ'(z)=2i/(z+2)² and ψ'(w)=2i/(i−t−w)² on their respective domains.
Their numerators and denominators are nonzero, proving all claimed nonzero
derivative facts, in particular at p and zero. The inverse identities and
continuity show these are actual mutually inverse coordinate maps.

Each of Re p−a,d−Re p,Im p is positive, so m>0 and r=m/2>0.
If |z−p|<r, the component inequalities |Re(z−p)|≤|z−p| and
|Im(z−p)|≤|z−p| imply
Re z>Re p−r≥a+m/2>a,
Re z<Re p+r≤d−m/2<d,
Im z>Im p−r≥m/2>0.
Thus z+2≠0. Three of T's four defining inequalities hold throughout
this ball; the fourth, |z+1|>1, is equivalent to Im F(z)>0 by the
computed formula. Since t is real, Im χ(z)=Im F(z), proving the
claimed source-side equivalence.

Since D,m>0, δ=min(D/2,mD²/8)>0. If |w|<δ, reverse triangle
inequality gives |i−t−w|≥D−|w|>D/2>0. Thus ψ(w) is defined.
Subtracting the two inverse values gives the exact identity

ψ(w)−p=G(t+w)−G(t)=2iw/[(i−t−w)(i−t)].

For w≠0, taking norms and using |i−t−w|>D/2 gives
|ψ(w)−p|<4|w|/D²<4δ/D²≤m/2=r.
For w=0 the same final bound follows from ψ(0)=p and r>0, without
cancelling a zero numerator in a strict inequality. Therefore ψ maps the
whole Bδ into the source ball just treated. Its image has the three
persistent inequalities, and ψ(w)+2≠0 also follows either from positive
imaginary part or the explicit formula for G(v)+2.

The inverse identity gives χ(ψ(w))=w. Applying source-side equivalence
therefore proves ψ(w)∈T iff Im w>0 for EVERY w∈Bδ. More explicitly,
Im F(ψ(w))=Im(t+w)=Im w and the positive-denominator formula reads
|ψ(w)+1|²−1=|ψ(w)+2|² Im w.
For real w this is zero, so |ψ(w)+1|=1 and the strict circle condition
fails. For lower w the right side is negative, giving |ψ(w)+1|<1 and
again exclusion; for upper w it is positive, giving the remaining strict
circle inequality. This verifies every orientation sign. Pole exclusion
throughout Bδ and rational regularity supply whole-ball analyticity and
continuity, and hence the required upper and relative closed-upper properties.

Now fix arbitrary supplied e,f. Apply the named half-chart reflection
theorem with D=T,U=Bδ,x₀=0 and this ψ. The ball is open and contains
zero because δ>0. Whole-ball analyticity implies upper holomorphicity,
whole-ball continuity implies relative closed-upper continuity, and the
membership and real-boundary computations provide upper mapping and real
exclusion. The remaining hypotheses are exactly the given e and f; none
concerns values outside T or an earlier circle/corner germ.

We obtain η>0,H holomorphic on Bη with upper and lower agreement, unit
real modulus and a strict nonzero derivative at zero. Its local side
equivalence holds throughout Bq for some q>0, because balls form a
neighborhood basis at zero; decrease q to at most η if necessary.
The real modulus conclusion at zero gives |H(0)|=1. By continuity choose
k₀>0 such that |H(w)−H(0)|<1/2 for |w|<k₀ within Bη.
Set k=min(k₀,η)/2>0. For |w|<k, reverse triangle inequality gives
|H(w)|≥1−|H(w)−H(0)|>1/2. Choose one final radius
ε=½min(δ,η,q,k)>0.

It is at most each of those four radii. Restriction thus preserves every
chart field on Bε, analyticity of H, both half-ball agreements, real unit
modulus, and the side equivalence. Derivative facts at zero remain unchanged.
The estimate |H|>1/2 makes H nonzero on the ENTIRE ball.
For lower w∈Bε, conjugation preserves its norm and changes the sign of
its imaginary part. Hence conj w is upper in Bε, ψ(conj w)∈T and
f(ψ(conj w))=H(conj w)≠0. Conjugating twice shows its conjugate is
nonzero as well. This proves precisely the lower-only raw and conjugated
denominator claims and makes the reflected reciprocal a genuine division
by a nonzero number. No evaluation of f at a boundary or lower image
outside T occurs. Finally |H(w)|<1 in Bε implies Im w>0 by the side
equivalence, then ψ(w)∈T by chart membership, then H(w)=f(ψ(w))
by upper agreement. All three source conclusions hold with that same ε.
This completes the local statement.
