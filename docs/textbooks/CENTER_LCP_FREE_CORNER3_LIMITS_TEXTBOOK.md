# Paired limits at the corner of angle pi/3

Canonical ordinary textbook proof, frozen 2026-09-25 after independent review GO.
Draft SHA256 b4f2ba26d499df795bf0d4a427b7d876476427d87393a549978d8123a9c211aa.
Review SHA256 066a9541af0af6cd3bc538586127157fbcf299023a4041299b805f774d333289.
No corrections; mathematical body preserved verbatim. Root fully read draft/review.

## Statement and established background

Put s=√3, b=s/2, a=−(2+√2)/2, c=−1/2+ib and
T={z∈ℂ:a<Re z<−1/2, Im z>0, |z+1|>1}.
Let Δ={y∈ℂ:|y|<1}. Fix ANY homeomorphism e:T→Δ and ANY
holomorphic representative f on T agreeing with e there. No values of f
outside T are prescribed. We prove that there is ζ with |ζ|=1 such that

lim_{z→c, z∈T} f(z)=ζ,    lim_{y→ζ, y∈Δ} e⁻¹(y)=c.

Both limits use the same e and the same ζ=H(0) for every admissible local
germ H described below. The inverse is regarded as complex-valued and is
evaluated only inside Δ. No normalization or boundary extension is assumed.

Use Arg w∈(−π,π] for w≠0. The principal cube root is
r(0)=0 and r(w)=|w|^(1/3) exp(i Arg(w)/3) otherwise. Define
C(u)=(c−conj(c)u)/(1−u) for u≠1, and phi(w)=C(r(w))
where defined. Let g=−1/2−a>0, R=min(1/2,g/(4s)) and δ=R³.
The established corner chart has these exact definitions and positive radii.
For |u|<R, writing u=x+iy and d_u=|1−u|², its concrete identities are

Re C(u)=−1/2−s y/d_u,
Im C(u)=b(1−|u|²)/d_u,
|C(u)+1|²−1=(3x−s y)/d_u.

In particular C(u)∈T iff y>0 and 3x−s y>0 on this small u-ball.
For |w|<δ, |r(w)|<R and phi is defined. It maps upper w into T,
is continuous at zero with phi(0)=c, and has the established upper/closed-
upper regularity. We will also verify directly the continuity at zero needed
below; no continuity across the negative ray away from zero will be used.

The established local germ theorem supplies, for the originally fixed e/f,
epsilon>0 with epsilon≤δ and H holomorphic on B(0,epsilon), satisfying:
H(w)=f(phi(w)) for upper w in this ball; |H(t)|=1 for real t there;
H has a strict complex derivative λ≠0 at zero; and throughout this ball

|H(w)|<1 implies Im w>0, phi(w)∈T and H(w)=f(phi(w)).

Fix ANY epsilon,H with these properties. Further reflected/nonvanishing
fields of the established germ are not needed for the present limits.
We do not reprove reflection or disc-map existence.

The named general boundary-chart inverse-limit theorem is used in its
ordinary form: if S⊂X, e:S→Δ is a homeomorphism represented by f on S,
psi is continuous at zero, H has a strict complex derivative λ≠0 there,
and on a neighborhood of zero |H(w)|<1 implies psi(w)∈S and
f(psi(w))=H(w), then e⁻¹(y)→psi(0) as y→H(0) within Δ.
No boundary extension is a hypothesis. Locally defined maps may be assigned
arbitrary values outside their neighborhoods; only their germs at zero enter.
Other background consists of elementary complex algebra, norm inequalities,
polar arguments, continuity and restriction/equality of relative limits.

## Continuous proof

Set ζ=H(0). Zero lies on the real diameter of the positive epsilon-ball,
so the real modulus assertion gives |ζ|=1.

Define the rational source coordinate
U(z)=(z−c)/(z−conj(c)) for z≠conj(c), and W(z)=U(z)³.
The pole is distance |c−conj(c)|=s from c. Choose the positive SOURCE
radius h=min(s/4,sR/4). If |z−c|<h, the reverse triangle inequality gives

|z−conj(c)|≥s−|z−c|>s/2,
|U(z)|≤2|z−c|/s<R/2<R.

The weak middle inequality is valid also at z=c; no positive numerator is
implicitly assumed. The final strict bound follows from |z−c|<h≤sR/4.
Thus every such z avoids the source pole and U(z)≠1. More precisely,

1−U(z)=(c−conj(c))/(z−conj(c))≠0,
c−conj(c)U(z)=(c−conj(c))z/(z−conj(c)).

Division of these two nonzero-denominator expressions proves C(U(z))=z.
This inverse identity has not yet selected a cube-root branch.

Now suppose also z∈T and write U(z)=x+iy. Since |U(z)|<R, the
established C identities apply to z=C(U(z)) with d_u>0. The strict
right inequality Re z<−1/2 gives y>0. The strict circle exterior
condition gives 3x−s y>0. Consequently x>y/s>0 and U(z)≠0.
Its principal angle theta=Arg U(z) is therefore in (0,π/2). The second
inequality says y/x<3/s=√3. Since tan is strictly increasing on
(0,π/2) and tan(π/3)=√3, it follows that 0<theta<π/3.
Thus the triangle conditions select the actual open sector, not merely a
possible cube root of the powered coordinate.

Write U(z)=q exp(i theta), q=|U(z)|>0. Then
W(z)=q³ exp(3i theta). Because 0<3theta<π, W(z) is in the open
upper half-plane and its principal argument is exactly 3theta, without
an added multiple of 2π. The defining principal-root formula now gives

r(W(z))=(q³)^(1/3) exp(i(3theta)/3)=q exp(i theta)=U(z).

Here (q³)^(1/3)=q uses q>0. Hence phi(W(z))=C(U(z))=z.
All denominators are legitimate: the source pole was excluded first and
|r(W(z))|=|U(z)|<R≤1/2 excludes the C pole. This reverse identity
is proved by sector/argument control, not inferred from the established
equation U(phi(w))³=w, which by itself would not distinguish the roots.

For access to the SAME target germ ball choose the positive source radius
h_epsilon=min(h,s epsilon^(1/3)/4). If |z−c|<h_epsilon, the preceding
norm estimate gives |U(z)|<epsilon^(1/3)/2, so
|W(z)|=|U(z)|³<epsilon/8<epsilon. For z∈T in that source ball,
the sector proof also gives Im W(z)>0 and phi(W(z))=z. Upper agreement
therefore yields

H(W(z))=f(phi(W(z)))=f(z).

Both f arguments are in T since they equal the given z. The equality holds
throughout T intersect B(c,h_epsilon). The source radius h_epsilon and
target radius epsilon have distinct roles; no norm-isometry is asserted.

The rational U is continuous near c because its denominator is nonzero
there, U(c)=0 and consequently W is continuous at c with W(c)=0.
H is continuous at zero on its open epsilon-ball. Composition therefore
gives H(W(z))→H(0) in a sufficiently small source neighborhood; relative
equality then gives f(z)→ζ as z→c within T.

Explicitly, given tau>0, continuity of H supplies eta>0 such that
|w|<eta and |w|<epsilon imply |H(w)−H(0)|<tau. Put
B=min(eta,epsilon)/2>0 and h_tau=min(h_epsilon,s B^(1/3)/4)>0.
For z∈T with |z−c|<h_tau, the same norm computation gives
|W(z)|<B/8<B≤eta and |W(z)|<epsilon. The earlier equality applies,
and |f(z)−ζ|=|H(W(z))−H(0)|<tau. This proves the full relative
estimate with neither a value f(c) nor any continuity assumption on f
outside T. The branch argument remains valid at every such z∈T; c itself
is not in T, since its right boundary equality fails the strict inequality.

For the inverse direction we need continuity of phi at zero from ALL
directions, not a holomorphic chart at zero. The root norm identity
|r(w)|=|w|^(1/3) proves r(w)→0 as w→0 even across its cut. For
|w|<δ the denominator satisfies |1−r(w)|>1/2, and

|phi(w)−c|=s|r(w)|/|1−r(w)|≤2s|w|^(1/3).

The estimate includes w=0; its right side tends to zero. Thus phi is
continuous at zero and phi(0)=c. There is no claim of two-sided continuity
at a nonzero negative-real argument or whole-ball holomorphicity of phi.

Apply the general inverse-limit theorem with X=ℂ, S=T, psi=phi and the
SAME e,f,H. Continuity and the center identity were just checked. The germ
supplies the strict derivative λ≠0. Its source implication is valid on
B(0,epsilon), an open neighborhood of zero, and gives phi(w)∈T and
f(phi(w))=H(w) whenever |H(w)|<1, reversing the stated equality.
Every evaluation of f in this implication is in T. The original agreement
f=e on T is unchanged. If total maps are desired, arbitrary assignments
outside the positive chart/germ neighborhoods do not affect these inputs.
All hypotheses are now met, so e⁻¹(y)→phi(0)=c as y→H(0)=ζ
within Δ. No value of the inverse outside Δ is involved.

Both limits have been proved for every admissible epsilon,H, at its own
unit boundary value H(0), with the originally supplied e/f. Existence of
one such germ supplies the stated existential paired receipt. General
principal-argument, norm and continuity reasoning are ordinary reusable
mathematics; the particular sector inequalities are the concrete triangle
substitution. No historical corner patch theorem has supplied any step.
No other corner, ideal limit, compactification, boundary extension, global
normalization or analytic realization is asserted. This completes the proof.
