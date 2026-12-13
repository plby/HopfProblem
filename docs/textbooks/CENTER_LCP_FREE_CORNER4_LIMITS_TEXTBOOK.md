# Paired limits at the corner of angle pi/4

Canonical ordinary textbook proof, frozen 2026-09-25 after independent review GO.
Draft SHA256 04dcec28b82342492ac83d23d1657b6c8e4a1a4481a19fd835b03ab69eac39cc.
Review SHA256 d5bf2032255e495019b345231182362b5da24e1ea48ad215466ec41e06a6aaa5.
No corrections; mathematical body preserved verbatim. Root fully read draft/review.

## Statement and established inputs

Put s=√2,b=s/2,a=−1−b,c=a+ib,g=−1/2−a>0 and
T={z∈ℂ:a<Re z<−1/2,Im z>0,|z+1|>1}. Let Δ={y:|y|<1}.
Fix ANY homeomorphism e:T→Δ and ANY holomorphic representative f on T
agreeing with e. Values of f outside T, if assigned, are unrestricted.
We prove that there is a unit complex number Z such that

lim_{z→c,z∈T} f(z)=Z,    lim_{y→Z,y∈Δ} e⁻¹(y)=c.

More precisely every admissible established local germ H gives both limits
with Z=H(0). The inverse is that of the SAME e, regarded as complex-valued
and evaluated only within Δ. There is no normalization or extension premise.

Use Arg w∈(−π,π] for w≠0. Define the principal fourth root
P(0)=0,P(w)=|w|^(1/4)exp(i Arg(w)/4) otherwise. Put
omega=exp(−iπ/4),r(w)=omega P(w),
C(u)=(c−conj(c)u)/(1−u),phi(w)=C(r(w)) wherever r(w)≠1.
The established corner chart uses R=min(1/2,g/(8b))>0 and δ=R⁴>0.
For |u|<R, writing u=x+iy,d_u=|1−u|²>0, it supplies

Re C(u)=a−2by/d_u,
Im C(u)=b(1−|u|²)/d_u,
|C(u)+1|²−1=2(x+y)/d_u.

The right strip inequality holds on this whole u-ball, and
C(u)∈T iff y<0 and x+y>0. On Bδ,|r(w)|=|w|^(1/4)<R,
so phi is defined, maps the upper part into T and has the established
upper/closed-upper regularity. Its powered equation is U(phi(w))⁴=−w,
where U(z)=(z−c)/(z−conj(c)); the minus sign comes from omega⁴=−1.
We will prove the required REVERSE identity separately by choosing the branch.

For the given arbitrary e/f, the established germ theorem supplies epsilon>0,
epsilon≤δ and H holomorphic on B(0,epsilon), with upper agreement
H(w)=f(phi(w)), unit modulus on its real diameter, a strict complex
derivative λ≠0 at zero, and throughout the same ball the implication

|H(w)|<1 implies Im w>0,phi(w)∈T,H(w)=f(phi(w)).

Fix ANY epsilon,H satisfying these properties. Further reflection and
nonvanishing fields are established but are not needed for these limits.
Neither disc existence nor reflection is reproved here.

The general boundary-chart inverse-limit theorem is existing background:
for S⊂X with e:S→Δ a homeomorphism represented by f, psi continuous
at zero, H with strict complex derivative λ≠0 there, and near zero
|H(w)|<1→psi(w)∈S,f(psi(w))=H(w), the inverse e⁻¹ tends to
psi(0) within Δ at H(0). No boundary extension is assumed. Only local
values of psi,H enter; arbitrary assignments outside their neighborhoods
permit total maps without changing the hypotheses. Other background is
elementary complex algebra, polar arguments, norm estimates and continuity.

## Continuous proof

Set Z=H(0). The positive epsilon-ball contains zero on its real diameter;
therefore |Z|=1.

Let L=|c−conj(c)|=2b=s>0. Define U(z)=(z−c)/(z−conj(c))
away from its pole and, crucially, W(z)=−U(z)⁴. Choose the positive
SOURCE radius h=min(L/4,LR/4). For |z−c|<h, reverse triangle gives

|z−conj(c)|≥L−|z−c|>L/2,
|U(z)|≤2|z−c|/L<R/2<R.

The non-strict middle bound includes z=c, where U(c)=0. Thus the source
pole is excluded throughout this neighborhood. For z≠conj(c), algebra gives

1−U(z)=(c−conj(c))/(z−conj(c))≠0,
c−conj(c)U(z)=(c−conj(c))z/(z−conj(c)).

Dividing proves C(U(z))=z, with every denominator already nonzero.
This rational inverse alone does not yet identify r(W(z)).

Suppose now z∈T and |z−c|<h. Write U(z)=x+iy. The established
component identities apply at |U(z)|<R and z=C(U(z)). Since Re z>a,
the real-part identity gives y<0. Since |z+1|>1, the circle identity
gives x+y>0. Hence x>−y>0, U(z)≠0 and its principal angle
theta=Arg U(z) lies in (−π/2,0). The ratio y/x>−1 gives
tan theta>−1=tan(−π/4); strict monotonicity of tangent on
(−π/2,π/2) therefore yields −π/4<theta<0.
These actual triangle inequalities select precisely the rotated-root sector.

Write U(z)=q exp(i theta) with q=|U(z)|>0. Then
U(z)⁴=q⁴ exp(4i theta), where −π<4theta<0. Multiplication by
−1 gives W(z)=q⁴ exp(i(4theta+π)). Now 0<4theta+π<π,
so Im W(z)>0 and its PRINCIPAL argument is 4theta+π, with no wrapping.
By the principal fourth-root definition and positivity of q,

P(W(z))=(q⁴)^(1/4)exp(i(theta+π/4))
        =q exp(i(theta+π/4)),
r(W(z))=exp(−iπ/4)P(W(z))=q exp(i theta)=U(z).

Thus phi(W(z))=C(U(z))=z. Source-pole exclusion was proved first;
the reconstructed root has norm |U(z)|<R≤1/2, so the C pole is also
excluded before this substitution. The minus sign in W is indispensable:
U(z)⁴ lies in the lower half-plane, whereas −U(z)⁴ has the needed
upper argument and compensates exactly for the rotation. Neither this
identity nor the branch choice was inferred just from U(phi(w))⁴=−w.
The polar calculation never uses q=0: c∉T because Re c=a, and the
strict wedge itself excludes zero. At z=c, separately, W(c)=0 and
phi(W(c))=phi(0)=c directly from the definitions.

To enter the SAME target epsilon-ball, take
h_epsilon=min(h,L epsilon^(1/4)/4)>0. For |z−c|<h_epsilon,
the preceding norm bound yields |U(z)|<epsilon^(1/4)/2 and
|W(z)|=|U(z)|⁴<epsilon/16<epsilon. If z∈T as well, the
sector argument gives Im W(z)>0 and phi(W(z))=z. Upper agreement gives

H(W(z))=f(phi(W(z)))=f(z)

on the entire relative neighborhood T intersect B(c,h_epsilon). Both f
arguments lie in T, being equal to z. The source radius h_epsilon is not
the target radius epsilon; no isometry or same-radius inverse rule is used.

The rational coordinate U is continuous near c because its denominator
does not vanish there. With U(c)=0, the map W=−U⁴ is continuous at c
and W(c)=0. Holomorphic H is continuous at zero on its open epsilon-ball.
Composition and equality on the relative neighborhood therefore give the
forward limit f(z)→H(0)=Z as z→c within T.

For the full explicit estimate, given tau>0 choose eta>0 by continuity
of H such that |w|<eta and |w|<epsilon imply |H(w)−H(0)|<tau.
Put B=min(eta,epsilon)/2>0 and h_tau=min(h_epsilon,L B^(1/4)/4)>0.
For z∈T with |z−c|<h_tau, the same norm calculation gives
|W(z)|<B/16<B≤eta and |W(z)|<epsilon. The prior equality applies,
so |f(z)−Z|=|H(W(z))−H(0)|<tau. This argument assumes neither
f(c) nor ambient continuity of f and keeps the original H throughout.

For the inverse limit, verify full continuity of phi at zero. Rotation has
unit norm, so |r(w)|=|w|^(1/4)→0 from EVERY direction, including across
the principal cut. For |w|<δ,|r(w)|<R≤1/2 and |1−r(w)|>1/2.
Direct subtraction yields phi(w)−c=(c−conj(c))r(w)/(1−r(w)), hence

|phi(w)−c|≤2L|w|^(1/4).

This includes w=0 and tends to zero, proving continuity there and phi(0)=c.
It asserts neither whole-ball holomorphicity nor two-sided continuity at a
nonzero negative-real point. Relative closed-upper continuity alone is not
being substituted for the full continuity needed by the inverse theorem.

Apply the general inverse-limit theorem with X=ℂ,S=T,psi=phi and the
SAME e,f,H. The chart continuity and center value have just been checked.
H has the same germ's strict derivative λ≠0. Its source implication holds
on the open positive epsilon-ball and gives phi(w)∈T and
f(phi(w))=H(w) whenever |H(w)|<1, after reversing its agreement.
Every such f evaluation is in T. The original representation f=e on T
supplies the remaining hypothesis. Arbitrary continuation outside the chart
neighborhood has no effect on these local statements. The conclusion is
e⁻¹(y)→phi(0)=c as y→H(0)=Z within Δ, with no inverse value outside Δ.

Both directions hold for every admissible epsilon,H and the originally
supplied arbitrary e/f, with one unit Z=H(0). Germ existence supplies the
existential paired receipt. The general Mobius algebra, sector argument,
root reconstruction, radius estimates and continuity reasoning are reusable
FREE mathematics at their natural hypotheses; the fixed c,T and its strict
sector tests are the CHARGED substitutions. No historical corner patch
theorem or the Corner3 limit theorem has supplied the distinct fourth-root
reconstruction. No ideal limit, compactification, closed-disc extension,
normalization, periods or global realization is inferred. The proof is complete.
