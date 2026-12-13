# Corner-four chart and analytic boundary germ

CANONICAL ORDINARY PROOF — mathematical GO, 2026-09-25.
Different reviewer accepted the complete author draft without corrections.
Author: CENTER_LCP_FREE_CORNER4_TEXTBOOK_DRAFT.md
SHA256 bbdf41b95bd59809cfd82ff1eb41fc9fad87bea3a28c152b8d5f50da6bace94a.
Review: CENTER_LCP_FREE_CORNER4_TEXTBOOK_REVIEW.md
SHA256 15d8c96513571ca031039c408f89126fea8c83ae4d8cd73b4a111c1b82a81946.
The mathematical text below preserves draft lines8–191 byte-for-byte.
This acceptance is ordinary mathematics only; no later-axis GO is supplied.

## Statement, formulas, and background

Put s=√2, b=s/2, w₀=1+s, a=−(w₀+1)/2=−1−b, c=a+ib, and

T={z∈ℂ : a<Re z<−1/2, Im z>0, |z+1|>1}.

This is exactly the domain in the accepted corner-three proof. Its already
established conformal equivalence with the open unit disc is an input here;
no new or differently normalized disc map is selected. We use elementary
complex algebra, the principal logarithm on the slit plane, and the general
half-chart boundary form of Schwarz reflection stated below.

Use Arg w∈(−π,π] for w≠0. Define p(0)=0 and
p(w)=|w|^(1/4) exp(i Arg(w)/4) for w≠0. Put
ζ=exp(−iπ/4)=(1−i)/√2, r(w)=ζp(w), and
C(u)=(c−conj(c)u)/(1−u). Define φ(w)=C(r(w)) wherever r(w)≠1.
Only values on a ball with nonzero denominator will be used. The exact sector
is S={x+iy : y<0 and x+y>0}, equivalently −π/4<Arg u<0.

There is R with 0<R≤1 such that, for every |u|<R,
C(u)∈T if and only if u∈S. There is δ>0 such that φ is analytic at
every point of Bδ∩{Im w>0}, continuous relative to Bδ∩{Im w≥0},
maps the former into T, and excludes T on the real diameter. Here
Bδ={w∈ℂ:|w|<δ}. On the entire ball Bδ we have Im φ(w)>0,
1−r(w)≠0, φ(w)−conj(c)≠0, and

((φ(w)−c)/(φ(w)−conj(c)))⁴=−w.

Moreover, let e:T→{z:|z|<1} be ANY homeomorphism and let f be ANY
holomorphic representative of e: f is holomorphic on T and f(z)=e(z) for
every z∈T. A representative defined on the whole plane is allowed; its
values outside T are unrestricted and are never needed. There exist one
ε>0 and H holomorphic on Bε such that all the preceding chart conclusions
hold with ε in place of δ, and simultaneously:

- H(w)=f(φ(w)) for |w|<ε and Im w>0;
- H(w)=1/conj(f(φ(conj w))) for |w|<ε and Im w<0;
- |H(t)|=1 for every real |t|<ε;
- H has a strict complex derivative at 0 and H'(0)≠0;
- H(w)≠0 on the whole Bε;
- f(φ(conj w))≠0 for |w|<ε and Im w<0;
- for every w∈Bε, |H(w)|<1 if and only if Im w>0;
- if w∈Bε and |H(w)|<1, then φ(w)∈T and H(w)=f(φ(w)).

In particular the disc-existence result for this very T supplies examples
of e and f, while the germ assertion is universal in those choices.
The lower-side nonvanishing claim is deliberately restricted to Im w<0.
No assertion about arbitrary off-domain values of f is involved.

## Continuous proof

Since s²=2, b>0 and 2b²=1. Thus c+1=−b+ib has modulus one
and (c+1)²=−i. For u=x+iy with |u|<1 let d=|1−u|²>0.
Writing C(u)=a+ib(1+u)/(1−u) and multiplying by 1−conj(u)
gives

Re C(u)=a−2by/d,  Im C(u)=b(1−|u|²)/d.

Also C(u)+1=((c+1)−conj(c+1)u)/(1−u). If ρ=c+1, the difference
between the squared norms of its numerator and denominator is
2x−2 Re(ρ²conj(u)). Since ρ²=−i and Re(−i(x−iy))=−y, this is
2(x+y). Therefore

|C(u)+1|²−1=2(x+y)/d.

The denominators in these formulas are positive. Hence Im C(u)>0,
a<Re C(u) if and only if y<0, and |C(u)+1|>1 if and only if
x+y>0. The last equivalence uses nonnegativity of the norm, so that
|C(u)+1|>1 is equivalent to its square being greater than one.

To control the remaining strip inequality let g=−1/2−a=w₀/2>0 and set

R=min(1/2,g/(8b)),  δ=R⁴.

For |u|<R we have |1−u|≥1−|u|>1/2. Direct subtraction gives
C(u)−c=2ibu/(1−u), so
|C(u)−c|<4bR≤g/2. Thus Re C(u)<a+g/2<−1/2.
This argument also works when u=0, since 0<4bR. The right strip
inequality and positive imaginary part therefore hold throughout |u|<R.
Combining them with the two exact sign tests proves
C(u)∈T if and only if y<0 and x+y>0 on that whole ball.
This establishes the stated local sector, with 0<R≤1.

The polar definition gives |r(w)|=|w|^(1/4) for every w, including zero.
Consequently |w|<δ implies |r(w)|<R, for otherwise fourth powers
would give |w|≥R⁴. All the preceding estimates apply throughout Bδ.
For Im w>0, put q=|w|^(1/4)>0 and θ=Arg(w)/4−π/4.
Then −π/4<θ<0 and r(w)=q(cos θ+i sin θ).
Its imaginary part q sin θ is negative, and the sum of its real and
imaginary parts equals √2 q sin(θ+π/4)>0, since
0<θ+π/4<π/4. Thus r(w)∈S and φ(w)∈T.

For a positive real t, r(t)=t^(1/4)(1−i)/√2. Its real and imaginary
parts sum to zero, so |φ(t)+1|=1 and φ(t)∉T. Its imaginary part is
negative, so this is the circle side of the corner. For a negative real
t, Arg(t)=π and r(t)=|t|^(1/4)>0. Its imaginary part vanishes, so
Re φ(t)=a and φ(t)∉T; this is the left vertical side. At t=0,
r(0)=0 and φ(0)=c, with Re c=a and |c+1|=1, so both strict
conditions fail. These computations cover every real point in Bδ.

For every w∈Bδ, with no restriction on its argument, |r(w)|<R≤1/2.
The imaginary-part identity proves Im φ(w)>0. In addition,
C(u)−conj(c)=2ib/(1−u)≠0 and C(u)−c=2ibu/(1−u).
Their quotient equals u, so both chart denominators are justified on
the full ball. For w≠0 the polar formula gives p(w)⁴=w, and at zero
the same identity follows from the definition. Since ζ⁴=exp(−iπ)=−1,
r(w)⁴=−w for all w. Substitution proves the displayed fourth-power
inverse identity on the entire Bδ. In particular the minus sign is
forced by the rotation and is not a branch convention left undecided.

On the open upper half-plane, p(w)=exp(Log(w)/4), where Log is the
principal holomorphic logarithm. Hence r is holomorphic there. Since C
is a rational function holomorphic away from u=1 and this value has
been excluded on Bδ, φ is holomorphic, and therefore complex analytic,
near each point of the upper half-ball. On the closed upper half-plane
away from zero, Arg is relatively continuous, with value π on the
negative real ray and value zero on the positive real ray. Thus p and
r are relatively continuous there. At zero the identity
|r(w)|=|w|^(1/4) proves continuity from all directions. Composing with
the continuous C proves relative continuity of φ on the closed upper
half-ball, as well as full continuity at zero. We do not infer two-sided
continuity across the negative real ray away from zero: the lower
branch approaches argument −π, not π. Nor is whole-ball holomorphicity
of φ asserted.

We now use the following general half-chart boundary reflection theorem.
Suppose D⊂ℂ has a homeomorphism e onto the open unit disc, represented
by a holomorphic f on D. Suppose U⊂ℂ is open, x₀∈U is real, and ψ
is holomorphic on U∩{Im z>0}, relatively continuous on U∩{Im z≥0},
maps the former into D, and satisfies ψ(t)∉D for every real t∈U.
Then on some ball about x₀ there is a holomorphic H agreeing with
f∘ψ above the real axis and with 1/conj(f(ψ(conj z))) below it,
with modulus one on the real diameter. The theorem also gives strict
complex differentiability at x₀ with nonzero derivative and the local
equivalence |H(z)|<1 if and only if Im z>0. This general theorem is
our named standard boundary input; no theorem about a particular
corner or a normalized sphere map is being assumed.

Its boundary-norm mechanism is useful for tracking the hypotheses.
For upper points zₙ→t∈U on the real axis, suppose along a subsequence
|f(ψ(zₙ))|≤q<1. Compactness of {|v|≤q} gives a further subsequence
of these images converging to v in the open unit disc. Continuity of
e⁻¹ implies ψ(zₙ)→e⁻¹(v)∈D along it. Relative continuity of ψ also
implies ψ(zₙ)→ψ(t), contradicting ψ(t)∉D. Thus the boundary modulus
tends to one. Reflection, strict derivative and side correspondence
are the conclusions of the named general theorem. Its application
does not presume a boundary value of f or continuity from the lower
side of a root branch cut.

Fix arbitrary e and f as in the statement and apply this theorem with
D=T, U=Bδ, ψ=φ and x₀=0. The open ball contains zero because δ>0.
The upper holomorphicity, relative closed-upper continuity, interior
mapping and real-boundary exclusion were all established on this very
ball. The homeomorphism and holomorphic-representative hypotheses are
exactly those imposed on e and f. There are no normalization assumptions.
The theorem yields η>0 and H holomorphic on Bη, with both agreement
formulas, real modulus one, strict derivative and H'(0)≠0. It also
gives q>0 such that the side equivalence holds throughout Bq, after
shrinking q within its neighborhood if necessary.

Since |H(0)|=1 and H is continuous at zero, there is k>0, with k≤η,
such that |H(w)|>1/2 whenever |w|<k. Take the single final radius

ε=min(δ,η,q,k)/2>0.

Every chart statement and every germ statement now holds simultaneously
on Bε. In particular H is nonzero on this whole ball. If Im w<0 and
|w|<ε, then conj w lies in its upper half, so φ(conj w)∈T and
f(φ(conj w))=H(conj w)≠0. This proves that the denominator in the
lower reflection formula is actually nonzero on its claimed domain.
It does not assert nonvanishing of f evaluated on arbitrary lower-chart
or real-boundary points outside T. Finally, if |H(w)|<1 in Bε, the
side equivalence gives Im w>0; the upper chart property then gives
φ(w)∈T, and upper agreement gives H(w)=f(φ(w)). This proves the local
source correspondence with the same radius.

The accepted corner-three proof establishes existence of conformal disc
homeomorphisms on exactly this T, with the same a and same circle and
strip inequalities. Its witnesses may therefore be used here directly.
The universal assertion proved above also permits any later map once
it has independently been shown to satisfy the same e/f hypotheses.
No particular normalization, ideal-cusp control, global extension,
period construction or sphere-identification conclusion follows from
this bounded proof alone.
