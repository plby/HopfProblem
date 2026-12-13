# Local ideal-cusp parameter and reflected germ

CANONICAL ORDINARY PROOF, 2026-09-25. Different mathematical review GO, no corrections.
Root accepted the exact reviewed draft; this is not later-axis release.
Draft: CENTER_LCP_FREE_IDEAL_CUSP_TEXTBOOK_DRAFT.md
SHA256 a02a725f359e06d15fb1c43cbc991f7b9fff9917a6214e6f34a387ffd9c3243f.
Review: CENTER_LCP_FREE_IDEAL_CUSP_TEXTBOOK_REVIEW.md
SHA256 ee83fb87449a298c7559e00c6c7d8b4a3ff9726001855c6db226d2347e477723.
Mathematical body below preserves draft lines5–135 byte-for-byte.

## Statement, domains and named background

Put v=1+√2, a=−(v+1)/2, d=−1/2, κ=v/(2π), and
T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}.
For q≠0 define
L(q)=a−iκ Log q,
where Log q=log|q|+i Arg q and Arg q∈(−π,π]. The formula is
holomorphic on the slit plane ℂ\(−∞,0], and is defined on the negative
real ray by the upper branch value Arg q=π. No value at zero is required.
In particular no finite-valued continuity at zero is asserted. Define the
positive quantitative radius R=exp(−1/κ).

Then κ>0, a+κπ=d and R>0. For every nonzero q,
Re L(q)=a+κ Arg q and Im L(q)=−κ log|q|.
For 0<|q|<R, Im L(q)>1. For upper q∈BR={|q|<R},
a<Re L(q)<d and L(q)∈T. For nonzero real q∈BR,
Re L(q)=a if q>0 and Re L(q)=d if q<0, so L(q)∉T.
The map L is analytic on the upper half-plane and relatively continuous
on the closed upper half-plane with zero removed, including its negative
real boundary. At zero it has no finite continuous extension.

For ANY homeomorphism e:T→open unit disc and ANY holomorphic representative
f on T equal to e there, there exist ε>0 and H holomorphic on Bε with
ε≤R and all the following simultaneous local conclusions:

- For upper q∈Bε, L(q)∈T and H(q)=f(L(q)).
- For lower q∈Bε, H(q)=1/conj(f(L(conj q))).
- For every real q∈Bε, including zero, |H(q)|=1.
- H has a strict complex derivative at zero and H'(0)≠0.
- H(q)≠0 on the WHOLE Bε.
- For LOWER q∈Bε, both f(L(conj q)) and its conjugate are nonzero.
- On Bε, |H(q)|<1 iff Im q>0.
- If q∈Bε and |H(q)|<1, then Im q>0, L(q)∈T and
  H(q)=f(L(q)).

The logarithmic parameter conclusions remain valid on their stated nonzero
or upper subdomains at ε. The point q=0 belongs to H's analytic domain,
not L's. In particular the real modulus statement at zero is about H alone.
No normalization, selected disc map, off-domain value of f or other boundary
germ is a premise. Established conformal disc existence for exactly T supplies
examples without restricting the universal e/f statement.

The named standard input is the general ideal-vertex boundary reflection
theorem. Its hypotheses are a homeomorphism e:D→open unit disc represented
by a holomorphic f on D, real A,B, a real c>0, inclusion
{z:A<Re z<A+cπ, Im z>B}⊂D, and exclusion from D of every z with
Im z>B and Re z=A or A+cπ. Its output is η>0 and H holomorphic on
Bη with upper agreement with f(A−ic Log q), lower reflected reciprocal,
unit modulus on the whole real diameter, strict nonzero derivative at zero,
and local equivalence |H(q)|<1 iff Im q>0. It requires no continuity
of the logarithmic parameter at zero. We use this existing general theorem,
not the finite half-chart theorem at a nonexistent finite chart center.
Other background consists of the principal logarithm, elementary real
logarithm/exponential laws, complex algebra, norm inequalities and continuity.

## Continuous proof

We have v>0 and π>0, hence κ=v/(2π)>0. Multiplying gives κπ=v/2,
so a+κπ=−(v+1)/2+v/2=−1/2=d. The complex logarithm formula for
nonzero q and multiplication by −i give
L(q)=a+κ Arg q−iκ log|q|, proving both component identities.

Since the real exponential is positive, R=exp(−1/κ)>0. If
0<|q|<R, strict monotonicity of real log gives
log|q|<log R=−1/κ. Multiplication by the negative number −κ reverses
the inequality, giving Im L(q)=−κ log|q|>1. This estimate applies
to every nonzero point of the ball, without an argument restriction.
If Im q>0, then q≠0 and 0<Arg q<π, whence
a<Re L(q)=a+κ Arg q<a+κπ=d.
If q>0 is real then Arg q=0 and Re L(q)=a; if q<0 is real
then Arg q=π and Re L(q)=d. These are the two edges, with their
orientations determined explicitly.

We now verify the entire high-strip and edge assumptions of the named
ideal theorem, rather than only their parameterized versions. Suppose
a<Re z<a+κπ and Im z>1. The width identity gives Re z<d, and
Im z>1 implies Im z>0. Since |z+1|≥|Im(z+1)|=Im z>1,
all four inequalities defining T hold. Thus the high strip with threshold
B=1 lies in T. If Re z=a then T's strict left inequality fails; if
Re z=a+κπ=d then its strict right inequality fails. This excludes both
edges, in particular all their points with Im z>1. Combining high-strip
inclusion with the previous component computations gives L(q)∈T for
upper q∈BR; combining edge exclusion with their real cases gives L(q)∉T
for nonzero real q∈BR.

On the open upper half-plane the principal logarithm is holomorphic, hence
so is L; in one complex variable it is therefore analytic. At a nonzero
point in the closed upper half-plane, log|q| and the upper branch of Arg
are relatively continuous; at a negative real point this branch approaches
π from above-half-plane arguments. The displayed component formula proves
relative continuity of L on that punctured closed half-plane. This says
nothing about continuity across the negative real branch cut from below.
For a positive real sequence qₙ=exp(−n/κ), we have qₙ→0 and
Im L(qₙ)=n. A finite continuous extension at zero would make these imaginary
parts converge to its finite imaginary part, which is impossible. This
elementary observation explains why zero is excluded from the parameter;
no compactification or global boundary-limit conclusion is involved.

Fix the arbitrary supplied e,f and apply the ideal-vertex theorem with
D=T,A=a,B=1,c=κ. The real parameters are as defined, κ>0 was proved,
the full high-strip inclusion and both edge exclusions were verified above,
and the homeomorphism and holomorphic-representative hypotheses are precisely
the given e,f. These exhaust its hypotheses. Its conclusion gives η>0,H
holomorphic on Bη, both agreement formulas on their open half-balls, unit
real modulus including at zero, strict derivative at zero and H'(0)≠0,
and the local side equivalence. The logarithm in either agreement is only
evaluated at an upper nonzero point (q itself or conj q), so the formulas
do not presuppose a value of L(0).

Choose h>0 so that the theorem's local side equivalence holds on Bh, and
put b=min(h,η)>0; it then holds throughout Bb, within the analytic domain.
By real unit modulus, |H(0)|=1. Continuity at zero gives k₀>0 with
|H(q)−H(0)|<1/2 for |q|<k₀ inside Bη. Put k=min(k₀,η)/2>0.
For |q|<k, reverse triangle inequality yields
|H(q)|≥|H(0)|−|H(q)−H(0)|>1/2.
Take the single final radius ε=½min(R,η,b,k)>0.

Every ball on which a preceding conclusion was established contains Bε.
Thus the upper parameter mapping, nonzero height estimates and real-edge
exclusion restrict to their respective parts of Bε; the holomorphic H and
its upper/lower agreements, real unit modulus and side equivalence restrict
there too. Strict derivative and its nonzero value at zero are unchanged.
The estimate |H|>1/2 proves whole-ball H nonvanishing.
For lower q∈Bε, |conj q|=|q|<ε and Im(conj q)=−Im q>0.
Consequently L(conj q) is defined and lies in T, and upper agreement gives
f(L(conj q))=H(conj q)≠0. Its conjugate is nonzero, because applying
conjugation twice is the identity. This establishes the LOWER-only raw and
conjugated denominator statements with no value of f outside T. Finally,
if |H(q)|<1 in Bε, side equivalence gives Im q>0, upper mapping gives
L(q)∈T and upper agreement gives H(q)=f(L(q)). This proves the full
source triple at the same radius and completes the local germ statement.
