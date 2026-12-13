# Finite half-Ford coordinates and the same signed normalization

Canonical ordinary textbook proof, frozen 2026-09-29 after DIFFERENT
mathematical GO without corrections. Draft SHA256
 e6ed437b4ffbc6fab52d034691e02bd928b7a995ff795efcab08907c4f70eb40;
review SHA256 ed59f3af4763cd13807a3b3a3781f8efe33d0bbfc8032c10f23d98d7edeb2101.
The mathematical body is unchanged; retained draft-status wording below
is historical provenance, superseded by this freeze.
Accepted inputs: compactified-domain textbook/review; closed-disc textbook
a9686225fda4ccc4b2376676d48ac6d40829eb4630dc8348f7844fc52a68f5cc
and review8a0e9f3ca83ce5529c1808781c80aef29a95a3bb4b18446ef38fe301a856cbdf;
marked-normalization textbook04fea424d3c0a00ce4648fdfc5e6f7d78ecaf21684b1f98804d0fe81913c2324
and review5ee5f80caff346dfc0b812804f84edc655a493438c2d8e0b777badb33127a05e.
These are mathematical inputs. The marked result's formal certification is
pending; nothing here claims it has been implemented. No new proof of the
accepted interior-map existence, compactification or normalization is required.

## Statement and fixed supplied data

Put r=√2/2, s=√3/2, α=−1−r and δ=−1/2. Write

UHP={z∈ℂ:Im z>0},
T={z∈ℂ:α<Re z<δ, Im z>0, 1<|z+1|},
Q={z∈UHP:α≤Re z≤δ, 1≤|z+1|},
Q°={z∈UHP:α<Re z<δ, 1<|z+1|}.

All sets carry their subspace topologies. The identification Q°=T means
equality of their underlying complex points, with the same topology. Let
X=ℂ∪{∞} be the one-point compactification with finite embedding i. Put
K=closure_X(i(T)), D=i(T)⊂K and j(z)=i(z) for z∈T.
The ordered marks are p₀=i(δ+is), p₁=i(α+ir), p∞=∞.
Write q₀=δ+is and q₁=α+ir for their finite coordinates.

Fix ANY homeomorphism e:T→Δ, where Δ={w:|w|<1}, and a function
f:ℂ→ℂ holomorphic on T with f(z)=e(z) there. Fix its single accepted
extension H:K→B, B={w:|w|≤1}, satisfying H(j(z))=f(z) and
|H(x)|<1 iff x∈D, |H(x)|=1 iff x∉D. Set

a=H(p₀), b=H(p₁), c=H(p∞), d=(b−c)/(b−a), k=−Im d,
M(v)=((v−a)(b−c))/((v−c)(b−a)), R(w)=(wc−da)/(w−d).

The accepted normalization gives distinct unit a,b,c, k≠0 and the SAME
homeomorphism N:K\{p∞}→Pₖ, Pₖ={w:0≤k Im w}, with
N(x)=M(H(x)) and N⁻¹(w)=H⁻¹(R(w)). It includes all pole exclusions:
H(x)≠c for x≠p∞, and w≠d, R(w)∈B\{c} for w∈Pₖ.
It sends p₀ to0 and p₁ to1, and gives the strict and real-boundary
equivalences for every x in its domain. These statements are inputs here.

We prove that finite inclusion J:Q→K\{p∞}, J(z)=i(z), is a
homeomorphism with inverse the finite-coordinate map. Its composite
E=N∘J:Q→Pₖ is a homeomorphism, with explicit coordinates below,
E(q₀)=0, E(q₁)=1, and, putting Vₖ={w:0<k Im w} and A={w:Im w=0},

E⁻¹(Vₖ)=Q°, E⁻¹(A)=Q\Q°, E(Q°)=Vₖ, E(Q\Q°)=A.

Here preimages use the ambient-valued map on Q, not evaluation of E's
inverse outside Pₖ. This ambient map is proper, meaning that the inverse
image of every compact subset of ℂ is compact in Q. Its restriction to
the open set Q°=T is holomorphic and equals M∘f. For ε=1 if k>0 and
ε=−1 otherwise, ε²=1 and the same weak and strict half-planes result
when k is replaced by ε. This supplies the full signed-map data while
preserving E itself and the ordered0/1 values, not rescaling the map.

## Finite coordinates and the literal region

The accepted closure statement is
K={∞}∪i(F), where F={x+iy:α≤x≤δ, y≥0, |x+iy+1|≥1}.
Its accepted height bound says every point of F has y≥r>0. Consequently
F and Q have exactly the same complex points: membership in Q implies
all inequalities of F, and membership in F supplies the positive height
needed for UHP. Their topologies also agree: intersecting an open set of
UHP with Q gives Q∩O for an open O⊂ℂ, and conversely. This is the
transitivity of subspace topology, not a change to the geometric domain.

For completeness the customary extra Ford inequalities are redundant here.
Define the full finite Ford region by
F_F={z∈UHP:α≤Re z≤r, |z+1|≥1, |z|≥1}.
Then Q=F_F∩{Re z≤−1/2}. Indeed if x≤−1/2, then
|z+1|²−|z|²=2x+1≤0, hence |z+1|≤|z| by nonnegativity of norms.
Thus z∈Q implies |z|≥1; also x≤−1/2<r supplies the extra right
bound. The reverse inclusion simply retains α≤x, x≤−1/2 and |z+1|≥1.
With all four Ford inequalities strict, intersection with x<−1/2 similarly
gives Q°: the same squared identity gives |z|>|z+1|>1, and x<r.
No reflection, group action or orbit theorem enters this identification.

Define J(z)=i(z). Since z∈Q=F, i(z)∈K; it is finite and therefore
different from p∞. Thus J has precisely the promised codomain. Conversely,
for x∈K\{p∞}, the finite-or-infinite alternative in X gives a unique
z∈ℂ with x=i(z). The closure description forces z∈F=Q. Define L(x)=z.
Uniqueness follows from injectivity of i; this defines L without evaluating
a finite coordinate at infinity. We have L(J(z))=z for all z∈Q and
J(L(x))=x for all x∈K\{p∞}. These are both inverse laws and prove
bijectivity, including surjectivity onto every finite closure point.

The finite embedding i is continuous and is a homeomorphism from ℂ onto
the open subspace X\{∞}. Restricting its domain to Q and codomain to
J(Q)=K\{p∞} proves J continuous: if O is relatively open in that
codomain, write O=(K\{p∞})∩W for W open in X; then J⁻¹(O)=Q∩i⁻¹(W),
open in Q. The inverse of i on X\{∞} is continuous. Its restriction
to K\{p∞} has range Q, so is continuous as a Q-valued map: for
Q∩U with U open in ℂ, its preimage is the preimage of U under that
restricted continuous finite-coordinate map. These are exactly the open
sets of Q. Hence L is continuous and J is a homeomorphism. All nested
topologies through K or UHP are the same subspace topologies just used.

For z∈Q, J(z)∈D iff i(z)∈i(T), iff z∈T by injectivity of i,
iff z∈Q°. Conversely every point of D is finite and has its unique
coordinate in T. Therefore J⁻¹(D)=Q°, J(Q°)=D and
J(Q\Q°)=(K\D)\{p∞}. On Q° this J is exactly the original j.
The coordinates q₀,q₁ belong to Q by the accepted corner geometry, and
J(q₀)=p₀, J(q₁)=p₁, preserving cubic then quartic order.

The notation Q° indeed describes the interior, both in ℂ and in UHP.
Strict continuous inequalities show T is open and contained in Q.
If z∈Q\T, one of Re z=α, Re z=δ or |z+1|=1 holds by the accepted
boundary description. In the first case z−t for positive t→0 lies in
UHP but outside Q; in the second case use z+t. In the last case use
z_t=−1+(1−t)(z+1), 0<t<1. Its imaginary part is (1−t)Im z>0,
its circle norm is1−t<1, and z_t→z. Thus no neighborhood of such z
is contained in Q. This proves the interior assertion even at corners.
Since Q=F is closed in ℂ and the accepted geometry gives closure(T)=F,
its boundary is exactly Q\Q°, also relatively in UHP. No real-axis
piece is introduced because all points of Q have height at least r.

## The same composite and all range statements

Define E(z)=N(J(z)); this is a homeomorphism as the composite of two
homeomorphisms. Its inverse is L∘N⁻¹, so its explicit formulas are

E(z)=M(H(i(z)))
     =((H(i(z))−a)(b−c))/((H(i(z))−c)(b−a)),
E⁻¹(w)=L(H⁻¹((wc−da)/(w−d))) for w∈Pₖ.

For the first formula i(z)≠p∞, so H(i(z))≠c, while b≠a. Both
denominator factors are nonzero. For the second, the accepted inverse
receipt gives w≠d and R(w)∈B\{c}; hence H⁻¹(R(w)) lies in K
and cannot be p∞, since H(p∞)=c. L is consequently defined there and
its value belongs to Q. In particular i(E⁻¹(w))=H⁻¹(R(w)) and
H(i(E⁻¹(w)))=R(w). These coordinate formulas use only the original H.

Continuity of E follows by composition of J with N; continuity of E⁻¹
follows by composition of N⁻¹ with L. The inverse laws are explicitly
L(N⁻¹(N(J(z))))=L(J(z))=z and
N(J(L(N⁻¹(w))))=N(N⁻¹(w))=w. The two marked values follow from
J(q₀)=p₀ and J(q₁)=p₁: E(q₀)=0 and E(q₁)=1.

For every z∈Q the accepted normalization equivalences and J's interior
correspondence give
0<k Im E(z) iff J(z)∈D iff z∈Q°,
Im E(z)=0 iff J(z)∉D iff z∈Q\Q°.
These prove both preimage equalities in the statement. They also prove
the forward inclusions for the image equalities. For the reverse strict
inclusion, w∈Vₖ lies in Pₖ, so surjectivity supplies z=E⁻¹(w)∈Q;
the strict equivalence forces z∈Q°. For w∈A, k Im w=0 implies
w∈Pₖ; its preimage is in Q\Q° by the second equivalence. Hence both
image equalities hold, not merely boundary containment. Equivalently for
w∈Pₖ, E⁻¹(w)∈Q° iff w∈Vₖ and E⁻¹(w)∈Q\Q° iff w∈A.

## Properness of the ambient map

Let E_C:Q→ℂ denote E followed by the inclusion of Pₖ in ℂ. This map
is continuous. The real-valued function w↦k Im w is continuous, so Pₖ,
its inverse image of the closed set[0,∞), is closed in ℂ. Let C⊂ℂ
be any compact set, including the empty set. Then C∩Pₖ is a closed
subset of C and therefore compact. It is compact also as a subspace of
Pₖ: any cover by relatively open sets lifts to an ambient open cover of
the same points, to which compactness applies. The continuous inverse
E⁻¹:Pₖ→Q maps this compact set to a compact subset of Q. Its image
is exactly E_C⁻¹(C), since E(z) always lies in Pₖ and the two maps are
inverses. Thus E_C has compact preimages of every compact set, as required.
This uses closedness of the target and the homeomorphism, not compactness
of Q or of a punctured disc. It asserts nothing about properness of a map
defined on all UHP by an arbitrary extension outside Q.

## Holomorphicity on the actual open interior

For z∈T=Q°, J(z)=j(z) and H(j(z))=f(z). Hence E_C(z)=M(f(z)).
Since f(z)=e(z)∈Δ, |f(z)|<1. But |c|=1, so f(z)≠c; also b−a≠0.
Thus the denominator (f(z)−c)(b−a) never vanishes on T. The rational
map M is holomorphic on ℂ\{c}: its numerator and denominator are
polynomials in the argument, and its denominator has no zero there.
The set T is open, f is holomorphic on T and f(T)⊂ℂ\{c}; the
holomorphic composition theorem therefore proves M∘f holomorphic on T.
Equivalently the displayed quotient has holomorphic numerator/denominator
and nowhere-zero denominator on T. Agreement proves E_C|T holomorphic.
No derivative or analytic extension at a side/corner, and no value of f
at infinity, is claimed. A homeomorphism alone did not supply this step;
the supplied holomorphic f and its exact agreement were essential.

## Sign conversion and the complete signed map

Define ε=1 if k>0 and ε=−1 otherwise. Since k≠0, the second case
has k<0. In either case ε²=1. For every real t,

0≤εt iff 0≤kt, and 0<εt iff 0<kt.

Indeed for k>0 multiplication by k preserves both orders, and εt=t.
For k<0 the weak right condition is equivalent to t≤0, and the strict
right condition to t<0, since multiplication by a negative number reverses
order. These are exactly0≤−t and0<−t respectively. This proves both
directions, including t=0, without assuming a positive orientation.

Apply these equivalences with t=Im w. The sets Pₖ and P_ε coincide,
as do their strict half-planes. The map E_C is unchanged: no multiplication
of its values has occurred, so its0/1 marks and inverse formula persist.
It is continuous and injective on Q, with image exactly P_ε. On Q\Q°
its imaginary part is zero. On Q° it satisfies0<ε Im E_C(z); conversely
strict positivity within Q characterizes Q°. The ambient map is proper
by the preceding argument and holomorphic on Q°. Its strict and boundary
images/preimages are the already proved ones, now also written using ε.

If a function on UHP rather than on Q is desired, define F(z)=E_C(z)
for z∈Q and F(z)=0 for z∈UHP\Q. This defines every value without
extending H, N or any rational formula to an excluded point. Its restriction
to Q is exactly E_C, and therefore is continuous and injective, has image
P_ε and real boundary values, is proper as a map Q→ℂ, and satisfies
the same interior positivity. Because T is open in UHP and contained in Q,
F agrees with the holomorphic expression M∘f on the entire open set T;
its restriction there is holomorphic. No continuity across Q's boundary,
holomorphicity off T, or properness of F:UHP→ℂ is asserted. In particular
the image statement is F(Q)=P_ε, not a new conclusion about other sources.

## Existence assembly and scope

The proof above holds for every supplied admissible pair e,f and its fixed
H. Such pairs actually exist by the accepted interior-map existence result:
it supplies a homeomorphism T→Δ and a holomorphic representative agreeing
on T. Its established proof discharges the actual open, nonempty, proper,
simply connected domain hypotheses; none is an extra realization assumption.
Choose this pair once. Apply the accepted closed-disc extension once to get
H and its ordered marks. Apply the accepted marked normalization to these
same data to get N, then form the J and E just proved. This obtains actual
signed-map data. It does not choose another H or normalize e a second time.
The supplied-map version is stronger in its quantification and remains valid;
the existence version is merely this one permitted instantiation.

Subspace restriction, homeomorphism composition, closed-target properness,
sign algebra and holomorphic composition are general FREE mathematics.
The literal triangle inequalities, finite-coordinate/mark identification and
their substitution into those facts are CHARGED. This is a mathematical
distinction only; no formal decomposition, file placement or interface is
chosen here. No old uniformization or signed-map theorem is a proof input.

This proof stops before reflection/folding and orbit descent. It constructs
neither a doubled quotient nor a sphere biholomorphism, analytic quotient
charts, periods tau/mu/beta, toric corrections, a glued Center or a global
analytic realization. No further mathematical premise was needed for the
finite-coordinate/signed-map result. Independent review remains required.
