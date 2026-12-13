# Compactified native triangle — canonical textbook proof

Frozen 2026-09-26 after DIFFERENT mathematical review, GO without corrections.
Draft SHA256 df6f6f6f62f407a6f8534e96000cb7de4e105a1306fa43d3b0f0f8f1ddaae759.
Review SHA256 0a8a308808c5a5962cfeed7bda78b1c96b19a73f80cdefe4e8009b2212678343.
Mathematical body below is unchanged from draft lines 6–173.

## Exact statement and background

Set r=√2/2, s=√3/2, a=−1−r and d=−1/2. Thus
0<1/2<r<1, r²=1/2, s>0 and s²=3/4. In particular a<−1<d
and 0<d−a=1/2+r<2. Write z=x+iy and let

T={z∈ℂ:a<x<d, y>0, |z+1|>1}.

These are the same strip, circle exterior and upper-half-plane data as the
accepted local corner, straight-side, circle-side and ideal proofs. Define
X=ℂ∪{∞}, the one-point compactification, with finite embedding i:ℂ→X.
Let K=closure_X(i(T)), with its subspace topology, and let D=i(T)⊂K,
also with its subspace topology. In formulas involving elements of K we
identify them with their underlying points of X; this does not change equality.
We will prove that T is open and nonempty, K is compact Hausdorff, D is open
and dense in K, and j:T→D, j(z)=i(z), is a homeomorphism. Its inverse
sends the finite point i(z), z∈T, to its unique finite coordinate z.

The exact closure description is

K={∞} ∪ {i(x+iy): a≤x≤d, y≥0, |x+iy+1|≥1}.

Moreover K\D is the disjoint union of exactly these six sets:

1. {∞}.
2. {i(z): Re z=a, Im z>0, |z+1|>1}, the open left side.
3. {i(z): Re z=d, Im z>0, |z+1|>1}, the open right side.
4. {i(z): a<Re z<d, Im z>0, |z+1|=1}, the open circle side.
5. {i(a+ir)}, the left corner of angle π/4.
6. {i(d+is)}, the right corner of angle π/3.

“Open side” here specifies exclusion of the endpoints; it does not mean
open in K. The assertion is both exhaustive and unique: every point of
K\D lies in one listed set, and distinct listed sets do not intersect.
There is no real-axis segment or additional finite endpoint in this boundary.

Named standard inputs are Euclidean topology on ℂ=ℝ², continuity of real
and imaginary parts and the norm, continuity of the nonnegative square root,
Heine–Borel compactness, and elementary properties of subspaces and closure.
The plane is locally compact, noncompact and Hausdorff: closed bounded balls
are compact neighborhoods, Euclidean points separate by disjoint balls, and
the unbounded plane is not compact. Its one-point compactification is compact
Hausdorff, the finite embedding is an open topological embedding, and a
neighborhood basis at infinity is {∞}∪i(ℂ\C) for compact C⊂ℂ.
These compactification statements apply to exactly these plane hypotheses.
We use no analytic map, boundary extension or historical domain theorem.

## Continuous proof

Each strict inequality defining T is the inverse image of an open real
interval under a continuous real-valued function: Re, Im, or z↦|z+1|.
Their finite intersection is open. Let m=(a+d)/2. Since a<d we have
a<m<d. The point m+2i has positive height and |m+2i+1|≥2>1,
so belongs to T. This proves nonemptiness directly.

Put F={x+iy:a≤x≤d, y≥0, |x+iy+1|≥1}. The weak inequalities
define closed subsets by continuity, so F is closed in ℂ and contains T.
If i(z)∈K and z∉F, then ℂ\F is an open neighborhood of z disjoint
from T. Because i is open and injective, i(ℂ\F) is an open neighborhood
of i(z) in X disjoint from i(T). This contradicts i(z)∈closure_X(i(T)).
Hence every finite point of K has the stated weak inequalities. Notice that
this argument uses openness of the finite embedding, not a false assertion
that the unbounded finite set i(F) is closed in the compactification.

We prove the converse by actual approximations, including simultaneous
equalities at corners. Fix z=x+iy∈F. For 0<t<1 set

x_t=(1−t)x+t m,  y_t=√(y²+5t),  z_t=x_t+i y_t.

Since a≤x≤d and a<m<d, we have
x_t−a=(1−t)(x−a)+t(m−a)>0 and
d−x_t=(1−t)(d−x)+t(d−m)>0. Also y²+5t>0, so y_t>0.
To check the strict circle inequality, let Δ_t=x_t−x=t(m−x).
Both m and x lie in [a,d], giving |Δ_t|≤t(d−a)<2t.
The interval a≤x≤d gives −r≤x+1≤1/2 and hence |x+1|≤r<1.
Therefore

|z_t+1|²
= (x+1)²+y²+2(x+1)Δ_t+Δ_t²+5t
≥ |z+1|²−2|x+1||Δ_t|+5t
≥ |z+1|²+t
≥ 1+t>1.

The second weak bound follows already from |x+1|≤1 and |Δ_t|≤2t;
the extra Δ_t² is nonnegative. Nonnegativity of the norm now implies
|z_t+1|>1. Thus z_t∈T for every 0<t<1. As t→0 from above,
x_t→x and y_t→√(y²)=y because y≥0 and square root is continuous
on [0,∞). Taking, for instance, t_n=1/(n+2), n≥0, gives a sequence
z_{t_n}∈T converging to z. Continuity of i gives i(z_{t_n})→i(z),
so every neighborhood of i(z) meets i(T); hence i(z)∈K. This proves
both directions of the exact finite closure statement without a convexity
assumption on the exterior of the circle.

Infinity also lies in K. Use z_n=m+i(n+2), n≥0. Every z_n belongs to T
by the same midpoint/height argument. Given compact C⊂ℂ, the continuous
function Im is bounded above on C; for empty C there is nothing to prove.
Choose an upper bound M. For all sufficiently large n, n+2>M, so z_n∉C.
Consequently i(z_n) eventually belongs to {∞}∪i(ℂ\C). The stated
neighborhood basis proves i(z_n)→∞, and hence ∞∈K. Every point of X
is either infinity or uniquely finite, so this and the finite equivalence
prove the displayed formula for all of K.

Since K is a closure, it is closed in X. A closed subset of the compact
space X is compact; as a subspace of the Hausdorff space X, it is Hausdorff.
The set i(T) is open in X because T is open and i is an open embedding.
Therefore D=K∩i(T) is open in K. It is dense there: if x∈K and V is
any relatively open neighborhood of x in K, write V=K∩O with O open in X
containing x. From x∈closure_X(i(T)), O meets i(T), which is contained
in K; thus V meets D. This neighborhood criterion proves closure_K(D)=K.

The restriction j:T→D is bijective by injectivity of i and the definition
of D. It is continuous as the restriction of i with codomain its image.
Its inverse takes i(z) to z; it is continuous because the inverse from i(ℂ)
to ℂ is continuous for a topological embedding, and restriction to D has
image T with its subspace topology. More explicitly, for U open in T write
U=T∩V with V open in ℂ. Then j(U)=D∩i(V), open in D, so j is also
open and its inverse continuous. The topology on D inherited through K is
the same as that inherited directly from X by transitivity of subspaces.

It remains to classify the complement precisely. First every finite point
z=x+iy∈F has strictly positive height, in fact y≥r. Indeed
−r≤x+1≤1/2≤r implies (x+1)²≤r²=1/2. As |z+1|²≥1,
y²≥1−(x+1)²≥1/2=r². Together with y≥0 and r>0 this gives y≥r>0.
Thus there are no finite weak-closure points on the real axis. In particular
the strict Im condition cannot be the one that fails at a finite boundary.

For z∈F, failure of membership in T is now equivalent to
x=a OR x=d OR |z+1|=1. To see this, the weak inequalities and y>0
are known; if neither real endpoint equality holds, then a<x<d. If
the norm is not1, its weak lower bound makes it strictly greater than1.
All three strict conditions would then hold. Conversely each listed equality
violates a corresponding strict condition defining T.

At x=a, the circle equation reads r²+y²=1, so y²=1/2=r².
Since y≥0, this forces y=r; thus the left line and circle meet F at
exactly c_L=a+ir. At x=d the circle equation reads 1/4+y²=1,
so y=s by y≥0, giving exactly c_R=d+is. These points have norm |c+1|=1,
positive imaginary part, and satisfy the other real inequality strictly:
a<d, so c_L has Re<d and c_R has Re>a. They belong to F, hence their
finite images belong to K, and neither is in T. The formulas are exactly
the two corners in the established local receipts, not extra endpoints.

Now take any point of K\D. If it is infinity, it is case1. Otherwise write
it uniquely as i(z), with z∈F\T. If x=a, then either |z+1|>1 and
case2 holds, or |z+1|=1 and the preceding calculation gives case5.
If x=d, the analogous alternatives give case3 or case6. If neither endpoint
equality holds, a<x<d and the characterization of failure forces |z+1|=1,
giving case4. Positive height in all these alternatives was already proved.
This accounts for every point, without relying on a picture of the triangle.

Conversely each point in cases2–4 satisfies all weak inequalities, hence lies
in K, but its defining equality keeps it outside D. The same was checked
for the two corners; infinity belongs to K and is not finite, hence not D.
The six sets are pairwise disjoint: infinity cannot be finite; injectivity of
i reduces finite equalities to coordinates; a≠d separates left and right;
the open circle case has real coordinate strictly between them; and norm>1
on either open vertical side separates it from both norm1 corners and the
open circle. The two corners are distinct by their real coordinates. These
observations exclude every possible overlap. Each case is genuine: infinity,
a+2i, d+2i, −1+i, c_L and c_R respectively give examples, since
a<−1<d and the displayed norms/positive heights have the required values.

The proof uses reusable compactification, embedding, closure and compactness
facts, and the explicit approximation/inequality geometry of this T. No e/f,
boundary-limit transport, global boundary assembly, closed-disc homeomorphism,
normalization, period seed or analytic-realization claim has been introduced.
All requested targets hold with the stated six scopes; no mathematical gap
was found. This ends the ordinary proof before independent review/later axes.
