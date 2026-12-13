# Canonical finite Ford folding proof

Frozen 2026-09-29 after DIFFERENT mathematical GO without corrections.
Draft SHA256 9afa72325173b7f9e4c2b568be1006e5251dfdbc59af0a2bc3cd990b656389e7.
Review SHA256 3fd0b46601322024a49494d26899a6630b56284d62b319ad0696e10736f8737f.
The complete reviewed draft follows byte-for-byte; its pending-review wording
is historical and superseded by this canonical freeze. Mathematics unchanged.

# Finite reflection and folding of the signed half-Ford map

Ordinary mathematical draft, 2026-09-29; independent mathematical review
pending. This proof uses the accepted half-Ford mathematics, not a new
choice of normalization. Its canonical source is
CENTER_LCP_FREE_HALF_FORD_TEXTBOOK.md, SHA256
6cdfd366374d2c0f2f03e13d0911548be30a933046a4308541fc5827e16a7926,
with independent review SHA256
ed59f3af4763cd13807a3b3a3781f8efe33d0bbfc8032c10f23d98d7edeb2101.

## Data and precise conclusion

Put r=√2/2, s=√3/2, α=−1−r and δ=−1/2. Let U be the upper
half-plane. All subsets of the plane carry their subspace topologies. Set

Q={z∈U: α≤Re z≤δ, |z+1|≥1},
T={z∈U: α<Re z<δ, |z+1|>1},
R={z∈U: α≤Re z≤r, |z+1|≥1, |z|≥1},
R₀={z∈U: α<Re z<r, |z+1|>1, |z|>1}.

Fix the SAME supplied half-domain homeomorphism
E:Q→Pε, where Pε={v∈ℂ: ε Im v≥0} and ε∈{1,−1}.
The accepted result supplies continuity, injectivity and surjectivity of E,
continuity of its inverse, and for every z∈Q the equivalences

ε Im E(z)>0 ⇔ z∈T,     Im E(z)=0 ⇔ z∈Q\T.

It also supplies compactness in Q of E⁻¹(C) for every compact C⊂ℂ,
closure(T)=Q, closedness of Q in ℂ, and the ordered values
E(q₀)=0, E(q₁)=1, where q₀=δ+is and q₁=α+ir.
Here E⁻¹(C) means preimage under the ambient-valued map; when applied
to a point of Pε, E⁻¹ denotes the inverse homeomorphism instead.
The fixed E is the accepted composite for the original supplied e,f,H,N.
Nothing in this proof alters those data or multiplies E by a sign.

Define ρ(z)=−1−conj(z). We will prove R=Q∪ρ(Q), with overlap
S={δ+iy:y≥s}. The folded map F:R→ℂ is specified by

F(z)=E(z) for z∈Q,     F(z)=conj(E(ρ(z))) for z∈ρ(Q).

These rules agree on S. The map is continuous, onto ℂ, proper in the
compact-preimage sense, and satisfies F(ρ(z))=conj(F(z)). For z,w∈R,

F(z)=F(w) ⇔ z=w or [w=ρ(z) and z∉R₀].

In particular every non-singleton fibre has exactly two reflected boundary
points. We will also identify the real-value locus, retain the ordered
marked values, and prove the exact compact-preimage formula for every
compact C⊂ℂ. No quotient or orbit-space conclusion is part of the theorem.

## General topological and algebraic prerequisites

We use the following standard facts independently of this particular region.
If a space X is the union of finitely many closed subspaces and continuous
maps on these subspaces agree on overlaps, their common map to any space Y
is continuous. Indeed the inverse image of a closed subset of Y is a finite
union of subsets closed in the closed pieces, hence closed in X.

Continuous images and finite unions of compact sets are compact. Compactness
of a subset does not change when it is viewed in a subspace containing it:
relative open covers are precisely restrictions of ambient open covers.
Thus inclusion or restriction of codomain causes no compactness ambiguity.
A homeomorphism takes closed sets to closed sets and compact sets to compact
sets. Complex conjugation is a continuous involution, preserves the norm,
and reverses imaginary parts; in particular it fixes exactly the real line.
For a nonzero real ε, a real number t with εt≥0 and εt≤0 has t=0.
For ε=±1, every real t satisfies either εt≥0 or −εt≥0.
These are general reusable facts; below we substitute the fixed geometry.

## Reflection and the closed cover

Writing z=x+iy gives ρ(z)=−1−x+iy. Consequently ρ²(z)=z,
Im ρ(z)=Im z, Re ρ(z)=−1−Re z, and
|ρ(z)|=|z+1|, |ρ(z)+1|=|z|. It is a homeomorphism of ℂ and of U.
Its fixed points are exactly the line x=δ. It swaps α and r, since
−1−α=r and −1−r=α, so the defining inequalities show ρ(R)=R
and ρ(R₀)=R₀, in both directions by applying the involution again.

The elementary identity |z+1|²−|z|²=2x+1 implies that when x≤δ,
|z+1|≤|z|. Thus every z∈Q satisfies |z|≥1 and x≤r, hence lies
in R. Conversely R membership together with x≤δ retains precisely
the inequalities of Q. Therefore Q=R∩{x≤δ}.
Applying ρ gives ρ(Q)=R∩{x≥δ}; explicitly it is
{z∈U:δ≤x≤r, |z|≥1}, the other circle inequality being redundant.
Every real x is ≤δ or ≥δ, proving R=Q∪ρ(Q).

Their intersection consists of points in R with x=δ. At such a point,
|z|²=|z+1|²=1/4+y². Because y>0, both norm inequalities are
equivalent to y≥√3/2=s. Hence the overlap is exactly S as stated.
Each point of S is fixed by ρ and lies in Q\T, including its endpoint q₀.
Since Q is closed in ℂ and ρ is a homeomorphism, both pieces are closed
in ℂ and hence in R. Their union R is closed in ℂ as well.
In particular the finite closed-cover gluing theorem really applies;
the pieces are not merely relatively open half-planes.

## Interior, boundary and the fixed axis

On the strict left side x<δ, the same squared-norm identity gives
|z|>|z+1|. It follows that R₀∩{x<δ}=T: membership of T gives
both strict circle bounds and the strict right strip bound x<r;
the reverse implication retains α<x<δ and |z+1|>1.
Reflecting gives R₀∩{x>δ}=ρ(T). On x=δ the strict circle
conditions are exactly y>s. Thus, writing S⁺={δ+iy:y>s},

R₀=T∪S⁺∪ρ(T),

and these three sets are disjoint. In particular on Q with x<δ,
z∈R₀ iff z∈T; on the seam the points above q₀ are in R₀
although they are boundary points of Q. This distinction is essential.

For completeness R₀ is the interior of R, both in ℂ and in U.
Its strict continuous inequalities make it open in ℂ and contained in R.
If z∈R\R₀, at least one of x=α, x=r, |z+1|=1 or |z|=1
holds. At x=α, points z−t, t>0 tending to zero, remain in U and
violate the left strip bound. At x=r use z+t. At |z+1|=1 use
−1+(1−t)(z+1), 0<t<1; these approach z, have positive imaginary
part (1−t)y, and have distance 1−t from −1. At |z|=1 use
(1−t)z, again with positive imaginary part and norm 1−t.
Each sequence lies outside R, regardless of the other inequalities.
Thus such a z is not interior even at intersections of boundary pieces.
No point outside R can be interior of R, proving the assertion.

Also closure(R₀)=R: R is closed and contains R₀; conversely T⊂R₀
and closure(T)=Q imply Q⊂closure(R₀), and reflection gives
ρ(Q)⊂closure(R₀). The cover supplies the reverse inclusion.
Consequently the frontier of R is R\R₀ in either ambient space.
The reflected corner q₁′=ρ(q₁)=r+ir lies on the right strip/circle
boundary. The two q₁ corners are distinct; q₀ is the unique intersection
of the seam with this frontier, since S\R₀={q₀}.

## Definition, restrictions and continuity of the same folded map

For z in the right piece, ρ(z)∈Q, so E(ρ(z)) is legitimately
defined. On S we have ρ(z)=z and z∈Q\T; hence E(z) is real,
and E(z)=conj(E(ρ(z))). This proves agreement of the two formulas,
including q₀. Define F by their common value; equivalently choose the
left formula when x≤δ and the right formula when x>δ. Agreement
shows the right restriction also holds at equality, not merely off the seam.

The left restriction is continuous as E followed by inclusion in ℂ.
The right restriction is the composite of the continuous restricted ρ,
the same E and conjugation. The finite closed cover just proved and its
overlap agreement therefore prove continuity of F on all R.
No extension of E to points outside Q or at infinity has been used.

If z∈Q, its reflection is in the right piece, and
F(ρ(z))=conj(E(ρ²(z)))=conj(E(z))=conj(F(z)).
If z is in the right piece, ρ(z)∈Q, and
conj(F(z))=conj(conj(E(ρ(z))))=E(ρ(z))=F(ρ(z)).
These computations agree on the fixed axis and prove equivariance everywhere.
They retain exactly E on the left, rather than a reoriented or rescaled map.

## Surjectivity for both orientations and real values

Let v∈ℂ. If ε Im v≥0, v∈Pε, so choose the actual inverse
z=E⁻¹(v)∈Q. Then F(z)=v. If ε Im v<0, conjugation reverses
the sign, so conj(v)∈Pε. Set u=E⁻¹(conj(v))∈Q and z=ρ(u)∈R.
The right restriction gives F(z)=conj(E(u))=v. This exhausts all
complex v for ε=1 and ε=−1 alike. Real v may use the first case;
the second reflected inverse is also available and is identified below.

On Q, F is real exactly on Q\T. On the right piece, F is real
exactly when ρ(z)∈Q\T. The interior decomposition now gives
the exact ambient description

{z∈R: Im F(z)=0}=(R\R₀)∪S.

Indeed away from the axis, failure of T on the left or of ρ(T) on the
right is precisely failure of R₀; on the axis every value is real.
In particular all frontier values are real, but not only frontier values:
the interior seam S⁺ also has real values. We do not conflate the
half-domain boundary with the boundary of the full region.
The ordered values persist literally: F(q₀)=0 and F(q₁)=1.
Equivariance and reality also give F(q₁′)=1, while ρ(q₀)=q₀.

## The exact fibres, including axis and corner cases

On Q the map F=E is injective. On the right piece it is injective too:
equality of its values, followed by conjugation and injectivity of E,
gives ρ(z)=ρ(w), hence z=w. Thus equal values for two points in
either common half have only the equality alternative. This covers any
pair for which one point is on the seam: that point belongs to both halves,
so choose the half containing the other point. In particular every seam
point, including q₀, has a singleton fibre, even though its value is real.

It remains to consider a strictly left point z and a strictly right point w.
Put u=ρ(w)∈Q. If F(z)=F(w), then E(z)=conj(E(u)).
The left side has ε times imaginary part nonnegative, whereas the right
side has ε times imaginary part nonpositive. Their equality forces both
imaginary parts to be zero, since ε≠0. Thus E(z) and E(u) are real,
and the displayed equality reduces to E(z)=E(u). Injectivity gives
z=u and w=ρ(z). The boundary equivalence gives z∉T. Because z is
strictly left, the interior relation already proved gives z∉R₀.
For a strictly right z and strictly left w, interchange their roles in this
argument, then apply ρ²=id; invariance of R₀ under ρ gives z∉R₀.
This proves necessity in every case, including equality at any corner.

Conversely z=w plainly implies equal values. If w=ρ(z) and z∉R₀,
the real-value statement gives F(z) real; equivariance then gives
F(w)=conj(F(z))=F(z). These arguments establish exactly the stated iff.
At q₀ the reflected point is the same point, so the fibre remains singleton.
At q₁ and q₁′ the two points are distinct, on the frontier and reflected,
so their common value1 has exactly that two-point fibre. A non-axis interior
point has a singleton fibre; an interior axis point does too by the
same-half argument, despite its real value. Every other frontier point
has precisely its distinct reflected partner. No hidden third preimage
can occur because the necessary alternatives exhaust all of R.

## Exact compact preimages and properness

For a subset C⊂ℂ put A_C={z∈Q:E(z)∈C}. Write
conj⁻¹(C)={v∈ℂ:conj(v)∈C}. As sets of points in R, the exact formula is

F⁻¹(C)=A_C ∪ ρ(A_{conj⁻¹(C)}).

For the forward inclusion, a point in the preimage belongs to the left
piece or the right piece. In the first case its value is E(z), so z∈A_C.
In the second put u=ρ(z)∈Q. Then conj(E(u))=F(z)∈C, so
u∈A_{conj⁻¹(C)} and z=ρ(u). Conversely a point of A_C has its
F-value in C by the left restriction, and a point ρ(u) with
u∈A_{conj⁻¹(C)} has value conj(E(u))∈C by the right restriction.
The seam may occur in both pieces of this union; agreement already proved
ensures that no choice or disjointness assumption is required.

Now let C be any compact set. Since conjugation is an involution,
conj⁻¹(C)=conj(C): each direction follows by conjugating once more.
This is compact as the continuous image of C. Accepted properness of the
ambient map E:Q→ℂ makes A_C and A_{conj⁻¹(C)} compact in Q.
Inclusion Q→R is continuous, so A_C is compact in R. The restriction
ρ:Q→R is continuous, so ρ(A_{conj⁻¹(C)}) is compact in R.
Their finite union is compact in R; the exact identity identifies it with
F⁻¹(C). When C is empty both terms are empty and the same proof applies.
This proves properness of F:R→ℂ in the stipulated compact-preimage sense,
without claiming compactness of R, Q or a punctured disc.

The proof is finite reflection and folding of the SAME accepted signed map.
It proves no orbit-representative theorem, orbit equivalence, quotient descent,
global upstairs extension, analytic continuation, sphere realization, periods,
gluing or endpoint statement. In particular continuity at the seam is a
closed-cover argument, not an assertion of analytic continuation there.
No mathematical correction to the requested finite receipt was necessary;
the explicit real-value locus records the essential interior-seam distinction.
