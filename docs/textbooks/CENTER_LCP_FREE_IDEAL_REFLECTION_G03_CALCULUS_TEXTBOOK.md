# G03 calculus background — absolute continuity and radial variation

2026-09-30. TEXTBOOK_READY for a DIFFERENT mathematical review.
This supplement expands the ordinary background already invoked in the
canonical G03 radial-variation argument and its accepted factorization.
It does not change the parent proof or assert completion of the later
minimizing-curve equality analysis.

## Conventions and precisely invoked background

A pseudo-metric space has a nonnegative symmetric distance d satisfying
d(x,x)=0 and the triangle inequality; distinct points may have distance zero.
No completeness, linear structure or differentiability is assumed.

For real u,v, write H(u,v)=(min(u,v),max(u,v)] and
ℓ(u,v)=|v-u|. In particular H(u,u) is empty. A finite interval family is
a finite list of pairs (uᵢ,vᵢ), with the sets H(uᵢ,vᵢ) pairwise disjoint.
Empty sets may occur repeatedly. Absolute continuity of f on [a,b], a≤b,
means: for every ε>0 there exists δ>0 such that every such family with
endpoints in [a,b] and sum of ℓ(uᵢ,vᵢ)<δ satisfies
sum of d(f(uᵢ),f(vᵢ))<ε. The empty family has both sums zero.
This is the usual absolute-continuity definition, with orientation-free
endpoints and half-open intervals to allow adjacent pieces to share endpoints.

For the final real-valued result we invoke the ordinary fundamental theorem
for absolutely continuous real functions on a compact interval:
the function is differentiable at almost every interior point; its derivative,
assigned any value on the exceptional null set, is Lebesgue integrable;
and the integral of that derivative between any two ordered points in the
interval equals the difference of the function values. Equivalently, one
may apply the fundamental theorem on each restricted subinterval. We also
use the absolute-integral inequality, finite additivity of integrals on
adjacent intervals, and monotonicity of integrals of nonnegative integrable
functions under interval inclusion. These are the stated ordinary calculus
background; no hyperbolic distance or minimizer theorem is invoked.

## Adjacent closed intervals

Let f:ℝ→X, with X any pseudo-metric space, and let a≤c≤b.
Assume f is absolutely continuous on [a,c] and [c,b]. Then f is absolutely
continuous on [a,b].

We give the full finite-family argument. Define two clipping functions
L(t)=min(t,c) and R(t)=max(t,c). For t∈[a,b], L(t)∈[a,c]:
both t and c are at least a, and their minimum is at most c.
Likewise R(t)∈[c,b], since both t and c are at most b.

Take any finite family (uᵢ,vᵢ) as above, with endpoints in [a,b].
Its left and right clipped families are respectively
(L(uᵢ),L(vᵢ)) and (R(uᵢ),R(vᵢ)), using the same finite index list.
Both are admissible disjoint families. To check disjointness explicitly,
write x=min(uᵢ,vᵢ), y=max(uᵢ,vᵢ).
If y≤c, the left half-open interval is (x,y] and the right is empty.
If c≤x, the left is empty and the right is (x,y].
If x≤c≤y, they are (x,c] and (c,y].
These descriptions agree when an endpoint equals c, because the appropriate
interval becomes empty. Thus each clipped interval is a subset of its
original H(uᵢ,vᵢ). Two distinct original sets are disjoint, so the two
corresponding left subsets are disjoint, and likewise for the right subsets.
There is no requirement to delete empty intervals or to change the indices.

In the same three cases, the left and right lengths are respectively
(y-x,0), (0,y-x), or (c-x,y-c). They are nonnegative and their sum is y-x.
Consequently each clipped total length is at most the original total length.

For each pair there is also the image-distance inequality
d(f(uᵢ),f(vᵢ)) ≤
d(f(L(uᵢ)),f(L(vᵢ))) + d(f(R(uᵢ)),f(R(vᵢ))).
Indeed, if both endpoints lie to one side, the nonempty side reproduces
the original distance and the other term is d(f(c),f(c))=0.
If the endpoints straddle c, use the triangle inequality with intermediate
point f(c). Reversing their order changes no distance by symmetry.
At equality of endpoints both sides are zero. Summing gives the
corresponding inequality between the three finite image-distance sums.

Now fix ε>0. Choose δL>0 for the left absolute-continuity condition with
tolerance ε/2 and δR>0 for the right condition with tolerance ε/2.
Set δ=min(δL,δR)>0. If the original total length is <δ, each clipped total
is < its respective δL or δR, by the length bound just proved.
Their image-distance sums are therefore each <ε/2.
The original image-distance sum is at most their sum and hence <ε.
This is precisely absolute continuity on [a,b].

If c=a or c=b, the same argument applies: one clipped family consists
entirely of empty intervals, with zero length and image-distance sum.
Every function is absolutely continuous on a singleton, since all family
endpoints then coincide; any δ>0 works for every ε>0. This also covers a=b.

The two hypotheses concern the SAME function on closed intervals, so the
value at their common endpoint is the same actual f(c). No separate
matching-value assumption is hidden. For two independently specified
functions such matching would be necessary, but that is not this statement.
Matching derivatives, exterior regularity and linear structure never enter.

## Finite weak subdivisions

Let n be a nonnegative integer and
a=t₀≤t₁≤⋯≤tₙ=b.
Suppose the same function f:ℝ→X is absolutely continuous on [tᵢ,tᵢ₊₁]
whenever tᵢ<tᵢ₊₁. Then f is absolutely continuous on [a,b].

If consecutive cuts are equal, their closed interval is a singleton, and
absolute continuity holds by the singleton argument. Thus every consecutive
piece, strict or not, is absolutely continuous.
Induct on k from 0 to n to prove absolute continuity on [t₀,tₖ].
For k=0 this is a singleton. If k<n, combine the induction hypothesis
on [t₀,tₖ] with the consecutive-piece hypothesis on [tₖ,tₖ₊₁].
The inequalities t₀≤tₖ≤tₖ₊₁ justify adjacent gluing.
At k=n the resulting interval is [a,b], as required.

For n=0 the endpoint conditions give a=t₀=b, and the base case is the
entire conclusion. If all or several cuts repeat, the same induction uses
singleton pieces without demanding any derivative there. A zero-length
whole interval forces all cuts equal and is already covered.

A continuous-on-the-whole-interval hypothesis may be present in an application
but is unnecessary for this generic implication. Piecewise absolute continuity
and use of the same f already supply compatible shared endpoint values.
Values outside [a,b] are never inspected. No derivative compatibility or bound
on the number of visits to a selected point of X is assumed.

## Real absolute continuity bounds total variation

Let f:ℝ→ℝ be absolutely continuous on [a,b], with a≤b.
Define its extended total variation V as the supremum of
Σᵢ₌₀ᴺ⁻¹ |f(uᵢ₊₁)-f(uᵢ)|
over every nonnegative integer N and every finite weakly increasing list
a≤u₀≤⋯≤uᴺ≤b. We use uᴺ here to denote the last point u indexed by N.
Equivalently one may require the endpoints a,b to occur: inserting a before
the first point and b after the last adds nonnegative increments, while
every endpoint-complete list is already among the displayed lists.
Repeated points are allowed and contribute zero. For N=0 the sum is zero.
This supremum is initially taken in the extended nonnegative reals; its
finiteness is a conclusion, not a premise.

Choose the almost-everywhere derivative h on [a,b] supplied by the
absolute-continuity fundamental theorem, assigning zero on the exceptional
set and at endpoints where needed. Set g=|h|.
Then g is nonnegative and integrable, and J=∫a^b g is a finite
nonnegative real number.

Consider any one list in the definition of V. For each i<N, restriction
preserves absolute continuity on [uᵢ,uᵢ₊₁]: every admissible family there is
also admissible on [a,b], so the same δ works. The restricted derivative
agrees with h almost everywhere on that subinterval: on its interior this
is the same derivative of the same function, and its two endpoints form
a null set. The restricted fundamental theorem therefore gives
f(uᵢ₊₁)-f(uᵢ)=∫uᵢ^uᵢ₊₁ h.
Taking absolute values and using the absolute-integral inequality yields
|f(uᵢ₊₁)-f(uᵢ)| ≤ ∫uᵢ^uᵢ₊₁ g.

Add these inequalities over i. Finite adjacent-interval additivity gives
Σᵢ₌₀ᴺ⁻¹ |f(uᵢ₊₁)-f(uᵢ)| ≤ ∫u₀^uᴺ g.
Because g≥0 and [u₀,uᴺ]⊆[a,b], integral monotonicity bounds the last
integral by J. Integrability on every subinterval follows from integrability
on [a,b]. Equal consecutive points cause no exception: their increment and
integral are both zero. With N=0, both the empty sum and the integral
from u₀ to itself are zero, so the same bound holds.

Every partition sum is thus bounded by the same finite nonnegative J.
Taking the extended supremum gives V≤J<∞. Only now regard V as a real
number TV(f;[a,b]); the order inequality becomes TV(f;[a,b])≤J.
The list consisting of a,b is admissible, so its one increment proves
|f(b)-f(a)|≤TV(f;[a,b]).
Combining them establishes
|f(b)-f(a)| ≤ TV(f;[a,b]) ≤ ∫a^b |f'(t)| dt,
where any almost-everywhere representative of the derivative gives the
same integral.

When a=b, every point in every admissible list equals a, every increment
is zero, the supremum is zero, and the integral over the singleton is zero.
Arbitrary changes outside [a,b] do not affect these conclusions; potential
endpoint derivative changes concern only a null set.
This establishes the required inequality and finiteness, not a claim that
the later equality characterization or hyperbolic minimizer uniqueness is proved.

## Scope and review boundary

The adjacent-gluing and weak-subdivision results apply to arbitrary
pseudo-metric targets; the variation result deliberately has a real target
and uses the stated real absolute-continuity fundamental theorem.
These are the ordinary background facts needed by the accepted radial
argument, including curves with arbitrarily many visits to their center.
They impose no global angular coordinate or stronger curve hypothesis.

The full polar/radial argument, its equality case and all later geometric
consumers remain unchanged and unfinished at their existing boundaries.
Only this supplement is proposed for mathematical review. No formal
interfaces, implementation choices, compiler checks or canonical edits
are part of it. STOP at TEXTBOOK_READY.
