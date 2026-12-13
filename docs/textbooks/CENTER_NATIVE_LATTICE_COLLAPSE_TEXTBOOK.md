# Lattice image collapse and two specified commutations

2026-09-19. CANONICAL after accepted independent ordinary GO; no corrections.
This is a bounded arbitrary-group consequence of explicit lattice-kernel
and conjugation premises. It does not assert ambient centrality or triviality.

## Statement and conventions

### LC0 — Setup and exact target

Let L = ℤ⁴, written additively, with ordered basis

    g = (1,0,0,0),   u = (0,1,0,0),
    w = (0,0,1,0),   d = (0,0,0,1).

Vectors are columns. Define the homomorphisms

    γ:L→ℤ,       γ(v)=v₀,
    κ:L→ℤ²,      κ(v)=(v₀,v₁).

Use exactly the following integer matrices acting on columns:

    A₁ = [ 1  0  0  0 ]       A₂ = [ 1  0  0  0 ]
         [ 6  0  1  0 ]            [ 0  0 −1  0 ]
         [−6 −1 −1  0 ]            [−6  1  0  0 ]
         [−2  1  0  1 ],           [ 3  0  1  1 ].

Thus, for v=(v₀,v₁,v₂,v₃),

    A₁v=(v₀, 6v₀+v₂, −6v₀−v₁−v₂, −2v₀+v₁+v₃),
    A₂v=(v₀, −v₂, −6v₀+v₁, 3v₀+v₂+v₃).

Let G be any group, with identity 1, and let φ:L→G be an
additive-to-multiplicative homomorphism: φ(0)=1 and
φ(a+b)=φ(a)φ(b) for every a,b∈L. Fix x,y∈G. Assume, for every v∈L,

    x φ(v) x⁻¹ = φ(A₁v),                                  (1)
    y φ(v) y⁻¹ = φ(A₂v),                                  (2)
    κ(v)=0  implies  φ(v)=1.                              (3)

No commutativity of G, injectivity or surjectivity of φ, or generation
assumption on x,y and φ(L) is made. Conjugation is the displayed algebraic
order; no inverse matrices or transpose matrices are substituted.
Put

    ε=(1,2,−4,0)=g+2u−4w,
    ε′=(1,3,−3,0)=g+3u−3w,
    c=φ(ε).

We claim that γ(v)=0 implies φ(v)=1, and that for every v∈L

    φ(v)=c^{γ(v)}.                                       (4)

Here powers have integer exponents: for n≥0, cⁿ is the usual product of
n copies, c⁰=1, and c^{−n}=(cⁿ)⁻¹. Moreover,

    φ(ε′)=c,       cx=xc,       cy=yc,       c=φ(g).       (5)

These conclusions allow c to have finite order or to be 1. In particular,
they do not identify the image of φ with an infinite cyclic group.

## Homomorphism calculations in an arbitrary target group

### LC1 — Homomorphism rules and image commutativity

We first spell out the elementary homomorphism rules that will be used.
For a∈L, preservation of addition gives

    φ(a)φ(−a)=φ(a+(−a))=φ(0)=1,
    φ(−a)φ(a)=φ((−a)+a)=φ(0)=1.

Thus φ(−a) is the inverse of φ(a), so φ(−a)=φ(a)⁻¹. For any nonnegative
integer n, induction gives φ(na)=φ(a)ⁿ: the case n=0 is φ(0)=1, and

    φ((n+1)a)=φ(na+a)=φ(na)φ(a)=φ(a)ⁿφ(a)=φ(a)^{n+1}.

For a negative integer n, write n=−m with m>0. Then

    φ(na)=φ(−(ma))=φ(ma)⁻¹=(φ(a)^m)⁻¹=φ(a)^n.

Consequently φ(na)=φ(a)^n for every integer n, including negative n.
In particular, if φ(a)=1 then φ(na)=1 for every integer n: nonnegative
powers of 1 are 1 and their inverses are also 1.

The image φ(L) is abelian, because for a,b∈L the equality a+b=b+a gives

    φ(a)φ(b)=φ(a+b)=φ(b+a)=φ(b)φ(a).

This proves commutativity only between lattice images. It says nothing
about arbitrary elements of G, and it cannot be used to commute x or y
past a lattice image before the corresponding commutation is proved.
The ordered homomorphism calculations below require no such rearrangement.

## From the cusp kernel to the entire kernel of γ

### LC2 — Kernel collapse

The first two coordinates of w and d vanish, so κ(w)=κ(d)=(0,0).
Premise (3) therefore gives φ(w)=φ(d)=1. Multiplying A₁ by w, row by row,
gives

    A₁w=(1·0+0·0+0·1+0·0,
          6·0+0·0+1·1+0·0,
         −6·0−1·0−1·1+0·0,
         −2·0+1·0+0·1+1·0)
        =(0,1,−1,0)=u−w.                                (6)

Apply (1) to v=w. Its left side is x1x⁻¹=xx⁻¹=1, while the right side,
using (6), addition preservation and inverse preservation, is

    φ(A₁w)=φ(u−w)=φ(u)φ(−w)=φ(u)φ(w)⁻¹=φ(u)1=φ(u).

Thus 1=φ(u), and hence φ(u)=1. This uses no cancellation across a factor
whose commutativity was assumed: only φ(w)=1 and the group inverse laws
were used. Premise (2) was not needed to kill u.

Now suppose γ(v)=0. Write v=(v₀,v₁,v₂,v₃); then v₀=0. Coordinatewise,

    v=v₁u+v₂w+v₃d,

because the vector on the right is (0,v₁,v₂,v₃). Applying φ to this ordered
sum twice and using the integer-multiple rule gives

    φ(v)=φ(v₁u)φ(v₂w)φ(v₃d)
        =φ(u)^{v₁} φ(w)^{v₂} φ(d)^{v₃}
        =1·1·1=1.                                      (7)

The equality also covers negative v₁,v₂,v₃ by the rule already proved.
Associativity permits the displayed parentheses to be omitted; there is
no permutation of noncommuting factors. This proves the first assertion.

## The image formula for every integer first coordinate

### LC3 — Cyclic-image formula and generator identification

For arbitrary v∈L, let a=γ(v)=v₀ and set k=v−aε. Since ε has first
coordinate 1, the coordinates of k are

    k=(v₀−a, v₁−2a, v₂+4a, v₃)
      =(0, v₁−2a, v₂+4a, v₃).

Hence γ(k)=0 and (7) gives φ(k)=1. Also aε+k=v coordinatewise. Therefore

    φ(v)=φ(aε+k)=φ(aε)φ(k)=φ(ε)^a·1=c^a=c^{γ(v)}.

This proves (4) for all v. No restriction a≥0 was introduced: the
homomorphism rule for integer multiples already includes the inverse
calculation needed when a<0.

Both ε′ and g have first coordinate 1. Formula (4) consequently yields

    φ(ε′)=c^{γ(ε′)}=c¹=c,
    φ(g)=c^{γ(g)}=c¹=c.                                 (8)

Thus the chosen c=φ(ε) is exactly the image of the first basis vector g,
the residual fibre generator in the paper. For completeness, the equality
also has the direct coordinate explanation ε=g+(2u−4w): the second
summand has γ=0 and hence trivial image, so φ(ε)=φ(g)1=φ(g).
No additional relation or choice of generator is used in this identification.

## Fixed vectors and the two commutations

### LC4 — Fixed vectors and specified commutations

The following multiplications check the required fixed-vector identities,
including the last coordinates. For ε=(1,2,−4,0),

    A₁ε=(1·1+0·2+0·(−4)+0·0,
          6·1+0·2+1·(−4)+0·0,
         −6·1−1·2−1·(−4)+0·0,
         −2·1+1·2+0·(−4)+1·0)
        =(1,6−4,−6−2+4,−2+2)
        =(1,2,−4,0)=ε.                                  (9)

Apply (1) to ε and use c=φ(ε) and (9). This gives

    xcx⁻¹=φ(A₁ε)=φ(ε)=c.

Multiplying this equality on the right by x gives (xcx⁻¹)x=cx.
Associativity and x⁻¹x=1 simplify the left side to xc, so xc=cx.
Reversing the equality gives cx=xc, the first requested commutation.

For ε′=(1,3,−3,0), the second matrix gives

    A₂ε′=(1·1+0·3+0·(−3)+0·0,
           0·1+0·3−1·(−3)+0·0,
          −6·1+1·3+0·(−3)+0·0,
           3·1+0·3+1·(−3)+1·0)
         =(1,3,−6+3,3−3)
         =(1,3,−3,0)=ε′.                                (10)

Premise (2) at ε′, followed by (10) and (8), now gives

    ycy⁻¹=yφ(ε′)y⁻¹=φ(A₂ε′)=φ(ε′)=c.

Multiplying on the right by y and using associativity and y⁻¹y=1 gives
yc=cy. Reversing this equality gives cy=yc. This completes (5).
The proof used ε for the first fixed-vector equation and ε′ for the
second; identifying their images by (4) is essential to obtaining the
same c in both commutations.

## Reusable content and precise stopping point

Preservation of negatives and integer multiples, commutativity of the image
of an abelian source, and turning a fixed conjugate into a commutation are
reusable elementary group reasoning. The kernel argument uses only that
w,d have trivial image, that conjugation carries φ(w) to φ(u−w), and that
u,w,d span the vectors with first coordinate zero. The concrete matrices,
the coordinate projection κ and the two specified fixed vectors provide
these exact inputs here. The resulting arbitrary-group statement remains
independent of any geometric construction; no files or formal APIs are
selected in this ordinary draft.

The paper's hidden-kernel closure motivates this argument, but no abstract
normal-closure theorem or full group presentation is required. We have
proved precisely that the image of ker γ is trivial, every lattice image
is the stated power of c, and c commutes with the two supplied elements.
We have not proved that x and y commute with each other, that they generate
G together with lattice images, that c lies in the center of all of G,
that any elliptic power or meridian product relation holds, or that G is
trivial. None of those assertions is a premise either. In particular,
there is no surjectivity, homology or simple-connectivity input.

## Separate provenance and intended later native substitution

Source read: ~/S6-three-steps-V8.tex, SHA256
`d5b6fe78d24cbf3994ca77fa0171503c6661e35bc99e4c8280e04fb5eb117a91`.
The matrix, character and fixed-vector data are eq:A12, eq:gamma-char and
eq:twists; the killed-basis argument is lem:hidden-kernel, followed by the
paper's identification of c as the image of its first homology basis vector.
Here g,u,w,d denote that ordered homology/translation basis (the paper's
hatted vectors), not its dual cohomology basis.

The accepted CENTER_NATIVE_CONJUGATION_TEXTBOOK.md fixes the same column
matrices, labels and displayed conjugation order. The accepted
CENTER_NATIVE_CUSP_KERNEL_TEXTBOOK.md fixes κ(v)=(v₀,v₁). The intended
later substitution takes G to the native Center fundamental group at its
actual marked regular point, φ to the actual marked lattice image, and
x,y to the images of the same two normalized regular meridians. The
conjugation and marked cusp-kernel conclusions supply premises (1)–(3)
only once established at that same point. Their pending formal conclusions
are not asserted already available by this draft. No old global group
equation supplies a premise, and no native production or probe was read
or changed for this ordinary expansion.

Stop at DRAFT for different-agent ordinary mathematical review. No
canonicalization, additive decomposition, placement, signatures, compiler,
build, closure audit, production edit, child or outward action is included.

<!-- BEGIN CANONICAL ACCEPTANCE METADATA -->
## Canonical acceptance metadata

Root accepted independent ordinary GO with no corrections on 2026-09-19.
The reviewed draft is archived byte-for-byte as
CENTER_NATIVE_LATTICE_COLLAPSE_TEXTBOOK_REVIEWED_DRAFT.md, SHA256
`f146d0d73be9e1119117c9fc3a6d91e4882cc810385102b3702b3f0e62a3940a`.
Independent review CENTER_NATIVE_LATTICE_COLLAPSE_REVIEW.md has SHA256
`29a161879bc74fa3ae8f3ffbf63d97275fbc9ce7a27a53c488a119f6ad9b9f61`.
Only the opening status, added LC0–LC4 headings and this final metadata
differ from that archive. Every original mathematical and provenance
sentence remains, including the historical closing DRAFT instruction,
which this acceptance supersedes. Ordinary input/output dependencies are
recorded in CENTER_NATIVE_LATTICE_COLLAPSE_DECOMPOSITION.md. Placement
and formal alignment remain separate later stages.
<!-- END CANONICAL ACCEPTANCE METADATA -->
